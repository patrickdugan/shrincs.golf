"""Deterministic check of the scope of the single-word estimate."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

M=2203
def X(i):
    return pow(1102,i-9,M)

def child(i,v,b):
    return 2*v+b if i<10 else (v+b*X(i))%M

def trace(x):
    a,s=[x&1],[]
    for i in range(49):
        b=(x>>(i+1))&1
        s.append(child(i,a[-1],1-b))
        a.append(child(i,a[-1],b))
    return a,s

def prefix(v):
    return int(f"{v:011b}"[::-1],2)

def route(v,j,dest):
    # First ten levels generate v. Allow the final twelve branch
    # choices up to layer j to pay the required deep slot.
    r=((dest-v)*pow(X(j-1),-1,M))%M
    x=prefix(v)
    for t in range(12):
        x |= ((r>>(11-t))&1) << (j-11+t)
    assert trace(x)[0][j]==dest
    return x

WORDS = [w for w in product(range(7), repeat=5) if sum(w)==12]
assert len(WORDS)==1190


@cache
def ways(limits, total):
    if not limits:
        return int(total == 0)
    return sum(ways(limits[1:], total-t) for t in range(min(total+1, limits[0])))


@cache
def below(word, mask):
    return ways(tuple(w if (mask >> u)&1 else 7 for u,w in enumerate(word)), 12)


def payoff(contributors, free):
    # Inclusion-exclusion on coordinates missed by every available donor.
    masks = [sum((1<<u) for u,c in enumerate(contributors) if d in c and not free[u])
             for d in range(11)]
    active = sum((1<<u) for u in range(5) if not free[u])
    count = 0
    subset = active
    while True:
        relevant = [mask & subset for mask in masks if mask & subset]
        hits = sum(prod(below(word,mask) for mask in relevant) for word in WORDS)
        count += (-1)**subset.bit_count() * hits * 1190**(11-len(relevant))
        if not subset:
            break
        subset = (subset-1) & active
    assert 0 <= count <= 1190**12
    return Fraction(count,1190**12)


def check(low_multiplicity):
    goals=[(i,X(i)) for i in range(39,49)]+[(48,-X(48)%M)]
    if low_multiplicity:
        starts=[9,17,25,33,41,49,1,1,1,1101,1102]
    else:
        starts=[1]*9+[1101,1102]
    paths=[route(v,i,dest) for v,(i,dest) in zip(starts,goals)]
    paths[0],paths[8]=paths[8],paths[0]
    print(paths)
    assert len(set(paths))==11
    data=list(map(trace,paths))
    direct=[{a[i] for a,s in data} for i in range(50)]
    cuts=[{s[i] for a,s in data} for i in range(49)]
    peaks=[max(sum(u[i]==v for u,_ in data) for v in direct[i]) for i in range(10,29)]
    print("distant-layer maximum multiplicity:",peaks)
    if low_multiplicity:
        assert max(peaks)==3
    else:
        assert max(peaks)==9
    known=[None]*49+[direct[49]]
    for i in reversed(range(49)):
        allowed=known[i+1]|cuts[i]
        known[i]=direct[i]|{v for v in range(2**(i+1) if i<=10 else M)
                            if all(child(i,v,b) in allowed for b in (0,1))}
    a,s=data[0]
    # At every level of the terminal chain, hit the right boundary.
    # Carry the left child forward until depth 9, then pay both.
    for i in range(39,49):
        for t in range((1<<(i-39))+1):
            expected=t==1 or (i==48 and t==0)
            assert (((2*t-1)*X(i))%M in direct[i])==expected
    assert all(a[i] in known[i] for i in range(50))
    assert s[9]==0 and 0 in known[10] and 0 not in direct[10]
    contributors=[{d for d,(u,t) in enumerate(data) if t[i]==s[i]}
                  for i in range(49)] + [{d for d,(u,_) in enumerate(data) if u[49]==a[49]}]
    def masked(i,k):
        if i==49:return False
        if i>=k:return s[i] in known[i+1]
        return s[i] in direct[i+1] or (10<=i<48 and
            all((s[i]+sign*X(i+1))%M in direct[i+1] for sign in (-1,1)))
    full=[masked(i,6) for i in range(50)]
    base=[masked(i,39) for i in range(50)]
    assert all(not b or f for b,f in zip(base,full))
    assert full[9] and not base[9]
    solo=[b for b in range(10) if all(not full[i] and contributors[i]=={0} for i in range(5*b,5*b+5))]
    print("one-word blocks:",solo)
    print("masked indices:",[i for i in range(50) if full[i]],[i for i in range(50) if base[i]])
    print("donors per coordinate:",[len(c) for c in contributors])
    assert len(solo)<4 and all(0 in ds for ds in contributors)
    # Assign every donor the same depth word at each block.
    # Target word differs at index 9 where the full mask grants coverage.
    donor=(3,3,3,3,0)
    target=(2,3,3,3,1)
    assert sum(donor)==sum(target)==12
    def accepted(m):
        return all(m[i] or (target if i//5==1 else donor)[i%5]<=donor[i%5] for i in range(50))
    assert accepted(full) and not accepted(base)
    def amounts(m):
        return [payoff(contributors[i:i+5],m[i:i+5]) for i in range(0,50,5)]
    f,g=amounts(full),amounts(base)
    assert all(f[b]==Fraction(1,1190) for b in solo)
    delta=prod(f)-prod(g)
    assert delta>Fraction(1,200000000000)
    print("per-block full payoffs:", [float(v) for v in f])
    print("per-block base payoffs:", [float(v) for v in g])
    print("exact endpoint difference:",delta)
    print("approximate endpoint difference:",float(delta))

if __name__=="__main__":
    check(False)
    check(True)
