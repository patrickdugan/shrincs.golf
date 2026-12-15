"""Fifty-slot coverage bounds. Keep direct histories inside every mask class.

The first three classes are exact mask counts. The fourth contains every
count from three up. This bounds actual coverage, not Lean's renewal price.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb
import json
import sys

from coverage_gaps import rates
from mean_all30 import BASE, caps, sites, up
from mean_rank import build, denomin, eligible

AUDIT = BASE/'audit'
S = 1<<248
LIMIT = 14
COHORT_LIMIT = 17


def kernels():
    return {t:[build(t,LIMIT,marks=m) for m in range(eligible(t)+1)] for t in (4,5)}


@cache
def activations(counts,atoms,t):
    # Coefficients of the labelled subset sum. As in water_marked,
    # discard silence exclusions but keep the sleeping labels out.
    v = [1]
    for count,h in zip(counts,atoms,strict=True):
        assert count>=0
        for _ in range(count):
            v.append(0)
            for j in reversed(range(1,len(v))):
                v[j] += 3*t*h*v[j-1]
    return [up(x*S,65536**j) for j,x in enumerate(v)]


@cache
def unrestricted(t,n,j):
    # Above LIMIT give rank one, retaining every outgoing on count.
    # An off activation joins and stays with probability averaged over
    # the t possible slots and three equiprobable actions per slot.
    if t==4:
        return [1],1
    a,b = 2**t-1,3*t*2**(t-1)
    v = [comb(n,i)*(2**t-1)**(n-i) for i in range(n+1)]
    for _ in range(j):
        v = [x*a+y*(b-a) for x,y in zip([0]+v,v+[0])]
    den = 2**(n*t)*b**j
    assert sum(v)==den
    return v,den


def block(laws,t,n,j,bonus):
    # For fixed incoming and activation counts, integrate exact shared
    # words BEFORE multiplying by the continuation. The final column
    # collects 3,4,5 optional masks with their own distinct powers.
    cols = []
    for m,law in enumerate(laws[t]):
        if n+j<=LIMIT:
            row,den = law[n,j,-1],denomin(t,n,j,-1)
        else:
            row,den = unrestricted(t,n,j)
            row = [x*comb(eligible(t),m) for x in row]
        cols.append([up(x*S,den*bonus**m) for x in row])
    return [(*v[:3],sum(v[3:])) for v in zip(*cols,strict=True)]


def accumulate(out,v,w):
    # Saturated convolution for the four nonnegative charges.
    a,b,c,d = v
    x,y,z,u = w
    out[0] += a*x
    out[1] += a*y+b*x
    out[2] += a*z+b*y+c*x
    out[3] += a*u+b*(z+u)+c*(y+z+u)+d*(x+y+z+u)


def transfer(q,power,laws):
    base,atoms = rates(power)
    debt = max(0,1024-max(sites(q).values()))
    bonus = max(b for b in range(1,2**power+1) if b**1024<=1<<(power*debt))
    # Each history occurs with the very subset of slots that it masks
    # virtually. Its score factor covers bonus^V by RingWindows. There
    # is no product of an unconditional mask probability with a rank.
    v = {(n,q-n,0,0):(comb(q,n)*(S>>q),0,0,0) for n in range(q+1)}
    @cache
    def law(t,n,j):
        return block(laws,t,n,j,bonus)
    for b in range(10):
        t = 4 if b==9 else 5
        group = defaultdict(lambda:[0]*4)
        for (n,s,d,c),row in v.items():
            if b<2:
                weights = [S]
            elif q>COHORT_LIMIT:
                # A coarser calculation at high loads, keeping only
                # the on count. Allow every off label the highest rate.
                weights = activations((q-n,), (max(atoms),),t)
            else:
                shared = d if b>=4 else 0
                weights = activations((q-n-s-d-c,c+d-shared,shared),atoms,t)
            for j,x in enumerate(weights):
                dest = group[n,j,s,d]
                for i in range(4):
                    dest[i] += x*row[i]
        out = defaultdict(lambda:[0]*4)
        for (n,j,s,d),row in group.items():
            for k,col in enumerate(law(t,n,j)):
                if any(col):
                    key = (k,n+j-k,s,min(d,q-n-s-j)) if q<=COHORT_LIMIT else (k,0,0,0)
                    accumulate(out[key],row,col)
        v = {key:tuple(up(x,S*S) for x in row) for key,row in out.items() if any(row)}
    law.cache_clear()
    factor = base**(49*q)
    return [F(up(x*factor.numerator,factor.denominator),S)
            for x in map(sum,zip(*v.values(),strict=True))]


def evaluate(q,laws):
    powers = [0]
    if q<=6:
        powers += [5,6]
    elif q<=16:
        powers += [3,4]
    elif q<=32:
        powers += [3]
    trials = [transfer(q,p,laws) for p in powers]
    best = [min(v) for v in zip(*trials,strict=True)]
    assert all(v>=0 for v in best)
    return best


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    limits = caps()
    pins = {x['q']:F(x['direct_mean_upper']) for x in
            json.loads((AUDIT/'mean_pinned.json').read_text())}
    laws = kernels()
    # A fully masked ordinary block is a pure outgoing-count law.
    # This independently checks the fallback even on mixed activations.
    for n in range(LIMIT+1):
        for j in range(LIMIT+1-n):
            v,d = unrestricted(5,n,j)
            assert [x*denomin(5,n,j,-1) for x in v]==[d*x for x in laws[5][5][n,j,-1]]
    for i in range(4):
        for j in range(4):
            row = [0]*4
            accumulate(row,[int(k==i) for k in range(4)],[int(k==j) for k in range(4)])
            assert row==[int(k==min(i+j,3)) for k in range(4)]
    rows = []
    for q in ([4,11] if '--screen' in sys.argv else sorted(set(limits)|set(range(2,33)))):
        v = evaluate(q,laws)
        if q in pins:
            v[0] = min(v[0],pins[q])
        cap = limits.get(q,F(1))
        print(q,*(float(x/cap) for x in v),float(sum(v)/cap),flush=True)
        rows.append(dict(q=q,classes=list(map(str,v)),coverage=str(sum(v))))
    if '--write' in sys.argv:
        assert '--screen' not in sys.argv
        (AUDIT/'coverage_transfer.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
