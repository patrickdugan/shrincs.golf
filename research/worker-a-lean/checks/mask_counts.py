"""Joint contact tails and exact integration of increasing mask profiles.

For a fixed target, B[m] bounds P(M >= m), T[m] bounds E[n 1_{M >= m}]
where n is terminal multiplicity. Successive differences of B describe
a dominating law. They need not bound the individual atoms of M.
"""
from fractions import Fraction as F
from functools import cache
from math import isqrt
import json
import sys

from mean_all30 import BASE,caps,sites,up
from mean_profile_screen import envelopes
from mask_kernel import S,STARTS,POWERS,WIDTH,M,moments

GRID = 1<<240


def units(x):
    return up(x.numerator*GRID,x.denominator)


@cache
def bounds(q):
    k = sites(q)
    atom = F((S+M-1)//M,S)
    out = {}
    for b in STARTS:
        # A virtual sibling at layer i>b either pays all 1024 units
        # by termination or leaves at most K[i+10] units of debt.
        gain = max(0,WIDTH-max((k[j] for j in range(b+11,49)),default=0))
        v = [GRID]*(50-b)
        t = [units(q*atom)]*(50-b)
        # The last sibling cannot be virtual. With a terminal match
        # its occupant must be a different donor.
        v[-1] = min(v[-1],units(q*atom))
        t[-1] = min(t[-1],units(q*(q-1)*atom**2))
        for r in POWERS:
            a,c = moments()[b,r]
            other = a**(q-1)
            whole = units(a*other)
            anchor = units(q*c*other)
            for j in range(1,50-b):
                # Floor the exponent in the denominator.
                d = 1 << (r*gain*j//WIDTH)
                v[j] = min(v[j],up(whole,d))
                t[j] = min(t[j],up(anchor,d))
        out[b] = v,t
    return out


@cache
def tail(q,start=0,terminal=True):
    assert 0<=start<=49
    # Discard at most b-start masks when starting later. For an
    # earlier b every suffix contact is still included.
    a = tuple(min(pair[int(terminal)][max(0,j-max(0,b-start))]
                  for b,pair in bounds(q).items()) for j in range(50-start))
    assert all(x>=y>=0 for x,y in zip(a,a[1:]))
    return a


@cache
def profile(q,root):
    vals = tuple(units(x) for x in envelopes(q))
    if root:
        return tuple(isqrt(x*GRID-1)+1 if x else 0 for x in vals)
    return vals


def steps(q,start=0,root=False):
    f = profile(q,root)
    return tuple([f[start]]+[x-y for x,y in zip(f[start+1:],f[start:])])


def integral(q,cap,start=0):
    """Upper cost for a submeasure of terminal mass at most cap.

    It may select paths adaptively. Neither cap nor any first-witness
    price is multiplied by an unconditional probability of later masks.
    """
    u = units(cap)
    return F(sum(d*min(u,x) for d,x in zip(steps(q,start),tail(q,start),strict=True)),GRID**2)


def both(q,cap,i,j,other_i,other_j):
    """Layer cake for a pair. Integrate min(cap,L[a],R[b]) against
    the two square root increments, using a monotone sweep.
    other_i bounds the terminal multiplicity on the OTHER side for i.
    """
    u = units(cap)
    x,y = tail(q,i),tail(q,j)
    a,b = steps(q,i,True),steps(q,j,True)
    l = [min(u,up(t*other_i.numerator,other_i.denominator)) for t in x]
    r = [min(u,up(t*other_j.numerator,other_j.denominator)) for t in y]
    v = sum(d*t for d,t in zip(b,r,strict=True))
    k = flat = total = 0
    for d,t in zip(a,l,strict=True):
        while k<len(r) and r[k]>=t:
            flat += b[k]
            v -= b[k]*r[k]
            k += 1
        total += d*(v+flat*t)
    if q==2:
        assert total==sum(d*e*min(t,s) for d,t in zip(a,l) for e,s in zip(b,r))
    return F(total,GRID**3)


def main():
    rows = []
    print('q  no masks   dominating law   unrestricted   terminal-weighted')
    for q in sorted(set(caps())|set(range(1,33))):
        b = tail(q,terminal=False)
        t = tail(q)
        z = envelopes(q)
        v = sum(F(x-y,GRID)*p for x,y,p in zip(b,b[1:]+(0,),z,strict=True))
        assert z[0]<=v<=z[-1] and b[0]==GRID
        assert v==z[0]+sum(F(x,GRID)*(a-c) for x,a,c in zip(b[1:],z[1:],z))
        w = integral(q,F(q))
        assert w>=sum(F(x-y,GRID)*p for x,y,p in zip(t,t[1:]+(0,),z,strict=True))
        for j in range(49):
            assert all(a>=c for a,c in zip(tail(q,j),tail(q,j+1)))
            assert all(a>=c for a,c in zip(tail(q,j,False),tail(q,j+1,False)))
        rows.append(dict(q=q,probability_tail=list(map(str,b)),terminal_tail=list(map(str,t)),
                         factor=str(v),terminal_factor=str(w)))
        print(q,*(float(x) for x in (z[0],v,z[-1],w)),flush=True)
    if '--write' in sys.argv:
        (BASE/'audit/mask_counts.json').write_text(json.dumps(
            dict(tail_denominator=str(GRID),rows=rows),indent=2)+'\n')


if __name__=='__main__':
    main()
