"""Direct water calculation with labelled, disjoint departure cohorts."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from math import comb, isqrt
import sys
import json
from pathlib import Path

from water_bin_dp import atom, S, R, cut, distribution, weight, P_ROOM, S_ROOM, N

def up(a,b):
    return (a+b-1)//b


@cache
def selected(n,j,t):
    counts = (0,) if t==4 else range(n+j+1)
    return distribution(n,j,(1,)*t,0,counts,selected=True)


@cache
def hazard(ago,radius):
    # A departure in slot i exposes 5*ago+u-i-1 fresh bits at slot u.
    return max(atom(5*ago+u-i-1,radius) for i in range(5) for u in range(5))


@cache
def choices(cold, older, young, shared, t):
    assert 0 <= shared <= young
    row = [1]
    for count,h in [(cold,15),(older,hazard(3,2)),(young-shared,hazard(2,1)),
                    (shared,hazard(2,2))]:
        assert count >= 0
        for _ in range(count):
            row.append(0)
            for j in reversed(range(1,len(row))):
                row[j] += row[j-1]*h*3*t
    return tuple(up(v*S,65536**j) for j,v in enumerate(row))


def root(a,b,d):
    """Smallest integer x with x^d b >= a."""
    lo, hi = -1,1 << max(0,(a.bit_length()-b.bit_length())//d+2)
    while hi-lo>1:
        x = (lo+hi)//2
        if x**d*b >= a:
            hi = x
        else:
            lo = x
    assert hi**d*b >= a and (hi-1)**d*b < a
    return hi


@cache
def score(power):
    def component(j):
        v = 1 << (200*256-power*j)
        for _ in range(8):
            v = isqrt(v-1)+1
        return v
    return tuple(component(j) for j in range(327))


@cache
def kernel(n,j,t,power):
    factors = score(power)
    return [(k,up(sum(a*b for a,b in zip(v,factors)),S))
            for k,v in selected(n,j,t).items() if any(v)]


def moment(q,power,verbose=False):
    assert 1 <= q <= 32 and 8 <= power <= 16
    # (on, departed last block, departed two blocks ago, older recent,
    #  shared exits last block, shared exits two blocks ago).
    v = Counter({(n,q-n,0,0,0,0):comb(q,n)*(S>>q) for n in range(q+1)})
    omitted = 0
    for b in range(10):
        t = 4 if b==9 else 5
        group = Counter()
        for (n,d1,d2,d3,s1,s2),w in v.items():
            cold = q-n-d1-d2-d3
            a = choices(cold,d3,d2,s2,t) if b>=2 else (S,)
            for j,c in enumerate(a):
                if w*c <= S*(1<<28):
                    omitted += up(w*c,S)
                else:
                    group[n,j,d1,d2,s1] += w*c
        v = Counter()
        for (n,j,d1,d2,s1),w in group.items():
            for k,p in kernel(n,j,t,power):
                d = n+j-k
                # Last block's departures are dormant. Two-block departures
                # can recur. Keep at most the remaining distinct labels.
                older = min(d2,q-n-j-d1)
                # Above q=12 keep the radius-two option for every recent
                # ring departure. This still never touches cooled labels.
                shared = min(d,j) if q<=12 else (d if b>=2 else 0)
                key = (k,d,d1,older,shared,s1)
                v[key] += w*p
        v = Counter({k:up(x,S*S) for k,x in v.items()})
        if verbose:
            print(b,len(group),len(v),float(F(sum(v.values()),S)),flush=True)
    return F(sum(v.values())+omitted,S)


def costs(q,power,x):
    assert 8 <= power <= 16
    # Pointwise upper envelopes for (r-c)+ and min(r,c)^2.
    c = F(cut,R**10)
    a = F(8*(power-8)**(power-8),power**power)
    a *= 8**7 * c**(8-power)
    y = c**(16-power)
    def upper(z):
        return F(root(z.numerator*S**8,z.denominator,8),S)
    return weight(q)*x*upper(a)/P_ROOM,weight(q)*x*upper(y)/(N*S_ROOM)


def direct(q):
    if q == 1:
        return F(), F()  # the one-donor pair cost is already reserved
    powers = (12,13,14) if q<=12 else (13,)
    return tuple(map(min, zip(*(costs(q,p,moment(q,p)) for p in powers))))


def main():
    assert [atom(i,1) for i in range(16)] == [0]*10+[32]+[16]*4+[15]
    assert [atom(i,2) for i in range(16)] == [0]*9+[64,32]+[16]*4+[15]
    assert all(atom(i,2)<=15 for i in range(15,50))
    assert hazard(1,2) == 0
    assert choices(1,0,1,1,5)[1] == S*15*(15+64)//65536
    rows = []
    path = diag = F()
    print("Direct only. Excludes virtual witnesses and different targets.")
    for q in range(1,33):
        p,d = direct(q)
        if q==11:
            assert p < F(74,1000) and d < F(46,1000)
        rows.append(dict(q=q,path_ratio=str(p),diagonal_ratio=str(d)))
        print(f"{q:2} {float(p):.12g} {float(d):.12g}",flush=True)
        path += p
        diag += d
    print("Sum / room",float(path),float(diag))
    if "--write" in sys.argv:
        target = Path(__file__).resolve().parents[1]/"audit"/"water_cohorts.json"
        target.write_text(json.dumps(rows,indent=2)+"\n")


if __name__ == "__main__":
    main()
