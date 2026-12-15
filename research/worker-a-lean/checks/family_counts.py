"""Enumerate affordable label sets for the q=11 conditional sums.
Labels are given as (level offset, slot offset). One bit marks an active
vertex. A chosen boundary pays once even when it serves two vertices.
"""
from collections import Counter
from functools import cache
from math import perm
from fractions import Fraction
from pathlib import Path
import json

@cache
def twice(bits):
    return sum(1<<(2*j) for j in range(bits.bit_length()) if bits>>j & 1)

def rows(xs):
    eligible = xs | (xs<<1)
    hit = eligible
    while True:
        nxt = twice(xs & ~hit) | (twice(xs & ~(hit>>1))<<1)
        yield hit,nxt
        if not hit:
            break
        hit = (hit-1)&eligible

@cache
def capped(k, xs, room):
    if not xs:
        return Counter({():1})
    if k == 0 or xs.bit_count()+1 > room:
        return Counter()
    out = Counter()
    for h,ys in rows(xs):
        n = h.bit_count()
        assert n + ys.bit_count() >= xs.bit_count()+1
        if n > room:
            continue
        for tail,count in capped(k-1,ys,room-n).items():
            out[(n,)+tail] += count
    return out

def simple(k, xs):
    if k == 0:
        return Counter() if xs else Counter({():1})
    if not xs:
        return Counter({():1})
    res = Counter()
    for h,ys in rows(xs):
        for tail,count in simple(k-1,ys).items():
            res[(h.bit_count(),)+tail] += count
    return res

def marginal(t):
    den = 1<<(11+t)
    return Fraction((den+2202)//2203,den)

def group(k, width, lo, t, terminal=False, q=11):
    data = capped(k,(1<<width)-1,q)
    lens, depths = Counter(),Counter()
    mass = Fraction(0)
    eligible = eligible_full = 0
    for profile, count in data.items():
        n = sum(profile)
        if n < lo or (terminal and len(profile) != k):
            continue
        lens[n] += count
        depths[len(profile)] += count
        cost = count*perm(q,n)
        for j,m in enumerate(profile):
            cost *= marginal(t+j)**m
        mass += cost
        # Mirrors MeanSeparated.cutCost. Counting these choices indicates
        # where the second bound is available. It need not be smaller.
        def applies(h):
            r = (t-1)//5
            s = (10+t+h-1+10+4)//5
            return 1 <= r and r+2 <= s and 4 <= s <= 9 and t+h <= 39 and h >= 1
        eligible += count*applies(len(profile))
        eligible_full += count*applies(k)
    return dict(depth=k,terminal=terminal, width=width, minimum=lo, t=t, count=sum(lens.values()),
                by_size=dict(sorted(lens.items())),by_depth=dict(sorted(depths.items())),
                separated_by_extent=eligible, separated_by_depth=eligible_full,
                assignment_mass_upper=str(mass))

if __name__ == "__main__":
    for k,xs in [(1,1),(2,3),(3,1),(2,15),(3,3)]:
        exact = simple(k,xs)
        for room in range(1,12):
            assert capped(k,xs,room)==Counter({s:n for s,n in exact.items() if sum(s)<=room})
    out = {"quad":group(8,4,5,0), "late":group(9,1,10,0,True),
           "pair":group(9,2,3,0), "layer10":group(9,1,2,0)}
    for t in range(1,38):
        out[f"ring_{t}"]=group(min(39-t,9),1,3,t)
    for t in range(30):
        out[f"deep_{t}"]=group(10,1,11,t,True)
    for a in ["quad","late","pair","layer10","ring_1","deep_0"]:
        print(a,out[a]["count"],out[a]["by_depth"])
    assert out["late"]["count"] == 15752 and out["deep_0"]["count"] == 9136
    rings = [obj for name,obj in out.items() if name.startswith("ring_")]
    print("Ring shape counts eligible for separated estimate by whole family depth and by actual depth",
          sum(a["separated_by_depth"] for a in rings),sum(a["separated_by_extent"] for a in rings))
    print("These coefficients exclude the conditional payoffs.")
    Path("families11.json").write_text(json.dumps(out,indent=2)+"\n")
