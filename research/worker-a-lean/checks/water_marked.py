"""Joint upper estimates for virtual marks, direct bins and partner splits."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
import json
import sys

from water_cohorts import up, score, costs, S, distribution
from water_virtual_tail import WIDTH, HALF, M, SCALE, move, upper_power, score as points
from water_windows import sites

POWER = 13
EXPONENT = 4
BONUS = 6


@cache
def weighted(n,j,t):
    levels = range(n+j+1) if t==5 else (0,)
    data = distribution(n,j,(1,)*t,BONUS,levels,selected=True,splits=t==5)
    def integral(row):
        return up(sum(a*b for a,b in zip(row,score(POWER))),S)
    return [(k,tuple(map(integral,v if t==5 else [v])))
            for k,v in data.items() if any(v[0] if t==5 else v)]

# A single factor per layer absorbs the weighted cost of all silent gaps.
BASE = F(1034,1000)


def intervals(radius):
    """Fresh displacement bounds weighted by all witness scores to date."""
    inc = [upper_power(EXPONENT*points(i))-SCALE for i in range(M)]
    assert not inc[0]
    history = []
    total = SCALE
    for d in range(49):
        n = 1 << d
        # The initial displacement is +radius. Reflection gives -radius.
        if d <= 10:
            w = [0]*M
            for j in range(1-n,n):
                w[(radius*n+j)%M] = SCALE//n
        else:
            w = [up(SCALE*up(n,M),n)]*M
        extra = 0
        for gap,prev in enumerate(reversed(history),1):
            if gap <= 10:
                w = [u+v for u,v in zip(w,move(prev,gap))]
            else:
                size = 1 << gap
                extra += up(sum(prev)*up(size,M),size)
        w = [u+extra for u in w]
        delta = [up(u*v,SCALE) for u,v in zip(w,inc)]
        history.append(delta)
        total += sum(delta)
        scale = SCALE*BASE**(d+1)
        assert total <= scale, (radius,d,F(total,SCALE))
        mass = max(w[i]+delta[i] for i in (HALF,M-HALF))
        if (radius+1)*n-1 < M//2:
            assert mass == 0
        yield up(32768*mass*scale.denominator,scale.numerator)


@cache
def atoms():
    a,b = (tuple(intervals(r)) for r in (1,2))
    assert not any(a[:10]) and not any(b[:9])
    # Three-block exits have >= 10 fresh bits, and all older ones >= 15.
    old = max(a[15:]+b[15:])
    warm = max(a[9:]+b[10:])
    young = max(warm,b[9])
    return old,warm,young


@cache
def mix(cold,recent,shared,t):
    v = [1]
    for n,h in zip((cold,recent,shared),atoms()):
        assert n>=0
        for _ in range(n):
            v.append(0)
            for j in reversed(range(1,len(v))):
                v[j] += 3*t*h*v[j-1]
    return tuple(up(x*S,65536**j) for j,x in enumerate(v))


def partner_counts(q):
    # After the split bit is specified, bound suffix multiplicity for
    # every fixed donor family. Each positive partner passes every known
    # checkpoint. No resampling of donor paths or words is involved.
    known = sites(q)
    tail = {49:1}
    for h in reversed(range(49)):
        tail[h] = min(1 << (49-h), min(tail[k]*known[k]*up(1 << (k-h),M)
                                      for k in range(max(10,h+1),50)))
    return tuple(tail[h] for h in range(46))


def evaluate(q):
    if q==1:
        return (F(),)*3
    debt = WIDTH-max(sites(q).values())
    assert BONUS**WIDTH <= 1 << (debt*EXPONENT)
    tail = partner_counts(q)
    # The second coordinate is ten times the weighted number of early
    # partners, plus 10 for the diagonal and 15*21 for late partners.
    v = {}
    for n in range(q+1):
        x = comb(q,n)*(S >> q)
        v[n,q-n,0,0] = (x,x*(10*tail[0]+325))
    lost = 0
    @cache
    def integrated(n,j,b):
        t = 4 if b==9 else 5
        return [(k,c[0],10*sum(w*u for w,u in zip(c[1:],tail[5*b+1:])))
                for k,c in weighted(n,j,t)]
    for b in range(10):
        t = 4 if b==9 else 5
        col = defaultdict(int)
        pairs = defaultdict(int)
        # A suffix bound for any pruned partial history, including all
        # extra masks. It dominates both the counted and uncounted law.
        top = F(BONUS+1,BONUS)**5 * (1+F(15*max(atoms()),65536))**q
        group = defaultdict(int)
        other = defaultdict(int)
        lost = up(lost*top.numerator,top.denominator)
        discarded = 0
        for (n,d1,d2,d3),(x,y) in v.items():
            shared = d2 if b>=4 else 0
            rates = mix(q-n-d1-d2-d3,d2+d3-shared,shared,t) if b>=2 else (S,)
            for j,w in enumerate(rates):
                if x*w < S*(1<<18):
                    discarded += x*w
                    continue
                key = (n,j,d1,d2)
                group[key] += x*w
                other[key] += y*w
        bonus = F(BONUS+1,BONUS)**5
        lost += up(discarded*bonus.numerator,S*bonus.denominator)
        for (n,j,d1,d2),x in group.items():
            y = other[n,j,d1,d2]
            for k,c,d in integrated(n,j,b):
                key = (k,n+j-k,d1,min(d2,q-n-j-d1))
                col[key] += x*c
                pairs[key] += y*c + x*d
        v = {k:(up(x,S*S),up(pairs[k],S*S)) for k,x in col.items()}
    integrated.cache_clear()
    growth = BASE**(49*q)
    factor = F(up(growth.numerator*S,growth.denominator),S*S)
    a = (sum(x for x,y in v.values())+lost)*factor
    b = (sum(y for x,y in v.values())+lost*(325+10*sum(tail)))*factor/10
    p,d = costs(q,POWER,a)
    pair = costs(q,POWER,b)[1]
    assert d <= pair
    return p,pair,d


def main():
    print("Weighted atoms (units of 1/32768)",atoms())
    print(" q     path/room       pair/room       diagonal/room")
    if "--precompute" in sys.argv:
        from concurrent.futures import ThreadPoolExecutor
        from water_bin_kernel import native
        native()
        def warm(size):
            for j in range(size+1):
                for t in (4,5):
                    weighted(size-j,j,t)
        with ThreadPoolExecutor(3) as pool:
            list(pool.map(warm,range(32,-1,-1)))
    rows = []
    path = pair = F()
    for q in range(1,33):
        a,b,c = evaluate(q)
        rows.append(dict(q=q,path_ratio=str(a),pair_ratio=str(b),diagonal_ratio=str(c)))
        print(f"{q:2} {float(a):15.8g} {float(b):15.8g} {float(c):15.8g}",flush=True)
        path += a
        pair += b
    print("Sums / rooms",float(path),float(pair))
    if "--write" in sys.argv:
        fn = Path(__file__).resolve().parents[1]/"audit"/"water_marked.json"
        fn.write_text(json.dumps(rows,indent=2)+"\n")
    ok = path<1 and pair<1
    print("Joint gate", "PASS" if ok else "OPEN")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
