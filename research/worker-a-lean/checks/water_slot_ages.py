"""Use the full age schedule before summing a selected interaction."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import sys

from water_cohorts import atom, S, costs, score, up, choices, kernel
from water_bin_kernel import distribution


def schedules(ago, radius, t):
    return tuple(tuple(atom(5*ago+u-i-1,radius) for u in range(t)) for i in range(5))


@cache
def slot_kernel(n,t,power):
    # Exact five-coordinate distribution with the first interaction
    # pinned to one slot. Never condition on preceding misses.
    by_slot = []
    for i in range(t):
        law = distribution(n,1,tuple(int(i==u) for u in range(t)),0,
                           range(n+2) if t==5 else (0,),selected=True)
        by_slot.append({k:up(sum(a*b for a,b in zip(row,score(power))),S)
                        for k,row in law.items()})
    out = []
    for k in by_slot[0]:
        def pay(h):
            return sum(w*column[k] for w,column in zip(h,by_slot))
        def best(ago,radius):
            return max(map(pay,schedules(ago,radius,t)))
        cold = pay((15,)*t)
        warm = max(cold,best(3,2))
        ordinary = best(2,1)
        shared = best(2,2)
        assert warm <= pay((32,)*t) and ordinary <= pay((32,)*t)
        assert ordinary <= shared <= pay((64,)*t)
        if warm:
            out.append((k,cold,warm,ordinary,shared))
    return out


def moment(q,power):
    v = Counter({(n,q-n,0,0):comb(q,n)*(S >> q) for n in range(q+1)})
    omission = 0
    for b in range(10):
        t = 4 if b==9 else 5
        result = Counter()
        group = Counter()
        for (n,d1,d2,d3),w in v.items():
            if w<=1<<30:
                omission += w
                continue
            cold = q-n-d1-d2-d3
            assert cold>=0
            # Block 0 and 1 departures have displacement one.
            shared = d2 if b>=4 else 0
            rates = choices(cold,d3,d2,shared,t) if b>=2 else (S,)
            for j,r in enumerate(rates):
                if j==1:
                    if w*r <= S*(1<<30):
                        omission += up(w*r,S)
                        continue
                    older = min(d2,q-n-1-d1)
                    for k,f,a,x,y in slot_kernel(n,t,power):
                        p = cold*f+d3*a+(d2-shared)*x+shared*y
                        result[k,n+1-k,d1,older] += w*p*3*(S >> 16)
                elif w*r <= S*(1<<30):
                    omission += up(w*r,S)
                else:
                    group[n,j,d1,d2] += w*r
        for (n,j,d1,d2),w in group.items():
            older = min(d2,q-n-j-d1)
            for k,p in kernel(n,j,t,power):
                result[k,n+j-k,d1,older] += w*p
        v = {k:up(w,S*S) for k,w in result.items()}
    return F(sum(v.values())+omission,S)


def main():
    assert all(not any(h) for h in schedules(1,2,5))
    assert schedules(2,1,5)[0] == (0,32,16,16,16)
    assert schedules(2,2,5)[0] == (64,32,16,16,16)
    assert schedules(3,2,5)[-1] == (32,16,16,16,16)
    folder = Path(__file__).resolve().parents[1]/"audit"
    old = json.loads((folder/"water_cohorts.json").read_text())
    rows = []
    p = d = F()
    for q,item in enumerate(old,1):
        assert q==item['q']
        a,b = costs(q,13,moment(q,13)) if q>1 else (F(),F())
        a = min(a,F(item["path_ratio"]))
        b = min(b,F(item["diagonal_ratio"]))
        rows.append(dict(q=q,path_ratio=str(a),diagonal_ratio=str(b)))
        print(q,float(a),float(b),flush=True)
        p += a
        d += b
    assert len(rows)==32
    print('Direct totals',float(p),float(d))
    if "--write" in sys.argv:
        (folder/"water_slot_ages.json").write_text(json.dumps(rows,indent=2)+"\n")
    return 0 if max(p,d)<F(4,5) else 1


if __name__=="__main__":
    sys.exit(main())
