"""Combine the mean and marked water estimates on the same coverage ranks."""
from fractions import Fraction as F
from pathlib import Path
import json
import sys

from mean_all30 import caps
from water_cohorts import weight, cut, R, P_ROOM, S_ROOM, N
from water_marked import partner_counts

AUDIT = Path(__file__).resolve().parents[1]/"audit"


def main():
    prices = json.loads((AUDIT/"mean_all30.json").read_text())
    marked = json.loads((AUDIT/"water_marked.json").read_text())
    limits = caps()
    assert [x["q"] for x in prices] == list(limits)
    assert [x["q"] for x in marked] == list(range(1,33))
    mean = {}
    for x in prices:
        q = x["q"]
        m = sum(F(x[k+"_upper"]) for k in ("direct","local","deep"))
        assert m == F(x["total_upper"]) == limits[q]*F(x["total_ratio"])
        mean[q] = m
    # Ten path bins inflate the true rank product by at most 2^(10/32).
    # Late pair rounding costs at most 2^(1/16) on the last two words.
    A = F(5,4)
    B = F(21,20)
    c = F(cut,R**10)
    assert A**32 >= 2**10 and B**16 >= 2 and c<1
    rows = []
    path = pair = F()
    print(" q   mean load      path/room       pair/room")
    for x in marked:
        q = x["q"]
        # Couple independent histories by adding donors. Only the actual
        # single-target coverage is compared across different loads.
        m,k = min((m,k) for k,m in mean.items() if k>=q)
        m *= weight(q)
        partners = sum(partner_counts(q))
        # Heavy uses max(A*r-c,0) <= (A-c)*r. A clipped diagonal costs
        # <= A*c*r. For early partners use x*y <= x*c and count positive
        # partners at each split. For late partners use capped AM-GM.
        p = min(F(x["path_ratio"]),m*(A-c)/P_ROOM)
        s = min(F(x["pair_ratio"]),m*c*(A+partners+15*B)/(S_ROOM*N))
        assert 0 <= p and 0 <= s
        rows.append(dict(q=q,mean_load=k,path_ratio=str(p),pair_ratio=str(s)))
        print(f"{q:2} {k:8} {float(p):16.9g} {float(s):16.9g}")
        path += p
        pair += s
    water_ok = path < 1 and pair < 1
    mean_ok = sum(mean[q]<limits[q] for q in mean)
    print("Water sums / rooms",float(path),float(pair))
    print("Mean rows below cap",mean_ok,"of",len(mean))
    ok = water_ok and mean_ok==len(mean)
    print("Combined gate","PASS" if ok else "OPEN")
    if "--write" in sys.argv:
        report = dict(loads=rows,path_ratio=str(path),pair_ratio=str(pair),
                      mean_ratios={q:str(mean[q]/limits[q]) for q in mean},passed=ok)
        (AUDIT/"joint_rooms.json").write_text(json.dumps(report,indent=2)+"\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
