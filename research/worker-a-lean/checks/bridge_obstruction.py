"""Exact, failing price checks for the pinned bridge. No path estimates."""
import ast
from fractions import Fraction as F
from math import perm
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[3]
T = ROOT / "submission/ShrincsGolfCandidate/Match/Tapered"
renewal = (T / "RenewalTransfer.lean").read_text()
caps = ast.literal_eval(re.search(r"def K_uni_ub : List Nat := (\[.*?\])", renewal)[1])
assert len(caps) == 80
assert "(K_uni_ub.set 8 (K_uni_ub.getD 10 0)).set 9 (K_uni_ub.getD 10 0)" in (T / "CodeWQ10.lean").read_text()
caps[8] = caps[9] = caps[10]
loads = [4,8,*range(11,33),34,36,40,48,64,80]
assert len(loads) == 30

def price(q,t):
    n = 2**(11+t)
    return perm(q,3) * F(7,2) * F((n+2202)//2203, n)**3

def row(q):
    cap = F(caps[q-1],10**42)
    first = price(q,0)
    cascade = sum(price(q,t) for t in range(1,38))
    deep = 66090 * F(107,500) * perm(q,11) * F(40,9*2048)**11
    assert first > 10**15*cap and cascade >= price(q,1) > 10**15*cap
    assert (q < 11 and deep == 0) or deep > 10**14*cap
    if q == 11:
        assert cap == F(73377005,10**42) and first == F(6930,17179869184)
        assert first > 10**27*cap
    return dict(q=q, cap=str(cap), regularCascadePrice0=str(first),
                ringCombCascadeExact=str(cascade), deepTightBound=str(deep),
                first_over_cap=str(first/cap), original_premises_feasible=False)

if __name__ == "__main__":
    data = dict(pin="1ac9424bdae43288fdb2a98ee8e241dbab2dc462",
                status="obstruction to MeanBridge.rowMean_of_bounds only",
                loads=[row(q) for q in loads])
    Path("bridge_obstruction_30.json").write_text(json.dumps(data, indent=2)+"\n")
    print("All 30 pinned bridge budgets fail. RowMean remains open.")
