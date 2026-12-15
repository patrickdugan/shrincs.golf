"""Independent integer checks for the histogram endpoints and fixed budget terms."""
from ast import literal_eval
from fractions import Fraction
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1]
candidate = lean.parents[1] / "submission/ShrincsGolfCandidate/Match/Tapered"
roots = (lean/"WaterRoots.lean").read_text()
water = (lean/"WaterBudget.lean").read_text()
renewal = (candidate/"RenewalTransfer.lean").read_text()
q10 = (candidate/"CodeWQ10.lean").read_text()

def vector(source, name):
    return literal_eval(re.search(r"def "+name+r" : List Nat := (\[.*?\])", source, re.S)[1])

def verify(name, d, cap, count):
    seeds = vector(roots, name)
    assert len(seeds) == d
    values = []
    for k in range(count):
        n = seeds[k % d] >> (k // d)
        assert n**d * 2**k <= cap**d < (n+1)**d * 2**k
        values.append(n)
    print(f"{name} verified all {count} brackets with {d} roots")
    return values

path = verify("pathRoots", 32, 1190**10, 3270)
pair = verify("pairRoots", 16, 1190**2, 327)
cut = int(re.search(r"def waterCut : ℕ := (\d+)", (candidate/"CodeWCovFrontier.lean").read_text())[1])
assert path[764] == cut
assert [k for k,x in enumerate(path) if x > cut] == list(range(764))
assert pair[-1] == 1
weights = vector(renewal, "pwM_ub")
caps = vector(renewal, "K_uni_ub")
assert len(weights) == len(caps) == 80
over = int(re.search(r"def over80 [^\n]*\n  if weak then \d+\n  else (\d+)", q10)[1])
fixed = sum(Fraction(1001 * weights[i] * caps[i], 1000 * 2**180 * 10**42)
            for i in range(32, 80)) + Fraction(over, 2**180 * 10**42)
budget = Fraction(164, 10**37)
def read(name):
    return int(re.search(r"def "+name+r" : ℕ := (\d+)", water)[1])
assert read("tail") == fixed*1000*2**180*10**42
assert read("pathRoom") == (budget-fixed)*1000*2**180*10**42
routes = 2**50 * 1190**10
pairCost = Fraction(1001*weights[0], 1000*2**180*routes**2)
pairBudget = Fraction(405, 10**59)
assert 0 < fixed < budget and 0 < pairCost < pairBudget
print(f"path q >= 33 consumes {float(fixed/budget):.12%} of the budget")
print(f"pair q = 1 consumes {float(100 * pairCost/pairBudget):.12e}% of the budget")
print("Both inequalities for q = 2..32 remain open.")
