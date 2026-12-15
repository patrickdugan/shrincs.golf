"""Exact restrictions of the two profile bounds by number of single-word blocks."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
import json
import sys

from mean_all30 import BASE, M, R, build, caps, first_live, price, screens, sites


def windows(q, profiles):
    # Restrict BEFORE summing. Across a fixed virtual sibling the appropriate
    # local screen differs by layer. The deep screen is target-independent.
    ds, ls = screens(sites(q))
    costs = {k:price(v,q) for k,v in profiles["shape_counts"].items()}
    by_layer = {i: costs["quad"] + 4*costs["late"] for i in range(first_live(q),8)}
    by_layer[8] = costs["pair"]
    by_layer[9] = costs["layer10"]
    for i in range(10,47):
        by_layer[i] = costs[f"ordinary{min(9,48-i)}"]
    raw = profiles["assignment_mass_ceiling"][q]
    assert sum(by_layer.values()) == F(raw["local"])
    assert M*30*costs["deep"] == F(raw["deep"])
    local = sum(v*ls[i] for i,v in by_layer.items())
    deep = F(raw["deep"])*ds
    # MeanOneWord applied at the left endpoint of the difference.
    # One fixed block of five equal-sum digits admits just one word.
    return [(local/R**k,deep/R**k) for k in range(11)]


def main():
    with redirect_stdout(StringIO()):
        profiles = build()
    data = json.loads((BASE/"audit"/"mean_all30.json").read_text())
    rows = []
    print("Only histories with at least four single-word blocks")
    print(" q    local/cap       deep/cap     least k for restricted sum < cap")
    for old, (q,cap) in zip(data,caps().items(),strict=True):
        assert old["q"] == q and cap == F(old["cap"])
        prices = windows(q,profiles)
        assert F(old["local_upper"]) <= prices[0][0]
        assert F(old["deep_upper"]) <= prices[0][1]
        if q == 11:
            assert prices[4][1] < F(36,10**39)
        k = next((i for i,(a,b) in enumerate(prices) if a+b < cap),None)
        a,b = prices[4]
        print(f"{q:2}  {float(a/cap):13.7g}  {float(b/cap):13.7g}  {k}")
        rows.append(dict(q=q,cap=str(cap),minimum_sufficient_k=k,
                         by_minimum_words=[dict(k=i,local_ratio=str(x/cap),deep_ratio=str(y/cap))
                                           for i,(x,y) in enumerate(prices)]))
    assert len(rows) == 30
    if "--write" in sys.argv:
        (BASE/"audit"/"mean_word_rows.json").write_text(json.dumps(rows,indent=2)+"\n")
    print("The complementary fewer-word cases are still included in mean_all30.")


if __name__=="__main__":
    main()
