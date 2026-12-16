"""Replay the all-early clipped second-moment envelope at a pinned head."""
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path

AUDIT = Path(__file__).resolve().parents[1] / "audit"


def graph_check():
    # Arbitrary symmetric early-pair mask (diagonal excluded).
    e = list(combinations(range(4), 2))
    checks = tight = 0
    for u in product(range(4), repeat=4):
        k = sum(a != 0 for a in u)
        degree = max(k - 1, 0)
        squares = sum(a*a for a in u)
        for mask in range(1 << len(e)):
            pair = sum(2*u[i]*u[j] for b, (i,j) in enumerate(e) if mask >> b & 1)
            assert pair <= degree * squares
            checks += 1
            tight += pair == degree * squares and pair > 0
    assert checks == 16384 and tight > 0
    print("graph fixtures", checks, "nonzero equality cases", tight)


def run():
    rows = json.loads((AUDIT / "joint_rooms.json").read_text())["loads"]
    print("q; old; revised; moment-only early; strict diagonal target; direct diagonal; largest support cap allowing pass")
    changed = 0
    old_values, revised = [], []
    for r in rows:
        old = F(r["pair_ratio"])
        c = r["components"]
        if not c:
            old_values.append(old)
            revised.append(old)
            continue
        q = r["q"]
        k = int(c["whole"])
        d, t, e = (F(c[name]) for name in ("diagonal", "late", "early"))
        assert k > 0 and 0 <= d <= F(r["witness_diagonal_ratio"])
        assert old <= d + t + e
        moment = (k - 1) * d
        new = min(old, d + t + moment)
        old_values.append(old)
        revised.append(new)
        changed += new < old
        if q in range(4, 12):
            # This is a sufficient target with this K and the current late charge.
            target = (1 - t) / k if t < 1 else F(0)
            cap = (1-t) / d if t < 1 and d else F(0)
            strict_integer = max(0, (cap.numerator-1)//cap.denominator)
            print(q, *(f"{float(x):.12g}" for x in (
                old, new, moment, target, F(r["direct_diagonal_ratio"])
            )), strict_integer)
    print("loads improved", changed)
    print("aggregate before", f"{float(sum(old_values)):.12g}",
          "after", f"{float(sum(revised)):.12g}")
    assert changed > 0
    assert all(revised[q-1] > 1 for q in range(5, 9))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    graph_check()
    run()
