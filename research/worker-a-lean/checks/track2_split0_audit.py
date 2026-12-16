"""Replay Track 2 receipts and test fixed-geometry Split-0 positivity.

Run on Python 3.10+ with NumPy, from the pinned Track 2 research checkout.
This does not rerun the C++ transfer or recompute a native Water bound.
"""
from fractions import Fraction as F
import json
from pathlib import Path

import numpy as np

from water_contact import N as R, unit, words
from word_profiles import profile, ranks, signature
from water_fixed import M

AUDIT = Path(__file__).resolve().parents[1] / "audit"


def load(name):
    return json.loads((AUDIT / name).read_text())


def q11():
    row = next(r for r in load("window_transfer.json")["grouped"] if r["q"] == 11)
    base = next(r for r in load("cohort_transfer.json") if r["q"] == 11)
    cap = F(next(r for r in load("mean_all30.json") if r["q"] == 11)["cap"])
    labels = (
        "control", "quiet_direct", "quiet_total", "quiet_marked",
        "active_direct", "active_total", "active_marked",
    )
    control, d, x, m, e, y, z = map(F, row["parts"])
    assert control == F(base["parts"][0])
    assert control * F(9999, 10000) <= d + e
    assert 0 <= d <= x and 0 <= e <= y and min(m, z) >= 0
    terms = {"sum_totals": x + y, "control_plus_marks": control + m + z,
             "cohort_upper": F(base["coverage"])}
    total = min(terms.values())
    assert (total, min(total, m + z, F(base["marked"]))) == (
        F(row["coverage"]), F(row["marked"])
    )
    print("q=11 archived bucket endpoints (exact; in cap units)")
    for k, v in zip(labels, map(F, row["parts"]), strict=True):
        print(k, v, "cap units", f"{float(v / cap):.12g}")
    print("selected", min(terms, key=terms.get), "active share", str(y / (x + y)))
    print("intersections in cap units",
          {k: f"{float(v / cap):.12g}" for k, v in terms.items()})


def zero_split0():
    """A best-case accounting edit, not a lower bound on actual Water."""
    print("q; original; after replacing only split 0 with zero; slack in early min; minimum zeroed split caps")
    for r in load("joint_rooms.json")["loads"]:
        if r["q"] not in range(5, 9):
            continue
        p = F(r["pair_ratio"])
        h = list(map(F, r["early_bounds"]))
        c = r["components"]
        early = F(c["early"])
        rest = sum(h[1:])
        # E_old = min(sum(h), the unchanged union cap).
        # min(rest, E_old) is exactly E_new, regardless of which term won.
        new_early = min(rest, early)
        non_early = F(c["diagonal"]) + F(c["late"])
        assert p <= early + non_early
        after = min(p, new_early + non_early)
        assert early <= rest and after == p > 1
        rest_all = sum(h)
        for removed, cap in enumerate(sorted(h, reverse=True), 1):
            rest_all -= cap
            if rest_all + non_early < 1:
                break
        else:
            raise AssertionError("unchanged non-early charges already exceed one")
        print(r["q"], f"{float(p):.12g}", f"{float(after):.12g}",
              f"{float(rest-early):.12g}", removed)


def unm_readers(cols):
    return {j for mask, ds in cols if not mask for j in ds}


def expected_rank(cols):
    return sum(r * p for r, p in ranks(*signature(cols)).items())


def early_no_wrap():
    # i=0..9 reads the sibling after appending a bit, at depth i+2.
    # Up to depth 11 the ring reduction is the identity. Flipping the
    # low bit leaves the leading bit unchanged, on all raw prefixes.
    checks = 0
    for depth in range(2, 12):
        for p in range(1 << depth):
            sib = (p ^ 1) % M
            assert sib == p ^ 1 and sib >> (depth - 1) == p >> (depth - 1)
            checks += 1
    return checks


def fixtures():
    # Position-only fixtures. Targets have opposite first bits, but
    # become the same normalized prefix once a multiple of M is reached.
    x, y = 0, M << 38
    assert x >> 49 != y >> 49
    print("no-wrap sibling checks", early_no_wrap())
    print("q; early products by block; shared readers at later convergent block")
    for q in range(5, 9):
        donors = [x, y] + [(1 << 48) + (k << 40) for k in range(q - 2)]
        for direct in (False, True):
            a, b = profile(x, donors, direct), profile(y, donors, direct)
            early = []
            for k in range(2):
                i = k * 5
                aa, bb = a[i:i+5], b[i:i+5]
                assert unm_readers(aa).isdisjoint(unm_readers(bb))
                early.append(expected_rank(aa) * expected_rank(bb))
            assert all(g > 0 for g in early)
            aa, bb = a[15:20], b[15:20]
            assert aa == bb
            assert unm_readers(aa) == {0, 1}
            assert all(not mask and ds == (0, 1) for mask, ds in aa)
            # Same random maximum-depth vector on both sides. Independently
            # enumerate the two 1190-way source words with the native LUT.
            limits = np.maximum((words + 1)[:, None, :], (words + 1)[None, :, :])
            gain = unit[tuple(np.moveaxis(limits, -1, 0))]
            joint = F(int((gain * gain).sum()), R * R)
            marginal = F(int(gain.sum()), R * R)
            assert marginal == expected_rank(aa)
            assert joint > marginal**2
            if not direct:
                print(q, list(map(str, early)), sorted(unm_readers(aa)),
                      "joint/marginal-product", str(joint / marginal**2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    q11()
    zero_split0()
    fixtures()
