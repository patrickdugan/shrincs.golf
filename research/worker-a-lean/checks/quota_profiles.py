"""Integer row-profile counts and donor mass envelopes for MeanQuota.

This is an independent arithmetic diagnostic, not a Lean certificate.
Each layer uses a uniform upper envelope 1/2048 on one specified slot.
The gain of a successful history is intentionally left as a variable.
"""
from fractions import Fraction
from math import perm
from pathlib import Path
from family_counts import capped
import json

Q = 80
LOADS = [4, 8, *range(11, 33), 34, 36, 40, 48, 64, 80]
ONE = {0: 1}


def shifted_product(out, a, b):
    """out += z * a * b, with coefficient dictionaries, through degree Q."""
    for i, x in a.items():
        for j, y in b.items():
            n = i + j + 1
            if n <= Q:
                out[n] = out.get(n, 0) + x*y


def next_row(old):
    """Count completions for w consecutive active vertices.

    A chosen boundary cuts the next row into independent runs.
    The first selected boundary j leaves max(0,2*j-1) children on its
    left, and similarly for the last. Two successive selected boundaries
    at distance h leave 2*(h-1) children between them. Selecting none
    leaves one run of 2*w. The unselected boundaries separating different
    runs in this description have no direct cost. Only selected ones
    spend one label each. A positive run of width w needs at least w+1
    labels to finish, so widths at least Q can be discarded.
    """
    new, marked = {0: ONE}, {}
    for w in range(Q):
        coeff = {}
        for j in range(w+1):
            shifted_product(coeff, old.get(max(0, 2*j-1), {}),
                            old.get(max(0, 2*(w-j)-1), {}))
        for h in range(1, w+1):
            shifted_product(coeff, old.get(2*(h-1), {}), marked[w-h])
        marked[w] = coeff
        if w:
            new[w] = dict(coeff)
            for n, v in old.get(2*w, {}).items():
                new[w][n] = new[w].get(n, 0) + v
            assert all(w < n <= Q for n in new[w])
    return new


def first_live(q):
    return next(i for i in range(10) if
                i == 9 or (39-(i+2))*q + 4*q + (1 << (i+2))*q >= 2048+2*q)


def price(counts, q):
    return sum((Fraction(count*perm(q, n), 2048**n)
                for n, count in counts.items() if n <= q), Fraction())


def build():
    table = [{0: ONE}]
    for _ in range(10):
        table.append(next_row(table[-1]))

    def counts(k, w, lo, terminal=False):
        result = {}
        for n, val in sorted(table[k][w].items()):
            if n < lo:
                continue
            if terminal:
                val -= table[k-1].get(w, {}).get(n, 0)
            assert val >= 0
            if val:
                result[n] = val
        # Direct bit-level matching against the older generator at q=11.
        observed = {}
        for profile, count in capped(k, (1 << w)-1, 11).items():
            n = sum(profile)
            if n >= lo and (not terminal or len(profile) == k):
                observed[n] = observed.get(n, 0) + count
        assert {n: val for n, val in result.items() if n <= 11} == observed
        return result

    shapes = dict(quad=counts(8, 4, 5), late=counts(9, 1, 10, True),
                  pair=counts(9, 2, 3), layer10=counts(9, 1, 2),
                  deep=counts(10, 1, 11, True))
    for k in range(2, 10):
        shapes[f"ordinary{k}"] = counts(k, 1, 3)
    assert shapes["deep"][11] == 9136
    loads = {}
    for q in LOADS:
        masses = {name: price(c, q) for name, c in shapes.items()}
        # The deep gain is one telescoped endpoint difference per family.
        # Local repetitions and multiplicities match MeanQuota.localQuota.
        local = ((8-first_live(q)) * (masses["quad"] + 4*masses["late"]) +
                 masses["pair"] + masses["layer10"] +
                 sum(masses[f"ordinary{min(39-t, 9)}"] for t in range(1, 38)))
        deep = 30*2203*masses["deep"]
        loads[q] = dict(first_live=first_live(q), local=str(local), deep=str(deep))
        if q in [4, 8, 11, 16, 32, 80]:
            print(q, first_live(q), f"local {float(local):.7g} deep {float(deep):.7g}")
    return dict(shape_counts=shapes, assignment_mass_ceiling=loads)


if __name__ == "__main__":
    output = build()
    target = Path(__file__).resolve().parents[1] / "audit" / "quota_profiles.json"
    target.write_text(json.dumps(output, indent=2) + "\n")
