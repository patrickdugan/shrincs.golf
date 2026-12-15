"""Target-first occupancy bounds. Run from checks using python3 without -O."""

from fractions import Fraction as F
from functools import cache
from math import comb

import water_fixed
from water import budget, cut, fixed, pairBudget, pairCost, weights

M = 2203
C = F(cut, 1190**10)
P_ROOM = budget - fixed
S_ROOM = pairBudget - pairCost
assert P_ROOM > 0 and S_ROOM > 0


def weight(q):
    return F(1001 * weights[q - 1], 1000 * 2**180)


def pmax(l):
    # Max atom at layer l after l+1 independent bits, including the root.
    n = 1 << (l + 1)
    return F((n + M - 1) // M, n)


@cache
def cover(q, forced=None):
    # Dynamic programme over checkpoints. The state is the previous
    # checkpoint and whether we already passed the required layer.
    # At most q(50-i) known indices at layer i. Given d fresh bits,
    # a fixed index has at most ceil(2^d/M) preimages.
    costs = {-1: (F(1), ())}
    for i in range(10, 50):
        choices = []
        for j, (price, steps) in costs.items():
            if forced is not None and j < forced < i:
                continue
            n = 1 << (i - j)
            size = 1 if i == forced else q * (50 - i)
            prob = min(F(1), F(((n + M - 1) // M) * size, n))
            choices.append((price * prob, steps + (i,)))
        costs[i] = min(choices)
    return costs[49]


def cohort(q, l, k, anchor, offsets):
    # k donors on the same specified relative offset, in a set of
    # 'offsets' possible nonzero values. If anchor, a further donor is
    # on the target at that layer. Once a reference donor is fixed,
    # target index at l is forced. The other donors are independent.
    if q < k + int(anchor):
        return F(0)
    a = pmax(l)
    u = comb(q, k) * offsets * a ** (k - 1)
    if anchor:
        u *= (q - k) * a
    return min(cover(q)[0], u * cover(q, l)[0])


def bill(rows):
    hp = hs = F(0)
    for q in range(2, 33):
        sx = sum((cohort(q, *row) for row in rows(q)), F())
        # A shared pair uses the SAME donors. Condition on these first.
        # Average the independent partner target, then use symmetry.
        hp += weight(q) * sx
        hs += weight(q) * sx * 2 * cover(q)[0] * C * C
    return hp / P_ROOM, hs / S_ROOM


def rows(q):
    # In the offset convention of WATER_CONTACT, the four allowed
    # values are +2,-2,+4,-4. The first test asks for a common offset,
    # the second allows any mixture. Overlaps are intentionally paid.
    for l in range(10, 50):
        yield l, 14, False, 4
        yield l, 16, False, 4**16
    if 11 <= q <= 14:
        yield 35, q - 1, True, 2


def synchronized(q):
    if q >= 11:
        yield 35, q - 1, True, 2


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    assert M == water_fixed.M
    assert C == F(cut, water_fixed.R**10)
    for i in range(10, 50):
        assert pmax(i) == water_fixed.at_index(i, 0)
        assert pmax(i) <= F(1, 2048)
    print("q=11 unrestricted index screen", cover(11))
    print("q=11 screen with a forced index at 35", cover(11, 35))
    hp, hs = bill(synchronized)
    print("q-1 on a single side, q>=11, slot 35", float(hp), float(hs))
    assert hp < F(475, 10**8) and hs < F(107, 10**5)
    a, b = bill(rows)
    print("all charged cohorts, exact path ratio", a)
    print("all charged cohorts, exact pair ratio", b)
    print("cohort fractions", float(a), float(b))
    assert a < F(5, 10**6) and b < F(28, 10**4)
    # For every remaining history use the known-index tests only.
    # These produce sound but very loose upper bounds. Unlike the
    # exceptional cohorts, they fail the requested gate. q=1 has
    # already been deducted in S_ROOM and consumes no path excess.
    rest_path = rest_pair = F(0)
    for q in range(2, 33):
        u = cover(q)[0]
        r = weight(q) * u / P_ROOM
        t = weight(q) * (u * C) ** 2 / S_ROOM
        rest_path += r
        rest_pair += t
        print("q", q, "screen-only room fractions", float(r), float(t))
    print("all loads path upper / available", float(a + rest_path))
    print("all loads pair upper / available", float(b + rest_pair))
    print(
        "joint numerical gate",
        "PASS" if a + rest_path <= 1 and b + rest_pair <= 1 else "OPEN",
    )


if __name__ == "__main__":
    main()
