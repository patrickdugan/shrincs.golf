"""Direct joint CDF for arbitrary fixed target paths and depth ceilings.
All probability calculations use integers or fractions. Python 3.10+.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")
M = 2203
R = 1190
ALL = 2**50 * R**10


@cache
def allowed(bounds):
    # Count 5-tuples of nonnegative depths summing to 12. Each
    # coordinate has the strict upper bound supplied by its corner.
    p = [1] + [0] * 12
    for b in bounds:
        p = [sum(p[max(0, j - b + 1) : j + 1]) for j in range(13)]
    return p[12]


def points(t):
    assert 0 <= t < 2**50
    return tuple((t >> (49 - i)) % M for i in range(50))


def limits(req):
    # At layer i the normalized coordinate is the integer represented
    # by the first i+1 bits, modulo M. Thus left and right children
    # are 2*z and 2*z+1. At layer 49 there is a terminal reader only.
    slot = [{} for _ in range(50)]
    for t, corner in req:
        x = points(t)
        assert len(corner) == 50 and all(0 <= b <= 7 for b in corner)
        for i, b in enumerate(corner):
            if b == 7:
                continue
            u = x[49] if i == 49 else (2 * x[i] + 1 - ((t >> (48 - i)) & 1)) % M
            slot[i][u] = min(slot[i].get(u, 7), b)
    return slot


def run_block(law, block, slot):
    # The conditional distribution of an off-target position is
    # propagated, never reinitialized. At block boundaries a fresh
    # word is used. Within a block both targets constrain the SAME word.
    start = 5 * block
    d = {(p, ()): c for p, c in law.items()}
    for i in range(start, start + 5):
        nxt = defaultdict(int)
        for (v, bs), c in d.items():
            if i == 49:
                b = slot[i].get(v, 7)
                if b:
                    nxt[v, bs + (b,)] += c
                continue
            left = 2 * v % M
            right = (left + 1) % M
            for w, u in [(left, right), (right, left)]:
                if w in slot[i]:
                    continue
                b = slot[i].get(u, 7)
                if b:
                    nxt[w, bs + (b,)] += c
        d = nxt
    out = defaultdict(int)
    for (p, bs), c in d.items():
        a = allowed(bs)
        if a:
            out[p] += a * c
    return out


def one_direct(req):
    slot = limits(req)
    law = {0: 1, 1: 1}
    for i in range(10):
        law = run_block(law, i, slot)
    return sum(law.values())


def corner_law(req, q):
    return F(one_direct(req), ALL) ** q


def at_index(l, v):
    n = 2 ** (l + 1)
    return F((n + M - 1 - v) // M, n)


def after(l, v, k, w):
    # Exact free-bit propagation. Works even when l=k and for wraps.
    assert k >= l
    n = 2 ** (k - l)
    r = (w - n * v) % M
    return F((n + M - 1 - r) // M, n)


def first_contacts(req):
    # Count independent donor prefixes at their first approach to
    # either target. This intentionally counts a shared approach once.
    # The denominator at i is 2^(i+1), including the root.
    paths = [points(x) for x in req]
    hist = {}
    for i in range(50):
        reach = set()
        for x in paths:
            if 10 <= i < 49:
                reach.update((x[i] + d) % M for d in (0, 1101, 1102))
            else:
                reach.add(x[i])
        for v in sorted(reach):
            prob = at_index(i, v) - sum(
                (p * after(j, u, i, v) for (j, u), p in hist.items() if j < i), F()
            )
            assert prob >= 0 and (prob * 2 ** (i + 1)).denominator == 1
            if prob:
                hist[i, v] = prob
    return hist


def virtual_rays(i, v):
    # Necessary witnesses for a known node without an on-path donor.
    # In the binary prefix both children must also be virtual. Take one.
    while i < 10:
        i += 1
        v = 2 * v
    left = []
    right = []
    a = b = v
    for j in range(i, 49):
        # For the left child 2*a, the other parent is a - inv2.
        # For the right child 2*b+1, it is b + inv2.
        left.append((j, (a - 1102) % M))
        right.append((j, (b + 1102) % M))
        a = 2 * a % M
        b = (2 * b + 1) % M
    return left, right


@cache
def ray_price(i, v):
    left, right = virtual_rays(i, v)
    same = F()
    distinct = F()
    for j, a in left:
        for k, b in right:
            distinct += at_index(j, a) * at_index(k, b)
            if j <= k:
                same += at_index(j, a) * after(j, a, k, b)
            else:
                same += at_index(k, b) * after(k, b, j, a)
    return same, distinct


def cdf_bounds(req, q):
    # If a direct corner passes and a combined one fails, one of the
    # tested sibling nodes is virtual. All donors apart from the one
    # or two witnesses must still pass the direct test.
    assert q >= 1
    p = F(one_direct(req), ALL)
    a = b = F()
    for l, us in enumerate(limits(req)[:49]):
        for u in us:
            same, diff = ray_price(l + 1, u)
            a += same
            b += diff
    cost = q * a * p ** (q - 1)
    if q >= 2:
        cost += q * (q - 1) * b * p ** (q - 2)
    return max(F(), p**q - cost), p**q


def flat(i, b):
    return tuple(b if j == i else 7 for j in range(50))


def check_approach(ts, hist):
    # Independent forward DP. Zero surviving mass at the contact set
    # before using another bit. Compare against renewal subtraction.
    paths = [points(t) for t in ts]
    law = {0: 1, 1: 1}
    for i in range(50):
        contact = set()
        for x in paths:
            contact.add(x[i])
            if 10 <= i < 49:
                contact.add((x[i] + 1102) % M)
                contact.add((x[i] - 1102) % M)
        seen = {v: F(c, 2 ** (i + 1)) for v, c in law.items() if v in contact}
        ref = {v: c for (j, v), c in hist.items() if i == j}
        assert seen == ref
        alt = defaultdict(int)
        for v, c in law.items():
            if v in contact:
                continue
            alt[2 * v % M] += c
            alt[(2 * v + 1) % M] += c
        law = alt
    assert F(sum(law.values()), 2**51) + sum(hist.values(), F()) == 1


def exhaustive_suffix(req):
    # Independent comparison for the last block. Each starting index
    # has an exact multiplicity among 46-bit prefixes. Only a handful
    # of prefixes and four-bit tails impose depth restrictions.
    assert all(all(b == 7 for b in c[:45]) for _, c in req)
    words = [w for w in product(range(7), repeat=5) if sum(w) == 12]
    result = 0
    for pos in range(M):
        multiplicity = ((1 << 46) + M - 1 - pos) // M
        for tail in range(16):
            d = (pos << 4) + tail
            constraints = set()
            rejected = False
            for t, c in req:
                for i in range(45, 49):
                    if c[i] == 7:
                        continue
                    s = ((t >> (48 - i)) ^ 1) % M
                    donor = d >> (48 - i)
                    if donor % M == s:
                        rejected = True
                    if (donor ^ 1) % M == s:
                        constraints.add((i - 45, c[i]))
                if c[49] < 7 and d % M == t % M:
                    constraints.add((4, c[49]))
            if rejected:
                continue
            count = (
                R
                if not constraints
                else sum(all(w[i] < b for i, b in constraints) for w in words)
            )
            result += multiplicity * count
    return result * R**9


def tests():
    assert allowed((7,) * 5) == R
    assert allowed((0, 7, 7, 7, 7)) == 0
    # Exhaust the five-bit first block. Check each of 1,190 words.
    words = [w for w in product(range(7), repeat=5) if sum(w) == 12]
    assert len(words) == R
    x = 0
    y = 1 << 44
    req = [(x, (7, 7, 5, 6, 7) + (7,) * 45), (y, (7, 6, 7, 2, 7) + (7,) * 45)]
    got = one_direct(req)
    ok = 0
    for d in range(64):
        for w in words:
            good = True
            for t, corner in req:
                for i in range(5):
                    if corner[i] == 7:
                        continue
                    sibling = (t >> (48 - i)) ^ 1
                    dc = d >> (4 - i)
                    if dc == sibling or (dc ^ 1) == sibling and w[i] >= corner[i]:
                        good = False
                        break
                if not good:
                    break
            ok += good
    assert got == ok * 2**44 * R**9
    print("prefix joint CDF", F(got, ALL))
    for t in (0, 975, 2**50 - 1):
        assert one_direct([(t, (7,) * 50)]) == ALL
        assert 0 < one_direct([(t, (0,) * 50)]) < ALL // 2
        for i in (0, 9, 10, 34, 48, 49):
            # At corner zero, a donor fails if it can supply either
            # child. At the terminal only equality counts.
            x = points(t)[i]
            p = at_index(i, x)
            if 10 <= i < 49:
                v = (x + (1 - 2 * ((t >> (48 - i)) & 1)) * 1102) % M
                p += at_index(i, v)
            assert F(one_direct([(t, flat(i, 0))]), ALL) == 1 - p
    for ts in [(0,), (0, 975), (0, 2**50 - 1)]:
        hist = first_contacts(ts)
        check_approach(ts, hist)
        p = sum(hist.values(), F())
        assert p <= 1
        print("first approach", ts, len(hist), float(p))
    req = [(975, (7,) * 45 + (5, 6, 4, 7, 6)), (974, (7,) * 45 + (4, 5, 7, 6, 4))]
    assert exhaustive_suffix(req) == one_direct(req)
    assert exhaustive_suffix([req[0]]) == one_direct([req[0]])
    a, b = cdf_bounds(req, 11)
    assert F(97588, 100000) < a < b < F(97620, 100000)
    print("q=11 true joint CDF bracket for suffix test", float(a), float(b))
    assert corner_law([req[0], req[0]], 11) == corner_law([req[0]], 11)
    print("exact direct CDF checks passed")


if __name__ == "__main__":
    tests()
