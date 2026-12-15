"""Exact position and word-bin bounds on portions of the water sum."""
from fractions import Fraction as F
from functools import cache
from math import comb

from water_age import M, C, P_ROOM, S_ROOM, weight, pmax, rows
from water import path, pair
from water_contact import unit, delta, bin32

R = 1190
N = 2**50
if not __debug__:
    raise RuntimeError('Run with assertions enabled.')
assert (R**32).bit_length()-1 == 326


@cache
def sites(q):
    # Bound the number of known positions for each fixed donor family.
    # See Spread.spread_wide in RingWindows.lean on the mean-table branch.
    k = {49: q}
    for i in reversed(range(10, 49)):
        best = min(M, k[i+1] + q)
        for n in range(1, min(11, 49-i)+1):
            for j in range(n+1):
                den = 2**n - k[i+n] - (2**j-1)*q
                if den > 0:
                    best = min(best, 2**n*(n-j)*q//den)
        k[i] = best
    return k


@cache
def screen(q, fixed=None):
    k = sites(q)
    costs = {-1: F(1)}
    for i in range(10, 50):
        s = 1 if fixed == i else k[i]
        costs[i] = min(price * min(F(1), F(s * ((2**(i-l)+M-1)//M), 2**(i-l)))
                       for l, price in costs.items()
                       if fixed is None or not l < fixed < i)
    return costs[49]


def event(q, l, k, anchor, offsets):
    if q < k + int(anchor):
        return F()
    p = pmax(l)
    a = comb(q, k)*offsets*p**(k-1)
    if anchor:
        a *= (q-k)*p
    return min(screen(q), a * screen(q, l))


def paid(q, family):
    return min(screen(q), sum((event(q, *r) for r in family(q)), F()))


def clusters(family):
    a = b = F()
    for q in range(2, 33):
        h = paid(q, family)
        a += weight(q)*h/P_ROOM
        b += weight(q)*2*h*screen(q)*C*C/S_ROOM
    return a, b


def tight(q):
    # Tighten both all-layer thresholds, and include the smaller
    # single-layer events. Multiple counts incur multiple charges.
    for i in range(10, 50):
        yield i, 13, False, 4
        yield i, 15, False, 4**15
    if 11 <= q <= 13:
        yield 35, q-1, True, 2
    if q == 11:
        yield 35, 9, True, 2


def prefix_probability():
    # One triple of ordered donors. The exact lower-orthant CDF of
    # the coordinatewise maximum is a cube. Difference in all five
    # directions BEFORE rounding each compatible count to a bin.
    h = [0]*327
    pm = delta(unit.astype(object)**3)
    for r, n in zip(unit.ravel(), pm.ravel()):
        assert n >= 0
        if n:
            assert r > 0
            h[bin32(int(r))] += int(n)
    assert h[0] == 7380 and sum(h) == R**3
    # Retain exactly prefixes whose first five word bins sum to
    # at most 111. Bin 112 and above plus two 326 bins cannot pay
    # path excess if the first five blocks only use this triple.
    limit = 763 - 2*326
    assert limit == 111
    v = [1] + [0]*limit
    for _ in range(5):
        v = [sum(v[i-j]*h[j] for j in range(i+1)) for i in range(limit+1)]
    return F(sum(v), R**15)


def prefix_bill():
    prob = prefix_probability()
    assert prob < F(71, 10**9)
    print("exact probability of the five-word test", prob)
    a = b = F()
    for q in range(3, 33):
        # Condition on the target. The three donors agree with
        # its first 30, 35, 46 path bits respectively. Their five
        # words are independent of those bits. No condition on
        # any remaining donors is necessary.
        u = weight(q)*q*(q-1)*(q-2)*prob/2**111
        a += u/P_ROOM
        b += 2*u*screen(q)*C*C/S_ROOM
    return a, b


def portion(q, h, f, g, t):
    # h is an upper bound on the measure of the first positive path.
    # f forced blocks on that path, g total across an early pair,
    # t forced blocks in the first nine of a late pair.
    u = weight(q)*h
    e = F(path[326*f], R**10)
    a = max(0, e-C)
    diag = min(C, e)**2 / N
    late = 15 * min(C*C, F(pair[0], R**(2*t+2))) / N
    early = min(C*C, F(1, R**g)) * screen(q)
    return u*a/P_ROOM, u*(diag + late + early)/S_ROOM


def total(f, g, t):
    return tuple(sum(x) for x in zip(*(portion(q, screen(q), f, g, t)
                                      for q in range(2, 33))))


def main():
    print("load eleven sites", [sites(11)[i] for i in (49, 38, 27, 16)])
    print("load eleven positive target screen", screen(11))
    for k in range(4, 17):
        p, s = clusters(lambda q: ((i, k, False, 4**k) for i in range(10, 50)))
        print("mixed threshold", k, "room ratios", float(p), float(s))
    p, s = clusters(rows)
    print("original clusters", float(p), float(s))
    assert p < F(31, 10**8) and s < F(21, 10**6)
    a, b = clusters(tight)
    print("tightened clusters", float(a), float(b))
    x, y = prefix_bill()
    print("prefix fractions", float(x), float(y))
    assert x < F(21, 10000) and y < F(82, 1000)
    # Different classes for path, diagonal, early and late pairs.
    # A favorable count is required only within the class charged.
    c = total(3, 0, 0)[0]
    d = total(6, 15, 6)[1]
    assert c == 0
    print("forced portions", float(c), float(d))
    print("total paid portions", float(a+x+c), float(b+y+d))
    assert a+x+c < F(9, 1000) and b+y+d < F(40, 100)
    # For each remaining term, no forced-block minimum has been
    # established. Maximize over all attainable counts including
    # zero. This gives a conservative check on the entire sum.
    for q in range(2, 33):
        v, w = portion(q, screen(q), 0, 0, 0)
        print("unconditional", q, float(v), float(w))
    v, w = total(0, 0, 0)
    hp, hs = a+x+c+v, b+y+d+w
    print("whole with paid portions", float(hp), float(hs))
    print("joint numerical gate", "PASS" if hp < 1 and hs < 1 else "OPEN")


if __name__ == "__main__":
    main()

