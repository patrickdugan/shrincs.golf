"""i.i.d. layer-zero age checks and a target-first transfer with cut capacities.

Requires NumPy for the (small) word table. All comparisons use integers
or fractions. Floating point is used only for presentation.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from math import comb

from water_two import rooms as two_rooms
from water_age import M, C, weight, P_ROOM, S_ROOM
from water_contact import unit, words
from water_fixed import ALL, one_direct, flat
from water_windows import sites, screen, N, R

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def ages():
    # Fixed target 0. Track actual residues even when the age has
    # saturated. -1 = never on target since seam, 0 = currently on,
    # a >= 1 means a-1 fresh bits since leaving (saturate at 15).
    d = Counter({(v, v == 0, 0 if v == 0 else -1): 1 for v in range(2048)})
    for q in range(1, 33):
        assert sum(comb(q, k)*2047**(q-k) for k in range(q+1)) == 2048**q
    for i in range(11, 50):
        out = Counter()
        for (v, on, a), n in d.items():
            for b in (0, 1):
                u = (2*v + b) % M
                age = 0 if u == 0 else (-1 if a < 0 else min(a+1, 16))
                out[u, on, age] += n
        d = out
        assert sum(d.values()) == 2**(i+1)
        if i in (11, 15, 22, 27):
            age = {11: 0, 15: -1, 22: 11, 27: 16}[i]
            sub = {v: n for (v, on, a), n in d.items() if not on and a == age}
            print("seam-off, layer", i, "age", age, "mass", F(sum(sub.values()), 2**(i+1)),
                  "conditional max", F(max(sub.values()), sum(sub.values())))
            assert (max(sub.values()), sum(sub.values())) == {
                11: (1, 1), 15: (30, 65427), 22: (1, 1024), 27: (15, 32722)
            }[i]
            if i in (15, 27):
                assert F(max(sub.values()), sum(sub.values())) > F(15, 32768)
    # Same divergence bit, different joint corners on the shared word.
    y = 2**24
    z = y + (-y % M)
    assert y.bit_length() == z.bit_length() and z % M == 0 != y % M
    c = flat(49, 1)
    both = [one_direct([(0, c), (u, c)]) for u in (y, z)]
    assert both[0] < both[1] == one_direct([(0, c)])
    print("same first divergence, shared single-donor corner",
          *(F(x, ALL) for x in both))


@cache
def capacities(d, terminal):
    # A target's d-bit continuations are distinct because d <= 11.
    # In coordinates relative to its all-zero continuation, sibling
    # (2*v+1-b) mod M at depth j covers 2^(d-j) leaves if < 2^j.
    # For each initial offset maximize over *one* donor's suffix.
    assert 0 <= d <= 11
    w = [int(terminal and v < 2**d) for v in range(M)]
    for j in reversed(range(1, d+1)):
        w = [max(w[(2*v+b) % M] + ((2*v+1-b) % M < 2**j)*2**(d-j)
                 for b in (0, 1)) for v in range(M)]
    assert w[0] == 2**d - 1 + int(terminal)
    assert max(w[1:]) <= w[0]
    return tuple(w)


@cache
def atoms(d, terminal, free, absent, aligned=False):
    # After r fresh bits each residue has at most one preimage.
    # Conditional on the individual checkpoint residues at the
    # previous step, each donor is independent. Majorize the score
    # distribution by worst cyclic-interval tails. On an absence test give
    # matching donors score zero (overcounts the absence event).
    assert 0 <= free <= 11
    w = capacities(d, terminal)
    if absent:
        w = (0,)+w[1:]
    # Each admissible support is a cyclic interval. Maximize its
    # upper tail separately at each of the at most 22 score levels.
    out = Counter()
    last = 0
    r = 2**free
    for u in sorted(set(w), reverse=True):
        high = [int(x >= u) for x in w]
        z = [0, *accumulate(high+high[:r-1])]
        # If a previous forced run ended on target, the interval
        # contains zero. Its remaining bits give offsets b-t, where
        # 0 <= b,t < r. Remove the unique matching suffix. The
        # resulting subdistribution is used only on nonmatches.
        if aligned:
            count = max(z[k+r]-z[k] for k in (0, *range(M-r+1, M))) - high[0]
        else:
            count = max(z[k+r]-z[k] for k in range(M))
        assert last <= count <= r
        if count > last:
            out[u] = count-last
        last = count
    assert last == r - int(aligned)
    return out


@cache
def regular(d, terminal, free, absent, n):
    # Number of tuples with score sum exactly j for j < 2^d.
    if n == 0:
        return (1,)
    a = regular(d, terminal, free, absent, n-1)
    b = atoms(d, terminal, free, absent)
    m = min(2**d, len(a)+max(b))
    z = [0]*m
    for u, count in b.items():
        for j in range(min(len(a), m-u)):
            z[u+j] += count*a[j]
    return tuple(z)


@cache
def partial(d, terminal, free, absent, n):
    return tuple(accumulate(regular(d, terminal, free, absent, n)))


def tail(d, terminal, free, absent, n, shorter, threshold, aligned=False):
    # n ordinary donors and optionally one with a shorter fresh suffix.
    total = 1-F(1, 2**shorter) if aligned else F(1)
    if threshold <= 0:
        return total
    assert threshold <= 2**d
    a = partial(d, terminal, free, absent, n)
    def less(x):
        return a[min(len(a), x)-1] if x > 0 else 0
    if shorter is None:
        return 1-F(less(threshold), 2**(free*n))
    b = atoms(d, terminal, shorter, absent, aligned)
    return total-F(sum(c*less(threshold-u) for u, c in b.items()), 2**(free*n+shorter))


@cache
def payoff(k):
    # First k depth coordinates forced to be <= a single donor word.
    # Remaining coordinates in this segment receive full coverage.
    assert 0 <= k <= 11
    if k > 5:
        return payoff(5)*payoff(k-5)
    return F(sum(int(unit[tuple(w[:k]+1)+(7,)*(5-k)]) for w in words), R**2)


def transfer(q, charged, checkpoints=(10,20,30,40)):
    # Process windows by backward induction. result[k] bounds the
    # positive mass with k initial bits fixed on one incoming donor.
    # At layer 49 presence is necessary regardless of word values.
    last = 49-checkpoints[-1]
    result = [min(F(1), F(q-1+2**k, 2**last)) for k in range(last+1)]
    assert checkpoints[0] <= 10 and all(i % 5 == 0 for i in checkpoints)
    for idx in reversed(range(len(checkpoints))):
        i = checkpoints[idx]
        d = min(11, 49-i)
        terminal = i+d == 49
        bound = 0 if terminal else sites(q)[i+d]
        gap = (checkpoints+(49,))[idx+1]-i
        assert 1 <= gap <= min(10, d)
        threshold = [2**(d-j) - bound for j in range(gap+1)]
        free = i+1 if idx==0 else i-checkpoints[idx-1]
        pay = [F(1, 2**k)*(payoff(k) if charged else 1)*result[k] for k in range(gap+1)]
        # Running maxima allow use of monotone score tails.
        for k in reversed(range(gap)):
            pay[k] = max(pay[k], pay[k+1])
        out = []
        for prev in range(1 if idx==0 else free+1):
            short = free-prev
            # A shortened donor was at the target when its forced
            # prefix ended. Give it priority whenever it still matches.
            # At the first checkpoint all donors started at the empty
            # prefix so the same calculation applies to donor zero.
            aligned = prev > 0 or idx == 0
            def mass(absent, n, shorter, j):
                return tail(d, terminal, free, absent, n, shorter, threshold[j],
                            aligned and shorter is not None)
            # No donor at the target. All 2^d continuations must be
            # paid by cuts or (at most bound) known endpoints.
            z = result[0] * mass(True, q-1, short, 0)
            # Ties among the remaining donors can still be overpaid.
            # When W = 0 at a terminal window ending at layer 49,
            # the terminal reader is also unique. Charge its word
            # coordinate without charging any additional path bit.
            for mult, n, shorter, paid in ((1, q-1, None, short), (q-1, q-2, short, free)):
                total = 1-F(1, 2**short) if aligned and shorter is not None else F(1)
                price = total*pay[gap] + sum(
                    (pay[j-1]-pay[j])*mass(False, n, shorter, j) for j in range(1, gap+1))
                if charged and gap == d and terminal:
                    # Only the no-extra-reader case uses pay[gap].
                    price -= (total-mass(False, n, shorter, gap))*(
                        pay[gap] - payoff(gap+1)/2**gap)
                z += F(mult, 2**paid)*price
            out.append(min(F(1), z))
        result = out
    return result[0]


def main():
    ages()
    print("partial single-word payoffs", *[payoff(k) for k in range(6)])
    assert payoff(0) == 1 and payoff(5) == F(1, R)
    # Integer roundoff certificates for path and last-word bins.
    assert 2**10 * 4**32 <= 5**32
    assert 2 * 20**16 <= 21**16 and 21*R <= 20*36**2
    print("q=1 precharged in rooms")
    plans = [tuple(i for i in range(5, 50, 5)
                   if i % 10 == 0 or (mask >> (i//10)) & 1)
             for mask in range(2**5)]
    a, b = two_rooms()
    print("q 2 two-donor moment room fractions", float(a), float(b))
    # Import here since the three-donor geometry uses capacities above.
    from water_three import rooms as three_rooms
    c, e = three_rooms()
    print("q 3 three-donor moment room fractions", float(c), float(e))
    a += c
    b += e
    for q in range(4, 33):
        def best(charged):
            return min(transfer(q, charged, h) for h in plans)
        u = min(best(True), screen(q))
        v = min(best(False), screen(q))
        # The path edge is at most 5/4 times the unrounded mass.
        # Diagonal light square is at most C times that edge.
        # Late partner has identical first nine words, final count
        # at most R times the first positive count. Clip at C^2.
        # For early partners condition on the shared donor history.
        p = weight(q)*u*F(5, 4)/P_ROOM
        s = weight(q)*min(C*v, u)*C*(screen(q)+(F(5, 4)+15*36)/N)/S_ROOM
        print("q", q, "mean upper", float(u), "room fractions", float(p), float(s))
        a += p
        b += s
    print("all-load upper fractions", float(a), float(b))
    print("joint numerical gate", "PASS" if a < 1 and b < 1 else "OPEN")


if __name__ == "__main__":
    main()
