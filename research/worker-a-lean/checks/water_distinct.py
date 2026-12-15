"""A direct final-block test after cluster excision. Python 3.10+, NumPy."""
from collections import Counter
from fractions import Fraction as F

from water_contact import A, N, charge, delta, dist, m, proxy_upper, suffix

T = 975
SMALL = {2, 4, m - 2, m - 4}
OTHER = (1020, 1022, 1024, 2132, 1031, 2134, 2136, 2138)


def prefix():
    # The first donor follows the target, the next two leave on layers
    # 34 and 29. All others start in the other binary subtree.
    bits = (0, 1, 33, *((1 << 35) + n for n in OTHER))
    rows = [[(u >> (35 - i)) % m for u in bits] for i in range(36)]
    for i in range(35):
        assert all((2 * x + ((u >> (34-i)) & 1)) % m == y
                   for u, x, y in zip(bits, rows[i], rows[i+1]))
    for i in range(10, 36):
        assert sum(2 * x % m in SMALL for x in rows[i]) <= 1
    assert rows[29][:3] == [0] * 3
    assert rows[34][:2] == [0] * 2
    assert rows[35][:2] == [0, 1]
    # Blocks 0..5 have three matching donors (last slot can be an
    # exit), block 6 has two until the final exit, exposing slot 4.
    w = [(6, 6, 0, 0, 0), (0, 0, 6, 6, 0), (6, 0, 0, 0, 6)]
    assert all(sum(a) == 12 for a in w)
    assert [max(a) for a in zip(*w)] == [6] * 5
    assert [max(a) for a in zip(*w[:2])][:4] == [6] * 4
    off = [2 * x % m for x in rows[35][1:]]
    assert off == [2, 66, 6, 10, 14, 27, 28, 31, 35, 39]
    return off


def tagged(start):
    # Mark whether THIS donor ever visits the excised set after
    # layer 35. Each branch uses the same free bits for both tests.
    counts = [Counter(), Counter()]
    for u in range(1 << 14):
        v, seen = start, False
        for i in range(10):
            assert v not in (0, 1, m - 1)
            a, b = (u >> (13-i)) & 1, (T >> (13-i)) & 1
            v = 2 * (v + a - b) % m
            seen |= v in SMALL
        mask = []
        for i in range(4):
            a, b = (u >> (3-i)) & 1, (T >> (3-i)) & 1
            if (v - a + b) % m == 0:
                mask.append(1)
            elif (v + a + b - 1) % m == 0:
                mask.append(2)
            else:
                mask.append(0)
            v = 2 * (v + a - b) % m
            seen |= v in SMALL
        mask.append(int(v == 0))
        counts[int(seen)][tuple(mask)] += 1
    assert counts[0] + counts[1] == suffix(10, T, start)
    return counts


def main():
    off = prefix()
    # Reserve one possible small offset for the continuing donor
    # after layer 45, one for +2, and permit one tagged donor among
    # the other nine. Even three simultaneous hits are then harmless
    # for a threshold of four.
    base = suffix(10, T, off[0])
    clean, one = dist(A).astype(object) * dist(base).astype(object), 0
    for v in off[1:]:
        x, y = tagged(v)
        assert x + y == base and sum(y.values()) == 92
        a, b = dist(x).astype(object), dist(y).astype(object)
        clean, one = clean * a, one * a + clean * b
    total = 16 * N * (2**14 * N)**10
    law = clean + one
    kept = int(law[(7,) * 5])
    assert total >= kept and kept * 1000 > 998 * total
    direct = charge(delta(law), kept)
    upper = proxy_upper(F(525, 10**6), F(32, 10**6))
    print("layer 35 offsets", off)
    print("fraction kept", F(kept, total))
    for i, label in enumerate(("path", "diagonal")):
        # Excluded suffixes have ZERO value. Restore the full denominator.
        ratio = direct[i] * F(kept, total) / upper[i]
        print(label, "exact lower ratio to proxy upper", ratio)
        print(label, "ratio", float(ratio))
        assert ratio > 1


if __name__ == "__main__":
    main()

