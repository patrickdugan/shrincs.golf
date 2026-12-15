"""A three-donor upper bound on both room charges, including virtual nodes.

Run with assertions enabled. See WATER_IID.md for the path-tree inequality
and the interpretation of the cooldown counters. All arithmetic in the
calculation uses integers. Fractions are used to compare with the rooms.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product

from water_age import C, M, P_ROOM, S_ROOM, weight
from water_age_iid import capacities
from water_contact import block, delta, unit
from water_windows import sites, N, R

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

P = 256
J = 8
BITS = tuple(product(range(2), repeat=3))
VIRTUAL = (-1, -1, -1)
DEN = 8*P**2


@cache
def test(i):
    d = min(11, 49-i)
    terminal = i+d == 49
    return capacities(d, terminal), 2**d - (0 if terminal else sites(3)[i+d])


@cache
def possible(i, offsets, remaining):
    if 0 in offsets:
        return True
    if i == 49:
        return False
    w, minimum = test(i)
    if sum(w[j] for j in offsets) < minimum:
        return False
    if remaining == 0:
        return True
    # A donor parent supplies both its children (known or cut).
    # Other children have to be known at the next layer.
    missing = [t for t in range(2) if all((t-2*j) % M > 1 for j in offsets)]
    return any(all(possible(i+1, tuple((2*j+b-t) % M for j, b in zip(offsets, bits)),
                            remaining-1) for t in missing) for bits in BITS)


def geometry():
    # Virtual node with a nearby donor. Capacity first narrows each
    # of the other two offsets. Enumerate two steps of both child tests.
    half = pow(2, -1, M)
    for i in range(10, 49):
        w, minimum = test(i)
        best = max(w[1:])
        for j in (1, 2, 3, 4, M-1, M-2, M-3, M-4):
            rest = [k for k in range(1, M) if w[j]+w[k]+best >= minimum]
            for x, y in product(rest, repeat=2):
                if possible(i, (j, x, y), 2):
                    assert {x, y} == {half, M-half}
    # A virtual node at layer eight would require four consecutive
    # virtual seam nodes. No three donors can pay all four capacities.
    w, minimum = test(10)
    assert 3*max(sum(w[j-t] for t in range(4)) for j in range(4, M)) < 4*minimum
    # At nine, coming from a visited parent, its other child cannot
    # be virtual. The two putative virtual seam children each have a
    # donor within three. The same other two donors cannot be at
    # offsets ±1/2 from both children.
    assert {half, M-half} != {(1+half) % M, (1-half) % M}
    # In the virtual-sibling case, enumerate the next step from
    # positions relative to the virtual child. Every possible target
    # grandchild is within four of each donor. A virtual grandchild
    # would contradict the two-step geometry above.
    for side, bits in product((-1, 1), BITS):
        for t in (0, 1, 2*side, 2*side+1):
            ds = [j+b-t for j, b in zip((2*side, -1, 1), bits)]
            assert max(map(abs, ds)) <= 4 and ds.count(0) <= 2
    # d fresh bits from nonzero offset of magnitude <=4. For d<8
    # neither an adjacent parent nor a half-integer witness at distance
    # 1/2 or 3/2 is reachable. Otherwise the atom bound is 1/P.
    assert 5*2**7-1 < (M-3)//2
    for d in range(8, 51):
        assert ((2**d+M-1)//M)*P <= 2**d


@cache
def moment(modes):
    # Mode zero is a mask, other modes are three-bit reader subsets.
    # The joint CDF uses three independent words. Take differences
    # before squaring the number of compatible target words.
    cdf = [block(tuple(2 if m == 0 else (m >> i) & 1 for m in modes)) for i in range(3)]
    pm = delta(cdf[0]*cdf[1]*cdf[2])
    assert pm.min() >= 0 and int(pm.sum()) == R**3
    x = int((pm*unit**2).sum())
    assert 1 <= x <= R**5 < 2**63
    return x


@cache
def canonical(modes):
    # Exchangeable donor labels and exchangeable slots inside a word.
    return min(tuple(sorted(sum(1 << p[i] for i in range(3) if m >> i & 1)
                            for m in modes)) for p in permutations(range(3)))


@cache
def transitions(st, ring, virt):
    out = Counter()
    if st == VIRTUAL:
        # Sum over both target bits, grant a fork and a mask, and pay
        # every possible nonempty donor subset at the new position.
        for t in range(1, 7):
            u = tuple(0 if t >> i & 1 else 1 for i in range(3))
            out[u, 0] += 4*DEN
        return out
    # Zero denotes an on-target donor. A positive age is one plus
    # fresh bits since its last displacement, saturated at J.
    # ds is twice the offset. Zero for an off donor means ignored.
    for ds in product(*[(-1, 0, 1) if ring and age == J else (0,) for age in st]):
        k = sum(d != 0 for d in ds)
        for bits in BITS:
            a = [ds[i]+bits[i] if ds[i] or not st[i] else None for i in range(3)]
            for t in range(2):
                if t not in a:
                    continue
                fork = 1-t in a
                reader = sum(1 << i for i in range(3)
                             if a[i] is not None and ds[i]+1-bits[i] == 1-t)
                assert fork or reader
                u = tuple(0 if a[i] == t else 1 if a[i] is not None else min(st[i]+1, J)
                          for i in range(3))
                out[u, 0 if fork else reader] += P**(2-k)*(1+fork)
    if virt and sorted(st) == [0, J, J]:
        # The sole on-target donor selects one child. The two others
        # must hit the two prescribed witnesses at the other child.
        # Two assignments, two target bits, fork factor two.
        out[VIRTUAL, 0] += 2*2*2*DEN//P**2
    return out


def second():
    v = Counter()
    for bits in BITS:
        for t in set(bits):
            v[tuple(int(b != t) for b in bits), ()] += len(set(bits))
    den = 8
    for i in range(50):
        w = Counter()
        for (st, modes), count in v.items():
            if i == 49:
                assert 0 in st
                trans = {(st, sum(1 << j for j, x in enumerate(st) if x == 0)): 1}
            else:
                trans = transitions(st, i >= 10, 9 <= i <= 47)
            for (u, m), a in trans.items():
                w[u, tuple(sorted(modes+(m,)))] += count*a
        if i < 49:
            den *= DEN
        v = w
        if i % 5 == 4:
            v = Counter()
            for (st, modes), count in w.items():
                v[st, ()] += count*moment(canonical(modes))
            den *= R**5
    return F(sum(v.values()), den)


def rooms():
    geometry()
    assert moment((1,)*5) == R**3 and moment((0,)*5) == R**5
    assert 2**10 * 4**32 <= 5**32 and 2 * 16**16 <= 25**16
    z = second()
    p = weight(3)*F(25, 16)*z/(4*C*N*P_ROOM)
    s = weight(3)*F(25, 16)*z/(N**2*S_ROOM)
    assert p < F(283, 10**6) and s < F(236, 10**6)
    return p, s


if __name__ == "__main__":
    p, s = rooms()
    print("q=3 path room fraction <=", p, float(p))
    print("q=3 pair room fraction <=", s, float(s))
