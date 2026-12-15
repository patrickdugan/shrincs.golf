"""A conditional test for the FRAMEUP-04 last-block proxy and scalar-rate replacements.

Use python3 without -O, so all integer checks are enabled.
These tests concern candidate majorants. They do not evaluate hp or hs.
Only NumPy and the standard library are required. Arithmetic for the
probability and payoff comparisons is integral or rational.
"""

import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb

import numpy as np

if not __debug__:
    raise RuntimeError("This check requires assertions enabled")

m = 2203


def edge(k):
    lo, hi = 0, 1190**10 + 1
    a = (1190**320) >> k
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**32 <= a:
            lo = mid
        else:
            hi = mid
    return lo


path = [edge(k) for k in range(980)]
cut = path[764]
assert cut == 370150608313519499900607


def suffix(d, tcode, off=2):
    # Mask codes: 0 absent, 1 read from the donor word, 2 full depth.
    # Entry at layer 45-d with known relative offset and d unconstrained survivor bits.
    # Iterate d+4 bits. Exclude any earlier contact. Direct coverage only.
    out = Counter()
    for seq in range(2 ** (d + 4)):
        v = off
        hits = []
        for i in range(d + 4):
            b = (seq >> (d + 3 - i)) & 1
            t = (tcode >> (d + 3 - i)) & 1
            if i < d:
                if v in [0, 1, m - 1]:
                    break
            else:
                if (v + 1 - b - (1 - t)) % m == 0:
                    hits.append(1)
                elif (v + b - (1 - t)) % m == 0:
                    hits.append(2)
                else:
                    hits.append(0)
            v = 2 * (v + b - t) % m
        else:
            hits.append(int(v == 0))
            out[tuple(hits)] += 1
    return out


words = np.array(
    [w for w in product(range(7), repeat=5) if sum(w) == 12], dtype=np.int64
)
N = len(words)
assert N == 1190


@lru_cache(None)
def block(wordmask):
    # Unnormalised joint CDF, with entries for absent and depths 0..6.
    ar = words + 1
    ar[:, np.array(wordmask) == 2] = 7
    ar[:, np.array(wordmask) == 0] = 0
    lut = np.zeros((8,) * 5, dtype=np.int64)
    np.add.at(lut, tuple(ar.T), 1)
    for axis in range(5):
        lut = lut.cumsum(axis)
    return lut


def dist(cs):
    return sum(c * block(k) for k, c in cs.items())


unit = block((1,) * 5)


def bin32(r):
    return (N**32 // int(r) ** 32).bit_length() - 1


prefix = 2 * bin32(1)
assert prefix == 652
tiers = [(0, 0)]
for r in range(1, 1191):
    p = path[prefix + bin32(r)]
    tiers.append((max(0, p - cut), min(p, cut) ** 2))


def charge(pm, d):
    h = [0] * 1191
    for r, f in zip(unit.ravel(), pm.ravel()):
        assert f >= 0
        h[int(r)] += int(f)
    assert sum(h) == d
    return [
        Fraction(sum(c * tiers[r][i] for r, c in enumerate(h)), d * N ** (10 * (i + 1)))
        for i in range(2)
    ]


def delta(cdf):
    for axis in range(5):
        cdf = np.diff(cdf, axis=axis, prepend=0)
    return cdf


def calc(a, b, off):
    assert sum(a.values()) == 16 and sum(b.values()) == 2**14
    A = dist(a)
    B = dist(b)
    return charge(
        delta(A.astype(object) * B.astype(object) ** off), 16 * N * (2**14 * N) ** off
    )


def classes():
    # For target suffix t=16*i+r, layer-45 offset is 2*(1024+j-i)
    # with j uniform 0..1023. The argument 1024+j-i ranges over 1..2047.
    buckets = Counter()
    for r in range(16):
        cnts = [None] + [suffix(0, r, 2 * j % m) for j in range(1, 2048)]
        window = sum(cnts[1:1025], Counter())
        for s in range(1, 1025):
            if s > 1:
                window -= cnts[s - 1]
                window += cnts[s + 1023]
            buckets[tuple(sorted(window.items()))] += 1
    return buckets


A = suffix(0, 0, 0)
assert all(suffix(0, t, 0) == A for t in range(16))
if __name__ == "__main__":
    cl = classes()
    assert len(cl) == 13 and sum(cl.values()) == 2**14
    print("classes", len(cl), sum(cl.values()))
    ss = [0, 0]
    for code, num in cl.items():
        charges = calc(A, dict(code), 10)
        for i in range(2):
            ss[i] += num * charges[i] / 16384
    print("avg path and diagonal", *[float(e) for e in ss])


def unitmask(j, val):
    return tuple(val if l == j else 0 for l in range(5))


def new_join(u, masked):
    # Counts in eighths. The join occurs at u. Later bits are uniform.
    r = Counter()
    for j in range(u + 1, 5):
        z = [0] * 5
        if masked:
            z[u] = 2
        for i in range(u + 1, j):
            z[i] = 1
        if j == 4:
            z[4] = 1
        else:
            z[j] = 2
        r[tuple(z)] += 8 // 2 ** min(3 - u, j - u)
    assert sum(r.values()) == 8
    return r


def rat_cdf(law):
    d = math.lcm(*(x.denominator for x in law.values()))
    return sum(int(p * d) * block(k).astype(object) for k, p in law.items()), N * d


def combine(to, cs, factor):
    for k, c in cs.items():
        to[k] += factor * c


def proxy_upper(h, r, nf=10):
    # h bounds the per-side constant rate in the pinned final ring proxy.
    # r covers q(q-1)*(1.003*h)^2*casc in the combiner injection.
    null = (0,) * 5
    far = Counter({null: 1 - 6 * h})
    inj = Counter({null: Fraction(1)})
    for i in range(4):
        far[unitmask(i, 2)] += h / 2
        far[unitmask(i, 1)] += h / 2
        combine(far, new_join(i, False), h / 16)
        if i < 3:
            inj[unitmask(i, 2)] += 3 * r / 4
            combine(inj, new_join(i, True), r / 32)
    assert sum(far.values()) == 1 and sum(inj.values()) == 1 + 3 * r
    F, fd = rat_cdf(far)
    I, idn = rat_cdf(inj)
    law = dist(A).astype(object) * F**nf * I
    den = (16 * N) * fd**nf * idn
    tot = law[(7,) * 5]
    est = charge(delta(law), tot)
    # Either truncated count requires >=6 active far donors. Charge all
    # such cases at the maximum, also both higher combiner terms.
    tails = comb(nf, 6) * (6 * h) ** 6 * (1 + 3 * r) + 3 * r**2 + r**3
    tops = [Fraction(tiers[-1][i], N ** (10 * (i + 1))) for i in range(2)]
    return [est[i] * Fraction(tot, den) + tops[i] * tails for i in range(2)]


def check_cascade(q=11, limit=Fraction(1027, 1000)):
    # Outward rounding on the pinned gate_a_pareto_sweep.compute_crec_table
    # recurrence. P_ENDPOINT=1, M=2203, P=10, R=39.
    scale = 10**28
    p = [Fraction((2 ** (11 + t) + 2202) // 2203, 2 ** (11 + t)) for t in range(40)]
    c = Fraction(0)
    for t in reversed(range(39)):
        p1 = q * (q - 1) * p[t] ** 2
        next_c = (
            p1
            + 2 * q * p[t] * c
            + q * (q - 1) * (q - 2) * p[t + 1] ** 3
            + 2 * c * (q * p[t + 1] + c)
        )
        c = Fraction(math.ceil(next_c * scale), scale)
        assert c <= p1 * limit


check_cascade()


def check_exit():
    # Three full-coverage donor words and a concrete relative walk.
    assert np.array_equal(
        np.max([[6, 6, 0, 0, 0], [0, 0, 6, 6, 0], [6, 0, 0, 0, 6]], axis=0), [6] * 5
    )
    # For r = 0..9, all reachable relative coordinates after the exit
    # are positive even integers from 2 to 2^(r+2)-2. No earlier contact.
    for r in range(10):
        assert 2 ** (r + 2) - 2 < m - 1
    for t in (0, 1, 50, 1000, 8191, 16383):
        i, r = divmod(t, 16)
        check = sum(
            (suffix(0, r, 2 * (1024 + j - i) % m) for j in range(1024)), Counter()
        )
        assert check == suffix(10, t)
    # Explicit 35-step prefix. Columns are the target, one continuing
    # donor, five exiting donors and five starting from the other root.
    # Prefix positions match SkelScheme.child. The 24-bit string 509
    # makes the five other-root donors arrive at relative position 1.
    pos = [0, 0, 0, 1]
    for l in range(35):
        assert pos[0] == pos[1] == pos[2] and pos[3] != pos[0]
        x = pow(1102, l - 9, m) if l >= 10 else 0
        if l == 34:
            assert pos[3] == x
        choice = [0, 0, int(l == 34), (509 >> (33 - l)) & 1 if 10 <= l < 34 else 0]
        pos = [2 * p + b if l < 10 else (p + x * b) % m for p, b in zip(pos, choice)]
    assert pos == [0, 0, pow(1102, 25, m), pow(1102, 25, m)]
    assert (pos[2] * pow(2, 26, m)) % m == 2
    # At the final branch of block 6 the five exiting donors visit the
    # target sibling, so depth 6 is free. All earlier coordinates of
    # blocks 0 through 6 can be supplied by the three words above.
    print("q=11 prefix witness passed. On-target counts through layer 45: 6, then 1.")


if __name__ == "__main__":
    check_exit()
    H = Fraction(525, 10**6)
    R = Fraction(32, 10**6)
    assert H > Fraction("0.0005247422934897129")
    assert R > 110 * (Fraction(1003, 1000) * H) ** 2 * Fraction(1027, 1000)
    z = proxy_upper(H, R)
    print("rounded-up proxy", *[float(t) for t in z])
    for x, y in zip(ss, z):
        print("exact mean over suffixes", x)
        print("exact proxy upper bound", y)
        print("ratio", float(x / y))
        assert x > y

    assert ss[0] * 10000 > z[0] * 10928
    assert ss[1] * 10000 > z[1] * 11150


def corrected():
    # For one off donor starting at +2 ten steps before the last block,
    # bound each first contact type at u by the unconditional marginal
    # count, using ceil(2**(10+u)/2203). There cannot be another contact
    # before the end after a non-joining encounter. Check the resulting
    # law against the exact mask counts in every target class.
    rates = [Fraction((2**i + 2202) // 2203, 2**i) for i in range(10, 14)]
    null = (0,) * 5
    far = Counter({null: 1 - Fraction(3, 2) * sum(rates)})
    for i, p in enumerate(rates):
        far[unitmask(i, 2)] += p / 2
        far[unitmask(i, 1)] += p / 2
        combine(far, new_join(i, False), p / 16)
    assert sum(far.values()) == 1
    for code in cl:
        for mask, n in code:
            if mask != null:
                assert Fraction(n, 16384) <= far[mask], (n, mask, far[mask])
    F, fd = rat_cdf(far)
    return charge(delta(dist(A).astype(object) * F**10), 16 * N * fd**10)


if __name__ == "__main__":
    v = corrected()
    print("age-specific direct upper", *[float(e) for e in v])
    assert all(x <= y for x, y in zip(ss, v))


def every_slot():
    # A fixed all-zero target suffices. A fresh divergence starting
    # at layer s has a +2 offset, including the opposite root at s=0.
    # The next ten independent bits give one preimage of each side.
    # Check the actual child recurrence across the binary/ring seam.
    def x(l):
        return 2 ** (9 - l) if l < 10 else pow(1102, l - 9, m)

    def child(l, p, b):
        return 2 * p + b if l < 10 else (p + b * x(l)) % m

    def rel(l, p):
        return p * 2 ** max(0, 10 - l) * pow(x(l), -1, m) % m

    for slot in range(10, 49):
        s = slot - 10
        start = 1 if s == 0 else child(s - 1, 0, 1)
        assert rel(s, start) == 2
        sides = Counter()
        for j in range(1024):
            p = start
            for d in range(10):
                assert rel(s + d, p) not in (0, 1, m - 1)
                p = child(s + d, p, (j >> (9 - d)) & 1)
            v = rel(slot, p)
            assert v == 2 * (1024 + j) % m
            if v in (1, m - 1):
                sides[v] += 1
                assert j == (78 if v == 1 else 77)
        assert sides == {1: 1, m - 1: 1}
    print("All 39 ring slots admit both first-contact sides at rate 1/1024 each.")


if __name__ == "__main__":
    every_slot()
    # A second independent test. Lower bound one row of a proposed constant-rate
    # replacement, in exact integers. This concerns the model, not the contest game.

TOP = 4
SCALE = 2**220
KMAX = 980


def law_on(steps):
    stay = unit
    exit = sum(
        2 ** (steps - u - 1) * block((1,) * u + (2,) + (0,) * (4 - u))
        for u in range(steps)
    )
    return exit, stay, 2**steps * N


def law_off(steps, base_h, max_h, scale):
    # h per side, h/2 per outcome. For each slot the three
    # nontrivial events are a mask, a shared word, or a join. A join
    # reads the word *after* the slot up to its next exit.
    w = 2 ** (steps - 1)
    den = 2 * scale * w * N
    out = (2 * scale - 3 * steps * max_h) * w * block((0,) * 5)
    w *= base_h
    stay = np.zeros_like(unit)
    for i in range(steps):
        out += w * (block(unitmask(i, 2)) + block(unitmask(i, 1)))
        for j in range(i + 1, steps):
            out += (
                w
                // 2 ** (j - i)
                * block((0,) * (i + 1) + (1,) * (j - i - 1) + (2,) + (0,) * (4 - j))
            )
        stay += w // 2 ** (steps - 1 - i) * block((0,) * (i + 1) + (1,) * (4 - i))
    return out, stay, den


def laws(mode, base_h, max_h, scale):
    steps = 4 if mode == "end" else 5
    e0, e1, ed = law_on(steps)
    if mode in ("root", "prefix"):
        f0, f1, fd = block((0,) * 5), np.zeros_like(unit), N
    else:
        f0, f1, fd = law_off(steps, base_h, max_h, scale)
    if mode == "root":
        # An opposite-root donor has the null-mask CDF, constant one.
        e0 = e0 + ed
        ed *= 2
    assert (e0 + e1).flat[-1] == ed and (f0 + f1).flat[-1] <= fd
    return (
        e0.astype(object),
        e1.astype(object),
        ed,
        f0.astype(object),
        f1.astype(object),
        fd,
    )


bins = np.array([bin32(r) if r else 327 for r in range(N + 1)])[unit.ravel()]


def down_dist(F, den):
    pm = delta(F)
    assert np.min(pm) >= 0
    cells = np.zeros(328, dtype=object)
    np.add.at(cells, bins, pm.ravel())
    return (cells[:327] * SCALE) // den


def transitions(mode, Q, base_h, max_h, scale):
    E, A, ed, F, B, fd = laws(mode, base_h, max_h, scale)
    rows = {}
    for n in [Q] if mode == "root" else range(TOP + 1):
        f = Q - n
        den = ed**n * fd**f
        # Positive submeasure. Discard n_out > 4 and all histories with
        # more than five non-staying far events. Every retained term
        # precedes the proxy's handling of overflows.
        ons = [comb(n, i) * A**i * E ** (n - i) for i in range(min(n, TOP) + 1)]
        if mode in ("root", "prefix"):
            offs = [comb(f, i) * B**i * F ** (f - i) for i in range(min(f, TOP) + 1)]
        else:
            silent = (2 * scale - 3 * (4 if mode == "end" else 5) * max_h) * (
                fd // (2 * scale)
            )
            # At h above base_h keep the surplus non-staying marks as
            # blanks (a pointwise decrease), discarding surplus joins
            # that stay. Budget at most 5-j of these additional marks.
            # Their binomial partial sum is smallest at max_h: the
            # retained total falls and the conditional mark rate rises.
            steps = 4 if mode == "end" else 5
            extra = (max_h - base_h) * ((3 * steps - 2) * 2 ** (steps - 1) + 1) * N

            def retained(n, j, extra=extra, silent=silent):
                return sum(
                    comb(n, k) * extra**k * silent ** (n - k)
                    for k in range(6 - j)
                    if k <= n
                )

            residual = F - silent
            assert residual.min() >= 0
            powers = [residual**j for j in range(6)]
            offs = [
                comb(f, i)
                * B**i
                * sum(
                    comb(f - i, j) * powers[j] * retained(f - i - j, j)
                    for j in range(6)
                )
                for i in range(TOP + 1)
            ]
        for k in range(TOP + 1):
            C = sum(
                ons[i] * offs[k - i]
                for i in range(k + 1)
                if i < len(ons) and k - i < len(offs)
            )
            j = 0 if mode == "end" else k
            rows[n, j] = rows.get((n, j), 0) + down_dist(C, den)
    return rows


def next_dist(D, M):
    R = {}
    for (n, k), H in M.items():
        if n in D:
            R[k] = R.get(k, 0) + np.convolve(D[n], H)[:KMAX] // SCALE
    return R


def uniform_test(Q, base_h, max_h, scale=10**6):
    D = {Q: np.array([SCALE], dtype=object)}
    for mode, it in [("root", 1), ("prefix", 1), ("ring", 7), ("end", 1)]:
        M = transitions(mode, Q, base_h, max_h, scale)
        for _ in range(it):
            D = next_dist(D, M)
    observed1 = sum(c * max(0, x - cut) for c, x in zip(D[0], path))
    observed2 = sum(c * min(x, cut) ** 2 for c, x in zip(D[0], path))
    # RenewalTransfer.pwM_ub[Q-1], WaterBudget.pathRoom, and the
    # entire pair budget. Ignoring the pair q=1 charge favours the model.
    base = 1000 * 2**180
    weight = 1001 * ws[Q - 13]
    pathRoom = 22394602844338732656319903046348840098797707663181468838274151758
    ratio1 = Fraction(weight * observed1 * 10**42, SCALE * N**10 * pathRoom)
    ratio2 = Fraction(weight * observed2 * 10**59, SCALE * base * 2**50 * N**20 * 405)

    return ratio1, ratio2


ws = [
    121000726686225278822854469335004119741692939771561689,
    88872123071476122077461315693271630127374030839192939,
    60922807467089533506422755215106057569793156642377813,
    39153044510020860740622685378163871355802694001372860,
    23682210064334733061389934959055085355928857454485583,
    13528677256349010143682767793319646095641175287418286,
    7321622745437967771058729732409427640706362307529435,
    3764289049122623205916437359958161378537274860128226,
    1843186504258240764814908533069877740049518669027986,
    861493913266338309588260844032695330270458828908915,
    385150077569881965628626956764609931849304454265648,
]
# Local diagonal obstruction. Keep the same prefix, changing the
# number of opposite-root donors from five to Q-6. Target 975 falls
# in a class represented by 6710 of the 16384 suffixes.
if __name__ == "__main__":
    witness = suffix(10, 975)
    assert cl[tuple(sorted(witness.items()))] == 6710
    h0 = Fraction(620, 10**6)
    for q in range(13, 24):
        cascade = Fraction(107, 100)
        check_cascade(q, cascade)
        c = q * (q - 1) * (Fraction(1003, 1000) * h0) ** 2 * cascade
        ref = calc(A, witness, q - 1)
        top = proxy_upper(h0, c, q - 1)
        print("local diagonal ratio at 620 ppm", q, float(ref[1] / top[1]), flush=True)
        assert 1000 * ref[1] > 1005 * top[1]
    # A single load at exactly 1/1024. Use the exact denominator.
    x, y = uniform_test(18, 1, 1, 1024)
    print("q=18 at 1/1024, lower ratios", float(x), float(y), flush=True)
    assert x > 4 and 100 * y > 147
    total = 0
    for q in range(13, 24):
        x, y = uniform_test(q, 620, 1954)
        total += x
        print("path lower ratio", q, float(x), "cumulative", float(total), flush=True)
    print("aggregate path lower ratio", total)
    assert total > 1
    print("All checks passed.")
