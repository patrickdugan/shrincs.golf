"""q=5: exact target for an exceptional clipped-diagonal certificate."""
import json
import re
from itertools import product
from pathlib import Path
from fractions import Fraction as F

BASE = Path(__file__).resolve().parents[1]
ROOT = BASE.parents[1]


def integral(k, d, upper):
    """Discrete tail integral with any certified upper of restricted mass.
    Each (t,b) certifies E[Q 1{G>t}] <= b; Q is nonnegative.
    """
    points = sorted({0,k} | {t for t,b in upper})
    assert points[0] == 0 and points[-1] == k
    mass = d
    ans = F(0)
    for a,b in zip(points, points[1:]):
        mass = min([mass]+[v for t,v in upper if t == a])
        ans += (b-a)*mass
    return ans


def finite():
    count = 0
    for g in product(range(4), repeat=3):
        for q in product(range(3), repeat=3):
            d = F(sum(q))
            tail = [(t,F(sum(y for x,y in zip(g,q) if x > t))) for t in range(4)]
            exact = F(sum(x*y for x,y in zip(g,q)))
            assert integral(3,d,tail) == exact
            assert integral(3,d,tail[1:2]) >= exact
            count += 1
    assert count == 1728
    print("exact tail-integral fixtures", count)


def fixed_history_fixture(w5, room, cut, n, r):
    """Exact conditional diagonal over depth words for two fixed geometries.
    This is not an integral over donor paths.
    """
    from functools import cache
    from math import lcm
    from collections import defaultdict
    from track2_q5_support import cut_siblings, path_dp
    from water_contact import bin32, edge
    from water_fixed import M, points
    from word_profiles import geometry, profile, ranks, signature

    @cache
    def square_bin(k):
        return min(edge(k), cut)**2

    @cache
    def square_law(signatures):
        pm, den = {0: 1}, 1
        for s in signatures:
            block = ranks(*s)
            block_den = lcm(*(p.denominator for p in block.values()))
            step = defaultdict(int)
            for rank,p in block.items():
                if rank:
                    step[bin32(rank)] += p.numerator * (block_den//p.denominator)
            nxt = defaultdict(int)
            for i,a in pm.items():
                for j,b in step.items():
                    nxt[i+j] += a*b
            pm, den = nxt, den*block_den
        return F(sum(z*square_bin(k) for k,z in pm.items()),den)

    def fixture(label, donors):
        ps = tuple(map(points, donors))
        occ, known = geometry(ps)
        usable = [known[i+1] | cut_siblings(ps, M, i) for i in range(49)]

        @cache
        def successors(i, z):
            if i == 49:
                return ()
            choices = []
            for bit in (0, 1):
                child = (2*z+bit) % M
                sibling = (2*z+1-bit) % M
                if sibling in usable[i] and viable(i+1, child):
                    choices.append((bit, child))
            return tuple(choices)

        @cache
        def viable(i, z):
            return (z in occ[-1]) if i == 49 else bool(successors(i,z))

        def enumerate_paths(i, z, code):
            if i == 49:
                yield code
            else:
                for bit, child in successors(i,z):
                    yield from enumerate_paths(i+1, child, 2*code+bit)

        count = 0
        sq = F()
        laws = set()
        for z in (0,1):
            if not viable(0,z):
                continue
            for target in enumerate_paths(0,z,z):
                count += 1
                cols = profile(target, donors)
                sig = tuple(signature(cols[i:i+5]) for i in range(0,50,5))
                laws.add(sig)
                sq += square_law(sig)
        assert count == path_dp(ps,M,occ,known)
        diagonal = w5*sq/(room*n*n*r*r)
        print(label, "geometric support", count, "distinct rank laws", len(laws),
              "conditional diagonal", f"{float(diagonal):.12g}")

    fixture("repeated", (0,)*5)
    fixture("one-rejoin", tuple((j*M << 8) | j for j in range(5)))
    fixture("repeat-rejoin", tuple(
        (j*M << 36) | (j*M << 22) | (j*M << 8) | j for j in range(5)
    ))


def main():
    row = next(r for r in json.loads((BASE/"audit/joint_rooms.json").read_text())["loads"] if r["q"] == 5)
    col = row["components"]
    k, d, late = int(col["whole"]), F(col["diagonal"]), F(col["late"])
    assert k == 15625 and k*d+late > 1
    t = 625
    required = (1-late-t*d)/(k-t)
    assert integral(k,d,[(t,required)])+late == 1
    # One-point ceiling on the normalized, per-history diagonal:
    # weight(q)/S_ROOM * Σ_i min(bin_i,c)^2 / N².
    tdir = ROOT/"submission/ShrincsGolfCandidate/Match/Tapered"
    renewal = (tdir/"RenewalTransfer.lean").read_text()
    vals = list(map(int,re.findall(r"\d+", re.search(r"def pwM_ub : List Nat := (\[[^\]]+\])",renewal)[1])))
    cut_src = (tdir/"CodeWCovFrontier.lean").read_text()
    cut = int(re.search(r"def waterCut : ℕ := (\d+)",cut_src)[1])
    assert cut == 370150608313519499900607
    n, r = 2**50, 1190**10
    w = lambda q: F(1001*vals[q-1], 1000*2**180)
    room = F(405,10**59)-w(1)/(n*r)**2
    one = w(5)*F(cut,r)**2/(room*n*n)
    cap = k*one
    p = required/cap
    assert cap > d and p < F(1,10**18)
    print("max exceptional diagonal (strict)", f"{float(required):.12g}")
    print("max exceptional probability using only per-history clip (strict)", f"{float(p):.12g}")
    print("refinement grid: cutoff and exceptional moment target, holding all other terms fixed")
    for t in (625, 2500, 5000, 10000, 11250):
        print(t, f"{float((1-late-t*d)/(k-t)):.12g}")
    # Abstract witnesses to non-identification from the marginal bound:
    # same distribution of G, same diagonal mass and same pointwise clip
    # cap. Assignment to the high or low support history is not fixed by
    # the marginals. These are accounting witnesses, not protocol cases.
    assert t*one >= 2*d
    low = 625*d+late
    high = k*d+late
    assert low < 1 < high
    print("indistinguishable marginal receipts allow", f"{float(low):.12g}", "or", f"{float(high):.12g}")
    fixed_history_fixture(w(5),room,cut,n,r)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    finite()
    main()
