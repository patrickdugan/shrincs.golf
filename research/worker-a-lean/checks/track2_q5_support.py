"""Fixed-history geometric support in the Track 2 checkpoint model.

No depth words are sampled. The result is exact for the relaxed position
predicate and an upper bound, not an exact positive-rank count.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from random import Random

from word_profiles import geometry
from water_fixed import M, points


def sets(paths, modulus):
    """Known-set relaxation on a small odd ring with no prefix range cut."""
    occupied = [set(row) for row in zip(*paths, strict=True)]
    known = [set(row) for row in occupied]
    for i in reversed(range(len(known)-1)):
        usable = known[i+1] | cut_siblings(paths, modulus, i)
        known[i] = {z for z in range(modulus)
                    if 2*z % modulus in usable and (2*z+1) % modulus in usable}
        assert occupied[i] <= known[i]
    return occupied, known


def cut_siblings(paths, modulus, i):
    return {(2*a+1-((b-2*a) % modulus)) % modulus
            for p in paths for a,b in [(p[i], p[i+1])]}


def path_dp(paths, modulus, occupied, known, roots=(0, 1)):
    """Count strings, not residues: incoming bit prefixes can coalesce."""
    nxt = {z: 1 for z in occupied[-1]}
    for i in reversed(range(len(known)-1)):
        usable = known[i+1] | cut_siblings(paths, modulus, i)
        prev = {}
        for x in known[i]:
            a,b = 2*x % modulus, (2*x+1) % modulus
            n = (nxt.get(a,0) if b in usable else 0) + (
                 nxt.get(b,0) if a in usable else 0)
            if n:
                prev[x] = n
        nxt = prev
    return sum(nxt.get(r,0) for r in roots)


def small_check():
    checks = 0
    for m,bits in ((3,3),(5,3),(7,2),(9,2)):
        def path(r, s):
            ans = [r]
            for b in s:
                ans.append((2*ans[-1]+b) % m)
            return tuple(ans)
        all_paths = [path(r, s) for r in (0,1)
                     for s in product((0,1), repeat=bits)]
        for q in (1,2,3):
            for donors in combinations_with_replacement(all_paths, q):
                occ, known = sets(donors, m)
                sibling_ok = [known[i+1] | cut_siblings(donors, m, i)
                              for i in range(bits)]
                brute = sum(p[-1] in occ[-1] and all(
                    (2*p[i]+1-((p[i+1]-2*p[i]) % m)) % m in sibling_ok[i]
                    for i in range(bits)) for p in all_paths)
                assert brute == path_dp(donors, m, occ, known)
                checks += 1
    print("independent exhaustive small-ring families", checks)


def q5():
    rng = Random(20261216)
    samples = {
        "uniform_positions": [tuple(rng.randrange(1<<50) for _ in range(5))
                              for _ in range(256)],
        "clustered_prefix": [tuple((a<<34) | rng.randrange(1<<34) for _ in range(5))
                             for a in (rng.randrange(1<<16) for _ in range(128))],
        "repeated": [(a,)*5 for a in (rng.randrange(1<<50) for _ in range(32))],
    }
    # Repeated merges in the residue representation stress the fact that
    # five labels do not imply five distinct accepted bit strings.
    samples["repeated_modular_rejoin"] = [
        tuple((j*M << 36) | (j*M << 22) | (j*M << 8) | j for j in range(5))
    ]
    for group, histories in samples.items():
        peak = below = 0
        tails = Counter()
        for donors in histories:
            paths = tuple(map(points, donors))
            occupied, known = geometry(paths)
            # Before possible extra sites, known positions are occupied.
            # This assertion only checks the native fixture, not an
            # independent proof of the existing blocked-zero result.
            assert occupied[6] == known[6]
            landings = sum((p*256+k) % M in known[14]
                           for p in occupied[6] for k in range(256))
            first_hop_cap = 625 * landings
            n = path_dp(paths, M, occupied, known)
            assert len(set(donors)) <= n <= first_hop_cap <= 15625
            peak = max(peak,n)
            below += n <= 11800
            tails[n] += 1
        if group == "repeated_modular_rejoin":
            assert peak >= 625
        print(group, "fixtures", len(histories), "peak", peak,
              "at or below 11800", below, "top counts", sorted(tails)[-8:])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    small_check()
    q5()
