"""Exact diagnostics for the layer-0 independent path decomposition.

Uses the root-bit convention of water_fixed.points (layer i has i+1
bits). This checks marginal kernels, not the aggregate water budgets.
No dependencies beyond the Python standard library.
"""
from fractions import Fraction as F
from math import comb

M = 2203
SEAM = 2048
CAP = F(15, 32768)


def count(n, r):
    """Multiplicity of residue r in [0,n)."""
    assert 0 <= r < M
    return (n + M - 1 - r) // M


def off_prefix(layer, prefix):
    """Exact integer law after excluding the target's 11-bit prefix."""
    assert layer >= 10 and 0 <= prefix < SEAM
    width = 1 << (layer - 10)
    n = SEAM * width
    start = prefix * width
    return [count(n, r) - count(width, (r - start) % M) for r in range(M)]


def run():
    # Mixture weights for iid labelled donors, before any depth tests.
    for q in range(1, 33):
        weights = [F(comb(q, k) * (SEAM - 1) ** (q - k), SEAM ** q)
                   for k in range(q + 1)]
        assert sum(weights) == 1
        assert sum(k * w for k, w in enumerate(weights)) == F(q, SEAM)
    print('binomial seam mixture: all 32 loads PASS')

    for layer in (10, 14, 15):
        width = 1 << (layer - 10)
        n = SEAM * width
        conditional_max = F(0)
        submass_max = F(0)
        for prefix in range(SEAM):
            law = off_prefix(layer, prefix)
            assert min(law) >= 0 and sum(law) == n - width
            conditional_max = max(conditional_max, F(max(law), n - width))
            submass_max = max(submass_max, F(max(law), n))
        assert conditional_max == submass_max * F(SEAM, SEAM - 1)
        print(f'layer {layer}: conditional={conditional_max}; submass={submass_max}')
        if layer >= 14:
            assert conditional_max == F(15, 32752) > CAP
            assert submass_max == CAP

    # Fixed initial branch bit: age counts that bit as age 1.
    # There are only age-1 subsequent independent bits.
    for age in range(1, 18):
        n = 1 << (age - 1)
        peak = F(count(n, 0), n)
        if age == 15:
            assert peak == F(1, 2048) > CAP
            print(f'age {age} (14 free bits): conditional={peak}')
        if age >= 16:
            assert peak <= CAP
    print('15 fresh bits after divergence: density cap PASS')

    # In the unreduced coordinate, diverged prefixes differ by at most
    # 2^age-1 and cannot be equal. For age <= 10 they cannot hit either
    # adjacent-parent residue either (distance 1101 or 1102).
    for age in range(1, 11):
        assert all(d % M not in (0, 1101, 1102)
                   for d in range(1, 1 << age))
    print('cooldown ages 1..10: equality/adjacent-parent exclusion PASS')

    # A pair's split layer alone does not determine its later residue
    # geometry. Both pairs split at the root; one re-meets at layer 11.
    def pair_mass(a, b):
        return F(sum(count(4096, r) for r in {a % M, b % M}), 4096)
    assert (0 ^ 2204).bit_length() == (0 ^ 2203).bit_length() == 12
    assert pair_mass(0, 2204) == F(1, 1024)
    assert pair_mass(0, 2203) == F(1, 2048)
    print('same-split pair union masses: 1/1024 and 1/2048')
    print('KERNEL_DIAGNOSTICS_PASS; PATH_ROOM_OPEN; PAIR_ROOM_OPEN')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    run()
