"""Exact encoding mathematics for the CompactSHRINCS stateful research branch.

The functions count codewords and hash-chain links. They implement no signature
scheme and make no complete classical or quantum security claim.
"""

from __future__ import annotations

from functools import lru_cache
from math import comb
from typing import Iterable, Sequence


def _nonnegative_int(value: int, name: str) -> None:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")


def uniform_count(chains: int, radix: int, total: int) -> int:
    """Coefficient of x**total in (1 + ... + x**(radix-1))**chains.

    Inclusion-exclusion uses Python integers throughout. `total` is the sum of
    remaining verifier chain steps; counting is symmetric under complementation.
    """
    _nonnegative_int(chains, "chains")
    _nonnegative_int(radix, "radix")
    if radix < 1:
        raise ValueError("radix must be positive")
    if not isinstance(total, int) or isinstance(total, bool):
        raise ValueError("total must be an integer")
    if total < 0 or total > chains * (radix - 1):
        return 0
    if chains == 0:
        return int(total == 0)
    # Symmetry avoids unnecessarily large intermediate binomial coefficients.
    total = min(total, chains * (radix - 1) - total)
    return sum(
        (-1) ** j * comb(chains, j)
        * comb(total - j * radix + chains - 1, chains - 1)
        for j in range(min(chains, total // radix) + 1)
    )


def coefficient_table(caps: Iterable[int], limit: int | None = None) -> list[int]:
    """Independent sliding-window convolution of bounded chain polynomials."""
    caps = tuple(caps)
    for cap in caps:
        _nonnegative_int(cap, "cap")
    if limit is None:
        limit = sum(caps)
    _nonnegative_int(limit, "limit")
    row = [1]
    for cap in caps:
        length = min(limit, len(row) - 1 + cap) + 1
        next_row = []
        window = 0
        for s in range(length):
            if s < len(row):
                window += row[s]
            if 0 <= s - cap - 1 < len(row):
                window -= row[s - cap - 1]
            next_row.append(window)
        row = next_row
    return row


def balanced_caps(chains: int, links: int) -> tuple[int, ...]:
    _nonnegative_int(chains, "chains")
    _nonnegative_int(links, "links")
    if chains == 0:
        if links:
            raise ValueError("nonzero links require a chain")
        return ()
    q, r = divmod(links, chains)
    return (q + 1,) * r + (q,) * (chains - r)


def verifier_ceiling_capacity(chains: int, verify_links: int) -> int:
    """All-antichain capacity bound with arbitrary nonnegative chain caps.

    Project the antichain onto its first chains-1 coordinates, then pad the
    final coordinate to verify_links. Comparable vectors cannot share a prefix.
    """
    if chains < 1:
        raise ValueError("chains must be positive")
    _nonnegative_int(verify_links, "verify_links")
    return comb(verify_links + chains - 1, chains - 1)


def minimum_verifier_ceiling(chains: int, required_words: int) -> int:
    if required_words < 1:
        raise ValueError("required_words must be positive")
    if chains == 1 and required_words > 1:
        raise ValueError("a single chain admits only singleton antichains")
    hi = 1
    while verifier_ceiling_capacity(chains, hi) < required_words:
        hi *= 2
    lo = 0
    while lo < hi:
        mid = (lo + hi) // 2
        if verifier_ceiling_capacity(chains, mid) >= required_words:
            hi = mid
        else:
            lo = mid + 1
    return lo


def minimum_sum(chains: int, radix: int, required_words: int) -> int | None:
    """Least sum in the increasing half of the coefficient sequence."""
    if required_words < 1:
        raise ValueError("required_words must be positive")
    hi = chains * (radix - 1) // 2
    if uniform_count(chains, radix, hi) < required_words:
        return None
    lo = 0
    while lo < hi:
        mid = (lo + hi) // 2
        if uniform_count(chains, radix, mid) >= required_words:
            hi = mid
        else:
            lo = mid + 1
    return lo


def minimum_uniform_radix(chains: int, required_words: int) -> tuple[int, int]:
    """Minimize uniform radix, then verification sum, for a capacity threshold.

    This declared lexicographic objective is different from minimizing verifier
    links while allowing unlimited key-generation work. Exhaustive radix scan
    is cheap for the parameters in this research record.
    """
    if chains < 2 or required_words < 1:
        raise ValueError("need at least two chains and positive capacity")
    radix = 1
    while True:
        v = minimum_sum(chains, radix, required_words)
        if v is not None:
            return radix, v
        radix += 1


@lru_cache(maxsize=128)
def _suffix_rows(chains: int, radix: int, total: int) -> tuple[tuple[int, ...], ...]:
    return tuple(tuple(coefficient_table((radix - 1,) * k, total))
                 for k in range(chains + 1))


def _entry(rows: Sequence[Sequence[int]], k: int, s: int) -> int:
    return rows[k][s] if 0 <= s < len(rows[k]) else 0


def unrank(chains: int, radix: int, total: int, rank: int) -> tuple[int, ...]:
    """Lexicographic unranking of the exact constant-sum codebook."""
    n = uniform_count(chains, radix, total)
    if not isinstance(rank, int) or isinstance(rank, bool) or not 0 <= rank < n:
        raise ValueError("rank outside codebook")
    rows = _suffix_rows(chains, radix, total)
    result = []
    remaining = total
    for k in range(chains - 1, -1, -1):
        for digit in range(radix):
            count = _entry(rows, k, remaining - digit)
            if rank < count:
                result.append(digit)
                remaining -= digit
                break
            rank -= count
        else:
            raise AssertionError("unranking exhausted a nonempty block")
    assert remaining == 0 and rank == 0
    return tuple(result)


def rank_word(word: Sequence[int], radix: int, total: int) -> int:
    if any(not isinstance(x, int) or isinstance(x, bool) or not 0 <= x < radix
           for x in word) or sum(word) != total:
        raise ValueError("word outside codebook")
    rows = _suffix_rows(len(word), radix, total)
    rank = 0
    remaining = total
    for i, digit in enumerate(word):
        k = len(word) - i - 1
        rank += sum(_entry(rows, k, remaining - d) for d in range(digit))
        remaining -= digit
    return rank


def decode_digest(value: int, bits: int, chains: int, radix: int,
                  total: int) -> tuple[int, ...] | None:
    """Injective threshold decoder. Values >= capacity are rejected.

    When capacity exceeds the digest space, use only its first 2**bits ranks.
    Modulo reduction is intentionally absent from this decoder.
    """
    if bits < 1 or not isinstance(value, int) or not 0 <= value < 1 << bits:
        raise ValueError("invalid digest label")
    n = uniform_count(chains, radix, total)
    if value >= n:
        return None
    return unrank(chains, radix, total, value)


def wire_bytes(chains: int, depth: int, counter_bytes: int = 2,
               node_bytes: int = 16) -> int:
    """Pinned SHRINCS layout, changing only chain count/counter width.

    Height indicator:1; randomizer:16; index:ceil(min(depth,64)/8);
    grinding counter:counter_bytes; chains and full auth path:node_bytes each.
    This is a proposed protocol variant; the official format fixes 32 chains.
    """
    if chains < 1 or not 1 <= depth <= 255 or counter_bytes < 1 or node_bytes < 1:
        raise ValueError("invalid wire parameters")
    return 1 + 16 + (min(depth, 64) + 7) // 8 + counter_bytes + node_bytes * (chains + depth)


def accepted_labels(chains: int, radix: int, total: int, bits: int = 128) -> int:
    return min(1 << bits, uniform_count(chains, radix, total))


def conservative_tail_bits(n: int, bits: int, counter_bits: int) -> int:
    """Integer k with (1-p)**(2**counter_bits) <= 2**(-k).

    Uses 1-p <= exp(-p) <= 2**(-p), and k=floor(2**counter_bits*p).
    This is a per-fixed-message ROM count, not adaptive signer completeness.
    """
    if not 0 < n <= 1 << bits or counter_bits < 0:
        raise ValueError("invalid acceptance or counter size")
    return ((1 << counter_bits) * n) // (1 << bits)


def minimum_counter_bytes(n: int, bits: int, failure_bits: int) -> int:
    """Smallest byte width passing the conservative integer tail certificate."""
    if failure_bits < 1:
        raise ValueError("failure_bits must be positive")
    width = 1
    while conservative_tail_bits(n, bits, 8 * width) < failure_bits:
        width += 1
    return width
