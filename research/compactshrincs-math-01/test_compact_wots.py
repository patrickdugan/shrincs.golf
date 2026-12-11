"""Independent finite-model checks; run with unittest discovery from the root."""

import itertools
import unittest
from collections import Counter

from compact_wots import (
    accepted_labels, balanced_caps, coefficient_table, conservative_tail_bits,
    decode_digest, minimum_counter_bytes, minimum_sum, minimum_uniform_radix,
    minimum_verifier_ceiling, rank_word, uniform_count, unrank,
    verifier_ceiling_capacity, wire_bytes,
)


def poset_width(words):
    """Dilworth width via independent maximum matching on strict comparability."""
    edges = [[j for j, y in enumerate(words)
              if x != y and all(a <= b for a, b in zip(x, y))]
             for x in words]
    matched = {}

    def augment(i, seen):
        for j in edges[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in matched or augment(matched[j], seen):
                matched[j] = i
                return True
        return False

    count = sum(augment(i, set()) for i in range(len(words)))
    return len(words) - count


class CompactWotsTests(unittest.TestCase):
    def test_counts_against_exhaustive_words(self):
        for ell in range(1, 5):
            for w in range(1, 6):
                actual = Counter(map(sum, itertools.product(range(w), repeat=ell)))
                table = coefficient_table((w - 1,) * ell)
                for v in range(ell * (w - 1) + 1):
                    self.assertEqual(uniform_count(ell, w, v), actual[v])
                    self.assertEqual(table[v], actual[v])

    def test_boundary_counts(self):
        self.assertEqual(uniform_count(0, 5, 0), 1)
        self.assertEqual(uniform_count(0, 5, 1), 0)
        self.assertEqual(uniform_count(5, 4, -1), 0)
        self.assertEqual(uniform_count(5, 4, 16), 0)
        self.assertEqual(coefficient_table(()), [1])
        with self.assertRaises(ValueError):
            uniform_count(2, 0, 0)

    def test_rank_unrank_against_literal_lexicographic_order(self):
        for ell in range(1, 5):
            for w in range(2, 5):
                buckets = {}
                for word in itertools.product(range(w), repeat=ell):
                    buckets.setdefault(sum(word), []).append(word)
                for v, words in buckets.items():
                    for i, word in enumerate(words):
                        self.assertEqual(unrank(ell, w, v, i), word)
                        self.assertEqual(rank_word(word, w, v), i)

    def test_large_rank_endpoints_and_interior(self):
        for ell, w, v in [(32, 16, 240), (20, 92, 835), (18, 155, 1314)]:
            n = uniform_count(ell, w, v)
            for i in [0, 1, n // 3, n // 2, n - 2, n - 1]:
                word = unrank(ell, w, v, i)
                self.assertEqual(rank_word(word, w, v), i)
                self.assertEqual(sum(word), v)
                self.assertTrue(all(0 <= d < w for d in word))

    def test_threshold_fibers_exhaustively(self):
        for ell, w, v, bits in [(3, 3, 3, 4), (4, 4, 6, 5), (2, 2, 1, 3)]:
            outputs = Counter(decode_digest(x, bits, ell, w, v) for x in range(1 << bits))
            rejected = outputs.pop(None, 0)
            self.assertTrue(all(value == 1 for value in outputs.values()))
            self.assertEqual(len(outputs), accepted_labels(ell, w, v, bits))
            self.assertEqual(rejected + len(outputs), 1 << bits)

    def test_modulo_reduction_violates_singleton_fiber(self):
        n, domain = 7, 16
        counts = Counter(x % n for x in range(domain))
        self.assertEqual(max(counts.values()), 3)
        self.assertGreater(max(counts.values()) / domain, 1 / domain)

    def test_constant_sum_antichains(self):
        for ell, w in [(2, 5), (3, 4), (4, 3)]:
            v = ell * (w - 1) // 2
            words = [x for x in itertools.product(range(w), repeat=ell) if sum(x) == v]
            for x, y in itertools.combinations(words, 2):
                self.assertFalse(all(a <= b for a, b in zip(x, y)))
                self.assertFalse(all(a >= b for a, b in zip(x, y)))

    def test_truncated_mixed_box_width_via_matching(self):
        for caps in [(1, 2), (0, 3, 1), (2, 2, 2), (1, 3, 2)]:
            table = coefficient_table(caps)
            for ceiling in range(sum(caps) + 1):
                words = [x for x in itertools.product(*(range(r + 1) for r in caps))
                         if sum(x) <= ceiling]
                width = poset_width(words)
                self.assertEqual(width, table[min(ceiling, sum(caps) // 2)])
                self.assertLessEqual(width, verifier_ceiling_capacity(len(caps), ceiling))

    def test_balanced_caps_dominate_every_coefficient(self):
        for ell in range(2, 5):
            for caps in itertools.product(range(5), repeat=ell):
                left = coefficient_table(caps)
                right = coefficient_table(balanced_caps(ell, sum(caps)))
                self.assertTrue(all(a <= b for a, b in zip(left, right)))

    def test_inclusion_exclusion_at_research_parameters(self):
        rows = [(32, 16, 240), (18, 155, 1314), (19, 117, 1069),
                (20, 92, 835), (21, 73, 721), (22, 60, 596),
                (20, 66, 512), (22, 43, 397), (21, 54, 441),
                (20, 64, 577)]
        for ell, w, v in rows:
            self.assertEqual(uniform_count(ell, w, v),
                             coefficient_table((w - 1,) * ell, v)[v])

    def test_lexicographic_parameter_objective(self):
        n = uniform_count(32, 16, 240)
        w, v = minimum_uniform_radix(20, n)
        self.assertEqual((w, v), (92, 835))
        self.assertGreaterEqual(uniform_count(20, w, v), n)
        self.assertLess(uniform_count(20, w, v - 1), n)
        for previous in range(1, w):
            self.assertLess(uniform_count(20, previous, 20 * (previous - 1) // 2), n)

    def test_hard_verifier_bounds(self):
        self.assertEqual(minimum_verifier_ceiling(20, 1 << 112), 462)
        self.assertEqual(minimum_verifier_ceiling(20, 1 << 108), 398)
        self.assertIsNone(minimum_sum(20, 16, 1 << 112))

    def test_counter_width_accounts_for_exhaustion(self):
        good = uniform_count(20, 92, 835)
        small = uniform_count(20, 64, 577)
        self.assertGreaterEqual(conservative_tail_bits(good, 128, 16), 128)
        self.assertEqual(conservative_tail_bits(small, 128, 16), 1)
        self.assertEqual(minimum_counter_bytes(good, 128, 134), 2)
        self.assertEqual(minimum_counter_bytes(small, 128, 134), 3)

    def test_wire_matches_pinned_spec_and_widened_counter(self):
        self.assertEqual(wire_bytes(32, 1), 548)
        self.assertEqual(wire_bytes(32, 4), 596)
        self.assertEqual(wire_bytes(32, 6), 628)
        self.assertEqual(wire_bytes(20, 4), 404)
        self.assertEqual(wire_bytes(20, 6), 436)
        self.assertEqual(wire_bytes(20, 4, 3), 405)
        self.assertEqual(wire_bytes(20, 9) - wire_bytes(20, 8), 17)
        self.assertEqual(wire_bytes(20, 65) - wire_bytes(20, 64), 16)

    def test_reject_malformed_ranks_and_words(self):
        for rank in [-1, uniform_count(20, 92, 835)]:
            with self.assertRaises(ValueError):
                unrank(20, 92, 835, rank)
        with self.assertRaises(ValueError):
            rank_word((0, 3), 3, 3)
        with self.assertRaises(ValueError):
            rank_word((0, 1), 3, 3)
        with self.assertRaises(ValueError):
            decode_digest(16, 4, 3, 3, 3)


if __name__ == "__main__":
    unittest.main()
