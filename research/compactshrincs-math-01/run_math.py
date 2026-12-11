"""Rebuild deterministic exact counts, tables and check receipts with Python 3."""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

from compact_wots import (
    balanced_caps, coefficient_table, conservative_tail_bits,
    minimum_counter_bytes, minimum_sum, minimum_uniform_radix,
    minimum_verifier_ceiling, uniform_count, verifier_ceiling_capacity, wire_bytes,
)


BITS = 128
DOMAIN = 1 << BITS
BASE = uniform_count(32, 16, 240)


def fraction_record(numerator, denominator):
    f = Fraction(numerator, denominator)
    return {"numerator": str(f.numerator), "denominator": str(f.denominator)}


def display(value):
    return format(value, ".12f")


def row(name, chains, radix, verify):
    n = uniform_count(chains, radix, verify)
    dp = coefficient_table((radix - 1,) * chains, verify)[verify]
    assert dp == n
    accepted = min(DOMAIN, n)
    with localcontext() as ctx:
        ctx.prec = 70
        p = Decimal(accepted) / DOMAIN
        log_n = Decimal(n).ln() / Decimal(2).ln()
        fail_log2 = ((Decimal(1) - p).ln() * (1 << 16) / Decimal(2).ln()
                     if accepted < DOMAIN else Decimal("-Infinity"))
        expected = Decimal(DOMAIN) / accepted
        failure = (Decimal(1) - p) ** (1 << 16)
        capped_expected = (1 - failure) / p
    cbytes = minimum_counter_bytes(accepted, BITS, 134)
    return {
        "name": name, "chains": chains, "radix": radix,
        "verify_chain_links": verify,
        "sign_chain_links": chains * (radix - 1) - verify,
        "keygen_chain_links_per_leaf": chains * (radix - 1),
        "payload_bytes": 16 * chains,
        "wire_16_slots_current_counter_bytes": wire_bytes(chains, 4),
        "wire_64_slots_current_counter_bytes": wire_bytes(chains, 6),
        "codeword_count_exact": str(n), "digest_domain_exact": str(DOMAIN),
        "accepted_labels_exact": str(accepted),
        "acceptance_probability_exact": fraction_record(accepted, DOMAIN),
        "mean_trials_exact": fraction_record(DOMAIN, accepted),
        "mean_trials_decimal": display(expected),
        "mean_trials_definition": "unbounded geometric search to acceptance",
        "counter16_expected_attempts_until_success_or_exhaustion_decimal": display(capped_expected),
        "log2_codeword_count_decimal": display(log_n),
        "counter16_fail_log2_decimal": display(fail_log2),
        "counter16_tail_exponent_conservative": conservative_tail_bits(accepted, BITS, 16),
        "counter_bytes_for_per_message_2_pow_minus134_conservative": cbytes,
        "wire_16_slots_certified_counter_bytes": wire_bytes(chains, 4, cbytes),
        "wire_64_slots_certified_counter_bytes": wire_bytes(chains, 6, cbytes),
        "independent_dp_check": True,
    }


def write_csv(path, rows):
    fields = list(rows[0])
    out = io.StringIO(newline="")
    writer = csv.DictWriter(out, fields, lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    path.write_text(out.getvalue())


def build(output):
    output.mkdir(parents=True, exist_ok=True)
    baseline = row("official_stateful_baseline", 32, 16, 240)
    matched = []
    for chains in range(18, 23):
        radix, verify = minimum_uniform_radix(chains, BASE)
        item = row(f"matched_grind_{chains}", chains, radix, verify)
        assert int(item["codeword_count_exact"]) >= BASE
        assert uniform_count(chains, radix, verify - 1) < BASE
        assert radix == 1 or uniform_count(chains, radix - 1,
                                          chains * (radix - 2) // 2) < BASE
        item["objective"] = "minimum uniform radix, then minimum verification sum; N>=N_baseline"
        matched.append(item)
    inherited = [row("golf_layer20_66_512", 20, 66, 512),
                 row("golf_layer22_43_397", 22, 43, 397),
                 row("golf_layer21_54_441", 21, 54, 441)]
    budgets = []
    for grind_bits in (6, 8, 12, 16, 20):
        for chains in range(18, 23):
            required = 1 << (BITS - grind_bits)
            radix, verify = minimum_uniform_radix(chains, required)
            item = row(f"mean_le_2pow{grind_bits}_chains{chains}", chains, radix, verify)
            item["mean_budget_bits"] = grind_bits
            item["verifier_links_unbounded_chain_lower_bound"] = minimum_verifier_ceiling(chains, required)
            budgets.append(item)
    hard_bounds = []
    for chains in range(18, 23):
        capacity = verifier_ceiling_capacity(chains, 240)
        caps = balanced_caps(chains, 480)
        exact_width = coefficient_table(caps)[240]
        with localcontext() as ctx:
            ctx.prec = 70
            log2_min_grind = (Decimal(DOMAIN) / capacity).ln() / Decimal(2).ln()
            log2_fixed = (Decimal(DOMAIN) / exact_width).ln() / Decimal(2).ln()
        hard_bounds.append({
            "chains": chains, "verifier_links_ceiling": 240,
            "all_antichain_capacity_upper_exact": str(capacity),
            "mean_trials_lower_exact": fraction_record(DOMAIN, capacity),
            "log2_mean_trials_lower_decimal": display(log2_min_grind),
            "fixed_total_links": 480, "optimal_balanced_caps": list(caps),
            "fixed_links_capacity_upper_exact": str(exact_width),
            "log2_fixed_links_mean_trials_lower_decimal": display(log2_fixed),
        })
    # Verifier/keygen Pareto frontier under the fixed original mean-trial bound.
    # Each radix supplies its minimum eligible verification sum. Radices <=256
    # are a declared finite search domain, not a global optimum claim.
    frontiers = []
    for chains in range(18, 23):
        best_verify = None
        for radix in range(2, 257):
            verify = minimum_sum(chains, radix, BASE)
            if verify is None or (best_verify is not None and verify >= best_verify):
                continue
            best_verify = verify
            n = uniform_count(chains, radix, verify)
            assert coefficient_table((radix - 1,) * chains, verify)[verify] == n
            frontiers.append({
                "chains": chains, "radix": radix, "verify_chain_links": verify,
                "keygen_chain_links_per_leaf": chains * (radix - 1),
                "sign_chain_links": chains * (radix - 1) - verify,
                "codeword_count_exact": str(n),
                "wire_16_slots_bytes": wire_bytes(chains, 4),
                "wire_64_slots_bytes": wire_bytes(chains, 6),
            })
    # Explicit witnesses make the ranking algorithm directly replayable.
    from compact_wots import rank_word, unrank
    witnesses = []
    n20 = uniform_count(20, 92, 835)
    for rank in [0, 1, n20 // 2, n20 - 2, n20 - 1]:
        word = unrank(20, 92, 835, rank)
        assert rank_word(word, 92, 835) == rank
        witnesses.append({"rank": str(rank), "remaining_chain_steps": list(word)})
    receipt = {
        "schema": "compactshrincs-math-01/v1", "date": "2026-12-11",
        "base_repository_commit": "fe281f4f52a2a28e3776505ec6498cceaea702cc",
        "official_spec_commit": "4a01ad55578d83931ffa4b29f6a8931691725a12",
        "digest_bits": BITS, "hash_node_bytes": 16,
        "orientation": "code digits count remaining verifier chain steps",
        "decoder": "128-bit threshold rejection, then lexicographic unrank; singleton fibers",
        "scope": "exact encoding counts and chain links; complete signature security open",
        "baseline": baseline, "matched_baseline_grinding": matched,
        "inherited_golf_parameters_stateful_projection": inherited,
        "mean_trial_budget_candidates": budgets,
        "hard_verifier_bounds": hard_bounds,
        "frontier_search": {"uniform_radix_min": 2, "uniform_radix_max": 256,
                            "capacity_threshold": str(BASE), "points": len(frontiers)},
        "rank_unrank_witnesses_20_92_835": witnesses,
        "tail_semantics": {
            "exact": "((2^128 - accepted_labels)/2^128)^(2^counter_bits)",
            "decimal_logs": "70-digit Decimal logarithms; display only",
            "integer_certificate": "failure <= 2^-floor(2^counter_bits*accepted_labels/2^128)",
            "target": "per fixed message 2^-134; 64-message union bound 2^-128 if fresh-trial assumptions hold",
        },
    }
    table_fields = ["name", "chains", "radix", "verify_chain_links", "sign_chain_links",
                    "keygen_chain_links_per_leaf", "payload_bytes", "mean_trials_decimal",
                    "wire_16_slots_current_counter_bytes", "wire_64_slots_current_counter_bytes",
                    "counter16_tail_exponent_conservative", "codeword_count_exact"]
    write_csv(output / "candidate_table.csv", [{k: r[k] for k in table_fields}
                                               for r in [baseline, *matched]])
    write_csv(output / "frontier.csv", frontiers)
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    source = Path(__file__).resolve().parent
    hashed = {name: hashlib.sha256((source / name).read_bytes()).hexdigest()
              for name in ("compact_wots.py", "run_math.py", "test_compact_wots.py")}
    for name in ("receipt.json", "candidate_table.csv", "frontier.csv"):
        hashed[name] = hashlib.sha256((output / name).read_bytes()).hexdigest()
    (output / "math_hashes.json").write_text(json.dumps(hashed, indent=2, sort_keys=True) + "\n")
    return {"candidate_rows": 1 + len(matched) + len(inherited) + len(budgets),
            "frontier_points": len(frontiers), "independent_dp_checks": 1 + len(matched) + len(inherited) + len(budgets) + len(frontiers),
            "hard_bound_rows": len(hard_bounds), "rank_witnesses": len(witnesses)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(build(args.out_dir), sort_keys=True))
