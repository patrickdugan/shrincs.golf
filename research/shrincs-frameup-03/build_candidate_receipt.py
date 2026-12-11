#!/usr/bin/env python3
"""
Assemble the authoritative `candidate_receipt.json` for SHRINCS-FRAMEUP-03 by aggregating
verified Gate A, B, C, D, E, and Secondary Study receipts plus SHA-256 hashes of all Lean
proofs and scripts.
"""
import hashlib
import json
from pathlib import Path

DIR = Path(__file__).resolve().parent


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    ga = json.loads((DIR / "gate_a_receipt.json").read_text())
    gb = json.loads((DIR / "gate_b_receipt.json").read_text())
    gc = json.loads((DIR / "gate_c_receipt.json").read_text())
    gd = json.loads((DIR / "gate_d_receipt.json").read_text())
    ge = json.loads((DIR / "gate_e_tradeoffs_receipt.json").read_text())
    gs = json.loads((DIR / "reunion_distance_receipt.json").read_text())

    b108 = gb["adaptive_bills"]["108200"]
    fw_c = gc["full_width_firewall"]
    s1 = gs["full_width_2053"]["continuous_halving_s1"]

    lean_files = [
        "CooldownGeometry.lean",
        "RenewalTransfer.lean",
        "FirewallAndComposition.lean",
        "BudgetRecert.lean",
    ]
    hashes = {f: sha256_file(DIR / f) for f in lean_files if (DIR / f).exists()}
    for jf in [
        "gate_a_receipt.json",
        "gate_b_receipt.json",
        "gate_c_receipt.json",
        "gate_d_receipt.json",
        "gate_e_tradeoffs_receipt.json",
        "reunion_distance_receipt.json",
    ]:
        hashes[jf] = sha256_file(DIR / jf)

    receipt = {
        "study": "SHRINCS-FRAMEUP-03",
        "title": "Certified Cooldown Renewal and Ring Soundness",
        "branch": "research/shrincs-frameup-03",
        "source_pins": {
            "fork_repo": "patrickdugan/shrincs.golf",
            "base_research_commit": "68f0597e98a9c4b889ad41e68a15b15b8b950eba",
            "contest_repo": "Layr-Labs/shrincs.golf",
            "contest_commit": "77365c73668d2ae7288bb1b7112b69157738baad",
            "upstream_ring_repo": "bramcohen/layered-ring-hash-signatures",
            "upstream_ring_commit": "f879f214997e0a8a33397d1c5a510745e28b4f25",
        },
        "contest_contract": {
            "submission_dir_modified": False,
            "rv64im_image_built": False,
            "lean_contest_acceptance_proof": False,
            "research_root": "research/shrincs-frameup-03",
        },
        "frozen_parameters": {
            "sig_bytes": 2748,
            "ring_width_m": 2053,
            "ring_shift_s": 1,
            "ring_X0": 1027,
            "prefix_P": 10,
            "ring_R": 39,
            "total_D": 49,
            "cap_c": 6,
            "block_g": 5,
            "sum_E": 12,
            "HMSG_T": 108200,
            "global_digest_cap_log2": 25,
            "global_digest_cap_calls": 33554432,
            "TLO": 80,
            "THI": 2617,
            "N": gd["parameters"]["N"],
            "L": gd["parameters"]["L"],
            "w": gd["parameters"]["w"],
            "V": gd["parameters"]["V"],
            "CHI": gd["parameters"]["CHI"],
            "verify_calls": gd["verify_calls"],
            "verify_ceiling": gd["verify_ceiling"],
        },
        "gate_verdicts": {
            "gate_a_cooldown_geometry": {
                "status": "PROVED",
                "lean_file": "CooldownGeometry.lean",
                "theorems": 16,
                "permitted_axioms_only": True,
                "key_results": {
                    "M_prime": 2053,
                    "X_seam": ga["full_width_2053"]["X_seam"],
                    "zero_cooldown_pm2_d_le": 9,
                    "wrap_d10_pm2": ga["full_width_2053"]["h_pm2_d10"],
                    "tail_pm2_le": ga["full_width_2053"]["h_pm2_d38"],
                    "zero_cooldown_pm4_d_le": 8,
                    "wrap_d9_pm4": ga["full_width_2053"]["h_pm4_d9"],
                    "wrap_d10_pm4": ga["full_width_2053"]["h_pm4_d10"],
                    "tail_pm4_le": ga["full_width_2053"]["h_pm4_d38"],
                    "reduced_primes_checked": len(ga["reduced_fixtures"]),
                    "markov_max_actual_div_hsound": 1.0,
                    "empirical_mean_1_over_m_violations_pm2": ga["full_width_2053"]["exact_absorbing_markov_audit"]["pm2"]["times_empirical_mean_1_over_m_violated"],
                    "empirical_mean_1_over_m_violations_pm4": ga["full_width_2053"]["exact_absorbing_markov_audit"]["pm4"]["times_empirical_mean_1_over_m_violated"],
                },
            },
            "gate_b_renewal_transfer_operator": {
                "status": "FAILED",
                "sub_verdicts": {
                    "single_donor_T6_dONF_coupling_and_domination": "PROVED",
                    "poisson_mean_acc_muLo_lt_c_and_zero_cliff_tail": "PROVED",
                    "multi_donor_matrix_replay_in_lean": "OPEN",
                    "adaptive_closing_bill_lt_1_at_108200": "FAILED",
                },
                "lean_file": "RenewalTransfer.lean",
                "theorems": 14,
                "operator": gb["operator"],
                "permitted_axioms_only": True,
                "key_results": {
                    "strong_mu_lo_bits": -1.0 * __import__("math").log2(gb["strong"]["mu_lo"]),
                    "strong_mu_hi_bits": -1.0 * __import__("math").log2(gb["strong"]["mu_hi"]),
                    "strong_mu_tot_bits": -1.0 * __import__("math").log2(gb["strong"]["mu_tot"]),
                    "weak_mu_tot_bits": -1.0 * __import__("math").log2(gb["weak"]["mu_tot"]),
                    "acc_muLo_units_2_m127": b108["ey_u"],
                    "D_gap_units_2_m127": b108["D_u"],
                    "acc_muHi_units_2_m127": b108["ehi_u"],
                    "pathle_split_envelope": gb.get("pathle_split_envelope"),
                    "pathle_Bs_108200_units_2_m127": b108["Bs_u"],
                    "pathle_bill_rateA_108200": b108["bill_rateA"],
                    "pathle_bill_rateB_108200": b108["bill_rateB"],
                    "closing_bill_below_1_at_108200": b108["pass"],
                    "reduced_domination_checks_passed": f"{sum(1 for x in gb['reduced_domination_checks'] if x['dominates'])}/{len(gb['reduced_domination_checks'])}",
                    "preserved_negative_results": {
                        "M3_absorbing_MAX": {"q18_bits": 102.23, "verdict": "FAILED (-6.1 b loss)"},
                        "T5_ON_to_absorbing_MAX": {"q18_bits": 105.5242, "muLo_bits": 108.9771, "acc_muLo_units_2_m127": 2.4615, "verdict": "FAILED (acc*muLo = 2.46 > c = 0.948)"},
                        "T6_dONF_ablation_u4_and_shared_to_C2": {"q10_bits": 114.1744, "q18_bits": 107.4148, "note": "Fixing u=4 recovers +0.40 b and shared->MAX recovers +0.08 b; remaining ~0.5 b comes from 5-step W1=1/1024 block smearing."},
                    },
                },
                "remaining_mechanization_gap": "Single-donor T_6_dONF coupling/domination and exact rational Poisson mean/tail bounds (`acc*muLo = 0.88536 < c`, `acc*muHi = 0.00474`) are Lean 4 kernel-verified (`14/14` theorems); however, full PathLe-split closing bill still exceeds 1.0 at frozen `HMSG_T = 108,200` because `D_gap = 0.06279` amplifies the diagonal PathLe variance penalty, and mechanized Lean replay of the 6-state multi-donor GEMM matrix product remains OPEN.",
            },
            "gate_c_adaptive_composition_and_firewall": {
                "status": "OPEN",
                "sub_verdicts": {
                    "structural_graph_and_domain_freshness": "PROVED",
                    "numsec_additive_firewall_1e_4_at_m2053": "FAILED",
                    "absorbed_into_muLo_mean_below_c": "NUMERICALLY_SUPPORTED",
                    "full_vcvio_suf_cma_instantiation": "OPEN",
                },
                "lean_file": "FirewallAndComposition.lean",
                "theorems": 12,
                "permitted_axioms_only": True,
                "key_results": {
                    "pr_e_eq_c": gc["pr_e_eq_c"],
                    "p_rev": gc["p_rev"],
                    "M_boost_q12": gc["free_sib_boost"]["12"],
                    "M_boost_q18": gc["free_sib_boost"]["18"],
                    "full_width_firewall": fw_c,
                },
            },
            "gate_d_budget_recertification": {
                "status": "PROVED",
                "lean_file": "BudgetRecert.lean",
                "theorems": 17,
                "permitted_axioms_only": True,
                "key_results": {
                    "wire_bits_base": gd["wire_bits_base"],
                    "wire_bits_2scan": gd["wire_bits_2scan"],
                    "wire_spare_bits_2scan": 21984.0 - gd["wire_bits_2scan"],
                    "verify_calls": gd["verify_calls"],
                    "verify_ceiling": gd["verify_ceiling"],
                    "X_cheb": gd["X_cheb"],
                    "X_cheb4": gd["X_cheb4"],
                    "XK_cheb": gd["XK_cheb"],
                    "XK_cheb4": gd["XK_cheb4"],
                    "cheb4_signing_savings_calls": sum(gd["X_cheb"]) - sum(gd["X_cheb4"]),
                    "cheb4_keygen_savings_calls": gd["XK_cheb"] - gd["XK_cheb4"],
                    "keygen_cheb4": gd["keygen_cheb4"],
                    "keygen_spare_calls": 395263 - gd["keygen_cheb4"],
                    "LMAX": gd["LMAX"],
                    "signing_mgf_tot": gd["signing_mgf_cheb4"]["tot_mgf"],
                    "signing_mgf_cap": 65536.0,
                    "signing_eq_calls": gd["signing_mgf_cheb4"]["eq_total_calls"],
                    "signing_spare_calls": gd["signing_mgf_cheb4"]["spare_calls"],
                    "completeness_2_25_mean_hits_15_16": gd["completeness_fuel_2_25"]["mean_hits_15_16"],
                    "completeness_all_2_256_union_bound_le": "2^-159 << 2^-128",
                },
            },
            "gate_e_implementation_decision": {
                "status": "HOLD_NO_RV64IM",
                "rv64im_started": False,
                "blocking_reasons": [
                    "Gate B PathLe-split closing bill exceeds 1.0 at frozen `HMSG_T = 108,200` under certified `T_6_dONF` (`acc*muLo = 0.88536 < c = 0.94815` passes mean, but `D_gap = 0.06279` amplifies diagonal PathLe variance penalty above `1.0`).",
                    "Gate C additive firewall (`fire = 10^-4 * 2^-127`) FAILS at m = 2053 (`acc * E[cov - cov_D] = 0.3378 * 2^-127` on `T_6_dONF`, `3,378x` fire and `6.5x` the `0.05185` spare above `c`; even at uniform `1/1982` it is `0.126 * 2^-127`, `1,260x` fire) because 1 free `c=6` sibling yields `M_boost(12) = 262.5x` and rare `e=6` join+combine yields `17,494x`.",
                    "Full VCVio SUF-CMA composition (`ShrincsGolf/Security.lean` instantiation) and mechanized Lean replay of the multi-donor `T_6_dONF` transfer table remain OPEN.",
                ],
                "quantified_repairs": {
                    "option_1_widen_ring_within_existing_sign_spare": {
                        "change": "Raise prime ring width m from 2053 to m = 2411 (keeping P = 10, 2,748 B wire, 2,254 verify, HMSG_T = 108,200)",
                        "fts_build_exact": 702521,
                        "fts_build_delta_exact": "+100,061 calls (fits inside +118,896 spare -> +18,835 spare remaining)",
                        "cov_D_improvement": "3.08x (+1.62 bits)",
                        "additive_comb_firewall_est": "~0.030 x 2^-127 (< 0.0518 spare above c; still > 10^-4)",
                    },
                    "option_2_absorb_comb_into_muLo": {
                        "change": "Keep m = 2053, HMSG_T = 108,200; fold `cov - cov_D` inside `E[cov]` before quadratic `(x - c)_+` bound and prove a second-moment `E[(cov - cov_D)^2]` bound in `CenValue`",
                    },
                    "option_3_raise_HMSG_T_with_2_26_cap": {
                        "change": "Above HMSG_T = 118,225 (exact 2^25 completeness ceiling at 15/16 goodpos), use 2^26 cap (2-bit scan index); fits 2,748 B for HMSG_T >= 150,000 because THI shrinks",
                    },
                },
            },
        },
        "secondary_research_reunion_distance": {
            "status": "PROVED_AND_NUMERICALLY_SUPPORTED",
            "schedules_tested": 10,
            "full_width_2053_continuous_halving_s1": s1,
            "s1_uniquely_maximizes_d_min": True,
            "reduced_rings_tested": ["m29_P3_R11", "m37_P4_R10", "m67_P4_R10"],
            "pearson_r_dmin_vs_pois_cov_bits": {"m29": 0.59, "m37": 0.57, "m67": 0.57},
        },
        "artifact_sha256": hashes,
    }

    out = DIR / "candidate_receipt.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Wrote authoritative {out.name} ({len(hashes)} SHA-256 entries).")


if __name__ == "__main__":
    main()
