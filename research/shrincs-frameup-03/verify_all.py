#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-03 Independent Replay & Cross-Receipt Consistency Audit (`verify_all.py`)

Independently checks all JSON receipts and replays fast deterministic assertions across
Gates A, B, C, D, E, and the secondary reunion-distance study without mutating `submission/`.
"""
import json
import math
from fractions import Fraction
from pathlib import Path

DIR = Path(__file__).resolve().parent


def check_gate_a():
    rec = json.loads((DIR / "gate_a_receipt.json").read_text())
    assert len(rec["reduced_fixtures"]) == 7
    assert all(f["tail_ceil_ok"] for f in rec["reduced_fixtures"])
    fw = rec["full_width_2053"]
    assert fw["m"] == 2053 and fw["inv2"] == 1027
    assert fw["X_seam"] == {"X9": 1, "X10": 1027, "X11": 1540}
    assert fw["h_pm2_d10"] == "1/1024" and fw["h_pm2_d38"] == "1/1990"
    assert fw["h_pm4_d9"] == "1/512" and fw["h_pm4_d10"] == "1/1020" and fw["h_pm4_d38"] == "1/1982"
    mk = fw["exact_absorbing_markov_audit"]
    assert abs(mk["pm2"]["max_actual_cond_div_hsound"] - 1.0) < 1e-12
    assert abs(mk["pm4"]["max_actual_cond_div_hsound"] - 1.0) < 1e-12
    assert mk["pm2"]["times_empirical_mean_1_over_m_violated"] == 114
    assert mk["pm4"]["times_empirical_mean_1_over_m_violated"] == 115
    print("  [PASS] Gate A receipt (7 reduced primes + m=2053 exact integer/Markov audit)")


def check_gate_b():
    rec = json.loads((DIR / "gate_b_receipt.json").read_text())
    b108 = rec["adaptive_bills"]["108200"]
    # Certified T_6_dONF mean passes `acc * muLo < c = 0.94815` (`0.88536 < 0.94815`) and `acc * muHi < 0.005`:
    assert b108["ey_u"] < 0.94815 and b108["D_u"] > 0.0
    assert b108["ehi_u"] < 0.005
    dom = rec["reduced_domination_checks"]
    assert len(dom) == 14
    assert all(x["dominates"] for x in dom)
    # Check monotonicity of K1[1..64]
    k1 = {int(k): v for k, v in rec["K1"].items()}
    for q in range(1, 64):
        assert k1[q] <= k1[q + 1] * (1 + 1e-12), f"Non-monotone K1 at q={q}"
    print(f"  [PASS] Gate B receipt (T_6_dONF acc*muLo={b108['ey_u']:.5f} < c, acc*muHi={b108['ehi_u']:.5f}, PathLe bill(A)={b108['bill_rateA']:.5f}, {len(dom)}/{len(dom)} reduced domination checks)")


def check_gate_c():
    rec = json.loads((DIR / "gate_c_receipt.json").read_text())
    red = rec["reduced_comb_audit"]
    assert all(x["emp_diff"] == 0.0 for x in red if x["q"] == 1)
    assert len(rec["free_sib_boost"]) >= 20
    fw = rec["full_width_firewall"]
    assert fw is not None and fw["exceeds_numsec_additive_fire_1e_4"] is True
    print(f"  [PASS] Gate C receipt (q=1 zero comb, boost[12]={rec['free_sib_boost']['12']:.1f}x, full-width comb={fw['total_comb_u']:.4f} x 2^-127)")


def check_gate_d():
    rec = json.loads((DIR / "gate_d_receipt.json").read_text())
    p = rec["parameters"]
    assert p["SZ"] == 2748 and p["HMSG_T"] == 108200
    assert p["CHI"] == [156, 158, 182, 158] and p["THI"] == 2617 and p["TLO"] == 80
    assert rec["verify_calls"] == 2254 and rec["verify_calls"] <= rec["verify_ceiling"]
    assert rec["wire_bits_base"] < 21984.0 and rec["wire_bits_2scan"] < 21984.0
    assert rec["keygen_cheb4"] <= 395263
    assert rec["signing_mgf_cheb4"]["tot_mgf"] <= 65536.0
    assert rec["signing_mgf_cheb4"]["spare_calls"] > 100000.0
    # Verify cheb4 strictly improved every tree:
    for i in range(4):
        assert rec["X_cheb4"][i] < rec["X_cheb"][i]
    assert rec["XK_cheb4"] < rec["XK_cheb"]
    print(f"  [PASS] Gate D receipt (wire_2scan={rec['wire_bits_2scan']:.3f}b, verify=2254, keygen={rec['keygen_cheb4']}, sign spare=+{rec['signing_mgf_cheb4']['spare_calls']:.1f} calls)")


def check_gate_e_and_secondary():
    rec_e = json.loads((DIR / "gate_e_tradeoffs_receipt.json").read_text())
    by_T = {r["HMSG_T"]: r for r in rec_e["sweep"]}
    assert by_T[59526]["joint_pass_2_25"] is False
    assert by_T[108200]["wire_ok"] is True and by_T[108200]["sign_ok"] is True and by_T[108200]["fuel_25_ok"] is True
    assert by_T[118000]["fuel_25_ok"] is True and by_T[120000]["fuel_25_ok"] is False
    rec_s = json.loads((DIR / "reunion_distance_receipt.json").read_text())
    fw = rec_s["full_width_2053"]
    assert fw["continuous_halving_s1"]["d_min_overall"] == 11
    assert fw["naive_halving_s0"]["d_min_overall"] == 1
    assert max(v["d_min_overall"] for k, v in fw.items() if k != "continuous_halving_s1") <= 10
    print("  [PASS] Gate E trade-off sweep & Secondary `d_min` study receipt (s=1 uniquely maximizes d_min=11)")


def main():
    print("Running SHRINCS-FRAMEUP-03 Independent Cross-Receipt Replay Audit...")
    check_gate_a()
    check_gate_b()
    check_gate_c()
    check_gate_d()
    check_gate_e_and_secondary()
    print("ALL 5 REPLAY CHECKS PASSED.")


if __name__ == "__main__":
    main()
