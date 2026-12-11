#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-03 Gate E: Joint Security vs Signing Budget vs Wire Size Parameter Trade-off Map

Evaluates nearby `HMSG_T` thresholds (`59,526` through `180,000`) and schedule/scan-bit choices
using the certified Gate B (`gate_b_receipt.json`) and Gate D (`gate_d_receipt.json`) models,
quantifying exact wire bits, all-route verify ceiling, signing exponential moment spare,
`2^25` completeness fuel, and certified unsplit adaptive security bill `< 1.0`.
"""
import json
import math
from fractions import Fraction
from pathlib import Path

DIR = Path(__file__).resolve().parent


def main():
    b_rec = json.loads((DIR / "gate_b_receipt.json").read_text())
    d_rec = json.loads((DIR / "gate_d_receipt.json").read_text())

    # Constants
    SZ = 2748
    A = 135; H1 = 143; TLO = 80
    BUDGET_SIGN = 3744996
    ZR_Q = Fraction(10**13 + 29613885, 10**13)
    C_ABS = (2**59 + A) / (A * (2**179))
    C_U = C_ABS * (2**127)
    Q_MIN = 380688
    Z = 512 * 992 * 512 * 412
    BW = [1, 512, 512 * 992, 512 * 992 * 512]
    ZM = Z - sum(BW[i] * (f - 1) for i, f in enumerate([614408, 83, 3, 1]))
    ZW = Z - sum(BW[i] * (f - 1) for i, f in enumerate([614408, 146, 13, 6]))

    mu_lo_m = b_rec["strong"]["mu_lo"]
    mu_hi_m = b_rec["strong"]["mu_hi"]
    mu_tot_m = b_rec["strong"]["mu_tot"]
    e2_lo_m = b_rec["strong"]["e2_lo"]
    last_m = b_rec["strong"]["last"]
    mu_tot_w = b_rec["weak"]["mu_tot"]
    e2_lo_w = b_rec["weak"]["e2_lo"]
    last_w = b_rec["weak"]["last"]

    FIRE_ABS = 1e-4 * (2.0 ** -127)
    HALF_ABS = C_ABS * (2.0 ** -20 + 2.0 ** -40)

    p = d_rec["parameters"]
    CHI = p["CHI"]
    c4 = d_rec["signing_mgf_cheb4"]
    ws_list = c4["ws"]
    z_q = [Fraction(x[3], 10**12) * (1 << x[1]) for x in ws_list]
    zTop, zFTS = z_q[0], z_q[1]
    k_q = [Fraction(int(round(v * 10**10)) + 1, 10**10) for v in c4["k"]]

    print("=" * 116)
    print("SHRINCS-FRAMEUP-03 GATE E: JOINT SECURITY / SIGNING-BUDGET / WIRE / COMPLETENESS TRADE-OFF SWEEP")
    print("=" * 116)
    print(f"  {'HMSG_T':>7} | {'THI':>4} | {'Wire(1b)':>8} | {'Wire(2b)':>8} | {'Sign Spare':>10} | {'2^25 Fuel':>9} | {'acc*muLo':>8} | {'bill(A)':>8} | {'bill(B)':>8} | {'JOINT(2^25)'}")

    rows_out = []
    for T_msg in (59526, 75000, 90000, 100000, 108200, 118000, 120000, 140000, 160000, 180000):
        # 1. Wire bits (with explicit 1-bit 2^25 scan index AND 2-bit 2^26 scan index!)
        THI = (A * (1 << (120 - 19 - TLO)) + T_msg - 1) // T_msg
        raw_2scan = 97 + 121 * 135 + (120 * 33 - 173) + 25 + TLO + 4 * 104
        small_p = H1 * (A ** 167) * (11 * 10 * 10 * 12) * (THI * CHI[0] * CHI[1] * CHI[2] * CHI[3])
        wire_2scan = raw_2scan + math.log2(small_p)
        wire_4scan = wire_2scan + 1.0  # 2-bit scan index for 2^26 cap
        wire_ok = wire_2scan <= 8 * SZ
        wire_4scan_ok = wire_4scan <= 8 * SZ

        # 2. Signing MGF spare (`cheb4`, exact level recursion!)
        acc_lo = Fraction(1, T_msg + 1)
        U = [Fraction(0)] * 27
        U[26] = Fraction(1)
        sign_ok = True
        for j in range(25, -1, -1):
            p_old3 = Fraction(j, 412)
            p_old1 = Fraction(j, 412 * 512 * 992)
            rhs = k_q[4] * (k_q[0] + k_q[1] * U[j + 1]) + p_old1 * (zFTS * (k_q[2] + k_q[3] * U[j + 1]))
            den = 1 - ZR_Q * (1 - acc_lo * (1 - p_old3))
            if den <= 0:
                sign_ok = False; break
            U[j] = (ZR_Q * acc_lo * rhs) / den
        if sign_ok:
            tot_mgf = float(zTop * ZR_Q * U[0])
            eq_calls = math.log(tot_mgf) / math.log(float(ZR_Q))
            sign_spare = BUDGET_SIGN - eq_calls
            sign_ok = (tot_mgf <= 65536.0)
        else:
            sign_spare = -1e9

        # 3. 2^25 All-message completeness (`15/16` goodpos at <= 25 retries -> need exp(-E) < 2^-384, i.e., E > 266.2 -> T_msg <= 118,225!)
        fuel_bits = ((1 << 25) * (15.0 / 16.0) / T_msg) / math.log(2.0)
        fuel_ok = (fuel_bits > 384.0)
        fuel_26_bits = 2.0 * fuel_bits

        # 4. Certified PathLe-split adaptive security bill (`T_6_dONF` muLo/muHi + dominated PathLe Hc/Lc!)
        acc = 1.0 / T_msg
        ey_u = acc * mu_lo_m * (2**127)
        pre = b_rec["adaptive_bills"].get(str(T_msg))
        if pre is not None and "bill_rateA" in pre:
            bA, bB = pre["bill_rateA"], pre["bill_rateB"]
            sec_ok = pre["pass"]
        elif ey_u < C_U:
            # Use conservative `140000` or `108200` (Hc, Lc) split upper bound:
            ref_b = b_rec["adaptive_bills"].get("140000") or b_rec["adaptive_bills"]["108200"]
            hc_b, lc_b = ref_b["Hc"], ref_b["Lc"]
            e2_m_use = ref_b["e2_lo_pl"]
            e2_w_use = ref_b["e2_w_pl"]
            D_u = C_U - ey_u
            D_abs = D_u / (2**127)
            th_u = acc * hc_b * (2**127)
            tv_u = ((acc * acc * (1.05 * lc_b / ((2**50) * ZM) + (mu_lo_m ** 2) / 1e6)) / (4.0 * D_abs)) * (2**127)
            bs_u = C_U + th_u + tv_u + acc * mu_hi_m * (2**127)
            btot = bs_u / (2**127) + FIRE_ABS + HALF_ABS
            m2_1 = (1 + 1e-6) * (mu_tot_m + FIRE_ABS / acc) ** 2 + 2 * last_m + e2_m_use / (ZM * (2**50))
            m2_2 = (1 + 1e-6) * (mu_tot_w + FIRE_ABS / acc) ** 2 + 2 * last_w + e2_w_use / (ZW * (2**50))
            m2C = max(m2_1, m2_2 / 5.0) * 1.05
            rA = btot + 2.0 / (2**142) + ((2**46) * m2C + 2.0**(-367)) / Q_MIN
            rB = btot + (1 + 2**31) / (2**197) + ((2**101) * m2C + 2.0**(-367)) / (2**96)
            bfn = lambda r: ((1 + 2**-80) * ((1 + 5 * 2**-24) * r + 4 * 2**-160 / Q_MIN) + 2**-145 / Q_MIN) * (2**127)
            bA, bB = bfn(rA), bfn(rB)
            sec_ok = (bA < 1.0 and bB < 1.0)
        else:
            bA = bB = float("inf")
            sec_ok = False

        joint = wire_ok and sign_ok and fuel_ok and sec_ok
        joint_26 = wire_4scan_ok and sign_ok and (fuel_26_bits > 384.0) and sec_ok
        bA_s = f"{bA:8.5f}" if bA < 10 else "    FAIL"
        bB_s = f"{bB:8.5f}" if bB < 10 else "    FAIL"
        status_s = "ALL PASS" if joint else ("PASS(2^26)" if joint_26 else "FAIL")
        print(f"  {T_msg:7d} | {THI:4d} | {wire_2scan:8.3f} | {wire_4scan:8.3f} | {sign_spare:+10.1f} | 2^-{fuel_bits:6.1f} | {ey_u:8.5f} | {bA_s} | {bB_s} | {status_s}")
        rows_out.append({
            "HMSG_T": T_msg, "THI": THI, "wire_2scan_bits": wire_2scan, "wire_ok": wire_ok,
            "wire_4scan_bits": wire_4scan, "wire_4scan_ok": wire_4scan_ok,
            "sign_spare_calls": sign_spare, "sign_ok": sign_ok,
            "fuel_25_neg_log2": fuel_bits, "fuel_25_ok": fuel_ok, "fuel_26_neg_log2": fuel_26_bits,
            "acc_muLo_u": ey_u, "bill_rateA": None if bA > 10 else bA, "bill_rateB": None if bB > 10 else bB,
            "sec_ok": sec_ok, "joint_pass_2_25": joint, "joint_pass_2_26": joint_26,
        })

    out = DIR / "gate_e_tradeoffs_receipt.json"
    out.write_text(json.dumps({"sweep": rows_out}, indent=2) + "\n")
    print(f"\nTrade-off sweep written to {out.name}")


if __name__ == "__main__":
    main()
