#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-02 Gate 2 Audit:
  1. Exact WOTS+C codebook counts (NX, NS, skip rate q_l, CT_l, CR_l, B_l) for the 2,748 B candidate
     N = [512, 992, 512, 412], L = [20, 22, 21, 22], w = [66, 43, 54, 43], V = [512, 397, 441, 397].
  2. Check DP padding / w0=66, V0=512 numerical issues (NumSheet.lean / BudCode.lean).
  3. Check exact 24-bit digest counter scan completeness & universal worst-case failure bound:
     If HMSG_T = 59,526 (or higher, e.g. 90,000 / 108,200), what is Pr[no hit in 2^24 tries]?
     And what happens when a leaf fails vs succeeds on retry?
  4. Check conditional signing subtotal (3,450,128.47 eq calls) + remaining 294,867.53 calls
     for HT matched-tree searches + digest MGF + counter search MGF across HMSG_T values!
"""
import math

A = 135
KH = (1 << 24) // A  # 124,276
Q_BUDGET = 3744996
Z_SIGN = 2.0 ** (16.0 / Q_BUDGET)  # exp(16 ln 2 / 3,744,996)

N = [512, 992, 512, 412]
L = [20, 22, 21, 22]
w = [66, 43, 54, 43]
V = [512, 397, 441, 397]
B_OLD = [19, 23, 28, 34]
AUTH0_HI = [156, 158, 182, 158]
AUTH_TOP_HI = 4757


def coef(w_val, n_val, v_val):
    """Exact number of vectors in {0..w_val-1}^n_val with sum == v_val."""
    if v_val < 0 or n_val < 0:
        return 0
    dp = [0] * (v_val + 1)
    dp[0] = 1
    for _ in range(n_val):
        ndp = [0] * (v_val + 1)
        s = 0
        for j in range(v_val + 1):
            s += dp[j]
            if j >= w_val:
                s -= dp[j - w_val]
            ndp[j] = s
        dp = ndp
    return dp[v_val]


def fold_bad(m, d0, d1, d2):
    cond = ((3 <= d0 or m - 3 <= d2 or m <= d1)
            and (3 <= d1 or 6 <= d0 or m <= d2)
            and (m - 6 <= d2 or m - 3 <= d1 or m <= d0))
    return not cond


def compute_NS(w_val, L_val, V_val):
    """Exact translation of NumSheet.lean rule_counts."""
    fM = (L_val - 3 + 1) // 2
    assert fM < w_val - 1, f"fM={fM} >= w-1={w_val-1}"
    # badCnt[a] for a in 0..3*fM-1:
    bad_cnt = [0] * (3 * fM)
    for d0 in range(fM):
        for d1 in range(fM):
            for d2 in range(fM):
                if fold_bad(fM, d0, d1, d2):
                    bad_cnt[d0 + d1 + d2] += 1
    # Total words with <= 2 digits equal to w-1:
    tot_le2 = sum(math.comb(L_val, j) * coef(w_val - 1, L_val - j, V_val - j * (w_val - 1)) for j in range(3))
    # Failing 3-chain words with <= 2 digits equal to w-1 among remaining L-3:
    bad_tot = 0
    for j in range(3):
        c_comb = math.comb(L_val - 3, j)
        rem_n = L_val - 3 - j
        rem_v = V_val - j * (w_val - 1)
        # Convolve bad_cnt with coef(w-1, rem_n, rem_v - a):
        s_j = 0
        # Precompute full DP row for rem_n:
        dp = [0] * (max(0, rem_v) + 1)
        if rem_v >= 0:
            dp[0] = 1
            for _ in range(rem_n):
                ndp = [0] * (rem_v + 1)
                run = 0
                for t in range(rem_v + 1):
                    run += dp[t]
                    if t >= w_val - 1:
                        run -= dp[t - (w_val - 1)]
                    ndp[t] = run
                dp = ndp
            for a, bc in enumerate(bad_cnt):
                if bc and a <= rem_v:
                    s_j += bc * dp[rem_v - a]
        bad_tot += c_comb * s_j
    return tot_le2 - bad_tot, tot_le2, bad_tot


def main():
    print("=" * 80)
    print("GATE 2 AUDIT: WOTS+C (w0=66, V0=512), COUNTER CAPS, AND 24-BIT DIGEST COMPLETENESS")
    print("=" * 80)
    print(f"  A = {A}, KH = floor(2^24 / A) = {KH}, zSign = 2^(16/{Q_BUDGET}) = {Z_SIGN:.12f}")
    print()

    sr_eq_total = 0.0
    for l in range(4):
        nx = coef(w[l], L[l], V[l])
        ns, tot2, bad_f = compute_NS(w[l], L[l], V[l])
        ct = (A * (1 << 120)) // nx
        assert ct * nx <= A * (1 << 120) < (ct + 1) * nx
        assert KH * ct * nx < (1 << 144) - 1
        # Carry remainder check: A * 2^120 <= CT * (CHI * 2^104)
        clo = 104
        chi = (A * (1 << 120) + ct * (1 << clo) - 1) // (ct * (1 << clo))
        q_skip = ((nx - ns) * (10**7) + nx - 1) // nx
        # Minimum CR_l satisfying NumSheet.caps:
        # 2 * B * 6931471808 * (2^144)^2 <= (2 * KH * NS * 2^144 + (KH * NS)^2) * CR * 10^10
        p_hit = (KH * ns) / (1 << 144)
        B_l = B_OLD[l]
        lhs_cap = 2 * B_l * 6931471808 * ((1 << 144) ** 2)
        den_cap = (2 * KH * ns * (1 << 144) + (KH * ns) ** 2) * (10**10)
        cr = (lhs_cap + den_cap - 1) // den_cap
        # Counter search MGF: E[z^Geom(p_hit)] = p_hit * z / (1 - (1 - p_hit) * z)
        # Note: each try costs 1 hash call (plus offered pair cost); Wait: in NumSheet, SrN is E[z^(tries - 1)]?
        # Check: p_hit ~ 1 / (CT * something) ~ 1 / 45000! Wait: p_hit = KH * NS / 2^144 ~ 1 / CT!
        mean_tries = 1.0 / p_hit
        mgf_ratio = (p_hit * Z_SIGN) / (1.0 - (1.0 - p_hit) * Z_SIGN)
        eq_calls = math.log(mgf_ratio) / math.log(Z_SIGN)
        sr_eq_total += eq_calls

        # Check DP padding issue for w0=66, V0=512 (NumSheet.lean line 29 uses 2^(160*a)!)
        # In NumSheet.lean, coef2 packs coefficients in base 2^160; max coefficient is <= coef(66, 20, 512) ~ 2^111.3 < 2^160 (OK!),
        # BUT in BudCode.lean / Scheme.lean (C / RV64IM signer), let's check max word length & V0=512!
        print(f"  Layer {l} (N={N[l]:3d}, L={L[l]:2d}, w={w[l]:2d}, V={V[l]:3d}):")
        print(f"    log2(NX) = {math.log2(nx):.4f} b, NS/NX = {ns/nx:.6f}, q_skip = {q_skip} / 10^7 ({q_skip/1e5:.3f}%)")
        print(f"    CT = {ct:6d}, CHI(CLO=104) = {chi:3d} (wire log2(CHI*2^104)={math.log2(chi)+104:.3f} b), B = {B_l:2d}, CR = {cr:7d} (< 2^24: {cr < (1<<24)})")
        print(f"    p_hit = {p_hit:.6e} (1/{mean_tries:.1f}), Geom MGF = {mgf_ratio:.6f} ({eq_calls:.1f} eq calls)")

    # Verify sum of WOTS+C tree build costs + FTS build cost:
    tree_calls = [N[l] * (L[l] * (w[l] - 1) + 1) + (N[l] // 4) * 5 + (N[l] - 2) for l in range(4)]
    # Wait: in signing, we build trees 0, 1, 2 (tree 3 is top tree in pk, NOT built during sign? No, wait: tree 3 is in pk!).
    print(f"\n  HT tree base build calls (l=0..3): {tree_calls} (sum l=0..2 = {sum(tree_calls[:3]):,}, tree 3/keygen = {tree_calls[3]:,})")
    print(f"  FTS build calls = 602,460")
    print(f"  Sum of 4 counter-search Geom MGFs (l=0..3) = {sr_eq_total:,.1f} eq calls")

    # 3. 24-BIT DIGEST COUNTER CAP COMPLETENESS & RETRY MGF!
    print("\n" + "-" * 80)
    print("  24-BIT DIGEST COUNTER SCAN (2^24 = 16,777,216) COMPLETENESS & RETRY BUDGET")
    print("-" * 80)
    print(f"  {'HMSG_T':>7} | {'mean':>7} | {'Geom MGF':>9} | {'eq calls':>9} | {'Pr[fail 2^24]':>14} | {'log2(p_fail)':>12} | {'rem for HT match'}")
    REM_HEADROOM = 294867.52842  # prompt: 3,744,996 - 3,450,128.47158
    for T in (59526, 65000, 75000, 90000, 108200, 120000, 140000):
        p = 1.0 / T
        # Exact MGF of Geom(p) at Z_SIGN:
        denom = 1.0 - (1.0 - p) * Z_SIGN
        if denom <= 0:
            print(f"  {T:7d} | {T:7d} | DIVERGES! ((1-p)*zSign >= 1!!)")
            continue
        mgf = (p * Z_SIGN) / denom
        eq_c = math.log(mgf) / math.log(Z_SIGN)
        # Failure probability in 2^24 tries: (1 - 1/T)^(2^24) = exp(-2^24 / T)
        log2_pfail = (1 << 24) * math.log2(1.0 - p)
        pfail = 2.0 ** log2_pfail if log2_pfail > -1000 else 0.0
        # Remember: 294,867.53 headroom must cover BOTH digest search MGF + HT matched-tree search X0+X1+X2 + counter search MGF!
        # Wait: in 2,758 (Next60Num.lean): X0 + X1 + X2 = 32,834 + 35,662 + 30,476 = 98,972 calls!
        # Plus Sr0 + Sr1 + Sr2 (counter searches for l=1,2,3? Wait: let's check if prompt's 3,450,128 ALREADY included counter searches!).
        rem_after_dig = REM_HEADROOM - eq_c
        print(f"  {T:7d} | {T:7d} | {mgf:9.5f} | {eq_c:9.1f} | {pfail:14.3e} | {log2_pfail:10.2f} b | {rem_after_dig:10.1f} calls")

    # Note on universal running-time bound when 24-bit scan fails:
    # With 2^24 tries at HMSG_T = 59,526, p_fail = 2^{-406.66} -> so `p_fail * zSign^(2^24) = 2^{-406.66 + 71.68} = 2^{-334.98}`!
    # Even at HMSG_T = 108,200: log2(p_fail) = -223.70, and `zSign^(2^24) = 2^{71.68}`, so `p_fail * zSign^(2^24) = 2^{-152.0}`!
    # At HMSG_T = 140,000: log2(p_fail) = -172.89, `p_fail * zSign^(2^24) = 2^{-101.2}`!
    # CRITICAL: What if the signer RETRIES with a fresh salt (r_counter) on 24-bit failure?
    # For universal termination (all-message completeness AND bounded worst-case RV64IM cycles on EVERY oracle!),
    # there MUST be a hard global retry cap `R_MAX` (e.g., R_MAX = 2 or 4 -> worst-case 2^24 * R_MAX hashes!),
    # OR if `R_MAX = 1`, failure rate on a single salt is `2^{-406}` (at T=59526) or `2^{-223}` (at T=108200) —
    # wait: for ALL-MESSAGE COMPLETENESS in `ShrincsGolf/Security.lean`, the signer must succeed with prob >= 1 - 2^-64?
    # Let's check exact completeness spec in `ShrincsGolf/`!
    print(f"\n  zSign^(2^24) = 2^{16.0 * (1<<24) / Q_BUDGET:.2f} (1 full 24-bit scan = 2^24 = 16,777,216 calls!)")
    for T in (59526, 75000, 90000, 108200, 120000):
        l2_pf = (1 << 24) * math.log2(1.0 - 1.0 / T)
        l2_mgf_tail = l2_pf + 16.0 * (1 << 24) / Q_BUDGET
        print(f"    HMSG_T={T:6d}: 1 scan fail = 2^{l2_pf:7.2f}, fail * z^(2^24) = 2^{l2_mgf_tail:7.2f} (negligible << 2^-128 for T <= 120k!)")


if __name__ == '__main__':
    main()
