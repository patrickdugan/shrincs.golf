import os
"""AUDIT PathIntegral.lean:
1. Inspect paired2753_tables.json & print the EXACT (HI_A, SALT, WIRE_T) net-wire-bit frontier at ver=2,257!
2. Parse ALL `Q*K*` `scoredMarks money16/32/64` histograms from PathIntegral.lean AND `upperRows` from PairedBudgetRows.lean!
3. Check the EXACT clip threshold `tau(WinH.e)` in PathIntegral.lean AND compute the EXACT Bentkus-Pinelis
   `b_Pois(tau) + H(tau)` trade-off as we vary `tau` using Paired2753's OWN exact histograms!!
"""
import math, re, json, glob, os
import numpy as np
from test_boost_fts_drop_wireT import wire_T_eff_comps

d = json.load(open(os.path.join(os.path.dirname(__file__), "paired2753_tables.json")))
print("paired2753_tables.json keys:", list(d.keys()))
for k, v in d.items():
    if isinstance(v, dict):
        print(f"  {k}: dict keys={list(v.keys())[:6]}")
    else:
        print(f"  {k}: {type(v)} len={len(v)}")

# Check where firstMean / threshold / cut are mentioned across all cached Lean files
for fp in sorted(glob.glob(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "*.lean"))):
    txt = open(fp, encoding="utf-8").read()
    bn = os.path.basename(fp)
    for kw in ["firstMean", "threshold", "scoredMarks", "def top"]:
        cnt = txt.count(kw)
        if cnt:
            # Find first def or usage
            m = re.search(rf".*{re.escape(kw)}.*", txt)
            ln = txt[:m.start()].count("\n") + 1
            print(f"  {bn}:{ln} ({cnt}x {kw}): {m.group(0).strip()[:100]}")

# PART A: Print exact (HI_A, SALT, WIRE_T) net-wire-bit table at ver=2,257!
print("\n=== PART A: NET WIRE BITS AT ver=2,257 AS FUNCTION OF (f_mu, f_b) ===")
ACC = (2**201 * 1342575 * 271184) / (2**256)
TWO127 = 2.0**127
LIFETIME = 2**40
Z_REF = 2826625351680
SLOTS = [25, 30, 36]
SH = [325.0/468.0, 138.0/468.0, 5.0/468.0]
CT_REF = [6510.228, 3668.407, 4583.489, 2403.524]
LAM_SIGN = math.log(18446798701602677395 / (2.0**64))

Mt = d["Mt"]  # list of len 3: Mt[k][q] for k in 0..2 (U=16,32,64)
M1_dp = {U: {q: Mt[k][q] for q in range(len(Mt[k]))} for k, U in enumerate([16, 32, 64])}
print(f"  Mt[0][10]={Mt[0][10]:.6e}, Mt[0][15]={Mt[0][15]:.6e}")

def exact_mu_at(N_tot):
    tot = 0.0
    for k, U in enumerate([16, 32, 64]):
        lam = N_tot * SLOTS[k] / float(Z_REF)
        s = 0.0
        for q in range(1, 50):
            if q in M1_dp[U]:
                pq = math.exp(-lam + q * math.log(lam) - math.lgamma(q + 1))
                s += pq * M1_dp[U][q]
        tot += SH[k] * (SLOTS[k] / float(Z_REF)) * (ACC * TWO127) * s
    return tot

mu_H_ex = exact_mu_at(LIFETIME + 611382492.0)
mu_O_ex = exact_mu_at(LIFETIME + 71761947897.0)
print(f"  From Mt JSON: mu_H_ex = {mu_H_ex:.6f} (PathIntegral: 0.585111, ratio={0.585111/mu_H_ex:.4f})")
print(f"  From Mt JSON: mu_O_ex = {mu_O_ex:.6f} (PathIntegral: 0.933774, ratio={0.933774/mu_O_ex:.4f})")

for f_mu, mu_lbl in [(1.0, "PathIntegral mu (0.585/0.934)"), (0.915, "Tighter mu (-8.5%)")]:
    print(f"\n  --- {mu_lbl} ---")
    for f_b in [1.0, 0.70, 0.55, 0.45, 0.35, 0.25]:
        best = None
        for A in range(128, 138):
            cA = 128.0 / A
            H1 = (128 * A + (256 - A) - 1) // (256 - A)
            d_wire_A = 168.0 * math.log2(A / 135.0) + math.log2(H1 / 143.0)
            d_sr = sum(math.log((1.0 - LAM_SIGN * ct0) / (1.0 - LAM_SIGN * ct0 * (A / 135.0))) / LAM_SIGN for ct0 in CT_REF)
            for SALT in [91, 92, 93, 94]:
                cap_O = 71761947897.0 * (2.0 ** (91 - SALT))
                mu_O_ratio = exact_mu_at(LIFETIME + cap_O) / mu_O_ex
                # WinO hard gate: acc*mu_O < cA!
                if cA - 0.005 <= 0: continue
                wt_O = int(math.ceil(98000.0 * (0.933774 * f_mu) * mu_O_ratio / (cA - 0.005)))
                # WinH gate: b_H + top_H <= 1.0 - cA - 0.00018
                avail_H = 1.0 - cA - 0.00018
                if avail_H <= 0.001: continue
                lo_t, hi_t = max(20000, wt_O), 200000
                def ok_H(T):
                    r = 98000.0 / T
                    dH = cA - (0.585111 * f_mu) * r
                    if dH <= 0.02: return False
                    # b_H scales with V2/(Delta) approx, or more accurately use exact sqrt((dH^2 + V2_r)) - dH / 2!
                    # With Bentkus factor f_b on b:
                    V2_r = 0.079679 * (r * r)
                    b_quad = (math.sqrt(dH * dH + V2_r) - dH) / 2.0
                    bH = f_b * b_quad
                    topH = 0.003334 * r
                    return (bH + topH) <= avail_H
                if not ok_H(hi_t): continue
                while lo_t < hi_t:
                    mid = (lo_t + hi_t) // 2
                    if ok_H(mid): hi_t = mid
                    else: lo_t = mid + 1
                wt = hi_t
                d_wt_c, hi_top, _, _ = wire_T_eff_comps(wt)
                d_wt_c_rel = d_wt_c - (-1351.0)
                hi_top_A = int(math.ceil(hi_top * (A / 135.0)))
                d_hi_b = math.log2(hi_top_A / 578.0)
                net_b = d_wire_A + (SALT - 91) + d_hi_b + (d_sr + d_wt_c_rel) / 3350.0 + 0.40
                if best is None or net_b < best[0]:
                    best = (net_b, A, SALT, wt, wt_O, d_wire_A, d_sr + d_wt_c_rel, d_hi_b)
        if best:
            nb, A, S, wt, wtO, dwA, dsc, dhb = best
            print(f"    f_b={f_b:4.2f}: BEST A={A:3d}, SALT={S:2d}, WIRE_T={wt:6,d} (wtO={wtO:6,d}) | dWireA={dwA:+6.2f}b, dHi={dhb:+5.2f}b, dSign={dsc:+8,.0f} | NET(ver=2257)={nb:+7.2f}b")
