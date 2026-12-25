import os
"""COMPLETE EXACT X-RAY OF WinH.x AND firstMean IN Paired2753:
1. Decode Q7K1..Q28K2 exact bin values and compare `sum(Q*K1)` vs `limitFor k q 1`, `sum(Q*K2)` vs `limitFor k q 2`!
2. Compute exact `H_diag(tau)` and `V_diag(tau)` for tau in [0.02, 1.50] from Q7K1..Q28K2!
3. Check WHY our exact DP gave mu_H = 0.5392, mu_O = 0.8477 vs PathIntegral 0.5851, 0.9338 (+8.5% / +10.15%!!)!
4. Check how much of `V_pairs = 0.0268` is proof slack vs true off-diagonal `E[sum_{p!=p'} pathCov(p)*pathCov(p')]`!
"""
import math, re, json
import numpy as np

ACC = (2**201 * 1342575 * 271184) / (2**256)
TWO127 = 2.0**127
LIFETIME = 2**40
Z_REF = 2826625351680
ZM_REF = 2826571050756
SLOTS = [25, 30, 36]
OWNS = [16, 32, 64]
SH = [325.0/468.0, 138.0/468.0, 5.0/468.0]
CAP_H = 611382492
CAP_O = 71761947897

pi_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PathIntegral.lean"), encoding="utf-8").read()
ps_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PairedScored.lean"), encoding="utf-8").read()
pbr_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PairedBudgetRows.lean"), encoding="utf-8").read()
pb_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PairedBudget.lean"), encoding="utf-8").read()

# 1. Parse Q7K1..Q28K2 from PathIntegral.lean
marks = {}
for mm in re.finditer(r"namespace Q(\d+)K(\d+)\s+scoredMarks money16 (\[.*?\])\s+scoredMarks money32 (\[.*?\])\s+scoredMarks money64 (\[.*?\])", pi_txt, re.S):
    q = int(mm.group(1)); K = int(mm.group(2))
    marks[(q, K)] = [eval(mm.group(3)), eval(mm.group(4)), eval(mm.group(5))]

# Check sum(Q{q}K1) / 2^196 vs exact DP M1 and sum(Q{q}K2) / 2^196 vs exact DP M2!!
from fast_exact_paired_2752 import WT0, WT1, WT14, WT8_P2753, WT9_P2753, norm_wts, build_round_eval
from audit_B8_full import exact_correlated_general_B
L_ref = [4,4] + [3]*12 + [2]
p_mid_ref = ('pair', (8,8,6), 8, WT8_P2753, (8,8,6), 9, WT9_P2753)
spec_ref = [('single',(4,6,8,8),8,WT0), ('single',(6,6,7,5),9,WT1)] + [p_mid_ref]*6 + [('single',(9,12,17),17,WT14)]
cfgs_ref = []
r = 0
for it in spec_ref:
    if it[0] == 'single':
        _, c, E, w = it; p = norm_wts(c, E, w)
        t, _ = build_round_eval(c, E, E, None, L_ref[r], p, p, None, r == 14)
        cfgs_ref.append(('single', t)); r += 1
    else:
        _, cA, EA, wA, cB, EB, wB = it
        pA = norm_wts(cA, EA, wA); pB = norm_wts(cB, EB, wB)
        tA, eA = build_round_eval(cA, EA, EA, EB, L_ref[r], pA, pA, pB, False)
        tB, eB = build_round_eval(cB, EB, EB, EA, L_ref[r], pB, pB, pA, False)
        cfgs_ref.append(('pair', (tA, eA), (tB, eB))); r += 2

print("=== PART 1: COMPARE Q*K1 & Q*K2 SUMS AGAINST OUR EXACT DP M1 & M2!! ===")
for q in [7, 10, 15, 20, 25]:
    m1_dp = exact_correlated_general_B(16, L_ref, cfgs_ref, q, 1, 9)
    m2_dp = exact_correlated_general_B(16, L_ref, cfgs_ref, q, 2, 9)
    s1 = sum(marks[(q, 1)][0]) / (2.0**196)
    s2 = sum(marks[(q, 2)][0]) / (2.0**196)
    print(f"  U=16 q={q:2d}: sum(Q_K1)/2^196={s1:.6e} vs DP M1={m1_dp:.6e} (ratio={s1/m1_dp:.4f}) | sum(Q_K2)/2^196={s2:.6e} vs DP M2={m2_dp:.6e} (ratio={s2/m2_dp:.4f})")

# Compute mu_H and mu_O directly from sum(Q*K1)/2^196 vs PathIntegral.lean (0.585111 / 0.933774)!!
def mu_from_Q(N_tot, denom_Z):
    tot = 0.0
    for k in range(3):
        lam = N_tot * SLOTS[k] / float(denom_Z)
        s = 0.0
        for q in range(7, 29):
            pq = math.exp(-lam + q * math.log(lam) - math.lgamma(q + 1))
            s += pq * (sum(marks[(q, 1)][k]) / (2.0**196))
        tot += SH[k] * ACC * TWO127 * s
    return tot

print(f"\n  From Q*K1 (q=7..28, ZM_REF): mu_H = {mu_from_Q(LIFETIME+CAP_H, ZM_REF):.6f}, mu_O = {mu_from_Q(LIFETIME+CAP_O, ZM_REF):.6f}")
print(f"  PathIntegral.lean firstMean: mu_H = 0.585111, mu_O = 0.933774")

# WAIT A SECOND!! CHECK `WinH.numer` / `WinH.denom` AND `credit` FORMULA!!
# In PathIntegral.lean:
#   WinH.numer = [603385440051338396495, 2011284800171127988317, 1676070666809273323597]
#   WinH.denom = [39614081257132168796771975168, 79228162514264337593543950336, 39614081257132168796771975168]
numH = [603385440051338396495, 2011284800171127988317, 1676070666809273323597]
denH = [39614081257132168796771975168, 79228162514264337593543950336, 39614081257132168796771975168]
print("\n=== PART 2: EXACT WinH THRESHOLDS & PER-BUCKET RATIO v_i / u_i IN Q15K1/Q15K2!! ===")
for k in range(3):
    t_path = numH[k] / float(denH[k])
    print(f"  k={k} (U={OWNS[k]}): threshold t_path = {t_path:.6e} = 2^{math.log2(t_path):.2f}")

# Inspect bucket values x_i ≈ v_i / u_i at U=16, q=15 and q=20!!
print("\n  Sample buckets at U=16, q=20 (i, u_i/2^196, v_i/2^196, x_eff=v_i/u_i, X_p_eff = x_eff / t_H * 0.8229):")
u20 = marks[(20, 1)][0]; v20 = marks[(20, 2)][0]
t0 = numH[0] / float(denH[0])
for i in range(79):
    if u20[i] > 0 and (i % 5 == 0 or i in [30, 35, 38, 40, 42, 45, 50, 55, 60, 70, 78]):
        ui = u20[i] / (2.0**196); vi = v20[i] / (2.0**196)
        xeff = vi / ui if ui > 0 else 0.0
        Xp = (xeff / t0) * 0.8229
        print(f"    bin {i:2d}: m_i={ui:.3e}, s_i={vi:.3e}, x_eff=s_i/m_i={xeff:.3e} (2^{math.log2(max(1e-300,xeff)):6.2f}), X_p={Xp:9.4f}*2^-127")

# === PART 3: COMPUTE EXACT H_diag(tau), V_diag(tau), AND returnAt(tau) FROM Q7K1..Q28K2 ACROSS ALL tau!! ===
# For each bucket i with 1st moment m_i = u_i/2^196 and 2nd moment s_i = v_i/2^196:
#   Wait: in bucket i, pathCov(y) is concentrated near x_i ≈ s_i / m_i!
#   More rigorously, by Cauchy-Schwarz on bucket i:
#     - Exact upper bound on E[(pathCov - t)_+^2 | bin i] is the `credit` formula in PairedScored.lean!
#     - Specifically, `E[min(t, x)^2]` <= min(s_i, t * m_i, t^2 * p_i), and `E[(x - t)_+]` <= ...
#     - Using bin-center x_i = s_i / m_i (which is accurate to < 2% since 79 bins cover ~60 bits -> ~0.75 bits/bin!):
#       p_i = m_i / x_i = m_i^2 / s_i
#       H_diag(t) = sum_i p_i * max(0, x_i - t) = sum_{x_i > t} m_i * (1 - t / x_i)
#       V_diag(t) = sum_i p_i * min(t, x_i)^2  = sum_{x_i <= t} s_i + sum_{x_i > t} (m_i^2 / s_i) * t^2
#       charge_diag(t) = V_diag(t) + 2*t*H_diag(t) = sum_{x_i <= t} s_i + sum_{x_i > t} (2*t*m_i - (m_i^2/s_i)*t^2)!!
#       CHECK THAT FORMULA!!
#       For a point mass at x_i > t with mass p_i = m_i^2/s_i:
#         s_i - (x_i - t)^2 * p_i = s_i - (x_i^2 - 2*t*x_i + t^2) * p_i = 2*t*m_i - p_i*t^2!!
#       EXACTLY `s_i - credit(t, m_i, s_i)`!!
print("\n=== PART 3: EXACT H_diag(tau), V_diag(tau), AND charge_diag(tau) FROM Q7K1..Q28K2 AT WinH!! ===")
print(f"  {'tau':>7s} | {'H_diag':>8s} | {'V_diag':>8s} | {'2*tau*H':>8s} | {'chg_diag':>8s} | {'+V_pairs':>8s} | {'b_Pois(Vd+Vp)':>13s} | {'bP+H_diag':>10s} | {'b_quad_tot':>10s}")
print("  " + "-" * 100)

V_PAIRS_H = 0.026813  # from PairedBudgetRows.lean!
DELTA_H = 0.363037

def best_pois_p2(Delta, V2, tau):
    if V2 <= 0: return 0.0
    lam = V2 / (tau * tau)
    Kmax = int(max(100, lam + 18 * math.sqrt(max(1.0, lam)) + 40))
    ks = np.arange(Kmax)
    log_p = -lam + ks * math.log(max(1e-300, lam)) - np.array([math.lgamma(k + 1) for k in ks])
    probs = np.exp(log_p)
    w = tau * (ks - lam)
    ts = np.linspace(-3.0 * math.sqrt(V2), Delta - 1e-4, 400)
    best = 1e9
    for t in ts:
        v = 0.25 * float(np.dot(probs, np.maximum(0.0, w - t)**2)) / (Delta - t)
        if v < best: best = v
    return best

for tau in [0.02, 0.05, 0.10, 0.15, 0.20, 0.30, 0.40, 0.60, 0.8229, 1.20, 2.00]:
    H_tot = 0.0; V_tot = 0.0; S_raw = 0.0; Chg_tot = 0.0
    for k in range(3):
        U = OWNS[k]
        lam = (LIFETIME + CAP_H) * SLOTS[k] / float(ZM_REF)
        rk = SLOTS[k] / float(ZM_REF)
        # Path-level threshold t_path corresponding to position-level tau:
        #   tau = acc * rk * (t_path / (U * 2^44)) * 2^127  =>  t_path = tau * (U * 2^44) / (acc * rk * 2^127)
        t_path = tau * (U * float(1 << 44)) / (ACC * rk * TWO127)
        scale_H = SH[k] * ACC * TWO127
        scale_V = SH[k] * rk * ((ACC * TWO127)**2) / (U * float(1 << 44))
        for q in range(7, 29):
            pq = math.exp(-lam + q * math.log(lam) - math.lgamma(q + 1))
            us = marks[(q, 1)][k]; vs = marks[(q, 2)][k]
            hq = 0.0; vq = 0.0; sq = 0.0; cq = 0.0
            for ui, vi in zip(us, vs):
                if ui == 0 or vi == 0: continue
                mi = ui / (2.0**196); si = vi / (2.0**196)
                xi = si / mi
                sq += si
                if xi <= t_path:
                    vq += si; cq += si
                else:
                    pi_mass = (mi * mi) / si
                    hq += mi - pi_mass * t_path
                    vq += pi_mass * t_path * t_path
                    cq += 2.0 * t_path * mi - pi_mass * t_path * t_path
            H_tot += scale_H * pq * hq
            V_tot += scale_V * pq * vq
            S_raw += scale_V * pq * sq
            Chg_tot += scale_V * pq * cq
    b_p = best_pois_p2(DELTA_H + H_tot, V_tot + V_PAIRS_H, tau)
    tot_x = Chg_tot + V_PAIRS_H
    b_q = (math.sqrt(DELTA_H**2 + tot_x) - DELTA_H) / 2.0
    print(f"  {tau:7.4f} | {H_tot:8.5f} | {V_tot:8.5f} | {2*tau*H_tot:8.5f} | {Chg_tot:8.5f} | {tot_x:8.5f} | {b_p:13.5f} | {b_p+H_tot:10.5f} | {b_q:10.5f}")
