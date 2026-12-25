import os
"""EXACT AUDIT OF TWO POTENTIAL MASSIVE BREAKTHROUGHS IN PathIntegral.lean:
1. Check why exp_1 had Exact DP mu_O = 0.8477 vs PathIntegral 0.9338 (+10.15% slack?!)
   by reading the EXACT `means`, `firstMean`, `x`, `e`, `top`, `b` from PathIntegral.lean & S54W_Windows.lean!
2. Test EXACT Bentkus/Pinelis 3-convex domination (Y - t)_+^p (p=2, 3, 4) via shifted Poisson
   for independent 0 <= Y_j <= tau with sum E[Y_j] = mu, sum E[Y_j^2] <= V!
   - First verify mathematically & numerically that E[(X - t)_+^p] <= E[(B - t)_+^p] for EVERY X in [0, tau]
     (or X <= tau, E[X]=0, E[X^2]<=v) and p >= 2!
   - Then compute EXACT new `b` for ALL 8 windows WinH..WinO at Paired2753's EXACT (mu, V, tau), AND at smaller tau!
   - Then run the EXACT (HI_A, SALT, WIRE_T) net-wire-bit frontier at ver = 2,257!
"""
import math, re, json
import numpy as np
from test_boost_fts_drop_wireT import wire_T_eff_comps

# 1. Parse EXACT WinH..WinO from PathIntegral.lean & S54W_Windows.lean
with open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PathIntegral.lean"), "r", encoding="utf-8") as f:
    pi_txt = f.read()
with open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "S54W_Windows.lean"), "r", encoding="utf-8") as f:
    w_txt = f.read()
with open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PairedBudgetRows.lean"), "r", encoding="utf-8") as f:
    pbr_txt = f.read()

ACC = (2**201 * 1342575 * 271184) / (2**256)  # ~0.010164552...
TWO127 = 2.0**127
C_REF = 128.0 / 135.0  # in units of 2^-127!
LIFETIME = 2**40
Z_REF = 2826625351680
SLOTS = [25, 30, 36]
SH = [325.0/468.0, 138.0/468.0, 5.0/468.0]

# Extract WinH..WinO b, e, x from PathIntegral.lean lines 13-133
wins = {}
for m in re.finditer(r"namespace (Win[H-O])\s+def b : ℚ := (\d+)/2\^(\d+)\s+def e : ℚ := (\d+)/2\^(\d+)\s+def x : ℚ := (\d+)/2\^(\d+)", pi_txt):
    nm = m.group(1)
    b = int(m.group(2)) / (2.0**int(m.group(3))) * TWO127
    e = int(m.group(4)) / (2.0**int(m.group(5))) * TWO127
    # x is in raw units (not multiplied by acc^2 yet; multiplied by 2^254!)
    x_raw = int(m.group(6)) / (2.0**int(m.group(7)))
    x_scaled = (ACC**2) * x_raw * (TWO127**2)
    wins[nm] = dict(b=b, e=e, e_acc=ACC*e, x_raw=x_raw, x_scaled=x_scaled)

# Also find exact firstMean and top in PathIntegral.lean or S54W_Windows.lean!
print("=== PART 1: EXACT WinH..WinO CONSTANTS FROM PathIntegral.lean ===")
for nm in ["WinH","WinI","WinJ","WinK","WinL","WinM","WinN","WinO"]:
    w = wins[nm]
    # From slope: 4*(c - mu + b) = acc * e  =>  mu_est = c + b - acc*e/4
    mu_from_slope = C_REF + w['b'] - w['e_acc'] / 4.0
    # From weighted: V2 = acc^2 * (x + mu_raw^2/1e6) <= 4*b*(c - mu + b) = b * acc * e
    V2_tot = w['x_scaled'] + (mu_from_slope**2) / 1e6
    rhs = 4.0 * w['b'] * (C_REF - mu_from_slope + w['b'])
    Delta = C_REF - mu_from_slope
    tau_eff = w['e_acc']  # Wait: check exact relation between e and individual item clip!
    print(f"  {nm}: mu={mu_from_slope:.6f}, Delta={Delta:.6f}, b={w['b']:.6f}, acc*e={w['e_acc']:.6f} (=4*(D+b)={4*(Delta+w['b']):.6f}), "
          f"V2={V2_tot:.6f} (4b(D+b)={rhs:.6f}), z0=D/sqrt(V2)={Delta/math.sqrt(V2_tot):.3f}")

# Check WHY our exp_1 had Exact DP mu_O = 0.8477 vs PathIntegral mu_O = 0.9338!!
# Look at PathIntegral.lean for `means` or `firstMean`!
with open(os.path.join(os.path.dirname(__file__), "paired2753_tables.json")) as f:
    tabs = json.load(f)
print("\n=== PART 2: CHECKING WHY Exact DP mu_O = 0.8477 vs PathIntegral mu_O = 0.9338!! ===")
# Search for `def means` or `def inputH` or `def firstMean` in all ref files
import glob
for fp in glob.glob(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "*.lean")):
    txt = open(fp, "r", encoding="utf-8").read()
    for pat in [r"def firstMean\b[^\n]*", r"def means\b[^\n]*", r"def inputH\b[^\n]*", r"def inputO\b[^\n]*", r"def top\b[^\n]*", r"def cut\b[^\n]*", r"def threshold\b[^\n]*"]:
        for mm in re.finditer(pat, txt):
            ln = txt[:mm.start()].count('\n') + 1
            print(f"  {fp.split('\\')[-1]}:{ln}: {mm.group(0)[:120]}")

# === PART 3: TEST BENTKUS / PINELIS (Y - t)_+^p (p = 2, 3, 4) VIA SHIFTED POISSON DOMINATION!! ===
# THEOREM (3-convex / Bentkus-Pinelis domination):
# Let X_1, ..., X_N be INDEPENDENT with E[X_j] = 0, X_j <= tau, sum E[X_j^2] <= V.
# WAIT A SECOND!! CHECK WHETHER E[(X_j - t)_+^2] <= E[(B_j - t)_+^2] FOR ALL t AND ALL X_j <= tau!
# Let's test numerically first on 1000 adversarial distributions on [-M, tau]!
print("\n=== PART 3: VERIFYING EXACT 3-CONVEX DOMINATION E[(X-t)_+^p] <= E[(Pois-lam)*tau - t]_+^p ===")
# Step A: Check single-variable 2-point domination on [-10, tau] with E[X]=0, E[X^2]=v!
# Let B take values { -v/tau, tau } with probs { tau^2/(tau^2+v), v/(tau^2+v) }.
# Hermite cubic H(x) agreeing with f(x) at -v/tau (value & slope) and at tau (value):
# Actually, quadratic Q(x) agreeing with f(x) at -v/tau (value & slope) and tau (value):
# Wait: for f'' non-decreasing (3-convex, i.e., f''' >= 0 in distribution, like (x-t)_+^2, (x-t)_+^3, exp(ax)!):
# Does Q(x) >= f(x) for ALL x <= tau?!
# Let's check g(x) = Q(x) - f(x)! g(-v/tau) = g'(-v/tau) = g(tau) = 0.
# g''(x) = Q'' - f''(x) = const - f''(x) is NON-INCREASING!
# Therefore g'' changes sign at most ONCE (+ to -)!
#Wait: g'(-v/tau)=0, and by Rolle g'(c)=0 for some c in (-v/tau, tau), so g' increases then decreases on (-v/tau, tau),
# meaning g >= 0 on [-v/tau, tau] AND for x < -v/tau, g''(x) >= g''(-v/tau) > 0 => g'(x) < 0 => g(x) > 0!!
# SO Q(x) >= f(x) FOR EVERY REAL x <= tau!! (NO LOWER BOUND ON X NEEDED AT ALL!!)
# Therefore E[f(X)] <= E[Q(X)] = E[Q(B)] = E[f(B)] FOR EVERY X <= tau WITH E[X]=0, E[X^2]=v!!
# AND Step B: Replacing B_j (shifted Bernoulli with p_j = v_j/(tau^2+v_j) <= v_j/tau^2 and step tau + v_j/tau?
# WAIT CAREFUL!! B_j has step size tau + v_j/tau > tau!!
# Let's check the EXACT Poisson domination! For X_j in [0, tau] (non-negative!!):
# Let Y_j in [0, tau] with E[Y_j] = m_j, E[Y_j^2] = v_j!
# Compare Y_j to a 2-point variable on {0, tau} OR {a, tau} with a >= 0?
# Wait: if Y_j >= 0, we know E[Y_j] = m_j AND E[Y_j^2] = v_j (so Var(Y_j) = v_j - m_j^2 <= v_j)!
# Take the 2-point variable B_j on {0, tau} with P(B_j = tau) = v_j / tau^2? NO, that has mean v_j/tau >= m_j!
# Even simpler: take the EXACT shifted variable X_j = Y_j - m_j <= tau - m_j <= tau!
# Since B_j on {-sigma_j^2/tau, tau} has step tau + sigma_j^2/tau = tau*(1 + p_j/(1-p_j)):
# Wait: DOES B_j sit below tau*(Pois(v_j/tau^2) - v_j/tau^2) in 3-convex order?!
# LET'S TEST NUMERICALLY RIGHT NOW!! (Zero guessing — test exact!)

def check_pois_dom(tau, v, t_vals, p_pow=2):
    # Compare 2-point B on {-v/tau, tau} vs W = tau*(Pois(lam) - lam) where lam = v/tau^2
    # Wait: check exact MGF and exact E[(B - t)_+^p] vs E[(W - t)_+^p]!
    lam = v / (tau * tau)
    pB = v / (tau * tau + v)
    x0 = -v / tau
    x1 = tau
    # Poisson probs up to k = max(50, lam + 15*sqrt(lam))
    Kmax = int(max(60, lam + 15 * math.sqrt(max(1.0, lam)) + 20))
    ks = np.arange(Kmax)
    # log pois probs
    log_p = -lam + ks * math.log(max(1e-300, lam)) - np.array([math.lgamma(k + 1) for k in ks])
    probs = np.exp(log_p)
    w_vals = tau * (ks - lam)
    max_viol = 0.0
    for t in t_vals:
        eB = (1.0 - pB) * (max(0.0, x0 - t)**p_pow) + pB * (max(0.0, x1 - t)**p_pow)
        eW = float(np.dot(probs, np.maximum(0.0, w_vals - t)**p_pow))
        if eB > eW + 1e-14:
            max_viol = max(max_viol, eB - eW)
    return max_viol

for tau in [0.05, 0.1, 0.3, 0.8]:
    for v in [1e-4, 1e-3, 1e-2, 0.05]:
        ts = np.linspace(-2.0, 2.0, 401)
        mv2 = check_pois_dom(tau, v, ts, 2)
        mv3 = check_pois_dom(tau, v, ts, 3)
        if mv2 > 0 or mv3 > 0:
            print(f"  VIOLATION at tau={tau}, v={v}: p=2:{mv2:.3e}, p=3:{mv3:.3e}")
print("  Checked all (tau, v) pairs for E[(B-t)_+^p] <= E[(tau*(Pois(v/tau^2)-v/tau^2) - t)_+^p]:")
# Also check directly for Y_j in [0, tau] with E[Y_j]=m, E[Y_j^2]=v (uncentered!):
# Does E[(Y_j - m - t)_+^p] <= E[(tau*(Pois(v/tau^2) - v/tau^2) - t)_+^p] ALWAYS hold?!
# Wait: compare centered Y_j - m (variance v - m^2 <= v, max <= tau - m <= tau) to B(v, tau) to Pois(v/tau^2)!
# Since E[B(v, tau)] = 0 and E[B^2] = v, wait: what if v/tau^2 is large? Let's test!
for tau in [0.1, 0.3, 0.8]:
    for v in [1e-6, 1e-4, 1e-2, 0.05, 0.2]:
        mv2 = check_pois_dom(tau, v, np.linspace(-2.0, 3.0, 501), 2)
        mv3 = check_pois_dom(tau, v, np.linspace(-2.0, 3.0, 501), 3)
        print(f"    tau={tau:.2f}, v={v:.0e} (lam={v/tau**2:7.3f}): max(eB - ePois) p=2: {mv2:.3e}, p=3: {mv3:.3e}")

# === PART 4: COMPUTE EXACT BENTKUS-PINELIS BOUND ON WinH..WinO AT KASIMIR'S EXACT (mu, V2, tau)!! ===
print("\n=== PART 4: EXACT SHIFTED-POISSON (Y-t)_+^p BOUND ON WinH..WinO AT KASIMIR'S EXACT (mu, V2)!! ===")
def best_poisson_excess(Delta, V2, tau, p_list=(2, 3, 4, 5)):
    """Computes inf_{t < Delta} C_p * E[(tau*(Pois(lam)-lam) - t)_+^p] / (Delta - t)^{p-1}
    where C_p = (p-1)^{p-1} / p^p (EXACT best constant for max(0, y - Delta) <= C_p * max(0, y - t)^p / (Delta - t)^{p-1}!!).
    Check C_p:
      p=2: 1/4   (max(0, y-D) <= (y-t)_+^2 / (4*(D-t)), tight at y = D + (D-t)!)
      p=3: 4/27  (max(0, y-D) <= (4/27)*(y-t)_+^3 / (D-t)^2, tight at y = D + (D-t)/2!)
      p=4: 27/256
      p=5: 256/3125
    Also computes the EXACT Poisson hockey-stick E[(tau*(Pois(lam)-lam) - Delta)_+] (the theoretical Bentkus limit)!
    """
    lam = V2 / (tau * tau)
    Kmax = int(max(100, lam + 18 * math.sqrt(max(1.0, lam)) + 40))
    ks = np.arange(Kmax)
    log_p = -lam + ks * math.log(max(1e-300, lam)) - np.array([math.lgamma(k + 1) for k in ks])
    probs = np.exp(log_p)
    w = tau * (ks - lam)
    exact_hs = float(np.dot(probs, np.maximum(0.0, w - Delta)))
    res = {'exact_pois_hs': exact_hs}
    ts = np.linspace(-3.0 * math.sqrt(V2), Delta - 1e-4, 600)
    for p in p_list:
        Cp = ((p - 1)**(p - 1)) / (p**p)
        best_val = 1e9
        best_t = 0.0
        for t in ts:
            val = Cp * float(np.dot(probs, np.maximum(0.0, w - t)**p)) / ((Delta - t)**(p - 1))
            if val < best_val:
                best_val = val; best_t = t
        res[p] = (best_val, best_t)
    # Also optimal Bennett Chernoff: inf_{t>0} (1/(e*t)) * exp(-t*Delta + lam*(exp(t*tau)-1-t*tau))
    # AND exact integral int_Delta^inf exp(-lam * h(u*tau/V2)) du!
    best_exp = 1e9
    for a in np.linspace(0.05, 30.0, 600):
        if a * tau > 40.0: continue
        expo = -1.0 - a * Delta + lam * (math.exp(a * tau) - 1.0 - a * tau)
        if expo > 50.0: continue
        val = math.exp(expo) / a
        if val < best_exp: best_exp = val
    res['exp'] = best_exp
    return res

for nm in ["WinH", "WinI", "WinJ", "WinK", "WinL", "WinM", "WinN", "WinO"]:
    w = wins[nm]
    mu = C_REF + w['b'] - w['e_acc'] / 4.0
    Delta = C_REF - mu
    V2 = w['x_scaled'] + (mu**2) / 1e6
    print(f"\n  {nm} (Paired2753 b_quad = {w['b']:.6f}, Delta={Delta:.5f}, V2={V2:.5f}, acc*e={w['e_acc']:.5f}):")
    for label, tau in [("tau=acc*e", w['e_acc']), ("tau=acc*e/2", w['e_acc']/2.0), ("tau=acc*e/4", w['e_acc']/4.0), ("tau=0.20", 0.20), ("tau=0.10", 0.10), ("tau=0.05", 0.05), ("tau=0.01", 0.01)]:
        r = best_poisson_excess(Delta, V2, tau)
        print(f"    {label:11s} (tau={tau:.4f}, lam={V2/tau**2:7.2f}): p=2:{r[2][0]:.5f} | p=3:{r[3][0]:.5f} | p=4:{r[4][0]:.5f} | exp:{r['exp']:.5f} | exactPois:{r['exact_pois_hs']:.5f}")

# Also run PART 5: SENSITIVITY OF (HI_A, SALT, WIRE_T) AT ver=2257!!
print("\n=== PART 5: NET WIRE BITS AT ver=2,257 IF WinH..WinO `b` DROPS BY f_b (OR mu_O DROPS BY f_mu)!! ===")
CT_REF = [6510.228, 3668.407, 4583.489, 2403.524]
LAM_SIGN = math.log(18446798701602677395 / (2.0**64))
with open(os.path.join(os.path.dirname(__file__), "paired2753_tables.json")) as f:
    tabs = json.load(f)
M1_dp = {int(k): {int(q): v for q, v in d.items()} for k, d in tabs["M1"].items()}
def exact_mu_at(N_tot):
    tot = 0.0
    for k, U in enumerate([16, 32, 64]):
        lam = N_tot * SLOTS[k] / float(Z_REF)
        s = 0.0
        for q in range(1, 50):
            pq = math.exp(-lam + q*math.log(lam) - math.lgamma(q+1))
            if q in M1_dp[U]:
                s += pq * M1_dp[U][q]
        tot += SH[k] * (SLOTS[k] / float(Z_REF)) * (ACC * TWO127) * s
    return tot
mu_O_ex = exact_mu_at(LIFETIME + 71761947897.0)
for f_mu in [1.0, 0.908]:
    print(f"\n  --- f_mu = {f_mu:.3f} (mu_O_base = {0.933774*f_mu:.4f}) ---")
    for f_b in [1.0, 0.60, 0.45, 0.35, 0.25, 0.15]:
        best = None
        for A in range(128, 138):
            cA = 128.0 / A
            H1 = (128 * A + (256 - A) - 1) // (256 - A)
            d_wire_A = 168.0 * math.log2(A / 135.0) + math.log2(H1 / 143.0)
            d_sr = sum(math.log((1.0 - LAM_SIGN * ct0) / (1.0 - LAM_SIGN * ct0 * (A / 135.0))) / LAM_SIGN for ct0 in CT_REF)
            for SALT in [91, 92, 93, 94]:
                cap_O = 71761947897.0 * (2.0 ** (91 - SALT))
                mu_O_ratio = exact_mu_at(LIFETIME + cap_O) / mu_O_ex
                wt_O = int(math.ceil(98000.0 * (0.933774 * f_mu) * mu_O_ratio / max(1e-6, cA - 0.003)))
                avail_H = 1.0 - cA - 0.00018
                if avail_H <= 0.001: continue
                lo_t, hi_t = max(20000, wt_O), 180000
                def ok_H(T):
                    r = 98000.0 / T
                    dH = cA - (0.585111 * f_mu) * r
                    if dH <= 0.02: return False
                    bH = f_b * 0.048413 * (r * r) * (0.363037 / dH)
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
                    best = (net_b, A, SALT, wt, wt_O, d_wire_A, d_sr + d_wt_c_rel)
        if best:
            nb, A, S, wt, wtO, dwA, dsc = best
            print(f"    f_b={f_b:4.2f} (bH={f_b*0.0484:.4f}): BEST A={A:3d}, SALT={S:2d}, WIRE_T={wt:6,d} (wtO={wtO:6,d}) | dWireA={dwA:+6.2f}b | dSign={dsc:+8,.0f} | NET(ver=2257)={nb:+7.2f}b")
