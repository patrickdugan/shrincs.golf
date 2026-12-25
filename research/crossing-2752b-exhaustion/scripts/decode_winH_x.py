import os
"""EXACT X-RAY OF WinH.x (= 0.079679 * 2^-254) AND WinO.mu (= 0.933774 * 2^-127)!!
Decodes EVERY SINGLE TERM in Paired2753's Paired2753 proof:
  1. Exact diagonal vs off-diagonal vs clip-credit breakdown of WinH.x across k=0,1,2 and q=1..28!
  2. Exact Q7K1..Q28K2 histogram of pathCov (what values of X_p actually produce V_2 = 0.079679?!)!
  3. Exact check of Paired2753's uncollected credits in PairedBudgetRows.lean (q<7, last(6..10)=0, rejoin=0, penult=0)!
  4. Exact check of `base` (firstMean) vs our exact DP `Mt` (where did the 8.5% / 10.15% difference come from?!)!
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

# 1. Read exact `limitFor` or `base` and `upperRows` and `merged` and `ledgerLines`!
pi_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PathIntegral.lean"), encoding="utf-8").read()
pb_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PairedBudget.lean"), encoding="utf-8").read()
pbr_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "PairedBudgetRows.lean"), encoding="utf-8").read()
wc_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "WinClose.lean"), encoding="utf-8").read()
sw_txt = open(os.path.join(os.environ.get("PAIRED2753_REF_DIR", os.path.join(os.path.dirname(__file__), "paired2753_ref")), "S54W_Windows.lean"), encoding="utf-8").read()

# Parse upperRows from PairedBudgetRows.lean
m = re.search(r"def upperRows : List \(List ℕ\) :=\s*(\[\[.*?\]\])", pbr_txt, re.S)
upperRows = eval(m.group(1))
print(f"Parsed upperRows: {[len(r) for r in upperRows]} entries per route")

# Parse merged from PairedBudget.lean
m0 = re.search(r"if k = 0 then\s*(\[.*?\])\s*else\s*(\[.*?\])", pb_txt, re.S)
merged_k = [eval(m0.group(1)), eval(m0.group(2)), [0]*29]

# Parse ledgerLines from PathIntegral.lean: ⟨gross, adj, merged, rejoin, last, penult⟩
m_ll = re.search(r"def ledgerLines .*?:=\s*(\[\[.*?\]\])", pi_txt, re.S)
ll_str = m_ll.group(1).replace("⟨", "(").replace("⟩", ")")
ledgerLines = eval(ll_str)  # 3 lists of len 24 (for q = 5..28)
print(f"Parsed ledgerLines: {[len(r) for r in ledgerLines]} entries per route (q=5..28)")

# Parse Q7K1..Q28K2 scoredMarks from PathIntegral.lean
marks = {}
for mm in re.finditer(r"namespace Q(\d+)K(\d+)\s+scoredMarks money16 (\[.*?\])\s+scoredMarks money32 (\[.*?\])\s+scoredMarks money64 (\[.*?\])", pi_txt, re.S):
    q = int(mm.group(1)); K = int(mm.group(2))
    marks[(q, K)] = [eval(mm.group(3)), eval(mm.group(4)), eval(mm.group(5))]
print(f"Parsed Q*K* marks: {len(marks)} entries, sample len={len(marks[(7,1)][0])}")

# Parse WinH..WinO x, b, e, numer, denom
wins = {}
for mm in re.finditer(r"namespace (Win[H-O])\s+def b : ℚ := (\d+)/2\^(\d+)\s+def e : ℚ := (\d+)/2\^(\d+)\s+def x : ℚ := (\d+)/2\^(\d+)", pi_txt):
    nm = mm.group(1)
    wins[nm] = dict(
        b=int(mm.group(2))/(2.0**int(mm.group(3)))*TWO127,
        e=int(mm.group(4))/(2.0**int(mm.group(5)))*TWO127,
        x_scaled=(ACC**2)*(int(mm.group(6))/(2.0**int(mm.group(7))))*(TWO127**2)
    )

# Also check `S54W_Windows.lean` `data` (H140, L165, Pu320) for comparison, AND compute exact breakdown of WinH.x!
# Wait: what are the units of `upperRows`, `ledgerLines`, `scoredMarks`, and `limitFor k q 2`?
# Check `PairedBudget.lean`:
#   net b = (b.gross + b.adj - b.merged - b.rejoin - b.last - b.penult) * 2^124
#   And in `PathIntegral.lean`: `required` compares `dampPairs <= z / 2^320`!!
#   So `upperRows[k][q]` is in units of `2^(124 - 320) = 2^-196`!!
#   And `amount` divides `(totalCost / 2^320)` by `(U * 2^44)`!
#   Let's check `sum_k sum_q` for `WinH` (`cap_H = 611,382,492`, `N_H = LIFETIME + cap_H`)!!
CAP_H = 611382492
CAP_O = 71761947897

# Load exact DP M1 and M2 from fast_exact_paired_2752 or paired2753_tables.json!
# Wait: earlier Mt[0][15] = 2.2677e27! Check units of Mt in paired2753_tables.json!
# Notice 2.2677e27 / 2^200 = 1.411e-33! That matches exact DP E[covDir] = 1.161e-33 * (U*2^44)? No, check!
d_tab = json.load(open(os.path.join(os.path.dirname(__file__), "paired2753_tables.json")))
Mt = d_tab["Mt"]
print(f"\n=== CHECKING UNITS OF paired2753_tables.json `Mt` vs Exact DP ===")
# In WinClose.lean line 784: `base k q = (limitFor k q 1 + 2^48 - 1) / 2^48`, unit(base) = base / 2^200!
# Let's check Mt[0][15] / 2^200!!
for k in range(3):
    print(f"  k={k} (U={OWNS[k]}): Mt[k][15]/2^200 = {Mt[k][15] / (2.0**200):.6e}, Mt[k][20]/2^200 = {Mt[k][20] / (2.0**200):.6e}")

# Now compute mu_H and mu_O directly from `Mt[k][q] / 2^200` (with Pois(N * slot / ZM) AND Pois(N * slot / Z))!!
def eval_mu_mt(N_tot, denom_Z):
    tot = 0.0
    for k in range(3):
        lam = N_tot * SLOTS[k] / float(denom_Z)
        s = 0.0
        for q in range(1, 29):
            pq = math.exp(-lam + q * math.log(lam) - math.lgamma(q + 1))
            s += pq * (Mt[k][q] / (2.0**200))
        tot += SH[k] * ACC * TWO127 * s
    return tot

print(f"  Using Mt/2^200 (Z_REF):  mu_H = {eval_mu_mt(LIFETIME + CAP_H, Z_REF):.6f}, mu_O = {eval_mu_mt(LIFETIME + CAP_O, Z_REF):.6f}")
print(f"  Using Mt/2^200 (ZM_REF): mu_H = {eval_mu_mt(LIFETIME + CAP_H, ZM_REF):.6f}, mu_O = {eval_mu_mt(LIFETIME + CAP_O, ZM_REF):.6f}")
print(f"  PathIntegral.lean:       mu_H = 0.585111, mu_O = 0.933774")

# Now check `WinH.x` (= 0.079679 * 2^-254) BREAKDOWN BY ROUTE k AND LOAD q!!
# In CodeWJ9Cost.lean:
#   diagB = sum_k sh[k] * (slot[k] / Y1) * sum_{q=1}^{28} P(Pois_k = q) * V(k, q)
#   where V(k, q) = (diagonal(k, q) + pairs(k, q)) / (U_k * 2^44)!!
#   And pairs(k, q) = (upper[k][q] + adj - merged - last) * 2^-196 (for q >= 7), or upper[k][7]*2^-196 (for q=5,6)!
#   Wait: what is `diagonal(k, q)`? It's `pairedMean U q 2 - returnAt(...)`!
#   Let's compute the EXACT off-diagonal `pairs` contribution to `WinH.x` first!
print("\n=== EXACT BREAKDOWN OF WinH.x (= 0.079679 * 2^-254): OFF-DIAGONAL PAIRS vs DIAGONAL!! ===")
tot_pairs_net = 0.0
tot_pairs_gross = 0.0
tot_pairs_merged = 0.0
tot_pairs_last = 0.0
tot_pairs_adj = 0.0
tot_pairs_q56 = 0.0
by_q_pairs = {}
for k in range(3):
    U = OWNS[k]
    lam = (LIFETIME + CAP_H) * SLOTS[k] / float(ZM_REF)
    rk = SLOTS[k] / float(ZM_REF)
    scale_k = SH[k] * rk * (ACC * TWO127)**2 / (U * float(1 << 44))
    k_net = 0.0; k_gross = 0.0; k_mer = 0.0; k_lst = 0.0; k_adj = 0.0; k_q56 = 0.0
    for q in range(5, 29):
        pq = math.exp(-lam + q * math.log(lam) - math.lgamma(q + 1))
        # ledgerLines[k][q-5] = (gross_old, adj, merged_old, rejoin, last, penult)
        _, adj, _, _, last_old, _ = ledgerLines[k][q - 5]
        gross = upperRows[k][q]
        mer = merged_k[k][q] if k < 2 else ledgerLines[k][q - 5][2]
        lst = 0 if (6 <= q <= 10) else last_old
        if q < 7:
            net_val = upperRows[k][7]
            c_net = scale_k * pq * (net_val / (2.0**196))
            k_q56 += c_net; k_net += c_net; k_gross += c_net
        else:
            net_val = gross + adj - mer - lst
            c_net = scale_k * pq * (net_val / (2.0**196))
            k_net += c_net
            k_gross += scale_k * pq * (gross / (2.0**196))
            k_adj += scale_k * pq * (adj / (2.0**196))
            k_mer += scale_k * pq * (mer / (2.0**196))
            k_lst += scale_k * pq * (lst / (2.0**196))
        by_q_pairs[q] = by_q_pairs.get(q, 0.0) + c_net
    print(f"  Route k={k} (U={U:2d}): pairs_net={k_net:.6f} (gross={k_gross:.6f}, +adj={k_adj:.6f}, -merged={k_mer:.6f}, -last={k_lst:.6f}, q5..6={k_q56:.6f})")
    tot_pairs_net += k_net; tot_pairs_gross += k_gross; tot_pairs_merged += k_mer; tot_pairs_last += k_lst; tot_pairs_adj += k_adj; tot_pairs_q56 += k_q56

print(f"  TOTAL OFF-DIAGONAL PAIRS = {tot_pairs_net:.6f} out of WinH.x = {wins['WinH']['x_scaled']:.6f} ({100.0*tot_pairs_net/wins['WinH']['x_scaled']:.2f}%!!)")
print(f"  REMAINDER (DIAGONAL + q<=4 + slk/wt ceil) = {wins['WinH']['x_scaled'] - tot_pairs_net:.6f} ({100.0*(1 - tot_pairs_net/wins['WinH']['x_scaled']):.2f}%!!)")
print(f"  (Total gross={tot_pairs_gross:.6f}, +adj={tot_pairs_adj:.6f}, -merged={tot_pairs_merged:.6f}, -last={tot_pairs_last:.6f}, q5..6={tot_pairs_q56:.6f})")

# Check q=6..10 uncollected `last` credit!!
uncollected_last = 0.0
for k in range(3):
    U = OWNS[k]
    lam = (LIFETIME + CAP_H) * SLOTS[k] / float(ZM_REF)
    rk = SLOTS[k] / float(ZM_REF)
    scale_k = SH[k] * rk * (ACC * TWO127)**2 / (U * float(1 << 44))
    for q in range(6, 11):
        pq = math.exp(-lam + q * math.log(lam) - math.lgamma(q + 1))
        _, _, _, _, last_old, _ = ledgerLines[k][q - 5]
        uncollected_last += scale_k * pq * (last_old / (2.0**196))
print(f"  Uncollected `last` credit at q=6..10: {uncollected_last:.6f} ({100.0*uncollected_last/wins['WinH']['x_scaled']:.2f}% of WinH.x)")

print("\n  Top q contributions to OFF-DIAGONAL PAIRS in WinH.x:")
for q in sorted(by_q_pairs.keys()):
    if by_q_pairs[q] > 0.0005:
        print(f"    q={q:2d}: {by_q_pairs[q]:.6f} ({100.0*by_q_pairs[q]/wins['WinH']['x_scaled']:.2f}%)")

# Also check S54W_Windows.lean `data` (H140, L165, Pu320) — WHAT WAS H (heavy) vs L (diag) vs Pu (pairs) in baseline/Paired2753's S54W_Windows?!
m_data = re.search(r"def data : List Table := (\[\[\[.*?\]\]\])", sw_txt, re.S)
s54_data = eval(m_data.group(1))
print("\n=== COMPARE WITH S54W_Windows.lean `data` (H140, L165, Pu320) AT WinH!! ===")
tot_H = 0.0; tot_L = 0.0; tot_P = 0.0
for k in range(3):
    U = OWNS[k]
    lam = (LIFETIME + CAP_H) * SLOTS[k] / float(ZM_REF)
    rk = SLOTS[k] / float(ZM_REF)
    sH = 0.0; sL = 0.0; sP = 0.0
    for q in range(1, 29):
        pq = math.exp(-lam + q * math.log(lam) - math.lgamma(q + 1))
        H140, L165, Pu320 = s54_data[k][q - 1]
        sH += pq * (H140 / (2.0**140))
        sL += pq * (L165 / (2.0**165))
        sP += pq * (Pu320 / (2.0**320))
    cH = SH[k] * ACC * TWO127 * sH
    cL = SH[k] * rk * (ACC * TWO127)**2 * sL / (U * float(1 << 44))
    cP = SH[k] * rk * (ACC * TWO127)**2 * sP / (U * float(1 << 44))
    print(f"  k={k} (U={U:2d}): H={cH:.6f}, L_diag(raw)={cL:.6e}, Pu_pairs={cP:.6f}")
    tot_H += cH; tot_P += cP
print(f"  S54W TOTALS: H={tot_H:.6f} (at tau_S54W), Pu_pairs={tot_P:.6f}")
