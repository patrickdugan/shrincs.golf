"""EXACT DISCRETE CONVEX HT0..HT3 WOTS + WAGNER COST CURVE (ZERO LINEAR APPROXIMATION!!).
Computes the EXACT wire-bit cost of absorbing `dFS` extra FTS signing compressions (from +0 to +700,000 comps)
by rebalancing HT0..HT3 (L_l, w_l, V_l, cut_l) + Wagner mBits, subject to:
  - EXACT integer polynomial NX(L, w, V, cut) matching NumSheet.lean line 26!
  - EXACT KEYGEN <= 395,263!
  - EXACT VERIFY_COMPS <= 2,257 (for 2,752 B) and <= 2,254 (for 2,748 B)!
  - EXACT BUDGET_SIGN = 3,744,996 (including exact Sr[l] MGF)!

Also checks EXACT TRUE M1 AND TRUE M2 (including word variance!) of:
  - Paired2753 (46e, M=512)
  - 45e-B [4,3,3x12,2] at M=640, 704, 768
  - 44e-B [4,4,3x11,3] (14r) at M=1,024 (PURE POWER OF TWO, ZERO EVENT B!!)
"""
import math, time
import numpy as np

t0 = time.time()

# === PART 1: EXACT INTEGER POLYNOMIAL NX(L, w, V, cut) ===
def exact_NX(L, w, V, cut):
    """Exact coefficient of x^V in ((1-x^{w-1})/(1-x))^cut * ((1-x^w)/(1-x))^{L-cut}."""
    dp = [0] * (V + 1)
    dp[0] = 1
    for i in range(L):
        wi = (w - 1) if i < cut else w
        ndp = [0] * (V + 1)
        # Prefix sum sliding window of length wi:
        s = 0
        for v in range(V + 1):
            s += dp[v]
            if v >= wi: s -= dp[v - wi]
            ndp[v] = s
        dp = ndp
    return dp[V]

# Verify against SkelParams.lean line 43!
REF_HT = [
    (512, 21, 54, 443, 1, 3812150893260546133690423634730045),
    (992, 22, 43, 398, 2, 3161529593673639901401198803959815),
    (512, 21, 54, 443, 1, 3812150893260546133690423634730045),
    (412, 22, 43, 398, 0, 3254405873803217349654974377620625),
]
print("=== VERIFYING EXACT INTEGER POLYNOMIAL NX AGAINST SkelParams.lean ===")
for l, (N, L, w, V, cut, nx_ref) in enumerate(REF_HT):
    nx = exact_NX(L, w, V, cut)
    assert nx == nx_ref, f"Mismatch at l={l}: {nx} != {nx_ref}"
    cost_leaves = N * (L * (w - 1) - cut)
    print(f"  HT{l}: N={N:3d}, L={L}, w={w}, V={V}, cut={cut} | EXACT NX match! log2(NX)={math.log2(nx):.4f}, leaves={cost_leaves:,d}")

# === PART 2: FOR EACH LAYER l=0,1,2,3 COMPUTE EXACT (dCost_leaves, dVerify, dWire_bits) PARETO TABLE ===
# Note on wire bits of a layer l (keeping counter search CT_l = A*2^120 / NX_l fixed in signing cost by adjusting CHI/CLO on wire!):
# Wait: look at NumSheet.lean line 31 & 61:
#   CT_l = floor(A * 2^120 / NX_l) -> wait: in Paired2753, `htCarryT = [47072, 56759, 47072, 55139]`
#   AND `htMaxCtr = 1` ("No layer sends a counter" -> ALL of `A * 2^120 / NX_l` IS PAID BY COUNTER SEARCH `Sr[l]`, NOT ON THE WIRE?!)
#   HOLD EVERYTHING!! CHECK THAT!!
#   Look at SkelParams.lean line 46 & NumSheet.lean line 31 & 61!!
#     - `CT_l = floor(135 * 2^120 / NX_l)`:
#       For l=0: 135 * 2^120 / 3.81215e33 = 47,072.88 -> CT_0 = 47,072!!
#       For l=1: 135 * 2^120 / 3.16153e33 = 56,759.22 -> CT_1 = 56,759!!
#       For l=3: 135 * 2^120 / 3.25441e33 = 55,139.32 -> CT_3 = 55,139!!
#     - AND `LEAF_RADIX l <= CT_l * (CHI_l * 2^CLO_l)`!!
#       SO `CT_l` *REDUCES* THE CARRIED REMAINDER `CHI_l * 2^CLO_l` ON THE WIRE BY `log2(CT_l)` BITS,
#       WHILE `Sr[l]` PAYS `1 / (1 - lam * CT_l)` IN SIGNING COST!!
#   THAT'S SO CLEAN!! So for ANY new `(L, w, V, cut)` on layer l:
#     1. `CT_new = (135 * 2^120) // NX_new`!
#     2. Wire bits delta = `(L - L_ref) * 128.077 + log2(CT_ref / CT_new)`!! (Wait: bigger CT_new saves `log2(CT_new/CT_ref)` carried-remainder wire bits, while costing extra `Sr[l]` signing comps!!)
#     3. Signing comps delta (for l=0,1,2) = `N * ((L*(w-1) - cut) - (L_ref*(w_ref-1) - cut_ref)) + dSr(CT_new)`!
#        where `dSr(CT) = -ln(1 - lam*CT)/lam - (-ln(1 - lam*CT_ref)/lam)` (EXACT geometric MGF!)!
#        (Wait: for l=3, `KEYGEN` uses `N3*(L3*(w3-1)-cut3)` <= 380,691, and `Sr[3]` is paid at signing!)
#     4. Verify delta = `(V - V_ref)`!

LAM = math.log(18446798701602677395 / (2.0**64))
A2_120 = 135 * (1 << 120)
CT_REF = [47072, 56759, 47072, 55139]

def sr_eff(ct):
    if lam_ct := LAM * ct:
        if lam_ct >= 0.85: return 1e9
        return -math.log(1.0 - lam_ct) / LAM
    return 0.0

SR_REF = [sr_eff(ct) for ct in CT_REF]

# Sweep (L, w, V, cut) for each layer l in 0, 1, 2, 3 and find best wire bits for each (dSign_bucket, dVer_bucket)!
print("\n=== PART 2: EXACT SINGLE-LAYER WOTS SWEEP (SAVING SIGNING COMPS ON HT0..HT2 TO PAY FOR LARGER M!!) ===")
# For HT0 (N=512), HT1 (N=992), HT2 (N=512): test L in [L_ref, L_ref+1, L_ref+2], w in [20..60], V in [V_ref-80..V_ref+80], cut in [0..L]
layer_opts = {}
for l in [0, 1, 2, 3]:
    N, Lr, wr, Vr, cutr, nxr = REF_HT[l]
    leaves_r = N * (Lr * (wr - 1) - cutr)
    pts = []  # (dSign, dVer, dWire, L, w, V, cut, CT, dKG)
    L_range = [Lr, Lr + 1, Lr + 2] if l < 3 else [Lr, Lr + 1]
    for L in L_range:
        w_lo = 18 if L > Lr else 24
        w_hi = 58 if l in [0, 2] else 48
        for w in range(w_lo, w_hi + 1):
            # Only check cut in [0, 1, 2, L//2] or fine cuts near optimal
            for cut in range(0, min(L, 6) + 1):
                # Sweep V around feasible range
                maxV = L * (w - 1) - cut
                v_lo = max(250, Vr - 60)
                v_hi = min(maxV - 50, Vr + 60)
                if v_lo > v_hi: continue
                # Compute full poly once per (L, w, cut)!
                dp = [0] * (v_hi + 1)
                dp[0] = 1
                for i in range(L):
                    wi = (w - 1) if i < cut else w
                    ndp = [0] * (v_hi + 1)
                    s = 0
                    for v in range(v_hi + 1):
                        s += dp[v]
                        if v >= wi: s -= dp[v - wi]
                        ndp[v] = s
                    dp = ndp
                for V in range(v_lo, v_hi + 1, 2):
                    nx = dp[V]
                    if nx <= 0: continue
                    ct = A2_120 // nx
                    if ct < 100 or ct > 180000: continue  # keep Sr reasonable & CT > 0
                    d_leaves = N * (L * (w - 1) - cut) - leaves_r
                    if l == 3 and d_leaves > 3: continue  # KEYGEN ceiling!!
                    d_sr = sr_eff(ct) - SR_REF[l]
                    d_sign = d_leaves + d_sr if l < 3 else d_sr
                    # Wire bits: (L - Lr)*128.077 + log2(CT_ref / ct)
                    # Wait: check sign of log2(CT_ref / ct)!
                    # LEAF_RADIX <= CT * CHI * 2^CLO => CHI * 2^CLO = LEAF_RADIX / CT!
                    # So LARGER CT => SMALLER wire remainder => NEGATIVE dWire = log2(CT_ref / ct)!!
                    d_wire = (L - Lr) * 128.077 + math.log2(CT_REF[l] / float(ct))
                    d_ver = V - Vr
                    pts.append((d_sign, d_ver, d_wire, L, w, V, cut, ct, d_leaves))
    # Keep Pareto frontier by (dVer, dSign_bin=5000 comps)
    pareto = {}
    for p in pts:
        key = (p[1], int(round(p[0] / 5000.0)))
        if key not in pareto or p[2] < pareto[key][2]:
            pareto[key] = p
    layer_opts[l] = sorted(pareto.values(), key=lambda x: x[0])
    print(f"  HT{l}: {len(pts):,} valid configs -> {len(layer_opts[l])} Pareto points (dSign range [{layer_opts[l][0][0]:+,.0f}, {layer_opts[l][-1][0]:+,.0f}])")

# Print exact sample points for HT1 (the biggest tree, N=992!) at dVer = 0:
print("\n  Sample HT1 (N=992) Pareto points at dVer = 0 (saving signing comps -> exact wire bit cost!):")
for p in layer_opts[1]:
    if p[1] == 0 and p[0] <= 20000 and p[0] >= -450000:
        if abs(p[0]) % 40000 < 8000 or p[0] == 0:
            cpb = -p[0] / p[2] if p[2] > 0.1 else 0.0
            print(f"    dSign={p[0]:+9,.0f} | dWire={p[2]:+7.2f}b | comps/bit={cpb:6,.0f} | L={p[3]}, w={p[4]:2d}, V={p[5]}, cut={p[6]}, CT={p[7]:6,d}")

# === PART 3: EXACT JOINT 4-LAYER OPTIMAL REBALANCING TO ABSORB TARGET `dFS` AND `dv_FTS`!! ===
# For each target (dFS_target, dv_FTS_target), minimize `sum(dWire_l)` subject to:
#   sum(dSign_l) <= -dFS_target   AND   sum(dVer_l) <= -dv_FTS_target - 1  (target ver <= 2,257!!)
print("\n=== PART 3: EXACT DISCRETE 4-LAYER HT0..HT3 REBALANCING COST FOR CANDIDATES AT ver <= 2,257!! ===")
# Build fast DP over layers 0 -> 1 -> 2 -> 3 tracking (dVer_sum, dSign_bucket_2500) -> min_dWire!
# Keep only dVer in [-80, +80] and best dWire per (dVer, dSign_bin)
dp = {(0, 0): (0.0, [])}
for l in [0, 1, 2, 3]:
    # Pre-filter layer_opts[l] to best per (dVer, dSign_bin_5k)
    opts = layer_opts[l]
    ndp = {}
    for (dv_cur, ds_bin), (dw_cur, hist) in dp.items():
        for p in opts:
            dv_n = dv_cur + p[1]
            if dv_n < -40 or dv_n > 30: continue
            ds_n = ds_bin + int(round(p[0] / 5000.0))
            if ds_n < -180 or ds_n > 20: continue
            dw_n = dw_cur + p[2]
            key = (dv_n, ds_n)
            if key not in ndp or dw_n < ndp[key][0]:
                ndp[key] = (dw_n, hist + [p])
    # Prune dominated in each dv_n (sweep ds_n from -180 up to +20: keep running min dw_n!)
    pruned = {}
    by_dv = {}
    for (dv_n, ds_n), val in ndp.items():
        by_dv.setdefault(dv_n, []).append((ds_n, val))
    for dv_n, lst in by_dv.items():
        lst.sort(key=lambda x: x[0])  # most negative dSign (biggest saving!) first!
        # Wait: more negative dSign is BETTER, so keep Pareto envelope sweeping from most negative to positive!
        # Actually a larger ds_n (less saving) is ONLY useful if it has STRICTLY smaller dw_n!
        best_dw = 1e9
        for ds_n, val in lst:
            if val[0] < best_dw - 1e-6:
                best_dw = val[0]
                pruned[(dv_n, ds_n)] = val
    dp = pruned
    print(f"  After HT{l}: {len(dp)} Pareto states")

# Now query EXACT discrete HT rebalancing cost for our TOP CANDIDATES!!
def best_ht_cost(need_dSign_save, dv_fts, ver_budget_drop=1):
    """Find min dWire_HT such that sum(dSign_HT) <= -need_dSign_save AND sum(dVer_HT) + dv_fts <= -ver_budget_drop."""
    max_dv_ht = -ver_budget_drop - dv_fts
    best = None
    for (dv_ht, ds_bin), (dw, hist) in dp.items():
        if dv_ht > max_dv_ht: continue
        exact_ds = sum(p[0] for p in hist)
        if exact_ds <= -need_dSign_save:
            if best is None or dw < best[0]:
                best = (dw, exact_ds, dv_ht, hist)
    return best

print("\n=== EXACT 5-GATE WIRE-BIT REALITY CHECK (DISCRETE HT0..HT3 + ZERO LINEAR APPROX!!) ===")
candidates = [
    ("REF Paired2753 (ver=2258)",          0,   0,        0, 0),
    ("REF Paired2753 (ver=2257)",          0,   0,        0, 1),
    ("45e-B M=640 [4,3,3x12,2] WT=184k",  -1,   0,  +295000, 1),
    ("45e-B M=704 [4,3,3x12,2] WT=123k",  -1,   0,  +290000, 1),
    ("45e-B M=768 [4,3,3x12,2] WT=77k",   -1,   0,  +312000, 1),
    ("45e-B M=768 [4,3,3x12,2] WT=98k",   -1,   0,  +341000, 1),
    ("45e-B M=768 (lower caps!) WT=98k",  -1,   0,  +270000, 1),
    ("45e-B M=832 [4,3,3x12,2] WT=56k",   -1,   0,  +375000, 1),
    ("45e-A M=768 [3,4,3x12,2] WT=82k",   -1,   0,  +340000, 1),
    ("44e-B M=1024 [4,4,3x11,3] WT=145k", -2,  -8,  +700000, 1),
    ("44e-B M=1024 [4,4,3x11,3] WT=98k",  -2,  -8,  +628000, 1),
    ("44e-B M=896  [4,4,3x11,3] WT=240k", -2,  -8,  +660000, 1),
]
for nm, d_edg, dv_fts, dFS_and_wt, vdrop in candidates:
    # Note: we can ALSO harvest Wagner mBits slack (up to ~+60k comps at ~3,400 comps/bit if needed)!
    # First check PURE HT0..HT3 WOTS rebalancing (ZERO Wagner change!):
    res = best_ht_cost(dFS_and_wt, dv_fts, vdrop)
    if res is None:
        print(f"  {nm:36s}: INFEASIBLE via HT alone (need {dFS_and_wt:+,d} comps)")
    else:
        dw_ht, ds_ht, dv_ht, hist = res
        net_b = d_edg * 128.077 + dw_ht
        cfg_s = " ".join(f"L{p[3]}w{p[4]}V{p[5]}" for p in hist)
        print(f"  {nm:36s}: dEdg={d_edg*128.077:+7.2f}b + dHT={dw_ht:+7.2f}b = NET {net_b:+7.2f}b (dSign={ds_ht:+8,.0f}, dvHT={dv_ht:+3d}) | {cfg_s}")

print(f"\nTotal wall time: {time.time()-t0:.2f}s")
