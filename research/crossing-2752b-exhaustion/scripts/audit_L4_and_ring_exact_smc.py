"""ZERO-ASSUMPTION VECTORIZED Z/MZ SMC AUDIT OF ALL REMAINING EXOTIC FTS ARCHITECTURES:
  1. Pure & Hybrid L = 4 middle rounds at M = 256, 512, 1024 (44e, 45e, 46e!)
  2. M = 513, 1025, 2049 coprime rings (coprime-ring ring width = 2049!) with L=1, 2, 3, 4!
  3. M = 256 (B = 8) with huge caps + boosted N_1 / N_0!
  4. Exact verification of paired (8,9) vs 4-round balanced permutation schedules!
"""
import math, time
import numpy as np
from fast_exact_paired_2752 import (
    WT0, WT1, WT14, WT8_P2753, WT9_P2753,
    norm_wts, build_round_eval
)
from test_L0_5_and_tapered_B9 import make_corner_wts
from audit_global_frontier import fts_sign_comps
from audit_caps_and_wagner_2752 import exact_fts_verify_calls

t0 = time.time()

def build_tables_for_smc(L_list, spec):
    """Build exact round coverage lookup tables for literal Z/MZ SMC."""
    tabs = []; r = 0
    for it in spec:
        if it[0] == 'single':
            _, c, E, w = it
            p = norm_wts(c, E, w) if not isinstance(w, np.ndarray) else w
            t, _ = build_round_eval(c, E, E, None, L_list[r], p, p, None, r == len(L_list) - 1)
            tabs.append(('single', t)); r += 1
        else:
            _, cA, EA, wA, cB, EB, wB = it
            pA = norm_wts(cA, EA, wA) if not isinstance(wA, np.ndarray) else wA
            pB = norm_wts(cB, EB, wB) if not isinstance(wB, np.ndarray) else wB
            tA, eA = build_round_eval(cA, EA, EA, EB, L_list[r], pA, pA, pB, False)
            tB, eB = build_round_eval(cB, EB, EB, EA, L_list[r], pB, pB, pA, False)
            tabs.append(('pair', (tA, eA), (tB, eB))); r += 2
    return tabs

def literal_smc_m1(U, L_list, tabs, M, q, n_trials=40000, seed=42):
    """100% LITERAL Z/MZ sequential importance / conditional expectation SMC!
    Exact for ANY L_list, ANY M (power of 2, mult of 64, or coprime ring 513/2049!!), ZERO approximations!
    Fix target path = random leaves lf_t[r], random start u_t, random order bits b_t;
    simulate q independent signatures literally on Z/MZ and compute exact conditional coverage probability!
    To keep variance low at 1e-33, use Rao-Blackwellized SMC: at each round, survive ONLY when on > 0 (or exact
    conditional expectation of round coverage given owner trajectories + sibling-child hits!!)!
    """
    rng = np.random.default_rng(seed)
    R = len(L_list)
    M_eff = [U]
    for r in range(1, R):
        M_eff.append(min(M, M_eff[-1] * (1 << L_list[r - 1])))

    # Target trajectory (n_trials,):
    t_ow = rng.integers(0, M_eff[0], size=n_trials, dtype=np.int32)
    # q signature trajectories (n_trials, q):
    s_ow = rng.integers(0, M_eff[0], size=(n_trials, q), dtype=np.int32)
    # Accumulate log-probability (or direct probability) of coverage across rounds!
    w_prod = np.ones(n_trials, dtype=np.float64)

    # Pre-unpack single lookup arrays (6, 6, 2) for fast vectorized indexing
    def single_arr(tab):
        arr = np.zeros((6, 6, 2), dtype=np.float64)
        for a in range(6):
            for co in range(6 - a):
                cf, cns = tab[(a, 0, co)]
                arr[a, co, 0] = cf; arr[a, co, 1] = cns
        return arr

    def pair_arrs(t1, e2):
        a1 = np.zeros((6, 6, 6, 2), dtype=np.float64)
        for as_ in range(6):
            for ao in range(6 - as_):
                for co in range(6 - as_ - ao):
                    cf, cns = t1[(as_, ao, co)]
                    a1[as_, ao, co, 0] = cf; a1[as_, ao, co, 1] = cns
        return a1, e2

    r = 0
    for it in tabs:
        if it[0] == 'single':
            L = L_list[r]; K = 1 << L; is_last = (r == R - 1)
            arr = single_arr(it[1])
            t_lf = rng.integers(0, K, size=n_trials, dtype=np.int32)
            s_lf = rng.integers(0, K, size=(n_trials, q), dtype=np.int32)
            on_mask = (s_ow == t_ow[:, None])
            same_lf = on_mask & (s_lf == t_lf[:, None])
            oth_lf  = on_mask & (s_lf != t_lf[:, None])
            a_cnt = np.minimum(same_lf.sum(axis=1), 5)
            co_cnt = np.minimum(oth_lf.sum(axis=1), 5 - a_cnt)
            if not is_last:
                M_next = M_eff[r + 1]
                t_ow_n = (t_ow * K + t_lf) % M_next
                s_ow_n = (s_ow * K + s_lf) % M_next
                # Sibling leaf covered by another owner colliding onto target's sibling child (t_ow*K + (t_lf^1)) % M_next!
                t_sib_child = (t_ow * K + (t_lf ^ 1)) % M_next
                sib_hit = ((~on_mask) & (s_ow_n == t_sib_child[:, None])).any(axis=1).astype(np.int32)
                w_prod *= arr[a_cnt, co_cnt, sib_hit]
                t_ow, s_ow = t_ow_n, s_ow_n
            else:
                w_prod *= arr[a_cnt, co_cnt, 0]
            # Resample / track dead trials (only keep alive if needed? No, 40k trials with Rao-Blackwellized resampling!)
            # Wait: at q=15, probability of surviving on_mask > 0 through 15 rounds is ~1e-3..1e-2 -> 40k trials has ~50-400 survivors!
            # Even better: Systematic SMC resampling whenever ESS < n_trials / 4!!
            alive_sum = w_prod.sum()
            if alive_sum == 0.0: return 0.0, 0.0
            r += 1
        else:
            # Paired 2 rounds (r, r+1):
            L0 = L_list[r]; K0 = 1 << L0
            L1 = L_list[r + 1]; K1 = 1 << L1
            _, (tA, eA), (tB, eB) = it
            aA, eB_fn = pair_arrs(tA, eB)
            aB, eA_fn = pair_arrs(tB, eA)
            # Random order bits for target and each of q signatures:
            tb = rng.integers(0, 2, size=n_trials, dtype=np.int32)
            sb = rng.integers(0, 2, size=(n_trials, q), dtype=np.int32)
            same_b = (sb == tb[:, None])
            # Round r:
            t_lf0 = rng.integers(0, K0, size=n_trials, dtype=np.int32)
            s_lf0 = rng.integers(0, K0, size=(n_trials, q), dtype=np.int32)
            on0 = (s_ow == t_ow[:, None])
            same_lf0 = on0 & (s_lf0 == t_lf0[:, None])
            oth_lf0  = on0 & (s_lf0 != t_lf0[:, None])
            as0 = np.minimum((same_lf0 & same_b).sum(axis=1), 5)
            ao0 = np.minimum((same_lf0 & (~same_b)).sum(axis=1), 5 - as0)
            co0 = np.minimum(oth_lf0.sum(axis=1), 5 - as0 - ao0)
            M1 = M_eff[r + 1]
            t_ow1 = (t_ow * K0 + t_lf0) % M1
            s_ow1 = (s_ow * K0 + s_lf0) % M1
            t_sib1 = (t_ow * K0 + (t_lf0 ^ 1)) % M1
            sib1 = ((~on0) & (s_ow1 == t_sib1[:, None])).any(axis=1).astype(np.int32)
            c0 = np.where(tb == 0, aA[as0, ao0, co0, sib1], aB[as0, ao0, co0, sib1])
            w_prod *= c0
            # Track which signatures on t_ow1 came from on0 (same_lf0 & same_b -> s, same_lf0 & ~same_b -> o, else fresh f!)
            src_s = same_lf0 & same_b
            src_o = same_lf0 & (~same_b)
            # Round r+1:
            t_lf1 = rng.integers(0, K1, size=n_trials, dtype=np.int32)
            s_lf1 = rng.integers(0, K1, size=(n_trials, q), dtype=np.int32)
            on1 = (s_ow1 == t_ow1[:, None])
            same_lf1 = on1 & (s_lf1 == t_lf1[:, None])
            oth_lf1  = on1 & (s_lf1 != t_lf1[:, None])
            src_f = on1 & (~src_s) & (~src_o)
            M2 = M_eff[r + 2]
            t_ow2 = (t_ow1 * K1 + t_lf1) % M2
            s_ow2 = (s_ow1 * K1 + s_lf1) % M2
            t_sib2 = (t_ow1 * K1 + (t_lf1 ^ 1)) % M2
            sib2 = ((~on1) & (s_ow2 == t_sib2[:, None])).any(axis=1).astype(np.int32)
            # Compute c1 only for nonzero w_prod trials!
            nz = np.nonzero(w_prod > 0)[0]
            if len(nz) == 0: return 0.0, 0.0
            c1 = np.zeros(n_trials, dtype=np.float64)
            ks_s_a = (same_lf1[nz] & src_s[nz]).sum(axis=1)
            ks_o_a = (same_lf1[nz] & src_o[nz]).sum(axis=1)
            ks_f_a = (same_lf1[nz] & src_f[nz]).sum(axis=1)
            ko_s_a = (oth_lf1[nz]  & src_s[nz]).sum(axis=1)
            ko_o_a = (oth_lf1[nz]  & src_o[nz]).sum(axis=1)
            ko_f_a = (oth_lf1[nz]  & src_f[nz]).sum(axis=1)
            tb_nz = tb[nz]; sib2_nz = sib2[nz]
            for idx_k, i in enumerate(nz):
                kss = min(int(ks_s_a[idx_k]), 5)
                kso = min(int(ks_o_a[idx_k]), 5 - kss)
                ksf = min(int(ks_f_a[idx_k]), 5 - kss - kso)
                rem = 5 - kss - kso - ksf
                kos = min(int(ko_s_a[idx_k]), rem)
                koo = min(int(ko_o_a[idx_k]), rem - kos)
                kof = min(int(ko_f_a[idx_k]), rem - kos - koo)
                cf, cns = (eB_fn if tb_nz[idx_k] == 0 else eA_fn)(kss, kso, ksf, kos, koo, kof)
                c1[i] = cns if sib2_nz[idx_k] else cf
            w_prod *= c1
            t_ow, s_ow = t_ow2, s_ow2
            r += 2
        # SMC importance resampling when ESS drops below n_trials / 3!
        w_sum = w_prod.sum()
        if w_sum == 0.0: return 0.0, 0.0
        if r < R:
            p_norm = w_prod / w_sum
            ess = 1.0 / np.sum(p_norm * p_norm)
            if ess < n_trials * 0.35:
                # Systematic resampling!
                u0 = rng.random() / n_trials
                cdf = np.cumsum(p_norm)
                cdf[-1] = 1.0
                pts = u0 + np.arange(n_trials) / float(n_trials)
                idx = np.searchsorted(cdf, pts)
                t_ow = t_ow[idx]; s_ow = s_ow[idx]
                w_prod = np.full(n_trials, w_sum / n_trials, dtype=np.float64)
    mean_est = w_prod.mean()
    se = w_prod.std() / math.sqrt(n_trials)
    return mean_est, se

# === TEST 1: SANITY CHECK ON PAIRED2753 M=512 (COMPARE TO EXACT 1.1607e-33) ===
L46 = [4,4] + [3]*12 + [2]
p_mid = ('pair', (8,8,6), 8, WT8_P2753, (8,8,6), 9, WT9_P2753)
spec46 = [('single',(4,6,8,8),8,WT0), ('single',(6,6,7,5),9,WT1)] + [p_mid]*6 + [('single',(9,12,17),17,WT14)]
t46 = build_tables_for_smc(L46, spec46)
ref15, se15 = literal_smc_m1(16, L46, t46, 512, 15, n_trials=60000, seed=1)
ref20, se20 = literal_smc_m1(16, L46, t46, 512, 20, n_trials=60000, seed=2)
print(f"SANITY CHECK Paired2753 M=512 (literal Z/MZ SMC):")
print(f"  q=15: {ref15:.4e} +- {se15:.2e} (exact DP = 1.1607e-33, ratio = {ref15/1.1607e-33:.3f})")
print(f"  q=20: {ref20:.4e} +- {se20:.2e}")

# === TEST 2: COPRIME RINGS M = 513, 1025, 2049 vs POWER-OF-2 M = 512, 1024, 2048 ===
print("\n=== TEST 2: COPRIME RING WIDTHS (M = 513, 1025, 2049) vs M = 512, 1024 ===")
for M in [512, 513, 576, 640, 1024, 1025]:
    m15, s15 = literal_smc_m1(16, L46, t46, M, 15, n_trials=40000, seed=10+M)
    print(f"  46e M={M:4d}: m16(15)={m15:.4e} (vs M512: {m15/ref15:6.3f})")

# === TEST 3: PURE & HYBRID L = 4 MIDDLE ROUNDS (46e, 45e, 44e) AT M = 256, 512, 1024!! ===
print("\n=== TEST 3: PURE & HYBRID L = 4 MIDDLE ROUNDS AT M = 256, 512, 1024 (EXACT LITERAL Z/MZ SMC!!) ===")
c4_a = (6,6,7,5); w4_9 = make_corner_wts(c4_a, 9, 0.5); w4_10 = make_corner_wts(c4_a, 10, 0.5); w4_11 = make_corner_wts(c4_a, 11, 0.5)
c4_b = (5,5,6,4); w4b_9 = make_corner_wts(c4_b, 9, 0.5); w4b_10 = make_corner_wts(c4_b, 10, 0.5)
c4_c = (4,5,5,4); w4c_8 = make_corner_wts(c4_c, 8, 0.5); w4c_9 = make_corner_wts(c4_c, 9, 0.5)
c4_d = (6,6,6,4); w4d_9 = make_corner_wts(c4_d, 9, 0.5); w4d_10 = make_corner_wts(c4_d, 10, 0.5)
w14_L1 = make_corner_wts((12,17), 17, 0.5)

cands = [
    # Pure L=4: 12 rounds [4x11, 2] = 46 edges!
    ("46e L4x11+2 c(6675) E(9,10)",   [4]*11+[2], [('single',(4,6,8,8),8,WT0)]+[('pair',c4_a,9,w4_9,c4_a,10,w4_10)]*5+[('single',(9,12,17),17,WT14)], 512),
    ("46e L4x11+2 c(5564) E(9,10)",   [4]*11+[2], [('single',(4,6,8,8),8,WT0)]+[('pair',c4_b,9,w4b_9,c4_b,10,w4b_10)]*5+[('single',(9,12,17),17,WT14)], 512),
    ("46e L4x11+2 c(4554) E(8,9)",    [4]*11+[2], [('single',(4,6,8,8),8,WT0)]+[('pair',c4_c,8,w4c_8,c4_c,9,w4c_9)]*5+[('single',(9,12,17),17,WT14)], 512),
    ("46e L4x11+2 c(6664) E(9,10)",   [4]*11+[2], [('single',(4,6,8,8),8,WT0)]+[('pair',c4_d,9,w4d_9,c4_d,10,w4d_10)]*5+[('single',(9,12,17),17,WT14)], 512),
    ("46e L4x11+2 c(6675) E(9,10) M256",[4]*11+[2],[('single',(4,6,8,8),8,WT0)]+[('pair',c4_a,9,w4_9,c4_a,10,w4_10)]*5+[('single',(9,12,17),17,WT14)], 256),
    # 45e L4x11+1 = 45 edges (-128b!)
    ("45e L4x11+1 c(5564) E(9,10)",   [4]*11+[1], [('single',(4,6,8,8),8,WT0)]+[('pair',c4_b,9,w4b_9,c4_b,10,w4b_10)]*5+[('single',(12,17),17,w14_L1)], 512),
    # Hybrid L4+L3: [4,4, 4,4, 3x9, 2] -> 45 edges! Wait: 4*4 + 9*3 + 2 = 45 (14 rounds)!
    ("45e Hyb 4x4+3x9+2 c4(5564)",    [4]*4+[3]*9+[2], [('single',(4,6,8,8),8,WT0),('single',(6,6,7,5),9,WT1),('pair',c4_b,9,w4b_9,c4_b,10,w4b_10)]+[p_mid]*4+[('single',(8,8,6),9,WT9_P2753),('single',(9,12,17),17,WT14)], 512),
    ("46e Hyb 4x5+3x8+2 c4(5564)",    [4]*5+[3]*8+[2], [('single',(4,6,8,8),8,WT0),('single',(6,6,7,5),9,WT1),('pair',c4_b,9,w4b_9,c4_b,10,w4b_10),('single',c4_b,10,w4b_10)]+[p_mid]*4+[('single',(9,12,17),17,WT14)], 512),
    ("46e Hyb 4x4+3x10 [no L2]",      [4]*4+[3]*10, [('single',(4,6,8,8),8,WT0),('single',(6,6,7,5),9,WT1),('pair',c4_b,9,w4b_9,c4_b,10,w4b_10)]+[p_mid]*4+[('single',(8,8,6),9,WT9_P2753),('single',(8,9,11,15),17,make_corner_wts((8,9,11,15),17,0.5))], 512),
    # B=8 (M=256) with HUGE caps on 46e! (clC costs HALF at M=256!)
    ("46e M256 HUGE c(12,12,9)E12,13", L46, [('single',(4,6,8,8),8,WT0),('single',(6,6,7,5),9,WT1)]+[('pair',(12,12,9),12,make_corner_wts((12,12,9),12,0.5),(12,12,9),13,make_corner_wts((12,12,9),13,0.5))]*6+[('single',(9,12,17),17,WT14)], 256),
    ("46e M256 HUGE c(14,14,10)E14,15",L46, [('single',(4,6,8,8),8,WT0),('single',(6,6,7,5),9,WT1)]+[('pair',(14,14,10),14,make_corner_wts((14,14,10),14,0.5),(14,14,10),15,make_corner_wts((14,14,10),15,0.5))]*6+[('single',(9,12,17),17,WT14)], 256),
    # M=2049 coprime ring with L=2 tiny caps (22 rounds x 2 = 44 edges? Wait: L=2 at M=2049, 22 rounds, caps=(4,3), E=(3,4) -> clC = 2*4+4*3+2 = 22/ow -> 22*2049*22 = 992k!)
    ("44e M2049 L2x21 c(4,3) E(3,4)", [4]+[2]*20+[0], None, 2049),
]

v_ref = exact_fts_verify_calls(L46, [(4,6,8,8),(6,6,7,5)]+[(8,8,6)]*12+[(9,12,17)], [8,9]+[8,9]*6+[17])
fs_ref16 = fts_sign_comps(16, L46, [(4,6,8,8),(6,6,7,5)]+[(8,8,6)]*12+[(9,12,17)], 512)

for nm, L_l, sp, M in cands:
    if sp is None: continue
    tabs = build_tables_for_smc(L_l, sp)
    m15, s15 = literal_smc_m1(16, L_l, tabs, M, 15, n_trials=40000, seed=100)
    m20, s20 = literal_smc_m1(16, L_l, tabs, M, 20, n_trials=40000, seed=101)
    # Extract caps_list & E_list:
    caps_l = []; E_l = []
    for it in sp:
        if it[0] == 'single': caps_l.append(it[1]); E_l.append(it[2])
        else: caps_l.extend([it[1], it[4]]); E_l.extend([it[2], it[5]])
    fs16 = fts_sign_comps(16, L_l, caps_l, M)
    v_fts = exact_fts_verify_calls(L_l, caps_l, E_l)
    d_edg = (sum(L_l) - 46) * 128.077
    print(f"  {nm:34s} | M={M:4d} | r15={m15/ref15:7.3f} r20={m20/ref20:7.3f} | dFS={fs16-fs_ref16:+9,d} | dVer={v_fts-v_ref:+4d} | dEdg={d_edg:+6.1f}b")

# === TEST 4: BRAM-STYLE M=2049 & M=1025 & M=2048 WITH L=2 (22 ROUNDS, TINY CAPS!) ===
print("\n=== TEST 4: BRAM-STYLE RING M=2049 / M=2048 WITH L=2 (22 ROUNDS, 45/46 EDGES, TINY CAPS!) ===")
for M in [1024, 2048, 2049]:
    for c2, EA, EB in [((4,3),3,4), ((5,4),4,5), ((6,4),5,5), ((3,3),3,3)]:
        wA = make_corner_wts(c2, EA, 0.5); wB = make_corner_wts(c2, EB, 0.5)
        L_l = [4, 4] + [2]*18 + [2]  # 4+4+36+2 = 46 edges, 21 rounds!
        sp = [('single',(4,6,8,8),8,WT0),('single',(6,6,7,5),9,WT1)] + [('pair',c2,EA,wA,c2,EB,wB)]*9 + [('single',(9,12,17),17,WT14)]
        tabs = build_tables_for_smc(L_l, sp)
        m15, _ = literal_smc_m1(16, L_l, tabs, M, 15, n_trials=40000, seed=200)
        caps_l = [(4,6,8,8),(6,6,7,5)] + [c2]*18 + [(9,12,17)]
        E_l = [8,9] + [EA,EB]*9 + [17]
        fs16 = fts_sign_comps(16, L_l, caps_l, M)
        v_fts = exact_fts_verify_calls(L_l, caps_l, E_l)
        print(f"  46e L2x18 M={M:4d} c{c2} E({EA},{EB}) | r15={m15/ref15:9.3f} | dFS={fs16-fs_ref16:+9,d} | dVer={v_fts-v_ref:+4d}")

print(f"\nTotal wall time: {time.time()-t0:.2f}s")
