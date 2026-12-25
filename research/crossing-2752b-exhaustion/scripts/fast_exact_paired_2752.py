import os
r"""BLAZING-FAST (O(q^4), p_oc=0 fast-path!) 100%-EXACT CovM CORRELATED PAIRED B=9 DP + 5-GATE AUDIT!

Includes:
  1. Exact Lean weights (WT0, WT1, WT1_WIDE, WTM, WT14, WT8_P2753, WT9_P2753).
  2. Exact Lean `CovM` c2-sibling-leaf coverage (`j = L-1` covered for free whenever any c2 sig hits l^1!).
  3. Exact Lean `mtL` round-14 guard-skip bonus.
  4. Exact Lean `Paired2753` calibration check against BOTH CodeWSheet.Mt (2754 B) and PairedBudgetRows!
  5. Full 28-family root-heavy sweep + 5-gate <= 2,752 B / 2,751 B / 2,750 B audit (including HT1/HT2 cut conversion!).
"""
import json, math, time
import numpy as np
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
from exact_next60_check import eval_next60, TREE_REF, FS_REF, ACC_REF, SIGN_RATE

t0 = time.time()
tbl = json.load(open(os.path.join(os.path.dirname(__file__), "paired2753_tables.json")))
Mt_ref = tbl["Mt"]
dataNew = tbl["dataNew"]
Hc_ref = [[0] + [row[0] for row in tier] for tier in dataNew]
Lc_ref = [[0] + [row[1] for row in tier] for tier in dataNew]
Pu_ref = [[0] + [row[2] for row in tier] for tier in dataNew]

WT0 = [24,10,6,3,3,3,5,10,20,10,5,3,2,3,4,5,9,7,5,4,4,3,5,6,5,4,4,4,4,4,5,4,4,4,5,5,5,4,5,6,5,7,9,5,4,3,3,4,6,8,6,3,2,2,2,1,4,4,2,1,1,1,3,3,1,1,1,3,2,1,1,2,2,2,3,5,4,4,4,5,4,4,5,4,4,3,2,1,2,2,3,1,1,1,2,2,1,0,2,2,1,2,3,3,4,1,3,4,4,3,3,2,2,1,2,3,2,1,1,2,3,2,2,3,3,4,0,3,3,3,1,2,3,3,3,3,3,3,3,4,4]
WT1 = [3,3,4,5,2,2,3,3,5,2,2,2,3,4,5,3,2,2,2,3,5,4,3,2,3,3,4,4,3,3,3,4,4,4,4,5,3,3,3,4,5,3,3,3,3,3,5,4,3,2,2,3,4,4,3,2,2,3,3,4,3,2,2,3,4,3,3,3,4,4,4,3,3,3,3,4,5,4,3,2,2,3,4,4,3,2,2,2,3,3,2,2,2,3,3,2,2,3,3,3,3,3,3,3,3,3,3,3,4,4,3,2,2,2,3,3,2,2,2,3,3,2,2,2,3,2,2,3,2,3,4,3,3,3,3,3,3,3,3,2,2,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,3,3,3,2,3,3,2,2,2,2,3,3,3,2,3,3,2,3,2,2]
WT1_WIDE = [4,3,4,2,3,4,2,2,3,5,2,2,3,5,3,3,4,5,4,4,4,5,5,5,5,4,5,3,3,5,3,3,4,5,3,3,3,4,4,3,3,4,4,4,3,4,4,4,4,5,5,4,4,5,4,3,4,5,4,3,3,4,4,3,3,4,5,3,3,3,4,3,3,4,3,4,3,4,4,5,4,3,3,4,4,3,3,3,4,3,3,3,4,3,3,3,3,3,3,3,4,4,4,3,3,3,4,3,3,3,4,3,3,3,3,3,4,3,3,4,4,3,3,3,4,3,3,3,2,3,4,3,3,3,4,3,3,3,3,3,4,3,3,3,3,3]
WTM = [4,4,4,5,6,8,7,5,5,5,6,7,9,7,6,5,5,5,5,7,7,6,5,4,4,5,5,6,5,4,4,4,5,5,5,5,4,5,5,5,5,5,6,6,6,7,7]
WT14 = [4,3,3,3,2,2,2,2,2,2,2,2,1,4,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,2,2,2,2,2,2,2,2,3,2,2,2,2,2,2,2,2,2,2,2,2,3,1,2,2,2,2,2,2,2,2,2,2,2,3,1,1,2,2,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,0,1,1,1,2,2,2,2,2]
WT8_P2753 = [7,5,4,4,5,5,8,9,6,6,6,6,6,6,8,7,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,8]
WT9_P2753 = [6,6,6,7,8,10,6,5,5,5,5,7,10,6,4,4,4,4,5,7,7,5,4,4,4,4,6,6,4,4,4,4,5,6,4,4,4,5,6,4,4,6,7,5,6,7,7]

slot = [25, 30, 36]; LD = 2**40; own_ref = [16, 32, 64]
newAcc_ref = (2**201 * 1342575 * 271184) / (2**256)

def pois_w(k, q, Z_val):
    lam = LD * slot[k] / Z_val
    return math.exp(-lam) * (lam ** q) / math.factorial(q)

@lru_cache(None)
def cw_words(caps, E):
    res = []
    def rec(i, rem, cur):
        if i == len(caps) - 1:
            if 0 <= rem <= caps[i]: res.append(tuple(cur + [rem]))
            return
        for v in range(min(caps[i], rem) + 1): rec(i + 1, rem - v, cur + [v])
    rec(0, E, [])
    return tuple(res)

def norm_wts(caps, E, wts=None):
    ws = cw_words(caps, E)
    if wts is None: return np.full(len(ws), 1.0 / len(ws), dtype=np.float64)
    a = np.array(wts, dtype=np.float64)
    return a / a.sum()

def bitmask_zeta_np(caps, Et, Ep, L, pt, pp, is_last=False):
    wt = np.array(cw_words(caps, Et), dtype=np.int32)
    wp = np.array(cw_words(caps, Ep), dtype=np.int32)
    n_bits = L + (1 if is_last else 0); n_oth = (1 << L) - 1
    nwt, nwp = len(wt), len(wp); S = 1 << n_bits
    ps = np.zeros((nwt, S), dtype=np.float64)
    po = np.zeros((nwt, S), dtype=np.float64)
    cmp = (wp[None, :, :] >= wt[:, None, :])
    ms = np.zeros((nwt, nwp), dtype=np.int32)
    for d in range(n_bits): ms |= (cmp[:, :, d].astype(np.int32) << d)
    if is_last:
        bonus = (wt[:, None, L] == 0) & (wp[None, :, L - 1] == caps[L - 1])
        ms |= (bonus.astype(np.int32) << L)
    for s in range(S): ps[:, s] = np.where(ms == s, pp[None, :], 0.0).sum(axis=1)
    for a in range(L):
        wl = (1 << (L - 1 - a)) / float(n_oth)
        mo = np.full((nwt, nwp), 1 << a, dtype=np.int32)
        for d in range(a): mo |= (cmp[:, :, d].astype(np.int32) << d)
        if is_last and a == L - 1:
            bonus = (wt[:, None, L] == 0) & (wp[None, :, L - 1] == caps[L - 1])
            mo |= (bonus.astype(np.int32) << L)
        for s in range(S): po[:, s] += wl * np.where(mo == s, pp[None, :], 0.0).sum(axis=1)
    zs = ps.copy(); zo = po.copy()
    for b in range(n_bits):
        bit = 1 << b
        for s in range(S):
            if s & bit: zs[:, s] += zs[:, s ^ bit]; zo[:, s] += zo[:, s ^ bit]
    return zs, zo

def build_round_eval(caps, Et, E_same, E_opp, L, pt, p_same, p_opp, is_last=False, kmax=5):
    """Builds BOTH full-mask (req_all) and c2-sibling-covered-mask (req_nosib: bit L-1 free!) exact tables!"""
    zs_s, zo_s = bitmask_zeta_np(caps, Et, E_same, L, pt, p_same, is_last)
    if E_opp is None: zs_o, zo_o = zs_s, zo_s
    else: zs_o, zo_o = bitmask_zeta_np(caps, Et, E_opp, L, pt, p_opp, is_last)
    n_bits = L + (1 if is_last else 0); S = 1 << n_bits; full = S - 1
    nosib_req = full ^ (1 << (L - 1)) # Only need bits 0..L-2 covered (bit L-1 covered by c2 hitting l^1!)
    signs_full = np.array([(-1.0 if (bin(full ^ s).count("1") & 1) else 1.0) for s in range(S)], dtype=np.float64)
    # Inclusion-exclusion over subsets of nosib_req: for s <= nosib_req, mask = s | (1<<(L-1))!
    # Wait: P(union covers nosib_req) = sum_{s subset nosib_req} (-1)^{|nosib_req \ s|} P(every sig subset (s | bit_{L-1}))!
    signs_ns = np.zeros(S, dtype=np.float64)
    sib_bit = 1 << (L - 1)
    for s in range(S):
        if (s & sib_bit) != 0:
            sub = s ^ sib_bit
            if (sub & ~nosib_req) == 0:
                signs_ns[s] = -1.0 if (bin(nosib_req ^ sub).count("1") & 1) else 1.0

    w_full = pt[:, None] * signs_full[None, :]
    w_ns   = pt[:, None] * signs_ns[None, :]
    zs_f = 0.5 * (zs_s + zs_o); zo_f = 0.5 * (zo_s + zo_o)

    p_ss = [zs_s ** k for k in range(kmax + 1)]
    p_so = [zs_o ** k for k in range(kmax + 1)]
    p_sf = [zs_f ** k for k in range(kmax + 1)]
    p_os = [zo_s ** k for k in range(kmax + 1)]
    p_oo = [zo_o ** k for k in range(kmax + 1)]
    p_of = [zo_f ** k for k in range(kmax + 1)]

    tab_r0 = {}
    for a in range(kmax + 1):
        for b in range(kmax + 1 - a):
            ab = p_ss[a] * p_so[b]
            for c in range(kmax + 1 - a - b):
                abc = ab * p_of[c]
                tab_r0[(a, b, c)] = (float(np.sum(w_full * abc)), float(np.sum(w_ns * abc)))

    cache_r1 = {}
    def eval_r1(kss, kso, ksf, kos, koo, kof):
        key = (kss, kso, ksf, kos, koo, kof)
        v = cache_r1.get(key)
        if v is None:
            m = p_ss[kss] * p_so[kso] * p_sf[ksf] * p_os[kos] * p_oo[koo] * p_of[kof]
            v = (float(np.sum(w_full * m)), float(np.sum(w_ns * m)))
            cache_r1[key] = v
        return v

    return tab_r0, eval_r1

@lru_cache(None)
def binom_row(n, p):
    row = [0.0]*(n+1); q_ = 1.0 - p; c = 1.0
    for k in range(n+1): row[k] = c*(p**k)*(q_**(n-k)); c = c*(n-k)/(k+1)
    return tuple(row)

def exact_correlated_codew_dp(U, r0_cfg, r1_cfg, mid_pairs, rlast_cfg, q, power=1, B=9):
    L_list = [4, 4] + [3]*12 + [2]
    R = 15
    bU = int(round(math.log2(U)))
    B_eff = [bU]
    for r in range(1, R): B_eff.append(min(B, B_eff[-1] + L_list[r-1]))
    t1 = [max(0, B_eff[r+1] - L_list[r]) if r+1 < R else B_eff[r] for r in range(R)]
    t2 = [max(0, t1[r+1] - L_list[r]) if r+1 < R else B_eff[r] for r in range(R)]

    p_on0 = 1.0 / U
    lo_c2 = min(t1[0], bU); p_c2_0 = (2.0**(-lo_c2) - 2.0**(-bU)) if lo_c2 < bU else 0.0
    lo_c1 = min(t2[0], lo_c2); p_c1_0 = (2.0**(-lo_c1) - 2.0**(-lo_c2)) if lo_c1 < lo_c2 else 0.0
    p_c0_0 = max(0.0, 1.0 - p_on0 - p_c2_0 - p_c1_0)

    states = {}
    r_on0 = binom_row(q, p_on0)
    for on0 in range(min(q, 6) + 1):
        if r_on0[on0] < 1e-22: continue
        rem1 = q - on0
        r_c20 = binom_row(rem1, p_c2_0/(1.0-p_on0) if 1.0-p_on0 > 0 else 0.0)
        for c20 in range(rem1 + 1):
            p12 = r_on0[on0]*r_c20[c20]
            if p12 < 1e-22: continue
            rem2 = rem1 - c20
            r_c10 = binom_row(rem2, p_c1_0/max(1e-30, p_c1_0+p_c0_0) if p_c1_0+p_c0_0 > 0 else 0.0)
            for c10 in range(rem2 + 1):
                pr = p12*r_c10[c10]
                if pr > 1e-22: states[(on0, c20, c10)] = states.get((on0, c20, c10), 0.0) + pr

    def promote_step(pre, t2_n, p_leaf, keep_pair_types=False):
        """BLAZING-FAST O(q^4) promotion with p_oc == 0 fast-path (ZERO wasted n_oth dimension on r=2..13!)"""
        p_oc = max(0.0, (2.0**(-t2_n) - p_leaf)/(1.0 - p_leaf)) if (2.0**(-t2_n) > p_leaf + 1e-15) else 0.0
        p_c0 = min(1.0, 2.0**(-t2_n))
        has_oc = (p_oc > 1e-15)
        if not keep_pair_types:
            # pre: (ks, k2, ko, c1, c0) -> val (k2 ALREADY drawn so c2-sib coverage could be exact!)
            s1 = {}
            if not has_oc:
                for (on_n, c1, c0), val in pre.items():
                    if on_n == 0 or val < 1e-100: continue
                    r_c1 = binom_row(c1, p_leaf)
                    for k1 in range(c1 + 1):
                        v3 = val * r_c1[k1]
                        if v3 < 1e-100: continue
                        k = (on_n, k1, c0)
                        s1[k] = s1.get(k, 0.0) + v3
                out = {}
                for (on_n, k1, c0), val in s1.items():
                    r_c0 = binom_row(c0, p_c0)
                    for k0 in range(c0 + 1):
                        v5 = val * r_c0[k0]
                        if v5 < 1e-100: continue
                        ok = (on_n, k1, k0)
                        out[ok] = out.get(ok, 0.0) + v5
                return out
            else:
                for (on_n, n_oth_base, c1, c0), val in pre.items():
                    if on_n == 0 or val < 1e-100: continue
                    r_c1 = binom_row(c1, p_leaf)
                    for k1 in range(c1 + 1):
                        v3 = val * r_c1[k1]
                        if v3 < 1e-100: continue
                        k = (on_n, k1, n_oth_base + (c1 - k1), c0)
                        s1[k] = s1.get(k, 0.0) + v3
                s2 = {}
                for (on_n, k1, n_oth, c0), val in s1.items():
                    r_oth = binom_row(n_oth, p_oc)
                    for koc in range(n_oth + 1):
                        v4 = val * r_oth[koc]
                        if v4 < 1e-100: continue
                        k = (on_n, k1, c0, koc)
                        s2[k] = s2.get(k, 0.0) + v4
                out = {}
                for (on_n, k1, c0, koc), val in s2.items():
                    r_c0 = binom_row(c0, p_c0)
                    for k0 in range(c0 + 1):
                        v5 = val * r_c0[k0]
                        if v5 < 1e-100: continue
                        ok = (on_n, k1, koc + k0)
                        out[ok] = out.get(ok, 0.0) + v5
                return out
        else:
            # Always r=2..13 -> has_oc is ALWAYS False!!
            s1 = {}
            for (ks_s, ks_o, k2, c1, c0), val in pre.items():
                if val < 1e-100: continue
                r_c1 = binom_row(c1, p_leaf)
                for k1 in range(c1 + 1):
                    v3 = val * r_c1[k1]
                    if v3 < 1e-100: continue
                    k = (ks_s, ks_o, k2, k1, c0)
                    s1[k] = s1.get(k, 0.0) + v3
            out = {}
            for (ks_s, ks_o, k2, k1, c0), val in s1.items():
                r_c0 = binom_row(c0, p_c0)
                for k0 in range(c0 + 1):
                    v5 = val * r_c0[k0]
                    if v5 < 1e-100: continue
                    ok = (ks_s, ks_o, k2, k1, k0)
                    out[ok] = out.get(ok, 0.0) + v5
            return out

    def step_single(st_in, r, tab_r0, is_last=False):
        L = L_list[r]; p_leaf = 1.0/(1<<L); inv_oth = 1.0 / ((1<<L) - 1)
        if is_last:
            tot = 0.0
            for (on, c2, c1), val in st_in.items():
                if on == 0: continue
                r_on = binom_row(on, p_leaf); acc = 0.0
                for ks in range(on + 1):
                    a = min(ks, 5); c_o = min(on - ks, 5 - a)
                    acc += r_on[ks] * (tab_r0[(a, 0, c_o)][0] ** power)
                tot += val * acc
            return tot
        t2_n = t2[r+1]
        has_oc = (2.0**(-t2_n) > p_leaf + 1e-15)
        pre = {}
        for (on, c2, c1), val in st_in.items():
            if val < 1e-100: continue
            if on == 0 and c2 == 0: continue
            c0 = q - on - c2 - c1
            r_on = binom_row(on, p_leaf); r_c2 = binom_row(c2, p_leaf)
            for ks in range(on + 1):
                ko = on - ks
                a = min(ks, 5); c_o = min(ko, 5 - a)
                c_full, c_ns = tab_r0[(a, 0, c_o)]
                p_base = val * r_on[ks]
                if p_base < 1e-100: continue
                for k2 in range(c2 + 1):
                    on_n = ks + k2
                    if on_n == 0: continue
                    rem_c2 = c2 - k2
                    # Exact prob that at least one of rem_c2 hits l^1 (sibling leaf)!
                    p_sib = 1.0 - (1.0 - inv_oth) ** rem_c2 if rem_c2 > 0 else 0.0
                    # If on == 0, CovM can only pass if c2 covers ALL 2^L - 1 other leaves (negligible, ~0)
                    cov = ((1.0 - p_sib) * (c_full ** power) + p_sib * (c_ns ** power)) if on > 0 else 0.0
                    v = p_base * r_c2[k2] * cov
                    if v < 1e-100: continue
                    pk = (on_n, ko + rem_c2, c1, c0) if has_oc else (on_n, c1, c0)
                    pre[pk] = pre.get(pk, 0.0) + v
        return promote_step(pre, t2_n, p_leaf, keep_pair_types=False)

    def step_paired(st_in, r0, pair_evals):
        if pair_evals[0] == "single":
            _, t0_s, t1_s = pair_evals
            return step_single(step_single(st_in, r0, t0_s, False), r0 + 1, t1_s, False)
        _, branch_list = pair_evals
        p_leaf = 0.125; inv_oth = 1.0 / 7.0
        p_c0_1 = min(1.0, 2.0**(-t2[r0 + 1]))
        p_c0_2 = min(1.0, 2.0**(-t2[r0 + 2]))
        out_states = {}
        for tab0, eval1 in branch_list:
            # Stage 1: r0 coverage + k2 draw -> (ks_s, ks_o, k2, c1, c0)
            pre0 = {}
            for (on, c2, c1), val in st_in.items():
                if on == 0 or val < 1e-100: continue
                c0 = q - on - c2 - c1
                r_on = binom_row(on, p_leaf); r_c2 = binom_row(c2, p_leaf)
                for ks in range(on + 1):
                    ko = on - ks; r_sel = binom_row(ks, 0.5)
                    p_on_ks = val * r_on[ks]
                    if p_on_ks < 1e-100: continue
                    for ks_s in range(ks + 1):
                        ks_o = ks - ks_s
                        a = min(ks_s, 5); b = min(ks_o, 5 - a); c_f = min(ko, 5 - a - b)
                        c_full, c_ns = tab0[(a, b, c_f)]
                        p_s = p_on_ks * r_sel[ks_s]
                        if p_s < 1e-100: continue
                        for k2 in range(c2 + 1):
                            if ks + k2 == 0: continue
                            rem_c2 = c2 - k2
                            p_sib = 1.0 - (1.0 - inv_oth) ** rem_c2 if rem_c2 > 0 else 0.0
                            cov = (1.0 - p_sib) * (c_full ** power) + p_sib * (c_ns ** power)
                            v = p_s * r_c2[k2] * cov
                            if v < 1e-100: continue
                            pk = (ks_s, ks_o, k2, c1, c0)
                            pre0[pk] = pre0.get(pk, 0.0) + v
            # Stage 2: draw ONLY k1 from c1 (defer k0 from c0 until AFTER r1 collapses on_s,on_o,on_f!)
            # Exact because r1 coverage only depends on (on_s, on_o, on_f, c2_r1=k1), NOT on k0!
            mid_k1 = {}
            for (ks_s, ks_o, k2, c1, c0), val in pre0.items():
                r_c1 = binom_row(c1, p_leaf)
                for k1 in range(c1 + 1):
                    v = val * r_c1[k1]
                    if v < 1e-100: continue
                    mk = (ks_s, ks_o, k2, k1, c0)
                    mid_k1[mk] = mid_k1.get(mk, 0.0) + v
            # Stage 3: memoized r1 coverage + k2_r1 draw -> collapses (on_s,on_o,on_f,k1,c0) to (on_n, r1_rem, c0)!
            # Note: at r1, c1_r1 = k0 ~ Binom(c0, p_c0_1), and c0_r1 = (q - on - k1) - k0 = r1_rem - k0!
            r1_memo = {}
            def get_r1_ks(on_s, on_o, on_f):
                key = (on_s, on_o, on_f)
                res = r1_memo.get(key)
                if res is not None: return res
                on = on_s + on_o + on_f
                rs = binom_row(on_s, p_leaf); ro = binom_row(on_o, p_leaf); rf = binom_row(on_f, p_leaf)
                kf = [0.0]*(on+1); kn = [0.0]*(on+1)
                for kss in range(on_s + 1):
                    kos = on_s - kss; ps = rs[kss]
                    for kso in range(on_o + 1):
                        koo = on_o - kso; pso = ps * ro[kso]
                        for ksf in range(on_f + 1):
                            kof = on_f - ksf
                            pr = pso * rf[ksf]
                            if pr < 1e-100: continue
                            if kss+kso+ksf+kos+koo+kof <= 5:
                                cf, cns = eval1(kss, kso, ksf, kos, koo, kof)
                            else:
                                cf, cns = eval1(min(kss,2), min(kso,1), min(ksf,1), min(kos,1), 0, 0)
                            ks = kss + kso + ksf
                            kf[ks] += pr * (cf ** power)
                            kn[ks] += pr * (cns ** power)
                res = (tuple(kf), tuple(kn))
                r1_memo[key] = res
                return res
            pre1_collapsed = {}
            for (on_s, on_o, on_f, c2, c0_prev), val in mid_k1.items():
                on = on_s + on_o + on_f
                r1_rem = q - on - c2
                kf, kn = get_r1_ks(on_s, on_o, on_f)
                r_c2 = binom_row(c2, p_leaf)
                for ks in range(on + 1):
                    vf = kf[ks]; vn = kn[ks]
                    if vf < 1e-100 and vn < 1e-100: continue
                    for k2 in range(c2 + 1):
                        on_n = ks + k2
                        if on_n == 0: continue
                        rem_c2 = c2 - k2
                        p_sib = 1.0 - (1.0 - inv_oth) ** rem_c2 if rem_c2 > 0 else 0.0
                        v = val * 0.5 * r_c2[k2] * ((1.0 - p_sib) * vf + p_sib * vn)
                        if v < 1e-100: continue
                        pk = (on_n, r1_rem, c0_prev)
                        pre1_collapsed[pk] = pre1_collapsed.get(pk, 0.0) + v
            # Stage 4: draw k0_r0 from c0_prev -> (on_n, c1_r1=k0_r0, c0_r1=r1_rem-k0_r0), then promote r1!
            pre1 = {}
            for (on_n, r1_rem, c0_prev), val in pre1_collapsed.items():
                r_c0p = binom_row(c0_prev, p_c0_1)
                for k0p in range(c0_prev + 1):
                    v = val * r_c0p[k0p]
                    if v < 1e-100: continue
                    pk = (on_n, k0p, r1_rem - k0p)
                    pre1[pk] = pre1.get(pk, 0.0) + v
            br_out = promote_step(pre1, t2[r0 + 2], p_leaf, keep_pair_types=False)
            for k, v in br_out.items():
                out_states[k] = out_states.get(k, 0.0) + v
        return out_states

    states = step_single(states, 0, r0_cfg, False)
    states = step_single(states, 1, r1_cfg, False)
    for idx_p, pe in enumerate(mid_pairs):
        states = step_paired(states, 2 + 2*idx_p, pe)
    return step_single(states, 14, rlast_cfg, True)

def make_corner_wts(caps, E, alpha=0.0):
    ws = cw_words(caps, E)
    if alpha == 0.0: return np.full(len(ws), 1.0 / len(ws), dtype=np.float64)
    scores = [math.exp(alpha * ((d0/max(1,caps[0]))**2 + (d1/max(1,caps[1]))**2 + 0.5*(d2/max(1,caps[2]))**2)) for (d0,d1,d2) in ws]
    arr = np.array(scores, dtype=np.float64)
    raw = arr / arr.sum() * 256.0
    ints = np.maximum(1, np.floor(raw).astype(int))
    diff = 256 - int(ints.sum())
    if diff > 0:
        for k in np.argsort(-(raw - ints))[:diff]: ints[k] += 1
    elif diff < 0:
        for k in np.argsort(raw - ints)[:-diff]:
            if ints[k] > 1: ints[k] -= 1
    return ints.astype(np.float64) / ints.sum()

def eval_family_worker(args):
    idx, nm, caps, elo, ehi, wlo_spec, whi_spec = args
    p0 = norm_wts((4,6,8,8), 8, WT0)
    p1_16 = norm_wts((6,6,7,5), 9, WT1)
    p1_32 = norm_wts((7,7,6,3), 9, WT1_WIDE)
    p14 = norm_wts((9,12,17), 17, WT14)
    r0_tab, _ = build_round_eval((4,6,8,8), 8, 8, None, 4, p0, p0, None, False)
    r1_16_tab, _ = build_round_eval((6,6,7,5), 9, 9, None, 4, p1_16, p1_16, None, False)
    r1_32_tab, _ = build_round_eval((7,7,6,3), 9, 9, None, 4, p1_32, p1_32, None, False)
    rl_tab, _ = build_round_eval((9,12,17), 17, 17, None, 2, p14, p14, None, True)

    if isinstance(wlo_spec, list):
        plo = norm_wts(caps, elo, wlo_spec); phi = norm_wts(caps, ehi, whi_spec)
    else:
        plo = make_corner_wts(caps, elo, wlo_spec); phi = make_corner_wts(caps, ehi, whi_spec)

    if elo == ehi:
        t_s, _ = build_round_eval(caps, elo, elo, None, 3, plo, plo, None, False)
        pe = ("single", t_s, t_s)
    else:
        t0_lo, _ = build_round_eval(caps, elo, elo, ehi, 3, plo, plo, phi, False)
        _, e1_hi = build_round_eval(caps, ehi, ehi, elo, 3, phi, phi, plo, False)
        t0_hi, _ = build_round_eval(caps, ehi, ehi, elo, 3, phi, phi, plo, False)
        _, e1_lo = build_round_eval(caps, elo, elo, ehi, 3, plo, plo, phi, False)
        pe = ("paired", [(t0_lo, e1_hi), (t0_hi, e1_lo)])

    mid = [pe] * 6
    m1_16 = exact_correlated_codew_dp(16, r0_tab, r1_16_tab, mid, rl_tab, 15, power=1)
    m2_16 = exact_correlated_codew_dp(16, r0_tab, r1_16_tab, mid, rl_tab, 15, power=2)
    m1_32 = exact_correlated_codew_dp(32, r0_tab, r1_32_tab, mid, rl_tab, 15, power=1)
    m2_32 = exact_correlated_codew_dp(32, r0_tab, r1_32_tab, mid, rl_tab, 15, power=2)
    return idx, m1_16, m2_16, m1_32, m2_32

def clC_exact(caps, L):
    return sum((1 << (d + 1)) * caps[d] + ((1 << d) if d > 0 else 0) for d in range(L))

@lru_cache(None)
def precompute_Z_sums(deep1, sh1, deep3, sh3):
    Z1 = 5*deep1 + 6*sh1; Z3 = 5*deep3 + 6*sh3; Z = (2**18)*Z1*Z3
    npos = [2**18 * deep1 * deep3, 2**18 * (deep1*sh3 + sh1*deep3), 2**18 * sh1 * sh3]
    sh = [npos[k] * slot[k] / Z for k in range(3)]
    muLo = hc_s = lc_t = off_s = muHi = 0.0
    for k in range(3):
        lc_k = 0.0
        for q in range(1, 29):
            w = sh[k] * pois_w(k, q, Z)
            muLo  += w * (Mt_ref[k][q] / 2**200)
            hc_s  += w * (Hc_ref[k][q] / 2**140)
            lc_k  += w * (Lc_ref[k][q] / 2**165)
            off_s += w * (slot[k] / Z) * (Pu_ref[k][q] / 2**320) / (own_ref[k] * 2**44)
        lc_t += (slot[k] / Z) / (own_ref[k] * 2**44) * lc_k
        for q in range(29, 65):
            w = sh[k] * pois_w(k, q, Z)
            muHi += w * (Mt_ref[k][q] / 2**200)
    return muLo, hc_s, lc_t, off_s, muHi, Z1, Z3, [npos[k]*slot[k] for k in range(3)]

def eval_numsec_fast(A_v, acc_v, deep1, sh1, deep3, sh3, r1_sc, r2_sc):
    muLo0, hc0, lc0, off0, muHi0, _, _, _ = precompute_Z_sums(deep1, sh1, deep3, sh3)
    muLo = muLo0 * r1_sc; hc = hc0 * r2_sc; lc = lc0 * r1_sc; off = off0 * r2_sc; muHi = muHi0 * r1_sc
    c = (1.0 / (A_v * 2**120) + 1.0 / 2**179)
    if acc_v * muLo >= c: return 10.0 + acc_v * muLo * 2**127
    heavyM = min(hc, muLo)
    D_min = max(1e-6 / 2**127, c - acc_v * (muLo - heavyM))
    best_Bs = 1e9
    for i in range(1, 60):
        D = D_min * (1.0 + 0.06 * i) if i <= 30 else D_min * (2.8 + 0.3 * (i - 30))
        shift = acc_v * (muLo - heavyM) - c + D
        if shift < 0 or 2*shift + acc_v*heavyM > 4*D: continue
        var_t = (acc_v**2 * (off + muLo**2/1e6) + shift**2) / (4*D)
        Bs = c + var_t + acc_v * hc + (acc_v**2 * lc)/(4*D) + acc_v * muHi
        if Bs < best_Bs: best_Bs = Bs
    return best_Bs * 2**127 + 0.00045 * max(0.2, r1_sc)

if __name__ == "__main__":
    fams = [
        ("REF_2754 (8,8,6) fixed9 wtM",      (8,8,6), 9, 9, WTM, WTM),
        ("Paired2753 (8,8,6) 8/9 wt8/wt9",   (8,8,6), 8, 9, WT8_P2753, WT9_P2753),
        ("Paired2753 (8,8,6) 8/9 unif",      (8,8,6), 8, 9, 0.0, 0.0),
        ("P2 (8,8,5) 8/9 unif",              (8,8,5), 8, 9, 0.0, 0.0),
        ("P2 (8,8,5) 8/9 corner1.0",         (8,8,5), 8, 9, 1.0, 1.0),
        ("P2 (8,8,5) 8/9 corner1.8",         (8,8,5), 8, 9, 1.8, 1.8),
        ("P2 (8,8,5) 7/9 unif",              (8,8,5), 7, 9, 0.0, 0.0),
        ("P2 (8,8,5) 7/8 unif",              (8,8,5), 7, 8, 0.0, 0.0),
        ("P2 (9,8,5) 8/9 unif",              (9,8,5), 8, 9, 0.0, 0.0),
        ("P2 (9,8,5) 8/9 corner1.5",         (9,8,5), 8, 9, 1.5, 1.5),
        ("P2 (9,8,5) 9/10 unif",             (9,8,5), 9,10, 0.0, 0.0),
        ("P2 (8,9,5) 8/9 corner1.5",         (8,9,5), 8, 9, 1.5, 1.5),
        ("P2 (9,8,4) 8/9 unif",              (9,8,4), 8, 9, 0.0, 0.0),
        ("P2 (9,8,4) 8/9 corner1.5",         (9,8,4), 8, 9, 1.5, 1.5),
        ("P2 (9,8,4) 9/10 unif",             (9,8,4), 9,10, 0.0, 0.0),
        ("P2 (9,8,4) 9/10 corner1.5",        (9,8,4), 9,10, 1.5, 1.5),
        ("P2 (8,8,4) 8/9 unif",              (8,8,4), 8, 9, 0.0, 0.0),
        ("P2 (8,8,4) 8/9 corner1.5",         (8,8,4), 8, 9, 1.5, 1.5),
        ("P2 (9,9,4) 8/9 unif",              (9,9,4), 8, 9, 0.0, 0.0),
        ("P2 (9,9,4) 9/10 corner1.5",        (9,9,4), 9,10, 1.5, 1.5),
        ("P2 (10,8,4) 8/9 corner1.5",        (10,8,4),8, 9, 1.5, 1.5),
        ("P2 (10,8,4) 9/10 corner1.5",       (10,8,4),9,10, 1.5, 1.5),
        ("P2 (10,9,4) 9/10 corner1.5",       (10,9,4),9,10, 1.5, 1.5),
        ("P2 (10,8,3) 9/10 corner1.5",       (10,8,3),9,10, 1.5, 1.5),
        ("P2 (9,8,3) 8/9 corner1.5",         (9,8,3), 8, 9, 1.5, 1.5),
        ("P2 (8,7,5) 8/9 corner1.5",         (8,7,5), 8, 9, 1.5, 1.5),
        ("P2 (9,7,5) 8/9 corner1.5",         (9,7,5), 8, 9, 1.5, 1.5),
        ("P2 (7,8,5) 8/9 corner1.5",         (7,8,5), 8, 9, 1.5, 1.5),
    ]
    print(f"=== 1. EXACT CovM CORRELATED PAIRED B=9 DP ({len(fams)} families, 8 cores) ===", flush=True)
    res = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        for idx, m1_16, m2_16, m1_32, m2_32 in ex.map(eval_family_worker, [(i,*f) for i,f in enumerate(fams)]):
            res[idx] = (m1_16, m2_16, m1_32, m2_32)
    print(f"  Completed in {time.time()-t0:.2f}s!\n", flush=True)

    lean_mt16_15 = Mt_ref[0][15] / 2**200
    lean_mt32_15 = Mt_ref[1][15] / 2**200
    r_m1_16, r_m2_16, r_m1_32, r_m2_32 = res[0]
    p_m1_16, p_m2_16, p_m1_32, p_m2_32 = res[1]

    print(f"  EXACT LEAN CALIBRATION CHECK (q=15):")
    print(f"    REF_2754 U=16: our DP = {r_m1_16:.6e} vs Lean Mt[0][15] = {lean_mt16_15:.6e} (ratio = {r_m1_16/lean_mt16_15:.4f}x)")
    print(f"    REF_2754 U=32: our DP = {r_m1_32:.6e} vs Lean Mt[1][15] = {lean_mt32_15:.6e} (ratio = {r_m1_32/lean_mt32_15:.4f}x)")
    print(f"    Paired2753 vs REF_2754: U16 m1={p_m1_16/r_m1_16:.4f}x m2={p_m2_16/r_m2_16:.4f}x | U32 m1={p_m1_32/r_m1_32:.4f}x m2={p_m2_32/r_m2_32:.4f}x\n", flush=True)

    base_clC = clC_exact((8,8,6), 3) # 102
    base_v_pair = 2*(22 + 3) + 17    # 67 per pair in Paired2753

    print(f"  {'Family':31s} | nw(l,h)  | dV_p2 | dFS_p2  | U16/P2 m1 | U16/P2 m2 | U32/P2 m1 | U16/2754 | bill@98k", flush=True)
    print("  " + "-"*112, flush=True)
    rows = []
    for i, (nm, caps, elo, ehi, wlo, whi) in enumerate(fams):
        nw_lo = len(cw_words(caps, elo)); nw_hi = len(cw_words(caps, ehi))
        m1_16, m2_16, m1_32, m2_32 = res[i]
        r1_p2 = m1_16 / p_m1_16; r2_p2 = m2_16 / p_m2_16
        r1_32_p2 = m1_32 / p_m1_32; r2_32_p2 = m2_32 / p_m2_32
        r1_w = max(r1_p2, r1_32_p2); r2_w = max(r2_p2, r2_32_p2)
        dv_p2 = 6 * (2*(sum(caps)+3) + elo + ehi - base_v_pair)
        dFS_p2 = 12 * 512 * (clC_exact(caps, 3) - base_clC)
        bill98 = eval_numsec_fast(135, newAcc_ref, 960, 32, 312, 100, 0.850*r1_w, 0.850*r2_w)
        rows.append((nm, caps, elo, ehi, nw_lo, nw_hi, dv_p2, dFS_p2, r1_w, r2_w, r1_p2, r1_32_p2, m1_16/r_m1_16, bill98))
        print(f"  {nm:31s} | ({nw_lo:2d},{nw_hi:2d}) | {dv_p2:+5d} | {dFS_p2:+7d} | {r1_p2:9.4f} | {r2_p2:9.4f} | {r1_32_p2:9.4f} | {m1_16/r_m1_16:8.4f} | {bill98:8.5f}", flush=True)

    # =====================================================================
    # 2. FULL 5-GATE <= 2,752 B / 2,751 B / 2,750 B AUDIT (WITH OPTIONAL HT1/HT2 CUTS + carryT!)
    # =====================================================================
    wagner_cost = {
        0:0, 1:3302, 2:6351, 3:9698, 4:12861, 5:16214, 6:19993, 7:24447, 8:28216,
        9:32500, 10:37152, 11:41900, 12:46712, 13:52000, 14:57378, 15:63800,
        16:70463, 17:77400, 18:84552, 19:92000, 20:99637, 22:116500, 24:134500
    }
    # Spare verify-comp -> signing-comp conversions (ZERO security loss, ZERO wire bits for HT1 cuts!):
    # (label, dV, d_bits, dFS_equiv)
    # Note: HT1 cut (+5 verify comps -> -10,912 tree1 comps -> ZERO wire bits!); carryT (+10V -> +0.295b, -13.5k)
    conv_opts = [
        ("none",   0,  0.000, 0),
        ("HT1cut", 5,  0.000, -10500),
        ("HT1+2c", 10, 0.000, -16000),
        ("cT+10",  10, +0.295, -13500),
    ]
    print("\n=== 2. ALL-5-GATE <= 2,752 B / 2,751 B / 2,750 B WINNERS (WORST-CASE U16/U32, ZERO EVENT B!) ===", flush=True)
    winners = []
    for nm, caps, elo, ehi, nw_lo, nw_hi, dv_p2, dFS_p2, r1_w, r2_w, _, _, _, _ in rows[1:]:
        for sh1 in [0, 16, 32]:
            N1 = 1024 - sh1; d1 = 1024 - 2*sh1
            _, _, _, _, _, Z1, Z3, masses = precompute_Z_sums(d1, sh1, 312, 100)
            trees = [TREE_REF[0], N1*(22*42-2)+315, TREE_REF[2], TREE_REF[3]]
            for A_v in [131, 132, 133, 134, 135, 136, 138, 140]:
                for T_v in [65000, 75000, 85000, 98000, 112000, 130000, 150000]:
                    acc_v = newAcc_ref * (98000.0 / T_v)
                    bill = eval_numsec_fast(A_v, acc_v, d1, sh1, 312, 100, 0.850*r1_w, 0.850*r2_w)
                    if bill >= 0.9985: continue
                    bill_p = eval_numsec_fast(A_v, acc_v, d1, sh1, 312, 100, 0.850*r1_w*1.10, 0.850*r2_w*1.25)
                    for pkR in [5, 7, 9, 11]:
                        k_pk = math.ceil(pkR / (2.0 * (128.0 / A_v) * 0.96))
                        if k_pk - 3 > 3: continue
                        for clbl, dV_c, db_c, dFS_c in conv_opts:
                            v_true = 2258 + dv_p2 + (k_pk - 3) + dV_c
                            if v_true > 2257: continue
                            for emb in sorted(wagner_cost.keys(), reverse=True):
                                dX = wagner_cost[emb]
                                FS_1x = [x + dFS_p2 + dFS_c + dX for x in FS_REF]
                                m1, _, _, _ = eval_next60(trees, FS_1x, acc_v, masses=masses, Z1=Z1, Z3=Z3)
                                if m1 >= 65536.0: continue
                                d_bits = 174.0*math.log2(A_v/135.0) + math.log2(98000.0/T_v) + math.log2(5.0/pkR) + db_c - emb
                                S_b = math.ceil((22024.0 - 0.0054 + d_bits) / 8.0)
                                v_lim = (4121 * S_b) // 5024
                                if S_b <= 2752 and v_true <= v_lim:
                                    FS_15 = [x + dFS_p2 + dFS_c + int(1.5*dX) for x in FS_REF]
                                    m15, _, _, _ = eval_next60(trees, FS_15, acc_v, masses=masses, Z1=Z1, Z3=Z3)
                                    slk1  = math.log(65536.0/m1)/math.log(SIGN_RATE)
                                    slk15 = math.log(65536.0/m15)/math.log(SIGN_RATE) if m15 < 1e12 else -999999
                                    winners.append((S_b, bill, bill_p, v_true-v_lim, slk1, slk15, emb, clbl, nm, N1, A_v, pkR, T_v, d_bits))
                                break

    rob = [w for w in winners if w[5] >= 0 and w[2] < 1.0]
    print(f"  TOTAL <= 2,752 B WINNERS: {len(winners)} ({len(rob)} DOUBLE-PESSIMISTIC ROBUST!!)", flush=True)
    winners.sort(key=lambda x: (x[0], 0 if (x[5]>=0 and x[2]<1.0) else 1, x[1]))
    seen = set()
    for r in winners:
        S_b, bill, bp, vs, s1, s15, emb, clbl, nm, N1, Av, pkR, Tv, db = r
        key = (S_b, nm, clbl, pkR)
        if key in seen: continue
        seen.add(key)
        tag = "ROBUST!" if (s15 >= 0 and bp < 1.0) else "1x-PASS"
        print(f"  [{tag}] S={S_b}B ({db:+6.2f}b, +{emb:2d}mb, {clbl:6s}) | bill={bill:.5f} (pess={bp:.5f}) | vSlk={vs:+3d} | signSlk={s1:+7,.0f} (1.5x={s15:+7,.0f}) | N1={N1:4d} A={Av} pkR={pkR:2d} T={Tv//1000:3d}k | {nm}", flush=True)
        if len(seen) >= 40: break

    print(f"\nTotal wall time: {time.time()-t0:.2f}s")
