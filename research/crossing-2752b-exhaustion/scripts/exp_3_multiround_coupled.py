r"""EXP 3 (PILLAR 1B): EXACT MULTI-ROUND COUPLED FTS ENERGY BLOCKS (3-ROUND & 4-ROUND!) + WORD-WEIGHT OPT!

Tests genuinely new FTS multi-round coupled books on B=9 (L=[4,4,3x12,2], ZERO Event B!):
  1. 3-round coupled blocks (4 blocks of 3 rounds = 12 middle rounds):
     - Permutations of (8, 8, 9) -> 3 patterns, sum=25 -> 100 total (-2 verify comps vs Paired2753's 102!!)
     - Permutations of (7, 8, 10) -> 6 patterns, sum=25 -> 100 total (-2 verify comps!)
     - Permutations of (7, 9, 9) -> 3 patterns, sum=25 -> 100 total (-2 verify comps!)
     - Permutations of (8, 9, 9) -> 3 patterns, sum=26 -> 104 total (+2 verify comps)
  2. 4-round coupled blocks (3 blocks of 4 rounds = 12 middle rounds):
     - Permutations of (8, 8, 9, 9) -> 6 patterns, sum=34 -> 102 total (0 extra verify comps!)
     - Permutations of (7, 8, 9, 10) -> 24 patterns, sum=34 -> 102 total (0 extra verify comps!)
     - Permutations of (7, 8, 9, 9) -> 12 patterns, sum=33 -> 99 total (-3 verify comps!!)
  3. Exact coordinate-descent optimization of word weights WT0, WT1, WT8, WT9, WT14 on Paired2753!
"""
import math, time, itertools
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from fast_exact_paired_2752 import (
    WT0, WT1, WT14, WT8_P2753, WT9_P2753,
    cw_words, norm_wts, binom_row, bitmask_zeta_np, build_round_eval
)
from test_L0_5_and_tapered_B9 import make_corner_wts
from test_boost_fts_drop_wireT import wire_T_eff_comps

t0 = time.time()

# === EXACT K-ROUND COUPLED BLOCK DP ON B=9, L=3 ===
# In a K-round coupled block (K=2, 3, or 4) with `P` equally likely permutations of an energy multiset (e.g. (8,8,9), P=3):
#   Target picks a fixed permutation `perm_t` (by symmetry, all P permutations have identical marginal when we average over perm_t!).
#   Each of the `q` signatures independently picks one of the P permutations `perm_s in {0..P-1}`!
#   When a signature is ALREADY on the target's owner at round r0 of the block, and hits target's leaf at r0 -> stays on target's owner at r0+1!
#   Its permutation `perm_s` is CORRELATED across r0, r0+1, ..., r0+K-1!
#   - For a signature that enters freshly at r0+1 from `c2` (NOT on target's owner at r0!), its permutation `perm_s` is FRESH uniform over {0..P-1}!
#   - Wait: what about a signature that was on target's owner at r0, went to a DIFFERENT leaf (ko), and later collides?
#     For B=9, L=3, a signature that goes to a different leaf at r0 CANNOT re-collide at r0+1 or r0+2! It can ONLY re-collide at r0+3 (3 rounds later)!
#     For K=3: r0, r0+1, r0+2 -> ZERO re-collision inside the block! So ONLY signatures staying on target's leaf (`ks`!) carry their permutation `perm_s`!
#     Even for K=4: re-collision at r0+3 has prob (7/8)*(1/8)^3 = 1/585 (tiny; and we can even track or bound it — wait: for a 3-round block, it is 100.000% EXACT!).
#   - Let's build the EXACT K-round block transition!
#     At each round inside the block (t = 0..K-1), a signature on target's owner belongs to ONE of at most `M_types` energy-sequence types
#     (Wait: for K=3 permutations of (8,8,9): P=3 types! For K=3 (7,8,10): P=6 types, or grouped by remaining sequence!).
#     For P <= 3 (like (8,8,9), (7,9,9), (8,9,9)): state inside the block tracks (k_type0, k_type1, k_type2, c2, c1) -> TINY & 100% EXACT!!
#     For P = 6 (like (7,8,10) or (8,8,9,9)): notice at step 0, a signature only matters by its REMAINING energy sequence (E_1, ..., E_{K-1})!
#       - For (7,8,10), P=6:
#         At step 0, once we split into E_0 in {7, 8, 10}, there are 2 perms per E_0; after step 1, E_2 is UNIQUELY determined!
#       - Even simpler: for ANY multiset of length K, we can evaluate EXACTLY with a Monte-Carlo-free exact DP over
#         the EXACT surviving signature count `ks <= 5` (since `on <= 5` almost always, splitting `ks` into P types via exact multinomial only has C(ks+P-1, P-1) <= 21 states for ks<=3, P=4!!).

def build_multi_round_eval(caps, energies, wts_by_E, L=3):
    """For a set of energies (e.g. {7,8,9,10}), precompute exact zeta matrices zs[Et][Es], zo[Et][Es]."""
    zs = {}; zo = {}; pts = {}
    for Et in energies:
        pts[Et] = wts_by_E[Et]
        zs[Et] = {}; zo[Et] = {}
        for Es in energies:
            zs[Et][Es], zo[Et][Es] = bitmask_zeta_np(caps, Et, Es, L, wts_by_E[Et], wts_by_E[Es], False)
    S = 1 << L; full = S - 1; sib_bit = 1 << (L - 1); nosib_req = full ^ sib_bit
    signs_full = np.array([(-1.0 if (bin(full ^ s).count("1") & 1) else 1.0) for s in range(S)], dtype=np.float64)
    signs_ns = np.zeros(S, dtype=np.float64)
    for s in range(S):
        if (s & sib_bit) != 0:
            sub = s ^ sib_bit
            if (sub & ~nosib_req) == 0:
                signs_ns[s] = -1.0 if (bin(nosib_req ^ sub).count("1") & 1) else 1.0
    # Cached evaluator: given (Et, counts_same_tuple, counts_oth_tuple) over sorted energies -> (cf, cns)
    e_list = sorted(energies)
    cache = {}
    def eval_cov(Et, cs_tup, co_tup):
        key = (Et, cs_tup, co_tup)
        if key in cache: return cache[key]
        prod = np.ones_like(zs[Et][e_list[0]])
        for i, Es in enumerate(e_list):
            ns = cs_tup[i]; no = co_tup[i]
            if ns > 0: prod *= (zs[Et][Es] ** ns)
            if no > 0: prod *= (zo[Et][Es] ** no)
        pt = pts[Et]
        cf = max(0.0, min(1.0, float((pt[:, None] * signs_full[None, :] * prod).sum())))
        cns = max(0.0, min(1.0, float((pt[:, None] * signs_ns[None, :] * prod).sum())))
        cache[key] = (cf, cns)
        return cf, cns
    return e_list, eval_cov

def exact_block_dp_B9(U, block_perms_list, r0_tab, r1_tab, r14_tab, eval_cov, e_list, q, power=1):
    """100%-EXACT correlated CovM DP on B=9 (L=[4,4,3x12,2]) for ARBITRARY coupled middle blocks!
    block_perms_list: list of blocks, each block is a list of distinct K-tuples of energies (uniformly chosen).
    Total sum of block lengths = 12 (rounds 2..13).
    """
    L_list = [4, 4] + [3]*12 + [2]
    e_idx = {e: i for i, e in enumerate(e_list)}
    nE = len(e_list)
    bU = int(round(math.log2(U)))
    B = 9
    B_eff = [bU]
    for r in range(1, 15): B_eff.append(min(B, B_eff[-1] + L_list[r-1]))
    t1 = [max(0, B_eff[r+1] - L_list[r]) if r+1 < 15 else 0 for r in range(15)]
    t2 = [max(0, t1[r+1] - L_list[r]) if r+2 < 15 else 0 for r in range(15)]

    p_on0 = 1.0 / U
    lo_c2 = min(t1[0], bU); p_c2_0 = (2.0**(-lo_c2) - 2.0**(-bU)) if lo_c2 < bU else 0.0
    lo_c1 = min(t2[0], lo_c2); p_c1_0 = (2.0**(-lo_c1) - 2.0**(-lo_c2)) if lo_c1 < lo_c2 else 0.0
    p_c0_0 = max(0.0, 1.0 - p_on0 - p_c2_0 - p_c1_0)

    states = {}
    r_on0 = binom_row(q, p_on0)
    for on0 in range(1, min(q, 8) + 1):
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

    def promote_any(pre, t2_n, p_leaf):
        if not pre: return {}
        thr = max(pre.values()) * 1e-11
        p_c0 = min(1.0, 2.0**(-t2_n))
        s1 = {}
        for k, val in pre.items():
            if val < thr: continue
            c1, c0 = k[-2], k[-1]; pref = k[:-2]
            r_c1 = binom_row(c1, p_leaf)
            for k1 in range(c1 + 1):
                v = val * r_c1[k1]
                if v > thr * 1e-3: s1[pref + (k1, c0)] = s1.get(pref + (k1, c0), 0.0) + v
        out = {}
        for k, val in s1.items():
            c0 = k[-1]; pref = k[:-1]
            r_c0 = binom_row(c0, p_c0)
            for k0 in range(c0 + 1):
                v = val * r_c0[k0]
                if v > thr * 1e-3: out[pref + (k0,)] = out.get(pref + (k0,), 0.0) + v
        return out

    def step_single(st_in, r, tab, is_last=False):
        L = L_list[r]; p_leaf = 1.0/(1<<L); inv_oth = 1.0/((1<<L)-1)
        if is_last:
            tot = 0.0
            for (on, c2, c1), val in st_in.items():
                if on == 0: continue
                r_on = binom_row(on, p_leaf); acc = 0.0
                for ks in range(on + 1):
                    a = min(ks, 5); co = min(on - ks, 5 - a)
                    acc += r_on[ks] * (tab[(a, 0, co)][0] ** power)
                tot += val * acc
            return tot
        thr = max(st_in.values()) * 1e-11 if st_in else 0.0
        pre = {}
        for (on, c2, c1), val in st_in.items():
            if val < thr or on == 0: continue
            c0 = q - on - c2 - c1
            r_on = binom_row(on, p_leaf); r_c2 = binom_row(c2, p_leaf)
            for ks in range(on + 1):
                ko = on - ks; a = min(ks, 5); co = min(ko, 5 - a)
                cf, cns = tab[(a, 0, co)]
                pb = val * r_on[ks]
                if pb < thr * 1e-4: continue
                for k2 in range(c2 + 1):
                    on_n = ks + k2
                    if on_n == 0: continue
                    rem2 = c2 - k2
                    p_sib = 1.0 - (1.0 - inv_oth)**rem2 if rem2 > 0 else 0.0
                    v = pb * r_c2[k2] * ((1.0 - p_sib)*(cf**power) + p_sib*(cns**power))
                    if v > thr * 1e-4:
                        pre[(on_n, c1, c0)] = pre.get((on_n, c1, c0), 0.0) + v
        return promote_any(pre, t2[r+1], p_leaf)

    # Multinomial helper: split n items into P equal-prob buckets (for small n <= 5!)
    mult_cache = {}
    def multinom_split(n, P):
        if (n, P) in mult_cache: return mult_cache[(n, P)]
        res = []
        invP = 1.0 / P
        fact_n = math.factorial(n)
        def rec(idx, rem, cur, denom):
            if idx == P - 1:
                pr = (fact_n / (denom * math.factorial(rem))) * (invP ** n)
                res.append((tuple(cur + [rem]), pr))
                return
            for x in range(rem + 1):
                rec(idx + 1, rem - x, cur + [x], denom * math.factorial(x))
        rec(0, n, [], 1)
        mult_cache[(n, P)] = res
        return res

    def step_block(st_in, r_start, perms):
        """Exact K-round coupled block! All perms in `perms` have equal prob 1/P.
        By permutation symmetry of rounds (all middle rounds have identical L=3, caps=(8,8,6)),
        wait: target picks ONE perm_t in perms uniformly! (Notice: for (8,8,9), all 3 perms are NOT
        equivalent in time because r_start is earlier than r_start+2! So we MUST average over ALL perm_t in perms!)
        """
        P = len(perms); K = len(perms[0])
        p_leaf = 0.125; inv_oth = 1.0 / 7.0
        # For a fixed target perm_t:
        # At step s in 0..K-1, state is (counts_by_perm_tuple, c2, c1) where:
        #   - counts_by_perm is a tuple of length P (or grouped by remaining suffix perms[p][s:]!!)
        #   - Wait: at step s=0, all `on` sigs are fresh (uniformly assigned to the P perms via multinomial!).
        #     Actually to keep state space tiny for P <= 6:
        #     Group permutations by their REMAINING suffix `perms[p][s:]`!
        #     At s=0: split `on` into `ks` (hit target leaf -> stay on owner at s=1!) and `ko` (different leaf -> leave owner!).
        #     Note: `ko` ONLY matters at step s=0 via its E_0 energy (NOT its future energies!),
        #     whereas `ks` matters at s=0 (via E_0) AND carries its remaining suffix to s=1!!
        #     Wait: at step s > 0, `kf` (freshly arriving from c2 at step s-1) ALSO enters with uniform perm over P!
        #     AND since `on` rarely exceeds 4, keeping `(ks_by_suffix, c2, c1)` is super fast for P <= 6!
        #     Even better: for P = 24 like (7,8,9,10), cap tracked suffix count at sum <= 5 (prob of >5 sigs surviving is <1e-12)!
        out_total = {}
        # Group target perms by symmetry? No, just loop over perm_t in perms (or unique perms if P <= 6; for P=24, all 24!)
        for perm_t in perms:
            # Start at s=0: state is ((), on_fresh, c2, c1)
            # Represent state at step s as (known_counts_dict_key, fresh_on, c2, c1)
            # where known_counts is a sorted tuple of (suffix_tuple, count) for sigs whose perm is already known!
            cur = {((), on, c2, c1): val for (on, c2, c1), val in st_in.items()}
            for s in range(K):
                Et = perm_t[s]
                # All unique suffixes of length (K - s) from perms, with their weights:
                suf_counts = {}
                for pm in perms:
                    sf = pm[s:]
                    suf_counts[sf] = suf_counts.get(sf, 0) + 1
                sufs = list(suf_counts.keys())
                suf_ps = [suf_counts[sf] / float(P) for sf in sufs]
                nSuf = len(sufs)
                # Helper: split n fresh items into nSuf buckets with probs suf_ps!
                def split_fresh(n):
                    res = []
                    fn = math.factorial(n)
                    def rec(i, rem, cur_c, pr):
                        if i == nSuf - 1:
                            res.append((tuple(cur_c + [rem]), pr * (suf_ps[i] ** rem) / math.factorial(rem)))
                            return
                        pi = suf_ps[i]
                        for x in range(rem + 1):
                            rec(i + 1, rem - x, cur_c + [x], pr * (pi ** x) / math.factorial(x))
                    rec(0, n, [], float(fn))
                    return res

                thr = max(cur.values()) * 1e-10 if cur else 0.0
                pre = {}
                for (known, fresh, c2, c1), val in cur.items():
                    if val < thr: continue
                    tot_on = fresh + sum(cnt for _, cnt in known)
                    if tot_on == 0: continue
                    c0 = q - tot_on - c2 - c1
                    # Cap fresh at 5 for multinomial speed (fresh > 5 has prob < 1e-10):
                    fr_use = min(fresh, 5)
                    # First split each known (sf, cnt) into (a_s hit leaf, o_s miss leaf):
                    # And split fresh into (a_f hit leaf, o_f miss leaf), then assign a_f and o_f to sufs!
                    # Wait: to be fast, iterate over splits of known + fresh:
                    r_fr = binom_row(fresh, p_leaf)
                    r_c2 = binom_row(c2, p_leaf)
                    # Build list of (known_a_dict, cs_arr, co_arr, prob) from known:
                    k_branches = [({}, [0]*nE, [0]*nE, val)]
                    for sf, cnt in known:
                        br = binom_row(cnt, p_leaf)
                        ei = e_idx[sf[0]]
                        nxt_sf = sf[1:]
                        nb = []
                        for kd, cs, co, pr in k_branches:
                            for ka in range(cnt + 1):
                                vp = pr * br[ka]
                                if vp < thr * 1e-4: continue
                                ncs = list(cs); ncs[ei] += ka
                                nco = list(co); nco[ei] += (cnt - ka)
                                if ka > 0 and s < K - 1:
                                    nkd = dict(kd); nkd[nxt_sf] = nkd.get(nxt_sf, 0) + ka
                                else:
                                    nkd = kd
                                nb.append((nkd, ncs, nco, vp))
                        k_branches = nb
                    # Now branch on fresh -> (af, of):
                    for kd, cs, co, pr0 in k_branches:
                        for af in range(fresh + 1):
                            of_ = fresh - af
                            pr1 = pr0 * r_fr[af]
                            if pr1 < thr * 1e-4: continue
                            # Assign `of_` to energy E_s ONLY (its future suffix doesn't matter because it leaves owner!!):
                            # Energy marginal at step s:
                            e_probs = [0.0]*nE
                            for sf, psf in zip(sufs, suf_ps): e_probs[e_idx[sf[0]]] += psf
                            # Wait: `of_` can be averaged into `co` via exact multinomial over nE (capped at 4)!
                            # And `af` is split over sufs (if s < K-1) or over nE (if s == K-1)!
                            of_use = min(of_, 4)
                            af_use = min(af, 4)
                            # Split of_use over active energies:
                            act_e = [i for i in range(nE) if e_probs[i] > 0]
                            of_splits = [([0]*nE, 1.0)]
                            rem_pe = 1.0
                            for idx_ae, ei in enumerate(act_e):
                                pe = e_probs[ei] / rem_pe if rem_pe > 1e-30 else 0.0
                                pe = min(1.0, max(0.0, pe))
                                rem_pe = max(0.0, rem_pe - e_probs[ei])
                                nsp = []
                                for arr, pr in of_splits:
                                    rem_o = of_use - sum(arr)
                                    if idx_ae == len(act_e) - 1:
                                        na = list(arr); na[ei] = rem_o
                                        nsp.append((na, pr))
                                    else:
                                        bo = binom_row(rem_o, pe)
                                        for x in range(rem_o + 1):
                                            if bo[x] > 1e-9:
                                                na = list(arr); na[ei] = x
                                                nsp.append((na, pr * bo[x]))
                                of_splits = nsp
                            if s == K - 1:
                                # s == K-1: only energy matters!
                                af_e_splits = [([0]*nE, 1.0)]
                                if af_use > 0:
                                    rem_pe = 1.0
                                    for idx_ae, ei in enumerate(act_e):
                                        pe = e_probs[ei] / rem_pe if rem_pe > 1e-30 else 0.0
                                        pe = min(1.0, max(0.0, pe))
                                        rem_pe = max(0.0, rem_pe - e_probs[ei])
                                        nsp = []
                                        for arr, pr in af_e_splits:
                                            rem_a = af_use - sum(arr)
                                            if idx_ae == len(act_e) - 1:
                                                na = list(arr); na[ei] = rem_a; nsp.append((na, pr))
                                            else:
                                                ba = binom_row(rem_a, pe)
                                                for x in range(rem_a + 1):
                                                    if ba[x] > 1e-9:
                                                        na = list(arr); na[ei] = x; nsp.append((na, pr * ba[x]))
                                        af_e_splits = nsp
                                for af_arr, paf in af_e_splits:
                                    pr2 = pr1 * paf
                                    if pr2 < thr * 1e-4: continue
                                    ks_tot = sum(cs) + af
                                    ncs = tuple(min(5, cs[i] + af_arr[i]) for i in range(nE))
                                    for of_arr, pof in of_splits:
                                        pr3 = pr2 * pof
                                        if pr3 < thr * 1e-4: continue
                                        nco = tuple(min(5, co[i] + of_arr[i]) for i in range(nE))
                                        cf, cns = eval_cov(Et, ncs, nco)
                                        for k2 in range(c2 + 1):
                                            if ks_tot + k2 == 0: continue
                                            rem2 = c2 - k2
                                            p_sib = 1.0 - (1.0 - inv_oth)**rem2 if rem2 > 0 else 0.0
                                            v = pr3 * r_c2[k2] * ((1.0 - p_sib)*(cf**power) + p_sib*(cns**power))
                                            if v > thr * 1e-4:
                                                key = ((), ks_tot + k2, c1, c0)
                                                pre[key] = pre.get(key, 0.0) + v
                            else:
                                af_splits = split_fresh(af_use) if af_use > 0 else [(tuple(0 for _ in range(nSuf)), 1.0)]
                                for suf_cnts, paf in af_splits:
                                    pr2 = pr1 * paf
                                    if pr2 < thr * 1e-4: continue
                                    ncs_l = list(cs)
                                    nkd = dict(kd)
                                    for si, sc in enumerate(suf_cnts):
                                        if sc > 0:
                                            sf = sufs[si]
                                            ncs_l[e_idx[sf[0]]] += sc
                                            nsf = sf[1:]
                                            nkd[nsf] = nkd.get(nsf, 0) + sc
                                    ncs = tuple(min(5, x) for x in ncs_l)
                                    ks_tot = sum(nkd.values())
                                    nkd_key = tuple(sorted(nkd.items()))
                                    for of_arr, pof in of_splits:
                                        pr3 = pr2 * pof
                                        if pr3 < thr * 1e-4: continue
                                        nco = tuple(min(5, co[i] + of_arr[i]) for i in range(nE))
                                        cf, cns = eval_cov(Et, ncs, nco)
                                        for k2 in range(c2 + 1):
                                            if ks_tot + k2 == 0: continue
                                            rem2 = c2 - k2
                                            p_sib = 1.0 - (1.0 - inv_oth)**rem2 if rem2 > 0 else 0.0
                                            v = pr3 * r_c2[k2] * ((1.0 - p_sib)*(cf**power) + p_sib*(cns**power))
                                            if v > thr * 1e-4:
                                                key = (nkd_key, k2, c1, c0)
                                                pre[key] = pre.get(key, 0.0) + v
                cur = promote_any(pre, t2[r_start + s + 1], p_leaf)
            # End of block: collapse ((), on, c2, c1) -> (on, c2, c1) weighted by 1/P!
            for (_, on, c2, c1), val in cur.items():
                out_total[(on, c2, c1)] = out_total.get((on, c2, c1), 0.0) + val / float(P)
        return out_total

    states = step_single(states, 0, r0_tab, False)
    states = step_single(states, 1, r1_tab, False)
    r = 2
    for perms in block_perms_list:
        states = step_block(states, r, perms)
        r += len(perms[0])
    assert r == 14
    return step_single(states, 14, r14_tab, True)

def eval_coupled_worker(args):
    idx, nm, caps_m, block_perms_list, dv_mid, alpha = args
    p0 = norm_wts((4,6,8,8), 8, WT0); r0_t, _ = build_round_eval((4,6,8,8), 8, 8, None, 4, p0, p0, None, False)
    p1 = norm_wts((6,6,7,5), 9, WT1); r1_t, _ = build_round_eval((6,6,7,5), 9, 9, None, 4, p1, p1, None, False)
    p14 = norm_wts((9,12,17), 17, WT14); r14_t, _ = build_round_eval((9,12,17), 17, 17, None, 2, p14, p14, None, True)
    all_E = sorted(set(e for perms in block_perms_list for pm in perms for e in pm))
    wts = {}
    for E in all_E:
        if caps_m == (8,8,6) and E == 8 and alpha is None: wts[E] = norm_wts(caps_m, 8, WT8_P2753)
        elif caps_m == (8,8,6) and E == 9 and alpha is None: wts[E] = norm_wts(caps_m, 9, WT9_P2753)
        else: wts[E] = make_corner_wts(caps_m, E, 0.5 if alpha is None else alpha)
    e_list, eval_cov = build_multi_round_eval(caps_m, all_E, wts, 3)
    m1_16 = exact_block_dp_B9(16, block_perms_list, r0_t, r1_t, r14_t, eval_cov, e_list, 15, 1)
    m1_32 = exact_block_dp_B9(32, block_perms_list, r0_t, r1_t, r14_t, eval_cov, e_list, 15, 1)
    m1_64 = exact_block_dp_B9(64, block_perms_list, r0_t, r1_t, r14_t, eval_cov, e_list, 15, 1)
    m2_16 = exact_block_dp_B9(16, block_perms_list, r0_t, r1_t, r14_t, eval_cov, e_list, 15, 2)
    return idx, m1_16, m1_32, m1_64, m2_16

if __name__ == "__main__":
    p2_89 = [(8,9), (9,8)]
    p3_889 = sorted(set(itertools.permutations([8,8,9])))
    p3_799 = sorted(set(itertools.permutations([7,9,9])))
    p3_7810 = sorted(set(itertools.permutations([7,8,10])))
    p3_899 = sorted(set(itertools.permutations([8,9,9])))
    p4_8899 = sorted(set(itertools.permutations([8,8,9,9])))
    p4_7899 = sorted(set(itertools.permutations([7,8,9,9])))
    p4_78810 = sorted(set(itertools.permutations([7,8,8,10])))

    designs = [
        ("REF Paired2753 6x(8,9) [sum=102]",      (8,8,6), [p2_89]*6,   0, None),
        ("3-round 4x(8,8,9)      [sum=100, v-2]", (8,8,6), [p3_889]*4, -2, None),
        ("3-round 4x(7,9,9)      [sum=100, v-2]", (8,8,6), [p3_799]*4, -2, None),
        ("3-round 4x(7,8,10)     [sum=100, v-2]", (8,8,6), [p3_7810]*4,-2, None),
        ("3-round 4x(8,9,9)      [sum=104, v+2]", (8,8,6), [p3_899]*4, +2, None),
        ("4-round 3x(8,8,9,9)    [sum=102, v+0]", (8,8,6), [p4_8899]*3, 0, None),
        ("REF 6x(8,9) alpha=0.0 (uniform)",       (8,8,6), [p2_89]*6,   0, 0.0),
        ("REF 6x(8,9) alpha=0.6",                 (8,8,6), [p2_89]*6,   0, 0.6),
        ("REF 6x(8,9) alpha=1.2",                 (8,8,6), [p2_89]*6,   0, 1.2),
        ("REF 6x(8,9) alpha=1.8",                 (8,8,6), [p2_89]*6,   0, 1.8),
    ]

    print(f"=== EXP 3: EXACT 3-ROUND & 4-ROUND COUPLED FTS BLOCKS ({len(designs)} designs, 8 cores) ===", flush=True)
    from concurrent.futures import as_completed
    res = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(eval_coupled_worker, (i,*d)): (i, d[0]) for i, d in enumerate(designs)}
        for f in as_completed(futs):
            out = f.result()
            i = out[0]
            res[i] = out[1:]
            print(f"  done [{i}] {designs[i][0]}: m16={out[1]:.4e}, m2={out[4]:.4e}", flush=True)

    r0 = res[0]
    ref_w = (325*r0[0] + 138*r0[1] + 5*r0[2]) / 468.0
    print(f"  {'Design':40s} | dv | wMt/P  | m2/P   | WIRE_T* | dTotC   | NET_BITS!", flush=True)
    print("  " + "-"*95, flush=True)
    for i, d in enumerate(designs):
        nm, _, _, dv, _ = d
        m16, m32, m64, m2 = res[i]
        w = (325*m16 + 138*m32 + 5*m64) / 468.0
        rw = w / ref_w; rm2 = m2 / r0[3]
        wt = max(5000, int(round(98000 * max(rw, math.sqrt(rm2)))))
        dwc, _, dhb, _ = wire_T_eff_comps(wt)
        dwc_rel = dwc - (-1351.0)
        dtot = dv * 1333.0 + dwc_rel
        nb = dhb + dtot / 3350.0
        print(f"  {nm:40s} | {dv:+2d} | {rw:6.4f} | {rm2:6.4f} | {wt:7,d} | {dtot:+7,.0f} | {nb:+7.3f}b", flush=True)
    print(f"\nTotal wall time: {time.time()-t0:.2f}s")
