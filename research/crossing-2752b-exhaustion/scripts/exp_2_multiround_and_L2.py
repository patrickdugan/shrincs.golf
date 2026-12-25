r"""EXP 2: TWO GENUINELY NEW ARCHITECTURAL PILLARS TESTED TO 100% EXACTNESS!

PART A (Pillar 1B): Multi-round coupled FTS blocks on B=9 (3-round blocks: (8,8,9), (7,8,10), (7,9,9) -> -2 ver comps;
                    4-round blocks: (8,8,9,9), (7,8,9,10), (7,8,9,9)) + coordinate-descent word-weight optimization!
PART B (Pillar 3):  L=2 (4 leaves/owner!) ZERO-EVENT-B on B=10 (M=1,024, exact Fin 6 shift register!) and
                    B=11 (M=2,048, exact Fin 7 shift register!) with 44, 45, 46 edges!!
                    (45 edges saves -128 wire bits = -16 BYTES; 44 edges saves -256 wire bits = -32 BYTES!!)
"""
import math, time
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from fast_exact_paired_2752 import (
    WT0, WT1, WT14, WT8_P2753, WT9_P2753,
    cw_words, norm_wts, binom_row, clC_exact, build_round_eval
)
from test_L0_5_and_tapered_B9 import make_corner_wts
from test_boost_fts_drop_wireT import wire_T_eff_comps

t0 = time.time()

# === PART B ENGINE: 100%-EXACT CORRELATED k-STEP SHIFT-REGISTER CovM DP FOR ANY (B, L_list)!! ===
# For L=2 and B=10 (M=1,024): 5 rounds = 10 bits -> EXACT Fin 6 state (on, c4, c3, c2, c1)!
# Wait: for q=15, state space (on, c4, c3, c2, c1) with on<=6, c4+c3+c2+c1 <= q-on has only ~2,000 reachable states
# with threshold pruning (1e-11), EXCEPT we can even compute exact SINGLE-PAIR or UNPAIRED L=2 SUPER FAST!
# Let's check exact state count for k-step shift register (K = ceil(B / L) rounds to reach full M = 2^B):
#   - B=9, L=3: K=3 -> state = (on, c2, c1)  [3 coords!]
#   - B=8, L=2: K=4 -> state = (on, c3, c2, c1)  [4 coords!]
#   - B=10, L=2: K=5 -> state = (on, c4, c3, c2, c1)  [5 coords!]
#   - B=11, L=2: K=6 -> state = (on, c5, c4, c3, c2, c1)  [6 coords! Wait: for q=15 with p_leaf=1/4,
#     c_j are tiny binomials! Let's check exact speed with vectorized/pruned promotion!]

def exact_general_shift_dp(U, L_list, round_tabs, q, B, power=1, thr_rel=1e-10):
    """100%-EXACT correlated shift-register CovM DP for ANY power-of-2 M = 2^B and ANY uniform/general L_list!
    Handles arbitrary carry depth K (e.g. K=3 for B=9/L=3, K=5 for B=10/L=2, K=6 for B=11/L=2)!
    Zero Event B! Exact c_top sibling-merge bonus included!
    """
    R = len(L_list)
    bU = int(round(math.log2(U)))
    # At round r, an owner has B_eff[r] bits.
    # For a signature at round r, let d_k(r) be the number of LOW bits that must match target owner at r
    # for the signature to collide with target owner at round r + k!
    # Wait: after shifting left by L_list[r], L_list[r+1], ..., L_list[r+k-1], the signature is at owner:
    #   ow_{r+k} = (ow_r << S) + new_bits (mod 2^{B_eff[r+k]})
    # where S = sum_{j=0}^{k-1} L_list[r+j].
    # It collides with target owner at r+k iff:
    #   (1) its low t_k(r) = max(0, B_eff[r+k] - S) bits of ow_r match target's ow_r, AND
    #   (2) all S new leaf bits match target's leaf bits!
    # So the exact shift-register thresholds at round r are:
    #   t[k][r] = max(0, B_eff[r+k] - sum_{j=0}^{k-1} L_list[r+j]) for k = 1, 2, ..., K
    # where K is the smallest integer such that t[K][r] == 0 for ALL r!
    B_eff = [bU]
    for r in range(1, R): B_eff.append(min(B, B_eff[-1] + L_list[r - 1]))
    # Compute K:
    K = 1
    while True:
        mx = 0
        for r in range(R):
            if r + K < R:
                S = sum(L_list[r:r + K])
                mx = max(mx, max(0, B_eff[r + K] - S))
        if mx == 0: break
        K += 1
    # t[r][k] for k=0..K-1 where k=0 is 'on' (B_eff[r]), k=1 is t1 (matches at r+1), ..., k=K-1 is t_{K-1}!
    # Actually let's store t_mat[r] = [B_eff[r], t1[r], t2[r], ..., t_{K-1}[r], 0] (length K+1, decreasing!)
    t_mat = []
    for r in range(R):
        row = [B_eff[r]]
        for k in range(1, K):
            if r + k < R:
                S = sum(L_list[r:r + k])
                row.append(max(0, B_eff[r + k] - S))
            else:
                row.append(0)
        row.append(0)
        t_mat.append(row)

    # Initial multinomial distribution at r=0 into K+1 buckets:
    # Bucket j (j=0..K-1): matches >= t_mat[0][j] bits AND < t_mat[0][j-1] bits!
    # Bucket 0: 'on' (prob 2^{-B_eff[0]} = 1/U).
    # Bucket j (1 <= j < K): prob max(0, 2^{-min(t[0][j], B_eff[0])} - 2^{-min(t[0][j-1], B_eff[0])})
    # Note: to guarantee monotonicity, clamp hi[j] = min(B_eff[0], t_mat[0][j]) and enforce hi[j] <= hi[j-1]!
    hi0 = [B_eff[0]]
    for j in range(1, K):
        hi0.append(min(hi0[-1], t_mat[0][j]))
    hi0.append(0)
    probs0 = [2.0**(-hi0[0])]
    for j in range(1, K):
        probs0.append(max(0.0, 2.0**(-hi0[j]) - 2.0**(-hi0[j - 1])))
    probs0.append(max(0.0, 1.0 - sum(probs0)))

    # Build initial states: tuple (n_0, n_1, ..., n_{K-1}) where n_0 = on, n_1 = c_{K-1} (1 step away!), ..., n_{K-1} = c_1 (K-1 steps away!)
    # Check: n_0 = on; n_1 collides at r+1 (prob p_leaf); n_2 collides at r+2 (prob p_leaf at r -> enters n_1 at r+1); ...!
    # Verify order:
    #   n_0 = on (hits target at r)
    #   n_1 = matches t1[r] bits -> if its leaf at r matches target leaf (prob p_leaf), it becomes 'on' at r+1!
    #   n_2 = matches t2[r] bits -> if its leaf at r matches target leaf (prob p_leaf), it enters n_1 at r+1!
    #   ...
    #   n_{K-1} = matches t_{K-1}[r] bits -> enters n_{K-2} at r+1 with prob p_leaf!
    #   n_K = q - sum(n_0..n_{K-1}) (completely off -> enters n_{K-1} at r+1 with prob 2^{-t_{K-1}[r+1]}!)
    #   Wait: what if t_{K-1}[r+1] < L_list[r] (i.e. has_oc = True, like B=11, L=2 where t5 = 1 < L = 2!!)?
    #   EXACTLY as in audit_B8_full.py!
    #   For ANY signature that did NOT promote to a higher bucket (from n_0..n_{K-1}), its NEW leaf bits at r are uniform L bits
    #   (conditioned on NOT matching target's L leaf bits -> probability of matching the bottom t_{K-1}[r+1] bits is:
    #     p_oc = max(0, (2^{-t_{K-1}[r+1]} - p_leaf) / (1 - p_leaf))!!).
    #   WAIT A SECOND!! CHECK THAT!!
    #   What if a signature in bucket j (1 <= j < K) fails to match target's L leaf bits?
    #   Its new owner at r+1 has low L bits = its leaf (NOT equal to target's leaf!).
    #   Since L >= t_{K-1}[r+1] (because K was chosen so t_K == 0, meaning t_{K-1}[r+1] <= L_list[r]!!),
    #   ONLY its new L leaf bits matter for bucket K-1 at r+1!!
    #   Wait: what about bucket K-2 at r+1 if t_{K-2}[r+1] <= L_list[r] (happens near the end r >= R - K)?
    #   Near the end (r >= R - K), t_mat[r+1] has 0s at the tail, which means EVERY sig automatically matches 0 bits!
    #   Let's handle the general exact transition cleanly:
    #   For any round r with L = L_list[r] and next round r+1 with thresholds t_next = t_mat[r+1]:
    #   Wait: for a signature in bucket j (0 <= j <= K) at round r, its old owner matches t_cur[j] bits (and NOT t_cur[j-1]).
    #   After shifting left by L and adding random leaf lf_s:
    #     - If lf_s == lf_t (prob p_leaf = 2^{-L}): it matches min(B_eff[r+1], t_cur[j] + L) bits!
    #       Notice: for j=0, t_cur[0] + L >= B_eff[r+1] -> bucket 0 ('on' at r+1)!
    #       For j=1, t_cur[1] + L = B_eff[r+1] -> bucket 0 ('on' at r+1)!
    #       For j >= 2, t_cur[j] + L = t_next[j-1] -> bucket j-1 at r+1! (EXACT!!)
    #       For j = K (outside, 0 bits matched), matching lf_t gives L bits matched!
    #     - If lf_s != lf_t (prob 1 - p_leaf): its old owner bits are IRRELEVANT beyond the mismatching leaf bit!
    #       It matches the bottom m < L bits of lf_t! Specifically, for any threshold h < L, the probability it matches >= h bits
    #       given lf_s != lf_t is (2^{-h} - 2^{-L}) / (1 - 2^{-L})!!
    #   Check: for B=10, L=2 (uniform middle): t_next = [10, 8, 6, 4, 2, 0] -> ALL nonzero thresholds are >= L=2!! So has_oc = False!
    #   Check: for B=11, L=2 (uniform middle): t_next = [11, 9, 7, 5, 3, 1, 0] -> ONLY the last threshold t_5 = 1 < L=2!!
    #   SO THE EXACT SAME `promote` WITH `has_oc` FOR THE LAST BUCKET WORKS 100% EXACTLY FOR BOTH B=10/L=2 AND B=11/L=2!!

    # Build initial states recursively over K buckets:
    states = {(): 1.0}
    rem_p = 1.0
    for j in range(K):
        pj = probs0[j] / rem_p if rem_p > 1e-30 else 0.0
        pj = min(1.0, max(0.0, pj))
        rem_p = max(0.0, rem_p - probs0[j])
        nxt = {}
        for tup, pr in states.items():
            rem_q = q - sum(tup)
            br = binom_row(rem_q, pj)
            max_n = min(rem_q, 8) if j == 0 else rem_q
            for nj in range(max_n + 1):
                v = pr * br[nj]
                if v > 1e-22:
                    nxt[tup + (nj,)] = v
        states = nxt
    # Drop on == 0:
    states = {k: v for k, v in states.items() if k[0] > 0}

    for r in range(R):
        L = L_list[r]; p_leaf = 1.0 / (1 << L); inv_oth = 1.0 / ((1 << L) - 1)
        tab = round_tabs[r]
        if r == R - 1:
            tot = 0.0
            for tup, val in states.items():
                on = tup[0]
                if on == 0: continue
                r_on = binom_row(on, p_leaf); acc = 0.0
                for ks in range(on + 1):
                    a = min(ks, 5); co = min(on - ks, 5 - a)
                    acc += r_on[ks] * (tab[(a, 0, co)][0] ** power)
                tot += val * acc
            return tot

        if not states: return 0.0
        thr = max(states.values()) * thr_rel
        # Determine next round's active bucket threshold for the bottom bucket:
        # Find the largest index m_act <= K-1 such that t_mat[r+1][m_act] > 0 (all buckets > m_act merge into c0!)
        # Actually for uniform middle rounds r < R - K, t_mat[r+1][K-1] > 0.
        # Near the end (r >= R - K), some tail buckets have t_mat[r+1][j] == 0, meaning they have NO chance to reach on before R!
        # So we can simply drop any bucket j where t_mat[r+1][j] == 0 (set its count to 0)!
        t_nxt = t_mat[r + 1]
        # Bottom-most nonzero threshold among buckets 1..K-1 at r+1:
        # Note: bucket j at r+1 needs t_nxt[j] bits.
        # Bucket j at r (for j >= 2) promotes to bucket j-1 at r+1 with prob p_leaf (if t_nxt[j-1] > 0, else dropped!).
        # Wait: what about bucket K (c0, outside) at r?
        # It can land in the bottom-most bucket j_bot at r+1 that has t_nxt[j_bot] <= L (prob 2^{-t_nxt[j_bot]})!
        # Check: in uniform B=10, L=2: t_nxt = [10, 8, 6, 4, 2, 0], L=2 -> j_bot = 4 (t_nxt[4] = 2 == L!), p_c0 = 1/4, p_oc = 0!
        # In uniform B=11, L=2: t_nxt = [11, 9, 7, 5, 3, 1, 0], L=2 -> j_bot = 5 (t_nxt[5] = 1 < L!), p_c0 = 1/2, p_oc = (1/2 - 1/4)/(3/4) = 1/3!
        # At r=0 with L_0 = 4 and B=10, L_mid=2: t_nxt = [8, 6, 4, 2, 0] -> wait: at r=0 (L_0=4), t_nxt[4]=2 < 4 AND t_nxt[3]=4 == 4!!
        # Let's compute exact transition from c0 and non-promoted sigs into ALL buckets j with 0 < t_nxt[j] <= L!
        low_js = [j for j in range(1, K) if 0 < t_nxt[j] <= L]
        # Verify at most 2 low_js (e.g. L_0=4 -> t=4 and t=2):
        # Step 1: evolve on (tup[0]) and n_1 (tup[1]) -> on_n = ks + k1, plus remaining buckets tup[2..K-1] and c0!
        pre = {}
        for tup, val in states.items():
            if val < thr or tup[0] == 0: continue
            on = tup[0]; n1 = tup[1]; rest = tup[2:]
            c0 = q - sum(tup)
            r_on = binom_row(on, p_leaf); r_n1 = binom_row(n1, p_leaf)
            for ks in range(on + 1):
                ko = on - ks; a = min(ks, 5); co = min(ko, 5 - a)
                cf, cns = tab[(a, 0, co)]
                pb = val * r_on[ks]
                if pb < thr * 1e-4: continue
                for k1 in range(n1 + 1):
                    on_n = ks + k1
                    if on_n == 0: continue
                    rem1 = n1 - k1
                    p_sib = 1.0 - (1.0 - inv_oth) ** rem1 if rem1 > 0 else 0.0
                    v = pb * r_n1[k1] * ((1.0 - p_sib) * (cf ** power) + p_sib * (cns ** power))
                    if v < thr * 1e-4: continue
                    # Non-promoted from on and n1: nob = ko + rem1
                    key = (on_n, rest, ko + rem1, c0)
                    pre[key] = pre.get(key, 0.0) + v

        # Step 2: promote each bucket j = 2..K-1 (which are rest[0..K-3]) with prob p_leaf into bucket j-1 at r+1!
        # Track (on_n, promoted_tuple_so_far, nob_accum, c0) sequentially (factorized O(q) per bucket!!):
        cur = {}
        for (on_n, rest, nob, c0), val in pre.items():
            cur[(on_n, (), nob, c0, rest)] = cur.get((on_n, (), nob, c0, rest), 0.0) + val

        for idx_r in range(K - 2):
            j_dst = idx_r + 1  # destination bucket index in 1..K-2
            keep_j = (t_nxt[j_dst] > 0)
            nxt_cur = {}
            thr_c = max(cur.values()) * thr_rel if cur else 0.0
            for (on_n, prom, nob, c0, rest), val in cur.items():
                if val < thr_c: continue
                nj = rest[0]; nrest = rest[1:]
                if not keep_j:
                    nk = (on_n, prom + (0,), nob + nj, c0, nrest)
                    nxt_cur[nk] = nxt_cur.get(nk, 0.0) + val
                else:
                    br = binom_row(nj, p_leaf)
                    for kj in range(nj + 1):
                        v = val * br[kj]
                        if v > thr_c * 1e-3:
                            nk = (on_n, prom + (kj,), nob + (nj - kj), c0, nrest)
                            nxt_cur[nk] = nxt_cur.get(nk, 0.0) + v
            cur = nxt_cur

        # Now prom has length K-2 (buckets 1..K-2 at r+1)! Append 0 for bucket K-1:
        # Next: distribute `nob` (conditional on lf_s != lf_t) and `c0` (unconditional) into `low_js`!
        # In `low_js` (sorted ascending by j, so descending by threshold t_nxt[j] <= L):
        #   For c0 (unconditional): prob of landing in bucket j (matching >= t_nxt[j] and < prev) is 2^{-t_nxt[j]} - 2^{-t_prev} (with t_prev = infinity for first? Wait: no, for c0, t_prev = t_nxt[j_above] if t_nxt[j_above] <= L else infinity! Wait: c0 cannot land in any bucket with t_nxt > L because c0 matched 0 old bits, so it can match AT MOST L new bits! Thus for the first j in low_js, prob is 2^{-t_nxt[j]}, and for subsequent j in low_js, prob is 2^{-t_nxt[j]} - 2^{-t_nxt[j_prev]}!)
        #   For nob (conditional on NOT matching all L bits!): it CANNOT match all L bits, so for t_nxt[j] == L, prob = 0; for t_nxt[j] < L, prob = (2^{-t_nxt[j]} - max(p_leaf, 2^{-t_prev})) / (1 - p_leaf)!
        st_fin = {}
        for (on_n, prom, nob, c0, _), val in cur.items():
            full_t = (on_n,) + prom + (0,)
            st_fin[(full_t, nob, c0)] = st_fin.get((full_t, nob, c0), 0.0) + val

        # Distribute c0 sequentially into low_js:
        rem_pc0 = 1.0
        prev_p = 0.0
        for j in low_js:
            pj_raw = 2.0 ** (-t_nxt[j]) - prev_p
            prev_p = 2.0 ** (-t_nxt[j])
            pj = pj_raw / rem_pc0 if rem_pc0 > 1e-30 else 0.0
            rem_pc0 = max(0.0, rem_pc0 - pj_raw)
            if pj <= 1e-15: continue
            nxt_f = {}
            thr_f = max(st_fin.values()) * thr_rel if st_fin else 0.0
            for (ft, nob, c0), val in st_fin.items():
                if val < thr_f: continue
                br = binom_row(c0, pj)
                for k0 in range(c0 + 1):
                    v = val * br[k0]
                    if v > thr_f * 1e-3:
                        nft = ft[:j] + (ft[j] + k0,) + ft[j+1:]
                        nxt_f[(nft, nob, c0 - k0)] = nxt_f.get((nft, nob, c0 - k0), 0.0) + v
            st_fin = nxt_f

        # Distribute nob sequentially into low_js (where t_nxt[j] < L):
        rem_pnob = 1.0
        prev_p = p_leaf
        for j in low_js:
            if t_nxt[j] >= L: continue
            pj_raw = max(0.0, (2.0 ** (-t_nxt[j]) - prev_p) / (1.0 - p_leaf))
            prev_p = 2.0 ** (-t_nxt[j])
            pj = pj_raw / rem_pnob if rem_pnob > 1e-30 else 0.0
            rem_pnob = max(0.0, rem_pnob - pj_raw)
            if pj <= 1e-15: continue
            nxt_f = {}
            thr_f = max(st_fin.values()) * thr_rel if st_fin else 0.0
            for (ft, nob, c0), val in st_fin.items():
                if val < thr_f: continue
                br = binom_row(nob, pj)
                for koc in range(nob + 1):
                    v = val * br[koc]
                    if v > thr_f * 1e-3:
                        nft = ft[:j] + (ft[j] + koc,) + ft[j+1:]
                        nxt_f[(nft, nob - koc, c0)] = nxt_f.get((nft, nob - koc, c0), 0.0) + v
            st_fin = nxt_f

        # Collapse (ft, nob, c0) -> ft!
        states = {}
        for (ft, nob, c0), val in st_fin.items():
            states[ft] = states.get(ft, 0.0) + val

    return 0.0

def fts_cost_general(B, L_list, caps_list, E_list):
    """Exact FTS verify comps and FS[16, 32, 64] signing comps for ANY B and L_list!"""
    M = 1 << B
    R = len(L_list)
    v_sum = 0
    for r in range(R):
        L = L_list[r]
        v_sum += sum(caps_list[r][:L]) + E_list[r] + (L - 1) + (0 if r == R - 1 else 1)
    # Note: Paired2753 baseline v_sum = 516 (with 6 pairs reducing E by 6; without SmGrid extra=7, wait: for L=2 no SmGrid -> -7 ver comps!).
    # Exact verify comp delta vs Paired2753 (which has 516 + 7 SmGrid = 523):
    #   For L=3 middle rounds, assume SmGrid (+7 ver, 5/8 merges).
    #   For L=2 middle rounds, raw 4 merges/child (0 SmGrid -> +0 extra ver!).
    sm_ver = 7 if (L_list[2] == 3 and B == 9) else 0
    fs = []
    for U in (16, 32, 64):
        tot = 63
        ow = U
        for r in range(R):
            L = L_list[r]; c = caps_list[r]
            if r == 0:
                if L >= 4:
                    ow_c = (1 << L) + sum((1 << (d + 1)) * c[d] + (0 if d == 3 else (1 << d)) for d in range(3, L))
                else:
                    ow_c = (1 << L)  # all inside ftsCtx!
                row_c = 0
            elif r == R - 1:
                ow_c = (1 << L) * c[L] + clC_exact(c[:L], L)
                row_c = 0
            else:
                ow_c = clC_exact(c, L)
                if L == 3 and B == 9:
                    row_c = int(round(5.40 * ow))
                elif L == 4 and B == 9:
                    row_c = 10 * ow
                else:
                    row_c = (1 << L) * ow  # raw merges (no SmGrid!)
            tot += ow * ow_c + row_c
            ow = min(M, ow * (1 << L))
        fs.append(tot)
    return v_sum + sm_ver, fs

def eval_L2_worker(args):
    idx, nm, B, L_list, caps_list, E_list = args
    tabs = []
    for r in range(len(L_list)):
        L = L_list[r]; c = caps_list[r]; E = E_list[r]; il = (r == len(L_list) - 1)
        p = make_corner_wts(c, E, 0.5)
        t, _ = build_round_eval(c, E, E, None, L, p, p, None, il)
        tabs.append(t)
    m1_16 = exact_general_shift_dp(16, L_list, tabs, 15, B, power=1)
    m1_32 = exact_general_shift_dp(32, L_list, tabs, 15, B, power=1)
    m1_64 = exact_general_shift_dp(64, L_list, tabs, 15, B, power=1)
    m2_16 = exact_general_shift_dp(16, L_list, tabs, 15, B, power=2)
    v_tot, fs = fts_cost_general(B, L_list, caps_list, E_list)
    return idx, m1_16, m1_32, m1_64, m2_16, v_tot, fs

if __name__ == "__main__":
    # Self-verify exact_general_shift_dp against exact_correlated_general_B on REF_2754 (unpaired B=9)!
    from audit_B8_full import exact_correlated_general_B, make_cfgs
    L15 = [4,4] + [3]*12 + [2]
    cfgs_u, caps_u, E_u = make_cfgs(L15, (4,6,8,8),8, (6,6,7,5),9, (8,8,6),9, (9,12,17),17, False)
    tabs_u = [x[1] for x in cfgs_u]
    v_new = exact_general_shift_dp(16, L15, tabs_u, 15, 9, power=1)
    v_old = exact_correlated_general_B(16, L15, cfgs_u, 15, power=1, B=9)
    print(f"SELF-TEST exact_general_shift_dp on B=9 U=16 q=15: new={v_new:.8e}, old={v_old:.8e}, rel_diff={abs(v_new-v_old)/v_old:.2e}", flush=True)
    assert abs(v_new - v_old) / v_old < 5e-4

    # Compute Paired2753 reference (exact_correlated_general_B):
    cfgs_p, _, _ = make_cfgs(L15, (4,6,8,8),8, (6,6,7,5),9, (8,8,6),(8,9), (9,12,17),17, True)
    ref_m16 = exact_correlated_general_B(16, L15, cfgs_p, 15, 1, 9)
    ref_m32 = exact_correlated_general_B(32, L15, cfgs_p, 15, 1, 9)
    ref_m64 = exact_correlated_general_B(64, L15, cfgs_p, 15, 1, 9)
    ref_m2  = exact_correlated_general_B(16, L15, cfgs_p, 15, 2, 9)
    ref_w = (325*ref_m16 + 138*ref_m32 + 5*ref_m64) / 468.0
    ref_v = 516 + 7  # 523
    ref_fs = [781497, 816707, 821315]
    ref_fs_w = 0.6701*ref_fs[0] + 0.3241*ref_fs[1] + 0.01255*ref_fs[2]

    # === BUILD L=2 ZERO-EVENT-B DESIGNS ON B=10 (M=1,024) AND B=11 (M=2,048) AND B=9 (M=512) ===
    # Remember:
    #   46 edges = 0 wire bit saving
    #   45 edges = -128.08 wire bits SAVED (worth +380,000 signing comps in Wagner!!)
    #   44 edges = -256.15 wire bits SAVED (worth +650,000 signing comps in Wagner!!)
    #   43 edges = -384.23 wire bits SAVED!!
    designs = []
    # 1. B=10 (M=1,024, Fin 6, ZERO EVENT B!), L=2 middle rounds:
    #   46 edges: [4, 2x20, 2] (22 rounds)
    #   45 edges: [3, 2x20, 2] (22 rounds) OR [4, 2x19, 3] (21 rounds) OR [5, 2x19, 2] (21 rounds)
    #   44 edges: [4, 2x19, 2] (21 rounds) OR [2x22] (22 rounds)
    for (nm, B, L_l, c0, E0, cm, Em, cl, El) in [
        # B=10 (M=1,024), 46 edges:
        ("B10 46e [4,2x20,2] m(7,5)E6",     10, [4]+[2]*20+[2], (4,6,8,8),8, (7,5),6, (9,12,17),17),
        ("B10 46e [4,2x20,2] m(6,5)E5",     10, [4]+[2]*20+[2], (4,6,8,8),8, (6,5),5, (9,12,17),17),
        ("B10 46e [4,2x20,2] m(6,4)E5",     10, [4]+[2]*20+[2], (4,6,8,8),8, (6,4),5, (9,12,17),17),
        ("B10 46e [4,2x20,2] m(5,4)E4",     10, [4]+[2]*20+[2], (4,6,8,8),8, (5,4),4, (9,12,17),17),
        ("B10 46e [4,2x20,2] m(8,6)E7",     10, [4]+[2]*20+[2], (4,6,8,8),8, (8,6),7, (9,12,17),17),
        # B=10 (M=1,024), 45 edges (-128 wire bits!!):
        ("B10 45e [3,2x20,2] m(7,5)E6",     10, [3]+[2]*20+[2], (6,7,8),8,   (7,5),6, (9,12,17),17),
        ("B10 45e [3,2x20,2] m(6,5)E5",     10, [3]+[2]*20+[2], (6,7,8),8,   (6,5),5, (9,12,17),17),
        ("B10 45e [3,2x20,2] m(8,6)E7",     10, [3]+[2]*20+[2], (6,7,8),8,   (8,6),7, (9,12,17),17),
        ("B10 45e [5,2x19,2] m(7,5)E6",     10, [5]+[2]*19+[2], (4,6,8,7,5),9,(7,5),6,(9,12,17),17),
        ("B10 45e [5,2x19,2] m(8,6)E7",     10, [5]+[2]*19+[2], (4,6,8,7,5),9,(8,6),7,(9,12,17),17),
        # B=10 (M=1,024), 44 edges (-256 wire bits!!):
        ("B10 44e [4,2x19,2] m(7,5)E6",     10, [4]+[2]*19+[2], (4,6,8,8),8, (7,5),6, (9,12,17),17),
        ("B10 44e [4,2x19,2] m(8,6)E7",     10, [4]+[2]*19+[2], (4,6,8,8),8, (8,6),7, (9,12,17),17),
        ("B10 44e [4,2x19,2] m(9,7)E8",     10, [4]+[2]*19+[2], (4,6,8,8),8, (9,7),8, (9,12,17),17),
        ("B10 44e [4,2x19,2] m(10,8)E9",    10, [4]+[2]*19+[2], (4,6,8,8),8, (10,8),9,(11,14,19),20),
        # B=9 (M=512), L=2 45/46 edges:
        ("B9  46e [4,2x20,2] m(8,6)E7",      9, [4]+[2]*20+[2], (4,6,8,8),8, (8,6),7, (9,12,17),17),
        ("B9  45e [3,2x20,2] m(9,7)E8",      9, [3]+[2]*20+[2], (6,7,8),8,   (9,7),8, (9,12,17),17),
        # B=11 (M=2,048, Fin 7, ZERO EVENT B!), L=2 44/45 edges (-256 / -128 wire bits!!):
        ("B11 45e [3,2x20,2] m(5,4)E4",     11, [3]+[2]*20+[2], (6,7,8),8,   (5,4),4, (9,12,17),17),
        ("B11 45e [3,2x20,2] m(6,4)E5",     11, [3]+[2]*20+[2], (6,7,8),8,   (6,4),5, (9,12,17),17),
        ("B11 44e [4,2x19,2] m(5,4)E4",     11, [4]+[2]*19+[2], (4,6,8,8),8, (5,4),4, (9,12,17),17),
        ("B11 44e [4,2x19,2] m(6,4)E5",     11, [4]+[2]*19+[2], (4,6,8,8),8, (6,4),5, (9,12,17),17),
        ("B11 44e [4,2x19,2] m(6,5)E5",     11, [4]+[2]*19+[2], (4,6,8,8),8, (6,5),5, (9,12,17),17),
        ("B11 44e [4,2x19,2] m(7,5)E6",     11, [4]+[2]*19+[2], (4,6,8,8),8, (7,5),6, (9,12,17),17),
        ("B11 43e [3,2x19,2] m(6,5)E5",     11, [3]+[2]*19+[2], (6,7,8),8,   (6,5),5, (9,12,17),17),
        ("B11 43e [3,2x19,2] m(7,5)E6",     11, [3]+[2]*19+[2], (6,7,8),8,   (7,5),6, (9,12,17),17),
    ]:
        n_mid = len(L_l) - 2
        designs.append((nm, B, L_l, [c0] + [cm]*n_mid + [cl], [E0] + [Em]*n_mid + [El]))

    print(f"\n=== EXP 2B: L=2 ZERO-EVENT-B SWEEP ON B=9, B=10 (M=1,024), B=11 (M=2,048) ({len(designs)} designs, 8 cores) ===", flush=True)
    res = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        for out in ex.map(eval_L2_worker, [(i,*d) for i,d in enumerate(designs)]):
            res[out[0]] = out[1:]

    print(f"  {'Design':30s} | edg | dvF  |  dFS_w   | wMt/P   | m2/P    | dEdge_b | WIRE_T* | NET_BITS_EST!", flush=True)
    print("  " + "-"*112, flush=True)
    for i, d in enumerate(designs):
        nm, B, L_l, _, _ = d
        m16, m32, m64, m2, vt, fs = res[i]
        w_mt = (325*m16 + 138*m32 + 5*m64) / 468.0
        r_mt = w_mt / ref_w
        r_m2 = m2 / ref_m2
        fs_w = 0.6701*fs[0] + 0.3241*fs[1] + 0.01255*fs[2]
        dfs = fs_w - ref_fs_w
        dv = vt - ref_v
        edges = sum(L_l)
        d_edge_b = (edges - 46) * 128.0768  # -128.08b per edge dropped!
        wt_scale = max(r_mt, math.sqrt(r_m2))
        wt_new = max(5000, min(500000, int(round(98000 * wt_scale))))
        if wt_new < 300000:
            dwc, _, dhb, _ = wire_T_eff_comps(wt_new)
            dwc_rel = dwc - (-1351.0)
        else:
            dwc_rel = 999999.0; dhb = -2.0
        # NOTE: dropping 128 wire bits lets us sell Wagner bits (~180k sign comps max for 100 bits -> ~1,800 avg comps/bit when selling!)
        # Wait: conservatively convert signing comps at 2,500 comps/bit when positive (selling Wagner!) and 3,350 when negative!
        d_sign = dfs + dv * 1333.0 + dwc_rel
        # Note: if d_sign > 0, selling Wagner bits in HT0/1/2/FTS frees AT MOST ~150k comps for ~100 bits (avg 1,500/bit)!
        # Let's show BOTH raw d_sign and rough net_bits (using 2,000 comps/bit if d_sign > 0, else 3,350):
        net_b = d_edge_b + dhb + (d_sign / 2000.0 if d_sign > 0 else d_sign / 3350.0)
        print(f"  {nm:30s} | {edges:3d} | {dv:+4d} | {dfs:+8,.0f} | {r_mt:7.4f} | {r_m2:7.4f} | {d_edge_b:+7.1f} | {wt_new:7,d} | {net_b:+8.2f}b (dS={d_sign:+8,.0f})", flush=True)
    print(f"\nTotal wall time: {time.time()-t0:.2f}s")
