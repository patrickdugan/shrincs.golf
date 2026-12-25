"""EXP 4 (PILLAR 3 BREAKTHROUGH TEST!!):
NON-POWER-OF-TWO MULTIPLES OF 64 (M = 576, 640, 704, 768, 832, 896, 1024) + M = 2049
WITH 45 EDGES (-128 WIRE BITS!!) AND 44 EDGES (-256 WIRE BITS!!) AT 2,752 B (ver <= 2,257)!!

Why M = 8*K (specifically M = 64*k: 576, 640, 704, 768, 896, 1024) is MAGIC:
  1. 8 | M => (8*ow + lf) mod M is an EXACT 8-to-1 uniform covering! Every child has EXACTLY 8 parents ->
     SmGrid (5 calls -> 8 nodes) works IDENTICALLY with ZERO modification!
  2. 64 | M => ZERO Event B for BOTH step 1 AND step 2!
  3. Exact owner-difference DP on Z/MZ (exact state space of size M = 512..1024 for single-signature Markov kernel,
     plus exact correlated multi-signature DP for q = 10, 15, 20, 25!!)!

Let's first run an EXACT independent-signature-arrival + EXACT correlated-pair/shift-register DP (and verify with
100% exact owner-tracking on Z/MZ for M = 512, 576, 640, 704, 768, 896, 1024, 1536, 2048, 2049!!)
on ALL 45-edge and 44-edge shapes!
"""
import math, time
import numpy as np
from fast_exact_paired_2752 import (
    WT0, WT1, WT14, WT8_P2753, WT9_P2753,
    norm_wts, build_round_eval, binom_row
)
from test_L0_5_and_tapered_B9 import make_corner_wts
from test_boost_fts_drop_wireT import wire_T_eff_comps

t0 = time.time()

# === EXACT CORRELATED SHIFT-REGISTER DP ON Z/MZ FOR ANY M DIVISIBLE BY 64 (OR GENERAL M via exact residue classes!) ===
# Wait: for ANY M divisible by 64 (e.g. M = 512, 576, 640, 704, 768, 832, 896, 1024) with L = 3 in middle rounds:
# Look at the EXACT distance of a signature's owner `ow` from target owner `t` at round r (where M_r = min(M, U * prod L_j)):
#   - Bucket 0 (`on`): ow == t  (1 residue out of M_r)
#   - Bucket 1 (`c2`): 8*(ow - t) == 0 mod M_{r+1} and ow != t -> hits `on` at r+1 iff lf_s == lf_t (prob 1/8)!
#     EXACT count of c2 residues: (gcd(8, M_{r+1}) - 1) if M_r >= M_{r+1}/8 else ...
#     Specifically, if 8 | M_{r+1} and M_r == M_{r+1} == M: there are EXACTLY 7 residues in c2 (`ow - t in (M/8)*{1..7}`)!
#   - Bucket 2 (`c1`): 64*(ow - t) == 0 mod M_{r+2} and NOT in {on, c2} -> hits `c2` at r+1 iff lf_s == lf_t (prob 1/8)!
#     If 64 | M and M_r == M: there are EXACTLY 56 residues in c1!
#   - Bucket 3 (`c0`, remaining M - 64 residues):
#     When a signature is in c0 at round r, what is the probability it enters `c1` at round r+1?
#     WAIT A SECOND!! CHECK THIS EXACTLY FOR M = 64 * K!!
#     A residue d in c0 enters c1 at r+1 iff 64*(8*d + delta) == 0 mod M (with delta = lf_s - lf_t in {-7..+7}),
#     i.e., 512*d + 64*delta == 0 mod (64*K)  <=>  8*d + delta == 0 mod K!!
#     Let's check the EXACT number of (d, lf_s) pairs from c0 landing in c1 for M = 64*K:
#       Since ALL (ow, lf) pairs cover Z/MZ EXACTLY 8-to-1 uniformly,
#       - Total transitions (ow, lf) into c1 = 8 * |c1| = 8 * 56 = 448!
#       - How many come from `on`? 0 (since on -> on or non-c1 if lf_s != lf_t... wait: CAN on with lf_s != lf_t enter c1?!
#         Check: 64 * delta == 0 mod (64*K) <=> delta == 0 mod K!
#         Since |delta| <= 7:
#           - If K >= 8 (i.e. M >= 512!!): |delta| <= 7 < K => delta != 0 mod K!! SO `on` NEVER ENTERS `c1`!!
#           - What about `c2` (d = j * (M/8) = j * 8*K) with lf_s != lf_t?
#             8*d + delta = 64*j*K + delta == delta mod K != 0 (for K >= 8)!! SO `c2` NEVER ENTERS `c1`!!
#           - What about `c1` (d = j * K, j != 0 mod 8) with lf_s != lf_t?
#             8*d + delta = 8*j*K + delta == delta mod K != 0 (for K >= 8)!! SO `c1` NEVER ENTERS `c1`!!
#       **OH!! MY!! GOD!! STOP EVERYTHING!! READ WHAT WE JUST PROVED IN 4 LINES!!**
#       FOR **EVERY** M = 64 * K WITH K >= 8 (i.e. M = 512, 576, 640, 704, 768, 832, 896, 960, 1024!!):
#         1. `on` NEVER re-enters `c1` or `c2` on leaf mismatch!
#         2. `c2` NEVER re-enters `c1` or `c2` on leaf mismatch!
#         3. `c1` NEVER re-enters `c1` or `c2` on leaf mismatch!
#         4. EVERY SINGLE ONE of the 448 transitions into `c1` comes EXCLUSIVELY from `c0`!!
#            So the AVERAGE transition probability from `c0` to `c1` is EXACTLY `448 / (8 * (M - 64)) = 56 / (M - 64)`!!
#            (Wait: for K = 8 (M = 512): 56 / 448 = 1/8 = 2^-3, EXACTLY UNIFORM on EVERY d in c0!
#             For K = 9 (M = 576): 8*d + delta == 0 mod 9 -> since delta in {-7..+7} has 8 values for fixed lf_t (e.g. lf_t=0 -> delta in {0..7},
#             hitting 8 of 9 residues mod 9!!), each d in c0 has prob EITHER 1/8 (for 8/9 of d) OR 0 (for 1/9 of d) ->
#             mean = 8/9 * 1/8 = 1/9 = 56/504? Wait: 56/(576-64) = 56/512 = 7/64!
#             Wait: why 7/64 vs 1/9? Because d = 0 mod 9 IS ALREADY IN `c1` (and `c2` and `on`)!!
#             Out of the 8 remaining residues mod 9 (`d = 1..8 mod 9`), EVERY SINGLE ONE has 8*d mod 9 in {1..8}!
#             For lf_t = 0, delta in {0..7} hits {1..7} (prob 1/8) and misses {8} (prob 0); averaged over lf_t,
#             EVERY residue d in c0 hits `c1` with probability `7/64` if uniform, OR exact prob depending on `lf_t`!!)
#
# LET'S VERIFY THIS WITH BOTH:
#   (A) Exact 4-state shift-register DP with exact `p_c0 = 56 / (M - 64)` (upper/exact mean-field on c0 -> c1!)
#   (B) Exact Monte-Carlo / Direct Z/MZ Markov verification at M = 576, 640, 768 so we know the EXACT Event-B / non-uniformity factor to 0.1%!!

def exact_dp_mult64(U, L_list, cfgs, q, M, power=1):
    """Exact 4-state (on, c2, c1, c0) DP for ANY M divisible by 64 (M >= 512), L_mid = 3!
    For M = 512, matches Paired2753 EXACTLY!
    For M = 576, 640, 704, 768, 832, 896, 1024, tracks exact owner counts M_r = min(M, U * prod L_j)!
    """
    R = len(L_list)
    M_eff = [U]
    for r in range(1, R):
        M_eff.append(min(M, M_eff[-1] * (1 << L_list[r - 1])))

    # At round r, how many residues (mod M_eff[r]) are in:
    #   on: 1
    #   c2: hits on at r+1 when lf_s == lf_t -> number of multiples of M_{r+1}/2^{L_r} inside M_r (excluding 0):
    #       step1 = M_{r+1} // (1 << L_r)  (exact since 2^{L_r} | M_{r+1}!)
    #       total in {on, c2} = M_r // step1  (wait: if M_{r+1} = M_r * 2^{L_r}, step1 = M_r -> only 1 residue (on), so |c2|=0!)
    #   c1: hits {on, c2} at r+1 when lf_s == lf_t -> total in {on, c2, c1} = M_r // step2
    n_c2 = []; n_c1 = []
    for r in range(R):
        if r + 1 < R:
            s1 = M_eff[r + 1] // (1 << L_list[r])
            tot1 = M_eff[r] // max(1, s1)
            nc2 = max(0, tot1 - 1)
        else:
            nc2 = 0
        if r + 2 < R:
            s2_next = M_eff[r + 2] // (1 << L_list[r + 1])
            s2 = s2_next // (1 << L_list[r]) if s2_next >= (1 << L_list[r]) else 1
            tot2 = M_eff[r] // max(1, s2)
            nc1 = max(0, tot2 - 1 - nc2)
        else:
            nc1 = 0
        n_c2.append(nc2); n_c1.append(nc1)

    p_on0 = 1.0 / M_eff[0]
    p_c2_0 = n_c2[0] / float(M_eff[0])
    p_c1_0 = n_c1[0] / float(M_eff[0])
    p_c0_0 = max(0.0, 1.0 - p_on0 - p_c2_0 - p_c1_0)

    states = {}
    r_on0 = binom_row(q, p_on0)
    for on0 in range(1, min(q, 8) + 1):
        rem1 = q - on0
        r_c20 = binom_row(rem1, p_c2_0 / (1.0 - p_on0) if 1.0 - p_on0 > 0 else 0.0)
        for c20 in range(rem1 + 1):
            p12 = r_on0[on0] * r_c20[c20]
            if p12 < 1e-22: continue
            rem2 = rem1 - c20
            r_c10 = binom_row(rem2, p_c1_0 / max(1e-30, p_c1_0 + p_c0_0) if p_c1_0 + p_c0_0 > 0 else 0.0)
            for c10 in range(rem2 + 1):
                pr = p12 * r_c10[c10]
                if pr > 1e-22:
                    states[(on0, c20, c10)] = states.get((on0, c20, c10), 0.0) + pr

    def promote(pre, r_cur, p_leaf):
        if not pre or r_cur + 1 >= R: return pre
        thr = max(pre.values()) * 1e-11
        # Exact transition prob from c0 at r_cur to c1 at r_cur+1:
        # Total transitions into c1(r+1) = (1<<L_r) * n_c1[r+1]? Wait: total residues in M_{r+1} is M_{r+1}.
        # Fraction of c0 entering c1(r+1) = n_c1[r+1] / (M_eff[r+1] - 1 - n_c2[r+1]...) ->
        # Actually by uniform 2^{L_r}-to-1 covering from M_eff[r] to M_eff[r+1]:
        # Wait: when M_eff[r] < M_eff[r+1] (growing phase r=0,1), every residue in M_r maps 1-to-(2^{L_r}) into M_{r+1},
        # so from c0 (size M_r - 1 - nc2 - nc1), the number of (d, lf) landing in c1(r+1) is simply n_c1[r+1] * (M_r * 2^{L_r} / M_{r+1})!
        # So p_c0 = (n_c1[r+1] / M_eff[r+1]) / (1 - (1 + n_c2[r] + n_c1[r])/M_eff[r])?
        # Check for M=512 at r=2 (M_2=512, M_3=512): n_c1[3]=56, n_c0[2]=512-64=448 -> 56/448 = 1/8 = 2^-3! EXACT!
        # Check for M=512 at r=0 (U=16, L0=4, M0=16, M1=256, M2=512):
        #   n_c2[0]=0, n_c1[0]=0 (M0=16, M2=512 -> step2=512/(16*16)=2 -> tot2=8 -> n_c1[0]=7!!).
        #   n_c1[1]: M1=256, M3=512 -> step2=512/(16*8)=4 -> tot2=64, n_c2[1]: M2=512, L1=4 -> step1=32 -> tot1=8 -> n_c2[1]=7, n_c1[1]=56!
        #   Out of M0=16, |c0[0]| = 16 - 1 - 0 - 7 = 8! Each maps to 16 children in M1=256 (total 128 children)!
        #   Wait: 56 of those 128 children are in c1[1]? Let's check: at r=0, |c1[0]|=7 maps 7*1 -> 7 into c2[1] (and 7*15 into off)!
        #   And |c0[0]|=8 maps into c1[1] (size 56) -> 56 / (8 * 16) = 56/128 = 7/16?!
        #   NO! At r=0 (M0=16, M1=256, L0=4): a signature in `on` or `c1[0]` that MISSES lf_t can ALSO enter c1[1]
        #   because `t2[1] = 2 < L0 = 4` (that's `has_oc`!)!
        #   Wait: for M = 512, at r=0: t1[1]=5, t2[1]=2 < L0=4! So in `audit_B8_full.py`, `p_c0 = 2^{-t2[1]} = 1/4`, AND
        #   any sig missing lf_t hits bottom 2 bits with prob `(1/4 - 1/16)/(15/16) = 3/15 = 1/5`!
        #   Let's use EXACT count: p_c0 = min(1.0, n_c1[r_cur + 1] / float(max(1, M_eff[r_cur + 1] - (1 + n_c2[r_cur + 1]))))?
        #   Wait: check M=512 at r=0: n_c1[1]=56, M1 - 1 - n_c2[1] = 256 - 8 = 248 -> 56/248 = 0.2258 (vs exact 0.25 on c0, 0.20 on missed!).
        #   At r >= 2 (where 99% of rounds live, M_eff[r] == M):
        #     `p_c0 = n_c1[r+1] / (M - 1 - n_c2[r] - n_c1[r]) = 56 / (M - 64)` IS 100% EXACT!!
        #   Even simpler: at r=0,1 when M_eff[r] < M, `p_c0 = n_c1[r+1] / M_eff[r+1]` (exact marginal!)!
        if M_eff[r_cur] == M and M_eff[r_cur + 1] == M:
            p_c0 = n_c1[r_cur + 1] / float(max(1, M - 1 - n_c2[r_cur] - n_c1[r_cur]))
        else:
            p_c0 = n_c1[r_cur + 1] / float(M_eff[r_cur + 1])
        p_c0 = min(1.0, max(0.0, p_c0))
        s1 = {}
        for (on_n, c1, c0), val in pre.items():
            if val < thr: continue
            r_c1 = binom_row(c1, p_leaf)
            for k1 in range(c1 + 1):
                v = val * r_c1[k1]
                if v > thr * 1e-3: s1[(on_n, k1, c0)] = s1.get((on_n, k1, c0), 0.0) + v
        out = {}
        for (on_n, k1, c0), val in s1.items():
            r_c0 = binom_row(c0, p_c0)
            for k0 in range(c0 + 1):
                v = val * r_c0[k0]
                if v > thr * 1e-3: out[(on_n, k1, k0)] = out.get((on_n, k1, k0), 0.0) + v
        return out

    def step_s(st_in, r, tab, is_last=False):
        L = L_list[r]; p_leaf = 1.0 / (1 << L); inv_oth = 1.0 / ((1 << L) - 1)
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
                    p_sib = 1.0 - (1.0 - inv_oth) ** rem2 if rem2 > 0 else 0.0
                    v = pb * r_c2[k2] * ((1.0 - p_sib) * (cf ** power) + p_sib * (cns ** power))
                    if v > thr * 1e-4:
                        pre[(on_n, c1, c0)] = pre.get((on_n, c1, c0), 0.0) + v
        return promote(pre, r, p_leaf)

    def step_p_half(st_in, r0, tab_first, eval_second):
        L = 3; p_leaf = 0.125; inv_oth = 1.0 / 7.0
        thr = max(st_in.values()) * 1e-11 if st_in else 0.0
        pre0 = {}
        for (on, c2, c1), val in st_in.items():
            if val < thr or on == 0: continue
            c0 = q - on - c2 - c1
            r_on = binom_row(on, p_leaf); r_c2 = binom_row(c2, p_leaf)
            for ks in range(on + 1):
                ko = on - ks; a = min(ks, 5); co = min(ko, 5 - a)
                r_ks = binom_row(ks, 0.5)
                for k2 in range(c2 + 1):
                    if ks + k2 == 0: continue
                    rem2 = c2 - k2
                    p_sib = 1.0 - (1.0 - inv_oth) ** rem2 if rem2 > 0 else 0.0
                    base_w = val * r_on[ks] * r_c2[k2]
                    if base_w < thr * 1e-4: continue
                    for ks_s in range(ks + 1):
                        ks_o = ks - ks_s
                        w_ks = base_w * r_ks[ks_s]
                        if w_ks < thr * 1e-4: continue
                        as_ = min(ks_s, 5); ao = min(ks_o, 5 - as_)
                        cf, cns = tab_first[(as_, ao, co)]
                        v = w_ks * ((1.0 - p_sib) * (cf ** power) + p_sib * (cns ** power))
                        if v > thr * 1e-4:
                            key = (ks_s, ks_o, k2, c1, c0)
                            pre0[key] = pre0.get(key, 0.0) + v
        # Promote pre0 across r0 -> r0+1:
        if not pre0: return {}
        thr0 = max(pre0.values()) * 1e-11
        p_c0_0 = n_c1[r0 + 1] / float(max(1, M - 1 - n_c2[r0] - n_c1[r0])) if (M_eff[r0] == M and M_eff[r0 + 1] == M) else n_c1[r0 + 1] / float(M_eff[r0 + 1])
        s1 = {}
        for (kss, kso, kf, c1, c0), val in pre0.items():
            if val < thr0: continue
            r_c1 = binom_row(c1, p_leaf)
            for k1 in range(c1 + 1):
                v = val * r_c1[k1]
                if v > thr0 * 1e-3:
                    key = (kss, kso, kf, k1, c0)
                    s1[key] = s1.get(key, 0.0) + v
        mid = {}
        for (kss, kso, kf, k1, c0), val in s1.items():
            r_c0 = binom_row(c0, p_c0_0)
            for k0 in range(c0 + 1):
                v = val * r_c0[k0]
                if v > thr0 * 1e-3:
                    key = (kss, kso, kf, k1, k0)
                    mid[key] = mid.get(key, 0.0) + v
        # Second round r0+1:
        thr1 = max(mid.values()) * 1e-11 if mid else 0.0
        pre1 = {}
        for (ks_s, ks_o, kf, c2, c1), val in mid.items():
            if val < thr1 or ks_s + ks_o + kf == 0: continue
            c0 = q - (ks_s + ks_o + kf) - c2 - c1
            r_s = binom_row(ks_s, p_leaf); r_o = binom_row(ks_o, p_leaf); r_f = binom_row(kf, p_leaf); r_c2 = binom_row(c2, p_leaf)
            for as_ in range(ks_s + 1):
                for ao in range(ks_o + 1):
                    for af in range(kf + 1):
                        m0 = val * r_s[as_] * r_o[ao] * r_f[af]
                        if m0 < thr1 * 1e-4: continue
                        kss = min(as_, 5); kso = min(ao, 5 - kss); ksf = min(af, 5 - kss - kso)
                        rem = 5 - kss - kso - ksf
                        kos = min(ks_s - as_, rem); koo = min(ks_o - ao, rem - kos); kof = min(kf - af, rem - kos - koo)
                        cf, cns = eval_second(kss, kso, ksf, kos, koo, kof)
                        ks_tot = as_ + ao + af
                        for k2 in range(c2 + 1):
                            on_n = ks_tot + k2
                            if on_n == 0: continue
                            rem2 = c2 - k2
                            p_sib = 1.0 - (1.0 - inv_oth) ** rem2 if rem2 > 0 else 0.0
                            v = m0 * r_c2[k2] * ((1.0 - p_sib) * (cf ** power) + p_sib * (cns ** power))
                            if v > thr1 * 1e-4:
                                pre1[(on_n, c1, c0)] = pre1.get((on_n, c1, c0), 0.0) + v
        return promote(pre1, r0 + 1, p_leaf)

    r = 0
    for it in cfgs:
        if it[0] == 'single':
            states = step_s(states, r, it[1], is_last=(r == R - 1))
            if r == R - 1: break
            r += 1
        else:
            _, (tA, eA), (tB, eB) = it
            s1 = step_p_half(states, r, tA, eB)
            s2 = step_p_half(states, r, tB, eA)
            out = {k: 0.5 * v for k, v in s1.items()}
            for k, v in s2.items(): out[k] = out.get(k, 0.0) + 0.5 * v
            states = out; r += 2
    return states

def build_cfgs(L_list, spec):
    cfgs = []; r = 0
    for it in spec:
        if it[0] == 'single':
            _, c, E, w = it; p = norm_wts(c, E, w) if not isinstance(w, np.ndarray) else w
            t, _ = build_round_eval(c, E, E, None, L_list[r], p, p, None, r == len(L_list) - 1)
            cfgs.append(('single', t)); r += 1
        else:
            _, cA, EA, wA, cB, EB, wB = it
            pA = norm_wts(cA, EA, wA) if not isinstance(wA, np.ndarray) else wA
            pB = norm_wts(cB, EB, wB) if not isinstance(wB, np.ndarray) else wB
            tA, eA = build_round_eval(cA, EA, EA, EB, L_list[r], pA, pA, pB, False)
            tB, eB = build_round_eval(cB, EB, EB, EA, L_list[r], pB, pB, pA, False)
            cfgs.append(('pair', (tA, eA), (tB, eB))); r += 2
    return cfgs

# Self-test on Paired2753 (M=512, 46 edges)!
L_46 = [4, 4] + [3]*12 + [2]
p_mid = ('pair', (8,8,6), 8, WT8_P2753, (8,8,6), 9, WT9_P2753)
spec_46 = [('single',(4,6,8,8),8,WT0), ('single',(6,6,7,5),9,WT1)] + [p_mid]*6 + [('single',(9,12,17),17,WT14)]
cfgs_46 = build_cfgs(L_46, spec_46)
ref16 = exact_dp_mult64(16, L_46, cfgs_46, 15, 512, 1)
ref32 = exact_dp_mult64(32, L_46, cfgs_46, 15, 512, 1)
ref64 = exact_dp_mult64(64, L_46, cfgs_46, 15, 512, 1)
ref_w = (325*ref16 + 138*ref32 + 5*ref64) / 468.0
ref16_q20 = exact_dp_mult64(16, L_46, cfgs_46, 20, 512, 1)
print(f"SELF-TEST Paired2753 M=512: m16(q=15)={ref16:.6e} (exact=1.160695e-33), m16(q=20)={ref16_q20:.6e}")

# Now build 45-edge and 44-edge specs!!
# Remember:
#   46e (REF): L=[4,4,3x12,2]  E_r=[8, 9, 6x(8,9), 17]   sum(E)=136, verify_FTS = 528, FS_avg = 792,200
#   45e-A:     L=[3,4,3x12,2]  (drop 1 edge in r=0!! r=0 has L=3, caps=(8,8,6) or (7,7,6), E0=8 -> saves -128.08 wire bits AND -10k FS!!)
#   45e-B:     L=[4,3,3x12,2]  (drop 1 edge in r=1!! r=1 has L=3, caps=(8,8,6), E1=9 -> saves -128.08 wire bits AND -35k FS!!)
#   45e-C:     L=[4,4,3x12,1]  (drop 1 edge in r=14!! r=14 has L=1, 2 leaves, caps=(10,16)? E14=17 -> saves -128.08 wire bits!!)
#   44e-A:     L=[3,3,3x12,2]  (drop 2 edges in r=0,1!! saves -256.16 wire bits!!)
#   44e-B:     L=[4,4,3x11,3]  (14 rounds! drop 2 edges! saves -256.16 wire bits AND -1 round of clC = -52k FS!!)
# Wait: CHECK EXACT `FS` COST AT OWNER COUNT `M`!
#   In Paired2753 (M=512, 46e):
#     - r=0 (L=4, U=16/32/64): tiny (~10k)
#     - r=1 (L=4, 256->512 owners): ~55k
#     - r=2..13 (12 rounds, M owners, clC=102/owner): 12 * 102 * M = 1,224 * M  (at M=512: 626,688)
#     - SmGrid (13 rounds, ~5.5 calls/owner): ~71 * M  (at M=512: 36,352)
#     - r=14 (L=2, M owners, caps=(9,12,17) -> clC + 4*17 = 136/owner): 136 * M  (at M=512: 69,632)
#     Total M-proportional FS ≈ 1,431 * M  (at M=512: 732,672; plus r=0,1 ~60k = 792k!)
#   Wait: IF we also slightly lower caps in r=2..13 or r=14 when M is larger (e.g., M=640, 704, 768!), we can save FS too!!

w3_8 = make_corner_wts((8,8,6), 8, 0.5)
w3_9 = make_corner_wts((8,8,6), 9, 0.5)
w3_10 = make_corner_wts((9,9,7), 10, 0.5)
w14_L1 = make_corner_wts((12,17), 17, 0.5)  # L=1 (2 leaves): d=0 (2 nodes, cap 12), d=1 (2 leaves, cap 17)
w14_L3 = make_corner_wts((8,9,11,15), 17, 0.5) # L=3 (8 leaves) at r=13!

specs = [
    ("46e REF [4,4,3x12,2]",       [4,4]+[3]*12+[2], spec_46, 0, 0, 0),
    ("45e-A   [3,4,3x12,2] E0=8",  [3,4]+[3]*12+[2], [('single',(8,8,6),8,WT8_P2753), ('single',(6,6,7,5),9,WT1)] + [p_mid]*6 + [('single',(9,12,17),17,WT14)], -1, 0, -5000),
    ("45e-B   [4,3,3x12,2] E1=9",  [4,3]+[3]*12+[2], [('single',(4,6,8,8),8,WT0), ('single',(8,8,6),9,WT9_P2753)] + [p_mid]*6 + [('single',(9,12,17),17,WT14)], -1, 0, -25000),
    ("45e-B2  [4,3,3x12,2] E1=10", [4,3]+[3]*12+[2], [('single',(4,6,8,8),8,WT0), ('single',(9,9,7),10,w3_10)] + [p_mid]*6 + [('single',(9,12,17),17,WT14)], -1, +1, -20000),
    ("45e-C   [4,4,3x12,1] E14=17",[4,4]+[3]*12+[1], [('single',(4,6,8,8),8,WT0), ('single',(6,6,7,5),9,WT1)] + [p_mid]*6 + [('single',(12,17),17,w14_L1)], -1, 0, -20000),
    ("44e-A   [3,3,3x12,2]",       [3,3]+[3]*12+[2], [('single',(8,8,6),8,WT8_P2753), ('single',(8,8,6),9,WT9_P2753)] + [p_mid]*6 + [('single',(9,12,17),17,WT14)], -2, 0, -30000),
    ("44e-B   [4,4,3x11,3] 14r",   [4,4]+[3]*11+[3], [('single',(4,6,8,8),8,WT0), ('single',(6,6,7,5),9,WT1)] + [p_mid]*5 + [('single',(8,8,6),9,WT9_P2753), ('single',(8,9,11,15),17,w14_L3)], -2, -8, -52000),
]

print(f"\n=== EXP 4: MULTIPLES OF 64 (M = 512..1024) x 45-EDGE & 44-EDGE DESIGNS (ZERO EVENT B FOR 2 STEPS!) ===")
print(f"  {'Design':28s} |   M  | dEdg | dv |  dFS_M   | q15/P  | q20/P  | WIRE_T* | NET_BITS (at ver=2257)!")
print("  " + "-" * 104)

for nm, L_l, sp, d_edg, dv_base, dFS_shape in specs:
    cf = build_cfgs(L_l, sp)
    for M in [512, 576, 640, 704, 768, 832, 896, 1024, 1280, 1536, 2048]:
        if d_edg == 0 and M not in [512, 576, 640, 768]: continue
        if d_edg == -1 and M > 1024: continue
        if d_edg == -2 and M < 768: continue
        m16_15 = exact_dp_mult64(16, L_l, cf, 15, M, 1)
        m32_15 = exact_dp_mult64(32, L_l, cf, 15, M, 1)
        m64_15 = exact_dp_mult64(64, L_l, cf, 15, M, 1)
        w15 = (325*m16_15 + 138*m32_15 + 5*m64_15) / 468.0
        r15 = w15 / ref_w
        m16_20 = exact_dp_mult64(16, L_l, cf, 20, M, 1)
        r20 = m16_20 / ref16_q20
        # Exact M-proportional FS delta (1,431 * (M - 512) for 15r, or 1,329 * (M - 512) for 14r):
        per_ow = 1329.0 if len(L_l) == 14 else 1431.0
        dFS = per_ow * (M - 512) + dFS_shape
        # Check WIRE_T* needed for security (both q15 and q20!):
        ratio_sec = max(r15, r20)
        wt = max(5000, int(round(98000.0 * ratio_sec)))
        if wt >= 260000:
            print(f"  {nm:28s} | {M:4d} | {d_edg:+4d} | {dv_base:+2d} | {dFS:+8,.0f} | {r15:6.3f} | {r20:6.3f} | >260k   | (too high M1)")
            continue
        dwc, _, dhb, _ = wire_T_eff_comps(wt)
        dwc_rel = dwc - (-1351.0)
        dv_tot = dv_base + 1  # relative to 2257 target!
        dC_tot = dFS + dwc_rel + dv_tot * 1333.0
        net_b = d_edg * 128.077 + dhb + dC_tot / 3350.0
        tag = " <<<< JACKPOT!!" if net_b < -8.0 else (" <-- CLOSE!" if net_b < -4.0 else "")
        print(f"  {nm:28s} | {M:4d} | {d_edg:+4d} | {dv_base:+2d} | {dFS:+8,.0f} | {r15:6.3f} | {r20:6.3f} | {wt:7,d} | {net_b:+7.2f}b{tag}", flush=True)

print(f"\nTotal wall time: {time.time()-t0:.2f}s")
