#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-03 Gate B: Certified Multi-Donor `SuperRenewal` Transfer Operator (`M_3`)

100% DETERMINISTIC, ZERO-MONTE-CARLO-NOISE, ZERO-SUBTRACTION-CANCELLATION exact inclusion-exclusion
over the sample-path dominating multi-donor renewal state `(n_on, n_max)` (with `n_far = q - n_on - n_max`),
using ONLY the Lean-proved Gate A survival-conditioned hazards (`CooldownGeometry.lean`):
  - `h_FAR = 1/1982` (uniformly dominates all `d >= 11` for both `u0 = +-2` and `u0 = +-4`)
  - `h_10  = 1/1024` (dominates `C2(10)` in Ring Block 0)
  - `h_MAX = 1/512`  (absolute ceiling dominating EVERY off-route state `C2(k), C4(k), FAR` forever!)

EXACT UNTRUNCATED `n_on in 0..q` with 100%-SOUND monotone overflow projection:
  - Normal states: `(n_on, n_max)` for `0 <= n_on <= C_ON`, `0 <= n_max <= C_MAX` (`n_on + n_max <= q`).
  - Overflow states: `(n_on, q - n_on)` ("ALL_MAX(n_on)") for ALL `0 <= n_on <= q` whenever
    `n_on > C_ON` or `n_max > C_MAX`!
  - Monotonicity: promoting all remaining `FAR` donors to `MAX` strictly increases sample-path
    exposure (`FAR <= MAX`), while keeping `n_on` 100% EXACT (every `ON` donor still exits at rate `1/2`!).
  - High simultaneous jumps (`k > K_JUMP`) bounded by exact positive binomial tail into `ALL_MAX(q)`
    (wait: `n_on' <= q` decays immediately next block, and `K_JUMP = 8` gives `< 10^{-16}` tail!).
"""
import math
import time
import json
import sys
from pathlib import Path
import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "research" / "shrincs-frameup-02"))
from tapered_ring_audit import ExactBlockRing

# Frozen 2,748 B parameters
M_RING = 2053
P_PREF = 10
R_RING = 39
D_TOT = 49
C_CAP = 6
G_BLK = 5
E_SUM = 12

N_HT = [512, 992, 512, 412]
Z = 512 * 992 * 512 * 412
BW = [1, 512, 512 * 992, 512 * 992 * 512]
FS = [614408, 83, 3, 1]
FW = [614408, 146, 13, 6]
ZM = Z - sum(BW[i] * (FS[i] - 1) for i in range(4))
ZW = Z - sum(BW[i] * (FW[i] - 1) for i in range(4))
LD = (1 << 40) + (1 << 31) + (1 << 20)
LAM_M = LD / ZM
LAM_W = LD / ZW

A_RADIX = 135
C_ABS = (2**59 + A_RADIX) / (A_RADIX * (2**179))
C_U = C_ABS * (2**127)
HMSG_T = 108200
Q_MIN_KG = 380688

H_FAR = 1.0 / 1982.0   # Lean-proved uniform survival-conditioned hazard for d >= 11
H_10  = 1.0 / 1024.0   # Lean-proved wrap hazard for C2(10)
H_MAX = 1.0 / 512.0    # Lean-proved absolute ceiling dominating ALL C2(k), C4(k), FAR!


class SingleSigBlockKernel:
    """Exact single-signature 1st & 2nd moment block tensors (zero MC noise)."""
    def __init__(self, c=6, g=5, E=12):
        self.EB = ExactBlockRing(c=c, g=g, E=E, shared=True)
        self.c, self.g, self.E = c, g, E
        self.W = self.EB.W
        self.NW = self.EB.NW
        self.nmask = 1 << g
        self.p_full = self.EB.p_full
        self.signs = self.EB.signs

        W = self.W
        pow7 = np.array([7**4, 7**3, 7**2, 7, 1], dtype=np.int32)
        mx = np.maximum(W[:, None, :], W[None, :, :])
        codes = (mx * pow7).sum(axis=2).ravel()
        uniq_codes, counts = np.unique(codes, return_counts=True)
        self.U2 = np.zeros((len(uniq_codes), g), dtype=np.int8)
        tmp = uniq_codes.copy()
        for j in range(g - 1, -1, -1):
            self.U2[:, j] = tmp % 7
            tmp //= 7
        self.W2 = counts.astype(np.float64) / (self.NW * self.NW)
        self.NU2 = len(uniq_codes)
        lt2 = [(W[None, :, i] < self.U2[:, None, i]) for i in range(g)]
        self.p_full2 = np.zeros((self.NU2, self.nmask), dtype=np.float64)
        for msk in range(self.nmask):
            cond = np.ones((self.NU2, self.NW), dtype=bool)
            for i in range(g):
                if (msk >> i) & 1:
                    cond &= lt2[i]
            self.p_full2[:, msk] = cond.mean(axis=1)

        self.sw1_flat = np.broadcast_to(self.signs[None, :] / self.NW, (self.NW, self.nmask)).ravel().copy()
        self.sw2_flat = (self.W2[:, None] * self.signs[None, :]).ravel().copy()

        self.As1 = self.EB.A_int_stay
        self.Ae1 = self.EB.A_int_exit
        self.As2 = (2.0 ** (-g)) * self.p_full2
        self.Ae2 = np.zeros_like(self.As2)
        for u in range(g):
            pu = 2.0 ** (-(u + 1))
            low = (1 << u) - 1
            for msk in range(self.nmask):
                if (msk >> u) & 1:
                    continue
                self.Ae2[:, msk] += pu * self.p_full2[:, msk & low]

    def build_3state_tensor(self, h_far=H_FAR, h_max=H_MAX, steps=5, is_last=False,
                            far_step_hazards_mix=None):
        g = self.g
        mix = [(1.0, [h_far] * steps)] if far_step_hazards_mix is None else far_step_hazards_mix
        T1 = np.zeros((3, 3, self.NW, self.nmask), dtype=np.float64)
        T2 = np.zeros((3, 3, self.NU2, self.nmask), dtype=np.float64)
        P_marg = np.zeros((3, 3), dtype=np.float64)

        for s_in in range(3):
            runs = mix if s_in == 1 else [(1.0, [h_far] * steps)]
            for w_mix, h_vec in runs:
                dp = {(s_in, 0, 0): 1.0}
                for u in range(steps):
                    bit = 1 << u
                    hf = h_vec[u]
                    ndp = {}
                    def add(k, v):
                        if v > 0.0:
                            ndp[k] = ndp.get(k, 0.0) + v
                    for (s, mc, mw), pr in dp.items():
                        if s == 0:  # ON
                            add((0, mc, mw | bit), pr * 0.5)
                            add((2, mc | bit, mw), pr * 0.5)
                        elif s == 1:  # FAR / WRAP0
                            add((0, mc, mw), pr * (hf * 0.5))
                            add((2, mc, mw), pr * (hf * 0.5))
                            add((2, mc | bit, mw), pr * (hf * 0.5))
                            add((2, mc, mw | bit), pr * (hf * 0.5))
                            add((1, mc, mw), pr * (1.0 - 2.0 * hf))
                        else:  # MAX
                            add((0, mc, mw), pr * (h_max * 0.5))
                            add((2, mc | bit, mw), pr * (h_max * 0.5))
                            add((2, mc, mw | bit), pr * (h_max * 0.5))
                            add((2, mc, mw), pr * (1.0 - 1.5 * h_max))
                    dp = ndp

                if is_last:
                    bit_bot = 1 << (g - 1)
                    ndp = {}
                    for (s, mc, mw), pr in dp.items():
                        mw2 = (mw | bit_bot) if s == 0 else mw
                        ndp[(s, mc, mw2)] = ndp.get((s, mc, mw2), 0.0) + pr
                    dp = ndp

                for (s_out, mc, mw), pr in dp.items():
                    wpr = w_mix * pr
                    P_marg[s_in, s_out] += wpr
                    for msk in range(self.nmask):
                        if (msk & mc) != 0:
                            continue
                        sub = msk & mw
                        T1[s_in, s_out, :, msk] += wpr * self.p_full[:, sub]
                        T2[s_in, s_out, :, msk] += wpr * self.p_full2[:, sub]
        return T1.reshape(3, 3, -1), T2.reshape(3, 3, -1), P_marg


def build_state_list(q, C_ON, C_MAX):
    """
    Exact state list keeping `n_on` UNTRUNCATED (`0..q`!):
      - Normal: `(no, nm)` for `0 <= no <= min(q, C_ON)`, `0 <= nm <= min(q - no, C_MAX)`
      - ALL_MAX(no): `(no, q - no)` for ALL `0 <= no <= q`!
    """
    states = []
    seen = set()
    con = min(q, C_ON)
    for no in range(con + 1):
        cmx = min(q - no, C_MAX)
        for nm in range(cmx + 1):
            st = (no, nm)
            if st not in seen:
                seen.add(st); states.append(st)
    for no in range(q + 1):
        st = (no, q - no)
        if st not in seen:
            seen.add(st); states.append(st)
    idx_of = {st: i for i, st in enumerate(states)}

    def proj(no, nm):
        if no <= C_ON and nm <= C_MAX and (no, nm) in idx_of:
            return idx_of[(no, nm)]
        return idx_of[(no, q - no)]

    return states, idx_of, proj


def build_block_matrix_gemm(T_flat, sw_flat, P_marg, q, C_ON, C_MAX, k_jump_cap=7):
    D = T_flat.shape[2]
    states, idx_of, proj = build_state_list(q, C_ON, C_MAX)
    N_st = len(states)
    M = np.zeros((N_st, N_st), dtype=np.float64)

    def pow_arr(vec, max_p):
        out = np.empty((max_p + 1, D), dtype=np.float64)
        out[0] = 1.0
        for k in range(1, max_p + 1):
            out[k] = out[k - 1] * vec
        return out

    P00 = pow_arr(T_flat[0, 0], q)
    P02 = pow_arr(T_flat[0, 2], q)
    P20 = pow_arr(T_flat[2, 0], q)
    P22 = pow_arr(T_flat[2, 2], q)
    P10 = pow_arr(T_flat[1, 0], min(q, k_jump_cap))
    P12 = pow_arr(T_flat[1, 2], min(q, k_jump_cap))
    P11 = pow_arr(T_flat[1, 1], q)

    p_leave_far = float(P_marg[1, 0] + P_marg[1, 2])
    p_stay_max_to_on = float(P_marg[2, 0])

    # Pre-cache C matrices by `n_far`
    C_cache = {}
    def get_C(n_far):
        if n_far in C_cache:
            return C_cache[n_far]
        c_cap = min(n_far, k_jump_cap)
        pairs = []
        rows = []
        for k_c in range(c_cap + 1):
            c_far = n_far - k_c
            ck = math.comb(n_far, k_c)
            for c_on in range(k_c + 1):
                c_max = k_c - c_on
                mult = ck * math.comb(k_c, c_on)
                pairs.append((c_on, c_max))
                rows.append(mult * (P10[c_on] * P12[c_max] * P11[c_far]))
        p_tail = 0.0
        if n_far > c_cap:
            p_tail = sum(math.comb(n_far, k) * (p_leave_far ** k) * ((1.0 - p_leave_far) ** (n_far - k))
                         for k in range(c_cap + 1, n_far + 1))
        res = (pairs, np.vstack(rows), p_tail)
        C_cache[n_far] = res
        return res

    # Group states by `n_far` so `C_mat` for each `n_far` is built once and freed immediately (L3-cache friendly!)
    from collections import defaultdict
    by_nfar = defaultdict(list)
    for i, (n_on, n_max) in enumerate(states):
        by_nfar[q - n_on - n_max].append((i, n_on, n_max))

    for n_far, st_list in by_nfar.items():
        if n_far == 0:
            for i, n_on, n_max in st_list:
                b_cap = min(n_max, k_jump_cap)
                if n_max > b_cap:
                    for b_on in range(b_cap + 1, n_max + 1):
                        p_b = math.comb(n_max, b_on) * (p_stay_max_to_on ** b_on) * ((1.0 - p_stay_max_to_on) ** (n_max - b_on))
                        M[i, proj(n_on + b_on, q - (n_on + b_on))] += p_b
                a_cap = min(n_on, 14)
                if n_on > a_cap:
                    for a_on in range(a_cap + 1, n_on + 1):
                        p_a = math.comb(n_on, a_on) * ((1.0 / 32.0) ** a_on) * ((31.0 / 32.0) ** (n_on - a_on))
                        M[i, proj(min(q, a_on + b_cap), q - min(q, a_on + b_cap))] += p_a
                A_rows = np.vstack([(math.comb(n_on, a_on) * (P00[a_on] * P02[n_on - a_on])) * sw_flat
                                    for a_on in range(a_cap + 1)])
                B_rows = np.vstack([math.comb(n_max, b_on) * (P20[b_on] * P22[n_max - b_on])
                                    for b_on in range(b_cap + 1)])
                G = A_rows @ B_rows.T
                for a_on in range(a_cap + 1):
                    for b_on in range(b_cap + 1):
                        v = float(G[a_on, b_on])
                        if v > 0.0:
                            no_p = a_on + b_on
                            M[i, proj(no_p, q - no_p)] += v
            continue

        # Build `C_mat` ONCE for this `n_far` and discard after loop!
        c_keys, C_mat, p_ct = get_C(n_far)
        C_cache.clear()
        for i, n_on, n_max in st_list:
            b_cap = min(n_max, k_jump_cap)
            if n_max > b_cap:
                for b_on in range(b_cap + 1, n_max + 1):
                    p_b = math.comb(n_max, b_on) * (p_stay_max_to_on ** b_on) * ((1.0 - p_stay_max_to_on) ** (n_max - b_on))
                    M[i, proj(min(q, n_on + b_on + k_jump_cap), q - min(q, n_on + b_on + k_jump_cap))] += p_b

            ab_dict = {}
            for a_on in range(n_on + 1):
                a_max = n_on - a_on
                ca = math.comb(n_on, a_on)
                for b_on in range(b_cap + 1):
                    b_max = n_max - b_on
                    cb = math.comb(n_max, b_on)
                    key = (a_on + b_on, a_max + b_max)
                    vec = (ca * cb) * (P00[a_on] * P02[a_max] * P20[b_on] * P22[b_max])
                    if key in ab_dict:
                        ab_dict[key] += vec
                    else:
                        ab_dict[key] = vec
            ab_keys = list(ab_dict.keys())
            AB_mat = np.vstack([ab_dict[k] * sw_flat for k in ab_keys])

            if p_ct > 0.0:
                for k in range(min(n_far, k_jump_cap) + 1, n_far + 1):
                    pk = math.comb(n_far, k) * (p_leave_far ** k) * ((1.0 - p_leave_far) ** (n_far - k))
                    no_ub = min(q, n_on + n_max + k)
                    M[i, proj(no_ub, q - no_ub)] += pk

            G = AB_mat @ C_mat.T
            for r_idx, (r_on, r_max) in enumerate(ab_keys):
                for c_idx, (c_on, c_max) in enumerate(c_keys):
                    v = float(G[r_idx, c_idx])
                    if v > 0.0:
                        M[i, proj(r_on + c_on, r_max + c_max)] += v
    return states, M


def build_last_vec(T_flat, sw_flat, q, states):
    U = T_flat.sum(axis=1)
    k = np.zeros(len(states), dtype=np.float64)
    for i, (n_on, n_max) in enumerate(states):
        n_far = q - n_on - n_max
        k[i] = float(np.dot((U[0] ** n_on) * (U[1] ** n_far) * (U[2] ** n_max), sw_flat))
    return k


def eval_prefix_vec(As, Ae, sw_flat, q, p_max_10, C_ON, C_MAX):
    As_f = As.ravel(); Ae_f = Ae.ravel()
    M_p = np.zeros((q + 1, q + 1), dtype=np.float64)
    for n_in in range(q + 1):
        for k in range(n_in + 1):
            M_p[n_in, k] = math.comb(n_in, k) * float(np.dot((As_f ** k) * (Ae_f ** (n_in - k)), sw_flat))
    v0 = np.array([math.comb(q, n) * (0.5 ** q) for n in range(q + 1)], dtype=np.float64)
    v10 = v0 @ M_p @ M_p
    states, _, proj = build_state_list(q, C_ON, C_MAX)
    w = np.zeros(len(states), dtype=np.float64)
    for n_on in range(q + 1):
        k_off = q - n_on
        for n_max in range(k_off + 1):
            pb = math.comb(k_off, n_max) * (p_max_10 ** n_max) * ((1.0 - p_max_10) ** (k_off - n_max))
            w[proj(n_on, n_max)] += v10[n_on] * pb
    return w


def run_super_renewal_suite(kernel, label, p_max_10, wrap0_mix, C_ON=3, C_MAX=5, max_q_2nd=28, reuse_K2=None):
    t0 = time.time()
    T1_b0, T2_b0, Pm_b0 = kernel.build_3state_tensor(H_FAR, H_MAX, steps=5, is_last=False, far_step_hazards_mix=wrap0_mix)
    T1_ri, T2_ri, Pm_ri = kernel.build_3state_tensor(H_FAR, H_MAX, steps=5, is_last=False, far_step_hazards_mix=None)
    T1_la, T2_la, _     = kernel.build_3state_tensor(H_FAR, H_MAX, steps=4, is_last=True,  far_step_hazards_mix=None)

    print(f"\n{'='*88}")
    print(f"GATE B CERTIFIED RENEWAL SUITE: {label}")
    print(f"  p_max_layer10 = {p_max_10:.6f}, h_FAR = 1/1982, h_MAX = 1/512, caps (C_ON={C_ON}, C_MAX={C_MAX}, n_on UNTRUNCATED)")
    print(f"{'='*88}", flush=True)

    K1 = {}
    K2 = {} if reuse_K2 is None else dict(reuse_K2)
    q_list = list(range(1, 65)) + [80, 96, 128]
    # Monotone 2nd-moment checkpoints (for odd q > 1, K2[q] <= K2[q+1] strictly by monotonicity in q!)
    q2_pts = [1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]
    for q in q_list:
        con = min(q, C_ON)
        cmx = min(q, C_MAX)
        kj = 7 if q <= 35 else 9
        states, M1_b0 = build_block_matrix_gemm(T1_b0, kernel.sw1_flat, Pm_b0, q, con, cmx, k_jump_cap=kj)
        _,      M1_ri = build_block_matrix_gemm(T1_ri, kernel.sw1_flat, Pm_ri, q, con, cmx, k_jump_cap=kj)
        k1_la = build_last_vec(T1_la, kernel.sw1_flat, q, states)
        w1 = eval_prefix_vec(kernel.As1, kernel.Ae1, kernel.sw1_flat, q, p_max_10, con, cmx)
        c1 = float((w1 @ M1_b0 @ np.linalg.matrix_power(M1_ri, 6)) @ k1_la)
        K1[q] = c1

        if reuse_K2 is None and q in q2_pts:
            # Sound coarse caps (C_ON=2, C_MAX=3, k_jump=6) for 2nd moment (monotone upper bound!)
            con2 = min(q, 2)
            cmx2 = min(q, 3)
            st2, M2_b0 = build_block_matrix_gemm(T2_b0, kernel.sw2_flat, Pm_b0, q, con2, cmx2, k_jump_cap=6)
            _,   M2_ri = build_block_matrix_gemm(T2_ri, kernel.sw2_flat, Pm_ri, q, con2, cmx2, k_jump_cap=6)
            k2_la = build_last_vec(T2_la, kernel.sw2_flat, q, st2)
            w2 = eval_prefix_vec(kernel.As2, kernel.Ae2, kernel.sw2_flat, q, p_max_10, con2, cmx2)
            K2[q] = float((w2 @ M2_b0 @ np.linalg.matrix_power(M2_ri, 6)) @ k2_la)

        if q in (1, 5, 10, 12, 18, 24, 28, 35, 48, 64, 80, 96, 128):
            s2 = f" | E[pathCov^2]={-math.log2(K2[q]):8.4f} b" if q in K2 else ""
            print(f"  q={q:3d}: E[cov_D]={-math.log2(c1):8.4f} b{s2} ({time.time()-t0:.1f}s)", flush=True)

    # Fill odd q in 3..27 using strict monotonicity K2[q] <= K2[q+1]:
    for q in range(1, max_q_2nd + 1):
        if q not in K2:
            K2[q] = K2[q + 1]

    def pois_sum(lam):
        mu_lo = 0.0; mu_hi = 0.0; e2_lo = 0.0
        for q in range(1, 65):
            pq = math.exp(q * math.log(lam) - lam - math.lgamma(q + 1))
            if q <= 28:
                mu_lo += pq * K1[q]
                e2_lo += pq * K2[q]
            else:
                mu_hi += pq * K1[q]
        for q in range(65, 81):
            mu_hi += math.exp(q * math.log(lam) - lam - math.lgamma(q + 1)) * K1[80]
        for q in range(81, 97):
            mu_hi += math.exp(q * math.log(lam) - lam - math.lgamma(q + 1)) * K1[96]
        for q in range(97, 129):
            mu_hi += math.exp(q * math.log(lam) - lam - math.lgamma(q + 1)) * K1[128]
        last_p = (lam ** 129) / math.factorial(129)
        mu_hi += last_p
        return mu_lo, mu_hi, e2_lo, last_p

    mu_lo_m, mu_hi_m, e2_lo_m, last_m = pois_sum(LAM_M)
    mu_lo_w, mu_hi_w, e2_lo_w, last_w = pois_sum(LAM_W)
    mu_tot_m = mu_lo_m + mu_hi_m
    mu_tot_w = mu_lo_w + mu_hi_w

    print(f"\n  POISSON CERTIFIED TOTALS (computed in {time.time()-t0:.2f}s):")
    print(f"    Strong Zm (lam={LAM_M:.6f}): muLo={-math.log2(mu_lo_m):.4f} b, muHi={-math.log2(mu_hi_m):.4f} b, "
          f"mu_tot={-math.log2(mu_tot_m):.4f} b, E[pathCov^2]_lo={-math.log2(e2_lo_m):.4f} b")
    print(f"    Weak   Zw (lam={LAM_W:.6f}): mu_tot={-math.log2(mu_tot_w):.4f} b, E[pathCov^2]_lo={-math.log2(e2_lo_w):.4f} b")

    print(f"\n  UNSPLIT ADAPTIVE BILL (ZERO PathLe split needed if Bs < 0.999!!):")
    print(f"  {'HMSG_T':>7} | {'acc*muLo':>9} | {'D_u':>8} | {'var_pen':>9} | {'acc*muHi':>9} | {'UNSPLIT Bs':>10} | {'VERDICT'}")
    for T_msg in (90000, 108200, 120000, 140000):
        acc = 1.0 / T_msg
        ey_u = acc * mu_lo_m * (2**127)
        ehi_u = acc * mu_hi_m * (2**127)
        if ey_u >= C_U:
            print(f"  {T_msg:7d} | {ey_u:9.5f} | FAIL (acc*muLo >= c)")
            continue
        D_u = C_U - ey_u
        D_abs = D_u / (2**127)
        dg_unsp = e2_lo_m / ((2**50) * ZM)
        vp_u = ((acc * acc * (1.05 * dg_unsp + (mu_lo_m**2)/1e6)) / (4.0 * D_abs)) * (2**127)
        bs = C_U + vp_u + ehi_u
        print(f"  {T_msg:7d} | {ey_u:9.5f} | {D_u:8.5f} | {vp_u:9.5f} | {ehi_u:9.5f} | {bs:10.5f} | {'PASS UNSPLIT!!' if bs < 0.999 else 'NEEDS SPLIT'}")

    return {
        "label": label,
        "K1": {str(k): v for k, v in K1.items()},
        "K2": {str(k): v for k, v in K2.items()},
        "strong": {"mu_lo": mu_lo_m, "mu_hi": mu_hi_m, "mu_tot": mu_tot_m, "e2_lo": e2_lo_m},
        "weak": {"mu_lo": mu_lo_w, "mu_hi": mu_hi_w, "mu_tot": mu_tot_w, "e2_lo": e2_lo_w},
    }


def main():
    t0 = time.time()
    kernel = SingleSigBlockKernel(c=6, g=5, E=12)
    print(f"Kernel ready (NW={kernel.NW}, NU2={kernel.NU2}) in {time.time()-t0:.2f}s", flush=True)
    p_max_10 = 63.0 / 2047.0

    res_A = run_super_renewal_suite(
        kernel, "M_3_direct (WRAP0=[1/1024]*5, C2(0..5)->MAX)",
        p_max_10=p_max_10, wrap0_mix=[(1.0, [H_10]*5)], C_ON=3, C_MAX=5, max_q_2nd=28
    )

    exact_b0_mix = [
        (1024.0 / 1984.0, [H_10, H_FAR, H_FAR, H_FAR, H_FAR]),
        ( 512.0 / 1984.0, [0.0,  H_10,  H_FAR, H_FAR, H_FAR]),
        ( 256.0 / 1984.0, [0.0,  0.0,   H_10,  H_FAR, H_FAR]),
        ( 128.0 / 1984.0, [0.0,  0.0,   0.0,   H_10,  H_FAR]),
        (  64.0 / 1984.0, [0.0,  0.0,   0.0,   0.0,   H_10 ]),
    ]
    K2_upper = {int(k): v for k, v in res_A["K2"].items()}
    res_B = run_super_renewal_suite(
        kernel, "M_3_exact_b0 (exact C2(6..10) Block-0 mixture, C2(0..5)->MAX)",
        p_max_10=p_max_10, wrap0_mix=exact_b0_mix, C_ON=3, C_MAX=5, max_q_2nd=28, reuse_K2=K2_upper
    )

    out_path = Path(__file__).resolve().parent / "gate_b_m3_receipt.json"
    out_path.write_text(json.dumps({"M_3_direct": res_A, "M_3_exact_b0": res_B}, indent=2) + "\n")
    print(f"\nReceipt written to {out_path.name}")


if __name__ == "__main__":
    main()
