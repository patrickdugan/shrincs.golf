#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-04 Gate A: Joint Prime Ring Width (m) & Digest Threshold (HMSG_T) Pareto Optimization

Uses the 100%-Lean-airtight, pointwise-over-B, phantom-safe 13-state two-sided sandwich cooling
unified disclosure closure operator `T_SandwichTwoON + C4_10 + ADJ1` (with sound `p_endpoint = 1.0`!):
  States (13):
    0: ON_0  (pure real ON-path, DomRel = {rON}, h_comb = 0)
    1: FAR   (cooled far, DomRel = {rFAR, rC2(>=15), rC4(>=15)}, exact sandwich [h_lo_FAR15, hFAR])
    2: S1_0  (pure real cooled-1, DomRel = {rC2(0..4)}, EXACT h = 0, h_comb = 0 -> W1)
    3: ON_W  (phantom-safe ON, DomRel = {rON, rFAR, rC2(>=0), rC4(>=10)}, h_comb = hW10)
    4: S1_W  (phantom-safe cooled-1, h = hW10, h_comb = hW10 -> W1)
    5: W1    (cooled-2, h = hW10, h_comb = hW10 -> W2)
    6: W2    (cooled-3, sandwich [w2_lo_sched[u], w2_sched[u]], h_comb = hW2_max -> FAR)
    7: C4_1  (pure real cooled-1 after C4_0 or s2 u0=+-3 combiner, EXACT h = 0 -> C4_2)
    8: C4_2  (cooled-2, h = hMAX, h_comb = hMAX -> W2)
    9: MAX   (worst-case off-path, h = hMAX, h_comb = hMAX -> MAX)
   10: ON_P  (worst-case ON-path, h_comb = hMAX)
   11: ADJ1  (boundary u=4 combiner donor s1 at +-1, exact 4-branch at v=0 -> ON_0/C2_0/C4_0, h_comb = 0)
   12: C4_1W (phantom-safe cooled-1 from C4_IN excess Delta, h = hW10, h_comb = hW10 -> C4_2)

  Exact Lean-verified two-sided sandwich (`CooldownGeometry.lean`, `RenewalTransfer.lean`):
    - Pointwise-over-B upper bound: `h_true(B, d) <= h_pm4[d]` (zero cooldown d<=9 for +-2, d<=8 for +-3/+-4/+-6)
    - Pointwise-over-B lower bound: `h_true(B, d) >= pw_h_lo(m, d) = floor(2^d/m)/2^d - bad_2hit(m, d)`
      (certifies 90.1%–92.7% of hFAR15 as pure real mass routed to ON_0/C2_0/C4_0; only excess Delta = h_hi - h_lo
      routes to phantom-safe ON_W/C2_W/C4_IN, NEVER ON_P/MAX!)
    - Exact shared-chain endpoint combination (`p_endpoint = 1.0`, ZERO `p_rev = 0.526` understatement!):
      exact 4-branch s1 combiner (u+2 join, u=4 -> ADJ1), s2 u0=+-3 -> C4_1, 1.003x h_3/h_1 certification,
      and binomial-split quadratic 2-combiner term.
    - Exact sound `p_endpoint = 1.0` per-block unified PathLe calibrated so `E[PathLe_uni] >= muLo_U`.

For every candidate (m, HMSG_T) across 14 primes m in [2053..2621] (mandatory controls m=2053, m=2411)
and 17 thresholds HMSG_T in [75000..176000]:
  1. Recomputes exact modular cooldown geometry cross-checked against exact m-state absorbing Markov chain
     for u0 in {2, 3, 4, 6} (upper AND pointwise lower bounds!).
  2. Computes BOTH exact direct (`M_dir`) AND exact unified (`M_dir + M_comb`, fire = 0) Poisson coverage
     across q = 1..64 (+ q = 80 tail) via `T_SandwichTwoON + ADJ1`.
  3. Computes sound `p_endpoint = 1.0` unified `PathLe` (calibrated so `E[PathLe] >= muLo_U`) and exact
     `B-FRAC` adaptive SUF-CMA bills (`AddBill` vs `UniBill`).
  4. Recertifies exact FTS_BUILD(m), complete `cheb4` signing MGF, wire size (2^25 & 2^26 caps),
     verify ceiling (2254), keygen (394,394), and all-2^256-message completeness fuel.
  5. Outputs full Pareto frontier receipt (`gate_a_pareto_receipt.json`) with explicit proof-status labels.
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import json
import math
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path
import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "research" / "shrincs-frameup-02"))
sys.path.insert(0, str(REPO_ROOT / "research" / "shrincs-frameup-03"))

from tapered_ring_audit import ExactBlockRing

DIR = Path(__file__).resolve().parent
F03_DIR = REPO_ROOT / "research" / "shrincs-frameup-03"

# Fixed contest & 2,748 B HT parameters (identical to FRAMEUP-03/04 Gate D verified cheb4)
SZ = 2748
BUDGET_SIGN = 3744996
BUDGET_KEYGEN = 395263
A = 135
H1 = 143
TLO = 80
P_PREF = 10
R_RING = 39
D_TOT = 49
C_CAP = 6
G_BLK = 5
E_SUM = 12
FTS_VERIFY = 464
VERIFY_CALLS = 2254
Q_CUT = 32
P_ENDPOINT = 1.0  # Sound shared-chain endpoint combination probability (NEVER p_rev = 0.526!)
H3_MULT = 1.003   # Certified upper factor covering max(h_3 / h_1) = 1.0024 across all d >= 11

Z = 512 * 992 * 512 * 412
BW = [1, 512, 512 * 992, 512 * 992 * 512]
ZM = Z - sum(BW[i] * (f - 1) for i, f in enumerate([614408, 83, 3, 1]))
ZW = Z - sum(BW[i] * (f - 1) for i, f in enumerate([614408, 146, 13, 6]))
LD = (1 << 40) + (1 << 31) + (1 << 20)
LAM_M = LD / ZM
LAM_W = LD / ZW
C_ABS = (2**59 + A) / (A * (2**179))
C_U = C_ABS * (2**127)
Q_MIN_KG = 380688
HALF_ABS = C_ABS * (2.0 ** -20 + 2.0 ** -40)
ZR_Q = Fraction(10**13 + 29613885, 10**13)


def is_prime(n):
    if n < 2:
        return False
    for k in range(2, int(n**0.5) + 1):
        if n % k == 0:
            return False
    return True


def fts_build_cost(m):
    """Exact Tapered Ring FTS build compression count (P=10, R=39, c=6, shared=True)."""
    n_reach = 1 << (P_PREF + 1)  # 2048
    pref_merges = n_reach - 2
    pref_chains = (2 * n_reach - 4) * C_CAP
    layerP_merges = n_reach
    ring_int = (R_RING - 1) * m * (C_CAP + 1)
    bot = (m + 1) // 2 + m * (2 * C_CAP + 1)
    return pref_merges + pref_chains + layerP_merges + ring_int + bot


def exact_ws_entry(cost):
    """Compute exact Next60Num ws_ok entry (cost, ip, fp, sn) and exact rational z(cost)."""
    num = 16 * cost * (1 << 14)
    k = (num + BUDGET_SIGN - 1) // BUDGET_SIGN
    ip = k >> 14
    fp = k & ((1 << 14) - 1)
    exact_val = (2.0 ** (fp / (1 << 14))) * 1e12
    sn = int(math.floor(exact_val))
    lhs = (1 << fp) * (10**12) ** (1 << 14)
    while sn ** (1 << 14) < lhs:
        sn += 1
    assert 16 * cost * (1 << 14) <= ((1 << 14) * ip + fp) * BUDGET_SIGN
    return (cost, ip, fp, sn), Fraction(sn, 10**12) * (1 << ip)


def exact_pw_h_lo(m, ring_R=R_RING):
    """
    Pointwise-over-B exact lower bound on survival-conditioned hazard Pr[U_d = +1 | surv_{<d}]
    (and identically for -1) valid for EVERY fixed target path B and EVERY starting offset
    u0 in {+-2, +-3, +-4, +-6} (proved in Lean `CooldownGeometry.exact_tail_lower_bound` +
    `cond_hazard_lower_bound_nat` + `certified_multi_prime_sandwich_lower_bounds`):
      pw_h_lo(m, d) = floor(2^d/m)/2^d - sum_{t=9}^{d-10} 2*p4[t]*(0.25*p4[rem] + 0.50*p2[rem] + 0.25*max_{k in 10..rem-1} p2[k])
    For reduced rings (m <= 2048), safely returns 0.0 (pure phantom-safe specialization).
    """
    if m <= 2048:
        return [0.0] * ring_R
    p2 = [0.0] * ring_R
    p4 = [0.0] * ring_R
    for d in range(ring_R):
        if d <= 9:
            p2[d] = 0.0
        elif d == 10:
            p2[d] = 1.0 / 1024.0
        else:
            p2[d] = ((1 << d) + m - 1) // m / float(1 << d)
        if d <= 8:
            p4[d] = 0.0
        elif d == 9:
            p4[d] = 1.0 / 512.0
        elif d == 10:
            p4[d] = 1.0 / 1024.0
        else:
            p4[d] = ((1 << d) + m - 1) // m / float(1 << d)

    pw_lo = [0.0] * ring_R
    for d in range(11, ring_R):
        lo_uncond = ((1 << d) // m) / float(1 << d)
        bad = 0.0
        for t in range(9, d - 9):
            rem = d - t - 1
            p_from_0 = max((p2[k] for k in range(10, rem)), default=0.0) if rem >= 11 else 0.0
            p_rehit = 0.25 * p4[rem] + 0.50 * p2[rem] + 0.25 * p_from_0
            bad += 2.0 * p4[t] * p_rehit
        pw_lo[d] = max(0.0, lo_uncond - bad)
    return pw_lo


def exact_cooldown_geometry(m, verify_markov=True):
    """
    Exact modular cooldown geometry for odd prime m in (2048, 3069) under continuous halving X_l = 2^(9-l) mod m:
      - Zero-cooldown windows: d <= 9 for u0=+-2; d <= 8 for u0=+-3 (s2), +-4 (shared), +-6 (outer).
      - Sharp wraparound: d=10 (<= 1/1024 for +-2), d=9 (<= 1/512 for +-3, +-4, +-6).
      - Pointwise-over-B upper bound: p_uncond(m, d) = ceil(2^d/m)/2^d, survival-conditioned h_pm2[d], h_pm4[d].
      - Pointwise-over-B lower bound: pw_h_lo(m, d) = floor(2^d/m)/2^d - bad_2hit(m, d) (90.1%-92.7% of hFAR15!).
      - Cross-checked against exact m-state absorbing Markov chain for u0 in {2, 3, 4, 6} (upper AND lower!).
    """
    assert is_prime(m) and 2048 < m < 3069
    inv2 = (m + 1) // 2

    p_pm2 = [0.0] * R_RING
    p_pm4 = [0.0] * R_RING
    for d in range(R_RING):
        if d <= 9:
            p_pm2[d] = 0.0
        elif d == 10:
            p_pm2[d] = 1.0 / 1024.0
        else:
            p_pm2[d] = ((1 << d) + m - 1) // m / float(1 << d)

        if d <= 8:
            p_pm4[d] = 0.0
        elif d == 9:
            p_pm4[d] = 1.0 / 512.0
        elif d == 10:
            p_pm4[d] = 1.0 / 1024.0
        else:
            p_pm4[d] = ((1 << d) + m - 1) // m / float(1 << d)

    h_pm2 = [0.0] * R_RING
    h_pm4 = [0.0] * R_RING
    cum2 = 0.0
    cum4 = 0.0
    for d in range(R_RING):
        s2 = 1.0 - cum2
        s4 = 1.0 - cum4
        h_pm2[d] = p_pm2[d] / s2 if p_pm2[d] > 0 else 0.0
        h_pm4[d] = p_pm4[d] / s4 if p_pm4[d] > 0 else 0.0
        cum2 += 2.0 * p_pm2[d]
        cum4 += 2.0 * p_pm4[d]

    pw_lo = exact_pw_h_lo(m, R_RING)

    max_ratio_pm2 = 0.0
    max_ratio_pm3 = 0.0
    max_ratio_pm4 = 0.0
    max_ratio_pm6 = 0.0
    min_lo_ratio = 1e9
    emp_mean_viol_pm2 = 0
    emp_mean_viol_pm4 = 0
    if verify_markov:
        idx = np.arange(m, dtype=np.int64)
        idx_p = (2 * idx + 2) % m
        idx_0 = (2 * idx) % m
        idx_m = (2 * idx - 2) % m
        for u0, h_sound, tag in [(2, h_pm2, "pm2"), (3, h_pm4, "pm3"), (4, h_pm4, "pm4"), (6, h_pm4, "pm6")]:
            dist = np.zeros(m, dtype=np.float64)
            dist[u0 % m] = 1.0
            mr = 0.0
            viols = 0
            for d in range(R_RING):
                surv = float(dist.sum())
                p_h = max(float(dist[1]), float(dist[m - 1])) / surv if surv > 0 else 0.0
                p_min = min(float(dist[1]), float(dist[m - 1])) / surv if surv > 0 else 0.0
                if p_h > 1.0 / m + 1e-12:
                    viols += 1
                if h_sound[d] == 0.0:
                    assert p_h == 0.0, f"Zero-cooldown violation at m={m}, u0={u0}, d={d}: {p_h}"
                else:
                    r = p_h / h_sound[d]
                    if r > mr:
                        mr = r
                    assert r <= 1.0 + 1e-12, f"Hazard violation at m={m}, u0={u0}, d={d}: {p_h} > {h_sound[d]}"
                if d >= 11 and pw_lo[d] > 0.0:
                    assert p_min + 1e-12 >= pw_lo[d], f"Sandwich lower violation at m={m}, u0={u0}, d={d}: {p_min} < {pw_lo[d]}"
                    min_lo_ratio = min(min_lo_ratio, p_min / pw_lo[d])
                dist[0] = 0.0; dist[1] = 0.0; dist[m - 1] = 0.0
                nd = np.zeros(m, dtype=np.float64)
                np.add.at(nd, idx_p, 0.25 * dist)
                np.add.at(nd, idx_0, 0.50 * dist)
                np.add.at(nd, idx_m, 0.25 * dist)
                dist = nd
            if tag == "pm2":
                max_ratio_pm2, emp_mean_viol_pm2 = mr, viols
            elif tag == "pm3":
                max_ratio_pm3 = mr
            elif tag == "pm4":
                max_ratio_pm4, emp_mean_viol_pm4 = mr, viols
            else:
                max_ratio_pm6 = mr

    p_pos_layer = [((1 << (11 + t)) + m - 1) // m / float(1 << (11 + t)) for t in range(R_RING + 1)]
    h_wrap10 = max(h_pm2[10], h_pm4[10])
    h_W2_steps = [max(h_pm4[10 + v:]) for v in range(5)]
    h_FAR15 = max(h_pm4[15:])
    h_lo_FAR15 = min(pw_lo[15:])
    h_FAR16 = max(h_pm4[16:])
    h_FAR14 = max(h_pm4[14:])
    h_FAR11 = max(h_pm4[11:])

    return {
        "m": m, "X0": inv2,
        "h_pm2": h_pm2, "h_pm4": h_pm4, "pw_h_lo": pw_lo,
        "h_wrap10": h_wrap10,
        "h_W2_steps": h_W2_steps,
        "h_FAR15": h_FAR15, "h_lo_FAR15": h_lo_FAR15,
        "h_FAR16": h_FAR16, "h_FAR14": h_FAR14, "h_FAR11": h_FAR11,
        "h_1024": 1.0 / 1024.0, "h_MAX": 1.0 / 512.0,
        "p_pos_layer": p_pos_layer,
        "surv38_pm2": 1.0 - cum2, "surv38_pm4": 1.0 - cum4,
        "max_markov_ratio_pm2": max_ratio_pm2,
        "max_markov_ratio_pm3": max_ratio_pm3,
        "max_markov_ratio_pm4": max_ratio_pm4,
        "max_markov_ratio_pm6": max_ratio_pm6,
        "min_sandwich_lo_ratio": min_lo_ratio if verify_markov else None,
        "emp_mean_viol_pm2": emp_mean_viol_pm2,
        "emp_mean_viol_pm4": emp_mean_viol_pm4,
    }


def compute_crec_table(m, P, R, p_rev=P_ENDPOINT, q_max=82):
    """
    Formally justified bottom-up upper-envelope recurrence bounding
      Pr[fixed node v at ring layer l = P + t is in known[l] \\ onpath[l]]
    for q independent signatures with sound endpoint probability p_rev = 1.0!
    """
    p_pos = [((1 << (P + 1 + t)) + m - 1) // m / float(1 << (P + 1 + t)) for t in range(R + 1)]
    C_rec = np.zeros((R + 1, q_max + 1), dtype=np.float64)
    P1 = np.zeros((R + 1, q_max + 1), dtype=np.float64)
    for t in range(R - 1, -1, -1):
        pt = p_pos[t]
        pt1 = p_pos[t + 1]
        for q in range(2, q_max + 1):
            p1 = q * (q - 1) * ((p_rev * pt) ** 2)
            P1[t, q] = p1
            if q == 2:
                C_rec[t, q] = min(1.0, p1)
                continue
            cd_term = 2.0 * q * (p_rev * pt) * C_rec[t + 1, q]
            cc_bridge = q * (q - 1) * (q - 2) * ((p_rev * pt1) ** 3)
            cc_deep = 2.0 * C_rec[t + 1, q] * min(1.0, q * p_rev * pt1 + C_rec[t + 1, q])
            C_rec[t, q] = min(1.0, p1 + cd_term + cc_bridge + cc_deep)
    return C_rec, P1, p_pos


def build_block_T_generic(EB, names, step_fn, end_map, steps, is_last, b0_mix=None, on_names=('ON_0', 'ON_W', 'ON_P', 'ON_F')):
    """Exact single-donor 5-step (or 4-step last) block tensor T[s_in, s_out, w, msk] & marginal Pm."""
    ns = len(names)
    D = EB.NW * (1 << EB.g)
    T = np.zeros((ns, ns, D), dtype=np.float64)
    Pm = np.zeros((ns, ns), dtype=np.float64)
    p_full_flat = EB.p_full
    NW = EB.NW
    NM = 1 << EB.g
    on_set = set(on_names)

    def run_single(start_name, h_schedule=None):
        dp = {(start_name, 0, 0): 1.0}
        for u in range(steps):
            bit = 1 << u
            ndp = {}
            def add(k, v):
                if v > 0.0:
                    ndp[k] = ndp.get(k, 0.0) + v
            hf_u = h_schedule[u] if h_schedule is not None else None
            for (st, mc, mw), pr in dp.items():
                step_fn(st, mc, mw, pr, u, steps, bit, hf_u, add)
            dp = ndp
        out_T = np.zeros((ns, NW, NM), dtype=np.float64)
        out_P = np.zeros(ns, dtype=np.float64)
        for (st, mc, mw), pr in dp.items():
            o = end_map[st]
            out_P[o] += pr
            mw_eff = (mw | (1 << (EB.g - 1))) if (is_last and st in on_set) else mw
            for msk in range(NM):
                if (msk & mc) == 0:
                    out_T[o, :, msk] += pr * p_full_flat[:, msk & mw_eff]
        return out_T.reshape(ns, D), out_P

    for i, nm in enumerate(names):
        if nm == 'FAR' and b0_mix is not None:
            for wt, sched in b0_mix:
                t_sub, p_sub = run_single('FAR', sched)
                T[i] += wt * t_sub
                Pm[i] += wt * p_sub
        else:
            T[i], Pm[i] = run_single(nm, None)
        assert abs(Pm[i].sum() - 1.0) < 1e-11, f"Mass conservation failed for {nm}: {Pm[i].sum()}"
    return T, Pm


def make_sandwich_tensors(EB, geom, ring_R=R_RING, pref_P=P_PREF):
    """
    Build exact 12-state two-sided sandwich cooling tensors `T_SandwichTwoON + ADJ1`:
      0:ON_0, 1:FAR, 2:S1_0, 3:ON_W, 4:S1_W, 5:W1, 6:W2, 7:C4_1, 8:C4_2, 9:MAX, 10:ON_P, 11:ADJ1.
    Supports both full-width primes (`m in (2048, 3069)`) and reduced rings (`pw_lo = 0` safe specialization).
    """
    pw_lo = geom.get("pw_h_lo")
    if pw_lo is None or len(pw_lo) < ring_R:
        pw_lo = exact_pw_h_lo(geom["m"], ring_R)
    hW10 = geom["h_wrap10"]
    hMAX = geom["h_MAX"]
    h_pm2 = geom["h_pm2"]
    w2_sched = geom["h_W2_steps"]
    hFAR = geom["h_FAR15"]
    h_lo_FAR15 = min(pw_lo[15:]) if len(pw_lo) > 15 else 0.0
    w2_lo_sched = [min(pw_lo[10 + v:]) if len(pw_lo) > 10 + v else 0.0 for v in range(5)]
    b1_far_sched = [max(geom["h_pm4"][11 + v:]) if len(geom["h_pm4"]) > 11 + v else hFAR for v in range(5)]
    b1_lo_sched = [min(pw_lo[11 + v:]) if len(pw_lo) > 11 + v else 0.0 for v in range(5)]
    assert h_lo_FAR15 <= hFAR + 1e-15
    for v in range(5):
        w2_lo_sched[v] = min(w2_lo_sched[v], w2_sched[v])
        b1_lo_sched[v] = min(b1_lo_sched[v], b1_far_sched[v])

    names = ['ON_0', 'FAR', 'S1_0', 'ON_W', 'S1_W', 'W1', 'W2', 'C4_1', 'C4_2', 'MAX', 'ON_P', 'ADJ1', 'C4_1W']
    D = EB.NW * (1 << EB.g)
    NW, NM = EB.NW, 1 << EB.g
    p_full_flat = EB.p_full
    end_map = {
        'ON_0': 0, 'FAR': 1, 'C2_0': 2, 'S1_0': 5,
        'ON_W': 3, 'C2_W': 4, 'S1_W': 5,
        'W1': 6, 'W2': 1,
        'C4_0': 7, 'C4_IN': 12, 'C4_1': 8, 'C4_1W': 8, 'C4_2': 6,
        'MAX': 9, 'ON_P': 10,
    }
    ON_SET = ('ON_0', 'ON_W', 'ON_P')

    def add_sandwich_hit(add, mc, mw, pr, bit, h_lo, h_hi, stay_st):
        delta = h_hi - h_lo
        if h_lo > 0.0:
            add(('ON_0', mc, mw),       pr * (h_lo * 0.5))
            add(('C2_0', mc, mw),       pr * (h_lo * 0.5))
            add(('C2_0', mc | bit, mw), pr * (h_lo * 0.5))
            add(('C4_0', mc, mw | bit), pr * (h_lo * 0.5))
        if delta > 0.0:
            add(('ON_W',  mc, mw),       pr * (delta * 0.5))
            add(('C2_W',  mc, mw),       pr * (delta * 0.5))
            add(('C2_W',  mc | bit, mw), pr * (delta * 0.5))
            add(('C4_IN', mc, mw | bit), pr * (delta * 0.5))
        add((stay_st, mc, mw), pr * (1.0 - 2.0 * h_hi))

    is_full = (geom["m"] > 2048 and pref_P >= 6)

    def make_step(b0_mode=False, b1_mode=False):
        def step(st, mc, mw, pr, u, steps, bit, hf, add):
            if st == 'ON_0':
                add(('ON_0', mc, mw | bit), pr * 0.5)
                add(('C2_0', mc | bit, mw), pr * 0.5)
            elif st == 'C2_0':
                if is_full:
                    add(('C2_0', mc, mw), pr)
                else:
                    add_sandwich_hit(add, mc, mw, pr, bit, 0.0, hW10, 'C2_0')
            elif st == 'C4_0':
                if is_full:
                    add(('C4_0', mc, mw), pr)
                else:
                    add_sandwich_hit(add, mc, mw, pr, bit, 0.0, hW10, 'C4_0')
            elif st == 'S1_0':
                if is_full:
                    add(('S1_0', mc, mw), pr)
                else:
                    add_sandwich_hit(add, mc, mw, pr, bit, 0.0, hW10, 'S1_0')
            elif st == 'ON_W':
                add(('ON_W', mc, mw | bit), pr * (0.5 - hW10 * 0.5))
                add(('ON_P', mc, mw | bit), pr * (hW10 * 0.5))
                add(('C2_W', mc | bit, mw), pr * 0.5)
            elif st == 'ON_P':
                add(('ON_P', mc, mw | bit), pr * 0.5)
                add(('MAX',  mc | bit, mw), pr * 0.5)
            elif st == 'ADJ1':
                assert u == 0
                add(('ON_0', mc, mw),       pr * 0.25)
                add(('C2_0', mc | bit, mw), pr * 0.25)
                add(('C4_0', mc, mw | bit), pr * 0.25)
                add(('C2_0', mc, mw),       pr * 0.25)
            elif st == 'FAR':
                if b0_mode and hf is not None:
                    h_lo, h_hi = hf
                elif b1_mode:
                    h_lo, h_hi = b1_lo_sched[u], b1_far_sched[u]
                else:
                    h_lo, h_hi = h_lo_FAR15, hFAR
                add_sandwich_hit(add, mc, mw, pr, bit, h_lo, h_hi, 'FAR')
            elif st == 'C2_W':
                add_sandwich_hit(add, mc, mw, pr, bit, 0.0, hW10, 'C2_W')
            elif st == 'S1_W':
                if b0_mode and is_full:
                    h = 0.0 if u < 4 else hW10
                else:
                    h = hW10
                add_sandwich_hit(add, mc, mw, pr, bit, 0.0, h, 'S1_W')
            elif st == 'W1':
                add_sandwich_hit(add, mc, mw, pr, bit, 0.0, hW10, 'W1')
            elif st == 'W2':
                add_sandwich_hit(add, mc, mw, pr, bit, w2_lo_sched[u], w2_sched[u], 'W2')
            elif st == 'C4_IN':
                h = hW10
                add(('ON_P',  mc, mw),       pr * (h * 0.5))
                add(('MAX',   mc, mw),       pr * (h * 0.5))
                add(('MAX',   mc | bit, mw), pr * (h * 0.5))
                add(('MAX',   mc, mw | bit), pr * (h * 0.5))
                add(('C4_IN', mc, mw),       pr * (1.0 - 2.0 * h))
            elif st == 'C4_1':
                if is_full:
                    add(('C4_1', mc, mw), pr)
                else:
                    h = hW10
                    add(('ON_P', mc, mw),       pr * (h * 0.5))
                    add(('MAX',  mc, mw),       pr * (h * 0.5))
                    add(('MAX',  mc | bit, mw), pr * (h * 0.5))
                    add(('MAX',  mc, mw | bit), pr * (h * 0.5))
                    add(('C4_1', mc, mw),       pr * (1.0 - 2.0 * h))
            elif st == 'C4_1W':
                h = hW10
                add(('ON_P',  mc, mw),       pr * (h * 0.5))
                add(('MAX',   mc, mw),       pr * (h * 0.5))
                add(('MAX',   mc | bit, mw), pr * (h * 0.5))
                add(('MAX',   mc, mw | bit), pr * (h * 0.5))
                add(('C4_1W', mc, mw),       pr * (1.0 - 2.0 * h))
            elif st == 'C4_2':
                h = hMAX
                add(('ON_P', mc, mw),       pr * (h * 0.5))
                add(('MAX',  mc, mw),       pr * (h * 0.5))
                add(('MAX',  mc | bit, mw), pr * (h * 0.5))
                add(('MAX',  mc, mw | bit), pr * (h * 0.5))
                add(('C4_2', mc, mw),       pr * (1.0 - 2.0 * h))
            else:  # MAX
                h = hMAX
                add(('ON_P', mc, mw),       pr * (h * 0.5))
                add(('MAX',  mc, mw),       pr * (h * 0.5))
                add(('MAX',  mc | bit, mw), pr * (h * 0.5))
                add(('MAX',  mc, mw | bit), pr * (h * 0.5))
                add(('MAX',  mc, mw),       pr * (1.0 - 2.0 * h))
        return step

    def build_s1_comb(u, steps, is_last):
        if u == steps - 1:
            assert not is_last
            return {11: np.ones(D, dtype=np.float64)}
        bit1 = 1 << (u + 1)
        dp = {('ON_0', 0, 0): 0.25, ('C2_0', bit1, 0): 0.25, ('C4_0', 0, bit1): 0.25, ('C2_0', 0, 0): 0.25}
        for v in range(u + 2, steps):
            bit = 1 << v; ndp = {}
            def add(k, val):
                if val > 0.0: ndp[k] = ndp.get(k, 0.0) + val
            for (st, mc, mw), pr in dp.items():
                if st == 'ON_0':
                    add(('ON_0', mc, mw | bit), pr * 0.5)
                    add(('C2_0', mc | bit, mw), pr * 0.5)
                elif is_full:
                    add((st, mc, mw), pr)
                else:
                    add_sandwich_hit(add, mc, mw, pr, bit, 0.0, hW10, st)
            dp = ndp
        out = {}
        for (st, mc, mw), pr in dp.items():
            o = end_map[st]
            mw_eff = (mw | (1 << (EB.g - 1))) if (is_last and st in ON_SET) else mw
            arr = out.get(o)
            if arr is None:
                arr = np.zeros((NW, NM), dtype=np.float64)
                out[o] = arr
            for msk in range(NM):
                if (msk & mc) == 0:
                    arr[:, msk] += pr * p_full_flat[:, msk & mw_eff]
        return {o: v.ravel() for o, v in out.items()}

    if is_full:
        b0_mix = [
            (1024.0 / 1984.0, [(pw_lo[10 + u], h_pm2[10 + u]) for u in range(5)]),
            ( 512.0 / 1984.0, [(pw_lo[ 9 + u], h_pm2[ 9 + u]) for u in range(5)]),
            ( 256.0 / 1984.0, [(pw_lo[ 8 + u], h_pm2[ 8 + u]) for u in range(5)]),
            ( 128.0 / 1984.0, [(pw_lo[ 7 + u], h_pm2[ 7 + u]) for u in range(5)]),
            (  64.0 / 1984.0, [(pw_lo[ 6 + u], h_pm2[ 6 + u]) for u in range(5)]),
        ]
    else:
        b0_mix = [(1.0, [(0.0, hFAR) for _ in range(EB.g)])]

    T_b0, Pm_b0 = build_block_T_generic(EB, names, make_step(b0_mode=True), end_map, EB.g, False, b0_mix=b0_mix, on_names=ON_SET)
    T_b1, Pm_b1 = build_block_T_generic(EB, names, make_step(b1_mode=True), end_map, EB.g, False, on_names=ON_SET)
    T_ri, Pm_ri = build_block_T_generic(EB, names, make_step(),             end_map, EB.g, False, on_names=ON_SET)
    T_la, Pm_la = build_block_T_generic(EB, names, make_step(),             end_map, EB.g - 1, True, on_names=ON_SET)

    return {
        "d_far": 15, "hFAR": hFAR, "h_lo_FAR15": h_lo_FAR15, "hW10": hW10,
        "w2_sched": w2_sched, "b1_far_sched": b1_far_sched,
        "hW2_max": max(w2_sched), "hB1_max": max(b1_far_sched),
        "T_b0": (T_b0, Pm_b0), "T_b1": (T_b1, Pm_b1), "T_ri": (T_ri, Pm_ri), "T_la": (T_la, Pm_la),
        "s1_int": [build_s1_comb(u, EB.g, False) for u in range(EB.g)],
        "s1_las": [build_s1_comb(u, EB.g - 1, True) for u in range(EB.g - 2)],
    }


_LOSS_COMP_CACHE = {}


def _get_lossless_comp(EB):
    """Exact algebraic equivalence compression of (w, msk) -> (rep_idx, mult):
    two indices (w1, msk) and (w2, msk) with identical coordinates on bits in msk have
    bit-identical values in every tensor T[s_in, s_out, w, msk] and every weight sw[w, msk].
    For (c=6, g=5, E=12), compresses D = 38,080 -> D_comp = 10,536 (3.61x exact speedup!)."""
    key = (EB.c, EB.g, EB.E, EB.NW)
    res = _LOSS_COMP_CACHE.get(key)
    if res is not None:
        return res
    NM = 1 << EB.g
    rep_map = {}
    reps = []
    mults = []
    for wi in range(EB.NW):
        w = EB.W[wi]
        base = wi * NM
        for msk in range(NM):
            k = (msk, tuple(int(w[u]) for u in range(EB.g) if (msk >> u) & 1))
            cid = rep_map.get(k)
            if cid is None:
                rep_map[k] = len(reps)
                reps.append(base + msk)
                mults.append(1.0)
            else:
                mults[cid] += 1.0
    res = (np.array(reps, dtype=np.int32), np.array(mults, dtype=np.float64))
    _LOSS_COMP_CACHE[key] = res
    return res


def eval_sandwich_q(EB, geom, C_rec, P1, tens, q, K_ON=4, k_jump=5,
                    ring_R=R_RING, pref_P=P_PREF, return_mats=False):
    """
    Evaluate BOTH exact direct (`cov_dir`) AND exact unified (`cov_uni`, fire = 0) coverage at load `q`
    under the 100%-sound, 100%-phantom-safe 13-state `T_SandwichTwoON + C4_10 + ADJ1` operator (`p_endpoint = 1.0`).
    12-slot state tuple (FAR implicit = q - sum):
      (no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W)
    """
    NM = 1 << EB.g
    rep_idx, comp_mult = _get_lossless_comp(EB)
    D = len(rep_idx)
    sw1_full = np.broadcast_to(EB.signs[None, :] / EB.NW, (EB.NW, NM)).ravel().copy()
    sw_free_full = [
        np.broadcast_to((EB.signs * np.array([1.0 if (msk & (1 << u)) == 0 else 0.0 for msk in range(NM)]))[None, :] / EB.NW,
                        (EB.NW, NM)).ravel().copy()
        for u in range(EB.g)
    ]
    sw1 = sw1_full[rep_idx] * comp_mult
    sw_free = [swf[rep_idx] * comp_mult for swf in sw_free_full]
    sw_free2_sum = sum(
        np.broadcast_to((EB.signs * np.array([1.0 if (msk & ((1 << u1) | (1 << u2))) == 0 else 0.0 for msk in range(NM)]))[None, :] / EB.NW,
                        (EB.NW, NM)).ravel()[rep_idx] * comp_mult
        for u1 in range(EB.g) for u2 in range(u1 + 1, EB.g)
    )
    sw_free2_sum_la = sum(
        np.broadcast_to((EB.signs * np.array([1.0 if (msk & ((1 << u1) | (1 << u2))) == 0 else 0.0 for msk in range(NM)]))[None, :] / EB.NW,
                        (EB.NW, NM)).ravel()[rep_idx] * comp_mult
        for u1 in range(EB.g - 2) for u2 in range(u1 + 1, EB.g - 1)
    )

    hFAR = tens["hFAR"]; hW10 = tens["hW10"]; hMAX = geom["h_MAX"]
    hW2_max = tens["hW2_max"]; hB1_max = tens["hB1_max"]
    p_b0_max = max(geom["p_pos_layer"][t] for t in range(1, min(EB.g + 1, len(geom["p_pos_layer"]))))
    h_b0_comb = p_b0_max / max(1e-9, 1.0 - 2.0 * EB.g * p_b0_max)
    (T_b0_f, Pm_b0), (T_b1_f, Pm_b1), (T_ri_f, Pm_ri), (T_la_f, Pm_la) = tens["T_b0"], tens["T_b1"], tens["T_ri"], tens["T_la"]
    T_b0 = np.ascontiguousarray(T_b0_f[:, :, rep_idx])
    T_b1 = np.ascontiguousarray(T_b1_f[:, :, rep_idx])
    T_ri = np.ascontiguousarray(T_ri_f[:, :, rep_idx])
    T_la = np.ascontiguousarray(T_la_f[:, :, rep_idx])
    slot_of = {0: 0, 3: 1, 2: 2, 4: 3, 5: 4, 6: 5, 7: 6, 8: 7, 9: 8, 10: 9, 11: 10, 12: 11}

    comb_map = {}
    for u in range(EB.g):
        swf = sw_free[u]
        for o1, vec1 in tens["s1_int"][u].items():
            d = [0] * 12; d[slot_of[o1]] += 1; d[6] += 1
            dt = tuple(d)
            if dt in comb_map: comb_map[dt] += vec1[rep_idx] * swf
            else: comb_map[dt] = vec1[rep_idx] * swf
    comb_deltas = list(comb_map.keys())
    comb_vecs = np.vstack([comb_map[k] for k in comb_deltas])
    comb_la_vec = sum(sum(v[rep_idx] for v in tens["s1_las"][u].values()) * sw_free[u] for u in range(EB.g - 2)) if EB.g >= 3 else np.zeros(D)

    kon = min(K_ON, 2) if q > 40 else (min(K_ON, 3) if q > 20 else K_ON)
    use_t2 = (q <= 36)
    use_t2_cool = (q <= 32)
    use_adj = (q <= 36)
    PURE_W2_CAP = 5 if q <= 32 else (2 if q <= 36 else 1)
    PURE_S_CAP = 6 if q <= 36 else 2
    PURE_W1_CAP = 6 if q <= 36 else 2
    PURE_TOT_CAP = 8 if q <= 36 else 2
    MIX_S_CAP = 4 if q <= 36 else 2
    NSW_T2_CAP = min(10, q) if use_t2 else 0
    NC_NO_CAP = min(2, kon); NC_NS_CAP = min(8, q) if use_t2_cool else (min(4, q) if use_t2 else min(2, q)); NC_CAP = 2 if q <= 36 else 1
    NM_CAP = min(10, q) if q <= 36 else 8

    states = []; seen = set()
    def add_st(st):
        if st not in seen: seen.add(st); states.append(st)

    for no0 in range(min(q, kon) + 1):
        rem = min(q - no0, PURE_W2_CAP)
        for ns0 in range(rem + 1):
            for nw1 in range(rem - ns0 + 1):
                for nw2 in range(rem - ns0 - nw1 + 1):
                    add_st((no0, 0, ns0, 0, nw1, nw2, 0, 0, 0, 0, 0, 0))
    for no0 in range(min(q, kon) + 1):
        rem = min(q - no0, PURE_TOT_CAP)
        for ns0 in range(min(rem, PURE_S_CAP) + 1):
            for nw1 in range(min(rem - ns0, PURE_W1_CAP) + 1):
                add_st((no0, 0, ns0, 0, nw1, 0, 0, 0, 0, 0, 0, 0))
    for no0 in range(min(q, kon) + 1):
        for noW in range(min(q - no0, kon - no0, 2) + 1):
            rem = min(q - no0 - noW, MIX_S_CAP)
            for ns0 in range(rem + 1):
                for nsW in range(rem - ns0 + 1):
                    if noW == 0 and nsW == 0: continue
                    add_st((no0, noW, ns0, nsW, 0, 0, 0, 0, 0, 0, 0, 0))
    if use_t2_cool:
        for noW in range(min(q, 2) + 1):
            rem = min(q - noW, 7)
            for nsW in range(min(rem, 4) + 1):
                for nw1 in range(min(rem - nsW, 4) + 1):
                    for nw2 in range(min(rem - nsW - nw1, 3) + 1):
                        add_st((0, noW, 0, nsW, nw1, nw2, 0, 0, 0, 0, 0, 0))
    if use_t2:
        for noW in range(min(q, kon) + 1):
            for nsW in range(min(NSW_T2_CAP, q - noW) + 1):
                add_st((0, noW, 0, nsW, 0, 0, 0, 0, 0, 0, 0, 0))
    for no0 in range(min(q, NC_NO_CAP) + 1):
        for ns0 in range(min(q - no0, 4 if use_t2_cool else (3 if use_t2 else 1)) + 1):
            rem_c = min(NC_CAP, q - no0 - ns0)
            for nc1 in range(rem_c + 1):
                for nc2 in range(rem_c - nc1 + 1):
                    if nc1 + nc2 == 0: continue
                    add_st((no0, 0, ns0, 0, 0, 0, nc1, nc2, 0, 0, 0, 0))
    for noW in range(min(q, NC_NO_CAP) + 1):
        for nsW in range(min(q - noW, NC_NS_CAP) + 1):
            rem_c = min(NC_CAP, q - noW - nsW)
            for nc1 in range(rem_c + 1):
                for nc2 in range(rem_c - nc1 + 1):
                    if nc1 + nc2 == 0: continue
                    add_st((0, noW, 0, nsW, 0, 0, nc1, nc2, 0, 0, 0, 0))
                    if nc1 > 0:
                        add_st((0, noW, 0, nsW, 0, 0, 0, nc2, 0, 0, 0, nc1))
    if use_adj and q >= 1:
        for no0 in range(min(q - 1, 2) + 1):
            for ns0 in range(min(q - 1 - no0, 2) + 1):
                for nc1 in range(min(q - 1 - no0 - ns0, 1) + 1):
                    add_st((no0, 0, ns0, 0, 0, 0, nc1, 0, 0, 0, 1, 0))
        adj_sw_cap = 6 if use_t2_cool else 2
        for noW in range(min(q - 1, 2) + 1):
            for nsW in range(min(q - 1 - noW, adj_sw_cap) + 1):
                for nc1 in range(min(q - 1 - noW - nsW, 1) + 1):
                    add_st((0, noW, 0, nsW, 0, 0, nc1, 0, 0, 0, 1, 0))
                    if nc1 > 0:
                        add_st((0, noW, 0, nsW, 0, 0, 0, 0, 0, 0, 1, nc1))
    for noP in range(min(q, kon + 1) + 1):
        for nm in range(min(NM_CAP, q - noP) + 1):
            add_st((0, 0, 0, 0, 0, 0, 0, 0, nm, noP, 0, 0))
    if use_adj and q >= 1:
        for noP in range(min(q - 1, 2) + 1):
            for nm in range(min(q - 1 - noP, 4) + 1):
                add_st((0, 0, 0, 0, 0, 0, 0, 0, nm, noP, 1, 0))
    for noP in range(q + 1):
        add_st((0, 0, 0, 0, 0, 0, 0, 0, q - noP, noP, 0, 0))
    idx_of = {st: i for i, st in enumerate(states)}; N_st = len(states)

    def proj_tup(no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W):
        st = (no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W)
        if st in idx_of: return st
        if not use_adj and nadj > 0: noP += nadj; nadj = 0
        elif nadj >= 2: noP += (nadj - 1); nadj = 1
        tot_on_w = no0 + noW
        tot_s_all = ns0 + nsW + nw1 + nw2
        tot_c1 = nc1 + nc1W
        tot_c = tot_c1 + nc2
        if nm == 0 and noP == 0:
            if nadj == 0 and tot_c == 0:
                if noW == 0 and nsW == 0 and no0 <= kon:
                    if tot_s_all <= PURE_W2_CAP:
                        return (no0, 0, ns0, 0, nw1, nw2, 0, 0, 0, 0, 0, 0)
                    w1_f = nw1 + nw2  # W2 <= W1 (DomLe!)
                    if ns0 <= PURE_S_CAP and w1_f <= PURE_W1_CAP and (ns0 + w1_f) <= PURE_TOT_CAP:
                        return (no0, 0, ns0, 0, w1_f, 0, 0, 0, 0, 0, 0, 0)
                if use_t2_cool and tot_on_w <= 2 and ns0 == 0 and nsW <= 4 and nw1 <= 4 and nw2 <= 3 and tot_s_all <= 7:
                    return (0, tot_on_w, 0, nsW, nw1, nw2, 0, 0, 0, 0, 0, 0)
                if tot_on_w <= kon and noW <= 2 and tot_s_all <= MIX_S_CAP:
                    sW_f = nsW + nw1 + nw2  # W1, W2 <= S1_W (DomLe!)
                    if noW == 0 and sW_f == 0:
                        if ns0 <= PURE_S_CAP:
                            return (no0, 0, ns0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
                    else:
                        return (no0, noW, ns0, sW_f, 0, 0, 0, 0, 0, 0, 0, 0)
                if use_t2_cool and tot_on_w <= 2 and (ns0 + nsW) <= 4 and nw1 <= 4 and nw2 <= 3 and tot_s_all <= 7:
                    return (0, tot_on_w, 0, ns0 + nsW, nw1, nw2, 0, 0, 0, 0, 0, 0)
                if use_t2_cool and tot_on_w <= 2 and (ns0 + nsW) <= 4 and (nw1 + nw2) <= 4 and tot_s_all <= 7:
                    return (0, tot_on_w, 0, ns0 + nsW, nw1 + nw2, 0, 0, 0, 0, 0, 0, 0)
                if use_t2 and tot_on_w <= kon and tot_s_all <= NSW_T2_CAP:
                    return (0, tot_on_w, 0, tot_s_all, 0, 0, 0, 0, 0, 0, 0, 0)
            elif nadj == 0 and tot_c >= 1 and tot_c <= NC_CAP and tot_on_w <= NC_NO_CAP:
                if nc1W == 0 and noW == 0 and nsW == 0 and nw1 == 0 and nw2 == 0 and ns0 <= (4 if use_t2_cool else (3 if use_t2 else 1)):
                    return (no0, 0, ns0, 0, 0, 0, nc1, nc2, 0, 0, 0, 0)
                if tot_s_all <= NC_NS_CAP:
                    if nc1W == 0:
                        return (0, tot_on_w, 0, tot_s_all, 0, 0, nc1, nc2, 0, 0, 0, 0)
                    return (0, tot_on_w, 0, tot_s_all, 0, 0, 0, nc2, 0, 0, 0, tot_c1)
            elif nadj == 1 and nc2 == 0 and tot_c1 <= 1 and tot_on_w <= 2 and tot_s_all <= (6 if use_t2_cool else 2):
                if nc1W == 0 and noW == 0 and nsW == 0 and nw1 == 0 and nw2 == 0 and ns0 <= 2:
                    return (no0, 0, ns0, 0, 0, 0, nc1, 0, 0, 0, 1, 0)
                if nc1W == 0:
                    return (0, tot_on_w, 0, tot_s_all, 0, 0, nc1, 0, 0, 0, 1, 0)
                return (0, tot_on_w, 0, tot_s_all, 0, 0, 0, 0, 0, 0, 1, tot_c1)
        tot_on = tot_on_w + noP; tot_m = tot_s_all + tot_c + nm
        st3 = (0, 0, 0, 0, 0, 0, 0, 0, tot_m, tot_on, nadj, 0)
        if st3 in idx_of: return st3
        tot_on2 = min(q, tot_on + nadj)
        st3b = (0, 0, 0, 0, 0, 0, 0, 0, tot_m, tot_on2, 0, 0)
        if st3b in idx_of: return st3b
        return (0, 0, 0, 0, 0, 0, 0, 0, q - tot_on2, tot_on2, 0, 0)

    def proj(*args):
        return idx_of[proj_tup(*args)]

    def collapse_key(nk):
        return proj_tup(*nk)

    is_full = (geom["m"] > 2048 and pref_P >= 6)
    h_s10_comb = 0.0 if is_full else hW10
    # Both dS1_0 (u0=+-2, d<=9) and dC4_1 (u0 in {+-3,+-4,+-6}, d<=8) have ZERO combiner hazard by CooldownGeometry.zero_cooldown_pm2_and_outer & zero_cooldown_c4_outer!
    h_st_ri = np.array([0.0, hFAR,      h_s10_comb, hW10, hW10, hW10, hW2_max, h_s10_comb, hMAX, hMAX, hMAX, 0.0, hW10]) * H3_MULT
    h_st_b1 = np.array([0.0, hB1_max,   h_s10_comb, hW10, hW10, hW10, hW2_max, h_s10_comb, hMAX, hMAX, hMAX, 0.0, hW10]) * H3_MULT
    h_st_b0 = np.array([0.0, h_b0_comb, h_s10_comb, hW10, hW10, hW10, hW2_max, h_s10_comb, hMAX, hMAX, hMAX, 0.0, hW10]) * H3_MULT

    def pair_hsum(st_tup, mode):
        no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W = st_tup
        nf = q - sum(st_tup)
        hv = h_st_b0 if mode == "b0" else (h_st_b1 if mode == "b1" else h_st_ri)
        cnts = np.array([no0, nf, ns0, noW, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W], dtype=np.float64)
        s1 = float(np.dot(cnts, hv)); s2 = float(np.dot(cnts, hv * hv))
        return max(0.0, s1 * s1 - s2)

    def drop2(st_tup):
        no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W = st_tup
        nf = q - sum(st_tup)
        arr = [nf, ns0, nw2, nw1, nsW, nc1, nc1W, nc2, nm, no0, noW, nadj, noP]
        rem = 2
        for k in range(13):
            t = min(arr[k], rem); arr[k] -= t; rem -= t
            if rem == 0: break
        return (arr[9], arr[10], arr[1], arr[4], arr[3], arr[2], arr[5], arr[7], arr[8], arr[12], arr[11], arr[6], arr[0])

    def build_blk_batch(T_nonfar, Pm_nonfar, far_specs):
        n_sp = len(far_specs)
        M_dirs = [np.zeros((N_st, N_st), dtype=np.float64) for _ in range(n_sp)]
        M_combs = [np.zeros((N_st, N_st), dtype=np.float64) for _ in range(n_sp)]
        def pow_arr(v, mp):
            out = np.empty((mp + 1, D), dtype=np.float64); out[0] = 1.0
            for k in range(1, mp + 1): out[k] = out[k - 1] * v
            return out
        P_onP_stay = pow_arr(T_nonfar[10, 10], q); P_onP_max = pow_arr(T_nonfar[10, 9], q)
        P_max_onP  = pow_arr(T_nonfar[9, 10], q);  P_max_stay = pow_arr(T_nonfar[9, 9], q)
        P_sW_w1 = pow_arr(T_nonfar[4, 5], q)
        other_sW = [o for o in range(13) if o != 5 and Pm_nonfar[4, o] > 0.0]
        P_sW_oth = {o: pow_arr(T_nonfar[4, o], 4) for o in other_sW}
        p_sW_leave = float(1.0 - Pm_nonfar[4, 5])
        p_sW_ogl = float(Pm_nonfar[4, 0] + Pm_nonfar[4, 3] + Pm_nonfar[4, 10]) / p_sW_leave if p_sW_leave > 0 else 0.0
        P_w1_w2 = pow_arr(T_nonfar[5, 6], q)
        other_w1 = [o for o in range(13) if o != 6 and Pm_nonfar[5, o] > 0.0]
        P_w1_oth = {o: pow_arr(T_nonfar[5, o], 4) for o in other_w1}
        p_w1_leave = float(1.0 - Pm_nonfar[5, 6])
        p_w1_ogl = float(Pm_nonfar[5, 0] + Pm_nonfar[5, 3] + Pm_nonfar[5, 10]) / p_w1_leave if p_w1_leave > 0 else 0.0
        P_w2_far = pow_arr(T_nonfar[6, 1], q)
        other_w2 = [o for o in range(13) if o != 1 and Pm_nonfar[6, o] > 0.0]
        P_w2_oth = {o: pow_arr(T_nonfar[6, o], 4) for o in other_w2}
        p_w2_leave = float(1.0 - Pm_nonfar[6, 1])
        p_w2_ogl = float(Pm_nonfar[6, 0] + Pm_nonfar[6, 3] + Pm_nonfar[6, 10]) / p_w2_leave if p_w2_leave > 0 else 0.0
        p_max_onP = float(Pm_nonfar[9, 10]); p_onP_stay = float(Pm_nonfar[10, 10])

        M_cache = {}
        def get_m(s_in, cnt):
            key = (s_in, cnt)
            if key in M_cache: return M_cache[key]
            if s_in == 2 and Pm_nonfar[2, 5] > 1.0 - 1e-12:
                nk = [0] * 12; nk[4] = cnt
                d = {collapse_key(tuple(nk)): pow_arr(T_nonfar[2, 5], cnt)[cnt]}
                M_cache[key] = d; return d
            if s_in == 7 and Pm_nonfar[7, 8] > 1.0 - 1e-12:
                nk = [0] * 12; nk[7] = cnt
                d = {collapse_key(tuple(nk)): pow_arr(T_nonfar[7, 8], cnt)[cnt]}
                M_cache[key] = d; return d
            if s_in in (4, 5, 6) and cnt > 3:
                P_st_arr, oth_list, P_oth_map, st_slot = (
                    (P_sW_w1, other_sW, P_sW_oth, 4) if s_in == 4 else
                    ((P_w1_w2, other_w1, P_w1_oth, 5) if s_in == 5 else (P_w2_far, other_w2, P_w2_oth, None))
                )
                d = {}; kl_cap = min(cnt, 4)
                for kl in range(kl_cap + 1):
                    cm_kl = math.comb(cnt, kl); v_st = P_st_arr[cnt - kl]
                    def ew(io, rem, ct, cm, cv):
                        if io == len(oth_list):
                            if rem == 0:
                                nk = list(ct)
                                if st_slot is not None: nk[st_slot] += (cnt - kl)
                                ck = collapse_key(tuple(nk)); v = cm * cv
                                if ck in d: d[ck] += v
                                else: d[ck] = v
                            return
                        o = oth_list[io]; cr = [rem] if io == len(oth_list) - 1 else range(rem + 1)
                        for c0 in cr:
                            nk = list(ct)
                            if o in slot_of: nk[slot_of[o]] += c0
                            ew(io + 1, rem - c0, tuple(nk), cm * math.comb(rem, c0), cv * P_oth_map[o][c0] if c0 > 0 else cv)
                    ew(0, kl, (0,) * 12, cm_kl, v_st)
                M_cache[key] = d; return d
            outs = [o for o in range(13) if Pm_nonfar[s_in, o] > 0.0]
            P_s = {o: pow_arr(T_nonfar[s_in, o], cnt) for o in outs}
            d = {}
            def enum(io, rem, ct, cm, cv):
                if io == len(outs):
                    if rem == 0:
                        ck = collapse_key(ct); v = cm * cv
                        if ck in d: d[ck] += v
                        else: d[ck] = v
                    return
                o = outs[io]; cr = [rem] if io == len(outs) - 1 else range(rem + 1)
                for c0 in cr:
                    nk = list(ct)
                    if o in slot_of: nk[slot_of[o]] += c0
                    enum(io + 1, rem - c0, tuple(nk), cm * math.comb(rem, c0), cv * P_s[o][c0] if c0 > 0 else cv)
            enum(0, cnt, (0,) * 12, 1, np.ones(D))
            M_cache[key] = d; return d

        ab_cache = {}
        def get_ab(tup12):
            if tup12 in ab_cache: return ab_cache[tup12]
            no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W = tup12
            if no0 == 0 and noW == 0 and ns0 == 0 and nsW == 0 and nw1 == 0 and nw2 == 0 and nc1 == 0 and nc2 == 0 and nadj == 0 and nc1W == 0:
                a_cap = min(noP, 7); b_cap = min(nm, 5); d = {}
                for ao in range(a_cap + 1):
                    ca = math.comb(noP, ao)
                    for bo in range(b_cap + 1):
                        cb = math.comb(nm, bo)
                        k = (0, 0, 0, 0, 0, 0, 0, 0, (noP - ao) + (nm - bo), ao + bo, 0, 0)
                        v = (ca * cb) * (P_onP_stay[ao] * P_onP_max[noP - ao] * P_max_onP[bo] * P_max_stay[nm - bo])
                        if k in d: d[k] += v
                        else: d[k] = v
                ab_cache[tup12] = d; return d
            if nadj == 1:
                base_d = get_ab((no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, 0, nc1W))
                adj_d = get_m(11, 1); nxt = {}
                for k1, v1 in base_d.items():
                    for k2, v2 in adj_d.items():
                        nk = collapse_key(tuple(k1[j] + k2[j] for j in range(12)))
                        prod = v1 * v2
                        if nk in nxt: nxt[nk] += prod
                        else: nxt[nk] = prod
                ab_cache[tup12] = nxt; return nxt
            cur = {(0,) * 12: np.ones(D)}
            for s_in, cnt in ((0, no0), (3, noW), (2, ns0), (4, nsW), (5, nw1), (6, nw2), (7, nc1), (12, nc1W), (8, nc2), (9, nm), (10, noP)):
                if cnt == 0: continue
                d2 = get_m(s_in, cnt); nxt = {}
                for k1, v1 in cur.items():
                    for k2, v2 in d2.items():
                        nk = collapse_key(tuple(k1[j] + k2[j] for j in range(12)))
                        prod = v1 * v2
                        if nk in nxt: nxt[nk] += prod
                        else: nxt[nk] = prod
                cur = nxt
            ab_cache[tup12] = cur; return cur

        sp_prep = []
        for T_f, Pm_f, mode, casc_mult, ar in far_specs:
            P11 = pow_arr(T_f[1, 1], q)
            p_leave1 = float(1.0 - Pm_f[1, 1])
            p_ogl = float(Pm_f[1, 0] + Pm_f[1, 3] + Pm_f[1, 10]) / p_leave1 if p_leave1 > 0 else 0.0
            other1 = [o for o in range(13) if o != 1 and Pm_f[1, o] > 0.0]
            P_oth = {o: pow_arr(T_f[1, o], k_jump) for o in other1}
            base_by_kl = {}
            for kl in range(k_jump + 1):
                bd = {}
                def enum_o(io, rem, ct, cm, cv):
                    if io == len(other1):
                        if rem == 0:
                            ck = collapse_key(ct); v = cm * cv
                            if ck in bd: bd[ck] += v
                            else: bd[ck] = v
                        return
                    o = other1[io]; cr = [rem] if io == len(other1) - 1 else range(rem + 1)
                    for cnt in cr:
                        nk = list(ct)
                        if o in slot_of: nk[slot_of[o]] += cnt
                        enum_o(io + 1, rem - cnt, tuple(nk), cm * math.comb(rem, cnt), cv * P_oth[o][cnt] if cnt > 0 else cv)
                enum_o(0, kl, (0,) * 12, 1, np.ones(D))
                bk = list(bd.keys())
                base_by_kl[kl] = (bk, np.vstack([bd[k] for k in bk]))

            kc_max = min(k_jump, 4)
            comb_by_kl = {}
            for kl in range(kc_max + 1):
                bk, bm = base_by_kl[kl]
                cd = {}
                for fi, fk in enumerate(bk):
                    fv = bm[fi]
                    for ci, dt in enumerate(comb_deltas):
                        nk = collapse_key(tuple(fk[j] + dt[j] for j in range(12)))
                        prod = fv * comb_vecs[ci]
                        if nk in cd: cd[nk] += prod
                        else: cd[nk] = prod
                ck_l = list(cd.keys()); cM = np.vstack([cd[k] for k in ck_l])
                comb_by_kl[kl] = (ck_l, cM)
            U_tot = T_f.sum(axis=1)
            sp_prep.append((P11, p_leave1, p_ogl, base_by_kl, comb_by_kl, U_tot, mode, casc_mult, ar))

        proj_row_cache = {}
        ck_id_map = {}
        def get_ck_id(ck_list):
            kt = tuple(ck_list)
            cid = ck_id_map.get(kt)
            if cid is None:
                cid = len(ck_id_map)
                ck_id_map[kt] = cid
            return cid
        def get_dest_row(cid, ck_list, rk):
            key = (cid, rk)
            row = proj_row_cache.get(key)
            if row is None:
                r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11 = rk
                row = np.array([
                    proj(r0 + c[0], r1 + c[1], r2 + c[2], r3 + c[3], r4 + c[4], r5 + c[5],
                         r6 + c[6], r7 + c[7], r8 + c[8], r9 + c[9], r10 + c[10], r11 + c[11])
                    for c in ck_list
                ], dtype=np.int32)
                proj_row_cache[key] = row
            return row

        by_nf = defaultdict(list)
        for i, st in enumerate(states):
            if all(sp[4] is not None and not sp[4][i] for sp in far_specs): continue
            by_nf[q - sum(st)].append((i, st))
        for nf, slist in by_nf.items():
            c_cap = min(nf, k_jump)
            cb_by_sp = []
            for sp_idx, (P11, p_leave1, p_ogl, base_by_kl, comb_by_kl, U_tot, mode, casc_mult, ar) in enumerate(sp_prep):
                merged = {}
                for kl in range(c_cap + 1):
                    bk, bm = base_by_kl[kl]
                    vals = bm * (math.comb(nf, kl) * P11[nf - kl] * sw1)[None, :]
                    for ik, k in enumerate(bk):
                        if k in merged: merged[k] += vals[ik]
                        else: merged[k] = vals[ik].copy()
                ck_all = list(merged.keys())
                cid = get_ck_id(ck_all)
                cb_by_sp.append((cid, ck_all, np.vstack([merged[k] for k in ck_all]).T))
            for b0_i in range(0, len(slist), 16):
                sub_list = slist[b0_i:b0_i + 16]
                chunks = []; meta = []; rp = 0
                for i, st_tup in sub_list:
                    no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W = st_tup
                    for sp_idx, (P11, p_leave1, p_ogl, base_by_kl, comb_by_kl, U_tot, mode, casc_mult, ar) in enumerate(sp_prep):
                        if ar is not None and not ar[i]: continue
                        Md = M_dirs[sp_idx]
                        if nf > c_cap:
                            s_hot = ns0 + nsW + nw1 + nw2 + nc1 + nc1W + nc2 + nm; s_on = no0 + noW + noP + nadj
                            ex_on = {0: 1.0}
                            for ce, pe in ((s_on, p_onP_stay), (s_hot, p_max_onP)):
                                if ce == 0: continue
                                nex = {}
                                for a0, pa0 in ex_on.items():
                                    if pa0 < 1e-35: continue
                                    for a1 in range(min(ce, 10) + 1):
                                        p1 = math.comb(ce, a1) * (pe**a1) * ((1 - pe)**(ce - a1))
                                        if p1 < 1e-35: break
                                        nex[a0 + a1] = nex.get(a0 + a1, 0.0) + pa0 * p1
                                ex_on = nex
                            for k in range(c_cap + 1, nf + 1):
                                pk = math.comb(nf, k) * (p_leave1**k) * ((1 - p_leave1)**(nf - k))
                                if pk < 1e-35: break
                                for k_on in range(k + 1):
                                    pko = pk * math.comb(k, k_on) * (p_ogl**k_on) * ((1 - p_ogl)**(k - k_on))
                                    if pko < 1e-38: break
                                    for e_on, peo in ex_on.items():
                                        no_ub = min(q, e_on + k_on)
                                        Md[i, proj(0, 0, 0, 0, 0, 0, 0, 0, q - no_ub, no_ub, 0, 0)] += pko * peo
                        if no0 == 0 and noW == 0 and ns0 == 0 and nsW == 0 and nw1 == 0 and nw2 == 0 and nc1 == 0 and nc2 == 0 and nadj == 0 and nc1W == 0:
                            a_cap = min(noP, 7); b_cap = min(nm, 5)
                            if noP > a_cap:
                                for ao in range(a_cap + 1, noP + 1):
                                    pa = math.comb(noP, ao) * (p_onP_stay**ao) * ((1 - p_onP_stay)**(noP - ao))
                                    no_ub = min(q, ao + b_cap + c_cap)
                                    Md[i, proj(0, 0, 0, 0, 0, 0, 0, 0, q - no_ub, no_ub, 0, 0)] += pa
                            if nm > b_cap:
                                for bo in range(b_cap + 1, nm + 1):
                                    pb = math.comb(nm, bo) * (p_max_onP**bo) * ((1 - p_max_onP)**(nm - bo))
                                    no_ub = min(q, a_cap + bo + c_cap)
                                    Md[i, proj(0, 0, 0, 0, 0, 0, 0, 0, q - no_ub, no_ub, 0, 0)] += pb
                        if nsW > 4:
                            for kl in range(5, nsW + 1):
                                pkl = math.comb(nsW, kl) * (p_sW_leave**kl) * ((1 - p_sW_leave)**(nsW - kl))
                                if pkl < 1e-35: break
                                for ko in range(kl + 1):
                                    no_ub = min(q, no0 + noW + ko + c_cap)
                                    Md[i, proj(0, 0, 0, 0, 0, 0, 0, 0, q - no_ub, no_ub, 0, 0)] += pkl * math.comb(kl, ko) * (p_sW_ogl**ko) * ((1 - p_sW_ogl)**(kl - ko))
                        if nw1 > 4:
                            for kl in range(5, nw1 + 1):
                                pkl = math.comb(nw1, kl) * (p_w1_leave**kl) * ((1 - p_w1_leave)**(nw1 - kl))
                                if pkl < 1e-35: break
                                for ko in range(kl + 1):
                                    no_ub = min(q, no0 + noW + ko + c_cap)
                                    Md[i, proj(0, 0, 0, 0, 0, 0, 0, 0, q - no_ub, no_ub, 0, 0)] += pkl * math.comb(kl, ko) * (p_w1_ogl**ko) * ((1 - p_w1_ogl)**(kl - ko))
                        if nw2 > 4:
                            for kl in range(5, nw2 + 1):
                                pkl = math.comb(nw2, kl) * (p_w2_leave**kl) * ((1 - p_w2_leave)**(nw2 - kl))
                                if pkl < 1e-35: break
                                for ko in range(kl + 1):
                                    no_ub = min(q, no0 + noW + ko + c_cap)
                                    Md[i, proj(0, 0, 0, 0, 0, 0, 0, 0, q - no_ub, no_ub, 0, 0)] += pkl * math.comb(kl, ko) * (p_w2_ogl**ko) * ((1 - p_w2_ogl)**(kl - ko))
                    ab_d = get_ab(st_tup); ab_k = list(ab_d.keys())
                    chunks.append(np.vstack([ab_d[k] for k in ab_k]))
                    meta.append((i, rp, ab_k)); rp += len(ab_k)
                AB_big = np.vstack(chunks)
                for sp_idx, (P11, p_leave1, p_ogl, base_by_kl, comb_by_kl, U_tot, mode, casc_mult, ar) in enumerate(sp_prep):
                    cid, ck_all, CB_T = cb_by_sp[sp_idx]
                    G_big = AB_big @ CB_T
                    Md = M_dirs[sp_idx]
                    for i, r0, ab_k in meta:
                        if ar is not None and not ar[i]: continue
                        G = G_big[r0:r0 + len(ab_k)]
                        dest_mat = np.vstack([get_dest_row(cid, ck_all, rk) for rk in ab_k])
                        Md[i] += np.bincount(dest_mat.ravel(), weights=np.maximum(G, 0.0).ravel(), minlength=N_st)

        if q >= 2:
            by_rnf = defaultdict(list)
            for i, st_tup in enumerate(states):
                if all(sp[4] is not None and not sp[4][i] for sp in far_specs): continue
                r_all = drop2(st_tup)
                by_rnf[r_all[12]].append((i, st_tup, r_all[:12]))
            for r_nf, rlist in by_rnf.items():
                kc_r = min(r_nf, min(k_jump, 4))
                comb_cb_by_sp = []
                for sp_idx, (P11, p_leave1, p_ogl, base_by_kl, comb_by_kl, U_tot, mode, casc_mult, ar) in enumerate(sp_prep):
                    merged = {}
                    for kl in range(kc_r + 1):
                        ck0, cM0 = comb_by_kl[kl]
                        vals = cM0 * (math.comb(r_nf, kl) * P11[r_nf - kl])[None, :]
                        for ik, k in enumerate(ck0):
                            if k in merged: merged[k] += vals[ik]
                            else: merged[k] = vals[ik].copy()
                    ck_l = list(merged.keys())
                    cid = get_ck_id(ck_l)
                    pt_rnf = sum(math.comb(r_nf, k) * (p_leave1**k) * ((1 - p_leave1)**(r_nf - k)) for k in range(kc_r + 1, r_nf + 1)) if r_nf > kc_r else 0.0
                    comb_cb_by_sp.append((cid, ck_l, np.vstack([merged[k] for k in ck_l]).T, pt_rnf))
                for b0_i in range(0, len(rlist), 16):
                    sub_rlist = rlist[b0_i:b0_i + 16]
                    chunks = []; meta = []; rp = 0
                    for i, st_tup, rem12 in sub_rlist:
                        ab_d = get_ab(rem12); ab_k = list(ab_d.keys())
                        chunks.append(np.vstack([ab_d[k] for k in ab_k]))
                        meta.append((i, st_tup, rem12, rp, ab_k)); rp += len(ab_k)
                    AB_big = np.vstack(chunks)
                    for sp_idx, (P11, p_leave1, p_ogl, base_by_kl, comb_by_kl, U_tot, mode, casc_mult, ar) in enumerate(sp_prep):
                        cid, ck_l, CCB_T, pt_rnf = comb_cb_by_sp[sp_idx]
                        G_big = AB_big @ CCB_T
                        Mc = M_combs[sp_idx]
                        for i, st_tup, rem12, r0, ab_k in meta:
                            if ar is not None and not ar[i]: continue
                            p_comb = casc_mult * pair_hsum(st_tup, mode)
                            G = G_big[r0:r0 + len(ab_k)]
                            dest_mat = np.vstack([get_dest_row(cid, ck_l, rk) for rk in ab_k])
                            Mc[i] += p_comb * np.bincount(dest_mat.ravel(), weights=np.maximum(G, 0.0).ravel(), minlength=N_st)
                            pt_extra = pt_rnf
                            if rem12[3] > 4:
                                pt_extra += sum(math.comb(rem12[3], k) * (p_sW_leave**k) * ((1 - p_sW_leave)**(rem12[3] - k)) for k in range(5, rem12[3] + 1))
                            if rem12[4] > 4:
                                pt_extra += sum(math.comb(rem12[4], k) * (p_w1_leave**k) * ((1 - p_w1_leave)**(rem12[4] - k)) for k in range(5, rem12[4] + 1))
                            if rem12[5] > 4:
                                pt_extra += sum(math.comb(rem12[5], k) * (p_w2_leave**k) * ((1 - p_w2_leave)**(rem12[5] - k)) for k in range(5, rem12[5] + 1))
                            if pt_extra > 1e-35:
                                no_ub = min(q, rem12[0] + rem12[1] + rem12[9] + rem12[10] + 4)
                                Mc[i, proj(0, 0, 0, 0, 0, 0, 0, 0, q - no_ub, no_ub, 0, 0)] += (float(EB.g) * p_comb) * pt_extra
                            r0c, r1c, r2c, r3c, r4c, r5c, r6c, r7c, r8c, r9c, r10c, r11c = rem12
                            v_m = ((U_tot[0]**r0c) * (U_tot[1]**r_nf) * (U_tot[2]**r2c) * (U_tot[3]**r1c) *
                                   (U_tot[4]**r3c) * (U_tot[5]**r4c) * (U_tot[6]**r5c) * (U_tot[7]**r6c) *
                                   (U_tot[8]**r7c) * (U_tot[9]**(r8c + 2)) * (U_tot[10]**r9c) * (U_tot[11]**r10c) * (U_tot[12]**r11c))
                            val_m = float(np.dot(v_m, sw_free2_sum))
                            if val_m > 0.0 and p_comb > 0.0:
                                rem_hot = r2c + r3c + r4c + r5c + r6c + r7c + r8c + r11c
                                rem_on = r0c + r1c + r9c + r10c
                                w_2c = (p_comb ** 2) * val_m
                                r_far_rem = max(0, r_nf - 2)
                                p_stay_all = (1.0 - p_leave1) ** r_far_rem
                                p_lv1 = r_far_rem * p_leave1 * ((1.0 - p_leave1) ** max(0, r_far_rem - 1)) if r_far_rem >= 1 else 0.0
                                p_lv2p = max(0.0, 1.0 - p_stay_all - p_lv1)
                                for j_on, pj in ((0, 9.0 / 16.0), (1, 6.0 / 16.0), (2, 1.0 / 16.0)):
                                    on_base = min(q, rem_on + j_on)
                                    nm_base = min(q - on_base, rem_hot + (4 - j_on))
                                    Mc[i, proj(0, 0, 0, 0, 0, 0, 0, 0, nm_base, on_base, 0, 0)] += w_2c * pj * p_stay_all
                                    if p_lv1 > 0:
                                        on1 = min(q, on_base + 1)
                                        Mc[i, proj(0, 0, 0, 0, 0, 0, 0, 0, min(q - on1, nm_base), on1, 0, 0)] += w_2c * pj * p_lv1 * p_ogl
                                        Mc[i, proj(0, 0, 0, 0, 0, 0, 0, 0, min(q - on_base, nm_base + 1), on_base, 0, 0)] += w_2c * pj * p_lv1 * (1.0 - p_ogl)
                                    if p_lv2p > 0:
                                        on2 = min(q, on_base + 2)
                                        Mc[i, proj(0, 0, 0, 0, 0, 0, 0, 0, q - on2, on2, 0, 0)] += w_2c * pj * p_lv2p
        ab_cache.clear(); M_cache.clear()
        return M_dirs, M_combs

    casc_b0 = max((C_rec[t, q] / P1[t, q] if P1[t, q] > 0 else 1.0) for t in range(min(EB.g, ring_R))) if q >= 2 else 1.0
    casc_ri = max((C_rec[t, q] / P1[t, q] if P1[t, q] > 0 else 1.0) for t in range(ring_R)) if q >= 2 else 1.0
    U_la = T_la.sum(axis=1)
    k_la_d = np.zeros(N_st); k_la_c = np.zeros(N_st)
    for i, st in enumerate(states):
        no0, noW, ns0, nsW, nw1, nw2, nc1, nc2, nm, noP, nadj, nc1W = st; nf = q - sum(st)
        k_la_d[i] = float(np.dot((U_la[0]**no0) * (U_la[1]**nf) * (U_la[2]**ns0) * (U_la[3]**noW) * (U_la[4]**nsW) *
                                 (U_la[5]**nw1) * (U_la[6]**nw2) * (U_la[7]**nc1) * (U_la[8]**nc2) * (U_la[9]**nm) *
                                 (U_la[10]**noP) * (U_la[11]**nadj) * (U_la[12]**nc1W), sw1))
        if q >= 2:
            p_comb = casc_ri * pair_hsum(st, "ri")
            r_all = drop2(st); r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r_nf = r_all
            vr = ((U_la[0]**r0) * (U_la[1]**r_nf) * (U_la[2]**r2) * (U_la[3]**r1) * (U_la[4]**r3) * (U_la[5]**r4) *
                  (U_la[6]**r5) * (U_la[7]**r6) * (U_la[8]**r7) * (U_la[9]**r8) * (U_la[10]**r9) * (U_la[11]**r10) * (U_la[12]**r11))
            k_la_c[i] = p_comb * float(np.dot(vr, comb_la_vec)) + (p_comb**2) * float(np.dot(vr * (U_la[9]**2), sw_free2_sum_la))

    As1 = EB.A_int_stay.ravel(); Ae1 = EB.A_int_exit.ravel()
    M_p = np.zeros((q + 1, q + 1)); M_p_l9 = np.zeros((q + 1, q + 1)); M_p_fa = np.zeros((q + 1, q + 1))
    sw_fa = sum(sw_free_full) / float(EB.g)
    for ni in range(q + 1):
        for k in range(ni + 1):
            c_nk = math.comb(ni, k); vec = (As1**k) * (Ae1**(ni - k))
            M_p[ni, k] = c_nk * float(np.dot(vec, sw1_full))
            M_p_l9[ni, k] = c_nk * float(np.dot(vec, sw_free_full[EB.g - 1]))
            M_p_fa[ni, k] = c_nk * float(np.dot(vec, sw_fa))
    v0 = np.array([math.comb(q, n) * (0.5**q) for n in range(q + 1)])
    n_pref_blks = pref_P // EB.g
    v10 = v0.copy()
    for _ in range(n_pref_blks):
        v10 = v10 @ M_p

    n_reach = 1 << (pref_P + 1)
    if is_full:
        p_s0 = 31.0 / float(n_reach - 1)
        p_sW = 32.0 / float(n_reach - 1)
        p_f = 1.0 - p_s0 - p_sW
    else:
        p_s0 = 0.0
        p_sW = 1.0
        p_f = 0.0
    w_init = np.zeros(N_st)
    for no in range(q + 1):
        if v10[no] == 0.0: continue
        ko = q - no
        for ns0 in range(ko + 1):
            c1 = math.comb(ko, ns0) * (p_s0 ** ns0)
            if c1 * v10[no] < 1e-38: break
            for nsW in range(ko - ns0 + 1):
                pr = v10[no] * c1 * math.comb(ko - ns0, nsW) * (p_sW ** nsW) * (p_f ** (ko - ns0 - nsW))
                if pr > 0.0:
                    w_init[proj(no, 0, ns0, nsW, 0, 0, 0, 0, 0, 0, 0, 0)] += pr
    w_uni = w_init.copy()
    if q >= 2:
        p_l9 = float(C_rec[0, q])
        casc_p = float(C_rec[0, q] / P1[0, q]) if P1[0, q] > 0.0 else 1.0
        p_l8 = (casc_p**2) * (q * (q - 1) * max(0, q - 2) * ((P_ENDPOINT / float(n_reach)) ** 3) + p_l9**2)
        if n_pref_blks == 2:
            pref_terms = [(v0 @ M_p @ M_p_l9, p_l9, True),
                          (v0 @ M_p @ M_p_fa, 4.0 * p_l8, False),
                          (v0 @ M_p_fa @ M_p, 5.0 * p_l8, False)]
        else:
            pref_terms = [(v0 @ M_p_l9, p_l9, True), (v0 @ M_p_fa, float(pref_P - 1) * p_l8, False)]
        for v_vec, pm_m, is_l9 in pref_terms:
            if pm_m <= 0.0: continue
            for no in range(q + 1):
                ko = q - no
                if ko < 2 or v_vec[no] <= 0.0: continue
                k_rem = ko - 2
                for ks0 in range(k_rem + 1):
                    c1 = math.comb(k_rem, ks0) * (p_s0 ** ks0)
                    for ksW in range(k_rem - ks0 + 1):
                        ps = c1 * math.comb(k_rem - ks0, ksW) * (p_sW ** ksW) * (p_f ** (k_rem - ks0 - ksW))
                        if ps < 1e-35: continue
                        if is_l9: w_uni[proj(no, 0, ks0, ksW, 0, 0, 1, 0, 0, 0, 1, 0)] += pm_m * float(v_vec[no]) * ps
                        else:     w_uni[proj(no, 0, ks0, ksW, 0, 0, 0, 2, 0, 0, 0, 0)] += pm_m * float(v_vec[no]) * ps

    [M_b0_d], [M_b0_c] = build_blk_batch(T_b0, Pm_b0, [(T_b0, Pm_b0, "b0", casc_b0, w_uni > 0.0)])
    M_b0_u = M_b0_d + M_b0_c
    v1_d = w_init @ M_b0_d; v1_u = w_uni @ M_b0_u
    k_la_u = k_la_d + k_la_c

    n_ring_blks = (ring_R + 1) // EB.g
    if n_ring_blks <= 2:
        cov_d = float(v1_d @ k_la_d)
        cov_u = float(v1_u @ k_la_u)
        if return_mats:
            return cov_d, cov_u, N_st, {"states": states, "w_init": w_uni, "M_b0": M_b0_u, "M_b1": None, "M_ri": None, "k_la": k_la_u, "n_int": 0}
        return cov_d, cov_u, N_st

    [M_b1_d, M_ri_d], [M_b1_c, M_ri_c] = build_blk_batch(
        T_ri, Pm_ri, [(T_b1, Pm_b1, "b1", casc_ri, v1_u > 0.0), (T_ri, Pm_ri, "ri", casc_ri, None)]
    )
    M_b1_u = M_b1_d + M_b1_c
    M_ri_u = M_ri_d + M_ri_c
    n_int = n_ring_blks - 3
    v2_d = v1_d @ M_b1_d; v2_u = v1_u @ M_b1_u
    if n_int > 0:
        v_end_d = v2_d @ np.linalg.matrix_power(M_ri_d, n_int)
        v_end_u = v2_u @ np.linalg.matrix_power(M_ri_u, n_int)
    else:
        v_end_d, v_end_u = v2_d, v2_u
    cov_d = float(v_end_d @ k_la_d)
    cov_u = float(v_end_u @ k_la_u)
    if return_mats:
        return cov_d, cov_u, N_st, {"states": states, "w_init": w_uni, "M_b0": M_b0_u, "M_b1": M_b1_u, "M_ri": M_ri_u, "k_la": k_la_u, "n_int": n_int}
    return cov_d, cov_u, N_st


# Backwards-compatible aliases
make_T9_clean_tensors = make_sandwich_tensors
eval_T9_unified_q = eval_sandwich_q


def build_frac_lut(c, g, E, NW):
    """Exact O(1) lookup table for fraction of sum-E codewords in [0..c]^g under bounds in [-1..c]^g."""
    sz = c + 2
    dp = np.zeros((1, E + 1), dtype=np.float64)
    dp[0, 0] = 1.0
    for _ in range(g):
        ndp = np.zeros((dp.shape[0], sz, E + 1), dtype=np.float64)
        for bi in range(1, sz):
            b = bi - 1
            for e in range(b + 1):
                ndp[:, bi, e:] += dp[:, :E + 1 - e]
        dp = ndp.reshape(-1, E + 1)
    return (dp[:, E] / float(NW)).reshape((sz,) * g)


class Exact5DPathLeEngine:
    """
    Exact deterministic 5D-CDF max-convolution PathLe engine (zero Monte Carlo noise).

    Because independent block-local donor vectors X_1, ..., X_k in {-1..c}^g satisfy
      CDF(max(X_1, ..., X_k)) = prod_i CDF(X_i)
    pointwise on the 8^5 = 32,768 grid, every (n_in, n_out) block transition kernel
    H_blk[n_in, n_out, bin] is computed ALGEBRAICALLY to IEEE-754 precision via linearity
    of 5D finite differences (CDF -> PMF -> sound floor histogram).

    Soundness invariants:
      1. Every positive fraction f > 0 is mapped to bin = floor(-log2(f)/step - 1e-12),
         guaranteeing 2^(-step * bin) >= f pointwise (upper bound on Y, E[Y], E[(Y-tau)_+], E[Y^2]).
      2. All omitted tails (n_stay > NMAX, k_js > NMAX - n_st, k_oth > 5, >= 3 combiners)
         are routed conservatively to bin 0 (f = 1.0) at n_out = NMAX.
      3. NB = 10 * BLK_BINS + 64 strictly exceeds the maximum possible 10-block positive bin
         10 * floor(log2(NW)/step), so zero positive probability mass is right-truncated.
    """
    def __init__(self, EB, step=0.03125, nmax=6, n_pref=24):
        self.EB = EB
        self.W, self.NW, self.g, self.c, self.E = EB.W, EB.NW, EB.g, EB.c, EB.E
        self.step = float(step)
        self.NMAX = int(nmax)
        self.N_PREF = int(n_pref)
        self.sz = self.c + 2  # 8 states: {-1, 0, 1, 2, 3, 4, 5, 6} -> indices 0..7
        self.BLK_BINS = int(math.ceil((math.log2(self.NW) + 0.5) / self.step))
        self.NB = 10 * self.BLK_BINS + 64
        self.y_mid = 2.0 ** (-self.step * np.arange(self.NB, dtype=np.float64))

        self.FRAC_LUT = build_frac_lut(self.c, self.g, self.E, self.NW)
        self.pos_mask = self.FRAC_LUT > 0.0
        f_pos = self.FRAC_LUT[self.pos_mask]
        # Sound upper-bound binning: 2^(-step * bin) >= f_pos strictly
        self.pos_bins = np.maximum(0, np.floor(-np.log2(f_pos) / self.step - 1e-12).astype(np.int32))
        assert int(self.pos_bins.max()) < self.BLK_BINS, "BLK_BINS too small for min positive frac"

        self._precompute_primitives()
        self._precompute_prefix_hist()

    @staticmethod
    def _pmf_to_cdf(pmf):
        F = pmf
        for ax in range(5):
            F = np.cumsum(F, axis=ax)
        return F

    def _vecs_to_cdf(self, vecs, weights=None):
        """Convert (M, 5) integer vectors in {-1..c} with optional weights into a 5D CDF."""
        pmf = np.zeros((self.sz,) * 5, dtype=np.float64)
        idx = vecs + 1
        if weights is None:
            w = np.full(vecs.shape[0], 1.0 / float(vecs.shape[0]), dtype=np.float64)
        else:
            w = np.asarray(weights, dtype=np.float64)
        np.add.at(pmf, (idx[:, 0], idx[:, 1], idx[:, 2], idx[:, 3], idx[:, 4]), w)
        return self._pmf_to_cdf(pmf)

    def _cdf_to_hist(self, F_cdf):
        """Linear exact 5D finite difference -> sound upper-bound histogram over BLK_BINS."""
        pmf = F_cdf.copy()
        for ax in range(5):
            sl_hi = [slice(None)] * 5
            sl_lo = [slice(None)] * 5
            sl_hi[ax] = slice(1, None)
            sl_lo[ax] = slice(0, -1)
            pmf[tuple(sl_hi)] -= pmf[tuple(sl_lo)]
        pmf = np.maximum(0.0, pmf)
        h = np.bincount(self.pos_bins, weights=pmf[self.pos_mask], minlength=self.BLK_BINS).astype(np.float64)
        # Conservatively add any tiny numerical deficit to bin 0 (f = 1.0)
        tot_cdf = float(F_cdf[-1, -1, -1, -1, -1])
        tot_pmf = float(pmf.sum())
        if tot_cdf - tot_pmf > 1e-15:
            h[0] += (tot_cdf - tot_pmf)
        return h

    def _precompute_primitives(self):
        W, NW, g, c = self.W, self.NW, self.g, self.c
        self.F_zero = np.ones((self.sz,) * 5, dtype=np.float64)
        self.F_stay = self._vecs_to_cdf(W)
        self.F_stay_pow = [self.F_zero]
        for _ in range(self.N_PREF):
            self.F_stay_pow.append(self.F_stay_pow[-1] * self.F_stay)

        # Entering donor that exits at step u in 0..steps-1
        self.F_exit = {}
        self.F_exit_pow = {}
        for steps in (g - 1, g):
            p_ex = np.array([2.0 ** (-(u + 1)) for u in range(steps)], dtype=np.float64)
            p_ex /= p_ex.sum()
            F_ex = np.zeros((self.sz,) * 5, dtype=np.float64)
            for u in range(steps):
                v = np.full((NW, g), -1, dtype=np.int16)
                if u > 0:
                    v[:, :u] = W[:, :u]
                v[:, u] = c
                F_ex += p_ex[u] * self._vecs_to_cdf(v)
            self.F_exit[steps] = F_ex
            pows = [self.F_zero]
            for _ in range(self.N_PREF):
                pows.append(pows[-1] * F_ex)
            self.F_exit_pow[steps] = pows

        # Single-step side (c at u0) and shared-chain (w[u0] at u0)
        self.F_side_u = []
        self.F_sh_u = []
        for u0 in range(g):
            v_side = np.full((1, g), -1, dtype=np.int16)
            v_side[0, u0] = c
            self.F_side_u.append(self._vecs_to_cdf(v_side))
            v_sh = np.full((NW, g), -1, dtype=np.int16)
            v_sh[:, u0] = W[:, u0]
            self.F_sh_u.append(self._vecs_to_cdf(v_sh))

        # Jump-and-stay from u0, jump-and-exit from u0, and combiner primitives for is_last in (False, True)
        self.F_js_u = {}
        self.F_je_u = {}
        self.F_cnj = {}
        self.F_cjn_ex = {}
        self.F_cjn_st = {}
        self.F_2c = {}
        for is_last in (False, True):
            steps = g - 1 if is_last else g
            c_steps = g - 2 if is_last else steps

            js_list = []
            for u0 in range(steps):
                v = np.full((NW, g), -1, dtype=np.int16)
                for u in range(u0 + 1, steps):
                    v[:, u] = W[:, u]
                if is_last:
                    v[:, g - 1] = W[:, g - 1]
                js_list.append(self._vecs_to_cdf(v))
            self.F_js_u[is_last] = js_list

            je_list = []
            for u0 in range(steps):
                if u0 >= steps - 1:
                    je_list.append(self.F_zero)
                    continue
                F_je = np.zeros((self.sz,) * 5, dtype=np.float64)
                p_norm = 1.0 - (2.0 ** (-(steps - 1 - u0)))
                for u1 in range(u0 + 1, steps):
                    w_u1 = (2.0 ** (-(u1 - u0))) / p_norm
                    v = np.full((NW, g), -1, dtype=np.int16)
                    for u in range(u0 + 1, u1):
                        v[:, u] = W[:, u]
                    v[:, u1] = c
                    F_je += w_u1 * self._vecs_to_cdf(v)
                je_list.append(F_je)
            self.F_je_u[is_last] = je_list

            # Non-join combiner uniform over c_steps
            self.F_cnj[is_last] = sum(self.F_side_u[u0] for u0 in range(c_steps)) / float(c_steps)

            # Join combiner: exact split into exiting (n_out unchanged) and staying (n_out + 1)
            F_ex_tot = np.zeros((self.sz,) * 5, dtype=np.float64)
            F_st_tot = np.zeros((self.sz,) * 5, dtype=np.float64)
            F_c1_u = []
            for u0 in range(c_steps):
                # Staying branch from u0 (prob 2^{-(steps - 1 - u0)})
                p_st_u0 = 2.0 ** (-(steps - 1 - u0))
                v_st = np.full((NW, g), -1, dtype=np.int16)
                v_st[:, u0] = c
                for u in range(u0 + 1, steps):
                    v_st[:, u] = W[:, u]
                if is_last:
                    v_st[:, g - 1] = W[:, g - 1]
                F_st_u0 = self._vecs_to_cdf(v_st)

                # Exiting branch from u0 (exits at u1 in u0+1..steps-1, prob 2^{-(u1 - u0)})
                F_ex_u0 = np.zeros((self.sz,) * 5, dtype=np.float64)
                for u1 in range(u0 + 1, steps):
                    p_u1 = 2.0 ** (-(u1 - u0))
                    v_ex = np.full((NW, g), -1, dtype=np.int16)
                    v_ex[:, u0] = c
                    for u in range(u0 + 1, u1):
                        v_ex[:, u] = W[:, u]
                    v_ex[:, u1] = c
                    F_ex_u0 += p_u1 * self._vecs_to_cdf(v_ex)

                F_st_tot += (p_st_u0 / float(c_steps)) * F_st_u0
                F_ex_tot += (1.0 / float(c_steps)) * F_ex_u0
                F_cjn_any_u0 = p_st_u0 * F_st_u0 + F_ex_u0
                F_c1_u.append(0.75 * self.F_side_u[u0] + 0.25 * F_cjn_any_u0)

            self.F_cjn_ex[is_last] = F_ex_tot  # weighted by exit prob (< 1)
            self.F_cjn_st[is_last] = F_st_tot  # weighted by stay prob (< 1), sum of weights == 1.0

            # Exact 2-combiner upper-bound CDF (average over u0 < u1 of independent F_c1_u[u0] * F_c1_u[u1])
            n_pairs = math.comb(c_steps, 2)
            F_2c = np.zeros((self.sz,) * 5, dtype=np.float64)
            for u0 in range(c_steps):
                for u1 in range(u0 + 1, c_steps):
                    F_2c += (1.0 / float(n_pairs)) * (F_c1_u[u0] * F_c1_u[u1])
            self.F_2c[is_last] = F_2c

    def _precompute_prefix_hist(self):
        N_PREF, NMAX = self.N_PREF, self.NMAX
        H_pref = np.zeros((N_PREF + 1, NMAX + 1, self.BLK_BINS), dtype=np.float64)
        p_s5 = 1.0 / 32.0
        for n_in in range(1, N_PREF + 1):
            w_cov = 0.0
            for n_stay in range(min(n_in, NMAX) + 1):
                w_bin = math.comb(n_in, n_stay) * (p_s5 ** n_stay) * ((1.0 - p_s5) ** (n_in - n_stay))
                w_cov += w_bin
                if w_bin < 1e-22:
                    continue
                F = self.F_stay_pow[n_stay] * self.F_exit_pow[self.g][n_in - n_stay]
                H_pref[n_in, n_stay] = w_bin * self._cdf_to_hist(F)
            if n_in > NMAX:
                w_tail = max(0.0, 1.0 - w_cov)
                if w_tail > 0.0:
                    H_pref[n_in, NMAX, 0] += w_tail
        self.H_pref = H_pref

    def build_ring_hist(self, q, hs, h_c_blk, casc, include_comb=True, is_last=False):
        g, NMAX = self.g, self.NMAX
        steps = g - 1 if is_last else g
        p_stay = 2.0 ** (-steps)

        pw_js = np.array([(hs[u] * 0.5) * (2.0 ** (-(steps - 1 - u))) for u in range(steps)], dtype=np.float64)
        p_js = float(pw_js.sum())
        pw_je = np.array([(hs[u] * 0.5) * (1.0 - 2.0 ** (-(steps - 1 - u))) for u in range(steps)], dtype=np.float64)
        p_je = float(pw_je.sum())
        p_side = float(sum(hs[u] * 0.5 for u in range(steps)))
        p_sh = p_side
        p_oth = p_je + p_side + p_sh

        if p_js > 0.0:
            F_js = sum((pw_js[u] / p_js) * self.F_js_u[is_last][u] for u in range(steps))
        else:
            F_js = self.F_zero
        if p_oth > 0.0:
            F_oth = (
                sum((hs[u] * 0.5 / p_oth) * (self.F_side_u[u] + self.F_sh_u[u]) for u in range(steps))
                + sum((pw_je[u] / p_oth) * self.F_je_u[is_last][u] for u in range(steps) if pw_je[u] > 0.0)
            )
        else:
            F_oth = self.F_zero

        F_js_pow = [self.F_zero]
        for _ in range(NMAX):
            F_js_pow.append(F_js_pow[-1] * F_js)
        K_OTH_CAP = 5
        F_oth_pow = [self.F_zero]
        for _ in range(K_OTH_CAP):
            F_oth_pow.append(F_oth_pow[-1] * F_oth)

        if include_comb and q >= 2:
            p_pair = q * (q - 1) * ((H3_MULT * h_c_blk) ** 2) * casc
            c_steps = g - 2 if is_last else steps
            p_cnj = c_steps * p_pair * 0.75
            p_cjn = c_steps * p_pair * 0.25
            p_cmul = math.comb(c_steps, 2) * (p_pair ** 2)
            p_c3 = sum(math.comb(c_steps, k) * (p_pair ** k) for k in range(3, c_steps + 1))
        else:
            p_cnj = p_cjn = p_cmul = p_c3 = 0.0

        # Precompute exact k_oth-mixed CDFs and tail probabilities for each nf2 = 0..q
        p_oc = min(1.0, p_oth / max(1e-15, 1.0 - p_js))
        F_oth_mix = {}
        w_oth_tail = {}
        for nf2 in range(q + 1):
            Fm = np.zeros((self.sz,) * 5, dtype=np.float64)
            wc = 0.0
            for ko in range(min(nf2, K_OTH_CAP) + 1):
                wo = math.comb(nf2, ko) * (p_oc ** ko) * ((1.0 - p_oc) ** (nf2 - ko))
                wc += wo
                if wo > 1e-22:
                    Fm += wo * F_oth_pow[ko]
            F_oth_mix[nf2] = Fm
            w_oth_tail[nf2] = max(0.0, 1.0 - wc) if nf2 > K_OTH_CAP else 0.0

        F_base_acc = [[None for _ in range(NMAX + 1)] for _ in range(NMAX + 1)]
        w_base_acc = np.zeros((NMAX + 1, NMAX + 1), dtype=np.float64)
        H = np.zeros((NMAX + 1, NMAX + 1, self.BLK_BINS), dtype=np.float64)

        for n_in in range(NMAX + 1):
            nf = max(0, q - n_in)
            for n_st in range(n_in + 1):
                w_st = math.comb(n_in, n_st) * (p_stay ** n_st) * ((1.0 - p_stay) ** (n_in - n_st))
                if w_st < 1e-22:
                    continue
                F_ent = self.F_stay_pow[n_st] * self.F_exit_pow[steps][n_in - n_st]
                k_cap = min(nf, NMAX - n_st)
                w_js_cov = 0.0
                for k_js in range(k_cap + 1):
                    w_js = math.comb(nf, k_js) * (p_js ** k_js) * ((1.0 - p_js) ** (nf - k_js))
                    w_js_cov += w_js
                    w_sj = w_st * w_js
                    if w_sj < 1e-22:
                        continue
                    n_out = n_st + k_js
                    nf2 = nf - k_js
                    F_term = (w_sj * F_ent) * F_js_pow[k_js] * F_oth_mix[nf2]
                    if F_base_acc[n_in][n_out] is None:
                        F_base_acc[n_in][n_out] = F_term
                    else:
                        F_base_acc[n_in][n_out] += F_term
                    w_base_acc[n_in, n_out] += w_sj * (1.0 - w_oth_tail[nf2])
                    if w_oth_tail[nf2] > 0.0:
                        H[n_in, min(NMAX, n_out + 1), 0] += w_sj * w_oth_tail[nf2]
                if nf > k_cap:
                    w_js_tail = max(0.0, 1.0 - w_js_cov)
                    if w_js_tail > 0.0:
                        H[n_in, NMAX, 0] += w_st * w_js_tail

        # Combine direct + combiner injections linearly before inverting CDF -> PMF -> hist
        F_tot = [[None for _ in range(NMAX + 1)] for _ in range(NMAX + 1)]
        def add_F(ni, no, arr):
            if F_tot[ni][no] is None:
                F_tot[ni][no] = arr.copy()
            else:
                F_tot[ni][no] += arr

        for ni in range(NMAX + 1):
            for no in range(NMAX + 1):
                Fb = F_base_acc[ni][no]
                if Fb is None:
                    continue
                if include_comb and q >= 2:
                    # Direct + non-join combiner + exiting join combiner stay at n_out = no
                    F_same = Fb * (1.0 + p_cnj * self.F_cnj[is_last] + p_cjn * self.F_cjn_ex[is_last])
                    add_F(ni, no, F_same)
                    if p_cjn > 0.0:
                        add_F(ni, min(NMAX, no + 1), (p_cjn * Fb) * self.F_cjn_st[is_last])
                    if p_cmul > 0.0:
                        add_F(ni, min(NMAX, no + 2), (p_cmul * Fb) * self.F_2c[is_last])
                    if p_c3 > 0.0 and w_base_acc[ni, no] > 0.0:
                        H[ni, NMAX, 0] += w_base_acc[ni, no] * p_c3
                else:
                    add_F(ni, no, Fb)

        for ni in range(NMAX + 1):
            for no in range(NMAX + 1):
                if F_tot[ni][no] is not None:
                    H[ni, no] += self._cdf_to_hist(F_tot[ni][no])
        return H

    def _step_D(self, D_in, H_blk):
        NMAX, NB = self.NMAX, self.NB
        Dn = np.zeros_like(D_in)
        for ni in range(NMAX + 1):
            if D_in[ni].sum() == 0.0:
                continue
            for no in range(NMAX + 1):
                if H_blk[ni, no].sum() == 0.0:
                    continue
                Dn[no] += np.convolve(D_in[ni], H_blk[ni, no])[:NB]
        return Dn

    def eval_q(self, geom, q, h_eff, C_rec, P1, include_comb=True, return_details=False):
        """Evaluate exact deterministic 5D-CDF PathLe distribution dq and E[Y] for a single load q."""
        NMAX, N_PREF, NB, BLK_BINS = self.NMAX, self.N_PREF, self.NB, self.BLK_BINS
        h_pm2 = geom["h_pm2"]
        hW10 = geom["h_wrap10"]
        h_b0_steps = [
            max(h_eff, (1024.0 * h_pm2[10 + u] + 512.0 * h_pm2[9 + u] + 256.0 * h_pm2[8 + u] +
                        128.0 * h_pm2[7 + u] + 64.0 * h_pm2[6 + u] + (32.0 * hW10 if u == 4 else 0.0)) / 2047.0)
            for u in range(5)
        ]
        h_b1_steps = [max(h_eff, max(geom["h_pm4"][11 + u:])) for u in range(5)]
        h_ri_steps = [h_eff] * 5
        h_comb_b0 = max(geom["p_pos_layer"][1:6]) / max(1e-9, 1.0 - 10.0 * max(geom["p_pos_layer"][1:6]))
        h_comb_b1 = max(h_eff, geom["h_pm4"][11])
        h_comb_ri = max(h_eff, geom["h_FAR15"])
        casc = max((C_rec[t, q] / P1[t, q] if P1[t, q] > 0 else 1.0) for t in range(R_RING)) if (include_comb and q >= 2) else 1.0

        # Prefix Blocks -2 and -1 (layers 0..9)
        D0 = np.zeros((N_PREF + 1, NB), dtype=np.float64)
        for n0 in range(1, q + 1):
            D0[min(n0, N_PREF), 0] += math.comb(q, n0) * (0.5 ** q)
        D1 = np.zeros((NMAX + 1, NB), dtype=np.float64)
        for ni in range(1, N_PREF + 1):
            if D0[ni, 0] == 0.0:
                continue
            for no in range(NMAX + 1):
                if self.H_pref[ni, no].sum() > 0.0:
                    D1[no, :BLK_BINS] += D0[ni, 0] * self.H_pref[ni, no]
        D = np.zeros((NMAX + 1, NB), dtype=np.float64)
        for ni in range(1, NMAX + 1):
            if D1[ni].sum() == 0.0:
                continue
            for no in range(NMAX + 1):
                if self.H_pref[ni, no].sum() > 0.0:
                    D[no] += np.convolve(D1[ni], self.H_pref[ni, no])[:NB]

        H_b0 = self.build_ring_hist(q, h_b0_steps, h_comb_b0, casc, include_comb, False)
        H_b1 = self.build_ring_hist(q, h_b1_steps, h_comb_b1, casc, include_comb, False)
        H_r = self.build_ring_hist(q, h_ri_steps, h_comb_ri, casc, include_comb, False)
        H_l = self.build_ring_hist(q, h_ri_steps, h_comb_ri, casc, include_comb, True)
        H_seq = [H_b0, H_b1, H_r, H_r, H_r, H_r, H_r]

        D_hist = [D.copy()] if return_details else None
        for H_blk in H_seq:
            D = self._step_D(D, H_blk)
            if return_details:
                D_hist.append(D.copy())

        dq = np.zeros(NB, dtype=np.float64)
        for ni in range(NMAX + 1):
            if D[ni].sum() == 0.0:
                continue
            dq += np.convolve(D[ni], H_l[ni].sum(axis=0))[:NB]
        e1 = float(np.dot(dq, self.y_mid))
        if return_details:
            return dq, e1, {
                "D_hist": D_hist, "D_end": D, "H_seq": H_seq, "H_la": H_l,
                "h_b0_steps": h_b0_steps, "h_b1_steps": h_b1_steps, "h_ri_steps": h_ri_steps,
                "h_comb_ri": h_comb_ri, "casc": casc,
            }
        return dq, e1


_EXACT_5D_ENGINES = {}


def get_exact_5d_engine(EB, step=0.03125):
    key = (EB.c, EB.g, EB.E, float(step))
    eng = _EXACT_5D_ENGINES.get(key)
    if eng is None:
        eng = Exact5DPathLeEngine(EB, step=step)
        _EXACT_5D_ENGINES[key] = eng
    return eng


def compute_pathle_for_h(EB, geom, h_eff, include_comb=True, q_max=Q_CUT, step=0.03125):
    """Exact deterministic 5D-CDF PathLe distribution for a single scalar hazard h_eff across q = 1..q_max."""
    eng = get_exact_5d_engine(EB, step=step)
    C_rec, P1, _ = compute_crec_table(geom["m"], P_PREF, R_RING, P_ENDPOINT, q_max) if include_comb else (None, None, None)
    dist_m = np.zeros(eng.NB, dtype=np.float64)
    dist_w = np.zeros(eng.NB, dtype=np.float64)
    for q in range(1, q_max + 1):
        pq_m = math.exp(q * math.log(LAM_M) - LAM_M - math.lgamma(q + 1))
        pq_w = math.exp(q * math.log(LAM_W) - LAM_W - math.lgamma(q + 1))
        dq, _ = eng.eval_q(geom, q, h_eff, C_rec, P1, include_comb=include_comb)
        dist_m += pq_m * dq
        dist_w += pq_w * dq
    return dist_m, dist_w, eng.y_mid


def calibrate_pointwise_5d_pathle(EB, geom, K1_uni, q_max=Q_CUT, step=0.03125, return_per_q=False):
    """
    Pointwise per-q exact deterministic 1/32-bit 5D-CDF PathLe calibration:
      - Calibrates h_eff[q] >= h_FAR15 at every distinct monotone step load q in 4..q_max
        so that E[Y_PathLe | q] >= K1_uni[q] holds pointwise for ALL q = 1..q_max (zero understatement!).
      - For loads q < q_next sharing an upper-envelope step (including q = 1..3 sharing K1_uni[4]),
        reuses dq_by_q[q_next] (strictly monotone stochastic dominance).
    """
    eng = get_exact_5d_engine(EB, step=step)
    C_rec, P1, _ = compute_crec_table(geom["m"], P_PREF, R_RING, P_ENDPOINT, q_max)
    h_floor = float(geom["h_FAR15"])

    # Identify RIGHT endpoints of distinct monotone step plateaus in 1..q_max
    # (so each plateau [q_lo..q_hi] where K1_uni[q] == K1_uni[q_hi] is evaluated at its true load q_hi!)
    distinct_qs = []
    for q in range(1, q_max + 1):
        if q == q_max or K1_uni[q + 1] > K1_uni[q] * (1.0 + 1e-12):
            distinct_qs.append(q)

    dq_step = {}
    e1_step = {}
    h_step = {}
    h_prev = h_floor
    for q in distinct_qs:
        tgt = float(K1_uni[q])
        dq0, e0 = eng.eval_q(geom, q, h_floor, C_rec, P1, include_comb=True)
        if e0 >= tgt:
            dq_step[q] = dq0
            e1_step[q] = e0
            h_step[q] = h_floor
            h_prev = h_floor
        else:
            lo = h_floor
            hi = max(h_prev * 1.05, h_floor * 1.02)
            dq_hi, e_hi = eng.eval_q(geom, q, hi, C_rec, P1, include_comb=True)
            while e_hi < tgt and hi < 0.05:
                lo = hi
                hi *= 1.15
                dq_hi, e_hi = eng.eval_q(geom, q, hi, C_rec, P1, include_comb=True)
            best_dq, best_e, best_h = dq_hi, e_hi, hi
            for _ in range(14):
                mid = 0.5 * (lo + hi)
                dq_m, e_m = eng.eval_q(geom, q, mid, C_rec, P1, include_comb=True)
                if e_m >= tgt:
                    best_dq, best_e, best_h = dq_m, e_m, mid
                    hi = mid
                else:
                    lo = mid
                if (best_e / tgt - 1.0) < 1e-4:
                    break
            assert best_e >= tgt * (1.0 - 1e-12), f"5D-CDF PathLe failed at m={geom['m']}, q={q}: {best_e} < {tgt}"
            dq_step[q] = best_dq
            e1_step[q] = best_e
            h_step[q] = best_h
            h_prev = best_h

    dq_by_q = {}
    e1_by_q = {}
    h_by_q = {}
    dist_m = np.zeros(eng.NB, dtype=np.float64)
    dist_w = np.zeros(eng.NB, dtype=np.float64)
    for q in range(1, q_max + 1):
        qn = q if q in dq_step else min(k for k in distinct_qs if k >= q)
        dq = dq_step[qn]
        dq_by_q[q] = dq
        e1_by_q[q] = e1_step[qn]
        h_by_q[q] = h_step[qn]
        pq_m = math.exp(q * math.log(LAM_M) - LAM_M - math.lgamma(q + 1))
        pq_w = math.exp(q * math.log(LAM_W) - LAM_W - math.lgamma(q + 1))
        dist_m += pq_m * dq
        dist_w += pq_w * dq

    mu_pl = float(np.dot(dist_m, eng.y_mid))
    extra = {"dq_by_q": dq_by_q, "e1_by_q": e1_by_q, "distinct_qs": distinct_qs} if return_per_q else None
    return dist_m, dist_w, eng.y_mid, mu_pl, h_by_q, extra


def eval_signing_mgf(m, T_msg, d_rec):
    """Exact Gate D signing MGF with cheb4, exact ws_ok grid for FTS_BUILD(m)+1, wire, and fuel."""
    p = d_rec["parameters"]
    CHI = p["CHI"]
    c4 = d_rec["signing_mgf_cheb4"]
    ws_list = c4["ws"]
    z_q = [Fraction(x[3], 10**12) * (1 << x[1]) for x in ws_list]
    zTop = z_q[0]
    k_q = [Fraction(int(round(v * 10**10)) + 1, 10**10) for v in c4["k"]]

    fts_b = fts_build_cost(m)
    _, zFTS = exact_ws_entry(fts_b + 1)
    k4_new = Fraction(int(math.ceil(float(zFTS) * 10**10)), 10**10)

    THI = (A * (1 << (120 - 19 - TLO)) + T_msg - 1) // T_msg
    raw_2scan = 97 + 121 * 135 + (120 * 33 - 173) + 25 + TLO + 4 * 104
    small_p = H1 * (A ** 167) * (11 * 10 * 10 * 12) * (THI * CHI[0] * CHI[1] * CHI[2] * CHI[3])
    wire_1b = raw_2scan + math.log2(small_p)
    wire_2b = wire_1b + 1.0

    acc_lo = Fraction(1, T_msg + 1)
    U = [Fraction(0)] * 27
    U[26] = Fraction(1)
    sign_ok = True
    for j in range(25, -1, -1):
        p_old3 = Fraction(j, 412)
        p_old1 = Fraction(j, 412 * 512 * 992)
        rhs = k4_new * (k_q[0] + k_q[1] * U[j + 1]) + p_old1 * (zFTS * (k_q[2] + k_q[3] * U[j + 1]))
        den = 1 - ZR_Q * (1 - acc_lo * (1 - p_old3))
        if den <= 0:
            sign_ok = False; break
        U[j] = (ZR_Q * acc_lo * rhs) / den
    if sign_ok:
        tot_mgf = float(zTop * ZR_Q * U[0])
        eq_calls = math.log(tot_mgf) / math.log(float(ZR_Q))
        sign_spare = BUDGET_SIGN - eq_calls
        sign_ok = (tot_mgf <= 65536.0)
    else:
        tot_mgf = float("inf"); sign_spare = -1e9

    # Exact integer completeness fuel matching Gate D (`BudgetRecert.lean`):
    # hits = floor(2^cap * (15/16) / (T_msg + 1)), and exact (10/27)^hits <= 2^-b <=> 2^b * 10^hits <= 27^hits!
    def exact_fuel_bits(h_int):
        b = int(math.floor(h_int * math.log2(2.7)))
        while (1 << b) * (10 ** h_int) > (27 ** h_int):
            b -= 1
        while (1 << (b + 1)) * (10 ** h_int) <= (27 ** h_int):
            b += 1
        return b

    hits_25 = ((1 << 25) * 15) // (16 * (T_msg + 1))
    hits_26 = ((1 << 26) * 15) // (16 * (T_msg + 1))
    fuel_25 = exact_fuel_bits(hits_25)
    fuel_26 = exact_fuel_bits(hits_26)
    return {
        "fts_build": fts_b, "THI": THI,
        "wire_1b": wire_1b, "wire_1b_ok": wire_1b <= 8 * SZ,
        "wire_2b": wire_2b, "wire_2b_ok": wire_2b <= 8 * SZ,
        "tot_mgf": tot_mgf, "sign_spare": sign_spare, "sign_ok": sign_ok,
        "fuel_25_bits": fuel_25, "fuel_25_ok": fuel_25 > 384,
        "fuel_26_bits": fuel_26, "fuel_26_ok": fuel_26 > 384,
        "verify_ok": True, "keygen_ok": True,
    }


def eval_adaptive_bills(T_msg, cov_res, dist_m, dist_w, y_mid):
    """
    Evaluate BOTH standalone additive firewall (`AddBill`) AND unified closure (`UniBill`, fire = 0)
    using exact fractional water-filling (`B-FRAC`, formally verified in
    `FirewallAndComposition.ev_max_waterfill_unified`) over `q <= 32` + `q >= 33` tail!
    """
    acc = 1.0 / T_msg
    mu_lo = cov_res["mu_lo_m"]
    mu_hi = cov_res["mu_hi_m"]
    last_m = cov_res["last_m"]
    mu_tot_w = cov_res["mu_lo_w"] + cov_res["mu_hi_w"]
    last_w = cov_res["last_w"]
    comb_lo = cov_res["comb_lo_m"]
    comb_hi = cov_res["comb_hi_m"]
    comb_w = cov_res["comb_tot_w"]
    e2_m = float(np.sum(dist_m * (y_mid ** 2)))
    e2_w = float(np.sum(dist_w * (y_mid ** 2)))

    def solve_bill(ey_lo, ey_hi, fire_abs, off_mult=1.005):
        ey_u = acc * ey_lo * (2**127)
        ehi_u = acc * ey_hi * (2**127)
        if ey_u >= C_U:
            return {"pass": False, "ey_u": ey_u, "bill_A": None, "bill_B": None, "headroom_pct": None,
                    "fire_u": fire_abs * (2**127)}
        D_u = C_U - ey_u
        D_abs = D_u / (2**127)
        step_b = -math.log2(y_mid[1])
        bi_lo = max(1, int(round(8.0 / step_b)))
        bi_hi = min(len(y_mid) - 1, int(round(56.0 / step_b)))
        bi_stride = max(1, int(round(0.125 / step_b)))
        best = (1e9, None)
        for bi in range(bi_lo, bi_hi, bi_stride):
            tau = y_mid[bi]
            hc = float(np.sum(dist_m * np.maximum(0.0, y_mid - tau)))
            lc = float(np.sum(dist_m * (np.minimum(y_mid, tau) ** 2)))
            th_u = acc * hc * (2**127)
            tv_u = ((acc * acc * (off_mult * lc / ((2**50) * ZM) + (ey_lo ** 2) / 1e6)) / (4.0 * D_abs)) * (2**127)
            bs_u = C_U + th_u + tv_u + ehi_u
            if bs_u < best[0]:
                best = (bs_u, (bi * step_b, th_u, tv_u, hc, lc))
        bs_u, (thr_b, th_u, tv_u, hc_best, lc_best) = best
        btot = bs_u / (2**127) + fire_abs + HALF_ABS
        m2_1 = (1 + 1e-6) * (ey_lo + ey_hi + fire_abs / acc) ** 2 + 2 * last_m + off_mult * e2_m / (ZM * (2**50))
        m2_2 = (1 + 1e-6) * (mu_tot_w + comb_w) ** 2 + 2 * last_w + off_mult * e2_w / (ZW * (2**50))
        m2C = max(m2_1, m2_2 / 5.0) * 1.05
        rA = btot + 2.0 / (2**142) + ((2**46) * m2C + 2.0**(-367)) / Q_MIN_KG
        rB = btot + (1 + 2**31) / (2**197) + ((2**101) * m2C + 2.0**(-367)) / (2**96)
        bfn = lambda r: ((1 + 2**-80) * ((1 + 5 * 2**-24) * r + 4 * 2**-160 / Q_MIN_KG) + 2**-145 / Q_MIN_KG) * (2**127)
        bA, bB = bfn(rA), bfn(rB)
        return {
            "pass": (bA < 1.0 and bB < 1.0),
            "ey_u": ey_u, "D_u": D_u, "thr_bits": thr_b,
            "th_u": th_u, "tv_u": tv_u, "ehi_u": ehi_u,
            "hc_val": hc_best, "lc_val": lc_best,
            "fire_u": fire_abs * (2**127), "Bs_u": bs_u,
            "m2C": m2C, "bill_A": bA, "bill_B": bB,
            "headroom_pct": (1.0 - max(bA, bB)) * 100.0,
        }

    b_add = solve_bill(mu_lo, mu_hi, acc * comb_w, off_mult=1.005)
    b_uni = solve_bill(mu_lo + comb_lo, mu_hi + comb_hi, 0.0, off_mult=1.005)
    return b_add, b_uni


_WORKER_EB = None
_WORKER_CACHE = {}


def _worker_eval_mq(args):
    """Single-threaded BLAS worker evaluating one (m, q) point under T_SandwichTwoON + ADJ1."""
    global _WORKER_EB
    m, q = args
    if _WORKER_EB is None:
        _WORKER_EB = ExactBlockRing(c=C_CAP, g=G_BLK, E=E_SUM, shared=True)
    if m not in _WORKER_CACHE:
        _WORKER_CACHE.clear()
        geom = exact_cooldown_geometry(m, verify_markov=False)
        tens = make_sandwich_tensors(_WORKER_EB, geom)
        C_rec, P1, _ = compute_crec_table(m, P_PREF, R_RING, P_ENDPOINT, 82)
        _WORKER_CACHE[m] = (geom, tens, C_rec, P1)
    geom, tens, C_rec, P1 = _WORKER_CACHE[m]
    kj = 5 if q <= 36 else 4
    kon = 4 if q <= 36 else 2
    cd, cu, nst = eval_sandwich_q(_WORKER_EB, geom, C_rec, P1, tens, q, K_ON=kon, k_jump=kj)
    return m, q, cd, cu, nst


def _worker_calibrate_pathle(args):
    """Pointwise per-q exact deterministic 1/32-bit 5D-CDF PathLe calibration for one prime m."""
    m, K1_uni, target_mu = args
    EB = ExactBlockRing(c=C_CAP, g=G_BLK, E=E_SUM, shared=True)
    geom = exact_cooldown_geometry(m, verify_markov=True)
    dist_m, dist_w, y_mid, mu_pl, h_by_q, _ = calibrate_pointwise_5d_pathle(EB, geom, K1_uni, q_max=Q_CUT, step=0.03125)
    assert mu_pl >= target_mu * (1.0 - 1e-12), f"Exact 5D-CDF PathLe failed to dominate T_SandwichTwoON at m={m}: {mu_pl} < {target_mu}"
    h_eff_rep = h_by_q.get(16, h_by_q.get(18, geom["h_FAR15"]))
    return m, geom, dist_m, dist_w, y_mid, mu_pl, h_eff_rep, h_by_q


def aggregate_poisson_from_raw(m, geom, raw_d, raw_u, nst_map):
    """Exact monotone step upper-envelope Poisson aggregation over q = 1..64 (+ q=80 tail)."""
    K1_d = {}; K1_u = {}
    for q in range(1, 65):
        qn = q if q in raw_d else min(k for k in raw_d if k > q)
        K1_d[q] = raw_d[qn]
        K1_u[q] = raw_u[qn]
    cd80, cu80 = raw_d[80], raw_u[80]

    def pois_sums(lam, K_tab, K80):
        mu_lo = 0.0; mu_hi = 0.0
        for q in range(1, 129):
            pq = math.exp(q * math.log(lam) - lam - math.lgamma(q + 1))
            val = K_tab[q] if q <= 64 else (K80 if q <= 80 else 1.0)
            if q <= Q_CUT: mu_lo += pq * val
            else: mu_hi += pq * val
        last = (lam ** 129) / math.gamma(130)
        return mu_lo, mu_hi + last, last

    mu_lo_d_m, mu_hi_d_m, last_m = pois_sums(LAM_M, K1_d, cd80)
    mu_lo_u_m, mu_hi_u_m, _      = pois_sums(LAM_M, K1_u, cu80)
    mu_lo_d_w, mu_hi_d_w, last_w = pois_sums(LAM_W, K1_d, cd80)
    mu_lo_u_w, mu_hi_u_w, _      = pois_sums(LAM_W, K1_u, cu80)

    return {
        "q_cut": Q_CUT, "d_far": 15, "hFAR": geom["h_FAR15"], "h_lo_FAR15": geom["h_lo_FAR15"], "hW10": geom["h_wrap10"],
        "K1_dir": K1_d, "K1_uni": K1_u, "K1_dir_80": cd80, "K1_uni_80": cu80,
        "max_nst": max(nst_map.values()),
        "mu_lo_m": mu_lo_d_m, "mu_hi_m": mu_hi_d_m, "last_m": last_m,
        "mu_lo_u_m": mu_lo_u_m, "mu_hi_u_m": mu_hi_u_m,
        "comb_lo_m": max(0.0, mu_lo_u_m - mu_lo_d_m),
        "comb_hi_m": max(0.0, mu_hi_u_m - mu_hi_d_m),
        "mu_lo_w": mu_lo_d_w, "mu_hi_w": mu_hi_d_w, "last_w": last_w,
        "mu_lo_u_w": mu_lo_u_w, "mu_hi_u_w": mu_hi_u_w,
        "comb_tot_w": max(0.0, (mu_lo_u_w + mu_hi_u_w) - (mu_lo_d_w + mu_hi_d_w)),
    }


def eval_T9_full_poisson(EB, geom, dense=False, n_workers=8):
    """Evaluate full certified q=1..64 (+ q=80 tail) direct + unified Poisson sums for one prime m."""
    m = geom["m"]
    q_grid = (
        [4, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 48, 64, 80]
        if dense else
        [4, 8, 10, 12, 14, 15, 16, 17, 18, 20, 22, 24, 26, 28, 30, 32, 36, 48, 64, 80]
    )
    raw_d = {}; raw_u = {}; nst_map = {}
    if n_workers > 1:
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for _, q, cd, cu, nst in ex.map(_worker_eval_mq, [(m, q) for q in q_grid]):
                raw_d[q] = cd; raw_u[q] = cu; nst_map[q] = nst
    else:
        tens = make_sandwich_tensors(EB, geom)
        C_rec, P1, _ = compute_crec_table(m, P_PREF, R_RING, P_ENDPOINT, 82)
        for q in q_grid:
            kj = 5 if q <= 36 else 4
            kon = 4 if q <= 36 else 2
            cd, cu, nst = eval_sandwich_q(EB, geom, C_rec, P1, tens, q, K_ON=kon, k_jump=kj)
            raw_d[q] = cd; raw_u[q] = cu; nst_map[q] = nst
    return aggregate_poisson_from_raw(m, geom, raw_d, raw_u, nst_map)


def main():
    t0 = time.time()
    d_rec = json.loads((F03_DIR / "gate_d_receipt.json").read_text())

    primes = [2053, 2111, 2203, 2297, 2341, 2389, 2411, 2437, 2459, 2477, 2503, 2531, 2579, 2621]
    dense_primes = {2053, 2111, 2203, 2341, 2411, 2437}
    thresholds = [75000, 85000, 95000, 100000, 108200, 114000, 118000, 125000, 140000, 148000, 152000, 154000, 160000, 164000, 168000, 172000, 176000]

    q_dense = [4, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 40, 48, 64, 80]
    q_grid20 = [4, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 36, 48, 64, 80]

    print("=" * 126)
    print("SHRINCS-FRAMEUP-04 GATE A: JOINT PRIME RING WIDTH (m) & THRESHOLD PARETO SWEEP (T_SandwichTwoON+C4_10+ADJ1, p_endpoint=1.0)")
    print("=" * 126, flush=True)

    # Phase 1: Parallelize all (m, q) evaluations across single-threaded BLAS workers (or reuse cached K1 tables with --recalibrate-pathle)
    n_workers = min(8, max(4, (os.cpu_count() or 8) // 2))
    out_path = DIR / "gate_a_pareto_receipt.json"
    if "--recalibrate-pathle" in sys.argv and out_path.exists():
        prev = json.loads(out_path.read_text())
        print(f"\n  Phase 1: Reusing verified K1_dir_full/K1_uni_full from {out_path.name} (tight PathLe recalibration)...", flush=True)
        cov_by_m = {}
        for m in primes:
            pm_prev = prev["per_prime_summary"][str(m)]
            g0 = exact_cooldown_geometry(m, verify_markov=False)
            rd = {int(k): float(v) for k, v in pm_prev["K1_dir_full"].items()}
            ru = {int(k): float(v) for k, v in pm_prev["K1_uni_full"].items()}
            rd[80] = float(pm_prev["K1_dir_80"])
            ru[80] = float(pm_prev["K1_uni_80"])
            cov_by_m[m] = aggregate_poisson_from_raw(m, g0, rd, ru, {0: pm_prev["max_nst"]})
    else:
        jobs = []
        for m in primes:
            for q in (q_dense if m in dense_primes else q_grid20):
                jobs.append((m, q))
        print(f"\n  Phase 1: Evaluating {len(jobs)} (m, q) tasks across {len(primes)} primes on {n_workers} single-threaded BLAS workers...", flush=True)

        raw_d = {m: {} for m in primes}
        raw_u = {m: {} for m in primes}
        nst_m = {m: {} for m in primes}
        done_cnt = 0
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            futs = [ex.submit(_worker_eval_mq, j) for j in jobs]
            for fut in as_completed(futs):
                m_d, q_d, cd, cu, nst = fut.result()
                raw_d[m_d][q_d] = cd
                raw_u[m_d][q_d] = cu
                nst_m[m_d][q_d] = nst
                done_cnt += 1
                if done_cnt % 15 == 0 or done_cnt == len(jobs):
                    print(f"    [Phase 1 progress: {done_cnt:3d}/{len(jobs)} tasks | {time.time()-t0:6.1f}s]", flush=True)

        cov_by_m = {}
        for m in primes:
            g0 = exact_cooldown_geometry(m, verify_markov=False)
            cov_by_m[m] = aggregate_poisson_from_raw(m, g0, raw_d[m], raw_u[m], nst_m[m])

    # Phase 2: Pointwise per-q exact deterministic 1/32-bit 5D-CDF PathLe & exact Markov geometry across all 14 primes!
    print(f"\n  Phase 2: Pointwise exact 1/32-bit 5D-CDF PathLe & exact m-state Markov checks across {len(primes)} primes...", flush=True)
    per_m = {}
    pl_args = [(m, cov_by_m[m]["K1_uni"], cov_by_m[m]["mu_lo_u_m"]) for m in primes]
    with ProcessPoolExecutor(max_workers=min(n_workers, len(primes))) as ex:
        futs = [ex.submit(_worker_calibrate_pathle, a) for a in pl_args]
        for fut in as_completed(futs):
            m_done, geom, dist_m, dist_w, y_mid, mu_pl, h_eff, h_by_q = fut.result()
            c = cov_by_m[m_done]
            per_m[m_done] = {
                "geom": geom, "cov": c, "h_eff": h_eff, "h_by_q": h_by_q, "mu_pl_bits": -math.log2(mu_pl),
                "pl_ratio": mu_pl / c["mu_lo_u_m"],
                "dist_m": dist_m, "dist_w": dist_w, "y_mid": y_mid,
            }
            print(f"    [done m={m_done:4d} | tot {time.time()-t0:6.1f}s] "
                  f"1/hFAR={1/c['hFAR']:.1f} (real={100*c['h_lo_FAR15']/c['hFAR']:.1f}%), "
                  f"muLo_D={-math.log2(c['mu_lo_m']):.4f}b, muLo_U={-math.log2(c['mu_lo_u_m']):.4f}b "
                  f"(comb={c['comb_lo_m']/c['mu_lo_m']*100:.1f}%), muHi_U={-math.log2(c['mu_hi_u_m']):.2f}b, "
                  f"PL={-math.log2(mu_pl):.4f}b (ratio={mu_pl/c['mu_lo_u_m']:.4f})", flush=True)

    print(f"\n  {'m':>5} | {'FTS_B':>7} | {'1/hFAR':>7} | {'Real%':>6} | {'Markov':>6} | {'q10_D':>7} | {'q10_U':>7} | "
          f"{'q18_U':>7} | {'muLo_D':>7} | {'comb%':>6} | {'muLo_U':>7} | {'PL_mu':>7}")
    for m in primes:
        res = per_m[m]; g = res["geom"]; c = res["cov"]
        mk = max(g["max_markov_ratio_pm2"], g["max_markov_ratio_pm3"], g["max_markov_ratio_pm4"], g["max_markov_ratio_pm6"])
        print(f"  {m:5d} | {fts_build_cost(m):7d} | {1.0/c['hFAR']:7.1f} | {100*c['h_lo_FAR15']/c['hFAR']:5.1f}% | {mk:6.4f} | "
              f"{-math.log2(c['K1_dir'][10]):7.3f} | {-math.log2(c['K1_uni'][10]):7.3f} | "
              f"{-math.log2(c['K1_uni'][18]):7.3f} | {-math.log2(c['mu_lo_m']):7.3f} | "
              f"{c['comb_lo_m']/c['mu_lo_m']*100:5.1f}% | {-math.log2(c['mu_lo_u_m']):7.3f} | {res['mu_pl_bits']:7.3f}", flush=True)

    print("\n" + "=" * 126)
    print("JOINT PARETO TABLE (FEASIBLE & CONTROL CANDIDATES)")
    print(f"  {'m':>5} | {'HMSG_T':>7} | {'Cap':>4} | {'Wire(b)':>8} | {'SignSpr':>8} | {'acc*muU':>7} | {'fire_u':>7} | "
          f"{'AddBill':>8} | {'UniBill':>8} | {'Headrm':>7} | {'STATUS'}")
    print("-" * 126, flush=True)

    grid_rows = []
    for m in primes:
        pm = per_m[m]
        for T_msg in thresholds:
            bud = eval_signing_mgf(m, T_msg, d_rec)
            b_add, b_uni = eval_adaptive_bills(T_msg, pm["cov"], pm["dist_m"], pm["dist_w"], pm["y_mid"])

            if bud["wire_1b_ok"] and bud["fuel_25_ok"]:
                cap_str = "2^25"; wire_use = bud["wire_1b"]; cap_ok = True
            elif bud["wire_2b_ok"] and bud["fuel_26_ok"]:
                cap_str = "2^26"; wire_use = bud["wire_2b"]; cap_ok = True
            else:
                cap_str = "FAIL"; wire_use = bud["wire_1b"]; cap_ok = False

            res_ok = cap_ok and bud["sign_ok"] and bud["verify_ok"] and bud["keygen_ok"]
            add_pass = res_ok and b_add["pass"]
            uni_pass = res_ok and b_uni["pass"]

            if add_pass and b_add["headroom_pct"] >= 1.0:
                status = "PASS_ADD_>=1%"
            elif add_pass:
                status = "PASS_ADD_<1%"
            elif uni_pass and b_uni["headroom_pct"] >= 1.0:
                status = "PASS_UNI_>=1%"
            elif uni_pass:
                status = "PASS_UNI_<1%"
            elif not bud["sign_ok"]:
                status = "FAIL_SIGN"
            elif not cap_ok:
                status = "FAIL_WIRE/FUEL"
            else:
                status = "FAIL_SEC"

            row = {
                "m": m, "HMSG_T": T_msg, "cap": cap_str,
                "fts_build": bud["fts_build"], "d_far": 15,
                "hFAR_inv": 1.0 / pm["cov"]["hFAR"],
                "h_lo_FAR15": pm["cov"]["h_lo_FAR15"],
                "mu_lo_dir_bits": -math.log2(pm["cov"]["mu_lo_m"]),
                "mu_lo_uni_bits": -math.log2(pm["cov"]["mu_lo_u_m"]),
                "mu_hi_uni_bits": -math.log2(pm["cov"]["mu_hi_u_m"]),
                "comb_pct_dir": pm["cov"]["comb_lo_m"] / pm["cov"]["mu_lo_m"] * 100.0,
                "wire_bits": wire_use, "wire_1b": bud["wire_1b"], "wire_2b": bud["wire_2b"],
                "sign_spare_calls": bud["sign_spare"], "sign_ok": bud["sign_ok"],
                "fuel_25_bits": bud["fuel_25_bits"], "fuel_26_bits": bud["fuel_26_bits"],
                "verify_calls": VERIFY_CALLS, "keygen_calls": 394394,
                "res_ok": res_ok,
                "add_bill": b_add, "uni_bill": b_uni,
                "status": status,
                "proof_status": "NUMERICALLY_SUPPORTED_GATE_A_SWEEP",
            }
            grid_rows.append(row)

            show = (uni_pass or add_pass or
                    (m in (2053, 2111, 2203, 2411, 2437) and T_msg in (108200, 114000, 118000, 152000, 154000, 160000, 168000, 172000)) or
                    (m in (2341, 2531, 2621) and T_msg in (95000, 108200, 118000)))
            if show:
                ab_s = f"{b_add['bill_A']:8.5f}" if b_add["bill_A"] is not None else "    FAIL"
                ub_s = f"{b_uni['bill_A']:8.5f}" if b_uni["bill_A"] is not None else "    FAIL"
                hr_s = f"{b_uni['headroom_pct']:+6.2f}%" if b_uni["headroom_pct"] is not None else "   FAIL"
                fu_s = f"{b_add['fire_u']:7.4f}" if b_add.get("fire_u") is not None else "   FAIL"
                print(f"  {m:5d} | {T_msg:7d} | {cap_str:>4} | {wire_use:8.3f} | {bud['sign_spare']:+8.0f} | "
                      f"{b_uni['ey_u']:7.4f} | {fu_s} | {ab_s} | {ub_s} | {hr_s} | {status}", flush=True)

    passing = [r for r in grid_rows if r["res_ok"] and r["uni_bill"]["pass"]]
    passing.sort(key=lambda r: (-r["uni_bill"]["headroom_pct"], -r["sign_spare_calls"]))
    pareto = []
    best_spare = -1e18
    for r in passing:
        if r["sign_spare_calls"] > best_spare:
            pareto.append(r)
            best_spare = r["sign_spare_calls"]

    passing_25 = [r for r in passing if r["cap"] == "2^25"]
    passing_25.sort(key=lambda r: (-r["uni_bill"]["headroom_pct"], -r["sign_spare_calls"]))
    pareto_25 = []
    best_s25 = -1e18
    for r in passing_25:
        if r["sign_spare_calls"] > best_s25:
            pareto_25.append(r)
            best_s25 = r["sign_spare_calls"]

    print("\n" + "=" * 126)
    print(f"OVERALL PARETO FRONTIER ({len(pareto)} non-dominated / {len(passing)} passing / {len(grid_rows)} evaluated):")
    for r in pareto:
        ab_s = f"{r['add_bill']['bill_A']:.5f}" if r["add_bill"]["bill_A"] is not None else "FAIL"
        print(f"  m={r['m']:4d}, HMSG_T={r['HMSG_T']:6d} ({r['cap']}, wire={r['wire_bits']:.3f}b, FTS_B={r['fts_build']}): "
              f"UniBill={r['uni_bill']['bill_A']:.5f} (headroom {r['uni_bill']['headroom_pct']:+.2f}%), "
              f"AddBill={ab_s}, fire_u={r['add_bill']['fire_u']:.5f}, sign_spare={r['sign_spare_calls']:+.0f}")

    print(f"\nSTRICT 2^25-CAP PARETO FRONTIER ({len(pareto_25)} non-dominated / {len(passing_25)} passing):")
    for r in pareto_25:
        ab_s = f"{r['add_bill']['bill_A']:.5f}" if r["add_bill"]["bill_A"] is not None else "FAIL"
        print(f"  m={r['m']:4d}, HMSG_T={r['HMSG_T']:6d} (2^25, wire={r['wire_bits']:.3f}b, FTS_B={r['fts_build']}): "
              f"UniBill={r['uni_bill']['bill_A']:.5f} (headroom {r['uni_bill']['headroom_pct']:+.2f}%), "
              f"AddBill={ab_s}, fire_u={r['add_bill']['fire_u']:.5f}, sign_spare={r['sign_spare_calls']:+.0f}")

    per_m_out = {}
    for m, pm in per_m.items():
        g = pm["geom"]; c = pm["cov"]
        per_m_out[str(m)] = {
            "m": m, "X0": g["X0"], "fts_build": fts_build_cost(m),
            "d_far": 15, "hFAR": c["hFAR"], "hFAR_inv": 1.0 / c["hFAR"],
            "h_lo_FAR15": c["h_lo_FAR15"], "sandwich_real_frac": c["h_lo_FAR15"] / c["hFAR"],
            "h_wrap10": g["h_wrap10"],
            "h_FAR11_inv": 1.0 / g["h_FAR11"], "h_FAR15_inv": 1.0 / g["h_FAR15"], "h_FAR16_inv": 1.0 / g["h_FAR16"],
            "surv38_pm2": g["surv38_pm2"], "surv38_pm4": g["surv38_pm4"],
            "max_markov_ratio_pm2": g["max_markov_ratio_pm2"],
            "max_markov_ratio_pm3": g["max_markov_ratio_pm3"],
            "max_markov_ratio_pm4": g["max_markov_ratio_pm4"],
            "max_markov_ratio_pm6": g["max_markov_ratio_pm6"],
            "min_sandwich_lo_ratio": g["min_sandwich_lo_ratio"],
            "emp_mean_viol_pm2": g["emp_mean_viol_pm2"],
            "emp_mean_viol_pm4": g["emp_mean_viol_pm4"],
            "max_nst": c["max_nst"],
            "q_cut": Q_CUT,
            "mu_lo_dir_bits": -math.log2(c["mu_lo_m"]),
            "mu_hi_dir_bits": -math.log2(c["mu_hi_m"]),
            "mu_lo_uni_bits": -math.log2(c["mu_lo_u_m"]),
            "mu_hi_uni_bits": -math.log2(c["mu_hi_u_m"]),
            "comb_pct_dir": c["comb_lo_m"] / c["mu_lo_m"] * 100.0,
            "pathle_h_eff": pm["h_eff"], "pathle_mu_bits": pm["mu_pl_bits"],
            "pathle_ratio": pm["pl_ratio"],
            "pathle_h_by_q": {str(k): float(v) for k, v in pm["h_by_q"].items()},
            "K1_dir_sample": {str(k): c["K1_dir"][k] for k in (1, 10, 12, 14, 18, 22, 28, 32, 64)},
            "K1_uni_sample": {str(k): c["K1_uni"][k] for k in (1, 10, 12, 14, 18, 22, 28, 32, 64)},
            "K1_dir_full": {str(k): c["K1_dir"][k] for k in range(1, 65)},
            "K1_uni_full": {str(k): c["K1_uni"][k] for k in range(1, 65)},
            "K1_dir_80": c["K1_dir_80"], "K1_uni_80": c["K1_uni_80"],
        }

    out = {
        "study": "SHRINCS-FRAMEUP-04",
        "gate": "Gate A: Joint Width and Threshold Optimization",
        "operator": "T_SandwichTwoON+C4_10+ADJ1 (13-state pointwise-over-B phantom-safe two-sided sandwich unified closure, exact 1/32-bit 5D-CDF PathLe, p_endpoint=1.0)",
        "p_endpoint": P_ENDPOINT,
        "h3_mult": H3_MULT,
        "primes_evaluated": primes,
        "dense_primes": sorted(dense_primes),
        "thresholds_evaluated": thresholds,
        "per_prime_summary": per_m_out,
        "pareto_frontier": pareto,
        "pareto_frontier_2_25": pareto_25,
        "full_grid": grid_rows,
        "elapsed_s": time.time() - t0,
    }
    out_path = DIR / "gate_a_pareto_receipt.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nGate A Pareto sweep complete in {time.time()-t0:.1f}s -> {out_path.name}")


if __name__ == "__main__":
    main()
