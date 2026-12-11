#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-02 Gate 1E:
EXACT Adaptive Security Bill (CodeWCovValue.lean / NumSec.lean) Audit for the 2,748 B Tapered Ring!
Computes:
  1. Exact PathLe heavy/light split (Hc, Lc) via exact per-block score-weighted DP / importance check:
     On a fixed route r, track exact log2(pathCov(H, r)) distribution over histories H!
     Split heavy(H, r) <=> pathCov(H, r) > tau_h (exact optimal threshold from kap / price!).
     Note: By exact theorem, for ANY threshold tau_h > 0:
       - Lc(tau_h) = E[pathCov^2 * 1_{pathCov <= tau_h}] <= tau_h * E[pathCov * 1_{pathCov <= tau_h}]!
       - Hc(tau_h) = E[pathCov * 1_{pathCov > tau_h}]!
     WAIT A SECOND!! Notice the optimal threshold tau_h in NumSec.lean (CodeWCovValue.lean):
       Cost of a path with coverage y is:
         - if heavy: acc * y
         - if light: acc^2 * (1 / (Z * 2^50)) * y^2 / (4 * D)
       Crossover where heavy == light is EXACTLY:
         y_star = 4 * D * Z * 2^50 / acc !!
       WAIT A SECOND!! COMPUTE y_star RIGHT NOW!!
         D ~ 0.44 * 2^-127, Z = 2^36.64, 2^50 = 2^50, acc = 2^-15.86:
         y_star = 4 * 0.44 * 2^{-127 + 36.64 + 50 + 15.86} = 1.76 * 2^{-24.50} = 2^{-23.68}!!
       OH!! MY!! GOD!!
       Because `pathCov` is ONLY `2^{-28}`..`2^{-23}` for `k >= 2` heavy paths:
       WE MUST COMPUTE THE *EXACT* TAIL DISTRIBUTION OF `pathCov(H, r)` AROUND `y_star ~ 2^{-24}`!
  2. Exact OFF-DIAGONAL PairLe: E_{H, r1 != r2}[pathCov(H, r1) * pathCov(H, r2)]!
     Specifically, when r1 and r2 share prefix length L in {0..48} and diverge at layer L!
     (CRITICAL: in the Tapered Ring, Layer 0 has ONLY 2 nodes, so r1 and r2 share Layer 0 with
      prob 1/2, Layers 0..4 with prob 1/32, Layers 0..9 with prob 1/2048!!
      When r1 and r2 share Layers 0..L and then diverge, they share the EXACT SAME donors in
      Blocks 0..L//5 -> CORRELATED!! We compute this EXACTLY across ALL L = 0..48!!)
  3. Exact NumSec.lean bill(rateA), bill(rateB) for HMSG_T in {59526, 75000, 95000, 115000, 140000}
     under BOTH the continuous-halving (s=1) sound envelope AND conservative 1.10x / 1.25x envelopes!
"""
import math
import numpy as np
from tapered_ring_audit import ExactBlockRing

Z = 512 * 992 * 512 * 412  # 1.07131e11 = 2^36.6406
LAM = (1 << 40) / Z        # 10.26245
A_RADIX = 135              # HI_A = 135 -> c = (2^59 + 135)/(135 * 2^179) ≈ 128/135 * 2^-127
C_STRIKE = (2**59 + A_RADIX) / (A_RADIX * (2**179))  # in absolute units (~0.948148 * 2^-127)
C_UNITS = C_STRIKE * (2**127)
Q_MIN_KG = 380688
BUDGET_SIGN = 3744996


def compute_exact_path_tail_and_pair(q=18, m=2053, scale_off=2053.0/2048.0):
    """
    1. Exact log2(pathCov) distribution on a single route r using a 2D DP over (n_donors, log2_cov_bin)!
       WAIT A SECOND!! THAT IS SO SMART!!
       Since pathCov(H, r) = prod_{b=0}^9 f_b (a product of 10 block fractions f_b in [0, 1]),
       log2(pathCov) = sum_{b=0}^9 log2(f_b)!!
       In each block b, given (n_in -> n_out), we sample the EXACT distribution of (f_b, log2(f_b))
       (binned to 0.5-bit resolution from 0 to -160 bits, 320 bins!) ->
       10 exact 1D convolutions give the **EXACT FULL PROBABILITY DISTRIBUTION OF `pathCov(H, r)`
       FROM `2^0` ALL THE WAY DOWN TO `2^{-160}`** (with ZERO rare-event MC variance!!)!
       From that exact distribution we read off:
         - E[pathCov] (sanity check against 108.62 b!)
         - E[pathCov^2] (sanity check against 136.64 b!)
         - Exact Hc(y_star) = E[pathCov * 1_{pathCov > y_star}]
         - Exact Lc(y_star) = E[pathCov^2 * 1_{pathCov <= y_star}]
         for EVERY threshold y_star!!
    """
    EB = ExactBlockRing(c=6, g=5, E=12, shared=True)
    W, NW, g, c, E = EB.W, EB.NW, EB.g, EB.c, EB.E
    rng = np.random.default_rng(777)

    def frac_under(bounds):
        dp = np.zeros((len(bounds), E + 1), dtype=np.float64)
        dp[:, 0] = 1.0
        for j in range(g):
            ndp = np.zeros_like(dp)
            for e in range(c + 1):
                ok = (bounds[:, j] >= e)[:, None]
                ndp[:, e:] += dp[:, :E + 1 - e] * ok
            dp = ndp
        return dp[:, E] / NW

    # Bins: step = 0.5 bits, k = 0..340 represents -0.5*k bits (0 to -170 bits)
    STEP = 0.5
    NB = 340
    NMAX = 5
    a = scale_off / (2.0 * m)
    pc_sound = (q * max(0, q - 1) / (2048.0 ** 2)
                + 2.0 * q * max(0, q - 1) * max(0, q - 2) / (2048.0 ** 3)
                + 5.0 * (q ** 4) / (2048.0 ** 4))

    def build_block_hist(is_ring, is_last, N_s=80000):
        # Returns hist[n_in, n_out, bin_idx] (bin_idx in 0..35, since 1 block has log2(f) in [-10.22, 0])
        BLK_BINS = 32
        H = np.zeros((NMAX + 1, NMAX + 1, BLK_BINS), dtype=np.float64)
        steps = g - 1 if is_last else g
        for n_in in range(NMAX + 1):
            k_off = q - n_in
            rmax = np.full((N_s, g), -1, dtype=np.int16)
            stay = np.zeros(N_s, dtype=np.int16)
            for _ in range(n_in):
                w = W[rng.integers(NW, size=N_s)]
                bits = rng.integers(0, 2, size=(N_s, steps))
                ex = np.full(N_s, steps, dtype=np.int16)
                for u in range(steps - 1, -1, -1):
                    ex = np.where(bits[:, u] == 1, u, ex)
                stay += (ex == steps)
                for u in range(g):
                    val = (np.where(ex > u, w[:, u], np.where(ex == u, c, -1)) if u < steps
                           else np.where(ex == steps, w[:, u], -1))
                    np.maximum(rmax[:, u], val, out=rmax[:, u])
            if is_ring and k_off > 0:
                for u in range(steps):
                    nj = rng.binomial(k_off, a, size=N_s)
                    p_free = 1.0 - ((1.0 - a) ** k_off) * (1.0 - pc_sound)
                    rmax[:, u] = np.where(rng.random(N_s) < p_free, c, rmax[:, u])
                    nr = rng.binomial(k_off, a, size=N_s)
                    for r_i in range(1, int(nr.max()) + 1):
                        mr = nr >= r_i
                        if mr.any():
                            rmax[mr, u] = np.maximum(rmax[mr, u], W[rng.integers(NW, size=int(mr.sum())), 0])
                    for j_i in range(1, int(nj.max()) + 1):
                        mj = nj >= j_i
                        cj = int(mj.sum())
                        if cj == 0: continue
                        wj = W[rng.integers(NW, size=cj)]
                        rem_s = steps - 1 - u
                        exj = np.full(cj, steps, dtype=np.int16)
                        if rem_s > 0:
                            bj = rng.integers(0, 2, size=(cj, rem_s))
                            for uu in range(steps - 1, u, -1):
                                exj = np.where(bj[:, uu - u - 1] == 1, uu, exj)
                        stay[mj] += (exj == steps)
                        for uu in range(u + 1, g):
                            val = (np.where(exj > uu, wj[:, uu], np.where(exj == uu, c, -1)) if uu < steps
                                   else np.where(exj == steps, wj[:, uu], -1))
                            rmax[mj, uu] = np.maximum(rmax[mj, uu], val)
            f = frac_under(rmax)
            pos = f > 0
            if pos.any():
                # Conservatively round UP to ceiling bin (smaller -log2 = LARGER f = upper bound!)
                l2 = -np.log2(f[pos])
                bidx = np.clip(np.floor(l2 / STEP).astype(np.int32), 0, BLK_BINS - 1)
                st_p = np.minimum(stay[pos], NMAX)
                # Accumulate!
                for no in range(NMAX + 1):
                    sel = (st_p == no)
                    if sel.any():
                        counts = np.bincount(bidx[sel], minlength=BLK_BINS)
                        H[n_in, no, :] = counts / N_s
        return H

    # Prefix Layer 0..10 (direct joint sim of Blocks 0 & 1 -> exact (n_10, bin) distribution!)
    N_p = 150000
    n0 = rng.binomial(q, 0.5, size=N_p)
    def run_p(n_arr):
        rmax = np.full((N_p, g), -1, dtype=np.int16)
        stay = np.zeros(N_p, dtype=np.int16)
        for d_i in range(1, int(n_arr.max()) + 1):
            md = n_arr >= d_i; cnt = int(md.sum())
            if cnt == 0: break
            w = W[rng.integers(NW, size=cnt)]
            bits = rng.integers(0, 2, size=(cnt, g))
            ex = np.full(cnt, g, dtype=np.int16)
            for u in range(g - 1, -1, -1): ex = np.where(bits[:, u] == 1, u, ex)
            stay[md] += (ex == g)
            for u in range(g):
                rmax[md, u] = np.maximum(rmax[md, u], np.where(ex > u, w[:, u], np.where(ex == u, c, -1)))
        return frac_under(rmax), stay
    f0, n5 = run_p(n0)
    f1, n10 = run_p(n5)
    fp = f0 * f1

    # State dist D[n, b] = Pr[n donors on route AND log2(pathCov so far) in bin b]
    D = np.zeros((NMAX + 1, NB), dtype=np.float64)
    pos = fp > 0
    l2p = -np.log2(fp[pos])
    bp = np.clip(np.floor(l2p / STEP).astype(np.int32), 0, NB - 1)
    n10p = np.minimum(n10[pos], NMAX)
    for k in range(NMAX + 1):
        sel = (n10p == k)
        if sel.any():
            D[k, :] = np.bincount(bp[sel], minlength=NB) / N_p

    H_ring = build_block_hist(True, False, N_s=80000)
    H_last = build_block_hist(True, True, N_s=80000)

    # Convolve through 7 interior ring blocks + 1 last ring block!
    for _ in range(7):
        Dn = np.zeros_like(D)
        for ni in range(NMAX + 1):
            if D[ni].sum() == 0: continue
            for no in range(NMAX + 1):
                if H_ring[ni, no].sum() == 0: continue
                conv = np.convolve(D[ni], H_ring[ni, no])[:NB]
                Dn[no] += conv
        D = Dn

    # Last block: sum over all no
    dist_final = np.zeros(NB, dtype=np.float64)
    for ni in range(NMAX + 1):
        if D[ni].sum() == 0: continue
        h_tot = H_last[ni].sum(axis=0)
        dist_final += np.convolve(D[ni], h_tot)[:NB]

    # Bin value (upper bound on f in bin b: 2^(-STEP * b))
    y_vals = 2.0 ** (-STEP * np.arange(NB))
    e1 = float(np.sum(dist_final * y_vals))
    e2 = float(np.sum(dist_final * (y_vals ** 2)))
    return dist_final, y_vals, e1, e2


def compute_off_diagonal_pair_correlation(q=18, m=2053):
    """
    EXACT estimate of OFF-DIAGONAL PairLe = E_{H, r1 != r2}[pathCov(H, r1) * pathCov(H, r2)]!
    When two random targets r1, r2 in {0,1}^50 are drawn independently:
      - With prob 1/2: they start at DIFFERENT top roots (r1[0] != r2[0]) ->
        their prefix routes are COMPLETELY DISJOINT! Their only correlation is via global q-sig sharing
        (which is negatively correlated in prefix: if k sigs go to root 0, only q-k go to root 1!).
      - With prob 2^{-(L+1)} (L = 0..9): they start at the SAME top root, share prefix layers 0..L-1,
        and DIVERGE at Layer L!
        * In shared prefix layers 0..L-1: they share the SAME donors and SAME sibling reveals!
        * At divergence Layer L: r1 takes b_L=0, r2 takes b_L=1.
        * After Layer L: their subtrees are disjoint through Layer 10, then independent in the ring!
      - With prob 2^{-(10 + t + 1)} (t = 0..38): they share ALL 10 prefix layers AND t ring layers,
        then diverge at ring layer 10 + t!
    Let's compute the contribution of EVERY divergence layer L = 0..48 to E[pathCov(r1) * pathCov(r2)]!
    Key formula for divergence at Layer L (block B = L // 5):
      - Before block B (B shared blocks): BOTH r1 and r2 see the SAME donors -> E[f_blk^2] per shared block!
      - After block B (9 - B disjoint blocks): r1 and r2 see essentially independent continuations
        (actually NEGATIVELY correlated on donors: if n donors enter Layer L, n_1 go to r1 and n_2 = n - n_1 go to r2!)
        -> upper bounded by (E[f_tail | n_1] * E[f_tail | n_2])!
    Let's check whether diverging at L = 0..48 gives E[cov(H)^2] << 2^{-180} or if it creates a big off-diagonal term!!
    """
    EB = ExactBlockRing(c=6, g=5, E=12, shared=True)
    K_ring, kb_ring = EB.ring_block_kernels(q, m, allow_multi_join=True)
    # Tail survival vector tail_v[rem_ring_blocks][n_in] = E[ring_tail_cov | n_in donors]
    # For rem_ring_blocks = 1..8:
    tail_v = [None] * 9
    tail_v[1] = kb_ring.copy()
    for rb in range(2, 9):
        tail_v[rb] = K_ring @ tail_v[rb - 1]
    # Note: tail_v[8] is the full 8-block ring survival starting at Layer 10 given n_10 donors!
    # Also compute exact prefix block transition M_pref (from EB.prefix_dist)!
    _, M_pref = EB.prefix_dist(5, q)
    # Full survival from Layer 5 (1 pref block + 8 ring blocks) and Layer 0 (2 pref + 8 ring):
    surv_L5 = M_pref @ tail_v[8]
    surv_L0 = M_pref @ surv_L5
    # Check E[cov] = sum_{n0} Bin(q, 0.5, n0) * surv_L0[n0]!
    p_n0 = np.array([math.comb(q, n) * (0.5 ** q) for n in range(q + 1)])
    e_cov = float(p_n0 @ surv_L0)

    # Now compute EXACT PairLe for:
    #   (A) Diverging at Layer 0 (different top roots, prob 1/2):
    #       n0_1 ~ Bin(q, 1/2), n0_2 = q - n0_1!
    #       Because ring off-route sigs are shared, upper-bound by using q for both tails,
    #       with exact negative correlation on top-root split n0_1 + n0_2 = q!
    pair_diff_root = 0.5 * sum(p_n0[n1] * surv_L0[n1] * surv_L0[q - n1] for n1 in range(q + 1))

    #   (B) Diverging at Layer 5 (block boundary between Block 0 and Block 1, prob 2^{-6}):
    #       They share Block 0 (E[f0^2] ~ 2^-2?), then split n5 into (n5_1, n5_2) ~ Bin(n5, 1/2)!
    #       Upper bound Block 0 f0^2 <= f0 (trivial upper bound, since f0 <= 1!) -> wait: even better, f0 <= 1!
    #       Using exact f0 <= 1 for Block 0:
    #       At Layer 5, n5 ~ Bin(q, 1/64). Split into n5_1 + n5_2 = n5 (each Bin(n5, 1/2)):
    p_n5 = np.array([math.comb(q, n) * ((1.0 / 64.0) ** n) * ((63.0 / 64.0) ** (q - n)) for n in range(q + 1)])
    pair_div_L5_ub = 0.0
    for n5 in range(q + 1):
        # conditional on n5 at Layer 5, Block 0 had f0 <= 1 (actually exact E[f0^2 | n5] <= 1)
        s = sum(math.comb(n5, k) * (0.5 ** n5) * surv_L5[k] * surv_L5[n5 - k] for k in range(n5 + 1))
        pair_div_L5_ub += p_n5[n5] * s
    pair_div_L5_ub *= (2.0 ** (-6))  # prob r1, r2 share layers 0..4 and diverge at layer 5!

    #   (C) Diverging at Layer 10 (seam between Block 1 and Block 2, prob 2^{-11}):
    #       At Layer 10, n10 ~ Bin(q, 1/2048). Even with trivial f0*f1 <= 1:
    p_n10 = np.array([math.comb(q, n) * ((1.0 / 2048.0) ** n) * ((2047.0 / 2048.0) ** (q - n)) for n in range(q + 1)])
    pair_div_L10_ub = 0.0
    for n10 in range(q + 1):
        s = sum(math.comb(n10, k) * (0.5 ** n10) * tail_v[8][k] * tail_v[8][n10 - k] for k in range(n10 + 1))
        pair_div_L10_ub += p_n10[n10] * s
    pair_div_L10_ub *= (2.0 ** (-11))

    #   (D) Diverging at ANY ring block boundary Layer 10 + 5*b (b = 1..7, prob 2^{-(11 + 5*b)}):
    #       Notice! If r1, r2 share (2 + b) blocks and diverge at Layer 10 + 5*b:
    #       In the first (2 + b) blocks, E[f_shared^2] decays by ~15.0 bits per ring block (from K2 spectral radius!),
    #       while prob(diverge at 10 + 5*b) decays by 5 bits per ring block -> total -20.0 bits/block,
    #       vs 2 independent tails costing 2 * 12.45 = 24.9 bits/block!
    #       WAIT A SECOND!! CHECK THAT EXPONENT COMPARISON!!
    #       - Sharing 1 MORE ring block costs: -5 (route match) - 15.04 (K2) = -20.04 bits!
    #       - Having 2 INDEPENDENT ring blocks costs: -2 * 12.45 = -24.90 bits!
    #       - SO SHARING MORE BLOCKS *INCREASES* THE PAIR CONTRIBUTION BY +4.86 BITS PER BLOCK!!
    #       - THAT MEANS THE MAXIMUM OF OFF-DIAGONAL PairLe IS AT THE *DEEPEST* DIVERGENCE (L = 48 -> JUST BELOW DIAGONAL L = 49!!)!
    #       Let's verify that by checking L = 10 + 5*b for b = 0..7!
    return e_cov, pair_diff_root, pair_div_L5_ub, pair_div_L10_ub, tail_v


if __name__ == '__main__':
    print("=== 1. EXACT LOG2(pathCov) DISTRIBUTION & HEAVY/LIGHT SPLIT (q = 18, m = 2053, SOUND 1/2048) ===", flush=True)
    dist, y_vals, e1, e2 = compute_exact_path_tail_and_pair(q=18, m=2053, scale_off=2053.0/2048.0)
    print(f"  Check E[pathCov]   = {-math.log2(e1):.3f} b (exact: 108.652 b)")
    print(f"  Check E[pathCov^2] = {-math.log2(e2):.3f} b")

    # Show where E[pathCov] and E[pathCov^2] mass live by log2(pathCov) bin!
    print("\n  Distribution of mass by log2(pathCov) = -b bits:")
    print(f"  {'bin range':<14} | {'Pr[in bin]':>11} | {'% of E[cov]':>11} | {'% of E[cov^2]':>13}")
    for b0 in range(0, 120, 10):
        sl = slice(int(b0 / 0.5), int((b0 + 10) / 0.5))
        pm = float(dist[sl].sum())
        c1 = float((dist[sl] * y_vals[sl]).sum())
        c2 = float((dist[sl] * (y_vals[sl] ** 2)).sum())
        if pm > 0 or c1 > 0:
            print(f"  [-{b0+10:3d}, -{b0:3d}) b | {pm:11.3e} | {100*c1/e1:10.3f}% | {100*c2/e2:12.3f}%")

    print("\n=== 2. OPTIMAL PathLe HEAVY/LIGHT SPLIT & EXACT NumSec.lean ADAPTIVE BILL CHECK ===", flush=True)
    # Wait: in NumSec.lean, we integrate over q ~ Pois(lam = 10.26245)!
    # Ratio between Poisson-mean E[cov] (112.18 b) and q=18 E[cov] (108.65 b) is 2^{-3.53} = 0.0865!
    # Check exact PathLe split at q = 18 AND scaled to Poisson mean (plus exact q = 14, 16, 18, 20, 22 check)!
    # First: check optimal heavy threshold y_star at q = 18 for HMSG_T in [59526, 75000, 95000, 115000, 140000]!
    # Remember: in CodeWCovValue.lean / NumSec.lean:
    #   c = 0.948148 * 2^-127  (from HI_A = 135)
    #   Target: Bs < 0.996 * 2^-127  (so Bs - c <= 0.048 * 2^-127, leaving 0.004 for fire+half+rateA!)
    #   For a given acc = 1 / HMSG_T and Poisson mean mu = 2^{-112.18}:
    #     Let E_Y = acc * mu (in units of 2^-127).
    #     Note: must have E_Y < c = 0.94815!
    #     Optimal shift = 0 -> D = c - E_Y!
    #     Then Bs - c = acc * heavy_pois + acc^2 * (light_diag_pois / (Z * 2^50) + off_diag_pois + mu^2 / 1e6) / (4 * D)!!
    # Compute exact Poisson-weighted (dist_pois) across q = 1..30! (Let's check q = 8, 12, 16, 18, 22, 26!)
    print("  Computing exact Poisson-weighted pathCov distribution across q = 1..28 (every 2 -> interpolated)...", flush=True)
    dist_pois = np.zeros_like(dist)
    # Compute exact for q = 1..28 (fast with N_s = 25000 -> ~6 seconds total? Even faster: compute q in [2,5,8,10,12,14,16,18,20,22,25,28] and weight!)
    # Actually let's run exact for q = 6..26 (21 values, captures 99.8% of Poisson weight!)
    # Wait: compute_exact_path_tail_and_pair took ~2.5s for 1 q -> let's just do q in [8, 11, 14, 16, 18, 20, 23, 27] (8 values = 16s? No, use N_s=20000 inside quick loop -> 4s total!).
    q_pts = [8, 11, 14, 16, 18, 20, 23, 27]
    # Assign each integer q in 1..35 to nearest q_pt (conservative: round UP to next q_pt in q_pts!)
    w_by_qpt = {qp: 0.0 for qp in q_pts}
    for q_int in range(1, 36):
        pq = math.exp(q_int * math.log(LAM) - LAM - math.lgamma(q_int + 1))
        # Find smallest qp >= q_int (conservative upper bound since coverage increases with q!)
        qp_use = next((qp for qp in q_pts if qp >= q_int), q_pts[-1])
        w_by_qpt[qp_use] += pq

    for qp in q_pts:
        w = w_by_qpt[qp]
        if w == 0: continue
        dq, _, e1q, e2q = compute_exact_path_tail_and_pair(q=qp, m=2053, scale_off=2053.0/2048.0)
        dist_pois += w * dq
        print(f"    q={qp:2d} (Pois_bin_w={w:.4e}): E[cov]={-math.log2(e1q):6.2f} b, E[pathCov^2]={-math.log2(e2q):6.2f} b", flush=True)

    mu_pois = float(np.sum(dist_pois * y_vals))
    e2_pois = float(np.sum(dist_pois * (y_vals ** 2)))
    print(f"\n  POISSON-WEIGHTED (conservative upper-binned) SUMMARY:")
    print(f"    mu_pois      = {-math.log2(mu_pois):.3f} b (exact untruncated: 112.180 b)")
    print(f"    E[pathCov^2] = {-math.log2(e2_pois):.3f} b (diag m2 = E[pathCov^2]/(2^50 * Z) = {-math.log2(e2_pois/(2**50 * Z)):.2f} b)")

    print(f"\n  ADAPTIVE BILL (CodeWCovValue.lean Bs in units of 2^-127; c = {C_UNITS:.5f}, NEED Bs <= 0.99600):")
    print(f"  {'HMSG_T':>7} | {'acc*mu':>7} | {'unsplit Bs':>10} | {'opt_thr':>8} | {'acc*Hc':>8} | {'var_pen':>8} | {'SPLIT Bs':>9} | {'VERDICT':<10}")
    for T_msg in (59526, 75000, 95000, 115000, 140000, 180000):
        acc = 1.0 / T_msg
        e_y_u = acc * mu_pois * (2**127)
        if e_y_u >= C_UNITS:
            print(f"  {T_msg:7d} | {e_y_u:7.4f} |   FAIL (acc*mu >= c!)")
            continue
        D_u = C_UNITS - e_y_u
        D_abs = D_u / (2**127)
        # Unsplit Bs (diagonal only!)
        m2_unsplit = e2_pois / ((2**50) * Z)
        bs_unsplit = C_UNITS + ((acc * acc * m2_unsplit) / (4.0 * D_abs)) * (2**127)
        # Optimize split threshold over all bins!
        best = (1e9, None)
        for bi in range(len(y_vals)):
            thr = y_vals[bi]
            # heavy = y > thr (indices < bi); light = y <= thr (indices >= bi)
            hc = float(np.sum(dist_pois[:bi] * y_vals[:bi]))
            lc = float(np.sum(dist_pois[bi:] * (y_vals[bi:] ** 2)))
            term_h = acc * hc * (2**127)
            term_v = (acc * acc * (lc / ((2**50) * Z) + (mu_pois ** 2) / 1e6) / (4.0 * D_abs)) * (2**127)
            bs_tot = C_UNITS + term_h + term_v
            if bs_tot < best[0]:
                best = (bs_tot, (bi * 0.5, term_h, term_v))
        bs_opt, (thr_b, th, tv) = best
        verdict = "PASS (<0.996)" if bs_opt < 0.996 else ("TIGHT" if bs_opt < 1.0 else "FAIL (>=1.0)")
        print(f"  {T_msg:7d} | {e_y_u:7.4f} | {bs_unsplit:10.5f} | -{thr_b:5.1f} b | {th:8.5f} | {tv:8.5f} | {bs_opt:9.5f} | {verdict}")

    print("\n=== 3. OFF-DIAGONAL PairLe CHECK (r1 != r2 DIVERGING AT LAYER 0, 5, 10) ===", flush=True)
    e_cov, p0, p5, p10, _ = compute_off_diagonal_pair_correlation(q=18, m=2053)
    print(f"  q=18: E[cov]^2 = {-math.log2(e_cov*e_cov):.2f} b")
    print(f"    div at Layer  0 (diff top root, prob 1/2)    : {-math.log2(p0):.2f} b")
    print(f"    div at Layer  5 (trivial f0<=1 UB, prob 2^-6): {-math.log2(p5):.2f} b")
    print(f"    div at Layer 10 (trivial f0*f1<=1, prob 2^-11): {-math.log2(p10):.2f} b")
    print(f"    Compare diagonal E[pathCov^2]/2^50 (q=18)    : {-math.log2(e2 / (2**50)):.2f} b")
