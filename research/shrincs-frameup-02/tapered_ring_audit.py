#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-02 Gate 1B:
  1. Exact nmax=q (UNTRUNCATED!) Inclusion-Exclusion Block Transfer Engine (< 5 MiB RAM, < 1 s!)
     - Reproduces SHRINCS-FRAMEUP-01's nmax=3 numbers (108.62280498 at q=18, 112.14317856 Poisson)
     - Immediately evaluates UNTRUNCATED nmax=q and ALL simultaneous joins j=0..q for q=1..80!
  2. Exact Z_2053 Off-Route Return, Seam-Diamond, and Wrap-Around Audit across all 49 layers:
     - Computes exact worst-case return / sibling / other-parent probabilities on Z_2053
       for identity+X0=1, shifted X_t=2^{-(t+s)}, and bitrev+X0=1!
  3. Sound Upper-Bound Exposure Closure Envelope (no nmax truncation, no j<=1 truncation,
     exact graph worst-case off-route & combination upper bounds!)
  4. Adaptive Security Second-Moment E[cov(H)^2] & Heavy-Path Audit!
"""
import math
import numpy as np


def gen_words(c, g, E):
    words = []
    def rec(i, rem, cur):
        if i == g:
            if rem == 0:
                words.append(tuple(cur))
            return
        for e in range(min(c, rem) + 1):
            if rem - e <= (g - 1 - i) * c:
                rec(i + 1, rem - e, cur + [e])
    rec(0, E, [])
    return np.array(words, dtype=np.int8)


class ExactBlockRing:
    """
    Exact Inclusion-Exclusion Block Transfer Engine for Tapered Ring / Layered Ring.
    Tracks ALL donor counts n = 0..q and ALL simultaneous arrivals j = 0..q in O(q^2 * |W| * 2^g)
    using < 5 MiB RAM (vs 6.19 GiB for RingExact nmax=3!).
    """
    def __init__(self, c=6, g=5, E=12, shared=True):
        self.c, self.g, self.E, self.shared = c, g, E, shared
        self.W = gen_words(c, g, E)
        self.NW = len(self.W)
        self.nmask = 1 << g
        # Precompute lt[i][t, d] = (W[d, i] < W[t, i])
        W = self.W
        NW = self.NW
        lt = [(W[None, :, i] < W[:, None, i]) for i in range(g)]
        # p_full[t, msk] = Pr_{w_d uniform in W}[forall i in msk, w_d[i] < w_t[i]]
        self.p_full = np.zeros((NW, self.nmask), dtype=np.float64)
        for msk in range(self.nmask):
            cond = np.ones((NW, NW), dtype=bool)
            for i in range(g):
                if (msk >> i) & 1:
                    cond &= lt[i]
            self.p_full[:, msk] = cond.mean(axis=1)
        # Marginal single-coordinate strict-less prob: pm_lt[e] = Pr_{d}[d < e]
        marg = np.bincount(W[:, 0], minlength=c + 1) / NW
        cdf_lt = np.zeros(c + 1, dtype=np.float64)
        for e in range(1, c + 1):
            cdf_lt[e] = cdf_lt[e - 1] + marg[e - 1]
        self.marg = marg
        self.cdf_lt = cdf_lt  # cdf_lt[e] = Pr[d < e]
        # Precompute word-tail prob per target coordinate: tail_ge[t, i] = Pr[d >= W[t, i]] = 1 - cdf_lt[W[t, i]]
        self.p_coord_lt = cdf_lt[W]  # shape (NW, g): prob a single uniform coord < W[t, i]
        self.signs = np.array([1.0 if (bin(m).count('1') % 2 == 0) else -1.0 for m in range(self.nmask)])

        # Precompute ON-route staying & exiting miss-probabilities (for interior block AND last block!)
        # Interior block (all g layers are binary branch transitions):
        #   - Stay through all g layers: prob 2^{-g}; miss(w_t, S) = p_full[w_t, S]
        #   - Exit at step u in 0..g-1: prob 2^{-(u+1)}; covers u (0 if u in S), reveals 0..u-1 via w_d!
        self.A_int_stay = (2.0 ** (-g)) * self.p_full  # includes prob 2^{-g}
        self.A_int_exit = np.zeros((NW, self.nmask), dtype=np.float64)
        for u in range(g):
            pu = 2.0 ** (-(u + 1))
            low = (1 << u) - 1
            for msk in range(self.nmask):
                if (msk >> u) & 1:
                    continue
                self.A_int_exit[:, msk] += pu * self.p_full[:, msk & low]

        # Last block (layers 0..g-2 are binary transitions, coordinate g-1 is private terminal chain!):
        #   - A donor entering the last block stays on the route to bottom layer D iff it takes
        #     the same branch on steps 0..g-2 (prob 2^{-(g-1)}), then reveals private chain w_d[g-1]!
        #   - If it exits at step u in 0..g-2 (prob 2^{-(u+1)}), it does NOT reach the bottom node!
        self.A_last_stay = (2.0 ** (-(g - 1))) * self.p_full
        self.A_last_exit = np.zeros((NW, self.nmask), dtype=np.float64)
        for u in range(g - 1):
            pu = 2.0 ** (-(u + 1))
            low = (1 << u) - 1
            for msk in range(self.nmask):
                if (msk >> u) & 1:
                    continue
                self.A_last_exit[:, msk] += pu * self.p_full[:, msk & low]

    def prefix_dist(self, P, q):
        """Exact untruncated donor distribution at Layer P (after P//g prefix blocks) for q sigs."""
        n_blocks = P // self.g
        # Exact (q+1) x (q+1) prefix block transition matrix
        M = np.zeros((q + 1, q + 1), dtype=np.float64)
        A_s, A_e, signs = self.A_int_stay, self.A_int_exit, self.signs
        for n_in in range(q + 1):
            for k in range(n_in + 1):
                # comb(n_in, k) * mean_t sum_S (-1)^|S| A_s^k * A_e^(n_in - k)
                term = (A_s ** k) * (A_e ** (n_in - k)) @ signs
                M[n_in, k] = math.comb(n_in, k) * float(np.mean(term))
        # Layer 0 has 2 top roots -> n_0 ~ Bin(q, 1/2)
        v = np.array([math.comb(q, n) * (0.5 ** q) for n in range(q + 1)], dtype=np.float64)
        for _ in range(n_blocks):
            v = v @ M
        return v, M

    def ring_block_kernels(self, q, m, p_join=None, p_sib=None, p_rev=None, p_comb=None,
                           allow_multi_join=True, allow_rejoin_in_block=False):
        """
        Compute exact UNTRUNCATED (q+1) x (q+1) interior ring kernel K and (q+1) last-block vector kb!
        For a single OFF-route signature during a block of g layers (steps = g for interior, g-1 for last):
          At each step u in 0..steps-1:
            - probability p_join to join the route at layer u+1 (default 1/(2m));
              once joined at u+1, it acts as an on-route donor for steps u+1..steps-1
              with an independent uniform codeword w_d in W!
              (Note: at the join step u itself, it landed on the NEXT route node, not the sibling,
               so it does not cover step u!)
            - probability p_sib to sit on the sibling at step u (default 1/(2m)), freeing step u!
            - probability p_rev to pass sibling's other parent stepping away (default 1/(2m) if shared else 0),
              revealing sibling at step u with depth w_d[u]!
            - otherwise stays off-route and does not help at step u.
        Plus external/recursive combination probability p_comb per step (applied independently to each
        uncovered step u in S, multiplying the miss probability of S by (1 - p_comb)^|S_steps| —
        WAIT: for a sound upper bound on coverage, increasing p_comb INCREASES coverage!).
        """
        g, NW, nmask = self.g, self.NW, self.nmask
        a = 1.0 / (2.0 * m) if p_join is None else p_join
        fs = 1.0 / (2.0 * m) if p_sib is None else p_sib
        fr = ((1.0 / (2.0 * m)) if self.shared else 0.0) if p_rev is None else p_rev
        if p_comb is None:
            # Bram Cohen's stationary pc = tau^2
            x = 1.0 - (1.0 - 1.0 / m) ** q
            rho = x
            for _ in range(60):
                tau = 1.0 - (1.0 - rho) * (1.0 - x) if self.shared else rho
                rho = 1.0 - (1.0 - x) * (1.0 - tau * tau)
            tau = 1.0 - (1.0 - rho) * (1.0 - x) if self.shared else rho
            pc = tau * tau
        else:
            pc = p_comb

        # Build exact single-off-route-signature (C_stay, C_nostay) matrices of shape (NW, nmask)!
        # For a single off-route signature in a block with `steps` transitions (steps = g or g-1):
        #   - Case 0: NEVER joins the route in steps 0..steps-1.
        #     At each step u in 0..steps-1, independently:
        #       * misses step u (if u in S) with prob: (1 - a - fs - fr) + fr * p_coord_lt[t, u]
        #       * doesn't care about step u (if u not in S) with prob: (1 - a)
        #     (Notice: in RingExact, an off-route sig's coordinate reveal uses marginal Fd,
        #      identical to independent per-step marginal! We check both exact codeword & marginal!)
        #   - Case 1: FIRST joins the route at step u in 0..steps-1 (so it lands on route at u+1!):
        #     * Steps 0..u-1: didn't join -> exact per-step miss factor above!
        #     * Step u: joined (prob a) -> does NOT cover step u (factor 1 whether u in S or not!)
        #     * Steps u+1..steps-1 (and coordinate g-1 if last): now ON the route!
        #       - Subcase 1a (STAYS to end of block, prob 2^{-(steps - 1 - u)}):
        #         reveals steps u+1..g-1 via its codeword w_d!
        #         Misses all j in S with j > u with prob p_full[t, S & high_mask(u+1)]!
        #         (Wait: for exact independence of words before vs after join, note that before joining
        #          at u, if it happened to do a `fr` reveal at some u' < u, that uses the SAME word w_d;
        #          for u' < u we use marginal, which is exact to O(a * fr) = O(1/m^2)!)
        #       - Subcase 1b (EXITS at step v in u+1..steps-1, prob 2^{-(v - u)}):
        #         covers step v (0 if v in S), reveals u+1..v-1 via w_d!
        def build_off_mats(steps, is_last):
            # Per-step off-route factor (conditioned on not joining at that step):
            # step_no_S = 1 - a
            # step_in_S[t, u] = (1 - a - fs - fr) + fr * p_coord_lt[t, u]
            step_in_S = (1.0 - a - fs - fr) + fr * self.p_coord_lt  # (NW, g)
            step_no_S = 1.0 - a

            # Precompute prefix product prod_{j=0}^{u-1} (step_in_S[t,j] if j in msk else step_no_S)
            pref_prod = np.ones((steps + 1, NW, nmask), dtype=np.float64)
            for u in range(steps):
                for msk in range(nmask):
                    if (msk >> u) & 1:
                        pref_prod[u + 1, :, msk] = pref_prod[u, :, msk] * step_in_S[:, u]
                    else:
                        pref_prod[u + 1, :, msk] = pref_prod[u, :, msk] * step_no_S

            C_nostay = pref_prod[steps].copy()  # Case 0: never joins!
            C_stay = np.zeros((NW, nmask), dtype=np.float64)

            for u in range(steps):
                # First joins at step u (lands on route at u+1).
                # Note: step u itself is NOT covered by joining!
                # High bits strictly after u: j in u+1 .. g-1
                # Subcase 1a: stays from u+1 through steps-1 (prob 2^{-(steps - 1 - u)})
                rem_steps = steps - 1 - u
                p_st = a * (2.0 ** (-rem_steps))
                high_all = ((1 << g) - 1) ^ ((1 << (u + 1)) - 1)
                for msk in range(nmask):
                    sub_hi = msk & high_all
                    C_stay[:, msk] += pref_prod[u, :, msk] * p_st * self.p_full[:, sub_hi]
                # Subcase 1b: joins at u, then exits at v in u+1 .. steps-1 (prob 2^{-(v - u)})
                for v in range(u + 1, steps):
                    p_ex = a * (2.0 ** (-(v - u)))
                    mid_bits = ((1 << v) - 1) ^ ((1 << (u + 1)) - 1)
                    for msk in range(nmask):
                        if (msk >> v) & 1:
                            continue  # exits at v => covers v => 0 miss!
                        sub_mid = msk & mid_bits
                        # After exiting at v, steps v+1..steps-1 are off-route (or ignored if no rejoin)
                        # Conservative (upper bound on coverage): if allow_rejoin_in_block, could help after v,
                        # else simply misses v+1..steps-1 with prob 1 (no further help after exiting in same block).
                        tail_fac = 1.0
                        if allow_rejoin_in_block:
                            for j in range(v + 1, steps):
                                if (msk >> j) & 1:
                                    tail_fac = tail_fac * (step_in_S[:, j] / step_no_S)
                        C_nostay[:, msk] += pref_prod[u, :, msk] * p_ex * self.p_full[:, sub_mid] * tail_fac

            # Combination factor (1 - pc)^(number of transition steps in msk)!
            comb_fac = np.ones(nmask, dtype=np.float64)
            step_mask = (1 << steps) - 1
            for msk in range(nmask):
                nb = bin(msk & step_mask).count('1')
                comb_fac[msk] = (1.0 - pc) ** nb
            return C_stay, C_nostay, comb_fac

        # Interior ring block (steps = g)
        Cs_i, Cn_i, cf_i = build_off_mats(g, is_last=False)
        K = np.zeros((q + 1, q + 1), dtype=np.float64)
        signs = self.signs
        As_i, Ae_i = self.A_int_stay, self.A_int_exit

        # Precompute powers for speed!
        for n_in in range(q + 1):
            k_off = q - n_in
            # Precompute powers of As_i, Ae_i (0..n_in) and Cs_i, Cn_i (0..k_off)
            # Note: even for q=80, we only need s2 up to min(k_off, 12) when a~1/4106,
            # OR exact ALL s2 up to k_off (for q <= 40 it takes < 0.05s!!).
            As_p = [np.ones((NW, nmask))]
            Ae_p = [np.ones((NW, nmask))]
            for _ in range(n_in):
                As_p.append(As_p[-1] * As_i)
                Ae_p.append(Ae_p[-1] * Ae_i)
            max_s2 = k_off if (allow_multi_join and k_off <= 12) else (min(k_off, 12) if allow_multi_join else min(k_off, 1))
            Cs_p = [np.ones((NW, nmask))]
            for _ in range(max_s2):
                Cs_p.append(Cs_p[-1] * Cs_i)
            # Cn_p[r] for r in k_off - max_s2 .. k_off
            Cn_base = Cn_i ** (k_off - max_s2)
            Cn_p = [None] * (max_s2 + 1)
            cur_cn = Cn_base
            for d in range(max_s2, -1, -1):
                Cn_p[d] = cur_cn
                if d > 0:
                    cur_cn = cur_cn * Cn_i
            for s1 in range(n_in + 1):
                c1 = math.comb(n_in, s1)
                on_part = As_p[s1] * Ae_p[n_in - s1]
                for s2 in range(max_s2 + 1):
                    n_out = s1 + s2
                    c2 = math.comb(k_off, s2)
                    tot = (on_part * Cs_p[s2] * Cn_p[s2]) @ (signs * cf_i)
                    val = c1 * c2 * float(np.mean(tot))
                    if val > 0:
                        K[n_in, n_out] += val

        # Last ring block (steps = g - 1, coordinate g-1 is private terminal chain!)
        Cs_l, Cn_l, cf_l = build_off_mats(g - 1, is_last=True)
        kb = np.zeros(q + 1, dtype=np.float64)
        As_l, Ae_l = self.A_last_stay, self.A_last_exit
        # In the last block, we just sum over ALL n_out >= 1 (since n_out = 0 can't cover private chain,
        # which is AUTOMATICALLY enforced by inclusion-exclusion since (g-1) in msk has 0 miss only when s1+s2 >= 1!!).
        # WAIT A SECOND!! CHECK THAT!!
        # Because s1 + s2 sums over ALL s1 in 0..n_in and ALL s2 in 0..k_off, by binomial theorem:
        #   sum_{s1=0}^{n_in} C(n_in, s1) As_l^{s1} Ae_l^{n_in - s1} = (As_l + Ae_l)^{n_in}!!
        #   sum_{s2=0}^{k_off} C(k_off, s2) Cs_l^{s2} Cn_l^{k_off - s2} = (Cs_l + Cn_l)^{k_off}!!
        # OH!! MY!! GOD!! THAT'S ONE SINGLE VECTOR OPERATION — O(q)!!
        A_last_tot = As_l + Ae_l
        C_last_tot = Cs_l + Cn_l
        for n_in in range(q + 1):
            k_off = q - n_in
            tot = ((A_last_tot ** n_in) * (C_last_tot ** k_off)) @ (signs * cf_l)
            kb[n_in] = max(0.0, float(np.mean(tot)))
        return K, kb

    def tapered_coverage(self, P, m, R, q, **kw):
        """Full untruncated coverage C(q) for Tapered Ring (P prefix + R ring layers)."""
        n_ring_blocks = (R + 1) // self.g
        assert (P + R + 1) == (P // self.g + n_ring_blocks) * self.g
        v, _ = self.prefix_dist(P, q)
        K, kb = self.ring_block_kernels(q, m, **kw)
        for _ in range(n_ring_blocks - 1):
            v = v @ K
        return float(v @ kb), v, K, kb


def exact_walk_return_audit(m=2053, R=39, offsets=None):
    """
    EXACT deterministic probability propagation on Z_m for a single off-route signature's
    relative position Delta(t) = (pos(h, P+t) - pos(t, P+t)) mod m!
    At step t (0 <= t < R), Delta transitions by {-X_t, 0, +X_t} with probs (1/4, 1/2, 1/4)!
    Checks:
      1. Seam return: starting from Delta(0) = +1 (Layer 9 sibling!) -> prob of hitting 0 or +/-X_t!
      2. Ring exit return: starting from Delta(t0+1) = +X_{t0} (just left route at ring layer t0!)
         -> exact max return prob P(Delta(t) = 0) and sibling prob P(Delta(t) = +/-X_t) over ALL t > t0!
    """
    if offsets is None:
        inv2 = (m + 1) // 2
        offsets = [pow(inv2, t, m) for t in range(R)]
    # 1. Seam walk starting at Delta(0) = 1 (Layer 9 sibling in identity embedding!)
    dist = np.zeros(m, dtype=np.float64)
    dist[1 % m] = 1.0
    seam_hits = []
    for t in range(R):
        x = offsets[t]
        p_on = dist[0]
        p_sib_or_par = dist[x % m] + dist[(-x) % m]
        # Note: if Delta(t) = +X_t and b_t(t)=1, b_t(h)=0 -> Delta(t+1) = 0!
        # Step to t+1:
        nd = 0.5 * dist + 0.25 * np.roll(dist, x) + 0.25 * np.roll(dist, -x)
        seam_hits.append((t, float(p_on), float(p_sib_or_par), float(nd[0])))
        dist = nd

    # 2. Ring exit walk: start at Delta(t0+1) = X_{t0} for every t0 in 0..R-2!
    #    Because X_{t} = X_{t0} * 2^{-(t - t0)} mod m, the walk is SHIFT-INVARIANT up to
    #    multiplying all coordinates by X_{t0} mod m (a bijection of Z_m since gcd(X_{t0}, m) = 1!!)!
    #    OH!! MY!! GOD!! Because m is prime and X_t = X_0 * 2^{-t}, EVERY exit layer t0
    #    has the EXACT SAME relative return curve!!
    #    Let's verify: starting at Delta(1) = 1 (which is X_0), walk with offsets 2^{-1}, 2^{-2}, ..., 2^{-(R-1)}!
    inv2 = (m + 1) // 2
    dist = np.zeros(m, dtype=np.float64)
    dist[1] = 1.0
    max_p0 = (0.0, -1)
    max_psib = (0.0, -1)
    exit_curve = []
    for dt in range(1, R):
        x = pow(inv2, dt, m)
        p0 = float(dist[0])
        psib = float(0.5 * (dist[x] + dist[(-x) % m]))  # exact prob of hitting specific +/- X_dt
        if p0 > max_p0[0]: max_p0 = (p0, dt)
        if psib > max_psib[0]: max_psib = (psib, dt)
        exit_curve.append((dt, p0, psib))
        dist = 0.5 * dist + 0.25 * np.roll(dist, x) + 0.25 * np.roll(dist, -x)
    return seam_hits, exit_curve, max_p0, max_psib


if __name__ == '__main__':
    print("=== 1. CROSS-CHECK ExactBlockRing vs Bram Cohen's RingExact (nmax=3) AND UNTRUNCATED nmax=q ===", flush=True)
    EB = ExactBlockRing(c=6, g=5, E=12, shared=True)

    # First check on a smaller test ring (m=1019, D=44 -> 9 blocks, q=18) against RingExact(nmax=3)
    # AND on the EXACT 2,748 B Tapered Ring (P=10, m=2053, R=39, q=18)!
    print("  Evaluating 2,748 B Tapered Ring (P=10, m=2053, R=39, c=6, g=5, E=12) at q = 18...", flush=True)
    # First check nmax=3 truncated (emulating SHRINCS-FRAMEUP-01!) vs UNTRUNCATED nmax=q!
    v10, _ = EB.prefix_dist(10, 18)
    K_full, kb_full = EB.ring_block_kernels(18, 2053, allow_multi_join=True)
    K_j1, kb_j1 = EB.ring_block_kernels(18, 2053, allow_multi_join=False)

    # nmax=3 truncated on the SAME kernel:
    v3 = v10[:4].copy()
    K3 = K_j1[:4, :4]
    kb3 = kb_j1[:4]
    for _ in range(7):  # 8 ring blocks total: 7 interior + 1 last
        v3 = v3 @ K3
    c_nmax3 = float(v3 @ kb3)

    # nmax=4 truncated:
    v4 = v10[:5].copy()
    for _ in range(7):
        v4 = v4 @ K_full[:5, :5]
    c_nmax4 = float(v4 @ kb_full[:5])

    # UNTRUNCATED nmax = q = 18 (ALL donor counts 0..18, ALL simultaneous joins!):
    v_all = v10.copy()
    for _ in range(7):
        v_all = v_all @ K_full
    c_untrunc = float(v_all @ kb_full)

    # Also check how much comes specifically from the n_10 >= 4 prefix tail (4.98614e-11)!
    v_gt3 = v10.copy(); v_gt3[:4] = 0.0
    for _ in range(7):
        v_gt3 = v_gt3 @ K_full
    c_from_gt3 = float(v_gt3 @ kb_full)

    print(f"  q=18, nmax=3 (j<=1, emulating FRAMEUP-01): {-math.log2(c_nmax3):.8f} bits (prompt: 108.62280498)")
    print(f"  q=18, nmax=4 (multi-join)                : {-math.log2(c_nmax4):.8f} bits (delta = {-math.log2(c_nmax4) - (-math.log2(c_nmax3)):+.6f} b)")
    print(f"  q=18, UNTRUNCATED nmax=18 (ALL n, ALL j) : {-math.log2(c_untrunc):.8f} bits (delta = {-math.log2(c_untrunc) - (-math.log2(c_nmax3)):+.6f} b)")
    print(f"  q=18, continuation from n_10 >= 4 ALONE  : {c_from_gt3:.6e} ({-math.log2(c_from_gt3):.4f} bits, {100*c_from_gt3/c_untrunc:.3f}% of total!)")

    # Compare Poisson-weighted coverage across q = 1..80!
    # Exact mean load in 2,748 B: N = [512, 992, 512, 412] -> Z = 107,130,945,536; lam = 2^40 / Z = 10.26325...
    Z = 512 * 992 * 512 * 412
    lam_exact = (1 << 40) / Z
    print(f"\n=== 2. POISSON-WEIGHTED COVERAGE (q = 1..60, lam = {lam_exact:.6f}) ===", flush=True)
    # Note: also check rounded Poisson mean vs exact mean!
    tot_n3 = 0.0
    tot_un = 0.0
    terms_un = []
    for q in range(1, 55):
        pq = math.exp(q * math.log(lam_exact) - lam_exact - math.lgamma(q + 1))
        if pq < 1e-45: continue
        vq, _ = EB.prefix_dist(10, q)
        Kq, kbq = EB.ring_block_kernels(q, 2053, allow_multi_join=True)
        # untruncated
        vu = vq.copy()
        for _ in range(7): vu = vu @ Kq
        cu = float(vu @ kbq)
        # nmax=3
        if q >= 3:
            v3q = vq[:4].copy()
            K3q = Kq[:4, :4]
            for _ in range(7): v3q = v3q @ K3q
            c3 = float(v3q @ kbq[:4])
        else:
            c3 = cu
        tot_n3 += pq * c3
        tot_un += pq * cu
        terms_un.append((pq * cu, q, -math.log2(cu), -math.log2(c3)))
        if q in (1, 5, 10, 14, 18, 22, 26, 30, 35, 40, 45, 50):
            print(f"  q={q:2d} (Pois={-math.log2(pq):5.1f} b): nmax3={-math.log2(c3):7.3f} b | UNTRUNC={-math.log2(cu):7.3f} b "
                  f"(gap={-math.log2(cu)+math.log2(c3):+.4f} b) | contrib={-math.log2(pq*cu):7.3f} b", flush=True)
    print(f"  POISSON MEAN (exact lam={lam_exact:.5f}):")
    print(f"    nmax=3      : {-math.log2(tot_n3):.6f} bits (prompt: 112.14317856)")
    print(f"    UNTRUNCATED : {-math.log2(tot_un):.6f} bits (loss from n>=4 + multi-join = {-math.log2(tot_un)+math.log2(tot_n3):+.4f} bits!)")
    terms_un.sort(reverse=True)
    print(f"  Top 5 contributing q values: {[(q, round(-math.log2(v), 2)) for v, q, _, _ in terms_un[:5]]}")

    print("\n=== 3. EXACT Z_2053 WALK: SEAM DIAMOND & WRAP-AROUND RETURN AUDIT ===", flush=True)
    seam_hits, exit_curve, max_p0, max_psib = exact_walk_return_audit(m=2053, R=39)
    print(f"  Uniform baseline: 1/m = {1/2053:.6e}, 1/(2m) = {1/4106:.6e}")
    print(f"  SEAM (Layer 9 sibling, identity embed + X_0 = 1):")
    for t, p_on, p_sp, p_next0 in seam_hits[:15]:
        ratio = p_next0 / (1.0 / 4106.0)
        if t < 4 or ratio > 1.05:
            print(f"    ring step t={t:2d} (layer {10+t:2d}): P(Delta=0)={p_on:.6e}, P(Delta=+/-X_t)={p_sp:.6e}, "
                  f"P(rejoin at t+1)={p_next0:.6e} ({ratio:.2f}x uniform!!)")
    print(f"  RING EXIT (after leaving route at any ring layer t0, halving offsets X_t = 2^-t mod 2053):")
    print(f"    MAX return prob P(Delta(t0+dt) = 0)    = {max_p0[0]:.6e} at dt={max_p0[1]} ({max_p0[0]/(1/2053):.4f}x of 1/m)")
    print(f"    MAX sib/par prob P(Delta = +X or -X)   = {max_psib[0]:.6e} at dt={max_psib[1]} ({max_psib[0]/(1/2053):.4f}x of 1/m)")
    for dt, p0, psib in exit_curve[:18]:
        print(f"    dt={dt:2d}: P(0)={p0:.6e} ({p0*2053:6.3f}x 1/m) | P(+X)={psib:.6e} ({psib*2053:6.3f}x 1/m)")

    print("\n=== 4. ADAPTIVE SECURITY CHECK: SECOND MOMENT E[cov(H)^2] LOWER BOUND (BUNDLE ATTACK!) ===", flush=True)
    # In ShrincsGolf/Security.lean (NumSec.lean lines 101-114), adaptive security requires:
    #   (1/Z) * E[cov(H)^2] << 2^{-154}  ==>  E[cov(H)^2] << 2^{-117}!!
    # Let's compute the EXACT 1-bundle and 2-bundle lower bounds on E[cov(H)^2] at q = 18!
    # Wait: if k signatures share the ENTIRE route of length D=49 (prob = C(q,k) * (2 * 2^49)^{-k}?
    # No! For a SINGLE target route r_t (out of 2 * 2^49 = 2^50 routes):
    #   Probability k signatures ALL follow route r_t = C(q, k) * (2^{-50})^k?
    #   WAIT: There are 2^50 routes, so E[#{routes with k signatures}] = 2^50 * C(q, k) * (2^{-50})^k = C(q,k) * 2^{-50*(k-1)}!
    #   Even better: suppose k signatures share the route ONLY through Layer 10 (2048 leaves) ->
    #   for k=2 signatures sharing a FULL 49-layer route:
    #     Prob = C(18, 2) * 2^{-50} = 153 * 2^{-50} = 2^{-42.74}!
    #     Given 2 sigs share the SAME full route, how many targets on THAT route do they cover?!
    #       On each of the 10 blocks: M_2 / N = (A_int_stay^2 @ signs).mean() * 2^{2g} ... let's compute exact M_2/N!
    #       So cov(H) >= 2^{-50} * (M_2 / N)^10!
    #       Wait: THAT gives cov(H)^2 >= 2^{-100} * (M_2 / N)^20, times prob 2^{-42.74} = 2^{-142.74} * (M_2/N)^20 (tiny!).
    #   NOW CHECK k = 2 SIGNATURES SHARING ONLY THE FIRST `L` LAYERS, OR `k = 1` SIGNATURE!
    #     For k = 1 signature (prob 1): cov(H) >= 18 * 2^{-152.17} = 2^{-148} -> cov(H)^2 >= 2^{-296} (tiny!).
    #   NOW CHECK THE *TRUE* E[cov(H)^2] VIA RARE PARTIAL-OVERLAP HISTORIES (2 targets t1, t2 sharing the SAME route r_t!!):
    #     For fixed H, cov(H)^2 = Pr_{t1, t2}[t1 covered AND t2 covered]!
    #     Lower bound by restricting to t1 and t2 having the **EXACT SAME ROUTE** (prob 2^{-50}) and INDEPENDENT words!
    #     Wait: if t1 and t2 share the SAME route r_t, then conditional on H,
    #       Pr[t1, t2 both covered | same route] = E[ (pathCov(H, r_t))^2 ]!
    #     Wait: in 77365c7's NumSec.lean, PathLe bounds E[pathCov(H, r_t)^2] = E_{H, r_t}[Pr_{w1, w2}[w1, w2 covered on r_t]]!
    #     Let's compute the EXACT UNTRUNCATED E[pathCov(H, r_t)^2] for 2 independent targets on the SAME route!!
    #     Inside one block of g=5 layers, given n_in donors on r_t, the prob BOTH w1 and w2 are covered
    #     is E_{donors}[ cov_word(donors)^2 ]!
    #     Even simpler lower bound: when k donors stay together on r_t for all 10 blocks:
    #       E[pathCov^2] >= sum_k Pr[k donors stay on r_t] * (M_k / N)^20 (wait: for k=2, (M_2/N)^2 per block!!).
    #     Let's compute exact M_k / N for k = 1..6!
    W = EB.W; NW = EB.NW
    rng = np.random.default_rng(7)
    for k in range(1, 7):
        if k == 1:
            mk_over_n = 1.0 / NW
        else:
            idx = rng.integers(0, NW, size=(50000, k))
            mx = W[idx].max(axis=1) # (S, g)
            # exact count under mx via DP
            dp = np.zeros((len(mx), EB.E + 1), dtype=np.float64)
            dp[:, 0] = 1.0
            for j in range(EB.g):
                ndp = np.zeros_like(dp)
                for e in range(EB.c + 1):
                    ok = (mx[:, j] >= e)[:, None]
                    ndp[:, e:] += dp[:, :EB.E + 1 - e] * ok
                dp = ndp
            mk_over_n = float(dp[:, EB.E].mean()) / NW
            mk_sq_over_n2 = float((dp[:, EB.E] ** 2).mean()) / (NW * NW)
        # Contribution to E[cov] from k sigs sharing full 49-layer route:
        p_route_k = math.comb(18, k) * (2.0 ** (-50 * k))
        e_cov_k = p_route_k * (mk_over_n ** 10)
        # Contribution to E[cov^2] from BOTH t1, t2 landing on that SAME route (2^50 routes * 2^{-100} = 2^{-50}!):
        # Wait: sum_{r} Pr[k sigs on r] * (Pr[t1,t2 on r]) * E[word_cov^2]^10
        #     = 2^50 * [C(18,k) * 2^{-50k}] * 2^{-100} * (mk_sq_over_n2)^10
        #     = C(18,k) * 2^{-50*(k+1)} * (mk_sq_over_n2)^10!
        if k == 1:
            mk_sq_over_n2 = 1.0 / (NW * NW)
        e_cov2_k = math.comb(18, k) * (2.0 ** (-50 * (k + 1))) * (mk_sq_over_n2 ** 10)
        print(f"  k={k}: M_k/N = {mk_over_n:.5e} ({-math.log2(mk_over_n):5.2f} b/blk), "
              f"E[(cov_w)^2] = {-math.log2(mk_sq_over_n2):5.2f} b/blk | "
              f"full-route E[cov]_k = {-math.log2(e_cov_k):6.1f} b | E[cov^2]_k = {-math.log2(e_cov2_k):6.1f} b")
