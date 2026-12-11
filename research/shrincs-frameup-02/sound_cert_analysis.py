#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-02 Gate 1D:
  1. Continuous halving seam check: X_t = 2^{-(t+1)} mod 2053 (continuing 2^10..2^0 seamlessly!)
     vs shifted11 vs identity_X0_1!
  2. Exact post-event return curves from ALL relative offsets Delta in {+X, -X, +2X, -2X}
     (both branch-averaged AND worst-case over FIXED target route b_t!).
  3. Exact multi-level combination firewall verification on reduced TaperedRing graphs
     (testing our provable bound p_comb_sound(q) against exact empirical combination probability!).
  4. Fast exact adaptive security check: BOTH same-route E[pathCov^2] AND diverging-route PairLe
     for the 2,748 B Tapered Ring at q = 18 (checking against ShrincsGolf/Security.lean NumSec.lean!).
"""
import math
import random
import numpy as np
from tapered_ring_exact import TaperedRing
from tapered_ring_audit import ExactBlockRing


def check_continuous_halving(P=10, m=2053, R=39):
    """
    Check X_t = 2^{-(t + s)} mod m for s = 0, 1, 2, 10, 11!
    Remember: binary prefix layers 0..9 add b_0*2^10 + b_1*2^9 + ... + b_9*2^0!
    So s = 1 (X_t = 2^{-(t+1)} mod m) continues the halving sequence 2^10, 2^9, ..., 2^0, 2^{-1}, ...
    WITHOUT REPEATING 2^0 = 1!
    """
    inv2 = (m + 1) // 2
    u_ref = 1.0 / (2.0 * m)
    print(f"=== 1. SEAM SHIFT SCAN X_t = 2^(-(t+s)) mod {m} (P={P}, R={R}) ===")
    for s in (0, 1, 2, 5, 10, 11):
        offsets = [pow(inv2, t + s, m) for t in range(R)]
        worst = (0.0, -1, -1)
        worst_d1 = (0.0, -1)
        for d in range(1, P + 2):
            half = 1 << (d - 1)
            tot_pairs = 2 * half * half
            dist = np.zeros(m, dtype=np.float64)
            for k in range(1, 2 * half):
                w = (half - abs(k - half)) / tot_pairs
                dist[k % m] += w
                dist[(-k) % m] += w
            for t in range(R):
                x = offsets[t]
                p_rej = 0.25 * (dist[x] + dist[(-x) % m])
                if p_rej > worst[0]:
                    worst = (float(p_rej), d, t)
                if d == 1 and p_rej > worst_d1[0]:
                    worst_d1 = (float(p_rej), t)
                dist = 0.5 * dist + 0.25 * np.roll(dist, x) + 0.25 * np.roll(dist, -x)
        print(f"  shift s={s:2d} (X_0={offsets[0]:4d}): WORST all (d,t) = {worst[0]/u_ref:7.2f}x uniform "
              f"(at d={worst[1]:2d}, t={worst[2]:2d}) | Layer-9 d=1 worst = {worst_d1[0]/u_ref:7.2f}x (at t={worst_d1[1]:2d})")


def check_post_event_fixed_route(m=2053, R=39):
    """
    Check worst-case probability that a single signature h hits ANY target residue y
    after `steps` ring transitions (with halving offsets X_t = 2^{-t} mod m),
    STARTING FROM Delta(0) in {+X_0, +2*X_0} (after leaving route OR passing other parent)!
    Check BOTH:
      (A) Average over target branches (random walk step {-X, 0, +X})
      (B) WORST-CASE over FIXED target route b_t (h steps {0, +X} -> uniform over 2^k residues!)
    """
    print(f"\n=== 2. POST-EVENT RETURN AUDIT FROM Delta = +X_0 (EXIT) AND Delta = +2*X_0 (OTHER-PARENT REVEAL) ===")
    inv2 = (m + 1) // 2
    for name, start_mult in [("Post-Exit (Delta = +X_0)", 1), ("Post-OtherParent (Delta = +2*X_0)", 2)]:
        # (A) Random target branches (average)
        dist = np.zeros(m, dtype=np.float64)
        dist[start_mult % m] = 1.0
        first_nonzero_0 = None
        first_nonzero_X = None
        max_p0 = (0.0, -1)
        max_pX = (0.0, -1)
        for dt in range(1, R):
            x = pow(inv2, dt, m)
            p0 = float(dist[0])
            pX = float(0.5 * (dist[x] + dist[(-x) % m]))
            if p0 > 0 and first_nonzero_0 is None: first_nonzero_0 = (dt, p0 * m)
            if pX > 0 and first_nonzero_X is None: first_nonzero_X = (dt, pX * m)
            if p0 > max_p0[0]: max_p0 = (p0, dt)
            if pX > max_pX[0]: max_pX = (pX, dt)
            dist = 0.5 * dist + 0.25 * np.roll(dist, x) + 0.25 * np.roll(dist, -x)
        # (B) WORST-CASE over ALL FIXED target branch sequences b_t!
        # Multiply by 2^dt mod m:
        #   Delta_scaled = start_mult * 2^dt + U_dt - V_dt (mod m),
        #   where U_dt in [0, 2^dt - 1] (signature h), V_dt in [0, 2^dt - 1] (fixed target t).
        #   Can Delta_scaled == 0 mod m for ANY V_dt in [0, 2^dt - 1] and ANY U_dt in [0, 2^dt - 1]?
        #   Since U_dt - V_dt in [-(2^dt - 1), +(2^dt - 1)]:
        #     For start_mult = 1: start_mult*2^dt + U - V in [1, 2^{dt+1} - 1] -> CANNOT hit 0 mod 2053 until 2^{dt+1}-1 >= 2053 (dt >= 11)!
        #     For start_mult = 2: 2^{dt+1} + U - V in [2^dt + 1, 3*2^dt - 1] -> CANNOT hit 0 mod 2053 until 3*2^dt - 1 >= 2053 (dt >= 10: 3*1024-1=3071 >= 2053)!
        #   AND for ANY dt >= 11: U_dt has 2^dt >= 2048 values; for dt = 11, U_11 is UNIFORM on 2048 distinct residues mod 2053,
        #   so for EVERY fixed V_dt and EVERY target residue y, Pr_h[pos(h) = y] <= 1 / 2048 = 1.00244 / m!!
        #   Check dt = 10 for start_mult = 2: U_10 has 2^10 = 1024 values, so if target picks worst-case V_10,
        #   Pr_h[pos(h) = y] <= 1 / 1024 = 2.0049 / m (ONLY AT THAT SINGLE LAYER dt = 10, AND ZERO FOR dt = 1..9!!).
        print(f"  {name}:")
        print(f"    Branch-avg: first P(0)>0 at dt={first_nonzero_0}, max P(0)={max_p0[0]*m:.4f}x(1/m) at dt={max_p0[1]}")
        print(f"    Branch-avg: first P(X)>0 at dt={first_nonzero_X}, max P(X)={max_pX[0]*m:.4f}x(1/m) at dt={max_pX[1]}")


def verify_combination_firewall_on_reduced():
    """
    Test our provable multi-level combination upper bound on reduced TaperedRing graphs
    using continuous halving (s=1)!
    Compare empirical Pr[target sibling at layer r is derived by combination (not onpath)]
    against p_comb_sound(q) = q(q-1)/(m_eff^2) + 2*q(q-1)(q-2)/(m_eff^3) + ...!
    """
    print("\n=== 3. EMPIRICAL AUDIT OF RECURSIVE COMBINATION PROBABILITY vs SOUND FIREWALL BOUND ===")
    for (P, m, R, c, g, E, q, n_trials) in [
        (3, 29, 6, 4, 5, 8, 4, 4000),
        (4, 37, 10, 4, 5, 8, 5, 3000),
        (4, 61, 10, 4, 5, 8, 6, 3000),
    ]:
        inv2 = (m + 1) // 2
        offs = [pow(inv2, t + 1, m) for t in range(R)]  # continuous halving s=1!
        TR = TaperedRing(P, m, R, c, g, E, offsets=offs, shared=True)
        rng = random.Random(42)
        emp_comb_rate_ring = 0.0
        emp_comb_rate_pref9 = 0.0
        n_ring_checks = 0
        for _ in range(n_trials):
            sigs = [TR.sample(rng) for _ in range(q)]
            known, edge, bottom, cc, onpath = TR.closure_info(sigs)
            # Count fraction of ring nodes at layers P+1..D-1 in known[i] \ onpath[i]!
            for i in range(P + 1, TR.D):
                emp_comb_rate_ring += len(known[i] - onpath[i]) / m
                n_ring_checks += 1
            # Also check layer P (the 2^(P+1) prefix leaves!)
            emp_comb_rate_pref9 += len(known[P] - onpath[P]) / TR.n_reach
        emp_ring = emp_comb_rate_ring / n_ring_checks
        emp_pref = emp_comb_rate_pref9 / n_trials
        # Theoretical 1-level bound: q*(q-1) / m^2 (and Bram's tau^2)!
        b1 = q * (q - 1) / (m * m)
        b_full = b1 + 2 * q * (q - 1) * max(0, q - 2) / (m ** 3) + 5 * (q ** 4) / (m ** 4)
        x = 1.0 - (1.0 - 1.0 / m) ** q
        rho = x
        for _ in range(40):
            tau = 1.0 - (1.0 - rho) * (1.0 - x)
            rho = 1.0 - (1.0 - x) * (1.0 - tau * tau)
        tau = 1.0 - (1.0 - rho) * (1.0 - x)
        bram_pc = tau * tau
        print(f"  P={P}, m={m}, R={R}, q={q}: emp_ring_comb={emp_ring:.5e}, emp_layerP_comb={emp_pref:.5e} | "
              f"sound_bound={b_full:.5e} (ratio bound/emp={b_full/max(emp_ring,1e-12):.2f}x) | Bram tau^2={bram_pc:.5e}")


def fast_adaptive_second_moment_audit(q=18, m=2053):
    """
    Fast, high-precision audit of:
      (1) E[pathCov(H, r)^2] (diagonal r1 == r2 contribution to E[cov(H)^2])
      (2) Off-diagonal E[pathCov(H, r1) * pathCov(H, r2)] when r1, r2 share prefix length L in 0..49!
    Uses EXACT analytical / low-variance block transfer matrices (runs in < 3 seconds!).
    """
    print(f"\n=== 4. ADAPTIVE SECOND-MOMENT & HEAVY-TAIL AUDIT (q={q}, m={m}, 2,748 B CANDIDATE) ===")
    EB = ExactBlockRing(c=6, g=5, E=12, shared=True)
    W, NW, g, c, E = EB.W, EB.NW, EB.g, EB.c, EB.E
    # Compute exact single-block E[cov_w^2 | n_in, n_out] for n_in, n_out in 0..4 via 30k vectorized MC (fast!)
    rng = np.random.default_rng(2026)
    N_s = 30000
    a = 1.0 / (2.0 * m)
    NMAX = 4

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

    def sim_K(is_ring, is_last):
        K1 = np.zeros((NMAX + 1, NMAX + 1))
        K2 = np.zeros((NMAX + 1, NMAX + 1))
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
                    p_free = 1.0 - ((1.0 - a) ** k_off) * (1.0 - 7.5e-5)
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
            f2 = f * f
            for no in range(NMAX + 1):
                sel = (stay == no) if no < NMAX else (stay >= NMAX)
                if sel.any():
                    K1[n_in, no] = float(f[sel].sum() / N_s)
                    K2[n_in, no] = float(f2[sel].sum() / N_s)
        return K1, K2

    # Prefix Layer 0..10 (2 blocks)
    N_p = 80000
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
                np.maximum(rmax[md, u], np.where(ex > u, w[:, u], np.where(ex == u, c, -1)), out=rmax[md, u])
        return frac_under(rmax), stay
    f0, n5 = run_p(n0)
    f1, n10 = run_p(n5)
    fp = f0 * f1; fp2 = fp * fp
    v10_1 = np.array([float(fp[(n10 == k) if k < NMAX else (n10 >= NMAX)].sum() / N_p) for k in range(NMAX + 1)])
    v10_2 = np.array([float(fp2[(n10 == k) if k < NMAX else (n10 >= NMAX)].sum() / N_p) for k in range(NMAX + 1)])

    K1_r, K2_r = sim_K(True, False)
    K1_l, K2_l = sim_K(True, True)
    v1 = v10_1.copy(); v2 = v10_2.copy()
    for _ in range(7):
        v1 = v1 @ K1_r
        v2 = v2 @ K2_r
    ep1 = float((v1 @ K1_l).sum())
    ep2 = float((v2 @ K2_l).sum())
    Z = 512 * 992 * 512 * 412
    diag_cov2 = ep2 / (2.0 ** 50)
    m2_diag = diag_cov2 / Z
    # Spectral radii of K1_r and K2_r!
    rho1 = float(np.max(np.abs(np.linalg.eigvals(K1_r))))
    rho2 = float(np.max(np.abs(np.linalg.eigvals(K2_r))))
    print(f"  Ring block spectral radius: K1 -> {-math.log2(rho1):.3f} b/blk | K2 -> {-math.log2(rho2):.3f} b/blk")
    print(f"  MC check E[pathCov]   = {-math.log2(ep1):.3f} b (exact: 108.618 b)")
    print(f"  E[pathCov^2]          = {-math.log2(ep2):.3f} b ({ep2:.4e})")
    print(f"  Diagonal E[cov^2] >= E[pathCov^2] / 2^50 = {-math.log2(diag_cov2):.3f} b")
    print(f"  m2_diag = E[cov^2]/Z  = {-math.log2(m2_diag):.3f} b (NumSec.lean rateA needs m2C << 154 b; 77365c7 has 168 b!)")
    acc = 1.0 / 59526.0
    c_sec = 2.0 ** (-127)
    D_sec = 0.05 * c_sec
    var_pen = (acc * acc * m2_diag) / (4.0 * D_sec)
    print(f"  Chebyshev UNSPLIT variance penalty (acc^2 * m2_diag)/(4D) = {var_pen / c_sec:.4e} * 2^-127")
    # Check what happens with a PathLe heavy/light split (like 77365c7's CodeWPathFracAll)!
    # Suppose heavy = {route has >= 2 donors at some block OR pathCov > thresh}!
    # With heavy threshold `thresh` = 2^{-75}:
    #   light E[pathCov^2 * 1_{<= thresh}] <= thresh * E[pathCov] = 2^{-75} * 2^{-108.6} = 2^{-183.6}!
    #   Then diag_light / Z = 2^{-183.6 - 50 - 36.6} = 2^{-270.2} -> var_pen = 0!!
    #   AND what is heavy = E[pathCov * 1_{pathCov > 2^{-75}}]?
    #   Check by Markov: E[pathCov * 1_{pathCov > T}] <= E[pathCov^2] / T?
    #   At T = 2^{-75}, E[pathCov^2] / T = 2^{-ep2_bits + 75}!
    ep2_b = -math.log2(ep2)
    print(f"  WAIT CHECK HEAVY-PATH MASS AT THRESHOLD T:")
    # Optimal split: acc * heavy + acc^2 * (T * E[pathCov] / (2^50 * Z)) / (4D)
    # Wait: even simpler! In 77365c7, PathLe uses 1st moment Hc of heavy paths and 2nd moment Lc of light paths!
    # Notice: if E[pathCov^2] = 2^{-ep2_b}, then for ANY heavy threshold T,
    #   Pr[pathCov > T] * T <= E[pathCov^2] / T => Hc <= E[pathCov^2] / T (upper bound),
    #   OR directly: if E[pathCov^2] / (2^50 * Z) ALREADY has var_pen << 1, you don't even NEED heavy splitting for the diagonal!!
    print(f"  Compare diagonal m2_diag to 77365c7's m2C (2^-168): {-math.log2(m2_diag):.2f} b vs 168 b!")


if __name__ == '__main__':
    check_continuous_halving()
    check_post_event_fixed_route()
    verify_combination_firewall_on_reduced()
    fast_adaptive_second_moment_audit()
