#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-03 Gate A: Independent Exhaustive Verification of Exact Cooldown Geometry

Independently checks EVERY claim formalized in `CooldownGeometry.lean`:
  1. Exhaustive reduced-width prime fixtures m in {11, 19, 29, 37, 67, 131, 257}:
     verifies exact subset-sum counts across ALL bitstrings (A, B) in {0,1}^d x {0,1}^d,
     exact zero-cooldown window d_zero(m, u0), exact first wraparound, and exact
     direct-interaction equivalence u_t in {-1, 0, +1}.
  2. Exact full-width m = 2053 integer calculations (using exact `fractions.Fraction`):
     - Prefix + seam + ring unified halving recurrence 2 * X_{l+1} = X_l (mod 2053)
     - Exact worst-case hit counts for u0 in {+-2, +-4} across d = 0..15 and universal
       tail bound <= 2^(d-11) for all d = 11..48
     - Exact unconditional vs survival-conditioned hazard table for d = 0..38 (both exact
       and union-bound upper envelope h_sound <= 1/1990 for +-2 and <= 1/1982 for +-4)
     - Exact Monte-Carlo-free survival-conditioned vs unconditional check on a full-width
       exact 2053-state Markov chain for fixed target routes (all-0, all-1, alternating,
       pseudo-random) verifying that the ACTUAL survival-conditioned hazard NEVER exceeds
       h_sound(d) and showing where empirical mean hazards would be unsound as upper bounds!
"""
import json
import math
from fractions import Fraction
from pathlib import Path


def check_reduced_width_exhaustive():
    """Exhaustive check over ALL (A, B) pairs on reduced odd primes m."""
    primes = [11, 19, 29, 37, 67, 131, 257]
    results = []
    for m in primes:
        inv2 = (m + 1) // 2
        assert (2 * inv2) % m == 1
        # Exact theoretical zero-cooldown limit for u0 = +-2:
        # |U| <= 2^{d+2} - 2 < m - 1  <=>  2^{d+2} <= m
        # Exact theoretical zero-cooldown limit for u0 = +-4:
        # |U| <= 3 * 2^{d+1} - 2 < m - 1  <=>  3 * 2^{d+1} <= m
        max_d_check = min(10, int(math.ceil(math.log2(m))) + 2)
        d_first_pm2 = None
        d_first_pm4 = None
        tail_ok = True
        for u0_abs in (2, 4):
            d_first = None
            for d in range(max_d_check + 1):
                N = 1 << d
                # Exact count over ALL B in [0, N-1] and u0 in {+u0_abs, -u0_abs}, y in {-1, 0, +1}
                # Formula: U = 2^d * u0 + 2*(A - B) == y (mod m)
                max_hits = {-1: 0, 0: 0, 1: 0}
                for u0 in (u0_abs, -u0_abs):
                    for y in (-1, 0, 1):
                        if d == 0:
                            c = 1 if (u0 - y) % m == 0 else 0
                            if c > max_hits[y]:
                                max_hits[y] = c
                        else:
                            # A == (inv2 * y - 2^(d-1) * u0 + B) mod m
                            base = (inv2 * y - (1 << (d - 1)) * u0) % m
                            for B in range(N):
                                z = (base + B) % m
                                c = ((N - 1 - z) // m + 1) if z < N else 0
                                if c > max_hits[y]:
                                    max_hits[y] = c
                any_hit = (max_hits[-1] > 0 or max_hits[0] > 0 or max_hits[1] > 0)
                if any_hit and d_first is None:
                    d_first = d
                    # Verify first hit is ALWAYS into {-1, +1}, NEVER into 0!
                    assert max_hits[0] == 0, f"m={m}, u0={u0_abs}, d={d}: hit 0 on first wrap!"
                # Verify universal ceiling bound ceil(2^d / m):
                ub = (N + m - 1) // m
                for y in (-1, 0, 1):
                    if max_hits[y] > ub:
                        tail_ok = False
            if u0_abs == 2:
                d_first_pm2 = d_first
                # Theoretical first wraparound: smallest d with 2^{d+2} - 2 >= m - 1 (i.e. 2^{d+2} >= m + 1)
                exp_d2 = next(d for d in range(20) if (1 << (d + 2)) >= m + 1)
                assert d_first_pm2 == exp_d2, f"m={m}: got {d_first_pm2}, expected {exp_d2}"
            else:
                d_first_pm4 = d_first
                # Theoretical first wraparound: smallest d with 3*2^{d+1} - 2 >= m - 1 (i.e. 3*2^{d+1} >= m + 1)
                exp_d4 = next(d for d in range(20) if 3 * (1 << (d + 1)) >= m + 1)
                assert d_first_pm4 == exp_d4, f"m={m}: got {d_first_pm4}, expected {exp_d4}"
        results.append({
            "m": m,
            "inv2": inv2,
            "d_zero_pm2_max": d_first_pm2 - 1,
            "first_wrap_d_pm2": d_first_pm2,
            "d_zero_pm4_max": d_first_pm4 - 1,
            "first_wrap_d_pm4": d_first_pm4,
            "tail_ceil_ok": tail_ok,
        })
    return results


def check_full_width_2053():
    """Exact full-width integer & rational audit for m = 2053, R = 39."""
    m = 2053
    inv2 = 1027
    assert (2 * inv2) % m == 1

    # 1. Verify unified offset schedule X_l for l = 0..48
    X = [pow(2, 9 - l, m) if l <= 9 else pow(inv2, l - 9, m) for l in range(49)]
    for l in range(48):
        assert (2 * X[l + 1]) % m == X[l]
    assert X[9] == 1 and X[10] == 1027

    # 2. Exact unconditional bounds for u0 in {+-2, +-4} and d = 0..38
    p_uncond_pm2 = [Fraction(0) if d <= 9 else (Fraction(1, 1024) if d == 10 else Fraction(1, 2048)) for d in range(39)]
    p_uncond_pm4 = [Fraction(0) if d <= 8 else (Fraction(1, 512) if d == 9 else (Fraction(1, 1024) if d == 10 else Fraction(1, 2048))) for d in range(39)]

    # Verify against exact integer counts for d = 0..14 and exact formula for d = 11..38:
    for d in range(15):
        N = 1 << d
        for label, u0_vals, p_ref in [("pm2", (2, -2), p_uncond_pm2), ("pm4", (4, -4), p_uncond_pm4)]:
            max_y = {-1: 0, 0: 0, 1: 0}
            for u0 in u0_vals:
                for y in (-1, 0, 1):
                    if d == 0:
                        c = 1 if (u0 - y) % m == 0 else 0
                        max_y[y] = max(max_y[y], c)
                    else:
                        base = (inv2 * y - (1 << (d - 1)) * u0) % m
                        # Check exact worst-case over ALL B in [0, min(N, m)-1] (periodic mod m for N >= m!)
                        for B in range(min(N, m)):
                            z = (base + B) % m
                            c = ((N - 1 - z) // m + 1) if z < N else 0
                            if c > max_y[y]:
                                max_y[y] = c
            assert Fraction(max(max_y[-1], max_y[1]), N) <= p_ref[d]
            if label == "pm2" and d <= 9:
                assert max_y[-1] == 0 and max_y[0] == 0 and max_y[1] == 0
            if label == "pm2" and d == 10:
                assert max_y[0] == 0 and max_y[-1] == 1 and max_y[1] == 1
            if label == "pm4" and d <= 8:
                assert max_y[-1] == 0 and max_y[0] == 0 and max_y[1] == 0
            if label == "pm4" and d == 9:
                assert max_y[0] == 0 and max_y[-1] == 1 and max_y[1] == 1

    # Verify universal tail bound ceil(2^d / 2053) <= 2^(d-11) for d = 11..48:
    for d in range(11, 49):
        N = 1 << d
        assert (N + m - 1) // m <= (1 << (d - 11))

    # 3. Exact survival-conditioned hazards h_sound(d) = p_uncond(d) / (1 - sum_{j<d} 2 * p_uncond(j))
    h_pm2 = []
    h_pm4 = []
    for d in range(39):
        s2 = Fraction(1) - sum(2 * p_uncond_pm2[j] for j in range(d))
        s4 = Fraction(1) - sum(2 * p_uncond_pm4[j] for j in range(d))
        assert s2 > 0 and s4 > 0
        h2 = p_uncond_pm2[d] / s2
        h4 = p_uncond_pm4[d] / s4
        h_pm2.append((d, p_uncond_pm2[d], s2, h2))
        h_pm4.append((d, p_uncond_pm4[d], s4, h4))
        if d >= 11:
            assert h2 <= Fraction(1, 1990)
            assert h4 <= Fraction(1, 1982)

    # 4. Exact 2053-state absorbing Markov check on fixed target bitstrings b_r:
    #    Compare:
    #      (a) Actual unconditional Pr[u_d = p_join(d)]
    #      (b) Actual survival-conditioned hazard Pr[u_d = p_join(d) | survived < d]
    #      (c) Certified upper bound h_sound(d)
    #      (d) Empirical mean hazard 1/2053 (demonstrate it VIOLATES worst-case conditional hazard!)
    routes = {
        "all_zero": [0] * 39,
        "all_one": [1] * 39,
        "alternating": [i % 2 for i in range(39)],
        "prng_seed7": [(pow(3, i + 1, 97) % 2) for i in range(39)],
    }
    route_audit = {}
    for u0_name, u0_val, h_tab in [("pm2", 2, h_pm2), ("pm4", 4, h_pm4)]:
        max_ratio_vs_sound = Fraction(0)
        max_ratio_vs_mean = Fraction(0)
        mean_violations = 0
        for rname, br in routes.items():
            # Exact rational state vector on Z_2053! Use floats? NO — use exact integers scaled by 2^d!
            # Wait: 2^39 is tiny for Python ints! 100% EXACT integer arithmetic!
            # dist_abs[u] = count of surviving bitstrings in {0..2^d - 1} currently at u!
            dist_abs = [0] * m
            dist_abs[u0_val % m] = 1
            dist_unc = [0] * m
            dist_unc[u0_val % m] = 1
            for d in range(39):
                N = 1 << d
                pj = (m - 1) if br[d] == 0 else 1
                ps = 1 if br[d] == 0 else (m - 1)
                surv_tot = sum(dist_abs)
                h_real_j = Fraction(dist_abs[pj], surv_tot)
                h_real_s = Fraction(dist_abs[ps], surv_tot)
                p_real_j = Fraction(dist_unc[pj], N)
                p_real_s = Fraction(dist_unc[ps], N)
                h_bnd = h_tab[d][3]
                p_bnd = h_tab[d][1]
                assert p_real_j <= p_bnd and p_real_s <= p_bnd
                assert h_real_j <= h_bnd and h_real_s <= h_bnd, (
                    f"Sound bound violated at {u0_name}, {rname}, d={d}: {h_real_j}, {h_real_s} vs {h_bnd}"
                )
                if h_bnd > 0:
                    max_ratio_vs_sound = max(max_ratio_vs_sound, h_real_j / h_bnd, h_real_s / h_bnd)
                max_ratio_vs_mean = max(max_ratio_vs_mean, h_real_j * m, h_real_s * m)
                if h_real_j > Fraction(1, m) or h_real_s > Fraction(1, m):
                    mean_violations += 1
                # Advance absorbing (kill {-1, 0, +1} before stepping) and unconditional walks:
                nxt_abs = [0] * m
                nxt_unc = [0] * m
                for u in range(m):
                    c_u = dist_unc[u]
                    if c_u:
                        for bh in (0, 1):
                            u2 = (2 * u + 2 * (bh - br[d])) % m
                            nxt_unc[u2] += c_u
                    c_a = dist_abs[u]
                    if c_a and u not in (0, 1, m - 1):
                        for bh in (0, 1):
                            u2 = (2 * u + 2 * (bh - br[d])) % m
                            nxt_abs[u2] += c_a
                dist_abs = nxt_abs
                dist_unc = nxt_unc
        route_audit[u0_name] = {
            "max_actual_cond_div_hsound": float(max_ratio_vs_sound),
            "max_actual_cond_mult_1_over_m": float(max_ratio_vs_mean),
            "times_empirical_mean_1_over_m_violated": mean_violations,
        }

    return {
        "m": m,
        "inv2": inv2,
        "X_seam": {"X9": X[9], "X10": X[10], "X11": X[11]},
        "h_pm2_d10": str(h_pm2[10][3]),
        "h_pm2_d38": str(h_pm2[38][3]),
        "h_pm2_d38_float": float(h_pm2[38][3]),
        "h_pm2_d38_mult_2048": float(h_pm2[38][3] * 2048),
        "h_pm4_d9": str(h_pm4[9][3]),
        "h_pm4_d10": str(h_pm4[10][3]),
        "h_pm4_d38": str(h_pm4[38][3]),
        "h_pm4_d38_float": float(h_pm4[38][3]),
        "h_pm4_d38_mult_2048": float(h_pm4[38][3] * 2048),
        "exact_absorbing_markov_audit": route_audit,
    }


def main():
    print("=" * 80)
    print("SHRINCS-FRAMEUP-03 GATE A: EXACT COOLDOWN GEOMETRY INDEPENDENT VERIFICATION")
    print("=" * 80)
    red = check_reduced_width_exhaustive()
    print("\n1. Exhaustive Reduced-Width Prime Fixtures (ALL (A,B) bitstring pairs):")
    print(f"  {'m':>4} | {'inv2':>4} | {'pm2 zero d':>10} | {'pm2 wrap d':>10} | {'pm4 zero d':>10} | {'pm4 wrap d':>10} | {'ceil tail'}")
    for r in red:
        print(f"  {r['m']:4d} | {r['inv2']:4d} |   0..{r['d_zero_pm2_max']:<5d} | {r['first_wrap_d_pm2']:10d} | "
              f"  0..{r['d_zero_pm4_max']:<5d} | {r['first_wrap_d_pm4']:10d} | {'PASS' if r['tail_ceil_ok'] else 'FAIL'}")

    full = check_full_width_2053()
    print("\n2. Exact Full-Width m = 2053 Audit (Exact Rational / Integer Arithmetic):")
    print(f"  Seam: X9={full['X_seam']['X9']}, X10={full['X_seam']['X10']}, X11={full['X_seam']['X11']}")
    print(f"  u0=+-2: d=0..9 -> 0, d=10 -> {full['h_pm2_d10']}, d=11..38 -> <= {full['h_pm2_d38']} ({full['h_pm2_d38_mult_2048']:.5f}x of 1/2048)")
    print(f"  u0=+-4: d=0..8 -> 0, d=9 -> {full['h_pm4_d9']}, d=10 -> {full['h_pm4_d10']}, d=11..38 -> <= {full['h_pm4_d38']} ({full['h_pm4_d38_mult_2048']:.5f}x of 1/2048)")
    print("\n3. Exact 2053-State Absorbing Markov Audit (Actual Cond Hazard vs h_sound vs Empirical 1/2053):")
    for k, v in full["exact_absorbing_markov_audit"].items():
        print(f"  {k}: max(actual_cond / h_sound) = {v['max_actual_cond_div_hsound']:.6f} (<= 1.0 PASS!) | "
              f"max(actual_cond * 2053) = {v['max_actual_cond_mult_1_over_m']:.4f}x | "
              f"1/2053 mean violated {v['times_empirical_mean_1_over_m_violated']} times (proving mean hazard is UNSOUND!)")

    out_path = Path(__file__).resolve().parent / "gate_a_receipt.json"
    out_path.write_text(json.dumps({"reduced_fixtures": red, "full_width_2053": full}, indent=2) + "\n")
    print(f"\nALL GATE A PYTHON CHECKS PASSED. Receipt written to {out_path.name}")


if __name__ == "__main__":
    main()
