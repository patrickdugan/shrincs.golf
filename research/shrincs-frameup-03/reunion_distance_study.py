#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-03 Secondary Research Study:
Minimum Path Reunion Distance (`d_min`) as a Design Metric for Graph-Based Few-Time Signatures

Investigates:
  1. Formal definition of minimum path reunion distance `d_min(m, X)` (both from exit `+-X`
     and shared-chain reveal `+-2X`) and worst-case subset-sum collision multiplicity for
     arbitrary ring offset schedules `X_0, ..., X_{R-1}` in `Z_m`.
  2. Systematic comparison of offset schedules at full width `m = 2053` (`P = 10, R = 39`):
       - Continuous halving `s = 1` (`X_0 = 1027 = 2^-1 mod 2053`)
       - Naive seam-colliding `s = 0` (`X_0 = 1`)
       - Shifted halving `s = 2` (`X_0 = 1540`), `s = 10` (`X_0 = 1642`)
       - Constant stride `X_t = 1`
       - Multiplicative inverse strides `k^{-(t+1)} mod m` for `k in {3, 5, 7}`
       - Fibonacci (`F_{t+2} mod m`) and pseudorandom offsets
  3. Exact forward-derivation disclosure-closure validation on reduced tapered rings
     (`m in {29, 37, 67}`, exact `TaperedRing.covered_exact` including all recursive 2-child
     combinations, shared chains, prefix-to-ring seam, and private terminal chain!) testing
     the exact quantitative relationship between `d_min`, cooldown length, subset-sum collisions,
     and lifetime-averaged coverage!
"""
import json
import math
import random
import sys
from pathlib import Path
import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "research" / "shrincs-frameup-02"))
from tapered_ring_exact import TaperedRing


def make_schedules(P, m, R):
    """Build candidate ring offset schedules X_ring[0..R-1] (after binary prefix 2^{P-1}..2^0)."""
    inv2 = pow(2, -1, m)
    inv3 = pow(3, -1, m)
    inv5 = pow(5, -1, m)
    inv7 = pow(7, -1, m)
    fib = [1, 2]
    while len(fib) < R + 2:
        fib.append((fib[-1] + fib[-2]) % m or 1)
    rng = random.Random(202603)
    rand_offs = [rng.randrange(1, m) for _ in range(R)]
    return {
        "continuous_halving_s1": [pow(inv2, t + 1, m) for t in range(R)],
        "naive_halving_s0":      [pow(inv2, t, m) for t in range(R)],
        "shifted_halving_s2":    [pow(inv2, t + 2, m) for t in range(R)],
        "shifted_halving_s10":   [pow(inv2, t + 10, m) for t in range(R)],
        "constant_stride_1":     [1 for _ in range(R)],
        "inv3_geometric":        [pow(inv3, t + 1, m) for t in range(R)],
        "inv5_geometric":        [pow(inv5, t + 1, m) for t in range(R)],
        "inv7_geometric":        [pow(inv7, t + 1, m) for t in range(R)],
        "fibonacci_mod_m":       fib[:R],
        "pseudorandom_seed":     rand_offs,
    }


def compute_reunion_distance_metrics(P, m, X_ring, max_check_d=12):
    """
    Given unified offsets `X_all = [2^{P-1}, ..., 2^0] + X_ring`, compute EXACT:
      1. `d_min_ring_exit`: minimum `d >= 1` (layers after exit at any ring layer `l0 >= P`)
         such that there exist `eps in {+1,-1}`, `a, b in {0,1}^{d-1}` with
         `eps * X_all[l0] + sum_{j=1}^{d-1} (a_j - b_j) * X_all[l0+j] in {0, +X_all[l0+d], -X_all[l0+d]} (mod m)`.
      2. `d_min_seam_exit`: same starting at Layer `P - 1` (the prefix-to-ring seam!).
      3. `d_min_all_exit`: minimum over ALL departure layers `l0 in {0 .. P + R - 2}` (only counting reunions at ring layers `>= P`).
      4. `max_early_hit_prob`: maximum single-step hit probability to `{+X, -X}` over `d = 1..min(6, R-1)`
         from any departure `l0 >= P - 1` (averaged over target branches vs worst-case over target route).
    """
    R = len(X_ring)
    X_all = [pow(2, P - 1 - i, m) for i in range(P)] + list(X_ring)
    D = len(X_all)

    def min_d_from(l0, start_mult=1):
        # Exact reachable set of relative offsets `Delta = start_mult * X_all[l0] + sum_{j=1}^{k} s_j * X_all[l0+j]`
        # with `s_j in {-1, 0, +1}` (possible values of `b_h - b_r`!), tracking BOTH reachability AND
        # exact branch-averaged probability distribution on Z_m!
        # Note: at `d = 1` (immediately after exit at l0, 0 steps taken yet!), Delta = +/- start_mult * X_all[l0],
        # target interaction set at layer `l0 + 1` is `{0, +X_all[l0+1], -X_all[l0+1]}`!
        reach = {(start_mult * X_all[l0]) % m, (-start_mult * X_all[l0]) % m}
        dist = np.zeros(m, dtype=np.float64)
        dist[(start_mult * X_all[l0]) % m] += 0.5
        dist[(-start_mult * X_all[l0]) % m] += 0.5

        first_d = None
        max_early_p = 0.0
        for d in range(1, min(max_check_d, D - l0)):
            layer = l0 + d
            if layer >= P:
                xl = X_all[layer]
                targets = {0, xl % m, (-xl) % m}
                if first_d is None and (reach & targets):
                    first_d = d
                if d <= 6:
                    # Probability of hitting other-parent `{+xl, -xl}` (averaged over target bit)
                    p_op = 0.5 * (dist[xl % m] + dist[(-xl) % m])
                    if p_op > max_early_p:
                        max_early_p = float(p_op)
            if layer >= D - 1:
                break
            xl = X_all[layer]
            # Advance reach & dist by step `{-xl, 0, +xl}`:
            nreach = set()
            for v in reach:
                nreach.add(v)
                nreach.add((v + xl) % m)
                nreach.add((v - xl) % m)
            reach = nreach
            dist = 0.5 * dist + 0.25 * np.roll(dist, xl) + 0.25 * np.roll(dist, -xl)
        return first_d if first_d is not None else max_check_d, max_early_p

    d_seam, p_seam = min_d_from(P - 1, start_mult=1)
    d_ring_list = [min_d_from(l0, start_mult=1) for l0 in range(P, D - 2)]
    d_ring_min = min(x[0] for x in d_ring_list)
    p_ring_max = max(x[1] for x in d_ring_list)
    d_ring_pm4_min = min(min_d_from(l0, start_mult=2)[0] for l0 in range(P, D - 2))
    d_all_min = min(d_seam, d_ring_min)
    return {
        "d_min_seam": d_seam,
        "d_min_ring_pm2": d_ring_min,
        "d_min_ring_pm4": d_ring_pm4_min,
        "d_min_overall": d_all_min,
        "max_early_op_prob_mult_m": max(p_seam, p_ring_max) * m,
    }


def eval_reduced_exact_closure(P, m, R, c, g, E, q_list, n_trials=1200):
    """Test all schedules against EXACT forward-derivation closure on a reduced TaperedRing."""
    schedules = make_schedules(P, m, R)
    out = {}
    for name, offs in schedules.items():
        metrics = compute_reunion_distance_metrics(P, m, offs, max_check_d=12)
        TR = TaperedRing(P, m, R, c, g, E, offsets=offs, shared=True)
        rng = random.Random(1337)
        cov_by_q = {}
        comb_by_q = {}
        for q in q_list:
            tot_cov = 0
            tot_comb = 0
            for _ in range(n_trials):
                sigs = [TR.sample(rng) for _ in range(q)]
                known, edge, bottom, cc, _ = TR.closure_info(sigs)
                tot_comb += cc
                # Fast bottom-up DP directly using `known, edge, bottom` (avoid duplicate closure_info!)
                D, P, m_, c_, g_, E_, X = TR.D, TR.P, TR.m, TR.c, TR.g, TR.E, TR.X
                cur = {}
                for j, a in bottom.items():
                    arr = [0] * (E_ + 1)
                    for e in range(min(a, E_) + 1):
                        arr[e] = 1
                    cur[j] = arr
                if D % g_ == 0:
                    cur = {j: [a[E_]] + [0] * E_ for j, a in cur.items() if a[E_]}
                for i in range(D - 1, -1, -1):
                    ed = edge[i]; below = known[i + 1]; new = {}
                    if i < P:
                        for ch, arr in cur.items():
                            if i == P - 1:
                                idx = TR.inv_embed.get(ch)
                                if idx is None: continue
                                j = idx >> 1; sib = TR.embed[idx ^ 1]
                            else:
                                j = ch >> 1; sib = ch ^ 1
                            a = c_ if sib in below else ed.get(sib, -1)
                            if a < 0: continue
                            tgt = new.get(j)
                            if tgt is None: tgt = new[j] = [0] * (E_ + 1)
                            for s, v in enumerate(arr):
                                if v:
                                    for e in range(min(a, E_ - s) + 1): tgt[s + e] += v
                    else:
                        x = X[i - P]
                        for ch, arr in cur.items():
                            for b in (0, 1):
                                j = ch if b == 0 else (ch - x) % m_
                                if i == P and j not in TR.reach_set: continue
                                sib = (j + x) % m_ if b == 0 else j
                                a = c_ if sib in below else ed.get(TR._ek(i, j, 1 - b), -1)
                                if a < 0: continue
                                tgt = new.get(j)
                                if tgt is None: tgt = new[j] = [0] * (E_ + 1)
                                for s, v in enumerate(arr):
                                    if v:
                                        for e in range(min(a, E_ - s) + 1): tgt[s + e] += v
                    cur = new
                    if i % g_ == 0:
                        cur = {j: [a[E_]] + [0] * E_ for j, a in cur.items() if a[E_]}
                tot_cov += sum(a[0] for a in cur.values())
            mean_cov = (tot_cov / n_trials) / TR.total_targets
            cov_by_q[q] = -math.log2(mean_cov) if mean_cov > 0 else 999.0
            comb_by_q[q] = tot_comb / n_trials
        # Poisson-weighted lifetime coverage (centered at lambda = q_list[len//2])
        lam = float(q_list[len(q_list) // 2])
        w_sum = 0.0
        p_cov = 0.0
        for q in q_list:
            wq = math.exp(q * math.log(lam) - lam - math.lgamma(q + 1))
            w_sum += wq
            p_cov += wq * (2.0 ** (-cov_by_q[q]))
        pois_bits = -math.log2(p_cov / w_sum)
        out[name] = {
            **metrics,
            "cov_bits_by_q": cov_by_q,
            "mean_comb_nodes_by_q": comb_by_q,
            "poisson_cov_bits": pois_bits,
        }
    return out


def main():
    print("=" * 92)
    print("SHRINCS-FRAMEUP-03 SECONDARY STUDY: MINIMUM PATH REUNION DISTANCE (`d_min`) METRIC")
    print("=" * 92)

    # 1. Full-width m = 2053 schedule comparison
    print("\n1. Full-Width Tapered Ring (P=10, m=2053, R=39): Exact Reunion Distance & Early Collision Audit")
    sched_full = make_schedules(10, 2053, 39)
    full_res = {}
    print(f"  {'Schedule':<24} | {'X_0':>4} | {'d_seam':>6} | {'d_ring(+-2)':>11} | {'d_ring(+-4)':>11} | {'d_min':>5} | {'max early hit (x 1/m)'}")
    for name, offs in sched_full.items():
        met = compute_reunion_distance_metrics(10, 2053, offs, max_check_d=14)
        full_res[name] = {"X_0": offs[0], **met}
        print(f"  {name:<24} | {offs[0]:4d} | {met['d_min_seam']:6d} | {met['d_min_ring_pm2']:11d} | "
              f"{met['d_min_ring_pm4']:11d} | {met['d_min_overall']:5d} | {met['max_early_op_prob_mult_m']:10.2f}x")

    # 2. Reduced-width EXACT disclosure closure validation (m=29, m=37, m=67)
    reduced_configs = [
        ("m29_P3_R11", 3, 29, 11, 4, 5, 8, [3, 4, 5, 6], 600),
        ("m37_P4_R10", 4, 37, 10, 4, 5, 8, [4, 5, 6], 600),
        ("m67_P4_R10", 4, 67, 10, 4, 5, 8, [5, 6, 7], 500),
    ]
    reduced_res = {}
    for tag, P, m, R, c, g, E, q_list, n_tr in reduced_configs:
        print(f"\n2. Exact Disclosure Closure vs `d_min` on Reduced Tapered Ring ({tag}: P={P}, m={m}, R={R}, trials={n_tr}):", flush=True)
        res = eval_reduced_exact_closure(P, m, R, c, g, E, q_list, n_trials=n_tr)
        reduced_res[tag] = res
        ref_bits = res["continuous_halving_s1"]["poisson_cov_bits"]
        print(f"  {'Schedule':<24} | {'d_min':>5} | {'d_seam':>6} | {'d_ring':>6} | {'early(x1/m)':>11} | {'Pois cov (b)':>12} | {'delta vs s=1':>12}")
        for name, d in sorted(res.items(), key=lambda kv: -kv[1]["poisson_cov_bits"]):
            delta = d["poisson_cov_bits"] - ref_bits
            print(f"  {name:<24} | {d['d_min_overall']:5d} | {d['d_min_seam']:6d} | {d['d_min_ring_pm2']:6d} | "
                  f"{d['max_early_op_prob_mult_m']:10.2f}x | {d['poisson_cov_bits']:12.4f} | {delta:+11.4f} b")

        # Pearson correlation between d_min_overall and poisson_cov_bits across schedules:
        xs = np.array([d["d_min_overall"] for d in res.values()], dtype=np.float64)
        ys = np.array([d["poisson_cov_bits"] for d in res.values()], dtype=np.float64)
        corr = float(np.corrcoef(xs, ys)[0, 1]) if xs.std() > 0 else 0.0
        print(f"  -> Pearson correlation r(d_min_overall, exact_disclosure_cov_bits) = {corr:+.4f}")

    out_path = Path(__file__).resolve().parent / "reunion_distance_receipt.json"
    out_path.write_text(json.dumps({"full_width_2053": full_res, "reduced_exact_closure": reduced_res}, indent=2) + "\n")
    print(f"\nSecondary study complete. Receipt written to {out_path.name}")


if __name__ == "__main__":
    main()
