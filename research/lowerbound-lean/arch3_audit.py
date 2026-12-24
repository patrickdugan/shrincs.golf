#!/usr/bin/env python3
"""Self-contained exact CPU-only verifier for Architecture #3 negative-evidence audit on M = 2203.

Verifies from first principles (zero external tables, zero Monte Carlo randomness):
  1. Exact Z/2203Z half-tree disjointness for G = L2 - i1 <= 10 (2^11 = 2048 < 2203)
     and wrap-around onset at G = 11 (2^12 = 4096 >= 2203).
  2. Exact Forward Radon-Nikodym N_PAIRS = 1 tree-cover DP with w_RN(k) = min(1, 2^(k-11))
     for q in {10, 14, 18, 22, 27, 32, 40}, demonstrating the supercritical phase transition
     at q * 2^(k-11) > 1 (subcritical 8.49e-7 at q=10; 2.94e-3 at q=14; 184.5 at q=18).
  3. Exact unconditioned binary-tree cover recurrence for d0, d1, d2, and EVB(d >= 3)
     at single-donor rates q/2048 and q/1024.
  4. Exact (1190 x 1190 exhaustive, zero-MC) 10-block n=2 Water tail (CUT = 764/32 = 23.875 bits)
     comparing exact expectation vs P=1 Chernoff/MGF vs Beurling-Selberg/Vaaler R-mode majorants
     (R = 4, 8, 12, 16, 24, 32, 48).

Writes arch3_audit_results.json next to this script.
"""
import json
import math
from pathlib import Path
import numpy as np

M = 2203


def check_ring_disjointness():
    rows = []
    for G in range(1, 13):
        left_hi = (1 << G) - 1
        right_lo = 1 << G
        right_hi = (1 << (G + 1)) - 1
        overlap = right_hi >= M
        rows.append({
            "G": G,
            "left_range": [0, left_hi],
            "right_range": [right_lo, right_hi],
            "overlap_mod_2203": overlap,
        })
    assert all(not r["overlap_mod_2203"] for r in rows if r["G"] <= 10)
    assert rows[10]["overlap_mod_2203"] is True  # G = 11
    return rows


def check_unconditioned_evb():
    rows = []
    for q in [10, 14, 18, 22, 27]:
        out = {"q": q}
        for tag, denom in [("inv2048", 2048.0), ("inv1024", 1024.0)]:
            p = q / denom
            c = [0.0] * 16
            c[0] = p
            for h in range(1, 16):
                c[h] = p + (1.0 - p) * (c[h - 1] ** 2)
            out[tag] = {
                "d0": c[0],
                "d1": c[1] - c[0],
                "d2": c[2] - c[1],
                "evb_d3plus": c[15] - c[2],
            }
        rows.append(out)
    return rows


def check_forward_rn_evb():
    results = {}
    for label, shift, kmax in [
        ("exact_shift11_kmax10", 11, 10),
        ("exact_shift11_kmax12", 11, 12),
        ("exact_shift11_kmax16", 11, 16),
        ("conserv2x_shift10_kmax12", 10, 12),
    ]:
        rows = []
        for q in [10, 14, 18, 22, 27, 32, 40]:
            egf = [[0.0] * (q + 1) for _ in range(kmax + 2)]
            for k in range(kmax, 0, -1):
                w = min(1.0, 2.0 ** (k - shift))
                egf[k][1] = w
                if k < kmax:
                    for u1 in range(1, q):
                        v1 = egf[k + 1][u1]
                        if v1 == 0.0:
                            continue
                        for u2 in range(1, q - u1 + 1):
                            v2 = egf[k + 1][u2]
                            if v2 == 0.0:
                                continue
                            egf[k][u1 + u2] += v1 * v2
            egf2 = [[0.0] * (q + 1) for _ in range(4)]
            for k in (2, 1):
                egf2[k][1] = min(1.0, 2.0 ** (k - shift))
                if k < 2:
                    for u1 in range(1, q):
                        for u2 in range(1, q - u1 + 1):
                            egf2[k][u1 + u2] += egf2[k + 1][u1] * egf2[k + 1][u2]
            tot_all = tot_d12 = tot_evb = 0.0
            top_u, top_val = 0, -1.0
            for u in range(2, q + 1):
                v_all = sum(egf[1][u1] * egf[1][u - u1] for u1 in range(1, u))
                v_d12 = sum(egf2[1][u1] * egf2[1][u - u1] for u1 in range(1, u))
                ff = 1.0
                for i in range(u):
                    ff *= (q - i)
                t_all = v_all * ff
                t_d12 = v_d12 * ff
                t_evb = (v_all - v_d12) * ff
                tot_all += t_all
                tot_d12 += t_d12
                tot_evb += t_evb
                if t_evb > top_val:
                    top_val = t_evb
                    top_u = u
            rows.append({
                "q": q,
                "all_d1plus": tot_all,
                "d1_d2": tot_d12,
                "evb_d3plus": tot_evb,
                "dominant_u": top_u,
                "dominant_u_val": top_val,
            })
        results[label] = rows
    return results


def selberg_majorant_coeffs(a, b, R):
    c = {0: (b - a) + 1.0 / (R + 1)}
    for k in range(1, R + 1):
        t = k / (R + 1.0)
        vm = math.pi * t * (1.0 - t) / math.tan(math.pi * t) + t
        eb = np.exp(-2j * math.pi * k * b)
        ea = np.exp(-2j * math.pi * k * a)
        ck = -(vm / (2j * math.pi * k)) * (eb - ea) + ((1.0 - t) / (2.0 * (R + 1.0))) * (eb + ea)
        c[k] = ck
        c[-k] = np.conj(ck)
    return c


def check_beurling_selberg_exact():
    words = []
    for a in range(7):
        for b in range(7):
            for c in range(7):
                for d in range(7):
                    e = 12 - a - b - c - d
                    if 0 <= e <= 6:
                        words.append((a, b, c, d, e))
    words = np.array(words, dtype=np.int32)
    assert len(words) == 1190

    by_sum = np.zeros((8, 8, 8, 8, 8), dtype=np.int32)
    for b0 in range(8):
        for b1 in range(8):
            for b2 in range(8):
                for b3 in range(8):
                    for b4 in range(8):
                        dp = [1] + [0] * 12
                        for bd in (b0, b1, b2, b3, b4):
                            ndp = [0] * 13
                            for s in range(13):
                                ndp[s] = sum(dp[max(0, s - bd + 1):s + 1])
                            dp = ndp
                        by_sum[b0, b1, b2, b3, b4] = dp[12]

    # Exact exhaustive 1190 x 1190 pair distribution (zero Monte Carlo!)
    counts = np.zeros(400, dtype=np.int64)
    for i in range(1190):
        vmax = np.maximum(words[i], words) + 1
        bs = by_sum[vmax[:, 0], vmax[:, 1], vmax[:, 2], vmax[:, 3], vmax[:, 4]]
        yb = np.floor(-32.0 * np.log2(bs / 1190.0)).astype(np.int32)
        bc = np.bincount(yb, minlength=400)
        counts += bc
    max_b = int(np.nonzero(counts)[0][-1]) + 1
    pmf1 = counts[:max_b].astype(np.float64) / float(1190 * 1190)

    pmf10 = pmf1.copy()
    for _ in range(9):
        pmf10 = np.convolve(pmf10, pmf1)

    CUT = 764
    xs = np.arange(len(pmf10))
    x1 = np.arange(len(pmf1))
    exact_prob = float(pmf10[:CUT + 1].sum())
    exact_path = float(np.sum(pmf10[:CUT + 1] * (2.0 ** (-xs[:CUT + 1] / 32.0))))

    best_mgf_prob = 1e300
    best_mgf_path = 1e300
    for th in np.linspace(0.0, 0.05, 501):
        m1 = float(np.sum(pmf1 * np.exp(-th * x1)))
        best_mgf_prob = min(best_mgf_prob, math.exp(th * CUT) * (m1 ** 10))
        m1p = float(np.sum(pmf1 * (2.0 ** (-x1 / 32.0)) * np.exp(-th * x1)))
        best_mgf_path = min(best_mgf_path, math.exp(th * CUT) * (m1p ** 10))

    # Linearly-interpolated Val<96> (stride 8) upper-envelope comparison on exact pmf1:
    # Splitting bin b = 8*q + r into (8-r)/8 at q and r/8 at q+1 is exact for linear functions and
    # strictly upper-bounds any convex payoff on [0, CUT] (by Jensen's inequality), with a single
    # boundary guard bin at CUT (10-block convolution on stride-8 grid, NO 10x floor drift!).
    nb96 = (max_b + 7) // 8 + 2
    pmf1_96 = np.zeros(nb96, dtype=np.float64)
    for b_i, p_i in enumerate(pmf1):
        qb, rb = divmod(b_i, 8)
        pmf1_96[qb] += p_i * ((8 - rb) / 8.0)
        pmf1_96[qb + 1] += p_i * (rb / 8.0)
    pmf10_96 = pmf1_96.copy()
    for _ in range(9):
        pmf10_96 = np.convolve(pmf10_96, pmf1_96)
    # Build pointwise dominating coarse grid g96[k] >= 2^{-x/32} * 1_{x <= CUT} under linear interpolation:
    # By convexity of 2^{-x/32} on [0, CUT], g96[k] = 2^{-8k/32} for 8k <= CUT, and at the crossing stride
    # k_cut = ceil(CUT/8) = 96 we set g96[96] = 2^{-CUT/32} so the chord on [760, 768] stays >= 2^{-x/32} on [760, 764]!
    g96 = np.zeros(len(pmf10_96), dtype=np.float64)
    for k in range(len(g96)):
        if 8 * k <= CUT:
            g96[k] = 2.0 ** (-(8 * k) / 32.0)
        elif 8 * (k - 1) < CUT:
            g96[k] = 2.0 ** (-CUT / 32.0)
    # Verify pointwise linear-interpolation upper bound on ALL integer x in 0..len(pmf10)-1!
    for x in range(len(pmf10)):
        qb, rb = divmod(x, 8)
        ub = ((8 - rb) * g96[qb] + rb * g96[qb + 1]) / 8.0
        exact_v = (2.0 ** (-x / 32.0)) if x <= CUT else 0.0
        assert ub >= exact_v - 1e-15, f"Val96 interp failed at x={x}: {ub} < {exact_v}"
    val96_path = float(np.sum(pmf10_96 * g96))

    bs_full = []
    L = len(pmf10) + 200
    u_grid = np.arange(len(pmf10)) / L
    for R in [4, 8, 12, 16, 24, 32, 48]:
        c = selberg_majorant_coeffs(-0.5 / L, (CUT + 0.5) / L, R)
        S_val = np.full(len(pmf10), c[0].real, dtype=np.float64)
        for k in range(1, R + 1):
            S_val += 2.0 * np.real(c[k] * np.exp(2j * math.pi * k * u_grid))
        assert S_val[:CUT + 1].min() >= 1.0 - 1e-12 and S_val[CUT + 1:].min() >= -1e-12
        best_bs = 1e300
        for th in np.linspace(0.0, 0.04, 161):
            tot = c[0].real * (float(np.sum(pmf1 * (2.0 ** (-x1 / 32.0)) * np.exp(-th * x1))) ** 10)
            for k in range(1, R + 1):
                mk = complex(np.sum(pmf1 * (2.0 ** (-x1 / 32.0)) * np.exp((-th + 2j * math.pi * k / L) * x1)))
                tot += 2.0 * np.real(c[k] * (mk ** 10))
            best_bs = min(best_bs, math.exp(th * CUT) * tot)
        bs_full.append({"R": R, "real_scalars": 2 * R + 1, "ratio_to_exact_path": best_bs / exact_path})

    bs_tight = []
    L2 = 1100
    uf = np.linspace(0.0, 1.0, 4000, endpoint=False)
    for R in [4, 8, 12, 16, 24]:
        c = selberg_majorant_coeffs(-0.5 / L2, (CUT + 0.5) / L2, R)
        Sf = np.full(len(uf), c[0].real, dtype=np.float64)
        for k in range(1, R + 1):
            Sf += 2.0 * np.real(c[k] * np.exp(2j * math.pi * k * uf))
        assert Sf.min() >= -1e-12
        best_bs = 1e300
        for th in np.linspace(0.0, 0.04, 161):
            tot = c[0].real * (float(np.sum(pmf1 * (2.0 ** (-x1 / 32.0)) * np.exp(-th * x1))) ** 10)
            for k in range(1, R + 1):
                mk = complex(np.sum(pmf1 * (2.0 ** (-x1 / 32.0)) * np.exp((-th + 2j * math.pi * k / L2) * x1)))
                tot += 2.0 * np.real(c[k] * (mk ** 10))
            best_bs = min(best_bs, math.exp(th * CUT) * tot)
        bs_tight.append({"R": R, "real_scalars": 2 * R + 1, "ratio_to_exact_path": best_bs / exact_path})

    return {
        "cut_bins": CUT,
        "exact_prob": exact_prob,
        "exact_path": exact_path,
        "mgf_p1_prob_ratio": best_mgf_prob / exact_prob,
        "mgf_p1_path_ratio": best_mgf_path / exact_path,
        "cyclic_val96_path_ratio": val96_path / exact_path,
        "beurling_selberg_full_period": bs_full,
        "beurling_selberg_L1100": bs_tight,
    }


def main():
    out = {
        "study": "SHRINCS-LOWERBOUND-01 / Architecture-3 Addendum",
        "ring_M": M,
        "ring_disjointness": check_ring_disjointness(),
        "unconditioned_evb": check_unconditioned_evb(),
        "forward_rn_evb": check_forward_rn_evb(),
        "beurling_selberg_exact_1190x1190": check_beurling_selberg_exact(),
    }
    p = Path(__file__).with_name("arch3_audit_results.json")
    p.write_text(json.dumps(out, indent=2) + "\n")
    bs = out["beurling_selberg_exact_1190x1190"]
    print(f"Ring G<=10 disjointness verified (G=10: False, G=11: True)")
    print(f"Exact 1190x1190 10-block n=2: P=1 MGF={bs['mgf_p1_path_ratio']:.4f}x | Val<96>={bs['cyclic_val96_path_ratio']:.4f}x | BS(R=24,L=1100)={bs['beurling_selberg_L1100'][-1]['ratio_to_exact_path']:.4f}x | BS(R=48,full)={bs['beurling_selberg_full_period'][-1]['ratio_to_exact_path']:.4f}x")
    rn = out["forward_rn_evb"]["exact_shift11_kmax10"]
    print("Forward RN (kmax=10): " + ", ".join(f"q={r['q']}:{r['evb_d3plus']:.2e}" for r in rn[:5]))
    print(f"Wrote {p}")


if __name__ == "__main__":
    main()
