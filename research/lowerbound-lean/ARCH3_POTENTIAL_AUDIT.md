# Addendum: Empirical & Analytic De-Risk Audit of Architecture #3 (Compact Potential / Spectral / Causal-RN Decoupling on `M = 2203`)

**Parent Study:** [`REPORT.md`](REPORT.md) (`SHRINCS-LOWERBOUND-01`, branch `research/shrincs-lowerbound-01`)  
**Self-Contained Verifier:** [`arch3_audit.py`](arch3_audit.py) → [`arch3_audit_results.json`](arch3_audit_results.json) (pure Python/NumPy, CPU-only, `< 5 s`, zero external tables, zero Monte Carlo randomness)

---

## 1. Epistemic Separation & Scope

In [`REPORT.md`](REPORT.md) §5, we carefully separated *restricted verifier-family infeasibility* (Level 2, proved in Lean `v4.33.1`) from *unconditional impossibility over all proof architectures* (Level 3, open). This addendum documents an empirical and analytic stress-test of **Architecture #3** — replacing the explicit `(n, a, d, c, a1, a2, a3) × Val<P>` DP of `v7.34/v7.35` on the `2,748 B` (`M = 2203`) FRAMEUP-05 candidate with compact analytic, spectral, or causal-decoupling certificates.

We strictly separate two tiers of evidence:
1. **Self-Contained Reproducible Checks (`arch3_audit.py`, committed & re-runnable in `< 5 s`):**
   - Exact `Z/2203Z` half-tree disjointness (`G = L2 - i1 ≤ 10` vs wrap-around onset `G = 11`).
   - Exact Forward Radon–Nikodym `N_PAIRS = 1` tree-cover DP (`w_RN(k) = min(1, 2^(k-11))`, exact falling factorial `q!/(q-u)!`) demonstrating the supercritical phase transition at `q · 2^(k-11) > 1`.
   - Exact unconditioned binary-tree cover recurrence for `d0, d1, d2, EVB(d ≥ 3)`.
   - Exact exhaustive `1190 × 1190` 10-block `n = 2` `Water` tail (`CUT = 764/32 = 23.875` bits) comparing exact expectation against optimal `P = 1` Chernoff/MGF, linearly-interpolated `Val<96>`, and tilted Beurling–Selberg / Vaaler `R`-mode complex-exponential majorants (`R = 4..48`).
2. **External C++ Probe Telemetry (Non-Kernel, Dependent on Local `v7.34` Tables):**
   - Full 10-block `(d, c)` affine/quadratic/exponential potential propagation (`NP = 1`), Collatz–Wielandt middle-block homogeneity on dumped `v7.34` `V_b` tensors, and `v8.1` / compressed `b4`/`b9` `Water` ablations. These are explicitly labeled **external telemetry** and are not claimed as Lean-checked theorems.

---

## 2. Self-Contained Results (`arch3_audit.py` / `arch3_audit_results.json`)

### 2.1 Axis A — Beurling–Selberg / Vaaler Complex-Exponential Majorants vs `Val<96>`

On the exact exhaustive `1190 × 1190` (`1,416,100`-pair) 10-block `n = 2` `by_sum` distribution with `CUT = 764` (`23.875` bits; exact `P[S ≤ CUT] = 2.378991e-06`, exact `E[2^(-S/32) · 1_{S≤CUT}] = 2.462307e-13`):

| Method | Real Scalars | Ratio to Exact `PATH` | Notes |
|---|---:|---:|---|
| Optimal `P = 1` Chernoff / MGF | 1 | **`6.0439×`** (`9.6444×` prob) | `+504%` Bahadur–Rao overshoot |
| Beurling–Selberg (`L = 1100`, `R = 4`) | 9 | `5.1475×` | Pointwise verified majorant `≥ 1_[0,CUT]` |
| Beurling–Selberg (`L = 1100`, `R = 12`) | 25 | `3.2685×` | Complex modes break convexity under nonlinear `max` |
| Beurling–Selberg (`L = 1100`, `R = 24`) | 49 | **`2.4576×`** | Still `+146%` above exact |
| Beurling–Selberg (full period, `R = 48`) | 97 | **`2.7164×`** | Strictly worse than `Val<96>` |
| Linear-interpolated `Val<96>` (stride 8) | 96 | **`1.4807×`** | Preserves exact pointwise `max` monotonicity (`~1.05×` on full `make_grid`) |

**Conclusion (Axis A):** Complex Fourier–Laplace majorants fail to compress `Water` within `2,748 B`'s `< 1%` (or even zero-`EVB` `+20%`) headroom and do not compose cleanly with pointwise `max`.

### 2.2 Axis D — `Z/2203Z` Disjointness & Forward Radon–Nikodym Phase Transition (`N_PAIRS = 1`)

On the ring `M = 2203` (`X(l) = 2^(-(l-9)) mod 2203` for `l ≥ 10`), relative to `r.index(i1)`:
- At gap `G = L2 - i1`, all descendants of `r.index(i1 + 1)` (containing `r.index(L2)`, `r.sibling(L2)`, and all future virtual subtrees up to layer `L2`) lie in `[0, 2^G - 1]`, while all descendants of `r.sibling(i1)` lie in `[2^G, 2^(G+1) - 1]`.
- Since `2^11 - 1 = 2047 < 2203` and `2^12 - 1 = 4095 ≥ 2203`, **the two halves are 100% disjoint modulo `2203` for all `G = 1..10`, with wrap-around onset at `G = 11`**.
- Consequently, any witness donor `h_j` conditioned on hitting a depth-`k_j ≤ 10` leaf `(u_j, i1 + k_j)` of `r.sibling(i1)` cannot interact with any future target event up to layer `i1 + 10`, and at layer `i1 + 11` its forward distribution `μ` satisfies the universal pointwise Radon–Nikodym bound `dμ/dπ ≤ 2203 / 2^(11 - k_j)` relative to stationary `π`.
- Multiplying the unconditional leaf hit rate `1 / 2203` by `2203 / 2^(11 - k_j)` yields an exact, `N_PAIRS = 1` (zero `a1/a2/a3`) effective leaf weight `w_RN(k) = min(1, 2^(k - 11))` valid for arbitrary non-negative future payoffs `V_{b+1} ≥ 0`.

Evaluating the exact exponential generating function (disjoint witness donors, falling factorial `q!/(q-u)!`) over all covering trees of `r.sibling(i1)` reveals a sharp **subcritical-to-supercritical phase transition** once `q · 2^(k - 11) > 1` (`k ≥ 7` at `q ≥ 14`):

| Load `q` | Uncond. `d0` (`q/2048`) | Uncond. `EVB(d≥3)` (`q/2048`) | Forward RN `EVB(d≥3)` (`KMAX=10`) | Forward RN `EVB(d≥3)` (`KMAX=12`) | Forward RN `EVB(d≥3)` (`KMAX=16`) | Dominant `u` (`KMAX=10`) |
|---:|---:|---:|---:|---:|---:|---:|
| `10` | `4.883e-03` | `2.279e-09` | **`8.488e-07`** | `8.488e-07` | `8.488e-07` | `u = 4` (subcritical) |
| `14` | `6.836e-03` | `8.764e-09` | **`2.942e-03`** | `5.533e-02` | `6.524e-02` | `u = 14` (transition) |
| `18` | `8.789e-03` | `2.397e-08` | **`1.845e+02`** | `1.984e+05` | `8.734e+05` | `u = 17` (supercritical) |
| `22` | `1.074e-02` | `5.355e-08` | **`1.878e+07`** | `1.179e+12` | `2.357e+13` | `u = 21` (supercritical) |
| `27` | `1.318e-02` | `1.216e-07` | **`8.138e+13`** | `6.824e+20` | `1.032e+23` | `u = 26` (supercritical) |

**Key Structural Insight:** Both dual `N_PAIRS = 1` strategies fail at the **exact same `k = 7..10` barrier** on `M = 2203` for `q ≥ 14`:
- **Forward Radon–Nikodym** (`w_RN(k) = min(1, 2^(k-11))`) passes effortlessly at `q ≤ 10` (`8.49 × 10^-7`), then blows up at `q = 18` (`184.5`) and `q = 27` (`8.14 × 10^13`).
- **Backward Bayes (`r2 = 80`)** amplifies `L1 = i1 + k` by `atom(11 - k) / BASE ∝ 2^(k-11)`, triggering the same supercritical explosion in `EVB`.

---

## 3. External C++ Probe Telemetry (Non-Kernel, Local `v7.34` Tables)

For completeness, we record the exact measurements obtained against the local `v7.34` exact-dyadic C++ harness (not re-run by `run_tests.py`):

1. **Axis B — Full 10-Block Composed `(d, c)` Potential Propagation (`MeanTable`, `NP = 1`, `q = 4..40`):**
   - Although single-layer affine envelopes fit `v7.34` `V_b` tensors to `1.031×` median, composing the envelope backward across all 10 blocks (`b = 9 → 0`) yields the following ratios relative to exact `7×4`:
     - `AFFINE_ALL`: `1.040×` (`q=4`), `1.320×` (`q=14`), `1.540×` (`q=18`), `1.875×` (`q=22`), `2.393×` (`q=27`).
     - `QUAD_N0` (quadratic in `d` for `n = 0`, affine for `n ≥ 1`): `1.311×` (`q=14`), `1.524×` (`q=18`), `1.849×` (`q=22`), `2.348×` (`q=27`).
     - `EXP_ALL` (`ψ₀ · exp(ad·d + bc·c)`): `1.023×` (`q=4`), **`1.136×` (`q=14`), `1.224×` (`q=18`), `1.457×` (`q=22`), `1.771×` (`q=27`)**.
     - `AFFINE_L4+` / `QUAD_L4+` (keeping `L = 2, 3` exact): still `1.335× / 1.321×` at `q = 18`, `1.481× / 1.457×` at `q = 22`.
   - All exceed `2,748 B`'s `9%` `MeanTable` slack (while remaining potentially usable on wider-margin constructions such as `S = 2,752 B` with `3.29×` Gate 2 budget).
2. **Axis C — Collatz–Wielandt Middle-Block Homogeneity (`L = 3..7`):**
   - `V_3/V_4` through `V_6/V_7` ratios on dumped `v7.34` tensors vary by only `0.3%–1.2%` (`L = 3..6`) and `4.2%` (`L = 6..7`), confirming Perron–Frobenius convergence in the interior 5 blocks, but saving at most `~2×` on `MeanTable` and not collapsing `Water`'s non-homogeneous `Val<P>` shifts.
3. **Axis D — `Water` `N_PAIRS` Compression (`6×4`, `P = 96`, `pat_j = 1`):**
   - **Optimistic zero-`EVB` `N_PAIRS = 1`:** `15.79M` `Val<96>` convs across `q ∈ {6, 10, 14, 18, 22, 27}` (`59.3 s` on 10 cores; projected `~0.5 CPU-h` Lean for PDL and `~3–6 CPU-h` total incl. `MeanTable` and `N_PAIRS²`-collapsed `EARLY`).
   - **100%-sound `N_PAIRS = 1` (`v8.1`):** Class I (`v_loc` promotion) needs zero `(a1, a2, a3)`, Class II at `r=80` adds `+11%`, `EVB(rH=80, r2=0, r3=0)` adds `+3%` (`1.51e-5/slot`), **but `EVB(rH=80, r2=80, r3=80)` jumps `4,000×` to `6.28e-2/slot`, blowing up `Water` by `33×` (`254×` on `3×2`)**.
   - **100%-sound compressed `(a1, a2)` (`q = 14, 18`, `P = 96, 6×4, pat_j = 1`):**
     - `b4` (`{0, 80}²`): `2.146×` / `6.647×` PATH, `1.967×` / `5.677×` D+L (`46.9 s` C++, `5.78M` convs for 2 loads).
     - `b9` (`{0, 2, 80}²`): `1.231×` / `1.637×` PATH, `1.171×` / `1.503×` D+L (`91.8 s` C++, `8.74M` convs for 2 loads).

---

## 4. Overall Architectural Conclusion

1. **For `S = 2,748 B` (`M = 2203`, `+0.8%` Gate 2 slack):** Architecture #3 is a **NO-GO**. Neither Fourier–Laplace majorants, smooth 10-block `(d, c)` potentials, Collatz–Wielandt time homogeneity, nor `N_PAIRS = 1` Forward Radon–Nikodym / compressed `b4`/`b9` `(a1, a2)` clears both the security cap and Yukon's `20 CPU-h` ceiling.
2. **Design implication for `S ≤ 2,752 B`:** The exact obstructions identified here point directly to two viable Yukon-qualifying paths at `≤ 2,752 B` (still beating the `2,753 B` contest record):
   - **Wider Gate 2 budget on `Match/Tapered` (`S = 2,752 B`, `A = 153`, `3.29×` Gate 2 slack):** Where compressed `b9`/`b4` + `P = 48/96` + `evb_ctq` + smooth `(d, c)` potentials have `> 3×` room instead of `0.8%`.
   - **Zero-`Event B` / subcritical-`q` FTS architectures:** Where `EVB` is structurally absent or `q_eff ≤ 10` keeps `w_RN(k) = min(1, 2^(k-11))` strictly subcritical (`8.49 × 10^-7`).
