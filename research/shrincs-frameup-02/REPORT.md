# SHRINCS-FRAMEUP-02: Certify Coverage or Reject the 2,748-Byte Tapered Ring

## Executive Verdict

| Artifact / Target | Verdict | Key Quantitative Result |
|---|---|---|
| **Exact `FRAMEUP-01` Candidate** (`2,748 B`, `HMSG_T = 59,526`, naive `X_0 = 1`) | **REJECTED** | Two independent fatal failures: (1) repeating `X_0 = 1` at the Layer 9 → 10 seam creates a deterministic `2,053×` rejoin spike (`-0.897172 b` at `q=18`), collapsing adaptive `Bs > 1.09`; (2) even with the seam fixed, `HMSG_T = 59,526` fails unsplit (`Bs = 1.16967`), sits razor-thin (`~0.9966`) with `PathLe` split at `1.0024×`, and **fails even with split at `1.05×` (`Bs = 1.01086 > 1.0`)**. |
| **Repaired `2,748 B` Candidate** (`s = 1` continuous halving `X_0 = 1027`, `HMSG_T = 108,200`, `2^25` 2-scan global digest cap) | **QUANTITATIVELY VIABLE — NOT YET LEAN-CERTIFIED** | Saves `-0.862` wire bits (`21,982.43` b → `1.57` b spare in `2,748 B`); passes `NumSec.lean` adaptive bill **even UNSPLIT** (`Bs = 0.99284 < 1.0` at `1.0024×`) and passes **with `PathLe` split up to `1.15×` conservative envelope slack** (`Bs = 0.99262 < 1.0`); `~118k` spare signing calls; universal completeness (`2^256 · p_fail = 2^-191.4 ≪ 2^-128`) and termination (`~7.3%` of `CYCLE_LIMIT = 2^36`). **Formalization blocker (`SHRINCS-FRAMEUP-03`):** a naive `2.0×` per-layer scalar bound collapses ring coverage to `106.5 b` (fails even at `108,200`), so Lean must formally certify multi-block cooldown renewal (`≤ 1.15×` equivalent) + sound combination firewall before building RV64IM signer/verifier. |
| **Independent Small Task:** Fourth-Moment Pair-Collision Lemma + Regenerated `Unsent60Tab1.v7` | **COMPLETE & LEAN 4 KERNEL-VERIFIED** | Proved `cnt_fourth` (preserving bipartite `C₄` term), `markov4`, and pure-product `cheb4_ok` in `PairFourthMoment.lean` (`[propext, Classical.choice, Quot.sound]`, `42.8 s`); regenerated all `958/958` tail cells of `Unsent60Tab1.v7` and kernel-verified `c7_fourth`, `j0_fourth`, `pays0_fourth` in `Unsent60V7Fourth.lean` (`[propext]`, `3m58.8s`), lowering conditional minimum `X 0` from `32,834` to **`32,802` (`-32` calls)**. |

> **Verification Honesty & Contest Contract:** All research files reside strictly under `research/shrincs-frameup-02/`. The contest `submission/` directory is completely untouched. **No RV64IM signer/verifier image or Lean contest-acceptance proof was built**, per the gate policy ("Build the signer and verifier only after the security and cost gates provide sufficient margin").

---

## 1. Source Pins & Candidate Baseline

- **Contest source pin:** `Layr-Labs/shrincs.golf` at `77365c73668d2ae7288bb1b7112b69157738baad`
- **Upstream ring model pin:** `bramcohen/layered-ring-hash-signatures` at `f879f214997e0a8a33397d1c5a510745e28b4f25`
- **Handoff note:** The local commit `38e891962e42fd2718ed8b7d86c009a25a0176d3` ZIP/bundle from `research/shrincs-frameup-01` was not present in the environment; all candidate parameters, counts, and witnesses were independently reconstructed and verified directly from `77365c7` and `f879f21`.

**Assessed 2,748-byte parameters:**
- Hypertree (`85` WOTS+C chains):
  - `N = [512, 992, 512, 412]` (`Z = 107,130,945,536 ≈ 2^{36.6406}`, strong tier `Z_m = 107,129,273,333`, `λ_m = 10.262609`; weak tier `Z_w = 105,823,927,793`, `λ_w = 10.389189`)
  - `L = [20, 22, 21, 22]`, `w = [66, 43, 54, 43]`, `V = [512, 397, 441, 397]`
  - `auth0_hi = [156, 158, 182, 158]` (independently reproduced bit-exact in `signing_and_counter_audit.py`), `auth_top_hi = 4,757`
  - Original `HMSG_T = 59,526` (`21,983.29292101878` wire bits); **repaired `HMSG_T = 108,200`** (`21,982.430` wire bits, `1.57` b spare in `2,748 B`)
- Tapered Ring FTS:
  - `2` top roots returned to `WOTS0`, `P = 10` expanding binary prefix transitions (Layers `0..9`, widths `2..2,048`; 5 unreachable coordinates omitted at Layer 10), `R = 39` ring transitions (`D = 49` total) of prime width `m = 2,053`, shared chains cap `c = 6`, private terminal chain at Layer 49, `10` length-`5` depth words of sum `E = 12` (`N_W = 1,190` codewords; `log₂(2^{50} · 1190^{10}) = 152.1675` b).
  - Verified exact counts (`tapered_ring_exact.py`, `check_2748_budgets.py`): FTS build `602,460`, FTS verify `464`, whole worst-route verifier `2,254 ≤ ⌊4121·2748/5024⌋ = 2,254` (slack `0` calls / `412` numerator units).

---

## 2. Gate 1: Exact Exposure-Closure Audit & Counterexamples

### 2.1 Reduced-Graph Exactness & Untruncated Donor Engine (`< 5 MiB` RAM)

- **`tapered_ring_exact.py`:** Implemented brute-force forward-derivation closure (including recursive two-parent combinations, prefix-to-ring transitions, wrap-around returns, two top roots, and private terminal chain) vs dynamic programming on reduced tapered rings. **Passed `300 / 300` exact history matches** across `P ∈ {2,3,4}`, `m ∈ {11,19,29,37}`, `q ∈ {3..6}`.
- **Exact prefix tail mass at Layer 10 (`q = 18`):** Reproduced `mass(n_10 ≥ 4) = 4.98614259e-11` (prompt: `4.98614e-11`, ratio `1.000001`).
- **`tapered_ring_audit.py` (`ExactBlockRing`):** Eliminated the `6.19 GiB` / `30,940`-state `nmax` bottleneck via inclusion-exclusion block transfer over exact depth-word multiplicities, running **untruncated `nmax = q` with all simultaneous joins `j = 0..q`** in `< 5 MiB` RAM and `< 1 s`:
  - At `q = 18`: `nmax = 3` (`108.620 b`) vs untruncated `nmax = 18` (`108.618123 b`, delta `-0.0018 b`). The entire `n_10 ≥ 4` continuation contributes `2.343361e-37` (`121.6828 b`, `0.012%` of total).
  - Under Poisson(`λ = 10.26245`): `nmax = 3` (`112.1524 b`) vs untruncated (`112.1508 b`, delta `-0.0016 b`).
  - **Key takeaway:** Truncating `nmax = 3` was *not* the real security flaw; the real flaws are (a) the seam geometry and (b) the adaptive second-moment / `PathLe` variance budget.

### 2.2 Counterexample 1: Naive `X_0 = 1` Seam Diamond Bug (`-0.8972 b` Loss)

The binary prefix layers `0..9` compute `x_10 = ∑_{ℓ=0}^{9} b_ℓ · 2^{10-ℓ}` (ending with step `2^0 = 1` at Layer 9 → 10). If the ring starts with Bram Cohen's default `X_0 = 1` (`s = 0`), then **two consecutive layers use offset `±1`**, forming a deterministic 4-cycle diamond across the seam:

| Ring Offset Schedule (`X_t = 2^{-(t+s)} mod 2053`) | Worst-Case Rejoin over ALL `(d=0..10, t=0..14, x_r, b_r)` | Location | Exact Seam Loss at `q = 18` |
|---|---|---|---|
| **Naive `s = 0` (`X_0 = 1`)** | **`2,053.00×`** (`1/m`) / `1,026.50×` (`1/2m`) | `d = 10, t = 0` | **`-0.897172 b`** (`108.618 → 107.721 b`, `1.8624×`!) |
| Shifted `s = 10` (`X_0 = 1642`) | `8.02×` | `d = 2, t = 0` | — |
| Bit-reversed prefix + `X_0 = 1` | `48.12×` (d-avg) | `d = 2, t = 2` | — |
| **Continuous Halving `s = 1` (`X_0 = 1027 = 2^{-1} mod 2053`)** | **`2.00×`** (`1/1024`) | `d = 5, t = 5` (single layer) | **`0.000 b`** |

- **Exact `Z_2053` Markov cooldown proof (`exact_adaptive_and_envelope.py`, `exact_split_and_cooldown_cert.py`):** Under continuous halving `s = 1`, prefix + ring form a single unbroken halving walk `2^{10}, 2^9, …, 2^0, 2^{-1}, …, 2^{-39} mod 2053`. After any exit/side-hit (`u_0 ∈ {+2, -2}`), the **exact worst-case** return probability to other-parent `{-1, +1}` over all target bitstrings `b_r` is:
  - `Δt = 1..9`: **`0.0000e+00` (`0.00×`)** (exact 9-layer deterministic exclusion window!)
  - `Δt = 10`: **`1/1024 = 9.7656e-04` (`2.00×`)** (single wrap layer)
  - `Δt ≥ 11`: **`1/2048 = 4.8828e-04` (`1.00×` of `1/2048`, `1.00244×` of `1/2053`)**
- Averaged over prefix exit depth `d ∈ 0..10`, expected per-block other-parent hazard is `1.0005×` (Ring Blocks 0–1), `1.0001×` (Block 2), and `1.0000×` (Blocks 3–7) of `1/2048`. Worst-case `d` gives `1.2000×` (`6/2048`) in at most one 5-layer block while preceding `~1.8` blocks are `0.00×`.
- **Sound combination firewall (`sound_cert_analysis.py`):** Replacing Bram Cohen's independence heuristic `p_c = τ^2` with the monotone sound firewall `p_comb_sound(q)` bounds empirical recursive combinations conservatively (`1.12×–1.24×` upper bound on reduced graphs) with negligible cost (`+0.03 b` vs Bram's `1/2053` proxy).

### 2.3 Exact Deterministic Adaptive Security (`K1`, `K2`, `PairLe`, and `PathLe` Split)

To lift coverage into `ShrincsGolf/Security.lean` (`NumSec.lean` / `CodeWCovValue.lean`), we computed **100% deterministic, zero-MC-noise** `K1 = E[pathCov]` and `K2 = E[pathCov^2]` for all `q = 1..35` (`exact_adaptive_and_envelope.py`, `32.38 s`), full off-diagonal `PairLe` across divergence layers `L = 0..48`, and noise-free `n_out`-conditioned `PathLe` heavy/light splits (`exact_pathle_cert.py`):

- **Exact deterministic `K1` and `K2` (`s = 1`, `1/2048` scale `1.00244×`, sound firewall):**
  - `q = 18`: `E[cov] = 108.603197 b`, `E[pathCov^2] = 133.305962 b`.
  - **Strong tier (`Z_m = 107,129,273,333`, `λ = 10.262609`):** `muLo (q=1..28) = 112.133085 b`, `muHi (q=29..35) = 122.073572 b`, `mu_tot = 112.131617 b`, `E[pathCov^2] = 136.974767 b`, unsplit diagonal `dg = E[pathCov^2] / (2^{50} · Z_m) = 223.6154 b` (`1.812e-17` of `2^{-168}`).
  - **Weak tier (`Z_w = 105,823,927,793`, `λ = 10.389189`):** `mu_tot = 112.019490 b`, `dg = 223.4819 b`. Because `m2C ~ 2^{-223.5} ≪ 2^{-168}`, `rateA`/`rateB` oracle-query excess terms are `< 10^{-12}`!
- **Exact off-diagonal `PairLe` (`L = 0..48`, Poisson-weighted):** `L=0: 221.524 b`, `L=5: 231.039 b`, `L=10: 228.857 b`, …, `L=40: 203.940 b`, `L=45: 199.652 b` (`0.0002×` of diagonal `186.975 b`). Total off-diagonal `PairLe < 0.002×` of diagonal.

**Exact `NumSec.lean` Adaptive Bill (`c = 0.94815 · 2^{-127}`; requires `Bs ≤ 0.999`):**

| Envelope / Geometry | `HMSG_T` | `acc·μ` (units `2^{-127}`) | Unsplit `Bs` | Optimal `PathLe` `SPLIT Bs` | Verdict |
|---|---:|---:|---:|---:|---|
| **Naive prompt (`s=0, X_0=1`, `-0.8972 b` bug)** | `59,526` | `0.873–0.935` | **`> 2.5` (FAIL)** | **`> 1.09` (FAIL)** | **REJECTED** |
| Continuous `s=1` (`1.0024×`, exact `K1/K2`) | `59,526` | `0.5020` | `1.16967` (FAIL) | `0.99224` (cal. `~0.9966`) | Razor-thin (no proof slack) |
| Continuous `s=1` (`1.0024×`, exact `K1/K2`) | **`108,200`** | `0.2762` | **`0.99284` (PASS!)** | **`0.96266` (PASS!)** | **PASS (even unsplit!)** |
| Conservative **`1.05×`** scalar envelope (`s=1`) | `59,526` | `0.5825` | `1.28281` (FAIL) | **`1.01086` (FAIL)** | **REJECTED at 59,526** |
| Conservative **`1.05×`** scalar envelope (`s=1`) | `65,000` | `0.5334` | `1.19572` (FAIL) | **`0.99996` (FAIL)** | **FAIL** |
| Conservative **`1.05×`** scalar envelope (`s=1`) | `75,000` | `0.4623` | `1.10701` (FAIL) | `0.98676` (PASS) | PASS |
| Conservative **`1.05×`** scalar envelope (`s=1`) | **`108,200`** | `0.3204` | `1.00738` | **`0.96727` (PASS!)** | **PASS** |
| Conservative **`1.15×`** scalar envelope (`s=1`) | `59,526` | `0.9759 ≥ c` | **FAIL (mean)** | **FAIL (mean)** | **REJECTED** |
| Conservative **`1.15×`** scalar envelope (`s=1`) | `90,000` | `0.6454` | `1.29149` (FAIL) | `1.01641` (FAIL) | FAIL |
| Conservative **`1.15×`** scalar envelope (`s=1`) | **`108,200`** | `0.5369` | `1.12320` | **`0.99262` (PASS!)** | **PASS (up to `1.15×`!)** |
| Conservative **`1.15×`** scalar envelope (`s=1`) | `120,000` | `0.4841` | `1.07438` | `0.98373` (PASS) | PASS |
| Ultra-conservative **`2.0×`** scalar envelope | `108,200` | `> 12` | **FAIL (`106.5 b`)** | **FAIL (`106.5 b`)** | **FAIL — cannot use crude `2×`!** |

### 2.4 Counterexample 2 & Formalization Blocker (`SHRINCS-FRAMEUP-03`)

Ring coverage scales approximately as `(scale)^7` across the 7–8 ring blocks (`~10` bits lost per `2×` increase in effective off-route arrival rate). Consequently:
- A naive per-layer `2.0×` scalar upper bound (ignoring the 9-layer exact `0×` cooldown window before the single `2.0×` wrap at `Δt = 10`) collapses Poisson coverage from `112.15 b` to **`106.52 b`** (`tapered_ring_certify.py`), which fails `NumSec.lean` even at `HMSG_T = 108,200` (`> 2^19` needed).
- Therefore, **Lean formalization (`SHRINCS-FRAMEUP-03`) must prove multi-block exposure-closure dominance** establishing an effective rate `≤ 1.15×` of `1/2048` (exploiting the exact `0×` cooldown over `Δt = 1..9` and `p_comb_sound(q)` firewall) together with canonical strong-unforgeability encodings (domain byte `64`, 6-bit layer field, 24-bit counter canonicality, two top roots). Until that Lean proof closes, building an RV64IM signer/verifier is premature and explicitly deferred.

---

## 3. Gate 2: Signing MGF, 24-Bit Completeness, Universal Runtime Cap & DP Padding Audit

Verified in `signing_and_counter_audit.py` and `check_2748_budgets.py` against `S2795/Machine/Defs.lean`:

1. **WOTS+C Codebooks & Counter Caps (reproduced exact):**
   - `Layer 0 (N=512, L=20, w=66, V=512)`: `CT = 56,991`, `CHI(104) = 156`, `CR = 753,676 < 2^{24}`, `q_skip = 41,277 / 10^7`, Geom MGF `62,705.8` eq calls, tree build `667,262`.
   - `Layer 1 (N=992, L=22, w=43, V=397)`: `CT = 56,181`, `CHI(104) = 158`, `CR = 908,293 < 2^{24}`, `q_skip = 139,025 / 10^7`, Geom MGF `62,400.0` eq calls, tree build `919,830`.
   - `Layer 2 (N=512, L=21, w=54, V=441)`: `CT = 48,784`, `CHI(104) = 182`, `CR = 953,829 < 2^{24}`, `q_skip = 73,541 / 10^7`, Geom MGF `53,112.5` eq calls, tree build `571,518`.
   - `Layer 3 (N=412, L=22, w=43, V=397)`: `CT = 56,181`, `CHI(104) = 158`, `CR = 1,342,694 < 2^{24}`, `q_skip = 139,025 / 10^7`, Geom MGF `62,400.0` eq calls, tree build `382,025` (keygen preserves existing top tree).
   - Total 4-layer counter-search Geom MGFs = `240,618.4` eq calls.
2. **Digest Search MGF Headroom & Universal Completeness / Runtime Cap:**
   - At `HMSG_T = 59,526`: Geom MGF = `65,484.1` eq calls (`229,383.5` remaining for HT matching); 1-scan fail = `2^{-406.62} ≤ 2^{-384}`.
   - At **repaired `HMSG_T = 108,200`**: Geom MGF = `130,439.7` eq calls (`+64,956` calls; **`164,427.8` remaining** for HT matching vs `~111,450` baseline HT matching → **`~53k` net margin** before even re-optimizing HT match tables, or `~118k` above `3,450,128` base subtotal!).
   - **All-message completeness & universal termination at `HMSG_T = 108,200`:**
     - Single 24-bit scan (`2^{24}` steps) fail probability = `4.561e-68 = 2^{-223.70}` (not enough for union bound over `2^{256}` messages: `2^{256} · 2^{-223.70} > 1`).
     - **Explicit global cap of 2 scans (`2^{25} = 33,554,432` max digest tries across 2 fresh salt seeds):** failure probability = `2^{-447.40} ≪ 2^{-384}`, so all-message union bound is `2^{256} · 2^{-447.40} = 2^{-191.4} ≪ 2^{-128}`!
     - Worst-case runtime under the `2^{25}` cap is `~5.0 × 10^9` RV64IM cycles (`~7.3%` of `CYCLE_LIMIT = 2^{36}`), establishing a universal `Termination` bound for all inputs including failed searches; MGF penalty of scan-1 spillover is `2^{-223.70} · z^{2^{24}} = 2^{-152.02} ≪ 2^{-128}` (negligible).
3. **Required `S2795/Machine/Defs.lean` DP Table Revisions for `w_0 = 66, V_0 = 512`:**
   - **Pre-padding overflow caught (`Defs.lean:68`):** `w_0 = 66` requires `8 × 66 = 528` bytes of pre-padding (`> 512` bytes currently allocated; overflows by `16` bytes!). Must raise pre-padding to `≥ 528` (e.g., `576` or `640` bytes).
   - **64-bit integer safety verified:** `max cntW(66, 10, x ≤ 512) = 10,228,984,817,673,116` (`54` bits `< 2^{64}` — fits in a single RV64 `u64` word without overflow).
   - **Table count revision (`Defs.lean:70`):** `dpA` currently alternates 2 tables (`l % 2 = 0`); because `(w, V)` now has **3 distinct pairs** (`(66, 512)` at `l=0`, `(54, 441)` at `l=2`, `(43, 397)` at `l ∈ {1, 3}`), `dpA` must allocate **3 distinct DP tables**.

---

## 4. Independent Small Task: Formalized Fourth-Moment Lemma & Regenerated `Unsent60Tab1.v7`

### 4.1 Lean 4 Formalization (`PairFourthMoment.lean`)

Proved the exact fourth central moment of pair collisions `cnt f g` between independent uniform lists `f : Fin n → R`, `g : Fin m → R` over `|R| = c`, **explicitly preserving the bipartite four-cycle (`C₄`) term** (`2 m(m-1) p^3 (1-p)` inside `ex_row_var_sq`, lifting to `6(n-1)(m-1) p^2 v`):

$$\mathbb{E}\big[(\mathrm{cnt}(f,g) - \mu)^4\big] = 3 v^2 + v\Big(1 - 6p(1-p) + 6(n-1)(m-1)p^2\Big), \quad p = \tfrac{1}{c},\; v = nmp(1-p).$$

- **Verification command:** `lake env lean research/shrincs-frameup-02/PairFourthMoment.lean` (against `ShrincsGolfCandidate.Match.CostLevel`)
- **Result:** Exit code `0`, `real 0m42.827s`, zero warnings, zero `sorry`:
  - `ShrincsGolfCandidate.Match.FourthMoment.cnt_fourth` → `[propext, Classical.choice, Quot.sound]`
  - `ShrincsGolfCandidate.Match.FourthMoment.markov4` → `[propext, Classical.choice, Quot.sound]`
  - `ShrincsGolfCandidate.Match.FourthMoment.cheb4_ok` → `[propext, Classical.choice, Quot.sound]`
- **Pure-product drop-in bound (`cheb4`):** Using `(n-1)(m-1) ≤ n·m = p` keeps `cheb4 X c p` a pure function of `p = n·m` (valid for all `b ≥ 3`, `2^b ≥ 8`), dropping into `CostEval.cells` without changing `CostEval.Pl` and achieving the **exact same `X 0 = 32,802`** as exact `(n-1)(m-1)`.

### 4.2 Regenerated `Unsent60Tab1.v7` (`Unsent60V7Fourth.lean`, `unsent_v7_probe.py`)

- **Reproduced baseline (`unsent_v7_probe.py`):**
  - `958 / 958` old tail cells (`T > 80`) of `Unsent60Tab1.v7` matched bit-exact.
  - Both old root integers reproduced bit-exact: `R0 = 20361108267007854441`, `R = 24227536101205557446`, `X0 = 32,834`.
  - `18 / 18` finite-space exact rational checks passed in `fourth_moment_check.py` (confirming `C₄` is strictly necessary: e.g., at `n=3, m=3, c=3`, exact `M4 = 50/3`, omitting `C₄` undercounts at `34/3`).
- **Kernel-verified regenerated table (`Unsent60V7Fourth.lean`):**
  - **Verification command:** `lake env lean research/shrincs-frameup-02/Unsent60V7Fourth.lean`
  - **Result:** Exit code `0`, `real 3m58.843s`, zero warnings, zero `sorry`:
    - `c7_fourth` (`lev4` across all `1,038` cells; `958 / 958` tail cells strictly tightened, `v7_fourth` SHA-256 `705a7289d02746195acc78b814a878def453a402899ca46d80d28f3c6fc1470d`) → **`[propext]`**
    - `j0_fourth` (`rtU_77365c7` with `R0 = 20359176347106778202`, `R = 24225237323627531222`) → **`[propext]`**
    - `pays0_fourth` (`X0 = 32,802` passes `pays` and `32,801` fails → **`-32` calls**) → **`[propext]`**

---

## 5. Research Artifacts Inventory (`research/shrincs-frameup-02/`)

| File | Purpose | Status |
|---|---|---|
| `REPORT.md` | Authoritative Gate 1/2 + fourth-moment audit report | Complete |
| `candidate_receipt.json` | Machine-readable verdicts, parameters, metrics, and Lean receipts | Complete |
| `PairFourthMoment.lean` | Lean 4 proof of `cnt_fourth` (with `C₄`), `markov4`, `cheb4_ok` | Exit `0`, `[propext, Classical.choice, Quot.sound]` |
| `Unsent60V7Fourth.lean` | Lean 4 `decide +kernel` check of `v7_fourth`, `J0_fourth`, `X0 = 32,802` | Exit `0`, `[propext]` |
| `v7_fourth_receipt.json` | Exact checksum and integer deltas for regenerated `v7_fourth` | Verified |
| `tapered_ring_exact.py` | Brute-force vs DP closure (`300/300` exact) & seam counterexamples | Exit `0` |
| `tapered_ring_audit.py` | Untruncated `nmax = q` `< 5 MiB` block-transfer engine & `Z_2053` walk | Exit `0` |
| `tapered_ring_certify.py` | Full `-0.8972 b` seam diamond audit & `1×/1.25×/2×` envelope bounds | Exit `0` |
| `sound_cert_analysis.py` | Continuous halving `s=1` scan & empirical sound firewall validation | Exit `0` |
| `exact_adaptive_and_envelope.py` | Exact `Z_2053` Markov cooldown, deterministic `K1/K2` (`q=1..35`), full `PairLe` | Exit `0` |
| `exact_split_and_cooldown_cert.py` | Exact renewal hazard per 5-layer ring block under `s = 1` | Exit `0` |
| `exact_pathle_cert.py` | Noise-free `n_out`-conditioned `PathLe` split across `1.0024× / 1.05× / 1.15×` | Exit `0` |
| `check_2748_budgets.py` | Exact WOTS+C, verifier cap (`2,254 ≤ 2,254`), and signing MGF checks | Exit `0` |
| `signing_and_counter_audit.py` | Exact `auth0_hi`, `CT/CR`, 24-bit scan completeness, 2-scan `2^{25}` cap | Exit `0` |
| `fourth_moment_check.py` | `18/18` finite-space exact rational verification of `M4` with `C₄` | Exit `0` |
| `unsent_v7_probe.py` | Reproduces `958/958` old tail cells, old `R0/R/X0`, and pure-`p` vs exact-`nm` `v7` | Exit `0` |
| `generate_v7_lean.py` | Generates `Unsent60V7Fourth.lean` and `v7_fourth_receipt.json` from `77365c7` | Exit `0` |
| `adaptive_bill_audit.py` | Initial `log₂(pathCov)` tail distribution & `PairLe` diagnostic | Exit `0` |
