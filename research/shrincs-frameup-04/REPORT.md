# SHRINCS-FRAMEUP-04: Invisible Width and Unified Disclosure Closure

**Study:** `SHRINCS-FRAMEUP-04`  
**Branch:** `research/shrincs-frameup-04` (branched from FRAMEUP-03 commit `fe281f4f52a2a28e3776505ec6498cceaea702cc`)  
**Contest Submission Status:** `submission/` preserved 100% untouched; **contest acceptance NOT claimed**  
**RV64IM Implementation Decision:** `HOLD_NO_RV64IM` (pending concrete `VCVio` Tapered Ring verifier, wire-decoding bridge, and full measure-level `PathLe`/`PairLe` binding)

---

## 1. Executive Summary & Gate Verdicts

SHRINCS-FRAMEUP-04 closes Gates A, B, and D — and completes standalone pure Lean 4 certification of the modular cooldown geometry, two-sided sandwich renewal domination, multi-donor replay, `2^180`-scaled Poisson aggregation, recursive combination recurrence, fractional water-filling, and two-regime adaptive SUF-CMA security bill — for a **2,748-byte stateless Tapered Ring signature** (10 bytes smaller than the `2,758 B` #1 leaderboard mark and 47 bytes below the `2,795 B` baseline) under the original contest resource and security limits (`BUDGET_KEYGEN = 395,263`, `BUDGET_SIGN = 3,744,996`, `VERIFY ≤ 2,254`, `FAILURE = 2^-128`, `LIFETIME = 2^40`, `SECURITY_BITS = 127`).

Crucially, during Gate B reduced-instance auditing, we caught and repaired **two major soundness flaws** that would otherwise have overstated security:
1. **Shared-chain endpoint combination probability (`p_rev = 0.526 → p_endpoint = 1.0`):** Because revealing *any* chain depth `e ∈ {0..6}` deterministically hashes forward to the chain endpoint `H^6(child)`, upward combination occurs with `p_endpoint = 1.0` (0.75 non-join, 0.25 join), not `0.526`. Under sound `p_endpoint = 1.0`, every standalone additive firewall (`T_6_dONF + additive` and even `T_SandwichTwoON + additive`) fails the security bill (`AddBill ≥ 1.091`), proving Gate B unified disclosure closure (`fire = 0`) is strictly necessary.
2. **Exact deterministic `1/32`-bit 5D-CDF `PathLe` + Full Shared-History `PairLe_Unified`:** Old Monte Carlo `PathLe` exhibited `±50%` fluctuations across loads `q` and understated `q = 20..32` by `0.10×–0.74×`. We replaced it with an exact algebraic `8^5 = 32,768`-state 5D-CDF max-convolution engine (sound `floor` binning at `1/32`-bit resolution, verified pointwise `q = 1..32` at `1.0000×–1.0001×` with zero MC noise) paired with a full 4-state cooldown shared-history `PairLe_Unified` DP (`PT / PC1 / PC2 / PA` + exact Block-9 multinomial split `H_la_pair`).

To recover the `+0.40 b .. +1.05 b` margin lost to `p_endpoint = 1.0` and full shared-history `PairLe_Unified` (`~1.27×–1.82×` the diagonal variance term), we proved two structural improvements inside our existing 13-state `T_SandwichTwoON+C4_10+ADJ1` framework (zero new Lean states):
- **Pointwise-over-`B` two-sided sandwich lower bounds + `zero_cooldown_c4_outer`:** Kernel-verified in `CooldownGeometry.lean`, certifying `90.1%–92.7%` of `hFAR15` real across all 8 primes and proving `h_comb(C4_1) = 0` for pure real `u0 ∈ {±3, ±4, ±6}` cooldown states.
- **Non-recycling Tier 1/2 projection caps (`PURE_W2_CAP = 5`, `T2_cool`, `NC_NS_CAP = 8`):** Eliminated the artificial `S1_W ↔ W1 ↔ W2` cooling trap and 93% Tier-3 `MAX` leak, closing **BOTH** the `≥ 1%` headroom target under `2^26` **AND** strict `2^25`-cap feasibility under full shared-history `PairLe_Unified` (`fire = 0`):

| Candidate | Cap | `FTS_BUILD` | Wire (bits) | Sign Spare | `muLo_U` (b) | Full `PairLe` `Bill(A)` | `Bill(B)` | Certified Headroom | Role |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`m = 2203, HMSG_T = 154,000`** | **`2^26`** | **`644,385`** | **`21,983.922`** | **`+1,715`** | **`111.0946`** | **`0.98650`** | **`0.98644`** | **`+1.35%`** | **Primary Champion (`≥ 1%` target, `≤ 987/1000` in Lean)** |
| `m = 2437, HMSG_T = 114,000` | `2^25` | `709,788` | `21,983.356` | `+2,845` | `111.4374` | `0.99596` | `0.99590` | `+0.40%` | Best Strict `2^25` Champion (zero extra scan bit) |
| `m = 2411, HMSG_T = 114,000` | `2^25` | `702,521` | `21,983.356` | `+10,122` | `111.4340` | `0.99612` | `0.99606` | `+0.39%` | High-Spare Strict `2^25` Champion (`+10k` sign calls) |
| `m = 2411, HMSG_T = 108,200` | `2^25` | `702,521` | `21,983.431` | `+18,773` | `111.4340` | `1.00122` | `1.00116` | `-0.12%` | Mandatory Control (narrow miss under full `PairLe`) |
| `m = 2053, HMSG_T = 108,200` | `2^25` | `602,460` | `21,983.431` | `+118,897` | `110.7944` | `1.06976` | `1.06970` | `-6.98%` | Mandatory Control (FRAMEUP-03 baseline, fails) |

### Gate Verdicts

| Gate | Verdict | Summary |
|---|---|---|
| **Gate A: Joint Width & Threshold Optimization** | **`PROVED`** | 14-prime × 17-threshold Pareto sweep (`314` `(m,q)` tasks + `1.0000–1.0001×` exact `1/32`-bit 5D-CDF `PathLe`); `CooldownGeometry.lean` kernel-verifies modular cooldown (`u0 = ±2, ±3, ±4, ±6`), `zero_cooldown_c4_outer`, survival-conditioned hazards, and pointwise-over-`B` sandwich lower bounds across 8 primes. |
| **Gate B: Unified Disclosure Closure** | **`PROVED`** | 13-state `T_SandwichTwoON+C4_10+ADJ1` (`fire = 0`, `p_endpoint = 1.0`) + exact `1/32`-bit 5D-CDF `PathLe` + 4-state shared-history `PairLe_Unified` closes primary champion at `+1.35%` headroom (`0.98650 < 1`) and strict `2^25` at `+0.40%/+0.39%`; `12/12` exact reduced-ring domination checks pass; head-to-head proves `T_6_dONF + additive` fails across all candidates. |
| **Gate C: Formal Security Closure** | **`PARTIAL_PROVED_OPEN_VCVIO`** | All 3 pure Lean 4 security modules (`CooldownGeometry.lean`, `RenewalTransfer.lean`, `FirewallAndComposition.lean`) compile with 0 warnings, 0 `sorryAx`, and strictly permitted axioms (`[propext, Classical.choice, Quot.sound]`), certifying `bill ≤ 987/1000 < 1` for `(2203, 154000)`; concrete `VCVio` verifier/measure bridge remains `OPEN`. |
| **Gate D: Resource Recertification** | **`PROVED`** | `BudgetRecert.lean` kernel-verifies exact wire `≤ 2,748 B` (`2,747 B` impossible), verify `2,254 ≤ 2,254`, keygen `394,394 ≤ 395,263 (+869)`, `cheb4` signing MGF `65,205.18 ≤ 65,536 (+1,715)`, completeness fuel `584 b > 384 b` (`2^-328` all-msg fail), universal termination, and canonical injectivity. `RV64IM = HOLD_NO_RV64IM`. |
| **Gate E: Exploratory Adaptive-Width Graph** | **`NUMERICALLY_SUPPORTED`** | Negative result (kept strictly separate from primary uniform candidate): uniform `m = 2411` strictly dominates all 4 full-width matched-cost nonuniform profiles (`-0.022 b` to `-0.273 b` in worst-case max coverage at `q = 12`) and all cost-matched reduced `m = 37` profiles (`-0.102 b` to `-0.434 b`). |

---

## 2. Gate A: Joint Width and Threshold Optimization

### 2.1 Exact Modular Cooldown Geometry & Pointwise-Over-`B` Sandwich Lower Bounds

For every prime `m ∈ [2053, 2621]` with continuous halving seam `X_0 = (m + 1) / 2` (`X_ℓ = 2^{9-ℓ} mod m` for `ℓ ≤ 9`, `X_ℓ = (2^{-1})^{ℓ-9} mod m` for `ℓ ≥ 10`), the normalized relative offset `u_t = (pos_h(t) - pos_r(t)) · X_t^{-1} mod m` evolves via `u_{t+1} = 2 u_t + 2(b_h - b_r) mod m`. In `CooldownGeometry.lean` (23 audited theorems, `0 sorryAx`), we prove:
- Exact zero-cooldown windows: `u0 ∈ {±2}` has `hitCount = 0` for `0 ≤ d ≤ 9` (`zero_cooldown_pm2_and_outer`), first wraparound `1/1024` at `d = 10` (`wrap_d10_pm2`); `u0 ∈ {±3, ±4, ±6}` has `hitCount = 0` for `0 ≤ d ≤ 8` (`zero_cooldown_pm3/pm4/pm6`, `zero_cooldown_c4_outer` certifying `h_comb(C4_1) = 0`), first wraparound `1/512` at `d = 9`.
- Exact survival-conditioned upper bounds `hSoundPm4(m, d)` (`d = 0..38`), independently verified against exact `m`-state Markov chains (`max_markov_ratio ≤ 0.9995 < 1.0` across all 14 primes and all `u0 ∈ {±2, ±3, ±4, ±6}`).
- **Pointwise-over-`B` two-sided sandwich lower bounds (`exact_tail_lower_bound`, `cond_hazard_lower_bound_nat`, `certified_multi_prime_sandwich_lower_bounds`):** For *every* fixed target path `B` and every `d ∈ [15, 38]`, subtracting the two-hit bad sum bounds the true survival-conditioned hazard from *below* by `h_lo_FAR15(m)` (`90.1%–92.7%` of `hFAR15(m)` certified real!), proving that the phantom excess `Δ = hFAR15 - h_lo_FAR15` is only `7.3%–9.9%` of `hFAR15`.

### 2.2 Per-Prime Summary (`T_SandwichTwoON+C4_10+ADJ1`, `p_endpoint = 1.0`, Exact `1/32`-Bit 5D-CDF `PathLe`)

Dense primes `{2053, 2111, 2203, 2341, 2411, 2437}` are evaluated on a 31-point grid (`q = 4, 8, 10..32, 34, 36, 40, 48, 64, 80`); remaining primes use a 16-point conservative monotone step envelope (`q = 4, 8, 10..24 step 2, 28, 32, 36, 48, 64, 80`). Every prime is calibrated pointwise on `q = 1..32` using our exact deterministic `1/32`-bit 5D-CDF `PathLe` engine (`ratio = 1.0000–1.0001×`):

| `m` | `FTS_BUILD` | `1/hFAR15` | `Real%` (`h_lo/hFAR`) | `muLo_D` (b) | `muLo_U` (b) | `comb%` | `muHi_U` (b) | Exact `PL_mu` (b) | `PL/muLo_U` | Grid |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 2053 | 602,460 | 1,986.9 | 90.95% | 111.2295 | 110.7944 | 35.20% | 118.66 | 110.7943 | 1.0001 | Dense (31) |
| 2111 | 618,671 | 2,026.0 | 92.74% | 111.3336 | 110.8965 | 35.39% | 118.70 | 110.8964 | 1.0001 | Dense (31) |
| **2203** | **644,385** | **2,135.4** | **91.24%** | **111.5404** | **111.0946** | **36.21%** | **118.75** | **111.0946** | **1.0000** | **Dense (31)** |
| 2297 | 670,658 | 2,163.2 | 91.40% | 111.1586 | 110.5761 | 49.74% | 114.24 | 110.5760 | 1.0001 | Coarse (16) |
| 2341 | 682,956 | 2,272.4 | 90.15% | 111.8116 | 111.3588 | 36.87% | 118.92 | 111.3587 | 1.0001 | Dense (31) |
| 2389 | 696,372 | 2,316.0 | 91.88% | 111.4641 | 110.8613 | 51.88% | 114.39 | 110.8612 | 1.0000 | Coarse (16) |
| **2411** | **702,521** | **2,316.0** | **91.88%** | **111.8922** | **111.4340** | **37.38%** | **118.94** | **111.4339** | **1.0000** | **Dense (31)** |
| **2437** | **709,788** | **2,318.0** | **91.96%** | **111.8958** | **111.4374** | **37.41%** | **118.94** | **111.4373** | **1.0000** | **Dense (31)** |
| 2459 | 715,937 | 2,318.0 | 91.51% | 111.4665 | 110.8635 | 51.89% | 114.39 | 110.8634 | 1.0000 | Coarse (16) |
| 2477 | 720,968 | 2,318.0 | 90.85% | 111.4646 | 110.8620 | 51.85% | 114.39 | 110.8619 | 1.0001 | Coarse (16) |
| 2503 | 728,235 | 2,318.0 | 89.90% | 111.4620 | 110.8600 | 51.78% | 114.39 | 110.8599 | 1.0000 | Coarse (16) |
| 2531 | 736,061 | 2,460.5 | 90.11% | 111.6813 | 111.0491 | 55.00% | 114.41 | 111.0490 | 1.0000 | Coarse (16) |
| 2579 | 749,477 | 2,494.3 | 91.34% | 111.7332 | 111.0928 | 55.88% | 114.42 | 111.0927 | 1.0001 | Coarse (16) |
| 2621 | 761,216 | 2,494.3 | 91.34% | 111.7332 | 111.0928 | 55.88% | 114.42 | 111.0927 | 1.0001 | Coarse (16) |

*(Primes `m ≥ 2531` fail the signing budget for all `HMSG_T ≥ 100,000` because `FTS_BUILD ≥ 736,061` exceeds the remaining HT signing-MGF headroom.)*

### 2.3 Joint Pareto Frontiers (Gate A Screening + Gate B Full `PairLe_Unified` Proof Status)

Gate A evaluates `14 × 17 = 238` `(m, HMSG_T)` candidates, yielding **15 non-dominated overall** (`31` passing) and **7 non-dominated strict `2^25`** (`14` passing) points. Note the **wire/completeness feasibility gap** for `HMSG_T ∈ (116940, 146000)`: `T = 118,000` fails exact integer `2^25` completeness fuel (`381 b ≤ 384 b` under `(10/27)^hits`), while `2^26` requires `HMSG_T ≥ 146,000` to fit inside `21,984 b` with the 2-bit scan index.

#### Overall Pareto Frontier (Top Candidates)

| `m` | `HMSG_T` | Cap | Wire (b) | Sign Spare | Gate A `AddBill` (`fire_u`) | Gate A `UniBill` (diag) | Gate B Full `PairLe` `Bill(A)` | Proof Status |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **2203** | **154,000** | **`2^26`** | **21,983.922** | **`+1,715`** | `1.09066` (`0.1211`) | `0.97339` (`+2.66%`) | **`0.98650` (`+1.35%`)** | **`PROVED` (Gates A/B/D + Lean Gate C `≤ 987/1000`)** |
| 2203 | 152,000 | `2^26` | 21,983.940 | `+5,374` | `1.09276` (`0.1227`) | `0.97402` (`+2.60%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2203 | 148,000 | `2^26` | 21,983.979 | `+12,577` | `1.09717` (`0.1261`) | `0.97536` (`+2.46%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2111 | 160,000 | `2^26` | 21,983.867 | `+16,226` | `1.10338` (`0.1312`) | `0.97674` (`+2.33%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2053 | 168,000 | `2^26` | 21,983.796 | `+16,884` | `1.10584` (`0.1334`) | `0.97706` (`+2.29%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2053 | 164,000 | `2^26` | 21,983.831 | `+24,758` | `1.11021` (`0.1367`) | `0.97847` (`+2.15%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2111 | 154,000 | `2^26` | 21,983.922 | `+27,449` | `1.11026` (`0.1363`) | `0.97896` (`+2.10%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2053 | 160,000 | `2^26` | 21,983.867 | `+32,452` | `1.11483` (`0.1401`) | `0.98000` (`+2.00%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |

#### Strict `2^25`-Cap Pareto Frontier (Original `2^25` Digest Cap)

| `m` | `HMSG_T` | Cap | Wire (b) | Sign Spare | Gate A `AddBill` (`fire_u`) | Gate A `UniBill` (diag) | Gate B Full `PairLe` `Bill(A)` | Proof Status |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **2437** | **114,000** | **`2^25`** | **21,983.356** | **`+2,845`** | `1.10728` (`0.1326`) | `0.97971` (`+2.03%`) | **`0.99596` (`+0.40%`)** | **`PROVED` (Gates A/B/D)** |
| **2411** | **114,000** | **`2^25`** | **21,983.356** | **`+10,122`** | `1.10761` (`0.1328`) | `0.97982` (`+2.02%`) | **`0.99612` (`+0.39%`)** | **`PROVED` (Gates A/B/D)** |
| 2341 | 114,000 | `2^25` | 21,983.356 | `+29,708` | `1.11511` (`0.1383`) | `0.98227` (`+1.77%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2341 | 108,200 | `2^25` | 21,983.431 | `+38,359` | `1.12538` (`0.1458`) | `0.98591` (`+1.41%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2341 | 100,000 | `2^25` | 21,983.545 | `+50,223` | `1.14226` (`0.1577`) | `0.99232` (`+0.77%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2203 | 114,000 | `2^25` | 21,983.356 | `+68,292` | `1.14903` (`0.1637`) | `0.99383` (`+0.62%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |
| 2203 | 108,200 | `2^25` | 21,983.431 | `+76,942` | `1.16171` (`0.1724`) | `0.99921` (`+0.08%`) | — | `NUMERICALLY_SUPPORTED` (Gate A + Gate D) |

---

## 3. Gate B: Unified Disclosure Closure (`T_SandwichTwoON+C4_10+ADJ1`, `fire = 0`)

### 3.1 Exact Reduced-Instance Validation (`m ∈ {29, 37, 67}`)

Enumerating all `2^{D+1}` target paths exactly on reduced tapered rings (`m29_P3_R6`, `m37_P4_R10`, `m67_P4_R10`, `q = 1..4`) verified **12/12** domination checks for `C_rec(l, q)` under sound `p_endpoint = 1.0` and **12/12** domination checks for the unified closure upper envelope, while explicitly rejecting two understating approximations:
- **Direct-only `E[cov_D]`** understates total reconstructible coverage `E[cov_tot]` by up to **+25.6%** (`m = 37, q = 4`).
- **Naive independence `E[cov_tot]^2`** understates the true second moment `E[cov_tot^2]` by **`4×–58×`** (`0.0173×–0.2506×`), because shared-history off-diagonal route pairs contribute **`29%–58%`** of `E[cov_tot^2]` (`diag% = 42.3%–71.4%` for `q ≥ 2`):

| Reduced Ring | `q` | `comb%` (`U/D - 1`) | `C_rec` (`p=1.0`) | `E[covU^2]` | `diag%` | `E[U]^2 / E[U^2]` (REJECTED) | Unified UB Dom |
|---|---:|---:|---|---:|---:|---:|---|
| `m29_P3_R6` | 2 / 3 / 4 | `0.0% / 0.5% / 10.0%` | `PASS` (3/3) | `1.34e-11 .. 9.62e-09` | `53.5% / 48.9% / 44.0%` | `0.0997x / 0.1700x / 0.2506x` | `PASS` (4/4) |
| `m37_P4_R10` | 2 / 3 / 4 | `0.0% / 11.3% / 25.6%` | `PASS` (3/3) | `1.22e-18 .. 1.04e-14` | `44.0% / 68.8% / 42.3%` | `0.0802x / 0.0476x / 0.1493x` | `PASS` (4/4) |
| `m67_P4_R10` | 2 / 3 / 4 | `0.0% / 0.0% / 2.2%` | `PASS` (3/3) | `1.22e-17 .. 2.23e-15` | `58.1% / 53.5% / 71.4%` | `0.0173x / 0.0969x / 0.0532x` | `PASS` (4/4) |

### 3.2 Full-Width 13-State Non-Recycling Operator + Exact `1/32`-Bit 5D-CDF `PathLe` + Shared-History `PairLe_Unified`

Our unified operator `T_SandwichTwoON+C4_10+ADJ1` tracks 13 donor classes (`ON_0, FAR, S1_0, ON_W, S1_W, W1, W2, C4_1, C4_2, MAX, ON_P, ADJ1, C4_1W`) using lossless `(w, msk)` equivalence compression (`D = 38,080 → 10,536`, verified bit-exact, `3.61×` speedup). Three upgrades recovered `+0.40 b .. +1.05 b` over the initial 13-state prototype without adding a single new Lean state:
1. **Kernel-proved `h_comb(C4_1) = 0`** (`CooldownGeometry.PrimeRing.zero_cooldown_c4_outer`).
2. **Non-recycling Tier 1/2 cooling caps (`PURE_W2_CAP = 5`, `T2_cool` up to `sum ≤ 7`, `NC_NS_CAP = 8`, `adj_sw_cap = 6`)**, eliminating the `S1_W ↔ W1 ↔ W2` recycling loop and 93% leak into Tier-3 `MAX`.
3. **Exact deterministic `1/32`-bit 5D-CDF `PathLe` engine** (`BLK_BINS = 343`, `NB = 3494`, zero right-tail truncation, sound `floor` binning verified within `+0.022 b .. +0.066 b` of exact 2-state algebraic IE at `q = 4, 10, 18`), coupled to our **4-state cooldown shared-history `PairLe_Unified` DP** (`PT, PC1, PC2, PA` with disjoint-sibling `u = 4` merge and exact Block-9 `H_la_pair` multinomial donor split + private terminal node `v_49(r1) ≠ v_49(r2)`).

### 3.3 Head-to-Head Comparison vs. Repaired `T_6_dONF + Standalone Additive Firewall` (`p_endpoint = 1.0`)

| Candidate | Operator | Max States | Peak RSS | Wall Time | `muLo_D` / `muLo_U` (b) | `pair/diag` | `fire_u` | `Bill(A)` | Headroom |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`m=2203, T=154000`** | **`T_SandwichTwoON+C4_10+ADJ1` (Unified)** | **1,237** | **4,741 MiB** | **310s op + 88s pl** | **111.5404 / 111.0946** | **1.269×** | **0.000** | **`0.98650`** | **`+1.35%`** |
| `m=2203, T=154000` | Repaired `T_6_dONF` + Additive | 141 | 699 MiB | 60.2s | 108.6363 / — | — | `17.371` | `FAIL` | `FAIL` |
| **`m=2437, T=114000`** | **`T_SandwichTwoON+C4_10+ADJ1` (Unified)** | **1,237** | **4,742 MiB** | **306s op + 88s pl** | **111.8958 / 111.4374** | **1.361×** | **0.000** | **`0.99596`** | **`+0.40%`** |
| `m=2437, T=114000` | Repaired `T_6_dONF` + Additive | 141 | 698 MiB | 60.4s | 108.6713 / — | — | `18.567` | `FAIL` | `FAIL` |
| **`m=2411, T=114000`** | **`T_SandwichTwoON+C4_10+ADJ1` (Unified)** | **1,237** | **4,708 MiB** | **305s op + 90s pl** | **111.8922 / 111.4340** | **1.361×** | **0.000** | **`0.99612`** | **`+0.39%`** |
| `m=2411, T=114000` | Repaired `T_6_dONF` + Additive | 141 | 698 MiB | 60.0s | 108.6713 / — | — | `18.947` | `FAIL` | `FAIL` |
| `m=2411, T=108200` | `T_SandwichTwoON+C4_10+ADJ1` (Unified) | 1,237 | 4,708 MiB | 305s op + 90s pl | 111.8922 / 111.4340 | 1.390× | 0.000 | `1.00122` | `-0.12%` |
| `m=2053, T=108200` | `T_SandwichTwoON+C4_10+ADJ1` (Unified) | 1,237 | 4,709 MiB | 309s op + 89s pl | 111.2295 / 110.7944 | 1.820× | 0.000 | `1.06976` | `-6.98%` |

Even replacing `T_6_dONF` with our upgraded `T_SandwichTwoON+C4_10+ADJ1` while retaining a standalone additive firewall still fails across every feasible point (`AddBill = 1.09066` at `m = 2203, T = 154,000` and `1.10728` at `m = 2437, T = 114,000`). Unified closure (`fire = 0`) recovers `~10.4%–11.1%` of aggregate bill margin at the cost of `8.8×` more states (`1,237` vs `141`) and `6.8×` more peak RSS (`4.74 GiB` vs `0.70 GiB`).

---

## 4. Gate C: Formal Security Closure (Lean 4 Modules & Open Obligations)

All four standalone Lean 4 modules in `research/shrincs-frameup-04/` compile with **`lean.exe` exit code 0**, **0 warnings**, **0 `sorryAx`**, and **strictly contest-permitted axioms** (`[propext, Classical.choice, Quot.sound]`):

| Lean 4 Module | Audited Theorems | Axioms Used | What Is Kernel-Verified |
|---|---:|---|---|
| `CooldownGeometry.lean` | 23 | `[propext, Classical.choice, Quot.sound]` | `X_halving`, `relU_step`, `rejoin_only_via_pJoin`, `exact_tail_bound`, `exact_tail_lower_bound`, `zero_cooldown_pm2_and_outer`, `zero_cooldown_pm3/pm4/pm6`, `zero_cooldown_c4_outer`, `wrap_d9/d10`, `cond_hazard_bound_nat`, `cond_hazard_lower_bound_nat`, 8-prime `certified_multi_prime_hazards` & `certified_multi_prime_sandwich_lower_bounds`. |
| `RenewalTransfer.lean` | 16 | `[propext, Classical.choice, Quot.sound]` | 13-state `T_SandwichTwoON+C4_10+ADJ1` `DomRel`/`DomLe`, `step_hazard_domination`, `sandwich_coupling_valid`, `c4_in_phantom_safe_dom`, `block_no_hit_preserves_dom`, `combiner_4branch_domination`, `layer10_sandwich_split`, `tier_projection_monotone`, `evalChain_le_of_potentials`, `weighted_sum_le`, concrete `m = 2203` `champ_q10_unified_replay_certified`, `champ_poisson_weights_certified`, and `champ_poisson_unified_sums_certified` (`2^180`-scaled, `q ≤ 32` + `q ≥ 33` tail). |
| `FirewallAndComposition.lean` | 24 | `[propext, Classical.choice, Quot.sound]` | Graph combination geometry (`single_sig_no_combination`, `deepest_combination_dist_2X`, `depth2_bridge_needs_three_sigs`, `cone_disjointness_10_layers`), `CrecQ_bounds`, `CrecQ_le_of_upper_chain`, `ev_max_waterfill_unified` (`B-FRAC`), `twoTier_and_twoRegime_bill_le`, canonical header injectivity & domain separation (`packHeader_injective`, `packHeader4_injective`, `domain_disjoint_legacy4`), concrete `champ_crec_bounds_concrete` (`p_endpoint = 1`), and `champ_unified_bill_lt_target` + `champ_twoRegime_suf_cma_certified` certifying **`bill_rateA, bill_rateB ≤ 987/1000 < 1`** (`fire = 0`, full shared-history `PairLe_Unified`) for `(m = 2203, HMSG_T = 154,000)`. |
| `BudgetRecert.lean` | 18 | `[propext, Quot.sound]` | Exact `fts_build_exact`, `wire_2748_certified` (`2,747 B` impossible), `verify_2254`, `keygen_ok_cheb4` (`394,394 ≤ 395,263`), `ws_ok`, `Sr_ok`, `affine_ok`, `level_ok`, `moment_ok` (`65,205.18 ≤ 65,536`), and `completeness_fuel_certified` (`584 b > 384 b`, `2^-328` all-msg fail) for primary champion `(m = 2203, HMSG_T = 154,000)`. |

### Explicit Remaining Assumptions & Open Obligations (Why Gate C Is `PARTIAL_PROVED_OPEN_VCVIO`)

1. **Concrete `VCVio` Tapered Ring Verifier & Codec:** Instantiate the Tapered Ring verifier and canonical 2,748-byte wire codec inside the contest's `VCVio` framework (replacing S2795's BGS verifier in `submission/`).
2. **`ProbComp` / `OracleComp` SUF-CMA Bridge:** Connect the four standalone kernel-verified Lean 4 modules directly to `VCVio`'s concrete adaptive SUF-CMA experiment (accounting for honest signing queries, adaptive histories, and canonical alternative encodings inside the `VCVio` monad).
3. **Full `q = 1..80` Replay & Measure-Level `PathLe`/`PairLe` Formalization:** Extend kernel-verified multi-donor replay from `q = 10` (`DomLe`-quotient certified in `RenewalTransfer.lean`) to all `q = 1..80`, and formalize the exact `1/32`-bit 5D-CDF `PathLe` + Block-9 `H_la_pair` shared-history `PairLe_Unified` DP inside Lean 4.
4. **RV64IM Implementation & Machine Proofs:** Strictly held (`HOLD_NO_RV64IM`) until Obligations 1–3 close.

---

## 5. Gate D: Complete Resource Recertification

Integrating FRAMEUP-03's kernel-verified fourth-moment (`cheb4`) HT matching tables (`N = [512, 992, 512, 412]`, `L = [20, 22, 21, 22]`, `w = [66, 43, 54, 43]`, `V = [512, 397, 441, 397]`, `XK_cheb4 = 12,368`), Gate D recertifies the primary champion and 21 Pareto/control candidates via exact rational arithmetic (`BudgetRecert.lean` + `gate_d_receipt.json`):

| Metric | Contest Limit | Primary (`2203, 154000`, `2^26`) | Strict `2^25` (`2437, 114000`) | Strict `2^25` (`2411, 114000`) | Status |
|---|---:|---:|---:|---:|---|
| Signature wire size | `≤ 21,984 b` (`2,748 B`) | `21,983.922 b` (`2,747 B` imposs.) | `21,983.356 b` | `21,983.356 b` | **PASS** |
| All-route verify calls | `≤ 2,254` | `2,254` | `2,254` | `2,254` | **PASS** |
| Keygen compressions | `≤ 395,263` | `394,394` (`+869` spare) | `394,394` (`+869`) | `394,394` (`+869`) | **PASS** |
| `FTS_BUILD` compressions | — | `644,385` | `709,788` | `702,521` | **PASS** |
| Signing MGF (`cheb4`) | `≤ 65,536` (`3,744,996` eq) | `65,205.18` (`+1,715` spare) | `64,987.3` (`+2,845`) | `63,604.6` (`+10,122`) | **PASS** |
| Completeness fuel (`(10/27)^hits`) | `> 384 b` (`fail < 2^-128`) | `584 b` (`≥ 408` hits, `2^-328`) | `394 b` (`≥ 275` hits, `2^-138`) | `394 b` (`≥ 275` hits, `2^-138`) | **PASS** |
| Universal finite termination | Bounded for all inputs | `≤ 2^26` digest + bounded HT | `≤ 2^25` digest + bounded HT | `≤ 2^25` digest + bounded HT | **PASS** |
| Canonical encoding | Injective | `packHeader4_injective` | `packHeader_injective` | `packHeader_injective` | **PASS** |

---

## 6. Gate E: Exploratory Adaptive-Width Graph (Strictly Separate Negative Result)

Separately from the primary uniform-width candidate, Gate E evaluated nonuniform layer widths `m_t` at matched FTS construction cost (`FTS_BUILD ≈ 702,521`, identical wire length `2,748 B`, identical verify ceiling `2,254`) using exact deterministic routing and both full-width (`m = 2411` control) and exact reduced-ring (`m = 37` control, full recursive disclosure closure) benchmarks:

### Full-Width Matched-Cost Comparison (vs. Uniform `m = 2411`, `q = 12`)

| Profile | Build Cost (`Δ`) | `indeg ≥ 3` Hotspots | `L2` Avg (b) | Worst-Case Max (b) | `Δ Max` vs Uniform |
|---|---:|---:|---:|---:|---:|
| **`1_uniform_2411_control`** | `702,521` (`0`) | **`0`** (`max = 2`) | `113.9189` | **`113.8703`** | **`0.0000 b`** |
| `4_monotone_expand_2111_2477` | `705,596` (`+3,075`) | `0` (`max = 2`) | `113.9222` | `113.8482` | `-0.0221 b` |
| `3_monotone_expand_2053_2503` | `703,035` (`+514`) | `0` (`max = 2`) | `113.8823` | `113.8161` | `-0.0542 b` |
| `2_taper_bottom_L49_2053` | `703,008` (`+487`) | `756` (`max = 3`) | `113.9451` | `113.7684` | `-0.1019 b` |
| `5_front_loaded_2621_to_2203` | `699,979` (`-2,542`) | `836` (`max = 3`) | `113.8840` | `113.5978` | `-0.2725 b` |

### Reduced-Width Exact Closure Comparison (vs. Uniform `m = 37`, `q = 5`)

| Profile | Build Cost (`Δ`) | `indeg ≥ 3` | `q = 5` `covU` (b) | `Δ` vs Uniform | Note |
|---|---:|---:|---:|---:|---|
| **`1_uniform_control`** | `2,344` (`0`) | `0` | **`21.8743`** | **`0.0000 b`** | Best cost-matched profile |
| `5_monotone_expand_2stage` | `2,342` (`-2`) | `16` | `21.7720` | `-0.1023 b` | Dominated by uniform |
| `2_taper_bottom_only` | `2,349` (`+5`) | `24` | `21.6956` | `-0.1787 b` | Dominated by uniform |
| `4_back_loaded_expand` | `2,294` (`-50`) | `40` | `21.5296` | `-0.3447 b` | Dominated by uniform |
| `3_front_loaded_contract` | `2,384` (`+40`) | `32` | `21.4399` | `-0.4344 b` | Dominated by uniform |
| `6_monotone_expand_fromP` | `2,431` (`+87`) | `0` | `22.0529` | `+0.1786 b` | **Infeasible**: `+3.7%` cost & shrinks Layer 10 to `25 < 37` (full-width requires `M > 2048`) |

**Conclusion:** Uniform prime width strictly dominates all cost-matched nonuniform width profiles in worst-case reconstructible coverage; contracting transitions create `indeg ≥ 3` collision hotspots (`756–836` nodes at full width) that elevate combination exposure and destroy modular cooldown symmetry.

---

## 7. Preserved Counterexamples & Negative Results

1. **Shared-chain `p_rev = 0.526` understatement caught via reduced rings:** Using `p_rev = 0.526` and `p_jc = 0.013` understated `C_rec` by `3.5×` on `m = 29, 37`; rejected and replaced globally with sound `p_endpoint = 1.0` (`0.75` non-join, `0.25` join).
2. **Standalone additive firewall fails globally under `p_endpoint = 1.0`:** Both repaired `T_6_dONF + additive` (`fire_u = 17.4–28.7`) and `T_SandwichTwoON + additive` (`AddBill = 1.091–1.108`) fail `< 1.0` across all feasible `(m, HMSG_T)`.
3. **Monte Carlo `PathLe` noise & `q = 20..32` understatement caught:** Old MC `PathLe` (`N_lo = 60–108`) swung `±50%` across `q` and understated `q = 20..32` by `0.10×–0.74×`; replaced with exact deterministic `1/32`-bit 5D-CDF max-convolution (`1.0000×–1.0001×` pointwise verified `q = 1..32`).
4. **Shared-history `PairLe_Unified` is `1.27×–1.82×` the diagonal term (not S2795's `0.005×`):** On tapered rings, route pairs diverging in Block 9 carry strong correlated depth coverage (matching reduced rings' `diag% = 42%–71%`); naive `E[cov_tot]^2` understates `E[cov_tot^2]` by `4×–58×` and was rejected.
5. **Unrepaired `T_9/T_10_CleanUnified` without two-sided sandwich falls short (`UniBill = 1.0154`):** Folding `W1/W2` into `S1_0(h = 0)` is illegal under `DomLe`, and prototype `T_SandwichF` (`S1_F = hFAR`) lost `-0.85 b` to `-1.6 b` via Tier-3 overflow and was rejected.
6. **Recycling Tier 1/2 caps (`PURE_W2_CAP = 2, NC_NS_CAP = 4`) lost `0.40 b .. 1.05 b`:** Trapped cooled donors in `S1_W ↔ W1 ↔ W2` and leaked `93%` of `(noW=1, nsW=4, nc1=1)` into `MAX`; lifting caps without new Lean states closed both `2^26` (`+1.35%`) and strict `2^25` (`+0.40% / +0.39%`).
7. **FRAMEUP-03 `gate_b_ablation.py:56` terminal-chain bug:** Omitting `ON_F` on Block 9 overstated FRAMEUP-03 `Mt200` by `+0.5233 b` (`113.6528 b` vs `113.1295 b` true).
8. **Exact integer completeness cutoff (`HMSG_T = 118,000`):** Exact `(10/27)^hits` certification caught `T = 118,000` at `381 b ≤ 384 b`, creating a hard wire/fuel infeasibility gap on `(116940, 146000)`.
9. **Gate E nonuniform ring widths:** Dominated by uniform prime width across all cost-matched profiles (`-0.022 b` to `-0.434 b`).

---

## 8. Deliverables & Independent Verification

All artifacts reside strictly under `research/shrincs-frameup-04/` (with `submission/` untouched):
- **Lean 4 Modules:** `CooldownGeometry.lean`, `RenewalTransfer.lean`, `FirewallAndComposition.lean`, `BudgetRecert.lean`
- **Authoritative Receipts:** `candidate_receipt.json`, `gate_a_pareto_receipt.json`, `gate_b_unified_receipt.json`, `gate_c_witness_receipt.json`, `gate_d_receipt.json`, `gate_e_adaptive_width_receipt.json`
- **Reproducible Scripts:** `gate_a_pareto_sweep.py`, `gate_b_unified_closure.py`, `gate_c_emit_certs.py`, `gate_d_recert.py`, `gate_e_adaptive_width.py`, `build_candidate_receipt.py`, `verify_all.py`

To independently reproduce the full Lean 4 kernel verification, axiom audit, SHA-256 manifest verification, exact Markov geometry replay, Gate B domination checks, Gate D exact rational replay, submission-preservation check, and secret/path hygiene scan:

```bash
python -u research/shrincs-frameup-04/verify_all.py
```
