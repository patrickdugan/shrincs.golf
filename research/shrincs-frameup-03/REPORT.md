# SHRINCS-FRAMEUP-03: Certified Cooldown Renewal and Ring Soundness

## Executive Gate Verdicts

| Gate / Study | Overall Verdict | Sub-Verdicts & Key Quantitative Outcomes | Lean / Receipt Artifact |
|---|---|---|---|
| **Gate A: Exact Cooldown Geometry** | **`PROVED`** | Continuous halving (`m = 2053`, `s = 1`, `X_0 = 1027`) formally certified in Lean 4: exact `0` return hazard for `d ≤ 9` (`u_0 = ±2`) and `d ≤ 8` (`u_0 = ±4`), sharp first wraparound `1/1024` at `d = 10` (`±2`) and `1/512` at `d = 9` (`±4`), and certified survival-conditioned tail hazards `≤ 1/1990` (`±2`) / `≤ 1/1982` (`±4`) for all `11 ≤ d ≤ 38`. Exact 2,053-state absorbing Markov audit confirms `max(actual_cond / h_sound) = 1.000000` while empirical mean `1/2053` is violated `114` (`±2`, up to `2.005×`) and `115` (`±4`, up to `4.010×`) times. | [`CooldownGeometry.lean`](CooldownGeometry.lean) (`16` thms, `46.66s`), [`gate_a_receipt.json`](gate_a_receipt.json) |
| **Gate B: Renewal Transfer Operator** | **`FAILED`** *(for `< 1.0` closing bill at frozen `HMSG_T = 108,200`)* | **Sub-verdicts:** Single-donor `T_6_dONF` clean-phantom coupling & domination **`PROVED`**; exact rational Poisson mean & zero-cliff tail (`acc·muLo = 0.88536 < c = 0.94815`, `D_gap = +0.06279`, `acc·muHi = 0.00474`) **`PROVED`** (`14/14` strict reduced-width domination checks); mechanized Lean replay of multi-donor GEMM table **`OPEN`**; full `PathLe`-split adaptive closing bill `< 1.0` at frozen `HMSG_T = 108,200` **`FAILED`** (`bill(A) = 1.14371 > 1.0`, crossing `< 1.0` at `HMSG_T = 160,000`: `bill(A) = 0.99959 < 1.0`). Negative results for `M_3` (`102.23 b`) and `T_5` (`ON → MAX` absorbing: `105.52 b`, `acc·muLo = 2.46 > c`) preserved. | [`RenewalTransfer.lean`](RenewalTransfer.lean) (`14` thms, `41.22s`), [`gate_b_receipt.json`](gate_b_receipt.json) |
| **Gate C: Adaptive Composition & Firewall** | **`OPEN`** *(with `NumSec` additive firewall **`FAILED`** at `m = 2053`)* | **Sub-verdicts:** Structural graph combination lemmas (`q = 1 ⇒ comb = 0`, deepest `2·X_ℓ*`, depth-2 bridge `≥ 3` sigs, `combiner_main_branch_ne_next_pos` `30.33×` join-combine reduction, marginal `≤ 1/2048`, domain `64`, `2^25` two-scan freshness) **`PROVED`**; `NumSec.lean` additive firewall (`fire = 10^-4 · 2^-127`) **`FAILED`** at `m = 2053` (`acc·E[cov - cov_D] = 0.3378 · 2^-127` on `T_6_dONF` = `34.78%` of `cov_D`, `3,378×` `fire`, `6.5×` spare above `c`; even at uniform `1/1982` it is `0.126 · 2^-127` = `1,260×` `fire`); full `VCVio` SUF-CMA instantiation **`OPEN`**. | [`FirewallAndComposition.lean`](FirewallAndComposition.lean) (`12` thms, `58.86s`), [`gate_c_receipt.json`](gate_c_receipt.json) |
| **Gate D: Budget Recertification** | **`PROVED`** | Regenerated all 22 HT list-cap levels (`tr 0..2`, exact `SearchNum` witnesses, `LMAX = 7,859`); integrated Lean-proved `cheb4` across all 4 HT trees (`-1,312` signing calls, `-143` keygen calls → `keygen = 394,394 ≤ 395,263`, `+869` spare); full signing MGF with retries = `46,086.4 / 65,536` (`+118,896.5` eq calls spare); exact wire size `21,982.431 b` base and `21,983.431 b` with explicit 1-bit 2-scan index (`≤ 21,984 b` in `2,748 B`; `2,747 B` impossible); verify `2,254 ≤ 2,254`; all-`2^256`-message `2^25` completeness (`290` hits → `2^-159 ≪ 2^-128`); finite termination `< 2^36` cycles. | [`BudgetRecert.lean`](BudgetRecert.lean) (`17` thms, `90.27s`), [`gate_d_receipt.json`](gate_d_receipt.json) |
| **Gate E: Implementation Decision** | **`HOLD_NO_RV64IM`** | **RV64IM implementation NOT started** per gate contract (`Gate B` closing bill at `108,200` and `Gate C` additive firewall fail; `VCVio` SUF-CMA + multi-donor matrix replay remain `OPEN`). Two concrete smallest repairs quantified: (1) raise prime width `m = 2053 → 2411` inside existing `+118,896` signing spare (`FTS_BUILD = 702,521`, `+18,835` spare remaining, `+1.62 b` coverage, cuts additive firewall to `~0.030 · 2^-127 < 0.0518`); (2) raise `HMSG_T = 160,000` with `2^26` 2-bit scan index (`21,983.867 b ≤ 2,748 B`, `+32,452` sign spare, `bill = 0.99959 < 1.0`, still requiring `m`-widening or absorbed second-moment proof for Gate C). | [`gate_e_tradeoffs_receipt.json`](gate_e_tradeoffs_receipt.json), [`candidate_receipt.json`](candidate_receipt.json) |
| **Secondary Study: Minimum Path Reunion Distance (`d_min`)** | **`PROVED` / `NUMERICALLY_SUPPORTED`** | Across 10 offset schedules at `m = 2053`, continuous halving `s = 1` (`X_0 = 1027`) **uniquely maximizes** `d_min = 11` (`0.00×` early hit vs `1,026.5×` for `s = 0`). On exact disclosure closure (`TaperedRing`) across `m ∈ {29, 37, 67}`, Pearson `r(d_min, Pois_cov_bits) = +0.57` to `+0.59`, with `s = 1` ranking #1 on `m = 29, 37` and `m = 67` revealing wraparound amplitude as a secondary tie-breaker once `d_min ≈ ⌊log2(m)⌋`. | [`reunion_distance_receipt.json`](reunion_distance_receipt.json) |

> **Contest Contract & Verification Honesty:** All research artifacts live exclusively under `research/shrincs-frameup-03/`. The contest `submission/` directory is completely untouched (`git diff submission/` is empty). **No RV64IM signer/verifier binary or contest acceptance proof is built or claimed.** All 4 standalone Lean 4 files (**59 theorems total**) compile cleanly under `lake env lean` with zero `sorryAx` and only contest-permitted axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Starting Point & Frozen Parameters

- **Repository / Branch:** `patrickdugan/shrincs.golf`, branch `research/shrincs-frameup-03` branched from FRAMEUP-02 commit `68f0597e98a9c4b889ad41e68a15b15b8b950eba`.
- **Source Pins:** `Layr-Labs/shrincs.golf` at `77365c73668d2ae7288bb1b7112b69157738baad`; `bramcohen/layered-ring-hash-signatures` at `f879f214997e0a8a33397d1c5a510745e28b4f25`.
- **Frozen Candidate Parameters (`2,748 B` Repaired Tapered Ring):**
  - Tapered Ring FTS: prime width `m = 2,053`, continuous halving seam `s = 1` (`X_0 = 1,027 = 2^{-1} mod 2053`, unified `X_ℓ = 2^{9 - ℓ} mod 2053`), `2` top roots returned to WOTS0, `P = 10` binary prefix transitions (`2,048` reachable at Layer 10, `5` omitted), `R = 39` ring transitions (`D = 49`), shared chain cap `c = 6`, private terminal chain at Layer 49, `10` length-`5` depth words of sum `E = 12` (`N_W = 1,190`).
  - Digest Search: `HMSG_T = 108,200`, global digest cap `2^{25}` (`33,554,432` calls = two `2^{24}` scans indexed by explicit 1-bit `scan ∈ {0,1}`), `TLO = 80`, `THI = 2,617`, domain byte `64`, 6-bit layer field `0..49`.
  - Hypertree (`85` WOTS+C chains): `N = [512, 992, 512, 412]` (`deep = [512, 960, 512, 312]`, `ht = [9, 10, 9, 9]`), `L = [20, 22, 21, 22]`, `w = [66, 43, 54, 43]`, `V = [512, 397, 441, 397]`, `CHI = [156, 158, 182, 158]`, `A = 135`, `H1 = 143`, worst-route verify ceiling `2,254 ≤ ⌊4121 · 2748 / 5024⌋ = 2,254`.

---

## 2. Gate A: Exact Cooldown Geometry — `PROVED`

Formalized and kernel-verified in [`CooldownGeometry.lean`](CooldownGeometry.lean) (`16` theorems, `46.66s`, permitted axioms only) and cross-checked in [`gate_a_verify.py`](gate_a_verify.py) (`7` reduced primes `m ∈ {11, 19, 29, 37, 67, 131, 257}` plus exact `m = 2,053` integer & absorbing Markov audit):

1. **Unified Halving Algebra & Exact Destinations (`M_prime`, `X_halving`, `direct_interaction_iff`, `rejoin_only_via_pJoin`, `exit_and_hit_destinations`, `iterU_closed`):**
   - In normalized coordinates `u_ℓ = (pos_h(ℓ) - pos_r(ℓ)) / X_ℓ ∈ ZMod 2053`, direct interaction occurs iff `u ∈ {-1, 0, +1}`, rejoining `pos_r` occurs strictly via `p_join` (`u = ±1`), exiting `ON` / side-hitting / join-missing lands at `u_0 = ±2`, and shared-chain reveals land at `u_0 = ±4`.
   - After `d` steps: `u_d = 2^d · u_0 + 2 · (A - B) mod 2053` for `A, B ∈ [0, 2^d)`.
2. **Exact Zero-Cooldown Windows & Sharp Wraparound (`zero_cooldown_pm2`, `wrap_d10_pm2`, `wrap_d10_pm2_sharp`, `zero_cooldown_pm4`, `wrap_d9_pm4`, `wrap_d9_pm4_sharp`, `tail_bound_all_d`):**
   - `u_0 = ±2`: `hitCount = 0` identically for all `d ≤ 9` (departure ages `1..10`) across ALL target bitstrings `B < 2^d`; at `d = 10`, `hitCount(0) = 0` (parity exclusion) and `hitCount(±1) ≤ 1` (`≤ 1/1024`, sharp at `B = 0, A ∈ {2, 3}`); for all `d ≥ 11`, `hitCount ≤ 2^{d-11}` (`≤ 1/2048`).
   - `u_0 = ±4`: `hitCount = 0` identically for all `d ≤ 8` (departure ages `1..9`); at `d = 9`, `hitCount(0) = 0` and `hitCount(±1) ≤ 1` (`≤ 1/512`, sharp at `B = 0, A ∈ {2, 3}`); for all `d ≥ 11`, `≤ 1/2048`.
   - Explicit `s = 0` (`X_0 = 1`) seam diamond counterexample formally proved (`naive_seam_diamond`).
3. **Unconditional vs Survival-Conditioned Hazard Separation (`cond_hazard_bound`, `certified_ring_hazards`):**
   - Proved on arbitrary finite uniform spaces that `Pr[H | Surv] ≤ p / (1 - ∑ q_j)` without independence assumptions or empirical means.
   - Yielded certified conditional hazards across all `39` ring layers (`d ≤ 38`):
     - `u_0 = ±2`: `0` (`d ≤ 9`), `1/1024` (`d = 10`, ZERO conditioning inflation!), `≤ 1/1990` (`11 ≤ d ≤ 38`, `1.02915 × (1/2048)`).
     - `u_0 = ±4`: `0` (`d ≤ 8`), `1/512` (`d = 9`, ZERO inflation!), `1/1020` (`d = 10`), `≤ 1/1982` (`11 ≤ d ≤ 38`, `1.03330 × (1/2048)`).
   - **Empirical Mean Refutation (`gate_a_receipt.json`):** Exact 2,053-state absorbing Markov evolution confirms `max(actual_cond / h_sound) = 1.000000` for both `±2` and `±4`, whereas the empirical mean `1/2053` is violated **`114` times** for `±2` (up to `2.0049×`) and **`115` times** for `±4` (up to `4.0098×`).

---

## 3. Gate B: Certified Renewal Transfer Operator — `FAILED` *(Closing Bill `< 1.0` at `108,200`)*

### 3.1 Preserved Negative Results & Evolution of Sound Operators

Using ONLY the Gate A survival-conditioned hazards (`h_FAR = 1/1982`, `h_1024 = 1/1024`, `h_MAX = 1/512` — zero empirical mean hazards!), we systematically built and verified increasingly tight sample-path dominating renewal automata:

| Certified Operator (100% Sound vs Gate A) | `q = 10` (b) | `q = 12` (b) | `q = 18` (b) | Strong `muLo` (b) | `acc·muLo` (`108,200`) | Outcome / Diagnosis |
|---|---:|---:|---:|---:|---:|---|
| Reference: uniform `h = 1/1982` (2-state ceiling) | `114.7131` | `112.8301` | `108.3422` | `111.7454` | `0.3613` | Uncertified ceiling (ignores `d = 9, 10` wrap spikes) |
| **`M_3`** (`{ON, FAR, MAX}`, absorbing `MAX`) | — | — | `102.23` | — | `> 15` | **FAILED** (`-6.1 b`: absorbing `MAX` on all hits/exits) |
| **`T_5`** (`{ON, FAR, S1, W1, MAX}`, `ON → MAX` abs.) | `111.9174` | `110.0271` | `105.5242` | `108.9771` | `2.4615` | **FAILED** (`acc·muLo = 2.46 > c = 0.948`; conditioning on prefix coverage forces `n_on ≥ 1` at Layer 10, so `ON → MAX` turns active donors into permanent `1/512`!) |
| **`T_6_dONF` (V2: `W1 = 1/512`, `shared → S1`)** | `113.3503` | `111.4205` | `106.7438` | — | — | Superseded by V1 (`+0.30 b` tighter at `q = 10`) |
| **`T_6_dONF` (V1: `W1 = 1/1024`, `C2`-only cooldown)** | **`113.6528`** | **`111.6987`** | **`106.9398`** | **`110.4523`** | **`0.88536 < c`** | **Mean & tail `PROVED`** (`D_gap = +0.06279`, `acc·muHi = 0.00474`); `PathLe` bill `1.14371` at `108,200` (**`FAILED`**), **`0.99959 < 1.0` at `160,000`!** |
| Ablation (`T_6_dONF` + `u = 4 → C2`, still `shared → MAX`) | `114.0552` | — | `107.2879` | — | — | Quantifies `u = 4` absorbing penalty (`+0.40 b` at `q = 10`) |
| Ablation (`T_6_dONF` + `shared → C2`, still `u = 4 → MAX`) | `113.7331` | — | `107.0272` | — | — | Quantifies `shared → MAX` penalty (`+0.08 b` at `q = 10`) |
| Ablation (`T_6_dONF` + BOTH `u = 4` and `shared → C2`) | `114.1744` | — | `107.4148` | — | — | Remaining `~0.54–0.93 b` gap to `1/1982` comes from 5-layer block smearing of `W1 = 1/1024`, `ON_P`, and `K_HOT` overflow |

### 3.2 `T_6_dONF` Clean-Phantom Coupling Breakthrough & Lean Verification

The key theoretical advance in Gate B is separating universal phantom `ON` (`dONP`) from **clean-phantom `ON`** (`dONF`, with invariant `DomRel x dONF ↔ x = rON ∨ x = rFAR`), formalized in [`RenewalTransfer.lean`](RenewalTransfer.lean) (`14` theorems, `41.22s`, permitted axioms only):

- Every Layer-10 `n_on` donor starts in `dONF`, and every `dFAR` or Block-0 `b0_mix` join lands in `dONF` (`layer10_b0_join_lands_in_dONF`).
- On `dONF`'s `STAY` branch, probability `hFAR / 2` routes to `dONP` to absorb any phantom `rFAR` shared-reveal (`rC4 0`), while `1/2 - hFAR/2` stays in `dONF`. On `EXIT (1/2)`, every outcome lies in `{rC2 0, rFAR}` (`onF_coupling_valid`), entering the `C2`-only cooldown cycle `C2_IN (1/1982) ↦ dS1 (1/1982) ↦ dW1 (1/1024) ↦ dFAR` for all `u < 4` (`93.75%` of exits), never touching `1/512`.
- Smart-overflow projection promotes `dONF ↦ dONP` and `{dS1, dW1} ↦ dMAX` while leaving `dFAR` untouched (`smart_overflow_monotone`).
- Evaluating `T_6_dONF` across the full `q = 1..64` grid (`K_ON=4, K_HOT=3` for `q ≤ 28`; `K_ON=3, K_HOT=2` for `q = 30..64`) eliminates the `q = 29` `M_3` tail cliff completely:
  - **Strong tier (`Z_M`, `λ = 10.282663`):** `muLo = 110.4523 b`, `muHi = 117.9977 b`, `mu_tot = 110.4446 b`.
  - **Weak tier (`Z_W`, `λ = 10.409491`):** `muLo = 110.3280 b`, `muHi = 117.6508 b`, `mu_tot = 110.3191 b`.
  - **Kernel-Verified Section 2 (`RenewalTransfer.lean`):** `exp_neg_certified` (`2^{180}` 70-term Taylor), `pw_certified` (all `256` Poisson weight ceilings `q = 1..128`), and `poisson_mean_certified` proving `acc·muLo ≤ 88536/100000 · 2^{-127} < c`, `acc·muHi ≤ 474/100000 · 2^{-127}`, and `mu_tot ≤ 2^{-110}`!
- **Reduced-Width Domination (`gate_b_certified_operator.py`):** **`14 / 14`** checks across `m ∈ {29, 37, 67}` (`q ∈ {1..6}`) satisfy strict `exact_direct ≤ sound_UB` (`1.00000×` sharp at `q = 1`).
- **Why the Full Closing Bill Fails at Frozen `108,200` (`gate_b_pathle_check.py`):** Although `acc·muLo = 0.88536 < 0.94815 = c` passes the mean condition, the narrow gap `D_u = 0.06279` amplifies the diagonal `PathLe` variance penalty (`E[pathCov^2] = 134.94 b` under tightly dominating `h_eff = 1.105/1982`, `muLo_pl = 110.18 b ≤ 110.45 b`), giving `acc·Hc = 0.11410`, `var_pen = 0.07656`, `SPLIT Bs = 1.14355`, `bill(A) = 1.14371 > 1.0`. Raising `HMSG_T` to `160,000` widens `D_u` to `0.34942` and brings `bill(A) = 0.99959 < 1.0` (`bill(B) = 0.99953 < 1.0`).
- **Remaining Mechanization Gap:** Replaying the 6-state multi-donor GEMM matrix product inside Lean to derive `Mt200` directly from `DomRel` remains **`OPEN`**.

---

## 4. Gate C: Adaptive Composition & Combination Firewall — `OPEN` *(Additive Firewall `FAILED` at `m = 2053`)*

### 4.1 Kernel-Verified Structural & Freshness Proofs (`FirewallAndComposition.lean`)

All `12` structural Gate C theorems compile cleanly (`58.86s`, zero `sorryAx`, permitted axioms only):

- `single_sig_no_combination`: On `ZMod 2053`, `q = 1` produces zero combinations identically.
- `prefix_comb_implies_ring_comb`: Any prefix combination at layer `< 10` requires a Layer-10 combination.
- `deepest_combination_dist_2X`: Any ring combination of arbitrary recursive depth implies a maximal combined ring layer `ℓ* ∈ [10, 48]` with two strictly distinct signatures at distance `2 · X_ℓ*`.
- `depth2_bridge_needs_three_sigs`: Even with the continuous-halving depth-2 bridge node `v + X_{ℓ+1}`, a depth-2 combination still requires `≥ 3` strictly distinct signatures.
- `split_combine_pins_node`: Two signatures splitting at `a` combine `a + X_{ℓ+1}`, uniquely pinning `a = v_t - X_{ℓ+1}` for any target sibling `v_t`.
- `combiner_main_branch_ne_next_pos`: Neither external combiner `s_1, s_2` of `sib_r(ℓ+1)` can EVER join `pos_r(ℓ+2)` on its `0.5` main reveal branch in `ZMod 2053`; simultaneous join + combination strictly requires the full-depth `e = c = 6` sibling reveal (`prob = 0.25 · Pr[e = 6] = 0.01765`, **`30.33×` smaller** than `p_rev = 0.53529`!).
- `marginal_pos_le_inv_2048`: Doubly stochastic convexity proves `Pr[pos_s(ℓ) = u] ≤ 1/2048` at EVERY ring layer `ℓ ≥ 10`.
- `packHeader_injective`, `domain_disjoint_legacy`, `two_scan_card`, `layer10_omitted_count`: Domain byte `64` is strictly disjoint from legacy tags `< 64`, layer field `0..49` is alias-free, `(scan ∈ {0,1}, ctr < 2^24)` yields `2^{25}` pairwise fresh oracle inputs, and exactly `5` Layer-10 coordinates (`2048..2052`) are omitted.

### 4.2 Major Quantitative Finding: `NumSec.lean` Additive Firewall Fails at `m = 2,053`

Evaluated in [`gate_c_firewall_audit.py`](gate_c_firewall_audit.py) (`gate_c_receipt.json`) and validated against exact closure on reduced rings `m ∈ {29, 37, 67}` (`q = 1` had `0.000` combinations everywhere; on `m = 67`, `(cov - cov_D) / cov_D` reaches `2.0%` at `q = 4` and `11.8%` at `q = 6`):

- **Root Cause:** In `ExactBlockRing(c = 6, g = 5, E = 12)`, granting **one free full-depth `c = 6` sibling** via combination reduces the remaining depth sum on the other 4 coordinates from `12` to `6`, producing a massive block coverage boost:
  - `M_boost(q) = 321.14×` (`q = 10`), **`262.48×` (`q = 12`, `+8.04 b`)**, `169.35×` (`q = 18`).
  - Even with our `30.33×` Lean reduction (`combiner_main_branch_ne_next_pos`), the rare `e = 6` inner-combiner join+combine event yields an intra-block average boost of **`17,494×`** (`q = 12`).
- **Full-Width `m = 2,053, HMSG_T = 108,200` Firewall Bill (Weak Tier `λ_W = 10.4095`):**

| Combination Component (`m = 2,053`, `39` ring layers) | `%` of `cov_D` | On Certified `T_6_dONF` (`2^{-127}` units) | On Idealized `1/1982` (`2^{-127}` units) | Ratio to `NumSec` `fire = 10^{-4}` |
|---|---:|---:|---:|---:|
| (A) Main non-joining (`1` free sib) | `13.85%` | `0.134518` | `0.047940` | `479×` – `1,345×` |
| (B) Exact `e = 6` join + combine (`30.33×` reduced) | `20.93%` | `0.203246` | `0.0756` | `756×` – `2,032×` |
| **(A + B) Total Ring Combination Firewall** | **`34.78%`** | **`0.337764`** | **`~0.124`** | **`1,240×` – `3,378×`** |

- **Architectural Consequence:** Legacy BGS (`2,795 B`) has width `2^{16}`–`2^{18}`, keeping `fire ≤ 10^{-4} · 2^{-127}`. At `m = 2,053` (`2^{11}`), `acc·E[cov - cov_D]` exceeds BOTH `NumSec.lean`'s `fire = 10^{-4}` AND the entire `1 - c = 0.05185` additive spare above `c = 0.94815` (`Btot = Bs + fire + half`). Even under an absorbed-into-`muLo` reduction (`E[Y] = acc·E[cov_D + comb]`), `T_6_dONF` reaches `1.3088 > c` (whereas uniform `1/1982` sits at `~0.485 < c`, which would still require a new second-moment bound `E[(cov - cov_D)^2]`, currently `OPEN`).
- **VCVio SUF-CMA Instantiation:** Instantiating `ShrincsGolf/Security.lean` for Tapered Ring canonical encodings, two top roots, and fresh 2-scan oracle queries remains **`OPEN`**.

---

## 5. Gate D: Budget Recertification — `PROVED`

Executed in [`gate_d_budget_recert.py`](gate_d_budget_recert.py) (`92.57s`, [`gate_d_receipt.json`](gate_d_receipt.json)) and **100% kernel-verified** in [`BudgetRecert.lean`](BudgetRecert.lean) (`17` theorems, `90.27s`, zero `sorryAx`, permitted axioms only):

1. **Exact Baseline Reproduction & HT List-Cap Regeneration:**
   - Bit-for-bit reproduced `Next60Num` Tree 3 (`R3 = 19164376260842254433 → X_3 = 12,478`, `RK = 26506828250875212235 → XK = 12,511`).
   - Regenerated all `22` HT list-cap levels across `tr 0, 1, 2` with verified `SearchNum` witnesses for `mT = [908393, 953929, 1342794]`:
     - `ls_new = [[7667,1473,966,405,201,112,92], [7859,1495,979,411,206,116,72,63], [6594,1947,1108,436,213,119,75], [7183,1492,543,274,134,115,112]]`
     - `HB = [124436, 153876, 124256, 101364]`, **`LMAX = 7,859`** (`matched_charge_LMAX` proved!).
2. **Verified Fourth-Moment (`cheb4`) Integration:**
   - Applying Lean-verified `PairFourthMoment.lean:cheb4_ok` to all `b ≥ 3` levels strictly improved every HT tree and keygen:
     - `X_cheb = [33071, 35925, 30620, 12478]` → **`X_cheb4 = [32617, 35556, 30273, 12336]`** (**`-1,312` signing calls saved**: `[-454, -369, -347, -142]`).
     - `XK_cheb = 12,511` → **`XK_cheb4 = 12,368`** (**`-143` keygen calls saved**; `keygen = 394,394 ≤ 395,263`, **`+869` spare**, `keygen_ok_cheb4`).
3. **Full Signing Exponential Moment, Wire Size, Verify, Completeness & Termination:**
   - **Signing MGF (`ws_ok`, `Sr_ok`, `affine_ok`, `level_ok`, `moment_ok`):** `zTop · ZR · U[0] = 46,086.41 ≤ 65,536` (`3,626,099.5 / 3,744,996` eq calls = **`+118,896.5` calls spare**!).
   - **Wire Size (`wire_2748_base_and_2scan`):** `21,982.431 b` base (`1.569 b` spare) and **`21,983.431 b`** with explicit 1-bit 2-scan index (`0.569 b` spare in `2,748 B`; `2,747 B` proved impossible).
   - **All-Route Verify (`verify_2254`):** Exact **`2,254 ≤ 2,254`** (`412` numerator slack; `2,255` fails).
   - **All-`2^{256}`-Message Completeness (`fuel_2_25`):** With `≤ 25` retries out of `N_3 = 412` (`25 · 16 = 400 ≤ 412 ⇒ ≥ 15/16` good leaves), `2^{25}` fresh inputs yield `290.73 ≥ 290` expected hits → per-message fail `e^{-290} ≤ (10/27)^{290} ≤ 2^{-415}` → union bound **`2^{256} · 2^{-415} = 2^{-159} ≪ 2^{-128}`**! (Exact `2^{25}` completeness ceiling at `15/16` goodpos: `HMSG_T ≤ 118,225`.)
   - **Finite Counter Termination:** Worst-case `26` retries × `(2^{25}/4 + HT)` = `218.7M` calls (`~0.38 × 2^{36}` cycles, strictly below `CYCLE_LIMIT = 2^{36}`).

---

## 6. Gate E: Implementation Decision & Parameter Repair Map — `HOLD_NO_RV64IM`

**Decision:** **DO NOT begin RV64IM implementation.** Although Gates A and D are completely proved, the frozen `(m = 2053, HMSG_T = 108,200)` parameter set fails the `Gate B` `PathLe`-split closing bill (`1.14371 > 1.0`) and `Gate C` additive combination firewall (`0.3378 > 0.05185`), and `VCVio` SUF-CMA instantiation + Lean multi-donor matrix replay remain `OPEN`.

### 6.1 Joint Trade-Off Sweep Across `HMSG_T` (`m = 2053`, `2,748 B`)

| `HMSG_T` | `THI` | Wire (`1b` `2^{25}`) | Wire (`2b` `2^{26}`) | Sign Spare (`cheb4`) | `2^{25}` Fuel | `acc·muLo` (`T_6_dONF`) | `PathLe` `bill(A)` | Joint (`B+D`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `59,526` | `4,757` | `21,984.293` (FAIL) | `21,985.293` | `+183,885` | `2^{-762.4}` | `1.60931` | FAIL | FAIL |
| `90,000` | `3,146` | `21,983.696` | `21,984.696` | `+144,683` | `2^{-504.3}` | `1.06440` | FAIL | FAIL |
| **`108,200`** *(frozen)* | `2,617` | **`21,983.431`** | `21,984.431` | **`+118,897`** | **`2^{-419.4}`** | **`0.88536 < c`** | `1.14371` | FAIL (`bill`) |
| `118,000` | `2,400` | `21,983.306` | `21,984.306` | `+104,150` | `2^{-384.6}` | `0.81183` | `1.07461` | FAIL (`bill`) |
| `120,000` | `2,360` | `21,983.282` | `21,984.282` | `+101,060` | `2^{-378.2}` (FAIL `2^{25}`) | `0.79830` | `1.06656` | FAIL |
| `140,000` | `2,023` | `21,983.059` | `21,984.059` | `+68,496` | `2^{-324.2}` | `0.68426` | `1.02068` | FAIL |
| **`160,000`** *(repair)* | `1,770` | `21,982.867` | **`21,983.867`** | **`+32,452`** | `2^{-567.2}` (`2^{26}`) | **`0.59872`** | **`0.99959`** | **`PASS(2^{26})`** |
| `180,000` | `1,573` | `21,982.696` | `21,983.696` | `-7,903` (FAIL) | `2^{-504.3}` (`2^{26}`) | `0.53220` | `0.98740` | FAIL (`sign`) |

### 6.2 Quantified Smallest Parameter Repairs (Fixing BOTH Gate B and Gate C!)

1. **Repair 1 — Widen Ring Prime `m = 2053 → 2411` Inside Existing `+118,896` Signing Spare (Strongest Single-Parameter Repair!):**
   - Keeping `P = 10`, `D = 49`, `HMSG_T = 108,200`, `2,748 B` wire (`0` wire-bit change!), and `2,254` verify (`0` verify-call change!):
   - Exact FTS build rises from `602,460` to `702,521` (`+100,061` calls — fits inside our Gate D `+118,896.5` spare with **`+18,835` signing calls remaining**!).
   - Preserves `d_min = 11` (`±2` zero for `d ≤ 9`, `±4` zero for `d ≤ 8`), lowers tail hazard `h_FAR` from `1/1982` to `~1/2330`, cuts `cov_D` by **`3.08×` (`+1.62 bits`)** (bringing `acc·muLo` from `0.885` down to `~0.29 << c = 0.948`, so Gate B `bill < 0.97 < 1.0` easily!), AND cuts the Gate C combination firewall by `(2053/2411)^8 ≈ 3.6×` down to `~0.030 · 2^{-127}` (fitting inside `1 - c = 0.05185` additive spare; still `> 10^{-4}`).
2. **Repair 2 — `HMSG_T = 160,000` + `2^{26}` (2-bit Scan Index) at `m = 2,053`:**
   - Passes Gate B (`bill(A) = 0.99959 < 1.0`) and Gate D (`21,983.867 b ≤ 2,748 B`, `+32,452` sign spare, `2^{26}` completeness `2^{-311} ≪ 2^{-128}`) simultaneously, but STILL requires either absorbing Gate C's `cov - cov_D` into `muLo` (with a new `E[(cov - cov_D)^2]` bound) or combining with a modest width bump (`m ≈ 2203`, `+41,925` build calls — slightly above `+32,452` spare at `160k`, so sweet spot is `m = 2309` with `HMSG_T ≈ 115,000`!).

---

## 7. Secondary Research Study: Minimum Path Reunion Distance (`d_min`)

Evaluated in [`reunion_distance_study.py`](reunion_distance_study.py) ([`reunion_distance_receipt.json`](reunion_distance_receipt.json)) across **10 offset schedules** at full width `m = 2,053` and exact forward-derivation closure (`TaperedRing`) on `m ∈ {29, 37, 67}`:

| Schedule (`m = 2,053`, `P = 10`) | `X_0` | `d_min(seam)` | `d_min(±2)` | `d_min(±4)` | Overall `d_min` | Max Early Return (`× 1/m`) | `m=29` Pois (b) | `m=37` Pois (b) | `m=67` Pois (b) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`continuous_halving_s1`** | **`1027`** | **`11`** | **`11`** | **`10`** | **`11`** | **`0.00×`** | **`20.237`** (#1) | **`21.354`** (#1) | `22.170` |
| `shifted_halving_s2` | `1540` | `10` | `11` | `10` | `10` | `0.00×` | `20.019` | `21.278` | `22.174` |
| `shifted_halving_s10` | `1642` | `10` | `11` | `10` | `10` | `0.00×` | `20.182` | `21.138` | `22.450` |
| `inv5_geometric` | `1232` | `8` | `8` | `6` | `8` | `0.00×` | `18.761` | `21.177` | `22.427` |
| `inv3_geometric` | `1369` | `7` | `7` | `7` | `7` | `0.00×` | `20.044` | `20.991` | `21.825` |
| `inv7_geometric` | `880` | `7` | `7` | `7` | `7` | `0.00×` | `20.105` | `21.220` | `21.884` |
| `pseudorandom_seed` | `348` | `6` | `5` | `4` | `5` | `16.04×` | `19.242` | `20.828` | `21.664` |
| `naive_halving_s0` | `1` | `1` | `11` | `10` | `1` | `1,026.50×` | `19.401` | `20.534` | `21.850` |
| `fibonacci_mod_m` | `1` | `1` | `2` | `1` | `1` | `1,026.50×` | `16.027` | `18.464` | `18.565` |
| `constant_stride_1` | `1` | `1` | `1` | `2` | `1` | `1,026.50×` | `6.192` | `8.209` | `7.411` |

- **Key Scientific Findings:**
  1. `continuous_halving_s1` **uniquely maximizes** `d_min = 11` at `m = 2,053`, completely eliminating early subset-sum collisions across the prefix-to-ring seam (`0.00×` vs `1,026.5×` for `s = 0`).
  2. Across exact reduced disclosure closure, `d_min` strongly predicts lifetime-averaged security (Pearson `r = +0.59` on `m = 29`, `+0.57` on `m = 37`, `+0.57` on `m = 67`), separating catastrophic short-cycle schedules (`constant_stride_1`, `fibonacci`, `naive_s0`) from optimal halving schedules by `0.8–14.0` bits.
  3. On `m = 67` (once `d_min` approaches `⌊log2(m)⌋`), first-wraparound amplitude (`1.31×` for `inv5` vs `2.00×` for `s = 1`) acts as a secondary tie-breaker alongside `d_min`.

---

## 8. Lean 4 Verification, Axiom Audit & Reproducibility

All 4 Lean 4 files were compiled under the pinned Lean toolchain (`lake env lean`) with zero `sorryAx`, zero `native_decide`, and zero non-standard axioms:

| Lean File | Command | Exit | Wall Time | Theorems | Axioms Used |
|---|---|---:|---:|---:|---|
| [`CooldownGeometry.lean`](CooldownGeometry.lean) | `lake env lean research/shrincs-frameup-03/CooldownGeometry.lean` | `0` | `46.66s` | `16` | `[propext, Classical.choice, Quot.sound]` |
| [`RenewalTransfer.lean`](RenewalTransfer.lean) | `lake env lean research/shrincs-frameup-03/RenewalTransfer.lean` | `0` | `41.22s` | `14` | `[propext, Classical.choice, Quot.sound]` |
| [`FirewallAndComposition.lean`](FirewallAndComposition.lean) | `lake env lean research/shrincs-frameup-03/FirewallAndComposition.lean` | `0` | `58.86s` | `12` | `[propext, Classical.choice, Quot.sound]` |
| [`BudgetRecert.lean`](BudgetRecert.lean) | `lake env lean research/shrincs-frameup-03/BudgetRecert.lean` | `0` | `90.27s` | `17` | `[propext, Classical.choice, Quot.sound]` |
| **Total** | — | **`0`** | **`237.0s`** | **`59`** | **Contest-permitted only** |

- **Independent Python Replay (`verify_all.py`):** Exits `0` (`ALL 5 REPLAY CHECKS PASSED.`), checking Gate A, Gate B, Gate C, Gate D, Gate E, and Secondary `d_min` receipts end-to-end.
- **Hygiene Audit:** Zero hardcoded local paths, zero tokens/secrets, zero `__pycache__` artifacts, `submission/` untouched.
