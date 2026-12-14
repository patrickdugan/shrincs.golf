# SHRINCS-FRAMEUP-05 — Worker A (`MeanTable`) Handoff for Astra Max Subagent

## 1. Objective & Hard Contest Contract
Prove `MeanTable := ∀ q ∈ meanLoads, RowMean origin (q - 1)` (`ShrincsGolfCandidate/Match/Tapered/CodeWCovFrontier.lean:2486`) for all **30 loads**:
`meanLoads = [4, 8] ++ List.range' 11 22 ++ [34, 36, 40, 48, 64, 80]`.

**Priority milestone order:**
1. **Milestone 2 (Python witness closure):** Close ALL 30 `meanLoads` strictly `< 1.000` (direct + ring combiner + prefix combiner) and export `mean_witnesses_30.json`.
2. **Milestone 3a (`RowMean origin 10` checkpoint):** Formally prove `theorem rowMean_10 : RowMean origin 10` (`q = 11`, cap `73,377,005 / 10^42`, which closes `q = 9, 10, 11` via `mean_of_larger`) in Lean with `0` sorries and ONLY `[propext, Classical.choice, Quot.sound]`, commit & push.
3. **Milestone 3b (Full `MeanTable` + RSS sharding):** Certify all 30 `meanLoads`, prove `theorem meanTable_proved : MeanTable`, split heavy legacy modules (`CodeWMean.lean` 5.49 GiB, `CodeWMeanTablesData.lean` 6.37 GiB) so every module builds `< 3.8 GiB` single-thread RSS (`< 3.0 GiB` shards, `0` swap), run `verifier/check_submission.py`, and push.

**Hard constraints (DO NOT VIOLATE):**
- Repository: `https://github.com/patrickdugan/shrincs.golf` — push ONLY to `patrickdugan/shrincs.golf`, branch `research/frameup-05-worker-a` (NEVER push upstream, NEVER tag external contributors).
- Base Gate 2 checkpoint: `research/frameup-05-gate2` @ `12506a47fc04f59e2ea84aef1e4b8d848bb295a3`.
- Lean `v4.33.1`. Permitted axioms ONLY: `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, NO `native_decide`).
- **NEVER edit `submission/claim.json` or `submission/Solution.lean`** (and NEVER claim Yukon/comparator acceptance before Gates 2–5 pass).
- `submission/` entry budget is tight (`999–1,000 / 1,000` entries, `< 25 MiB` preferred / `< 32 MiB` hard cap); keep WIP under `research/worker-a-lean/` until final consolidation.
- Single-thread peak RSS `< 3.8 GiB` (`< 3.0 GiB` for numerical shards), `0` swap (target box: 4 cores / 16 GiB RAM, `lean -j1` / 2 parallel jobs).

---

## 2. Starting State (Completed & Verified — Milestone 1 DONE)

All **20 Lean modules** under `research/worker-a-lean/` compile cleanly to `.olean` with `0` errors, `0` warnings, `0` sorries, and pass `#print axioms` (`[propext, Classical.choice, Quot.sound]` ONLY):

| # | Module | Role & Status |
|---:|---|---|
| 1–10 | `CodeWMean`, `CodeWMeanFactor`, `CodeWMeanSingle`, `CodeWMeanChain`, `CodeWMeanComb`, `CodeWMeanDP`, `CodeWMeanSingleDom`, `CodeWMeanKernel`, `CodeWMeanRingComb`, `CodeWMeanPrefixComb` | Base negative-association `Fna`, exact `E0/E1/E2`, 17-state ring chain, backward DP soundness, 12-class seam factorization (`seamDirectExact`), ring & prefix combiner theory. |
| 11 | `CodeWMeanTablesData.lean` | `QuadTrie`, `Vec17`, `covMask`, certified `q`-independent 1-donor PMF tables (`D_PMF = 10^12`). |
| 12 | `CodeWMeanTablesDP.lean` | `NatLookupTrie`, `GroupDom`/`LastGroupDom`, `dpCheckNat` → `ringMultiVal_le_of_dpCheckNat`. |
| 13 | `CodeWMeanTablesSeam1.lean` | `evalJ0Nat`, `evalJ1Nat`, `evalB2WithDet`, `seamCheckNat` → `seamDirectExact_le_of_seamCheckNat`. |
| 14 | `CodeWMeanTables.lean` | Barrel re-export + `seamDirectExact_le_of_seamCheckNat`. |
| 15 | `CodeWMeanProj.lean` | Universal `q`-parametric `StateLUT`, `tierCandidates`, `tierPStep`, `tierProj` (`tierPStep_sum/le`, `tierProj_lt/le`), `seamDirectExact_le_of_tierWitness`. |
| 16 | `CodeWMeanTablesFast.lean` | `covToMany`, `covToCutOnly`, `covEvalFastNat`, compressed `convolvePowFast`. |
| 17 | `CodeWMeanTablesFast2.lean` | Sliceable `dpCheckTierSliceNat` (verified `decide +kernel`: `2.0s` net / `4.14 GiB` RSS per slice!) → `ringMultiVal_le_of_dpCheckFastSlices`. |
| 18 | `CodeWMeanSeamFast.lean` | Compressed seam checker `seamCheckTierFastNat`, one-shot `seamDirectExact_le_of_tierFastSlicesFast` (axiom-audited). |
| 19 | `CodeWMeanExactCov.lean` | **NEW (`3.28 GiB` RSS, `~25s`):** Universal exact 32-subset inclusion-exclusion theorem `avgK_cdf5_eq_ie`, fast 5-step DP `ltMaskCnt_eq_dp` + `S_5`-symmetry `ltBoundDP_perm`, and extended `Fna` for `c ≤ 10` (`pUpExt`, `pUpExt_spec`, `Fna_le_fnaExtNat`). |
| 20 | `CodeWMeanBridge.lean` | **MILESTONE 1 COMPLETE:** Full end-to-end bridge proving `rowMean_of_bounds` connecting `seamDirectExact` + `CodeWMeanRingComb` + `CodeWMeanPrefixComb` directly to `RowMean origin (q - 1)`! *(Exact signature, line count, RSS & axiom check filled below.)* |

**Reference Python scripts included under `research/worker-a-python/`:**
- `run_all30_witnesses.py` — 100% sound sign-free 10-block DP + exact `b = 1` (`FAR` vs `W2L`) split engine + ring/prefix combiners.
- `test_e3_fna8_q11.py` — Working in-memory prototype patching `E3 + Fna(c ≤ 10) + exact J0/J1` onto `run_all30_witnesses.py`.
- `verify_e3_ieterm.py` — Standalone `0.50s` generator & exact verifier for the `462`-entry `ltBoundTab` and `190`-orbit `ieTerm3` / `E3` numerator tables (over `1190^4`).
- `test_exact_seam_true_ages.py` — Reference exact signed inclusion-exclusion benchmark (`q = 11` direct bound = **`0.92453×` cap**, `6.784e-35 / 7.338e-35`).

---

## 3. Milestone 2 Playbook — Closing `q = 11..20` Witnesses (`< 1.000` w/ Combiners)

### What is ALREADY known (do NOT re-investigate)
1. **High loads (`q ≥ 24`) ALREADY pass even without `E3`/`Fna10`:**
   - `q = 24`: `0.91143`, `q = 32`: `0.13426`, `q = 48`: `0.00040`, `q = 64`: `0.00004` (direct-only on `run_all30_witnesses.py`).
2. **Root cause of the mid-load (`q = 4, 8, 11..20`) inflation in `E0/E1/E2 + Fna(c ≤ 4)`:**
   - `cov_merge` clipped `c_u ≥ 5` to `mc |= bit` (`1.000` instead of `0.4757` = **`2.15×` cliff!**).
   - `Fna` inflates 3-donor hits (`2 full + 1 partial`) by **`1.13–1.35×` per block** (`2 full + 1bit`: `0.1510` vs exact `0.1118` = `1.350×`).
   - Sign-free `J0_CV`/`J1_CV` inflated Block 0 & Block 1 by `1.25–2.15×`.
   - In `run_all30_witnesses.py`, lumping all `FAR` donors into `W2L` at `b = 1` added another `+5–35%` (already fixed by `make_b1_split_eval`, which cut `q = 4` from `0.996 → 0.961` and `q = 8` from `1.158 → 1.103` before `E3`!).
3. **Measured impact of `E3 + Fna(c ≤ 10) + exact J0/J1` (`test_e3_fna8_q11.py`, direct-only):**
   - `q = 4`: `1.00534 → 0.91848` (**PASS**, 8.2% headroom)
   - `q = 8`: `1.16220 → 0.99970` (**PASS** even before `b1_split` `-5.5%` → `~0.94`)
   - `q = 11`: `1.26192 → 1.09858` *(NOTE: that quick test STILL capped `kk_0 = min(k, 5)` using `k = 16`, left `t3_from = 3 / cut_from = 4` which threw away `E3` on 3-leave powers, and ran before `b1_split` integration!)*
   - `q = 16`: `1.52146 → 1.29312` *(same three caveats, especially `k = 5 → 16` cap in `J0_CV`!)*

### Immediate Steps for Milestone 2
1. Integrate `E3` (`kind = 4`, exact 3-donor coverage) + `Fna(c ≤ 10)` (`FNA_LUT11`, no `c ≥ 5 → cut` cliff) + **uncapped** exact `J0/J1` (all `k, w, o ≤ q`, not capped at 5!) + `t3_from = 4, cut_from = 6` cleanly into `run_all30_witnesses.py` (with `b1_split = True`).
2. Benchmark `q = 4, 8, 11, 12, 16, 20, 24` with `include_comb = True`.
3. **Fallback if any of `q = 11..20` STILL exceeds `1.000` with combiners:**
   - Check the exact remaining gap against `test_exact_seam_true_ages.py` (`0.9245` at `q = 11`):
     - (a) Check `k_hit = 6` at `q = 16..20` (like `q = 24` already uses!).
     - (b) Check `b0` fine ages (`c_1` vs `c_23` / `W2L` kept in `states`) vs coarse `(ca, cb, ot)`.
     - (c) Check 4-donor `Fna(c ≤ 10)` residual (`1.05–1.10×`): if needed, either add exact `E4` for key `(mc, m1..m4)` or evaluate Block 2 / DP directly via exact signed inclusion-exclusion (`avgK_cdf5_eq_ie`, ALREADY proved in `CodeWMeanExactCov.lean`!) with 2-sided `[lo, hi]` interval bounds on the nonnegative per-`(t, S)` transition tensors (`hi` for `(-1)^|S| > 0`, `lo` for `(-1)^|S| < 0`).
4. Run all 30 `meanLoads` with `include_comb = True`, verify max `ratio < 1.000`, and export `mean_witnesses_30.json`.

---

## 4. Milestone 3 Playbook — Lean Certification (`RowMean origin 10` → `MeanTable`)

### Step 3.1: Certify `E3` (`190` orbits) & Exact `J0/J1` ONCE (`q`-independent, `< 5s` build)
Everything builds directly on **`CodeWMeanExactCov.lean`** (ALREADY compiled & audited):
1. **`CodeWMeanE3.lean`:**
   - Pre-certify the `462`-entry sorted lookup table `ltBoundTab` (`b_0 ≤ ... ≤ b_4 ∈ {1..7}`) equal to `ltBoundDP` via `decide +kernel` (`< 0.5s`, using `ltBoundDP_perm` already proved in `CodeWMeanExactCov.lean`!).
   - Define `ieTerm3` for the `190` canonical `S_3`-orbits `(c_1..c_7)` with `∑ c_p ≤ 5`, proved equal to `∑ w, ltMaskCnt w D0 * ltMaskCnt w D1 * ltMaskCnt w D2` via `wordCnt (5 - r) (12 - ∑ t_i)` (exact `0.50s` algorithm in `verify_e3_ieterm.py`!).
   - Derive `e3TabVal` (`190` integers scaled by `D_COV = 10^9`) from `avgK_cdf5_eq_ie 3` via the `≤ 32`-term subset sum of `ieTerm3`, verified by `decide +kernel` in `< 1s`!
   - Wire `CovSummary.three` (`E3`) and `fnaExtNat` (`c ≤ 10`) into `covMerge` / `covEvalFastNat`.
2. **`CodeWMeanExactPrefix.lean`:**
   - Instantiate `avgK_cdf5_eq_ie` on `canonB0 ca cb w k ys` and `canonB1 sa sb o ys` + `Fintype.prod_sum` to replace `evalJ0Nat`/`evalJ1Nat` with **100% exact** integer-ceiling `J0`/`J1` tables (eliminates BOTH `1.25–2.15×` prefix inflation AND all `cbPows`/`sbPows` convolutions!).

### Step 3.2: Fast Kernel Checker (`CodeWMeanPowsData.lean` + `CodeWMeanDistFast.lean`)
**CRITICAL PERFORMANCE & ACCURACY GOTCHAS ALREADY SOLVED (DO NOT RE-INTRODUCE):**
1. **`O(7)` kernel `tryState` (`Vec17LookupTrie`):** `CodeWMeanProj.tryState` calls `states.getD idx Vec17.zero` which is `O(idx)` linked-list traversal in Lean's kernel. Mirror `NatLookupTrie` (`CodeWMeanTablesDP.lean:1351`) for `Vec17LookupTrie` (`O(7)` in `decide +kernel`) and use `yOfOn nu := yTrie.get 7 nu` (`0` `proj` calls on tails).
2. **NO `fastPred (MAX/ON_P) → 1.0`:** Always include `FAR`-preserving Tier-3 states `{ nFAR := q - nm - nu, nMAX := nm, nONP := nu }` and evaluate `MAX` via stay+leave (`stayProbNat .MAX = 0.9854`).
3. **Zero-cost deterministic shifts:** `S1_a → W1_a`, `S1_b → W1_b`, `C4_1 → C4_2` have `1` deterministic zero-mask transition (`97.4%` of `ON_0` coverage lands in `S1_b`!). Never omit them from `states`; they just add to `vStay` with ZERO convolution work.
4. **NEVER use unscaled `thr` in `compressGroup` on un-normalized `leaveDist^k`:** `leaveDist1 .FAR` has mass `0.0045`, so `farLeave^2` has mass `2e-5` (`2e19` at `D_CONV = 10^24`). An unscaled `thr = 10^14` promotes rare `k=2` leaves to `(collapseFullTier3, cutOnly)`, multiplying by `51× × 3,000×`! Use **`thr = 0`** with clean per-level projections (`k = 1, 2`: exact/toMix; `k = 3`: `collapseTier3 + covToMany`; `k = 4`: `collapseTier3 + covToCutOnly` — only `31` `CovSummary`s!).
5. **35-triple `q`-independent distributed seam (`H_b2`):** Pre-certify `H_b2[o][idx]` for `(ka, kb, ko)` with `ka + kb + ko ≤ 4` ONCE in `CodeWMeanPowsData.lean` (`covEvalFastNat` already evaluated into tiny `List (Vec17 × ℕ)` literals!). This cut the `q = 11` seam from `> 35s` to **`3.47s`** in Lean `#eval`!
6. **Slice DP rows into `< 150 KB` shards (`dpCheckTierSliceNat`):** Already proven in `CodeWMeanTablesFast2.lean` and benchmarked at `~2.0s` net / `4.14 GiB` RSS in `decide +kernel`.

### Step 3.3: Prove `RowMean origin 10` (`q = 11`) → All 30 `meanLoads` → RSS Shard & Audit
1. Generate exact integer `yNat` tables for `q = 11` from Lean `#eval` (or exact rational replay of `mean_witnesses_30.json`), certify DP slices + distributed seam + ring/prefix combiner bounds, and apply **`CodeWMeanBridge.rowMean_of_bounds`** to prove `theorem rowMean_10 : RowMean origin 10` (`≤ 73,377,005 / 10^42`). Push checkpoint immediately!
2. Fan out per-load shards across all 30 `meanLoads`, assemble `theorem meanTable_proved : MeanTable`.
3. Split heavy modules (`CodeWMean.lean` `5.49 GiB`, `CodeWMeanTablesData.lean` `6.37 GiB`, and `CodeWMeanBridge.lean` `5.93 GiB` / `14,161` lines) into smaller modules so every module compiles `< 3.8 GiB` single-thread RSS (`0` swap) on Astra's 4-core / 16 GiB RAM box.
4. Run full `#print axioms` audit across `meanTable_proved` and `verifier/check_submission.py` (`≤ 1,000` entries, `< 25 MiB`), scrub any local paths, commit & push.

---

## 5. Exact Milestone 1 (`CodeWMeanBridge.lean`) Completion Receipt

- **File:** `research/worker-a-lean/CodeWMeanBridge.lean` (`14,161` lines, `924,511` bytes, LF-only; imports ONLY `ShrincsGolfCandidate.Match.Tapered.CodeWMeanPrefixComb`; namespace `ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanBridge`).
- **Build:** Exit `0` (**0 errors, 0 warnings, 0 sorries**), `4m 07.6s` wall (`242.9s` user), peak RSS `6,222,268 KB` (`5.93 GiB`), `0` swap, built `.olean` `45,542,392` bytes.
- **Verified Master Theorem (`#check`):**
```lean
theorem rowMean_of_bounds (p : Pos) (q : ℕ) (hq : 1 ≤ q) (hQ : q ≤ 80)
    (B_dir B_pref B_ring B_deep : ℚ)
    (hdir  : seamDirectExact q ≤ B_dir)
    (hpref : prefixCombWeightedBound q ≤ B_pref)
    (hring : ringCombExact q ≤ B_ring)
    (hdeep : deepTightBound q ≤ B_deep)
    (htot  : B_dir + B_pref + B_ring + B_deep ≤
      (GateC.Renewal.activeCaps.getD (q - 1) 0 : ℚ) / (10 : ℚ) ^ 42) :
    RowMean p (q - 1)
```
- **Axiom Audit (`#print axioms` on compiled `CodeWMeanBridge.olean`, `AUDIT_EXIT=0`):** All 10 exported main theorems (`rowMean_of_bounds`, `single_block_atMostOneCut`, `single_layer_dom_firstHit_onP`, `on0_no_hit_trees9`, `on0_slot_hit_le`, `avgPaths_deep_tight_bound`, `avgPaths_hasPrefixComb_weighted_le`, `avgPaths_ringBDOnly_excess_le`, `avgPaths_l10_bd_and_ringBD_le`, `avgPaths_hasRingComb_le`) depend **strictly** on `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0` custom axioms).
- **Tight vs. Tightenable Combiner Terms Inside `rowMean_of_bounds`:**
  - Already 10-block / multi-block tight: `seamDirectExact q`, `ringCombBothDirectExact q`, `ringCombL10AndBDExact q`, and main `prefixCombWeightedBound q` terms (`l=10 bothDirect`, `l=10 casc len 3`, `l=9`, `l=1..8`).
  - Tail terms with exported hooks if numerical tightening is needed against `activeCaps`: `ringCombNonBD10PrefExact q`, `ringCombCascadeExact q`, `deepTightBound q` (`0` for `q < 11`; unweighted `avgPaths_deep_bound` for `q ≥ 11`), and `l=10` cascade `len 4..6` subterm `(1/2) z^3`. Exported multi-block hooks already proved in `CodeWMeanBridge.lean`: `avgPaths_deep_direct_tight_bound`, `avgPaths_occurs_pre_suf_dom_le`, `single_layer_dom_firstHit_onP`, `on0_slot_hit_le`, `single_layer_dom_marks`.
- **Important RSS Note for Milestone 3b:** `CodeWMeanBridge.lean` (`5.93 GiB` peak RSS), `CodeWMean.lean` (`5.49 GiB`), and `CodeWMeanTablesData.lean` (`6.37 GiB`) should be split into `< 3.8 GiB` modules when preparing final consolidation for the 4-core / 16 GiB box.

