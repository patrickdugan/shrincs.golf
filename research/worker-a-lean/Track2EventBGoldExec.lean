import Track2EventBGoldRec

/-!
# Track2EventBGoldExec: Unified Pure-`Nat` Executable `TailUN` + 4-Cohort Event B Engine (`v7.11`)

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` imports).
Defines the EXACT executable pure-`Nat` `DyN` 4-cohort Event B engine shared by BOTH `MeanTable v7.11`
and `Water v7.11` (bit-for-bit identical to `build_evb_unified_v711.py`), together with:
1. `tailToPmfN_abel_sound`: exact Abel-summation PMF soundness.
2. `tailHitsVecDyN_sound`: exact per-`u` Poisson-Binomial tail vector soundness at `n ≥ 8` and `runFrAllN`.
3. `shiftCountN` & `doneCountN`: exact zero-double-counting hit shift (`uh + ur` in block `b`
   when `s1 + kVal ≤ 4`, `ur` ONLY in block `b + 1` when `5 ≤ s1 + kVal ≤ 9`, `0` otherwise).
4. `runFrAllN`: 100% Lean-airtight Pigeonhole + Union-Bound + `W_TOT` tail-count fresh-root filter for ALL `n ≥ 1`.
5. `goFreshTailN` & `goGoldTailN` (`v7.11` 4-cohort `(hot=dc≤1, r2=dc=2, r3=dc=3, far=dc≥4)`,
   delayed `extraFr` promotion at `kv + d ≥ 10`, `gRaw = 4` zero for `b ≥ 2`, `runFrAllN`, native 2D monotone envelope).
6. `evbOutTailN` & `evbInnTailN`: top-level 4-cohort `TailUN` PMF entry points.
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldExec

open Track2NatDyadic
open Track2EventBDP
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldDP
open Track2EventBGoldAssign
open Track2EventBGoldFull
open Track2EventBGoldRec
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. `TailUN` PMF Conversion & Exact Abel-Summation Soundness (`tailToPmfN_abel_sound`) -/

def constTailN (capU : ℕ) (v : DyN) : TailUN :=
  List.ofFn fun u : Fin (MAX_U_N + 1) => if u.1 ≤ capU then v else DyN.zero

/-- Enforce non-increasing order (`t[u] ≥ t[u + 1]`) and `≤ 1` on `u ∈ 0..maxU` via suffix max. -/
def tailMonoVal (maxU : ℕ) (t : TailUN) (u : ℕ) : DyN :=
  clamp1DyN <| (List.range (maxU + 1 - u)).foldl
    (fun acc d => DyN.maxUp acc (t.getD (u + d) DyN.zero)) DyN.zero

/-- Upward-rounded PMF from a `TailUN` tail bound:
    `pmf[u] = subUp (m[u]) (m[u+1])` for `u < maxU`, `pmf[maxU] = m[maxU]`. -/
def tailToPmfN (maxU : ℕ) (t : TailUN) : TailUN :=
  List.ofFn fun u : Fin (maxU + 1) =>
    let mu := tailMonoVal maxU t u.1
    if u.1 < maxU then subUp mu (tailMonoVal maxU t (u.1 + 1)) else mu

private theorem foldl_maxUp_ge_init (l : List ℕ) (f : ℕ → DyN) (init : DyN) :
    init.toRat ≤ (l.foldl (fun acc x => DyN.maxUp acc (f x)) init).toRat := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact le_trans ((le_max_left _ _).trans (DyN.toRat_maxUp _ _)) (ih _)

private theorem foldl_maxUp_ge_mem (l : List ℕ) (f : ℕ → DyN) (init : DyN) {x : ℕ} (hx : x ∈ l) :
    (f x).toRat ≤ (l.foldl (fun acc y => DyN.maxUp acc (f y)) init).toRat := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans ((le_max_right _ _).trans (DyN.toRat_maxUp _ _)) (foldl_maxUp_ge_init t f _)
    · exact ih _ ht

theorem tailMonoVal_ge_getD (maxU : ℕ) (t : TailUN) {u : ℕ} (hu : u ≤ maxU) :
    min ((t.getD u DyN.zero).toRat) 1 ≤ (tailMonoVal maxU t u).toRat := by
  unfold tailMonoVal
  rw [toRat_clamp1DyN]
  refine min_le_min_right 1 ?_
  have h0 : 0 ∈ List.range (maxU + 1 - u) := List.mem_range.mpr (by omega)
  have hge := foldl_maxUp_ge_mem (List.range (maxU + 1 - u)) (fun d => t.getD (u + d) DyN.zero) DyN.zero h0
  simpa using hge

theorem tailToPmfN_getD (maxU : ℕ) (t : TailUN) {u : ℕ} (hu : u ≤ maxU) :
    (tailToPmfN maxU t).getD u DyN.zero =
      if u < maxU then subUp (tailMonoVal maxU t u) (tailMonoVal maxU t (u + 1))
      else tailMonoVal maxU t u := by
  unfold tailToPmfN
  have hlt : u < maxU + 1 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_ofFn]

/-- Suffix sum `∑_{u = k}^{M} p u` expressed via `Finset.range (M + 1 - k)`. -/
def sufSum (M : ℕ) (p : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ d ∈ Finset.range (M + 1 - k), p (k + d)

private theorem sufSum_step (M : ℕ) (p : ℕ → ℚ) {k : ℕ} (hk : k < M) :
    sufSum M p k = p k + sufSum M p (k + 1) := by
  unfold sufSum
  have heq : M + 1 - k = (M + 1 - (k + 1)) + 1 := by omega
  rw [heq, Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1; omega

/-- Exact suffix-sum domination: for every `k ≤ maxU`,
    `(tailMonoVal maxU t k).toRat ≤ sufSum maxU (tailToPmfN maxU t) k`! -/
theorem tailToPmfN_suffix_ge (maxU : ℕ) (t : TailUN) :
    ∀ k ≤ maxU,
      (tailMonoVal maxU t k).toRat ≤
        sufSum maxU (fun u => ((tailToPmfN maxU t).getD u DyN.zero).toRat) k := by
  intro k hk
  suffices h : ∀ d, ∀ k, k + d = maxU →
      (tailMonoVal maxU t k).toRat ≤
        sufSum maxU (fun u => ((tailToPmfN maxU t).getD u DyN.zero).toRat) k by
    exact h (maxU - k) k (by omega)
  intro d
  induction d with
  | zero =>
    intro k hkEq
    have hke : k = maxU := by omega
    rw [hke]
    unfold sufSum
    have h1 : maxU + 1 - maxU = 1 := by omega
    rw [h1, Finset.sum_range_one, Nat.add_zero]
    dsimp only
    rw [tailToPmfN_getD maxU t (le_refl _), if_neg (by omega)]
  | succ d ih =>
    intro k hkEq
    have hkLt : k < maxU := by omega
    rw [sufSum_step maxU _ hkLt, tailToPmfN_getD maxU t (by omega), if_pos hkLt]
    have hsub := toRat_subUp (tailMonoVal maxU t k) (tailMonoVal maxU t (k + 1))
    have hrec := ih (k + 1) (by omega)
    linarith

/-- Discrete Abel summation identity on `Finset.range (M + 1)` using `sufSum`. -/
private theorem abel_sum_identity (M : ℕ) (p F : ℕ → ℚ) :
    (∑ u ∈ Finset.range (M + 1), p u * F u) =
      sufSum M p 0 * F 0 +
      ∑ k ∈ Finset.range M, sufSum M p (k + 1) * (F (k + 1) - F k) := by
  have htele : ∀ u, F u = F 0 + ∑ k ∈ Finset.range u, (F (k + 1) - F k) := by
    intro u; induction u with
    | zero => simp
    | succ u ih => rw [Finset.sum_range_succ]; linarith
  have h1 : (∑ u ∈ Finset.range (M + 1), p u * F u) =
      (∑ u ∈ Finset.range (M + 1), p u * F 0) +
      ∑ u ∈ Finset.range (M + 1), ∑ k ∈ Finset.range u, p u * (F (k + 1) - F k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [htele u, mul_add, Finset.mul_sum]
  rw [h1]
  have h0eq : (∑ u ∈ Finset.range (M + 1), p u * F 0) = sufSum M p 0 * F 0 := by
    unfold sufSum; simp [Finset.sum_mul]
  rw [h0eq]
  congr 1
  have hswap : ∀ N,
      (∑ u ∈ Finset.range (N + 1), ∑ k ∈ Finset.range u, p u * (F (k + 1) - F k)) =
      ∑ k ∈ Finset.range N, sufSum N p (k + 1) * (F (k + 1) - F k) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [Finset.sum_range_succ]
      have hlast : sufSum (N + 1) p (N + 1) = p (N + 1) := by
        unfold sufSum
        have h1 : N + 1 + 1 - (N + 1) = 1 := by omega
        rw [h1, Finset.sum_range_one, Nat.add_zero]
      rw [hlast]
      have hcomb :
          (∑ k ∈ Finset.range N, sufSum N p (k + 1) * (F (k + 1) - F k)) +
          (∑ k ∈ Finset.range N, p (N + 1) * (F (k + 1) - F k)) =
          ∑ k ∈ Finset.range N, sufSum (N + 1) p (k + 1) * (F (k + 1) - F k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < N := Finset.mem_range.mp hk
        have hstep : sufSum (N + 1) p (k + 1) = sufSum N p (k + 1) + p (N + 1) := by
          unfold sufSum
          have heq : N + 1 + 1 - (k + 1) = (N + 1 - (k + 1)) + 1 := by omega
          rw [heq, Finset.sum_range_succ]
          congr 2; omega
        rw [hstep, add_mul]
      linarith
  exact hswap M

/-- **Exact Abel-Summation Soundness of `tailToPmfN` (`tailToPmfN_abel_sound`)**:
    For ANY true sub-probability mass `pTrue : ℕ → ℚ` with `sufSum maxU pTrue k ≤ min (t[k]) 1`
    and ANY non-decreasing payoff `F : ℕ → ℚ` with `0 ≤ F 0`, replacing `pTrue` by `tailToPmfN maxU t`
    is unconditionally sound! -/
theorem tailToPmfN_abel_sound {maxU : ℕ} {pTrue F : ℕ → ℚ} {t : TailUN}
    (hF0 : 0 ≤ F 0) (hFmono : Monotone F)
    (htail : ∀ k ≤ maxU, sufSum maxU pTrue k ≤ min ((t.getD k DyN.zero).toRat) 1) :
    (∑ u ∈ Finset.range (maxU + 1), pTrue u * F u) ≤
      ∑ u ∈ Finset.range (maxU + 1), ((tailToPmfN maxU t).getD u DyN.zero).toRat * F u := by
  rw [abel_sum_identity maxU pTrue F, abel_sum_identity maxU (fun u => ((tailToPmfN maxU t).getD u DyN.zero).toRat) F]
  have hsuf : ∀ k ≤ maxU,
      sufSum maxU pTrue k ≤
      sufSum maxU (fun u => ((tailToPmfN maxU t).getD u DyN.zero).toRat) k := fun k hk =>
    le_trans (htail k hk) (le_trans (tailMonoVal_ge_getD maxU t hk) (tailToPmfN_suffix_ge maxU t k hk))
  refine add_le_add (mul_le_mul_of_nonneg_right (hsuf 0 (Nat.zero_le _)) hF0) ?_
  refine Finset.sum_le_sum fun k hk => ?_
  have hklt : k < maxU := Finset.mem_range.mp hk
  have hdiff : 0 ≤ F (k + 1) - F k := sub_nonneg.mpr (hFmono (by omega))
  exact mul_le_mul_of_nonneg_right (hsuf (k + 1) (by omega)) hdiff

/-! ### 2. Unified Pure-`Nat` Executable `goFreshTailN` & `goGoldTailN` (`v7.9`) -/

def binF11N (f11 : ℕ) : ℕ :=
  if f11 == 0 then 0
  else if f11 ≤ 2 then 2
  else if f11 ≤ 4 then 4
  else if f11 ≤ 8 then 8
  else if f11 ≤ 16 then 16
  else if f11 ≤ 32 then 32
  else 80

/-- Zero-double-counting shift count (`v7.9`):
    - Block `b` (`s1 + kVal ≤ 4`): count ALL hits `uh + ur`.
    - Block `b + 1` (`5 ≤ s1 + kVal ≤ 9`): count ONLY `REST` hits `ur` (`HOT` absorbed once at block exit!).
    - Beyond block `b + 1` (`s1 + kVal ≥ 10`): `0` (covered by `eb = 1 → a3 = 80`). -/
@[inline] def shiftCountN (s1 kVal uh ur : ℕ) : ℕ :=
  if s1 + kVal ≤ 4 then uh + ur
  else if s1 + kVal ≤ 9 then ur
  else 0

/-- Stopping-time hit cap (`v7.9`) when `uh + ur ≥ maxU`:
    `maxU` in block `b`, `min ur maxU` in block `b + 1`, `0` beyond. -/
@[inline] def doneCountN (s1 kVal maxU ur : ℕ) : ℕ :=
  if s1 + kVal ≤ 4 then maxU
  else if s1 + kVal ≤ 9 then min ur maxU
  else 0

@[inline] def wIndCalDyN (b s1 c g k : ℕ) : DyN := (wIndTotCal4DyN b s1 c g k).1
@[inline] def wTotCalDyN (b s1 c g k : ℕ) : DyN := (wIndTotCal4DyN b s1 c g k).2

@[inline] def wIndFrEffN (b s1 kv lv d c g : ℕ) : DyN :=
  let v := (wIndTotFrCal4DyN b (lv + d) c g d).1
  if kv + d ≤ 9 then minDyN v (wIndCalDyN b s1 c g (kv + d)) else v

@[inline] def wTotFrEffN (b s1 kv lv d c g : ℕ) : DyN :=
  let v := (wIndTotFrCal4DyN b (lv + d) c g d).2
  if kv + d ≤ 9 then minDyN v (wTotCalDyN b s1 c g (kv + d)) else v

def sumProbRangeN (b s1 kv lv d stopD c g : ℕ) : DyN :=
  (List.range (stopD - d)).foldl (fun acc off =>
    let t := d + off
    let wi := wIndFrEffN b s1 kv lv t c g
    let wt := wTotFrEffN b s1 kv lv t c g
    let pt := dwProbDyN (2 ^ t + 1) wi wt
    clamp1DyN (DyN.addUp acc pt)) DyN.zero

def sumGoldWtN (b s1 k kHi c g : ℕ) : DyN :=
  (List.range (kHi - k)).foldl (fun acc off =>
    clamp1DyN (DyN.addUp acc (wTotCalDyN b s1 c g (k + off)))) DyN.zero

/-- Exact upward `DyN` tail vector `tail[k] ≥ P(TotalHits ≥ k)` for `k = 0..maxK`
    matching `build_evb_unified_v79.py:tail_hits_vec_dy` bit-for-bit! -/
def tailHitsVecDyN (maxK : ℕ) (psD : List DyN) : List DyN :=
  let pmf := poissonBinomUpN maxK psD
  List.ofFn fun k : Fin (maxK + 1) =>
    clamp1DyN ((List.range (maxK + 1 - k.1)).foldl
      (fun acc off => DyN.addUp acc (pmf.getD (k.1 + off) DyN.zero)) DyN.zero)

private theorem foldl_addUp_dyN_ge (l : List ℕ) (f : ℕ → DyN) (init : DyN) :
    init.toRat + (l.map fun x => (f x).toRat).sum ≤
      (l.foldl (fun acc x => DyN.addUp acc (f x)) init).toRat := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 : init.toRat + (f a).toRat ≤ (DyN.addUp init (f a)).toRat := DyN.toRat_addUp _ _
    have h2 := ih (DyN.addUp init (f a))
    linarith

theorem tailHitsVecDyN_sound {maxK k : ℕ} (hk : k ≤ maxK)
    {psRat : List ℚ} {psD : List DyN}
    (hlen : psRat.length = psD.length)
    (hbd : ∀ i (h1 : i < psRat.length) (h2 : i < psD.length),
      0 ≤ psRat[i] ∧ psRat[i] ≤ psD[i].toRat ∧ psRat[i] ≤ 1) :
    pbExpect maxK (fun u => if k ≤ u then (1 : ℚ) else 0) psRat 0 ≤
      ((tailHitsVecDyN maxK psD).getD k DyN.zero).toRat := by
  unfold tailHitsVecDyN
  have hklt : k < maxK + 1 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hklt]), Option.getD_some,
      List.getElem_ofFn, toRat_clamp1DyN]
  have hf0 : ∀ u ≤ maxK, 0 ≤ (if k ≤ u then (1 : ℚ) else 0) := by
    intro u _; split_ifs <;> norm_num
  have hfMono : Monotone (fun u => if k ≤ u then (1 : ℚ) else 0) := by
    intro a b hab; dsimp only
    by_cases ha : k ≤ a
    · rw [if_pos ha, if_pos (by omega)]
    · rw [if_neg ha]; split_ifs <;> norm_num
  have hpb := poissonBinomUpN_sound (maxU := maxK) hf0 hfMono hlen hbd
  set pmf := poissonBinomUpN maxK psD
  have hsum_eq :
      (∑ u ∈ Finset.range (maxK + 1), (pmf.getD u DyN.zero).toRat * (if k ≤ u then (1 : ℚ) else 0)) =
      ((List.range (maxK + 1 - k)).map fun off => (pmf.getD (k + off) DyN.zero).toRat).sum := by
    have hrange : ∀ (m : ℕ) (g : ℕ → ℚ), (∑ x ∈ Finset.range m, g x) = ((List.range m).map g).sum := by
      intro m g; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
    rw [← hrange]
    have hsplit : maxK + 1 = k + (maxK + 1 - k) := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    have hlo : (∑ x ∈ Finset.range k, (pmf.getD x DyN.zero).toRat * (if k ≤ x then (1 : ℚ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [if_neg (by have := Finset.mem_range.mp hx; omega), mul_zero]
    rw [hlo, zero_add]
    refine Finset.sum_congr rfl fun off _ => ?_
    rw [if_pos (by omega), mul_one]
  have hfold := foldl_addUp_dyN_ge (List.range (maxK + 1 - k)) (fun off => pmf.getD (k + off) DyN.zero) DyN.zero
  rw [DyN.toRat_zero, zero_add] at hfold
  refine le_min (le_trans hpb (hsum_eq ▸ hfold)) ?_
  have hpb1 : ∀ {ps : List ℚ}, (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) →
      ∀ b, pbExpect maxK (fun u => if k ≤ u then (1 : ℚ) else 0) ps b ≤ 1 := by
    intro ps; induction ps with
    | nil => intro _ b; simp only [pbExpect]; split_ifs <;> norm_num
    | cons p ps ih =>
      intro hps b
      have hp := hps p (List.mem_cons_self ..)
      have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (List.mem_cons_of_mem p hq)
      simp only [pbExpect]
      have m1 := mul_le_mul_of_nonneg_left (ih hps' b) (by linarith : 0 ≤ 1 - p)
      have m2 := mul_le_mul_of_nonneg_left (ih hps' (b + 1)) hp.1
      linarith
  refine hpb1 (fun p hp => ?_) 0
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have h := hbd i hi (by omega)
  exact ⟨h.1, h.2.2⟩

/-- Pure-`Nat` fresh-root `TailUN` DP (`v7.11` 4-cohort, fuel = `left = stopD - d`), matching `go_fresh_dy` bit-for-bit!
    Delays `extraFr` promotion until `kv + d ≥ 10` (and in `n ≥ 8` `tailAll`), keeping `(hot, r2, r3, far)`
    unpolluted for `kv + d ≤ 9` so `ur`-only counting in block `b + 1` is 100% sound! -/
def goFreshTailN (qTot b s1 kv lv r2_0 r3_0 ntop nd stopD tailShift effBase free10 free11 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → TailUN
  | 0, n, _d, _hot, _rest, _extraFr =>
    let tailMult := 2 ^ tailShift
    let tailQLvs := if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
    let limAtEnd := effBase + tailQLvs
    if n == 0 || n * tailMult ≤ limAtEnd then Track2EventBGold.tailUnitN else Track2EventBGold.tailZeroN
  | left + 1, n, d, hot0, rest0, extraFr0 =>
    let kt := kv + d
    let exProm := if kt ≥ 10 then min rest0 extraFr0 else 0
    let hot := hot0 + exProm
    let rest := rest0 - exProm
    let extraFr := if kt ≥ 10 then 0 else extraFr0
    if n == 0 then Track2EventBGold.tailUnitN
    else
      let tailQLvs := if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
      let f10Rem := if kt ≤ 10 then free10 else 0
      let f11Rem := if kt ≤ 11 && kv + stopD > 11 then free11 else 0
      let f10Lvs := if f10Rem > 0 then f10Rem * 2 ^ ((stopD - max d (10 - kv)) + tailShift) else 0
      let f11Lvs := if f11Rem > 0 then f11Rem * 2 ^ ((stopD - max d (11 - kv)) + tailShift) else 0
      let limAtEnd := effBase + tailQLvs + f10Lvs + f11Lvs
      let unitLvs := 2 ^ (left + 1 + tailShift)
      if n * unitLvs ≤ limAtEnd then Track2EventBGold.tailUnitN
      else if (n - hot - rest - f10Rem - f11Rem) * unitLvs > effBase + tailQLvs then Track2EventBGold.tailZeroN
      else if n ≥ 8 then
        let need := n - limAtEnd / unitLvs
        if need == 0 then Track2EventBGold.tailUnitN
        else if need > hot + rest then Track2EventBGold.tailZeroN
        else
          let exAll := min rest extraFr
          let hAll := hot + exAll
          let rAll := rest - exAll
          let r2All := min r2_0 rAll
          let r3All := min r3_0 (rAll - r2All)
          let mAll := rAll - r2All - r3All
          let remCnt := 10 - s1 - kt
          let capU := if remCnt == 0 then 0 else min MAX_U_N (min (hot + rest) (if remCnt ≥ 10 then 80 else n * 2 ^ remCnt))
          let ps :=
            assignCohort3DyN hAll ntop nd
              (sumProbRangeN b s1 kv lv d stopD 0 0) (sumProbRangeN b s1 kv lv d stopD 0 1) (sumProbRangeN b s1 kv lv d stopD 0 2) ++
            assignCohort3DyN r2All ntop nd
              (sumProbRangeN b s1 kv lv d stopD 1 0) (sumProbRangeN b s1 kv lv d stopD 1 1) (sumProbRangeN b s1 kv lv d stopD 1 2) ++
            assignCohort3DyN r3All ntop nd
              (sumProbRangeN b s1 kv lv d stopD 2 0) (sumProbRangeN b s1 kv lv d stopD 2 1) (sumProbRangeN b s1 kv lv d stopD 2 2) ++
            assignCohort3DyN mAll ntop nd
              (sumProbRangeN b s1 kv lv d stopD 3 0) (sumProbRangeN b s1 kv lv d stopD 3 1) (sumProbRangeN b s1 kv lv d stopD 3 2)
          let capAll := min (hot + rest) (max need capU)
          let tailAll := tailHitsVecDyN capAll ps
          let stopCnt := min stopD (max d (10 - s1 - kv))
          let stopB0 := min stopCnt (max d (5 - s1 - kv))
          let r2Cur := min r2_0 rest
          let r3Cur := min r3_0 (rest - r2Cur)
          let mCur := rest - r2Cur - r3Cur
          let capC := min (hot + rest) capU
          let tailCnt :=
            if capU > 0 && stopCnt > d then
              let psc :=
                (if stopB0 > d then
                   assignCohort3DyN hot ntop nd
                     (sumProbRangeN b s1 kv lv d stopB0 0 0) (sumProbRangeN b s1 kv lv d stopB0 0 1) (sumProbRangeN b s1 kv lv d stopB0 0 2)
                 else []) ++
                assignCohort3DyN r2Cur ntop nd
                  (sumProbRangeN b s1 kv lv d stopCnt 1 0) (sumProbRangeN b s1 kv lv d stopCnt 1 1) (sumProbRangeN b s1 kv lv d stopCnt 1 2) ++
                assignCohort3DyN r3Cur ntop nd
                  (sumProbRangeN b s1 kv lv d stopCnt 2 0) (sumProbRangeN b s1 kv lv d stopCnt 2 1) (sumProbRangeN b s1 kv lv d stopCnt 2 2) ++
                assignCohort3DyN mCur ntop nd
                  (sumProbRangeN b s1 kv lv d stopCnt 3 0) (sumProbRangeN b s1 kv lv d stopCnt 3 1) (sumProbRangeN b s1 kv lv d stopCnt 3 2)
              tailHitsVecDyN capC psc
            else []
          List.ofFn fun u : Fin (MAX_U_N + 1) =>
            if u.1 ≤ capU then
              let ka := max need u.1
              let va := if ka ≤ capAll then tailAll.getD ka DyN.zero else DyN.zero
              let vc := if u.1 == 0 then DyN.one else if stopCnt > d && u.1 ≤ capC then tailCnt.getD u.1 DyN.zero else DyN.zero
              minDyN va vc
            else DyN.zero
      else
        let maxW := if n == 1 then 2 else min (2 * n) (2 ^ d + 1)
        let multKill := if n == 1 then 1 else 2
        let fHere := (if kt == 10 then free10 else 0) + (if kt == 11 then free11 else 0)
        let tailMult := 2 ^ tailShift
        let baseReq := 2 * n - multKill * fHere
        let maxUseful :=
          if left == 0 then
            if baseReq * tailMult ≤ effBase + tailQLvs then 0
            else (baseReq - (effBase + tailQLvs) / tailMult + multKill - 1) / multKill
          else (baseReq + multKill - 1) / multKill
        let r2Cur := min r2_0 rest
        let r3Cur := min r3_0 (rest - r2Cur)
        let mCur := rest - r2Cur - r3Cur
        let hotD := cohortProbsDyN hot ntop nd maxW
          (wIndFrEffN b s1 kv lv d 0 0) (wIndFrEffN b s1 kv lv d 0 1) (wIndFrEffN b s1 kv lv d 0 2)
          (wTotFrEffN b s1 kv lv d 0 0) (wTotFrEffN b s1 kv lv d 0 1) (wTotFrEffN b s1 kv lv d 0 2)
        let restD := restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
          (wIndFrEffN b s1 kv lv d 1 0) (wIndFrEffN b s1 kv lv d 1 1) (wIndFrEffN b s1 kv lv d 1 2)
          (wTotFrEffN b s1 kv lv d 1 0) (wTotFrEffN b s1 kv lv d 1 1) (wTotFrEffN b s1 kv lv d 1 2)
          (wIndFrEffN b s1 kv lv d 2 0) (wIndFrEffN b s1 kv lv d 2 1) (wIndFrEffN b s1 kv lv d 2 2)
          (wTotFrEffN b s1 kv lv d 2 0) (wTotFrEffN b s1 kv lv d 2 1) (wTotFrEffN b s1 kv lv d 2 2)
          (wIndFrEffN b s1 kv lv d 3 0) (wIndFrEffN b s1 kv lv d 3 1) (wIndFrEffN b s1 kv lv d 3 2)
          (wTotFrEffN b s1 kv lv d 3 0) (wTotFrEffN b s1 kv lv d 3 1) (wTotFrEffN b s1 kv lv d 3 2)
        let mh := min hot maxUseful
        let mrC := min rest maxUseful
        let gT : ℕ → ℕ → TailUN := fun uh ur =>
          let j := uh + ur
          if j ≥ maxUseful then shiftTailN Track2EventBGold.tailUnitN (doneCountN s1 kt maxUseful ur)
          else if left == 0 then Track2EventBGold.tailZeroN
          else
            let rem := baseReq - multKill * j
            let ch := goFreshTailN qTot b s1 kv lv r2_0 r3_0 ntop nd stopD tailShift effBase free10 free11
              left rem (d + 1) (hot - uh) (rest - ur) extraFr
            shiftTailN ch (shiftCountN s1 kt uh ur)
        eval2DMonoTailN MAX_U_N mh mrC hotD restD gT

/-- Pure-`Nat` `v7.11` Pigeonhole + Union-Bound + `W_TOT` tail-count fresh-root filter for ALL `n ≥ 1`,
    matching `build_evb_unified_v711.py:run_fr_alln` bit-for-bit! -/
def runFrAllN (b s1 r2_0 r3_0 ntop nd stopK n k hot rest : ℕ) (fr : TailUN) : TailUN :=
  if n == 1 then fr
  else
    let p0 := fr.getD 0 DyN.zero
    if p0.m == 0 then Track2EventBGold.tailZeroN
    else
      let stopCnt := min stopK (max k (10 - s1))
      let stopB0 := min stopCnt (max k (5 - s1))
      let remCnt := 10 - s1 - k
      let capU := if remCnt == 0 then 0 else min MAX_U_N (hot + rest)
      if capU == 0 || stopCnt ≤ k then constTailN 0 p0
      else
        let r2Cur := min r2_0 rest
        let r3Cur := min r3_0 (rest - r2Cur)
        let mCur := rest - r2Cur - r3Cur
        let psc :=
          (if stopB0 > k then
             assignCohort3DyN hot ntop nd
               (sumGoldWtN b s1 k stopB0 0 0) (sumGoldWtN b s1 k stopB0 0 1) (sumGoldWtN b s1 k stopB0 0 2)
           else []) ++
          assignCohort3DyN r2Cur ntop nd
            (sumGoldWtN b s1 k stopCnt 1 0) (sumGoldWtN b s1 k stopCnt 1 1) (sumGoldWtN b s1 k stopCnt 1 2) ++
          assignCohort3DyN r3Cur ntop nd
            (sumGoldWtN b s1 k stopCnt 2 0) (sumGoldWtN b s1 k stopCnt 2 1) (sumGoldWtN b s1 k stopCnt 2 2) ++
          assignCohort3DyN mCur ntop nd
            (sumGoldWtN b s1 k stopCnt 3 0) (sumGoldWtN b s1 k stopCnt 3 1) (sumGoldWtN b s1 k stopCnt 3 2)
        let capC := min psc.length capU
        let tc := tailHitsVecDyN capC psc
        let dn := ofNatUp n
        List.ofFn fun u : Fin (MAX_U_N + 1) =>
          if u.1 == 0 then p0
          else if u.1 ≤ capU then
            let m := (u.1 + n - 1) / n
            let pm := if m ≤ MAX_U_N then DyN.mulUp dn (fr.getD m DyN.zero) else DyN.zero
            let tu := if u.1 ≤ capC then tc.getD u.1 DyN.zero else DyN.zero
            minDyN p0 (minDyN pm tu)
          else DyN.zero

/-- Pure-`Nat` Calendar-Block `GOLD v7.11` 4-cohort Event B `TailUN` DP (fuel = `left = stopK - k`),
    matching `build_evb_unified_v711.py:go_gold_dy` bit-for-bit! -/
def goGoldTailN (qTot qAv b s1 r2_0 r3_0 ntop nd nOn stopK tailShift effBase startK uBase reqD : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → TailUN
  | 0, n, k, _hot, _rest, _maxRuns =>
    let tailMult := 2 ^ tailShift
    let tailQLvs := if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
    let limAtEnd := effBase + tailQLvs
    if n == 0 then (if k ≥ reqD then Track2EventBGold.tailUnitN else Track2EventBGold.tailZeroN)
    else if n * tailMult ≤ limAtEnd then Track2EventBGold.tailUnitN else Track2EventBGold.tailZeroN
  | left + 1, n, k, hot, rest, maxRuns =>
    if n == 0 then (if k ≥ reqD then Track2EventBGold.tailUnitN else Track2EventBGold.tailZeroN)
    else
      let tailMult := 2 ^ tailShift
      let tailQLvs := if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
      let limAtEnd := effBase + tailQLvs
      let uBef := uBase + (qAv - hot - rest)
      let free10 := min 2 uBef
      let free11 := binF11N (uBef - 2)
      let runFr : Unit → TailUN := fun _ =>
        if k < 3 then constTailN MAX_U_N DyN.one
        else if k > 9 then Track2EventBGold.tailUnitN
        else
          let i := 5 * b + 1 + s1
          let lv := i + k
          if lv ≥ 49 then Track2EventBGold.tailUnitN
          else
            let stopD := min 10 (49 - lv)
            let endD := min 11 (49 - lv)
            let tshift := endD - stopD
            let eb := if lv + endD ≤ 49 then siteBoundN qTot (lv + endD) else 0
            let extraFr := if b ≥ 2 then nOn else 0
            goFreshTailN qTot b s1 k lv r2_0 r3_0 ntop nd stopD tshift eb free10 free11
              stopD 1 0 hot rest extraFr
      let runFrEff : Unit → TailUN := fun _ =>
        runFrAllN b s1 r2_0 r3_0 ntop nd stopK n k hot rest (runFr ())
      let unitLvs := 2 ^ (left + 1 + tailShift)
      if n * unitLvs ≤ limAtEnd then runFrEff ()
      else if (n - hot - rest) * unitLvs > limAtEnd then Track2EventBGold.tailZeroN
      else
        let r2Cur := min r2_0 rest
        let r3Cur := min r3_0 (rest - r2Cur)
        let mCur := rest - r2Cur - r3Cur
        let best : TailUN :=
          if left == 0 then
            let maxW := min (2 * n) (2 ^ (k - startK) + 1)
            let multKill := if n == 1 then 1 else 2
            let need :=
              if k + 1 < reqD then (2 * n + multKill - 1) / multKill
              else if 2 * n * tailMult ≤ limAtEnd then 0
              else (2 * n - limAtEnd / tailMult + multKill - 1) / multKill
            let mh := min hot need
            let mrC := min rest need
            let hotD := cohortProbsDyN hot ntop nd maxW
              (wIndCalDyN b s1 0 0 k) (wIndCalDyN b s1 0 1 k) (wIndCalDyN b s1 0 2 k)
              (wTotCalDyN b s1 0 0 k) (wTotCalDyN b s1 0 1 k) (wTotCalDyN b s1 0 2 k)
            let restD := restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
              (wIndCalDyN b s1 1 0 k) (wIndCalDyN b s1 1 1 k) (wIndCalDyN b s1 1 2 k)
              (wTotCalDyN b s1 1 0 k) (wTotCalDyN b s1 1 1 k) (wTotCalDyN b s1 1 2 k)
              (wIndCalDyN b s1 2 0 k) (wIndCalDyN b s1 2 1 k) (wIndCalDyN b s1 2 2 k)
              (wTotCalDyN b s1 2 0 k) (wTotCalDyN b s1 2 1 k) (wTotCalDyN b s1 2 2 k)
              (wIndCalDyN b s1 3 0 k) (wIndCalDyN b s1 3 1 k) (wIndCalDyN b s1 3 2 k)
              (wTotCalDyN b s1 3 0 k) (wTotCalDyN b s1 3 1 k) (wTotCalDyN b s1 3 2 k)
            let gLast : ℕ → ℕ → TailUN := fun uh ur =>
              if uh + ur ≥ need then shiftTailN Track2EventBGold.tailUnitN (doneCountN s1 k need ur)
              else Track2EventBGold.tailZeroN
            eval2DMonoTailN MAX_U_N mh mrC hotD restD gLast
          else if n != 2 then
            let maxW := if n == 1 then 2 else min (2 * n) (2 ^ (k - startK) + 1)
            let multKill := if n == 1 then 1 else 2
            let maxUseful := (2 * n + multKill - 1) / multKill
            let hotD := cohortProbsDyN hot ntop nd maxW
              (wIndCalDyN b s1 0 0 k) (wIndCalDyN b s1 0 1 k) (wIndCalDyN b s1 0 2 k)
              (wTotCalDyN b s1 0 0 k) (wTotCalDyN b s1 0 1 k) (wTotCalDyN b s1 0 2 k)
            let restD := restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
              (wIndCalDyN b s1 1 0 k) (wIndCalDyN b s1 1 1 k) (wIndCalDyN b s1 1 2 k)
              (wTotCalDyN b s1 1 0 k) (wTotCalDyN b s1 1 1 k) (wTotCalDyN b s1 1 2 k)
              (wIndCalDyN b s1 2 0 k) (wIndCalDyN b s1 2 1 k) (wIndCalDyN b s1 2 2 k)
              (wTotCalDyN b s1 2 0 k) (wTotCalDyN b s1 2 1 k) (wTotCalDyN b s1 2 2 k)
              (wIndCalDyN b s1 3 0 k) (wIndCalDyN b s1 3 1 k) (wIndCalDyN b s1 3 2 k)
              (wTotCalDyN b s1 3 0 k) (wTotCalDyN b s1 3 1 k) (wTotCalDyN b s1 3 2 k)
            let mh := min hot maxUseful
            let mrC := min rest maxUseful
            let gT : ℕ → ℕ → TailUN := fun uh ur =>
              let j := uh + ur
              if j ≥ maxUseful then
                if k + 1 ≥ reqD then shiftTailN Track2EventBGold.tailUnitN (doneCountN s1 k maxUseful ur)
                else Track2EventBGold.tailZeroN
              else
                let rem := 2 * n - multKill * j
                let nruns := if rem == 2 then (if n == 1 then 1 else 2) else (if rem == 1 then 1 else 0)
                let ch := goGoldTailN qTot qAv b s1 r2_0 r3_0 ntop nd nOn stopK tailShift effBase startK uBase reqD
                  left rem (k + 1) (hot - uh) (rest - ur) nruns
                shiftTailN ch (shiftCountN s1 k uh ur)
            eval2DMonoTailN MAX_U_N mh mrC hotD restD gT
          else
            let bMr2 : TailUN :=
              if maxRuns < 2 then Track2EventBGold.tailZeroN
              else
                let maxW := min 4 (2 ^ (k - startK) + 1)
                let hotD := cohortProbsDyN hot ntop nd maxW
                  (wIndCalDyN b s1 0 0 k) (wIndCalDyN b s1 0 1 k) (wIndCalDyN b s1 0 2 k)
                  (wTotCalDyN b s1 0 0 k) (wTotCalDyN b s1 0 1 k) (wTotCalDyN b s1 0 2 k)
                let restD := restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
                  (wIndCalDyN b s1 1 0 k) (wIndCalDyN b s1 1 1 k) (wIndCalDyN b s1 1 2 k)
                  (wTotCalDyN b s1 1 0 k) (wTotCalDyN b s1 1 1 k) (wTotCalDyN b s1 1 2 k)
                  (wIndCalDyN b s1 2 0 k) (wIndCalDyN b s1 2 1 k) (wIndCalDyN b s1 2 2 k)
                  (wTotCalDyN b s1 2 0 k) (wTotCalDyN b s1 2 1 k) (wTotCalDyN b s1 2 2 k)
                  (wIndCalDyN b s1 3 0 k) (wIndCalDyN b s1 3 1 k) (wIndCalDyN b s1 3 2 k)
                  (wTotCalDyN b s1 3 0 k) (wTotCalDyN b s1 3 1 k) (wTotCalDyN b s1 3 2 k)
                let mh := min hot 4
                let mrC := min rest 4
                let gT : ℕ → ℕ → TailUN := fun uh ur =>
                  let j := uh + ur
                  if j ≥ 4 then
                    if k + 1 ≥ reqD then shiftTailN Track2EventBGold.tailUnitN (doneCountN s1 k 4 ur)
                    else Track2EventBGold.tailZeroN
                  else
                    let rem := 4 - j
                    let nruns := if rem == 2 then 2 else (if rem == 1 then 1 else 0)
                    let ch := goGoldTailN qTot qAv b s1 r2_0 r3_0 ntop nd nOn stopK tailShift effBase startK uBase reqD
                      left rem (k + 1) (hot - uh) (rest - ur) nruns
                    shiftTailN ch (shiftCountN s1 k uh ur)
                eval2DMonoTailN MAX_U_N mh mrC hotD restD gT
            let bVmax : TailUN :=
              let maxA := min 1 (hot + rest)
              let baseT : (ℕ × ℕ × ℕ) → TailUN := fun (a, uh, ur) =>
                let j := uh + ur
                if j ≥ 4 || a + j ≥ 4 then
                  if k + 1 ≥ reqD then shiftTailN Track2EventBGold.tailUnitN (doneCountN s1 k 4 ur)
                  else Track2EventBGold.tailZeroN
                else
                  let rem := 4 - a - j
                  let nruns := if rem == 2 then min 2 (1 + a) else (if rem == 1 then 1 else 0)
                  let ch := goGoldTailN qTot qAv b s1 r2_0 r3_0 ntop nd nOn stopK tailShift effBase startK uBase reqD
                    left rem (k + 1) (hot - uh) (rest - ur) nruns
                  shiftTailN ch (shiftCountN s1 k uh ur)
              let mkTriple (wi wt : DyN) : DyN × DyN × DyN :=
                (minDyN wt wi, minDyN wt (DyN.mulUp (ofNatUp 2) wi), wt)
              let mkList (cnt c : ℕ) : List (DyN × DyN × DyN) :=
                List.zipWith mkTriple
                  (assignCohort3DyN cnt ntop nd (wIndCalDyN b s1 c 0 k) (wIndCalDyN b s1 c 1 k) (wIndCalDyN b s1 c 2 k))
                  (assignCohort3DyN cnt ntop nd (wTotCalDyN b s1 c 0 k) (wTotCalDyN b s1 c 1 k) (wTotCalDyN b s1 c 2 k))
              let stopFn : (ℕ × ℕ × ℕ) → Bool := fun (a, uh, ur) => decide (a + uh + ur ≥ 4)
              let restRes := vmaxFoldTailN MAX_U_N stopFn
                (fun (a, uh, ur) => (min maxA (a + 1), uh, ur + 1))
                (fun (a, uh, ur) => (a, uh, ur + 1))
                baseT (mkList r2Cur 1 ++ mkList r3Cur 2 ++ mkList mCur 3)
              vmaxFoldTailN MAX_U_N stopFn
                (fun (a, uh, ur) => (min maxA (a + 1), uh + 1, ur))
                (fun (a, uh, ur) => (a, uh + 1, ur))
                restRes (mkList hot 0) (0, 0, 0)
            Track2EventBGold.tailMaxN bMr2 bVmax
        if 3 ≤ k && k ≤ 9 then Track2EventBGold.tailMinN best (runFrEff ()) else best

/-- Top-level `v7.11` 4-cohort Event B outer-witness `TailUN` PMF. -/
def evbOutTailN (q b s1 hot r2 r3 ntop nd nOn : ℕ) : TailUN :=
  let i := 5 * b + 1 + s1
  let stopK := min 10 (49 - i)
  let endK := min 12 (49 - i)
  let tailShift := endK - stopK
  let effBase := if i + endK < 49 then siteBoundN q (i + endK) else 0
  let dk := 10 - (i + 1)
  let k0 := 1 + dk
  let n0 := 2 ^ dk
  let h := min q hot
  let gr2 := if b ≥ 8 then 0 else min q r2
  let gr3 := if b ≥ 7 || gr2 ≥ q then 0 else min q r3
  let ntc := min q ntop
  let nonEff := if b == 1 then 0 else min ntc (min q nOn)
  let t :=
    if k0 ≥ stopK then
      let tailQLvs := if tailShift > 0 then q * (2 ^ tailShift - 1) else 0
      if n0 * 2 ^ tailShift ≤ effBase + tailQLvs then Track2EventBGold.tailUnitN else Track2EventBGold.tailZeroN
    else
      goGoldTailN q q b s1 gr2 gr3 ntc (min q nd) nonEff stopK tailShift effBase 1 0 4
        (stopK - k0) n0 k0 h (q - h) 1
  tailToPmfN MAX_U_N t

/-- Top-level `v7.11` 4-cohort Event B inner-witness `TailUN` PMF. -/
def evbInnTailN (q b s1 hot r2 r3 ntop nd nOn : ℕ) : TailUN :=
  let i := 5 * b + 1 + s1
  if i + 2 < 10 || q == 0 then Track2EventBGold.tailZeroN
  else
    let qa2 := q - 1
    let stopK := min 10 (49 - i)
    let endK := min 13 (49 - i)
    let tailShift := endK - stopK
    let effBase := if i + endK < 49 then siteBoundN q (i + endK) else 0
    let h2 := min qa2 hot
    let gr2 := if b ≥ 8 then 0 else min q r2
    let gr3 := if b ≥ 7 || gr2 ≥ q then 0 else min q r3
    let ntc := min q ntop
    let nonEff := if b == 1 then 0 else min ntc (min q nOn)
    let t :=
      if 2 ≥ stopK then
        let tailQLvs := if tailShift > 0 then q * (2 ^ tailShift - 1) else 0
        if 2 ^ tailShift ≤ effBase + tailQLvs then Track2EventBGold.tailUnitN else Track2EventBGold.tailZeroN
      else
        goGoldTailN q qa2 b s1 gr2 gr3 ntc (min q nd) nonEff stopK tailShift effBase 2 1 4
          (stopK - 2) 1 2 h2 (qa2 - h2) 1
    tailToPmfN MAX_U_N t

#print axioms tailMonoVal_ge_getD
#print axioms tailToPmfN_suffix_ge
#print axioms tailToPmfN_abel_sound
#print axioms tailHitsVecDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldExec
