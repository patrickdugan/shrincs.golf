import ShrincsGolfCandidate.Match.Tapered.CodeWMean

/-!
# Exact 32-Subset Inclusion-Exclusion, Extended `Fna` (`c ≤ 10`), and Exact `J0/J1` / `E3` Foundation

Proves:
1. `avgK_cdf5_eq_ie`: Exact inclusion-exclusion identity expressing
   `avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ))`
   as a finite sum over `w : Fin rankCount` and `S : Finset (Fin 5)` of
   `(-1)^|S| * ∏ d : Fin k, ltMaskCnt w (S.filter fun u => d ∈ D u) / rankCount`.
2. `pUpExt`, `pUpExt_spec`, `fnaExtNat_sound`: Extends `CodeWMean.Fna` integer-ceiling
   evaluation from `c ≤ 4` to `c ≤ 10` using `CodeWMean.cdf5_avgK_le_Fna` + `wordProdDP`
   (eliminating the `2.15×` `c ≥ 5` cliff!).
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open scoped BigOperators

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

/-! ### 1. Exact 32-Subset Inclusion-Exclusion (`avgK_cdf5_eq_ie`) -/

/-- Number of words `x : Fin rankCount` strictly below `w` on every coordinate `u ∈ M`. -/
def ltMaskCnt (w : Fin rankCount) (M : Finset (Fin 5)) : ℕ :=
  (Finset.univ.filter fun x : Fin rankCount => ∀ u ∈ M, wordVec x u < wordVec w u).card

/-- Exact `cdf5 (blockHeight mc D X)` written as `∑ w, ∏ u, (1 - miss_u)`. -/
theorem cdf5_blockHeight_eq_sum_prod {k : ℕ} (mc : Fin 5 → Bool)
    (D : Fin 5 → Finset (Fin k)) (X : Fin k → Fin 5 → Fin 7) :
    (cdf5 (blockHeight mc D X) : ℚ) =
      ∑ w : Fin rankCount, ∏ u : Fin 5,
        (1 - if mc u = false ∧ ∀ d ∈ D u, X d u < wordVec w u then (1 : ℚ) else 0) := by
  unfold cdf5
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hiff : below (blockHeight mc D X) w ↔
      ∀ u : Fin 5, mc u = true ∨ ∃ d ∈ D u, wordVec w u ≤ X d u := by
    unfold below blockHeight wordVec
    refine forall_congr' fun u => ?_
    cases hm : mc u
    · simp only [Bool.false_eq_true, false_or, if_false]
      rw [Nat.lt_iff_add_one_le, Finset.le_sup_iff (Nat.succ_pos _)]
      exact exists_congr fun d => and_congr_right fun _ => Nat.succ_le_succ_iff
    · simp only [true_or, iff_true, if_true]
      exact ((Route.unrank w).getD u.val 0).isLt
  by_cases hb : below (blockHeight mc D X) w
  · rw [if_pos hb, Nat.cast_one]; symm
    refine Finset.prod_eq_one fun u _ => ?_
    have hnot : ¬ (mc u = false ∧ ∀ d ∈ D u, X d u < wordVec w u) := by
      rintro ⟨hm, hall⟩
      rcases (hiff.mp hb) u with h1 | ⟨d, hd, hle⟩
      · rw [hm] at h1; cases h1
      · exact not_lt_of_ge hle (hall d hd)
    rw [if_neg hnot, sub_zero]
  · rw [if_neg hb, Nat.cast_zero]; symm
    have hex : ∃ u : Fin 5, mc u = false ∧ ∀ d ∈ D u, X d u < wordVec w u := by
      rw [hiff] at hb; push Not at hb
      obtain ⟨u, hm, hall⟩ := hb
      exact ⟨u, Bool.eq_false_iff.mpr hm, fun d hd => hall d hd⟩
    obtain ⟨u0, hu0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ u0) ?_
    rw [if_pos hu0, sub_self]

/-- Helper: expanding `∏ u ∈ s, (1 - a u) = ∑ S ∈ s.powerset, (-1)^|S| * ∏ u ∈ S, a u`. -/
private theorem prod_one_sub_eq_sum {α : Type*} [DecidableEq α] (s : Finset α) (a : α → ℚ) :
    ∏ u ∈ s, (1 - a u) = ∑ S ∈ s.powerset, (-1 : ℚ) ^ S.card * ∏ u ∈ S, a u := by
  have h1 : ∀ u, (1 : ℚ) - a u = (-a u) + 1 := fun u => by ring
  simp_rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one]
  have hneg : ∏ u ∈ S, (-a u) = (-1 : ℚ) ^ S.card * ∏ u ∈ S, a u := by
    have : ∀ u, -a u = (-1 : ℚ) * a u := fun u => by ring
    simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const]
  exact hneg

/-- Universal exact 32-subset inclusion-exclusion identity for `avgK` of `cdf5 (blockHeight ...)`. -/
theorem avgK_cdf5_eq_ie (k : ℕ) (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k)) :
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) =
      (∑ w : Fin rankCount, ∑ S : Finset (Fin 5),
        if ∀ u ∈ S, mc u = false then
          (-1 : ℚ) ^ S.card *
            ∏ d : Fin k, (ltMaskCnt w (S.filter fun u => d ∈ D u) : ℚ) / (rankCount : ℚ)
        else 0) / (rankCount : ℚ) := by
  have hrk : (rankCount : ℚ) ≠ 0 := by decide
  have hrk_pow : ((rankCount : ℚ) ^ k) ≠ 0 := pow_ne_zero k hrk
  simp_rw [cdf5_blockHeight_eq_sum_prod]
  unfold avgK
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), div_right_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp_rw [prod_one_sub_eq_sum]
  have hpow : (Finset.univ : Finset (Fin 5)).powerset = (Finset.univ : Finset (Finset (Fin 5))) := by
    ext S; simp
  simp_rw [hpow]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Fin rankCount)))
      (t := (Finset.univ : Finset (Finset (Fin 5)))), Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hmc : ∀ u ∈ S, mc u = false
  · rw [if_pos hmc]
    have hprod_fact : ∀ x : Fin k → Fin rankCount,
        (∏ u ∈ S, if mc u = false ∧ ∀ d ∈ D u, wordVec (x d) u < wordVec w u then (1 : ℚ) else 0) =
        ∏ d : Fin k, if ∀ u ∈ S.filter (fun u => d ∈ D u), wordVec (x d) u < wordVec w u then (1 : ℚ) else 0 := by
      intro x
      by_cases hall : ∀ u ∈ S, ∀ d ∈ D u, wordVec (x d) u < wordVec w u
      · rw [Finset.prod_eq_one (fun u hu => by rw [if_pos ⟨hmc u hu, hall u hu⟩]),
            Finset.prod_eq_one (fun d _ => by
              rw [if_pos fun u hu => hall u (Finset.mem_filter.mp hu).1 d (Finset.mem_filter.mp hu).2])]
      · push Not at hall
        obtain ⟨u0, hu0, d0, hd0, hge⟩ := hall
        have hL : (∏ u ∈ S, if mc u = false ∧ ∀ d ∈ D u, wordVec (x d) u < wordVec w u then (1 : ℚ) else 0) = 0 :=
          Finset.prod_eq_zero hu0 (if_neg fun h => not_lt_of_ge hge (h.2 d0 hd0))
        have hR : (∏ d : Fin k, if ∀ u ∈ S.filter (fun u => d ∈ D u), wordVec (x d) u < wordVec w u then (1 : ℚ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ d0)
            (if_neg fun h => not_lt_of_ge hge (h u0 (Finset.mem_filter.mpr ⟨hu0, hd0⟩)))
        rw [hL, hR]
    simp_rw [hprod_fact, ← Finset.mul_sum, mul_div_assoc]
    congr 1
    let g : Fin k → Fin rankCount → ℚ := fun d y =>
      if ∀ u ∈ S.filter (fun u => d ∈ D u), wordVec y u < wordVec w u then (1 : ℚ) else 0
    have hps : ∑ x : Fin k → Fin rankCount, ∏ d : Fin k, g d (x d) =
        ∏ d : Fin k, ∑ y : Fin rankCount, g d y := (Fintype.prod_sum g).symm
    change (∑ x : Fin k → Fin rankCount, ∏ d : Fin k, g d (x d)) / (rankCount : ℚ) ^ k = _
    rw [hps, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun d _ => ?_
    unfold ltMaskCnt g
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  · rw [if_neg hmc]
    push Not at hmc
    obtain ⟨u0, hu0, hm0⟩ := hmc
    have h0 : ∀ x : Fin k → Fin rankCount,
        (-1 : ℚ) ^ S.card *
          (∏ u ∈ S, if mc u = false ∧ ∀ d ∈ D u, wordVec (x d) u < wordVec w u then (1 : ℚ) else 0) = 0 := by
      intro x
      rw [Finset.prod_eq_zero hu0 (if_neg fun h => hm0 h.1), mul_zero]
    simp [h0]

/-- Exact 5-step DP evaluation of `ltMaskCnt w M` via `CodeWMean.sum_rankCount_prod_eq_DP`! -/
def ltMaskDP (v : Fin 5 → Fin 7) (M : Finset (Fin 5)) : ℕ :=
  (wordProdDP 5 (fun u a => if u ∈ M then (if a < v u then 1 else 0) else 1)).getD 12 0

theorem ltMaskCnt_eq_dp (w : Fin rankCount) (M : Finset (Fin 5)) :
    ltMaskCnt w M = ltMaskDP (wordVec w) M := by
  unfold ltMaskCnt ltMaskDP
  rw [← sum_rankCount_prod_eq_DP, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hall : ∀ u ∈ M, wordVec x u < wordVec w u
  · rw [if_pos hall]; symm
    refine Finset.prod_eq_one fun u _ => ?_
    by_cases hu : u ∈ M
    · rw [if_pos hu, if_pos (hall u hu)]
    · rw [if_neg hu]
  · rw [if_neg hall]; symm
    push Not at hall; obtain ⟨u0, hu0, hge⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ u0) ?_
    rw [if_pos hu0, if_neg (not_lt_of_ge hge)]

/-- `ltMaskDP` evaluated directly on a 5-tuple of bounds `Fin 5 → Fin 8` (where `7` = unconstrained!). -/
def ltBoundDP (b : Fin 5 → Fin 8) : ℕ :=
  (wordProdDP 5 (fun u a => if a.val < (b u).val then 1 else 0)).getD 12 0

theorem ltMaskDP_eq_ltBoundDP (v : Fin 5 → Fin 7) (M : Finset (Fin 5)) :
    ltMaskDP v M = ltBoundDP (fun u => if u ∈ M then ⟨(v u).val, by omega⟩ else ⟨7, by decide⟩) := by
  unfold ltMaskDP ltBoundDP
  refine congrArg (fun l => l.getD 12 0) (congrArg (wordProdDP 5) ?_)
  funext u a
  by_cases hu : u ∈ M
  · simp only [hu, ↓reduceIte]; rfl
  · simp [hu, a.isLt]

/-- `ltBoundDP` is invariant under coordinate permutations `σ : Equiv.Perm (Fin 5)`! -/
theorem ltBoundDP_perm (σ : Equiv.Perm (Fin 5)) (b : Fin 5 → Fin 8) :
    ltBoundDP (b ∘ σ) = ltBoundDP b := by
  unfold ltBoundDP
  rw [wordProdDP_getD 5 _ 12 le_rfl, wordProdDP_getD 5 _ 12 le_rfl]
  have hq : ((∑ v ∈ wordSet 5 12, ∏ u : Fin 5, if (v u).val < (b (σ u)).val then (1 : ℕ) else 0 : ℕ) : ℚ) =
      ((∑ v ∈ wordSet 5 12, ∏ u : Fin 5, if (v u).val < (b u).val then (1 : ℕ) else 0 : ℕ) : ℚ) := by
    simp only [Nat.cast_sum, Nat.cast_prod, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← sum_wordSet_perm σ.symm (fun v => ∏ u : Fin 5, if (v u).val < (b u).val then (1 : ℚ) else 0)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.prod_comp σ.symm (fun u => if (v u).val < (b (σ u)).val then (1 : ℚ) else 0)]
    refine Finset.prod_congr rfl fun u _ => by simp
  exact_mod_cast hq

/-! ### 2. Extended `Fna` (`c ≤ 10`) Using `CodeWMean.cdf5_avgK_le_Fna` + `wordProdDP` -/

/-- Upper-bound table for coordinate coverage probability, scaled by `100000`, for `c ∈ {0..10}`.
    `k = 0` denotes a `cut` coordinate (probability `1`). -/
def pUpExt (k : Fin 11) (h : Fin 7) : ℕ :=
  match k.val, h.val with
  | 0, _ => 100000
  | 1, 0 => 100000 | 1, 1 => 80589 | 1, 2 => 61765 | 1, 3 => 44454 | 1, 4 => 29328 | 1, 5 => 16807 | 1, 6 => 7059
  | 2, 0 => 100000 | 2, 1 => 96232 | 2, 2 => 85381 | 2, 3 => 69147 | 2, 4 => 50055 | 2, 5 => 30789 | 2, 6 => 13620
  | 3, 0 => 100000 | 3, 1 => 99269 | 3, 2 => 94411 | 3, 3 => 82862 | 3, 4 => 64703 | 3, 5 => 42421 | 3, 6 => 19717
  | 4, 0 => 100000 | 4, 1 => 99859 | 4, 2 => 97863 | 4, 3 => 90481 | 4, 4 => 75055 | 4, 5 => 52099 | 4, 6 => 25384
  | 5, 0 => 100000 | 5, 1 => 99973 | 5, 2 => 99183 | 5, 3 => 94713 | 5, 4 => 82371 | 5, 5 => 60149 | 5, 6 => 30651
  | 6, 0 => 100000 | 6, 1 => 99995 | 6, 2 => 99688 | 6, 3 => 97063 | 6, 4 => 87541 | 6, 5 => 66847 | 6, 6 => 35547
  | 7, 0 => 100000 | 7, 1 => 99999 | 7, 2 => 99881 | 7, 3 => 98369 | 7, 4 => 91195 | 7, 5 => 72419 | 7, 6 => 40096
  | 8, 0 => 100000 | 8, 1 => 100000 | 8, 2 => 99955 | 8, 3 => 99094 | 8, 4 => 93778 | 8, 5 => 77055 | 8, 6 => 44325
  | 9, 0 => 100000 | 9, 1 => 100000 | 9, 2 => 99983 | 9, 3 => 99497 | 9, 4 => 95603 | 9, 5 => 80911 | 9, 6 => 48255
  | 10, 0 => 100000 | 10, 1 => 100000 | 10, 2 => 99994 | 10, 3 => 99721 | 10, 4 => 96892 | 10, 5 => 84119 | 10, 6 => 51908
  | _, _ => 100000

theorem pUpExt_spec (k : Fin 11) (h : Fin 7) :
    (if k.val = 0 then (1 : ℚ) else naCoordProb h k.val) ≤ (pUpExt k h : ℚ) / 100000 := by
  unfold naCoordProb
  have htc : tailCnt h = match h.val with
      | 0 => 1190 | 1 => 959 | 2 => 735 | 3 => 529 | 4 => 349 | 5 => 200 | _ => 84 := by
    have hv := tailCnt_vals
    fin_cases h <;> simp_all [tailCnt_vals]
  rw [htc]
  fin_cases k <;> fin_cases h <;> norm_num [pUpExt, rankCount]

/-- Exact `wordProdDP 5` integer upper bound for `Fna mc cnts` scaled by `10^9` (`D_COV`),
    working for ALL `c_u ∈ {0..10}` (and `≥ 11` treated as cut)! -/
def fnaExtNat (mc : Fin 5 → Bool) (cnts : Fin 5 → ℕ) : ℕ :=
  if (List.finRange 5).any (fun u => !mc u && cnts u == 0) then 0
  else
    let codes : Fin 5 → Fin 11 := fun u =>
      if mc u then ⟨0, by decide⟩
      else if h : cnts u < 11 then ⟨cnts u, h⟩ else ⟨0, by decide⟩
    let dp := (wordProdDP 5 (fun u => pUpExt (codes u))).getD 12 0
    (dp * 10 ^ 9 + rankCount * (100000 ^ 5) - 1) / (rankCount * (100000 ^ 5))

theorem Fna_le_fnaExtNat (mc : Fin 5 → Bool) (cnts : Fin 5 → ℕ) :
    Fna mc cnts ≤ (fnaExtNat mc cnts : ℚ) / (10 ^ 9 : ℚ) := by
  unfold fnaExtNat
  by_cases hzero : (List.finRange 5).any (fun u => !mc u && cnts u == 0) = true
  · rw [if_pos hzero, Nat.cast_zero, zero_div]
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hzero
    obtain ⟨u0, _, hm0, hc0⟩ := hzero
    unfold Fna
    have h0 : ∀ w : Fin rankCount,
        (∏ u : Fin 5, if mc u then (1 : ℚ) else naCoordProb (wordVec w u) (cnts u)) = 0 := fun w =>
      Finset.prod_eq_zero (Finset.mem_univ u0) (by rw [hm0, hc0]; simp [naCoordProb_zero])
    simp [h0]
  · rw [if_neg hzero]
    let codes : Fin 5 → Fin 11 := fun u =>
      if mc u then ⟨0, by decide⟩
      else if h : cnts u < 11 then ⟨cnts u, h⟩ else ⟨0, by decide⟩
    have hpt : ∀ w : Fin rankCount,
        (∏ u : Fin 5, if mc u then (1 : ℚ) else naCoordProb (wordVec w u) (cnts u)) ≤
        (∏ u : Fin 5, (pUpExt (codes u) (wordVec w u) : ℚ) / 100000) := by
      intro w
      refine Finset.prod_le_prod (fun u _ => by
        cases mc u <;> simp [naCoordProb_nonneg]) fun u _ => ?_
      dsimp only [codes]
      cases hm : mc u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hlt
        · have hs := pUpExt_spec ⟨cnts u, hlt⟩ (wordVec w u)
          by_cases hc0 : cnts u = 0
          · exfalso; apply hzero
            simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
            exact ⟨u, List.mem_finRange u, hm, hc0⟩
          · simpa [hc0] using hs
        · have hs := pUpExt_spec ⟨0, by decide⟩ (wordVec w u)
          exact (naCoordProb_le_one _ _).trans (by simpa using hs)
      · simp only [↓reduceIte]
        simpa using pUpExt_spec ⟨0, by decide⟩ (wordVec w u)
    have hsum : Fna mc cnts ≤
        ((wordProdDP 5 (fun u => pUpExt (codes u))).getD 12 0 : ℚ) /
          ((rankCount * 100000 ^ 5 : ℕ) : ℚ) := by
      unfold Fna
      calc (∑ w : Fin rankCount, ∏ u : Fin 5,
              if mc u then (1 : ℚ) else naCoordProb (wordVec w u) (cnts u)) / (rankCount : ℚ)
          ≤ (∑ w : Fin rankCount, ∏ u : Fin 5, (pUpExt (codes u) (wordVec w u) : ℚ) / 100000) /
              (rankCount : ℚ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpt w) (by positivity)
        _ = (∑ w : Fin rankCount, (∏ u : Fin 5, (pUpExt (codes u) (wordVec w u) : ℚ)) / (100000 ^ 5 : ℚ)) /
              (rankCount : ℚ) := by
            congr 1; refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ((∑ w : Fin rankCount, ∏ u : Fin 5, pUpExt (codes u) (wordVec w u) : ℕ) : ℚ) /
              ((rankCount * 100000 ^ 5 : ℕ) : ℚ) := by
            rw [← Finset.sum_div, div_div]; simp only [Nat.cast_sum, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow]; ring
        _ = _ := by rw [sum_rankCount_prod_eq_DP]
    refine hsum.trans ?_
    set dp := (wordProdDP 5 (fun u => pUpExt (codes u))).getD 12 0
    set den := rankCount * 100000 ^ 5
    have hden_pos : 0 < den := by decide
    have h9_pos : (0 : ℚ) < (10 ^ 9 : ℚ) := by positivity
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hden_pos) h9_pos]
    have hceil : dp * 10 ^ 9 ≤ ((dp * 10 ^ 9 + den - 1) / den) * den := by
      have hdm := Nat.div_add_mod (dp * 10 ^ 9 + den - 1) den
      have hlt := Nat.mod_lt (dp * 10 ^ 9 + den - 1) hden_pos
      have hcomm : den * ((dp * 10 ^ 9 + den - 1) / den) = ((dp * 10 ^ 9 + den - 1) / den) * den :=
        Nat.mul_comm _ _
      omega
    exact_mod_cast hceil

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
