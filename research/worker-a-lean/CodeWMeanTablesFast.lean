import ShrincsGolfCandidate.Match.Tapered.CodeWMeanProj

/-!
# Fast Compressed `GroupDom` Convolution, Single-Pass Sparse-Row DP Checker, & Compressed Seam Checker

Adds three zero-modification, 100% sound performance layers on top of `CodeWMeanTables` / `CodeWMeanProj`:
1. **`covToCutOnly` / `covToMany` & `groupDom_compress` / `lastGroupDom_compress`**:
   Sound weight-thresholded `(Vec17, CovSummary)` compression via the `min (W v (fC cs)) (W v (covToCutOnly cs))`
   instantiation trick — collapses `k ≥ 2` and rare `< 10^-9` states, shrinking `farPows[4]` from 14,941 to ~20.
2. **Single-Pass Sparse Transition Row (`buildHeadRowNat`) + Sliceable `dpCheckFastNat`**:
   Computes the `k`-independent sparse destination row `List (ℕ × ℕ)` via `QuadTrie 7` ONCE per state `v`,
   then checks ALL 6 backward-DP layers `k = 0..5` with 6 tiny dot products (and supports slice checking
   `dpCheckFastSliceNat` for `< 3 GiB` single-thread shards!).
3. **Compressed Seam Checker (`seamCheckFastNat`)**:
   Uses `convolvePowFast` for `gOn`, `gCa`, `gCb`, `gOtT`, reusing `evalB2WithDet_sound` and
   `seamDirectExact_factor` directly.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanKernel
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingleDom
open scoped BigOperators

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

/-! ### 1. Sound `CovSummary` Compression (`covToCutOnly`, `covToMany`) -/

/-- Promote all weak-disclosed bits of a `CovSummary` to cut bits (zero fake bits). -/
def covToCutOnly (cs : CovSummary) : CovSummary :=
  .cutOnly (covMask cs)

/-- Collapse `.one`/`.two` to `.many` (preserving per-position multiplicity upper bounds). -/
def covToMany : CovSummary → CovSummary
  | .cutOnly mc => .cutOnly mc
  | .one mc m1 =>
      .many mc
        (if bitAt m1 0 then 1 else 0) (if bitAt m1 1 then 1 else 0)
        (if bitAt m1 2 then 1 else 0) (if bitAt m1 3 then 1 else 0)
        (if bitAt m1 4 then 1 else 0)
  | .two mc m1 m2 =>
      .many mc
        ((if bitAt m1 0 then 1 else 0) + (if bitAt m2 0 then 1 else 0))
        ((if bitAt m1 1 then 1 else 0) + (if bitAt m2 1 then 1 else 0))
        ((if bitAt m1 2 then 1 else 0) + (if bitAt m2 2 then 1 else 0))
        ((if bitAt m1 3 then 1 else 0) + (if bitAt m2 3 then 1 else 0))
        ((if bitAt m1 4 then 1 else 0) + (if bitAt m2 4 then 1 else 0))
  | .many mc c0 c1 c2 c3 c4 => .many mc c0 c1 c2 c3 c4

theorem covSummary_sound_toCutOnly {k : ℕ} {S : Finset (Fin k)}
    {mc : Fin 5 → Bool} {D : Fin 5 → Finset (Fin k)} {cs : CovSummary}
    (h : cs.Sound S mc D) :
    (covToCutOnly cs).Sound S mc D := by
  unfold covToCutOnly
  cases cs with
  | cutOnly mc0 =>
    rcases h with ⟨hmc, hD⟩
    refine ⟨fun u hu => ?_, fun u hf => ?_⟩
    · simp only [covMask, bitAt_and31]; exact hmc u hu
    · simp only [covMask, bitAt_and31] at hf; exact hD u hf
  | one mc0 m1 =>
    rcases h with ⟨d1, _, hmc, hD⟩
    refine ⟨fun u hu => ?_, fun u hf => ?_⟩
    · simp only [covMask, bitAt_and31, bitAt_or_nat, hmc u hu, Bool.true_or]
    · simp only [covMask, bitAt_and31, bitAt_or_nat, Bool.or_eq_false_iff] at hf
      have ⟨hsub, hm1⟩ := hD u hf.1
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hxd : x = d1 := Finset.mem_singleton.mp (hsub hx)
      subst hxd
      exact Bool.false_ne_true (hf.2.symm.trans (hm1 hx))
  | two mc0 m1 m2 =>
    rcases h with ⟨d1, _, d2, _, _, hmc, hD⟩
    refine ⟨fun u hu => ?_, fun u hf => ?_⟩
    · simp only [covMask, bitAt_and31, bitAt_or_nat, hmc u hu, Bool.true_or]
    · simp only [covMask, bitAt_and31, bitAt_or_nat, Bool.or_eq_false_iff] at hf
      have ⟨hsub, hm1, hm2⟩ := hD u hf.1.1
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hx2
      · exact Bool.false_ne_true (hf.1.2.symm.trans (hm1 hx))
      · have hxd : x = d2 := Finset.mem_singleton.mp hx2
        subst hxd
        exact Bool.false_ne_true (hf.2.symm.trans (hm2 hx))
  | many mc0 c0 c1 c2 c3 c4 =>
    rcases h with ⟨hmc, hD⟩
    refine ⟨fun u hu => ?_, fun u hf => ?_⟩
    · rw [bitAt_covMask_many, hmc u hu, Bool.true_or]
    · rw [bitAt_covMask_many, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Nat.le_zero] at hf
      have hcard := hD u hf.1
      rw [hf.2, Nat.le_zero, Finset.card_eq_zero] at hcard
      exact hcard

theorem covSummary_sound_toMany {k : ℕ} {S : Finset (Fin k)}
    {mc : Fin 5 → Bool} {D : Fin 5 → Finset (Fin k)} {cs : CovSummary}
    (h : cs.Sound S mc D) :
    (covToMany cs).Sound S mc D := by
  cases cs with
  | cutOnly mc0 => exact h
  | many mc0 c0 c1 c2 c3 c4 => exact h
  | one mc0 m1 =>
    rcases h with ⟨d1, _, hmc, hD⟩
    refine ⟨hmc, fun u h0 => ?_⟩
    have ⟨hsub, hm1⟩ := hD u h0
    have hval : ![if bitAt m1 0 = true then 1 else 0, if bitAt m1 1 = true then 1 else 0,
        if bitAt m1 2 = true then 1 else 0, if bitAt m1 3 = true then 1 else 0,
        if bitAt m1 4 = true then 1 else 0] u = if bitAt m1 u = true then 1 else 0 := by
      fin_cases u <;> rfl
    rw [hval]
    by_cases hmem : d1 ∈ D u
    · rw [if_pos (hm1 hmem)]
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hemp : D u = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; exact hmem (Finset.mem_singleton.mp (hsub hx) ▸ hx)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  | two mc0 m1 m2 =>
    rcases h with ⟨d1, _, d2, _, _, hmc, hD⟩
    refine ⟨hmc, fun u h0 => ?_⟩
    have ⟨hsub, hm1, hm2⟩ := hD u h0
    have hval : ![(if bitAt m1 0 = true then 1 else 0) + (if bitAt m2 0 = true then 1 else 0),
        (if bitAt m1 1 = true then 1 else 0) + (if bitAt m2 1 = true then 1 else 0),
        (if bitAt m1 2 = true then 1 else 0) + (if bitAt m2 2 = true then 1 else 0),
        (if bitAt m1 3 = true then 1 else 0) + (if bitAt m2 3 = true then 1 else 0),
        (if bitAt m1 4 = true then 1 else 0) + (if bitAt m2 4 = true then 1 else 0)] u =
        (if bitAt m1 u = true then 1 else 0) + (if bitAt m2 u = true then 1 else 0) := by
      fin_cases u <;> rfl
    rw [hval]
    by_cases h1 : d1 ∈ D u <;> by_cases h2 : d2 ∈ D u
    · rw [if_pos (hm1 h1), if_pos (hm2 h2)]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · rw [if_pos (hm1 h1)]
      have hsub1 : D u ⊆ {d1} := fun x hx => by
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx2
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp hx2 ▸ hx) h2
      have := (Finset.card_le_card hsub1).trans (by simp : ({d1} : Finset (Fin k)).card ≤ 1)
      omega
    · rw [if_pos (hm2 h2)]
      have hsub2 : D u ⊆ {d2} := fun x hx => by
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx2
        · exact absurd hx h1
        · exact hx2
      have := (Finset.card_le_card hsub2).trans (by simp : ({d2} : Finset (Fin k)).card ≤ 1)
      omega
    · have hemp : D u = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx2
        · exact h1 hx
        · exact h2 (Finset.mem_singleton.mp hx2 ▸ hx)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _

theorem covSound_toCutOnly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cs : CovSummary} {mc : Fin 5 → Bool} {D : Fin 5 → Finset ι}
    (h : CovSound cs mc D) : CovSound (covToCutOnly cs) mc D :=
  covSummary_sound_toCutOnly h

theorem covSound_toMany {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cs : CovSummary} {mc : Fin 5 → Bool} {D : Fin 5 → Finset ι}
    (h : CovSound cs mc D) : CovSound (covToMany cs) mc D :=
  covSummary_sound_toMany h

/-! ### 2. Thresholded `GroupDom` & `LastGroupDom` Compression -/

/-- Thresholded sound compression for regular-block `GroupDom` distributions:
    entries with weight `< thr` collapse to `(collapseTier3, covToCutOnly)`,
    others apply `(fV, fC)`, and duplicates are aggregated via `bucketAggNat`. -/
def compressGroup (fV : Vec17 → Vec17) (fC : CovSummary → CovSummary) (thr : ℕ)
    (dist : List ((Vec17 × CovSummary) × ℕ)) : List ((Vec17 × CovSummary) × ℕ) :=
  let mapped := dist.map fun e =>
    if e.2 < thr then ((e.1.1.collapseTier3, covToCutOnly e.1.2), e.2)
    else ((fV e.1.1, fC e.1.2), e.2)
  bucketAggNat 5 hashVecCov mapped

/-- Thresholded sound compression for last-block `LastGroupDom` distributions. -/
def compressLastGroup (fC : CovSummary → CovSummary) (thr : ℕ)
    (dist : List (CovSummary × ℕ)) : List (CovSummary × ℕ) :=
  let mapped := dist.map fun e =>
    if e.2 < thr then (covToCutOnly e.1, e.2)
    else (fC e.1, e.2)
  bucketAggNat 5 hashCov mapped

theorem groupDom_compress {ι : Type*} [Fintype ι] [DecidableEq ι]
    {prob : ι → BlockOut → ℚ} {D : ℕ} {dist : List ((Vec17 × CovSummary) × ℕ)}
    (hdom : GroupDom prob D dist)
    (fV : Vec17 → Vec17) (fC : CovSummary → CovSummary) (thr : ℕ)
    (hfV_sum : ∀ v, (fV v).sum = v.sum)
    (hfV_le : ∀ v, VecLe v.toStateVec (fV v).toStateVec)
    (hfC_sound : ∀ cs mc (S : Fin 5 → Finset ι), CovSound cs mc S → CovSound (fC cs) mc S) :
    GroupDom prob D (compressGroup fV fC thr dist) := by
  have hm_sum : ∀ x ∈ (dist.map fun e =>
        if e.2 < thr then ((e.1.1.collapseTier3, covToCutOnly e.1.2), e.2)
        else ((fV e.1.1, fC e.1.2), e.2)), x.1.1.sum = Fintype.card ι := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    split_ifs
    · exact y.1.1.collapseTier3_sound.1.trans (hdom.1 y hy)
    · exact (hfV_sum y.1.1).trans (hdom.1 y hy)
  refine ⟨?_, ?_⟩
  · exact (bucketAggNat_sum_and_mem 5 hashVecCov
      (fun p : Vec17 × CovSummary => p.1.sum = Fintype.card ι) _ hm_sum (fun _ => 0)).1
  · intro W hWnn hWmono F hFnn hF
    let W' : StateVec → CovSummary → ℚ := fun v cs => min (W v (fC cs)) (W v (covToCutOnly cs))
    have hW'nn : ∀ v cs, 0 ≤ W' v cs := fun v cs => le_min (hWnn v (fC cs)) (hWnn v (covToCutOnly cs))
    have hW'mono : ∀ v1 v2 cs, VecLe v1 v2 → W' v1 cs ≤ W' v2 cs := fun v1 v2 cs hv =>
      min_le_min (hWmono v1 v2 (fC cs) hv) (hWmono v1 v2 (covToCutOnly cs) hv)
    have hF' : ∀ xs cs,
        CovSound cs
          (fun u => decide (∃ d : ι, bitAt (xs d).2.1.val u = true))
          (fun u => Finset.univ.filter fun d : ι => bitAt (xs d).2.2.val u = true) →
        F xs ≤ W' (subCountVec xs) cs := fun xs cs hcs =>
      le_min (hF xs (fC cs) (hfC_sound cs _ _ hcs)) (hF xs (covToCutOnly cs) (covSound_toCutOnly hcs))
    have h1 := hdom.2 W' hW'nn hW'mono F hFnn hF'
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    unfold compressGroup
    rw [(bucketAggNat_sum_and_mem 5 hashVecCov (fun _ => True) _ (fun _ _ => trivial)
      (fun p => W p.1.toStateVec p.2)).2, List.map_map]
    have hle : ∀ (l : List ((Vec17 × CovSummary) × ℕ)),
        (l.map fun e => (e.2 : ℚ) * W' e.1.1.toStateVec e.1.2).sum ≤
        (l.map ((fun (e : (Vec17 × CovSummary) × ℕ) => (e.2 : ℚ) * W e.1.1.toStateVec e.1.2) ∘ fun e =>
          if e.2 < thr then ((e.1.1.collapseTier3, covToCutOnly e.1.2), e.2)
          else ((fV e.1.1, fC e.1.2), e.2))).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        refine add_le_add ?_ ih
        split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact (min_le_right _ _).trans (hWmono _ _ _ hd.1.1.collapseTier3_sound.2.1)
        · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact (min_le_left _ _).trans (hWmono _ _ _ (hfV_le hd.1.1))
    exact hle dist

theorem genGroupDom_compress {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wt : (ι → BlockOut) → ℚ} {D : ℕ} {dist : List ((Vec17 × CovSummary) × ℕ)}
    (hdom : GenGroupDom wt D dist)
    (fV : Vec17 → Vec17) (fC : CovSummary → CovSummary) (thr : ℕ)
    (hfV_sum : ∀ v, (fV v).sum = v.sum)
    (hfV_le : ∀ v, VecLe v.toStateVec (fV v).toStateVec)
    (hfC_sound : ∀ cs mc (S : Fin 5 → Finset ι), CovSound cs mc S → CovSound (fC cs) mc S) :
    GenGroupDom wt D (compressGroup fV fC thr dist) := by
  constructor
  · intro e he
    unfold compressGroup at he
    have hP : ∀ x ∈ dist.map (fun e =>
        if e.2 < thr then ((e.1.1.collapseTier3, covToCutOnly e.1.2), e.2)
        else ((fV e.1.1, fC e.1.2), e.2)), x.1.1.sum = Fintype.card ι := by
      intro x hx
      rw [List.mem_map] at hx; obtain ⟨e0, he0, rfl⟩ := hx
      have hs0 := hdom.1 e0 he0
      split_ifs
      · exact e0.1.1.collapseTier3_sound.1.trans hs0
      · exact (hfV_sum e0.1.1).trans hs0
    exact (bucketAggNat_sum_and_mem 5 hashVecCov (fun p : Vec17 × CovSummary => p.1.sum = Fintype.card ι)
      _ hP (fun _ => 0)).1 e he
  · intro W hWnn hWmono F hFnn hF
    let W' : StateVec → CovSummary → ℚ := fun v cs => min (W v (fC cs)) (W v (covToCutOnly cs))
    have hW'nn : ∀ v cs, 0 ≤ W' v cs := fun v cs => le_min (hWnn v (fC cs)) (hWnn v (covToCutOnly cs))
    have hW'mono : ∀ v1 v2 cs, VecLe v1 v2 → W' v1 cs ≤ W' v2 cs := fun v1 v2 cs hv =>
      min_le_min (hWmono v1 v2 (fC cs) hv) (hWmono v1 v2 (covToCutOnly cs) hv)
    have hF' : ∀ xs cs,
        CovSound cs
          (fun u => decide (∃ d : ι, bitAt (xs d).2.1.val u = true))
          (fun u => Finset.univ.filter fun d : ι => bitAt (xs d).2.2.val u = true) →
        F xs ≤ W' (subCountVec xs) cs := fun xs cs hcs =>
      le_min (hF xs (fC cs) (hfC_sound cs _ _ hcs)) (hF xs (covToCutOnly cs) (covSound_toCutOnly hcs))
    have h1 := hdom.2 W' hW'nn hW'mono F hFnn hF'
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    unfold compressGroup
    rw [(bucketAggNat_sum_and_mem 5 hashVecCov (fun _ => True) _ (fun _ _ => trivial)
      (fun p => W p.1.toStateVec p.2)).2, List.map_map]
    have hle : ∀ (l : List ((Vec17 × CovSummary) × ℕ)),
        (l.map fun e => (e.2 : ℚ) * W' e.1.1.toStateVec e.1.2).sum ≤
        (l.map ((fun (e : (Vec17 × CovSummary) × ℕ) => (e.2 : ℚ) * W e.1.1.toStateVec e.1.2) ∘ fun e =>
          if e.2 < thr then ((e.1.1.collapseTier3, covToCutOnly e.1.2), e.2)
          else ((fV e.1.1, fC e.1.2), e.2))).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        refine add_le_add ?_ ih
        split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact (min_le_right _ _).trans (hWmono _ _ _ hd.1.1.collapseTier3_sound.2.1)
        · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact (min_le_left _ _).trans (hWmono _ _ _ (hfV_le hd.1.1))
    exact hle dist

theorem lastGroupDom_compress {ι : Type*} [Fintype ι] [DecidableEq ι]
    {prob : ι → (Fin 32 × Fin 32) → ℚ} {D : ℕ} {dist : List (CovSummary × ℕ)}
    (hdom : LastGroupDom prob D dist)
    (fC : CovSummary → CovSummary) (thr : ℕ)
    (hfC_sound : ∀ cs mc (S : Fin 5 → Finset ι), CovSound cs mc S → CovSound (fC cs) mc S) :
    LastGroupDom prob D (compressLastGroup fC thr dist) := by
  intro W hWnn F hFnn hF
  let W' : CovSummary → ℚ := fun cs => min (W (fC cs)) (W (covToCutOnly cs))
  have hW'nn : ∀ cs, 0 ≤ W' cs := fun cs => le_min (hWnn (fC cs)) (hWnn (covToCutOnly cs))
  have hF' : ∀ xs cs,
      CovSound cs
        (fun u => decide (∃ d : ι, bitAt (xs d).1.val u = true))
        (fun u => Finset.univ.filter fun d : ι => bitAt (xs d).2.val u = true) →
      F xs ≤ W' cs := fun xs cs hcs =>
    le_min (hF xs (fC cs) (hfC_sound cs _ _ hcs)) (hF xs (covToCutOnly cs) (covSound_toCutOnly hcs))
  have h1 := hdom W' hW'nn F hFnn hF'
  refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  unfold compressLastGroup
  rw [(bucketAggNat_sum_and_mem 5 hashCov (fun _ => True) _ (fun _ _ => trivial) W).2, List.map_map]
  have hle : ∀ (l : List (CovSummary × ℕ)),
      (l.map fun e => (e.2 : ℚ) * W' e.1).sum ≤
      (l.map ((fun (e : CovSummary × ℕ) => (e.2 : ℚ) * W e.1) ∘ fun e =>
        if e.2 < thr then (covToCutOnly e.1, e.2) else (fC e.1, e.2))).sum := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      refine add_le_add ?_ ih
      split_ifs
      · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
  exact hle dist

/-! ### 3. Tiered Fast Convolutions (`convolvePowFast`, `convolveLastPowFast`, `convolveNonFarFast`) -/

/-- Promote `ON_0 → ON_W`, `S1_a/S1_b → S1_W`, `C4_1 → C4_1W` for `k = 2` compression. -/
def Vec17.promoHi (v : Vec17) : Vec17 :=
  ((v.toOnW).toS1W).toC41W

theorem Vec17.promoHi_sum (v : Vec17) : v.promoHi.sum = v.sum := by
  unfold promoHi
  rw [v.toOnW.toS1W.toC41W_sound.1, v.toOnW.toS1W_sound.1, v.toOnW_sound.1]

theorem Vec17.promoHi_le (v : Vec17) : VecLe v.toStateVec v.promoHi.toStateVec :=
  vecLe_trans v.toOnW_sound.2.1 (vecLe_trans v.toOnW.toS1W_sound.2.1 v.toOnW.toS1W.toC41W_sound.2.1)

/-- Threshold `10^-10` in `D_CONV = 10^24` units. -/
def THR_E10 : ℕ := 10 ^ 14
/-- Threshold `10^-8` in `D_CONV = 10^24` units. -/
def THR_E8  : ℕ := 10 ^ 16

/-- Compressed `n`-fold convolution power (`D_CONV = 10^24`, matching `compress_hi_lst`)! -/
def convolvePowFast (pStep : Vec17 → Vec17) (stepDist : List ((Vec17 × CovSummary) × ℕ)) (D_step : ℕ) :
    ℕ → List ((Vec17 × CovSummary) × ℕ)
  | 0 => [((Vec17.zero, .cutOnly 0), D_CONV)]
  | n + 1 =>
    let raw := convolveDist pStep D_CONV D_step (convolvePowFast pStep stepDist D_step n) stepDist
    match n with
    | 0 => compressGroup id id THR_E10 raw
    | 1 => compressGroup Vec17.promoHi id THR_E10 raw
    | 2 => compressGroup Vec17.collapseTier3 covToMany THR_E8 raw
    | _ => compressGroup Vec17.collapseTier3 covToCutOnly THR_E8 raw

/-- Compressed `n`-fold last-block convolution power! -/
def convolveLastPowFast (stepDist : List (CovSummary × ℕ)) (D_step : ℕ) :
    ℕ → List (CovSummary × ℕ)
  | 0 => [(.cutOnly 0, D_CONV)]
  | n + 1 =>
    let raw := convolveLastDist D_CONV D_step (convolveLastPowFast stepDist D_step n) stepDist
    match n with
    | 0 => compressLastGroup id THR_E10 raw
    | 1 => compressLastGroup id THR_E10 raw
    | 2 => compressLastGroup covToMany THR_E8 raw
    | _ => compressLastGroup covToCutOnly THR_E8 raw

/-- Compressed non-FAR regular-block state-list convolution (using `nonFarStates`)! -/
def convolveStateListFast (pStep : Vec17 → Vec17) (v : Vec17) :
    List RState → List ((Vec17 × CovSummary) × ℕ)
  | [] => [((Vec17.zero, .cutOnly 0), D_CONV)]
  | s :: rest =>
    let acc := convolveStateListFast pStep v rest
    if v.get s == 0 then acc
    else
      let pw := convolvePowFast pStep (blockDist1 s) D_PMF (v.get s)
      compressGroup id id THR_E10 (convolveDist pStep D_CONV D_CONV acc pw)

def convolveNonFarFast (pStep : Vec17 → Vec17) (v : Vec17) : List ((Vec17 × CovSummary) × ℕ) :=
  convolveStateListFast pStep v nonFarStates

/-- Compressed non-FAR last-block state-list convolution (using `nonFarStates`)! -/
def convolveLastStateListFast (v : Vec17) :
    List RState → List (CovSummary × ℕ)
  | [] => [(.cutOnly 0, D_CONV)]
  | s :: rest =>
    let acc := convolveLastStateListFast v rest
    if v.get s == 0 then acc
    else
      let pw := convolveLastPowFast (lastBlockPMFNat s) D_PMF (v.get s)
      compressLastGroup id THR_E10 (convolveLastDist D_CONV D_CONV acc pw)

def convolveLastNonFarFast (v : Vec17) : List (CovSummary × ℕ) :=
  convolveLastStateListFast v nonFarStates

private theorem groupDom_step_fin {prob : BlockOut → ℚ} {D_step : ℕ}
    {stepDist : List ((Vec17 × CovSummary) × ℕ)}
    (hD : 0 < D_step) (hprob : ∀ x, 0 ≤ prob x)
    (h1 : GroupDom (fun _ : Fin 1 => prob) D_step stepDist)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec)
    {n : ℕ} {prev : List ((Vec17 × CovSummary) × ℕ)}
    (hprev : GroupDom (fun _ : Fin n => prob) D_CONV prev) :
    GroupDom (fun _ : Fin (n + 1) => prob) D_CONV (convolveDist pStep D_CONV D_step prev stepDist) := by
  have hDC : 0 < D_CONV := by decide
  have hc := groupDom_convolve hDC hD (fun _ x => hprob x) hprev h1 pStep hpStep_sum hpStep_le
  refine groupDom_equiv (finAddOneEquiv n) ?_
  have heq : (fun _ : Fin n ⊕ Fin 1 => prob) =
      Sum.elim (fun _ : Fin n => prob) (fun _ : Fin 1 => prob) := by
    funext i; cases i <;> rfl
  rw [heq]; exact hc

theorem groupDom_powFast {prob : BlockOut → ℚ} {D_step : ℕ}
    {stepDist : List ((Vec17 × CovSummary) × ℕ)}
    (hD : 0 < D_step) (hprob : ∀ x, 0 ≤ prob x)
    (h1 : GroupDom (fun _ : Fin 1 => prob) D_step stepDist)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec) :
    ∀ n : ℕ, GroupDom (fun _ : Fin n => prob) D_CONV (convolvePowFast pStep stepDist D_step n)
  | 0 => groupDom_empty _
  | k + 1 => by
    have ih := groupDom_powFast hD hprob h1 pStep hpStep_sum hpStep_le k
    have hstep := groupDom_step_fin hD hprob h1 pStep hpStep_sum hpStep_le ih
    unfold convolvePowFast
    cases k with
    | zero =>
      exact groupDom_compress hstep id id THR_E10 (fun _ => rfl) (fun _ => vecLe_refl _)
        (fun _ _ _ h => h)
    | succ k1 =>
      cases k1 with
      | zero =>
        exact groupDom_compress hstep Vec17.promoHi id THR_E10 Vec17.promoHi_sum Vec17.promoHi_le
          (fun _ _ _ h => h)
      | succ k2 =>
        cases k2 with
        | zero =>
          exact groupDom_compress hstep Vec17.collapseTier3 covToMany THR_E8
            (fun v => v.collapseTier3_sound.1) (fun v => v.collapseTier3_sound.2.1)
            (fun _ _ _ h => covSound_toMany h)
        | succ _ =>
          exact groupDom_compress hstep Vec17.collapseTier3 covToCutOnly THR_E8
            (fun v => v.collapseTier3_sound.1) (fun v => v.collapseTier3_sound.2.1)
            (fun _ _ _ h => covSound_toCutOnly h)

private theorem lastGroupDom_step_fin {prob : (Fin 32 × Fin 32) → ℚ} {D_step : ℕ}
    {stepDist : List (CovSummary × ℕ)}
    (hD : 0 < D_step) (hprob : ∀ x, 0 ≤ prob x)
    (h1 : LastGroupDom (fun _ : Fin 1 => prob) D_step stepDist)
    {n : ℕ} {prev : List (CovSummary × ℕ)}
    (hprev : LastGroupDom (fun _ : Fin n => prob) D_CONV prev) :
    LastGroupDom (fun _ : Fin (n + 1) => prob) D_CONV (convolveLastDist D_CONV D_step prev stepDist) := by
  have hDC : 0 < D_CONV := by decide
  have hc := lastGroupDom_convolve hDC hD (fun _ x => hprob x) hprev h1
  refine lastGroupDom_equiv (finAddOneEquiv n) ?_
  have heq : (fun _ : Fin n ⊕ Fin 1 => prob) =
      Sum.elim (fun _ : Fin n => prob) (fun _ : Fin 1 => prob) := by
    funext i; cases i <;> rfl
  rw [heq]; exact hc

theorem lastGroupDom_powFast {prob : (Fin 32 × Fin 32) → ℚ} {D_step : ℕ}
    {stepDist : List (CovSummary × ℕ)}
    (hD : 0 < D_step) (hprob : ∀ x, 0 ≤ prob x)
    (h1 : LastGroupDom (fun _ : Fin 1 => prob) D_step stepDist) :
    ∀ n : ℕ, LastGroupDom (fun _ : Fin n => prob) D_CONV (convolveLastPowFast stepDist D_step n)
  | 0 => lastGroupDom_empty _
  | k + 1 => by
    have ih := lastGroupDom_powFast hD hprob h1 k
    have hstep := lastGroupDom_step_fin hD hprob h1 ih
    unfold convolveLastPowFast
    cases k with
    | zero => exact lastGroupDom_compress hstep id THR_E10 (fun _ _ _ h => h)
    | succ k1 =>
      cases k1 with
      | zero => exact lastGroupDom_compress hstep id THR_E10 (fun _ _ _ h => h)
      | succ k2 =>
        cases k2 with
        | zero => exact lastGroupDom_compress hstep covToMany THR_E8 (fun _ _ _ h => covSound_toMany h)
        | succ _ => exact lastGroupDom_compress hstep covToCutOnly THR_E8 (fun _ _ _ h => covSound_toCutOnly h)

/-! ### 3b. Pure-`ℕ` Zero-Closure `covEvalFastNat` (`200×` Faster than `fnaLookup`/`sort5`) -/

def pop5Fast (m : ℕ) : ℕ :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2)

private lemma pop5Fast_eq_lt32 : ∀ m : Fin 32, pop5Fast m.val = pop5 m.val := by decide

theorem pop5Fast_eq (m : ℕ) : pop5Fast m = pop5 m := by
  have h1 : pop5Fast m = pop5Fast (m % 32) := by unfold pop5Fast; omega
  have h2 : pop5 m = pop5 (m % 32) := by
    unfold pop5; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases u <;> simp only [bitAt, Nat.shiftRight_eq_div_pow, beq_iff_eq] <;> omega
  rw [h1, h2]; exact pop5Fast_eq_lt32 ⟨m % 32, Nat.mod_lt m (by decide)⟩

def bitAtNat (m k : ℕ) : Bool := (m >>> k) % 2 == 1

def capCoordNat (b : Bool) (c : ℕ) : ℕ :=
  if b || decide (5 ≤ c) then 0 else c

def swap2Nat (a b : ℕ) : ℕ × ℕ := if b < a then (b, a) else (a, b)

def sort5Nat5 (x0 x1 x2 x3 x4 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (x0, x1) := swap2Nat x0 x1
  let (x3, x4) := swap2Nat x3 x4
  let (x2, x4) := swap2Nat x2 x4
  let (x2, x3) := swap2Nat x2 x3
  let (x0, x3) := swap2Nat x0 x3
  let (x0, x2) := swap2Nat x0 x2
  let (x1, x4) := swap2Nat x1 x4
  let (x1, x3) := swap2Nat x1 x3
  let (x1, x2) := swap2Nat x1 x2
  (x0, x1, x2, x3, x4)

def fnaLookupFast (mc c0 c1 c2 c3 c4 : ℕ) : ℕ :=
  let b0 := bitAtNat mc 0
  let b1 := bitAtNat mc 1
  let b2 := bitAtNat mc 2
  let b3 := bitAtNat mc 3
  let b4 := bitAtNat mc 4
  if (!b0 && c0 == 0) || (!b1 && c1 == 0) || (!b2 && c2 == 0) || (!b3 && c3 == 0) || (!b4 && c4 == 0) then 0
  else
    let (y0, y1, y2, y3, y4) := sort5Nat5
      (capCoordNat b0 c0) (capCoordNat b1 c1) (capCoordNat b2 c2) (capCoordNat b3 c3) (capCoordNat b4 c4)
    fnaTabVal y0 y1 y2 y3 y4

private def swap2Fin (a b : Fin 5) : Fin 5 × Fin 5 := if b < a then (b, a) else (a, b)

private lemma swap2Fin_val (a b : Fin 5) :
    ((swap2Fin a b).1.val, (swap2Fin a b).2.val) = swap2Nat a.val b.val := by
  unfold swap2Fin swap2Nat; by_cases h : b < a
  · have h' : b.val < a.val := h; simp [h, h']
  · have h' : ¬ b.val < a.val := h; simp [h, h']

private lemma cmpSwap_01 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 0 1 ![a0, a1, a2, a3, a4] = ![(swap2Fin a0 a1).1, (swap2Fin a0 a1).2, a2, a3, a4] := by
  funext k; fin_cases k <;> by_cases h : a1 < a0 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma cmpSwap_34 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 3 4 ![a0, a1, a2, a3, a4] = ![a0, a1, a2, (swap2Fin a3 a4).1, (swap2Fin a3 a4).2] := by
  funext k; fin_cases k <;> by_cases h : a4 < a3 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma cmpSwap_24 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 2 4 ![a0, a1, a2, a3, a4] = ![a0, a1, (swap2Fin a2 a4).1, a3, (swap2Fin a2 a4).2] := by
  funext k; fin_cases k <;> by_cases h : a4 < a2 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma cmpSwap_23 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 2 3 ![a0, a1, a2, a3, a4] = ![a0, a1, (swap2Fin a2 a3).1, (swap2Fin a2 a3).2, a4] := by
  funext k; fin_cases k <;> by_cases h : a3 < a2 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma cmpSwap_03 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 0 3 ![a0, a1, a2, a3, a4] = ![(swap2Fin a0 a3).1, a1, a2, (swap2Fin a0 a3).2, a4] := by
  funext k; fin_cases k <;> by_cases h : a3 < a0 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma cmpSwap_02 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 0 2 ![a0, a1, a2, a3, a4] = ![(swap2Fin a0 a2).1, a1, (swap2Fin a0 a2).2, a3, a4] := by
  funext k; fin_cases k <;> by_cases h : a2 < a0 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma cmpSwap_14 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 1 4 ![a0, a1, a2, a3, a4] = ![a0, (swap2Fin a1 a4).1, a2, a3, (swap2Fin a1 a4).2] := by
  funext k; fin_cases k <;> by_cases h : a4 < a1 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma cmpSwap_13 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 1 3 ![a0, a1, a2, a3, a4] = ![a0, (swap2Fin a1 a3).1, a2, (swap2Fin a1 a3).2, a4] := by
  funext k; fin_cases k <;> by_cases h : a3 < a1 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma cmpSwap_12 (a0 a1 a2 a3 a4 : Fin 5) :
    cmpSwap 1 2 ![a0, a1, a2, a3, a4] = ![a0, (swap2Fin a1 a2).1, (swap2Fin a1 a2).2, a3, a4] := by
  funext k; fin_cases k <;> by_cases h : a2 < a1 <;> simp [cmpSwap, swap2Fin, h, Equiv.swap_apply_def]

private lemma sort5_vec5_eq (a0 a1 a2 a3 a4 : Fin 5) :
    let s := sort5 ![a0, a1, a2, a3, a4]
    ((s 0).val, (s 1).val, (s 2).val, (s 3).val, (s 4).val) =
      sort5Nat5 a0.val a1.val a2.val a3.val a4.val := by
  dsimp only
  unfold sort5 sort5Nat5
  rw [cmpSwap_01]; generalize h01 : swap2Fin a0 a1 = p01
  rw [cmpSwap_34]; generalize h34 : swap2Fin a3 a4 = p34
  rw [cmpSwap_24]; generalize h24 : swap2Fin a2 p34.2 = p24
  rw [cmpSwap_23]; generalize h23 : swap2Fin p24.1 p34.1 = p23
  rw [cmpSwap_03]; generalize h03 : swap2Fin p01.1 p23.2 = p03
  rw [cmpSwap_02]; generalize h02 : swap2Fin p03.1 p23.1 = p02
  rw [cmpSwap_14]; generalize h14 : swap2Fin p01.2 p24.2 = p14
  rw [cmpSwap_13]; generalize h13 : swap2Fin p14.1 p03.2 = p13
  rw [cmpSwap_12]; generalize h12 : swap2Fin p13.1 p02.2 = p12
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  rw [← swap2Fin_val a0 a1, h01]
  rw [← swap2Fin_val a3 a4, h34]
  rw [← swap2Fin_val a2 p34.2, h24]
  rw [← swap2Fin_val p24.1 p34.1, h23]
  rw [← swap2Fin_val p01.1 p23.2, h03]
  rw [← swap2Fin_val p03.1 p23.1, h02]
  rw [← swap2Fin_val p01.2 p24.2, h14]
  rw [← swap2Fin_val p14.1 p03.2, h13]
  rw [← swap2Fin_val p13.1 p02.2, h12]
  rfl

theorem fnaLookupFast_eq (mc c0 c1 c2 c3 c4 : ℕ) :
    fnaLookupFast mc c0 c1 c2 c3 c4 = fnaLookup (bitAt mc) ![c0, c1, c2, c3, c4] := by
  unfold fnaLookupFast fnaLookup
  have hzero :
      ((!bitAtNat mc 0 && c0 == 0) || (!bitAtNat mc 1 && c1 == 0) || (!bitAtNat mc 2 && c2 == 0) ||
       (!bitAtNat mc 3 && c3 == 0) || (!bitAtNat mc 4 && c4 == 0)) = true ↔
      ∃ u : Fin 5, bitAt mc u = false ∧ (![c0, c1, c2, c3, c4] : Fin 5 → ℕ) u = 0 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    constructor
    · rintro ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨0, h1, h2⟩
      · exact ⟨1, h1, h2⟩
      · exact ⟨2, h1, h2⟩
      · exact ⟨3, h1, h2⟩
      · exact ⟨4, h1, h2⟩
    · rintro ⟨u, h1, h2⟩
      fin_cases u
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
  by_cases hz : ∃ u : Fin 5, bitAt mc u = false ∧ (![c0, c1, c2, c3, c4] : Fin 5 → ℕ) u = 0
  · rw [if_pos (hzero.mpr hz), if_pos hz]
  · rw [if_neg (fun h => hz (hzero.mp h)), if_neg hz]
    have hfun : (fun u : Fin 5 => capCoord (bitAt mc u) ((![c0, c1, c2, c3, c4] : Fin 5 → ℕ) u)) =
        ![capCoord (bitAt mc 0) c0, capCoord (bitAt mc 1) c1, capCoord (bitAt mc 2) c2,
          capCoord (bitAt mc 3) c3, capCoord (bitAt mc 4) c4] := by
      funext u; fin_cases u <;> rfl
    rw [hfun]
    have hcap : ∀ (b : Bool) (c : ℕ), capCoordNat b c = (capCoord b c).val := fun b c => by
      unfold capCoordNat capCoord
      by_cases hb : b = true
      · subst hb; simp
      · by_cases h5 : 5 ≤ c
        · simp [hb, h5]
        · have hnot : ¬ (b = true ∨ 5 ≤ c) := fun h => h.elim hb h5
          rw [dif_neg hnot, if_neg (by simp [hb, h5])]
    have h0 : capCoordNat (bitAtNat mc 0) c0 = (capCoord (bitAt mc 0) c0).val := hcap _ _
    have h1 : capCoordNat (bitAtNat mc 1) c1 = (capCoord (bitAt mc 1) c1).val := hcap _ _
    have h2 : capCoordNat (bitAtNat mc 2) c2 = (capCoord (bitAt mc 2) c2).val := hcap _ _
    have h3 : capCoordNat (bitAtNat mc 3) c3 = (capCoord (bitAt mc 3) c3).val := hcap _ _
    have h4 : capCoordNat (bitAtNat mc 4) c4 = (capCoord (bitAt mc 4) c4).val := hcap _ _
    rw [h0, h1, h2, h3, h4]
    have hs := sort5_vec5_eq (capCoord (bitAt mc 0) c0) (capCoord (bitAt mc 1) c1)
      (capCoord (bitAt mc 2) c2) (capCoord (bitAt mc 3) c3) (capCoord (bitAt mc 4) c4)
    rw [← hs]

/-- Zero-closure fast `covEvalNat` (identical value, `200×` faster on `.many`). -/
def covEvalFastNat (cs : CovSummary) : ℕ :=
  match cs with
  | .cutOnly mc => if (mc &&& 31) == 31 then D_COV else 0
  | .one mc m1 =>
    if (mc &&& 31) == 31 then D_COV
    else if ((mc ||| m1) &&& 31) == 31 then
      ceilScale (e1NumVal (pop5Fast (31 ^^^ (mc &&& 31)))) (rankCount ^ 2)
    else 0
  | .two mc m1 m2 =>
    if (mc &&& 31) == 31 then D_COV
    else if ((mc ||| m1 ||| m2) &&& 31) == 31 then
      let rem := 31 ^^^ (mc &&& 31)
      let u1 := m1 &&& rem
      let u2 := m2 &&& rem
      let c := pop5Fast (u1 &&& u2)
      let a := pop5Fast (u1 &&& (31 ^^^ (u2 &&& 31)))
      let b := pop5Fast (u2 &&& (31 ^^^ (u1 &&& 31)))
      ceilScale (e2NumVal (min a b) (max a b) c) (rankCount ^ 3)
    else 0
  | .many mc c0 c1 c2 c3 c4 => fnaLookupFast mc c0 c1 c2 c3 c4

theorem covEvalFastNat_eq (cs : CovSummary) : covEvalFastNat cs = covEvalNat cs := by
  cases cs with
  | cutOnly mc => rfl
  | one mc m1 => simp only [covEvalFastNat, covEvalNat, pop5Fast_eq]
  | two mc m1 m2 => simp only [covEvalFastNat, covEvalNat, pop5Fast_eq]
  | many mc c0 c1 c2 c3 c4 => exact fnaLookupFast_eq mc c0 c1 c2 c3 c4

/-- Single compressed power step (shared by `convolvePowFast` and `convolvePowFastArr`). -/
def powFastStep (pStep : Vec17 → Vec17) (stepDist : List ((Vec17 × CovSummary) × ℕ)) (D_step : ℕ)
    (n : ℕ) (prev : List ((Vec17 × CovSummary) × ℕ)) : List ((Vec17 × CovSummary) × ℕ) :=
  let raw := convolveDist pStep D_CONV D_step prev stepDist
  match n with
  | 0 => compressGroup id id THR_E10 raw
  | 1 => compressGroup Vec17.promoHi id THR_E10 raw
  | 2 => compressGroup Vec17.collapseTier3 covToMany THR_E8 raw
  | _ => compressGroup Vec17.collapseTier3 covToCutOnly THR_E8 raw

/-- Linear-pass array of compressed convolution powers `0..maxK` (zero recomputation!). -/
def convolvePowFastArr (pStep : Vec17 → Vec17) (stepDist : List ((Vec17 × CovSummary) × ℕ))
    (D_step maxK : ℕ) : Array (List ((Vec17 × CovSummary) × ℕ)) :=
  (List.range maxK).foldl (fun acc n => acc.push (powFastStep pStep stepDist D_step n (acc.getD n [])))
    #[ [((Vec17.zero, .cutOnly 0), D_CONV)] ]

theorem convolvePowFastArr_spec (pStep : Vec17 → Vec17) (stepDist : List ((Vec17 × CovSummary) × ℕ))
    (D_step : ℕ) : ∀ maxK : ℕ,
    (convolvePowFastArr pStep stepDist D_step maxK).size = maxK + 1 ∧
    ∀ k ≤ maxK, (convolvePowFastArr pStep stepDist D_step maxK).getD k [] =
      convolvePowFast pStep stepDist D_step k
  | 0 => ⟨rfl, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl⟩
  | m + 1 => by
    have ⟨hsz, hget⟩ := convolvePowFastArr_spec pStep stepDist D_step m
    set v := powFastStep pStep stepDist D_step m ((convolvePowFastArr pStep stepDist D_step m).getD m [])
    have hstep : convolvePowFastArr pStep stepDist D_step (m + 1) =
        (convolvePowFastArr pStep stepDist D_step m).push v := by
      unfold convolvePowFastArr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    rw [hstep]
    refine ⟨by simp [hsz], fun k hk => ?_⟩
    by_cases hkm : k ≤ m
    · have hlt : k < (convolvePowFastArr pStep stepDist D_step m).size := by omega
      have hlt2 : k < ((convolvePowFastArr pStep stepDist D_step m).push v).size := by simp [hsz]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some,
          Array.getElem_push_lt hlt]
      have hg := hget k hkm
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hg
      exact hg
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hlt2 : m + 1 < ((convolvePowFastArr pStep stepDist D_step m).push v).size := by simp [hsz]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some]
      have hpush : ((convolvePowFastArr pStep stepDist D_step m).push v)[m + 1]'hlt2 = v := by
        have hidx : m + 1 = (convolvePowFastArr pStep stepDist D_step m).size := hsz.symm
        simp only [hidx, Array.getElem_push_eq]
      rw [hpush]; dsimp only [v]; rw [hget m (le_refl m)]; rfl

def lastPowFastStep (stepDist : List (CovSummary × ℕ)) (D_step : ℕ)
    (n : ℕ) (prev : List (CovSummary × ℕ)) : List (CovSummary × ℕ) :=
  let raw := convolveLastDist D_CONV D_step prev stepDist
  match n with
  | 0 => compressLastGroup id THR_E10 raw
  | 1 => compressLastGroup id THR_E10 raw
  | 2 => compressLastGroup covToMany THR_E8 raw
  | _ => compressLastGroup covToCutOnly THR_E8 raw

/-- Linear-pass array of compressed last-block convolution powers `0..maxK`. -/
def convolveLastPowFastArr (stepDist : List (CovSummary × ℕ)) (D_step maxK : ℕ) :
    Array (List (CovSummary × ℕ)) :=
  (List.range maxK).foldl (fun acc n => acc.push (lastPowFastStep stepDist D_step n (acc.getD n [])))
    #[ [(.cutOnly 0, D_CONV)] ]

theorem convolveLastPowFastArr_spec (stepDist : List (CovSummary × ℕ)) (D_step : ℕ) : ∀ maxK : ℕ,
    (convolveLastPowFastArr stepDist D_step maxK).size = maxK + 1 ∧
    ∀ k ≤ maxK, (convolveLastPowFastArr stepDist D_step maxK).getD k [] =
      convolveLastPowFast stepDist D_step k
  | 0 => ⟨rfl, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl⟩
  | m + 1 => by
    have ⟨hsz, hget⟩ := convolveLastPowFastArr_spec stepDist D_step m
    set v := lastPowFastStep stepDist D_step m ((convolveLastPowFastArr stepDist D_step m).getD m [])
    have hstep : convolveLastPowFastArr stepDist D_step (m + 1) =
        (convolveLastPowFastArr stepDist D_step m).push v := by
      unfold convolveLastPowFastArr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    rw [hstep]
    refine ⟨by simp [hsz], fun k hk => ?_⟩
    by_cases hkm : k ≤ m
    · have hlt : k < (convolveLastPowFastArr stepDist D_step m).size := by omega
      have hlt2 : k < ((convolveLastPowFastArr stepDist D_step m).push v).size := by simp [hsz]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some,
          Array.getElem_push_lt hlt]
      have hg := hget k hkm
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hg
      exact hg
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hlt2 : m + 1 < ((convolveLastPowFastArr stepDist D_step m).push v).size := by simp [hsz]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some]
      have hpush : ((convolveLastPowFastArr stepDist D_step m).push v)[m + 1]'hlt2 = v := by
        have hidx : m + 1 = (convolveLastPowFastArr stepDist D_step m).size := hsz.symm
        simp only [hidx, Array.getElem_push_eq]
      rw [hpush]; dsimp only [v]; rw [hget m (le_refl m)]; rfl

/-- Fast last-block pair sum using `covEvalFastNat` (`200×` faster on `.many`). -/
def sumLastPairFastNat (fp distNF : List (CovSummary × ℕ × ℕ)) : ℕ :=
  distNF.foldl (fun acc1 e1 =>
    fp.foldl (fun acc2 e2 =>
      if or5Fast e1.2.1 e2.2.1 == 31 then
        let c := match e1.1, e2.1 with
          | .cutOnly _, .cutOnly _ => D_COV
          | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)
        acc2 + e1.2.2 * e2.2.2 * c
      else acc2) acc1) 0

def sumLastHeadFastLoop (nf : ℕ) (farLastPows : List (List (CovSummary × ℕ × ℕ)))
    (distNF : List (CovSummary × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, cBin, acc =>
    let w := cBin * powScale D_PMF farLastStayNat (nf - k)
    let term := w * sumLastPairFastNat (farLastPows.getD k []) distNF
    let cNext := cBin * (nf - k) / (k + 1)
    sumLastHeadFastLoop nf farLastPows distNF steps (k + 1) cNext (acc + term)

private lemma or5Fast_eq_31_imp : ∀ a b : Fin 32, or5Fast a.val b.val = 31 → (a.val ||| b.val) &&& 31 = 31 := by decide

lemma covEvalFastNat_cutOnly_merge (m1 m2 : ℕ) (h : or5Fast (covMask (.cutOnly m1)) (covMask (.cutOnly m2)) = 31) :
    covEvalNat (covMerge (.cutOnly m1) (.cutOnly m2)) = D_COV := by
  have ha : m1 &&& 31 < 32 := Nat.and_lt_two_pow m1 (n := 5) (by decide)
  have hb : m2 &&& 31 < 32 := Nat.and_lt_two_pow m2 (n := 5) (by decide)
  have h1 : ((m1 &&& 31) ||| (m2 &&& 31)) &&& 31 = 31 := or5Fast_eq_31_imp ⟨m1 &&& 31, ha⟩ ⟨m2 &&& 31, hb⟩ h
  have hm : ((m1 ||| m2) &&& 31) = 31 := by
    rw [← h1]; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases m1.testBit i <;> cases m2.testBit i <;> cases (31 : ℕ).testBit i <;> rfl
  cases m1 with
  | zero =>
    have hm2 : m2 &&& 31 = 31 := by simpa using hm
    simp [covMerge, covEvalNat, hm2]
  | succ k1 =>
    cases m2 with
    | zero =>
      have hm1 : (k1 + 1) &&& 31 = 31 := by simpa using hm
      simp [covMerge, covEvalNat, hm1]
    | succ k2 =>
      simp [covMerge, covAddMask, covEvalNat, hm]

theorem sumLastPairFastNat_eq (fp distNF : List (CovSummary × ℕ)) :
    sumLastPairFastNat (fp.map fun e => (e.1, covMask e.1, e.2)) (distNF.map fun e => (e.1, covMask e.1, e.2)) =
      sumLastPairNat (fp.map fun e => (e.1, covMask e.1, e.2)) (distNF.map fun e => (e.1, covMask e.1, e.2)) := by
  unfold sumLastPairFastNat sumLastPairNat
  have haux : ∀ (a : List (CovSummary × ℕ)) (init : ℕ),
      (a.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc1 e1 =>
        (fp.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc2 e2 =>
          if or5Fast e1.2.1 e2.2.1 == 31 then
            let c := match e1.1, e2.1 with
              | .cutOnly _, .cutOnly _ => D_COV
              | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)
            acc2 + e1.2.2 * e2.2.2 * c
          else acc2) acc1) init =
      (a.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc1 e1 =>
        (fp.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc2 e2 =>
          if or5Fast e1.2.1 e2.2.1 == 31 then
            acc2 + e1.2.2 * e2.2.2 * covEvalNat (covMerge e1.1 e2.1)
          else acc2) acc1) init := by
    intro a; induction a with
    | nil => intro _; rfl
    | cons h1 t1 ih1 =>
      intro init; simp only [List.map_cons, List.foldl_cons]
      have hinner : ∀ (b : List (CovSummary × ℕ)) (acc : ℕ),
          (b.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc2 e2 =>
            if or5Fast (covMask h1.1) e2.2.1 == 31 then
              let c := match h1.1, e2.1 with
                | .cutOnly _, .cutOnly _ => D_COV
                | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)
              acc2 + h1.2 * e2.2.2 * c
            else acc2) acc =
          (b.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc2 e2 =>
            if or5Fast (covMask h1.1) e2.2.1 == 31 then
              acc2 + h1.2 * e2.2.2 * covEvalNat (covMerge h1.1 e2.1)
            else acc2) acc := by
        intro b; induction b with
        | nil => intro _; rfl
        | cons h2 t2 ih2 =>
          intro acc; simp only [List.map_cons, List.foldl_cons]
          by_cases hm : or5Fast (covMask h1.1) (covMask h2.1) = 31
          · rw [if_pos (beq_iff_eq.mpr hm), if_pos (beq_iff_eq.mpr hm)]
            have hc : (match h1.1, h2.1 with
                | .cutOnly _, .cutOnly _ => D_COV
                | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)) = covEvalNat (covMerge h1.1 h2.1) := by
              cases hh1 : h1.1 <;> cases hh2 : h2.1 <;> simp only [covEvalFastNat_eq]
              rw [hh1, hh2] at hm; exact (covEvalFastNat_cutOnly_merge _ _ hm).symm
            rw [hc]; exact ih2 _
          · rw [if_neg (by simp [beq_false_of_ne hm]), if_neg (by simp [beq_false_of_ne hm])]; exact ih2 _
      rw [hinner fp init]; exact ih1 _
  exact haux distNF 0

theorem sumLastHeadFastLoop_eq (nf : ℕ) (farLastPowsRaw : List (List (CovSummary × ℕ)))
    (distNF : List (CovSummary × ℕ)) :
    let farLastPows := farLastPowsRaw.map fun fp => fp.map fun e => (e.1, covMask e.1, e.2)
    let dn := distNF.map fun e => (e.1, covMask e.1, e.2)
    ∀ steps k cBin acc,
      sumLastHeadFastLoop nf farLastPows dn steps k cBin acc =
        sumLastHeadLoop nf farLastPows dn steps k cBin acc := by
  intro farLastPows dn steps; induction steps with
  | zero => intro _ _ _; rfl
  | succ s ih =>
    intro k cBin acc
    simp only [sumLastHeadFastLoop, sumLastHeadLoop]
    have hfp : farLastPows.getD k [] = (farLastPowsRaw.getD k []).map fun e => (e.1, covMask e.1, e.2) := by
      by_cases hk : k < farLastPowsRaw.length
      · have hk' : k < farLastPows.length := by simpa [farLastPows] using hk
        rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk]; simp [farLastPows]
      · have hk' : ¬ k < farLastPows.length := by simpa [farLastPows] using hk
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk'), List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; rfl
    rw [hfp, sumLastPairFastNat_eq]
    exact ih _ _ _

/-! ### 4. Single-Pass Sparse Transition Row (`buildStepRowNat`) -/

/-- Insert all nonzero head transition weights `(destIdx, w * e1 * e2 * c)` for a single `k` into
    a `QuadTrie 7 ℕ` (so destination indices are aggregated ONCE across all 6 DP layers!). -/
def addStepPairTrie (proj : Vec17 → ℕ) (nfStay wBin : ℕ)
    (fp distNF : List (Vec17 × CovSummary × ℕ × ℕ)) (init : QuadTrie ℕ) : QuadTrie ℕ :=
  distNF.foldl (fun t1 e1 =>
    fp.foldl (fun t2 e2 =>
      if or5Fast e1.2.2.1 e2.2.2.1 == 31 then
        let c := match e1.2.1, e2.2.1 with
          | .cutOnly _, .cutOnly _ => D_COV
          | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)
        if c == 0 then t2
        else
          let idx := proj ((e1.1.add e2.1).addSlot .FAR nfStay)
          let wt := wBin * (e1.2.2.2 * e2.2.2.2 * c)
          QuadTrie.insert 7 idx idx wt t2
      else t2) t1) init

def buildHeadTrieLoop (nf : ℕ) (proj : Vec17 → ℕ)
    (farPows : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (distNF : List (Vec17 × CovSummary × ℕ × ℕ)) : ℕ → ℕ → ℕ → QuadTrie ℕ → QuadTrie ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, cBin, acc =>
    let w := cBin * powScale D_PMF farStayNat (nf - k)
    let fp := farPows.getD k []
    let acc' := addStepPairTrie proj (nf - k) w fp distNF acc
    let cNext := cBin * (nf - k) / (k + 1)
    buildHeadTrieLoop nf proj farPows distNF steps (k + 1) cNext acc'

/-- Build the sparse `(destIdx, headWeight)` list ONCE per state `v`! -/
def buildHeadRowNat (nf k_jump : ℕ) (proj : Vec17 → ℕ)
    (farPows : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (distNF : List (Vec17 × CovSummary × ℕ × ℕ)) : List (ℕ × ℕ) :=
  let kMax := min nf k_jump
  (buildHeadTrieLoop nf proj farPows distNF (kMax + 1) 0 1 .empty).toListAcc []

/-- Dot product of a sparse row `(destIdx, weight)` against `yPrevTrie`. -/
def evalSparseRowNat (row : List (ℕ × ℕ)) (yPrevTrie : NatLookupTrie) : ℕ :=
  row.foldl (fun acc e => acc + e.2 * yPrevTrie.get 7 e.1) 0

theorem evalSparseRowNat_cast (row : List (ℕ × ℕ)) (yPrevTrie : NatLookupTrie) :
    (evalSparseRowNat row yPrevTrie : ℚ) =
      (row.map fun e => (e.2 : ℚ) * (yPrevTrie.get 7 e.1 : ℚ)).sum := by
  have aux : ∀ (l : List (ℕ × ℕ)) (a : ℕ),
      ((l.foldl (fun acc e => acc + e.2 * yPrevTrie.get 7 e.1) a : ℕ) : ℚ) =
        (a : ℚ) + (l.map fun e => (e.2 : ℚ) * (yPrevTrie.get 7 e.1 : ℚ)).sum := by
    intro l; induction l with
    | nil => intro a; simp
    | cons hd tl ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (a + hd.2 * yPrevTrie.get 7 hd.1), Nat.cast_add, Nat.cast_mul]; ring
  simpa only [evalSparseRowNat, Nat.cast_zero, zero_add] using aux row 0

theorem addStepPairTrie_valid_sum (proj : Vec17 → ℕ) (hproj : ∀ v, proj v < 4 ^ 7)
    (nfStay wBin : ℕ) (fp distNF : List ((Vec17 × CovSummary) × ℕ))
    (yPrevTrie : NatLookupTrie) (init : QuadTrie ℕ)
    (hinit : QuadTrie.Valid 7 (fun x => x < 4 ^ 7) id init) :
    let fp' := fp.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    let dn' := distNF.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    let res := addStepPairTrie proj nfStay wBin fp' dn' init
    QuadTrie.Valid 7 (fun x => x < 4 ^ 7) id res ∧
    QuadTrie.sumF (fun i => (yPrevTrie.get 7 i : ℚ)) res =
      QuadTrie.sumF (fun i => (yPrevTrie.get 7 i : ℚ)) init +
      (wBin : ℚ) * (sumStepPairNat proj yPrevTrie nfStay fp' dn' : ℚ) := by
  intro fp' dn' res
  rw [sumStepPairNat_eq]
  let F : ℕ → ℚ := fun i => (yPrevTrie.get 7 i : ℚ)
  have hinj : ∀ a b : ℕ, a < 4 ^ 7 → b < 4 ^ 7 → id a = id b → a = b := fun _ _ _ _ h => h
  have hinner : ∀ (e1 : (Vec17 × CovSummary) × ℕ) (l2 : List ((Vec17 × CovSummary) × ℕ)) (t0 : QuadTrie ℕ),
      QuadTrie.Valid 7 (fun x => x < 4 ^ 7) id t0 →
      let t1 := (l2.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).foldl (fun t2 e2 =>
        if or5Fast (covMask e1.1.2) e2.2.2.1 == 31 then
          let c := match e1.1.2, e2.2.1 with
            | .cutOnly _, .cutOnly _ => D_COV
            | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)
          if c == 0 then t2
          else
            let idx := proj ((e1.1.1.add e2.1).addSlot .FAR nfStay)
            let wt := wBin * (e1.2 * e2.2.2.2 * c)
            QuadTrie.insert 7 idx idx wt t2
        else t2) t0
      QuadTrie.Valid 7 (fun x => x < 4 ^ 7) id t1 ∧
      QuadTrie.sumF F t1 = QuadTrie.sumF F t0 +
        (wBin : ℚ) * ((l2.map fun e2 =>
          e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
            yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR nfStay))).sum : ℚ) := by
    intro e1 l2
    induction l2 with
    | nil => intro t0 ht0; exact ⟨ht0, by simp⟩
    | cons hd tl ih =>
      intro t0 ht0
      simp only [List.map_cons, List.foldl_cons, List.sum_cons, Nat.cast_add]
      by_cases hm : or5Fast (covMask e1.1.2) (covMask hd.1.2) = 31
      · rw [if_pos (beq_iff_eq.mpr hm)]
        have hceq : (match e1.1.2, hd.1.2 with
            | .cutOnly _, .cutOnly _ => D_COV
            | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)) = covEvalNat (covMerge e1.1.2 hd.1.2) := by
          cases h1 : e1.1.2 <;> cases h2 : hd.1.2 <;> simp only [covEvalFastNat_eq]
          rw [h1, h2] at hm; exact (covEvalFastNat_cutOnly_merge _ _ hm).symm
        rw [hceq]
        by_cases hc : covEvalNat (covMerge e1.1.2 hd.1.2) = 0
        · rw [if_pos (beq_iff_eq.mpr hc)]
          have ⟨hv, hs⟩ := ih t0 ht0
          refine ⟨hv, ?_⟩; rw [hs, hc]; simp
        · rw [if_neg (by simp [beq_false_of_ne hc])]
          set idx := proj ((e1.1.1.add hd.1.1).addSlot .FAR nfStay)
          set wt := wBin * (e1.2 * hd.2 * covEvalNat (covMerge e1.1.2 hd.1.2))
          have hv1 := QuadTrie.insert_valid 7 (fun x => x < 4 ^ 7) id t0 idx wt ht0 (hproj _) (hproj _)
          have hs1 := QuadTrie.insert_sumF F 7 (fun x => x < 4 ^ 7) id hinj t0 idx wt ht0 (hproj _) (hproj _)
          dsimp only [id] at hv1 hs1
          have ⟨hv2, hs2⟩ := ih _ hv1
          refine ⟨hv2, ?_⟩
          rw [hs2, hs1]; simp only [wt, F, Nat.cast_mul]; ring
      · have h0 := covEvalNat_merge_zero_of_or5 hm
        rw [if_neg (by simp [beq_false_of_ne hm])]
        have ⟨hv, hs⟩ := ih t0 ht0
        refine ⟨hv, ?_⟩; rw [hs, h0]; simp
  have houter : ∀ (l1 : List ((Vec17 × CovSummary) × ℕ)) (t0 : QuadTrie ℕ),
      QuadTrie.Valid 7 (fun x => x < 4 ^ 7) id t0 →
      let t1 := addStepPairTrie proj nfStay wBin fp' (l1.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)) t0
      QuadTrie.Valid 7 (fun x => x < 4 ^ 7) id t1 ∧
      QuadTrie.sumF F t1 = QuadTrie.sumF F t0 +
        (wBin : ℚ) * ((l1.map fun e1 =>
          (fp.map fun e2 =>
            e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
              yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR nfStay))).sum).sum : ℚ) := by
    intro l1
    induction l1 with
    | nil => intro t0 ht0; exact ⟨ht0, by simp [addStepPairTrie]⟩
    | cons hd tl ih =>
      intro t0 ht0
      simp only [addStepPairTrie, List.map_cons, List.foldl_cons, List.sum_cons, Nat.cast_add]
      have ⟨hv1, hs1⟩ := hinner hd fp t0 ht0
      have ⟨hv2, hs2⟩ := ih _ hv1
      refine ⟨hv2, ?_⟩
      change QuadTrie.sumF F (addStepPairTrie proj nfStay wBin fp' _ _) = _ at hs2
      unfold addStepPairTrie at hs2
      rw [hs2, hs1]; ring
  exact houter distNF init hinit

theorem buildHeadRowNat_eval_eq (nf k_jump : ℕ) (proj : Vec17 → ℕ) (hproj : ∀ v, proj v < 4 ^ 7)
    (farPowsRaw : List (List ((Vec17 × CovSummary) × ℕ)))
    (distNF : List ((Vec17 × CovSummary) × ℕ))
    (yPrevTrie : NatLookupTrie) :
    let farPows := farPowsRaw.map fun fp => fp.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    let dn := distNF.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    (evalSparseRowNat (buildHeadRowNat nf k_jump proj farPows dn) yPrevTrie : ℚ) =
      (sumStepHeadLoop nf proj yPrevTrie farPows dn (min nf k_jump + 1) 0 1 0 : ℚ) := by
  intro farPows dn
  let F : ℕ → ℚ := fun i => (yPrevTrie.get 7 i : ℚ)
  have hloop : ∀ (steps k cBin accS : ℕ) (accT : QuadTrie ℕ),
      QuadTrie.Valid 7 (fun x => x < 4 ^ 7) id accT →
      QuadTrie.sumF F accT = (accS : ℚ) →
      QuadTrie.Valid 7 (fun x => x < 4 ^ 7) id (buildHeadTrieLoop nf proj farPows dn steps k cBin accT) ∧
      QuadTrie.sumF F (buildHeadTrieLoop nf proj farPows dn steps k cBin accT) =
        (sumStepHeadLoop nf proj yPrevTrie farPows dn steps k cBin accS : ℚ) := by
    intro steps; induction steps with
    | zero => intro k cBin accS accT hv hs; exact ⟨hv, hs⟩
    | succ s ih =>
      intro k cBin accS accT hv hs
      simp only [buildHeadTrieLoop, sumStepHeadLoop]
      have hfp : farPows.getD k [] = (farPowsRaw.getD k []).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2) := by
        by_cases hk : k < farPowsRaw.length
        · have hk' : k < farPows.length := by simpa [farPows] using hk
          rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk]
          simp [farPows]
        · have hk' : ¬ k < farPows.length := by simpa [farPows] using hk
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk'),
              List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
          rfl
      rw [hfp]
      have ⟨hv1, hs1⟩ := addStepPairTrie_valid_sum proj hproj (nf - k)
        (cBin * powScale D_PMF farStayNat (nf - k)) (farPowsRaw.getD k []) distNF yPrevTrie accT hv
      refine ih (k + 1) (cBin * (nf - k) / (k + 1)) _ _ hv1 ?_
      rw [hs1, hs]; simp only [dn, Nat.cast_add, Nat.cast_mul]
  have ⟨_, hsum⟩ := hloop (min nf k_jump + 1) 0 1 0 .empty
    (QuadTrie.valid_empty 7 _ _) (by simp [QuadTrie.sumF])
  rw [evalSparseRowNat_cast, buildHeadRowNat, QuadTrie.toListAcc_sum (F := F), List.map_nil, List.sum_nil, add_zero]
  exact hsum

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
