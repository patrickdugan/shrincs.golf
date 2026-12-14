import ShrincsGolfCandidate.Match.Tapered.CodeWMeanTablesDP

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


/-! ### 4. Exact 7-Role Multinomial Seam Factorization & Pure-`ℕ` Direct Seam Checker (`seamCheckNat`) -/

/-! #### General Weighted `GenGroupDom` & Truncated Stay/Leave Head (`jumpHeadDist`) -/

/-- General weighted `GroupDom` for an arbitrary non-negative joint weight `P : (ι → BlockOut) → ℚ`
    (enabling composition of truncated stay/leave head distributions with exact product distributions). -/
def GenGroupDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → BlockOut) → ℚ) (D : ℕ)
    (dist : List ((Vec17 × CovSummary) × ℕ)) : Prop :=
  (∀ e ∈ dist, e.1.1.sum = Fintype.card ι) ∧
  ∀ (W : StateVec → CovSummary → ℚ),
    (∀ v cs, 0 ≤ W v cs) →
    (∀ v₁ v₂ cs, VecLe v₁ v₂ → W v₁ cs ≤ W v₂ cs) →
    ∀ (F : (ι → BlockOut) → ℚ),
      (∀ xs, 0 ≤ F xs) →
      (∀ xs (cs : CovSummary),
        CovSound cs
          (fun u => decide (∃ d : ι, bitAt (xs d).2.1.val u = true))
          (fun u => Finset.univ.filter fun d : ι => bitAt (xs d).2.2.val u = true) →
        F xs ≤ W (subCountVec xs) cs) →
      ∑ xs : ι → BlockOut, P xs * F xs ≤
        ((dist.map fun e => (e.2 : ℚ) * W e.1.1.toStateVec e.1.2).sum) / (D : ℚ)

theorem groupDom_to_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {prob : ι → BlockOut → ℚ} {D : ℕ} {dist : List ((Vec17 × CovSummary) × ℕ)}
    (h : GroupDom prob D dist) :
    GenGroupDom (fun xs => ∏ d : ι, prob d (xs d)) D dist := h

theorem genGroupDom_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) {P : (ι₂ → BlockOut) → ℚ} {D : ℕ} {dist : List ((Vec17 × CovSummary) × ℕ)}
    (h : GenGroupDom (fun xs => P (fun d => xs (e.symm d))) D dist) :
    GenGroupDom P D dist := by
  refine ⟨fun x hx => (h.1 x hx).trans (Fintype.card_congr e), fun W hWnn hWmono F hFnn hF => ?_⟩
  let eF : (ι₁ → BlockOut) ≃ (ι₂ → BlockOut) := Equiv.arrowCongr e (Equiv.refl BlockOut)
  rw [← eF.sum_comp]
  refine h.2 W hWnn hWmono (fun xs => F (eF xs)) (fun _ => hFnn _) ?_
  intro xs cs hcs
  have hcnt : subCountVec (eF xs) = subCountVec xs := by
    funext s; unfold subCountVec
    refine Finset.card_bij (fun d _ => e.symm d) (fun d hd => ?_)
      (fun _ _ _ _ heq => e.symm.injective heq) (fun i hi => ?_)
    · rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, by simpa [eF] using hd.2⟩
    · rw [Finset.mem_filter] at hi
      exact ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eF] using hi.2⟩, e.symm_apply_apply i⟩
  rw [← hcnt]
  refine hF (eF xs) cs ?_
  have hre := covSound_equiv e hcs
  have hmc : (fun u => decide (∃ d : ι₁, bitAt (xs d).2.1.val u = true)) =
      fun u => decide (∃ d : ι₂, bitAt (eF xs d).2.1.val u = true) := by
    funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa [eF] using hi⟩, fun ⟨d, hd⟩ => ⟨e.symm d, by simpa [eF] using hd⟩⟩
  have hD : (fun u => (Finset.univ.filter fun d : ι₁ => bitAt (xs d).2.2.val u = true).map e.toEmbedding) =
      fun u => Finset.univ.filter fun d : ι₂ => bitAt (eF xs d).2.2.val u = true := by
    funext u; ext d; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ => by subst heq; simpa [eF] using hi,
      fun hd => ⟨e.symm d, by simpa [eF] using hd, e.apply_symm_apply d⟩⟩
  rw [hmc, hD] at hre; exact hre

theorem genGroupDom_convolve {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {P₁ : (ι₁ → BlockOut) → ℚ} {P₂ : (ι₂ → BlockOut) → ℚ} {D1 D2 : ℕ}
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hP2 : ∀ xs, 0 ≤ P₂ xs)
    {d1 d2 : List ((Vec17 × CovSummary) × ℕ)}
    (h1 : GenGroupDom P₁ D1 d1) (h2 : GenGroupDom P₂ D2 d2)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec) :
    GenGroupDom (fun xs : ι₁ ⊕ ι₂ → BlockOut => P₁ (fun a => xs (Sum.inl a)) * P₂ (fun b => xs (Sum.inr b)))
      D_CONV (convolveDist pStep D1 D2 d1 d2) := by
  have hDC : 0 < D_CONV := by decide
  have hD12 : 0 < D1 * D2 := Nat.mul_pos hD1 hD2
  have hrawP : ∀ e ∈ (d1.flatMap fun e1 => d2.map fun e2 =>
      ((pStep (e1.1.1.add e2.1.1), covMerge e1.1.2 e2.1.2), e1.2 * e2.2)),
      e.1.1.sum = Fintype.card (ι₁ ⊕ ι₂) := by
    intro e he
    rw [List.mem_flatMap] at he; obtain ⟨e1, he1, hm⟩ := he
    rw [List.mem_map] at hm; obtain ⟨e2, he2, rfl⟩ := hm
    rw [hpStep_sum, Vec17.sum_add, h1.1 e1 he1, h2.1 e2 he2, Fintype.card_sum]
  constructor
  · intro e he
    unfold convolveDist at he
    rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
    exact (bucketAggNat_sum_and_mem 5 hashVecCov
      (fun x : Vec17 × CovSummary => x.1.sum = Fintype.card (ι₁ ⊕ ι₂)) _ hrawP (fun _ => 0)).1 e0 he0
  · intro W hWnn hWmono F hFnn hF
    let eS : (ι₁ → BlockOut) × (ι₂ → BlockOut) ≃ (ι₁ ⊕ ι₂ → BlockOut) :=
      { toFun := fun p => Sum.elim p.1 p.2
        invFun := fun f => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun x => by cases x <;> rfl }
    rw [← eS.sum_comp, Fintype.sum_prod_type]
    simp only [eS, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]
    let W1 : StateVec → CovSummary → ℚ := fun v1 cs1 =>
      (d2.map fun e2 => (e2.2 : ℚ) * W (vecAdd v1 e2.1.1.toStateVec) (covMerge cs1 e2.1.2)).sum / (D2 : ℚ)
    have hW1_nn : ∀ v1 cs1, 0 ≤ W1 v1 cs1 := fun v1 cs1 =>
      div_nonneg (List.sum_nonneg fun y hy => by
        rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy
        exact mul_nonneg (Nat.cast_nonneg _) (hWnn _ _)) (Nat.cast_nonneg _)
    have hW1_mono : ∀ v1 v1' cs1, VecLe v1 v1' → W1 v1 cs1 ≤ W1 v1' cs1 := fun v1 v1' cs1 hv => by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      generalize d2 = L2
      induction L2 with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left (hWmono _ _ _ (vecLe_add_right hv _)) (Nat.cast_nonneg _)) ih
    have hF1 : ∀ (xs₁ : ι₁ → BlockOut) (cs₁ : CovSummary),
        CovSound cs₁
          (fun u => decide (∃ d : ι₁, bitAt (xs₁ d).2.1.val u = true))
          (fun u => Finset.univ.filter fun d : ι₁ => bitAt (xs₁ d).2.2.val u = true) →
        (∑ xs₂ : ι₂ → BlockOut, P₂ xs₂ * F (Sum.elim xs₁ xs₂)) ≤ W1 (subCountVec xs₁) cs₁ := by
      intro xs₁ cs₁ hcs₁
      refine h2.2 (fun v2 cs2 => W (vecAdd (subCountVec xs₁) v2) (covMerge cs₁ cs2))
        (fun _ _ => hWnn _ _) (fun _ _ _ hv => hWmono _ _ _ (vecLe_add_left _ hv))
        (fun xs₂ => F (Sum.elim xs₁ xs₂)) (fun _ => hFnn _) ?_
      intro xs₂ cs₂ hcs₂
      have hcnt : subCountVec (Sum.elim xs₁ xs₂) = vecAdd (subCountVec xs₁) (subCountVec xs₂) := by
        funext s; unfold subCountVec vecAdd
        have heq : {d : ι₁ ⊕ ι₂ // (Sum.elim xs₁ xs₂ d).1 = s} ≃
            {a : ι₁ // (xs₁ a).1 = s} ⊕ {b : ι₂ // (xs₂ b).1 = s} :=
          { toFun := fun ⟨d, hd⟩ => match d, hd with | Sum.inl a, ha => Sum.inl ⟨a, ha⟩ | Sum.inr b, hb => Sum.inr ⟨b, hb⟩
            invFun := fun x => match x with | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩ | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
            left_inv := fun ⟨d, _⟩ => by cases d <;> rfl
            right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
        dsimp only
        rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
          Fintype.card_congr heq, Fintype.card_sum]
      rw [← hcnt]
      have hmer := covMerge_sound_sum (m₁ := fun a => (xs₁ a).2) (m₂ := fun b => (xs₂ b).2) hcs₁ hcs₂
      have heq_m : ∀ d : ι₁ ⊕ ι₂, Sum.elim (fun a => (xs₁ a).2) (fun b => (xs₂ b).2) d = (Sum.elim xs₁ xs₂ d).2 :=
        fun d => by cases d <;> rfl
      simp_rw [heq_m] at hmer
      exact hF (Sum.elim xs₁ xs₂) (covMerge cs₁ cs₂) hmer
    have hstep1 := h1.2 W1 hW1_nn hW1_mono
      (fun xs₁ => ∑ xs₂ : ι₂ → BlockOut, P₂ xs₂ * F (Sum.elim xs₁ xs₂))
      (fun xs₁ => Finset.sum_nonneg fun xs₂ _ => mul_nonneg (hP2 xs₂) (hFnn _))
      hF1
    refine hstep1.trans ?_
    have hpull :
        (d1.map fun e1 => (e1.2 : ℚ) * W1 e1.1.1.toStateVec e1.1.2).sum / (D1 : ℚ) =
        (d1.map fun e1 => (e1.2 : ℚ) *
          (d2.map fun e2 => (e2.2 : ℚ) *
            W (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (covMerge e1.1.2 e2.1.2)).sum).sum /
          ((D1 * D2 : ℕ) : ℚ) := by
      have hdiv := list_sum_mul_div_const d1
        (fun x => (d2.map fun e2 => (e2.2 : ℚ) *
          W (vecAdd x.1.toStateVec e2.1.1.toStateVec) (covMerge x.2 e2.1.2)).sum) (D2 : ℚ)
      simp only [W1, hdiv, div_div, Nat.cast_mul, mul_comm (D2 : ℚ) (D1 : ℚ)]
    rw [hpull]
    have hpStep_sum_le :
        (d1.map fun e1 => (e1.2 : ℚ) *
          (d2.map fun e2 => (e2.2 : ℚ) *
            W (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (covMerge e1.1.2 e2.1.2)).sum).sum ≤
        (d1.map fun e1 => (e1.2 : ℚ) *
          (d2.map fun e2 => (e2.2 : ℚ) *
            W (pStep (e1.1.1.add e2.1.1)).toStateVec (covMerge e1.1.2 e2.1.2)).sum).sum := by
      generalize d1 = L1
      generalize d2 = L2
      induction L1 with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) iha
        clear iha
        induction L2 with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ihb
          rw [← Vec17.toStateVec_add]
          exact hWmono _ _ _ (hpStep_le _)
    refine (div_le_div_of_nonneg_right hpStep_sum_le (Nat.cast_nonneg _)).trans ?_
    rw [← flatMap_map_mul_sum d1 d2
      (fun a b => (pStep (a.1.add b.1), covMerge a.2 b.2)) (fun x => W x.1.toStateVec x.2)]
    rw [← (bucketAggNat_sum_and_mem 5 hashVecCov
      (fun x : Vec17 × CovSummary => x.1.sum = Fintype.card (ι₁ ⊕ ι₂)) _ hrawP
      (fun x => W x.1.toStateVec x.2)).2]
    unfold convolveDist
    dsimp only
    generalize bucketAggNat 5 hashVecCov _ = agg
    exact list_sum_div_le_ceilDiv agg (D1 * D2) D_CONV hD12 hDC
      (fun x => W x.1.toStateVec x.2) (fun x => hWnn _ _)

/-- Executable truncated stay/leave head distribution (`≤ k_jump` leavers out of `c` donors in state `s`),
    aggregated via `BucketTrie` and rescaled to `D_CONV`. -/
def jumpHeadDist (pStep : Vec17 → Vec17) (s : RState) (k_jump : ℕ)
    (lvPows : List (List ((Vec17 × CovSummary) × ℕ))) (c : ℕ) : List ((Vec17 × CovSummary) × ℕ) :=
  let kMax := min c k_jump
  let raw := (List.range (kMax + 1)).flatMap fun kl =>
    let w := chooseFastStep c kl * powScale D_PMF (stayProbNat s) (c - kl)
    (lvPows.getD kl []).map fun e =>
      ((pStep (e.1.1.addSlot (stayRState s) (c - kl)), e.1.2), w * e.2)
  let agg := bucketAggNat 5 hashVecCov raw
  agg.map fun e => (e.1, ceilDiv e.2 D_CONV)

/-- Truncated stay/leave head weight on `Fin c → BlockOut` (`≤ k_jump` leavers from `stayOutOf s`). -/
def headWeight (s : RState) (k_jump : ℕ) {c : ℕ} (xs : Fin c → BlockOut) : ℚ :=
  if (Finset.univ.filter fun i : Fin c => xs i ≠ stayOutOf s).card ≤ k_jump
  then ∏ i : Fin c, blockProb s (xs i) else 0

theorem headWeight_nonneg (s : RState) (k_jump : ℕ) {c : ℕ} (xs : Fin c → BlockOut) :
    0 ≤ headWeight s k_jump xs := by
  unfold headWeight; split_ifs; exact Finset.prod_nonneg fun _ _ => blockProb_nonneg s _; exact le_rfl

theorem ceilDiv_mul_right (a b d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    ceilDiv (a * d) (b * d) = ceilDiv a b := by
  unfold ceilDiv
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have h1 : a * (d' + 1) + (b' + 1) * (d' + 1) - 1 = (d' + 1) * (a + b') + d' := by
    have : a * (d' + 1) + (b' + 1) * (d' + 1) = (d' + 1) * (a + b') + d' + 1 := by ring
    omega
  have h2 : a + (b' + 1) - 1 = a + b' := by omega
  rw [h1, h2, Nat.mul_comm (b' + 1) (d' + 1), ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div (Nat.succ_pos d'), Nat.div_eq_of_lt (Nat.lt_succ_self d'), add_zero]

theorem flatMap_range_sum_eq {α : Type*} (n : ℕ) (f : ℕ → List (α × ℕ)) (G : α → ℚ) :
    (((List.range n).flatMap f).map fun e => (e.2 : ℚ) * G e.1).sum =
      ∑ k ∈ Finset.range n, ((f k).map fun e => (e.2 : ℚ) * G e.1).sum := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem map_mul_const_sum {α β : Type*} (l : List (α × ℕ)) (c : ℕ) (g : α → β) (G : β → ℚ) :
    ((l.map fun e => (g e.1, c * e.2)).map fun e => (e.2 : ℚ) * G e.1).sum =
      (c : ℚ) * (l.map fun e => (e.2 : ℚ) * G (g e.1)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_mul, ih]; ring

/-- Soundness of `jumpHeadDist`: dominates `headWeight s k_jump` as a `GenGroupDom` at denominator `D_CONV`. -/
theorem jumpHeadDist_sound (s : RState) (q k_jump c : ℕ) (hc : c ≤ q)
    (pStep : Vec17 → Vec17)
    (hp_sum : ∀ v, (pStep v).sum = v.sum)
    (hp_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec) :
    let lvPows := (List.range (min q k_jump + 1)).map (convolvePow pStep (leaveDist1 s) D_PMF)
    GenGroupDom (headWeight s k_jump (c := c)) D_CONV (jumpHeadDist pStep s k_jump lvPows c) := by
  intro lvPows
  have hDP : 0 < D_PMF := by decide
  have hDC : 0 < D_CONV := by decide
  have hDC2 : 0 < D_CONV * D_CONV := Nat.mul_pos hDC hDC
  have hrawP : ∀ e ∈ ((List.range (min c k_jump + 1)).flatMap fun kl =>
      let w := chooseFastStep c kl * powScale D_PMF (stayProbNat s) (c - kl)
      (lvPows.getD kl []).map fun e =>
        ((pStep (e.1.1.addSlot (stayRState s) (c - kl)), e.1.2), w * e.2)),
      e.1.1.sum = c := by
    intro e he
    rw [List.mem_flatMap] at he; obtain ⟨kl, hkl, hm⟩ := he
    have hkl_lt : kl < min c k_jump + 1 := List.mem_range.mp hkl
    have hkl_q : kl < min q k_jump + 1 := by omega
    rw [list_getD_map_range (min q k_jump + 1) _ [] kl hkl_q] at hm
    rw [List.mem_map] at hm; obtain ⟨e0, he0, rfl⟩ := hm
    have hpow := groupDom_pow hDP (stateLeaveProb_nonneg s) (groupDom_leave1 s) pStep hp_sum hp_le kl
    have hs0 : e0.1.1.sum = kl := by simpa using hpow.1 e0 he0
    rw [hp_sum, Vec17.sum_eq_finset_sum, Vec17.toStateVec_addSlot]
    have h1 := Vec17.sum_eq_finset_sum e0.1.1
    have h2 := Vec17.sum_single (stayRState s) (c - kl)
    rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_single] at h2
    simp only [vecAdd, Finset.sum_add_distrib]; omega
  constructor
  · intro e he
    unfold jumpHeadDist at he
    rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
    rw [Fintype.card_fin]
    exact (bucketAggNat_sum_and_mem 5 hashVecCov
      (fun x : Vec17 × CovSummary => x.1.sum = c) _ hrawP (fun _ => 0)).1 e0 he0
  · intro W hWnn hWmono F hFnn hF
    let F_sym : (Fin c → BlockOut) → ℚ := fun xs =>
      (∑ σ : Equiv.Perm (Fin c), F (xs ∘ σ)) / ((Fintype.card (Equiv.Perm (Fin c)) : ℕ) : ℚ)
    have hcardP : 0 < Fintype.card (Equiv.Perm (Fin c)) := Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
    have hcardP_ne : ((Fintype.card (Equiv.Perm (Fin c)) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcardP)
    have hsym_eq : ∑ xs : Fin c → BlockOut, headWeight s k_jump xs * F xs =
        ∑ xs : Fin c → BlockOut, headWeight s k_jump xs * F_sym xs := by
      have hperm : ∀ σ : Equiv.Perm (Fin c),
          ∑ xs : Fin c → BlockOut, headWeight s k_jump xs * F (xs ∘ σ) =
          ∑ xs : Fin c → BlockOut, headWeight s k_jump xs * F xs := by
        intro σ
        let eP : (Fin c → BlockOut) ≃ (Fin c → BlockOut) :=
          { toFun := fun xs => xs ∘ σ.symm, invFun := fun xs => xs ∘ σ,
            left_inv := fun xs => by funext i; simp, right_inv := fun xs => by funext i; simp }
        rw [← eP.sum_comp]
        refine Finset.sum_congr rfl fun xs _ => ?_
        have hcomp : eP xs ∘ σ = xs := by funext i; simp [eP]
        rw [hcomp]
        refine congrArg (· * F xs) ?_
        unfold headWeight
        have hcnt : (Finset.univ.filter fun i : Fin c => xs (σ.symm i) ≠ stayOutOf s).card =
            (Finset.univ.filter fun i : Fin c => xs i ≠ stayOutOf s).card := by
          refine Finset.card_bij (fun i _ => σ.symm i) (fun i hi => ?_)
            (fun _ _ _ _ h => σ.symm.injective h) (fun j hj => ?_)
          · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
          · rw [Finset.mem_filter] at hj
            exact ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj.2⟩,
              σ.symm_apply_apply j⟩
        have hpr : ∏ i : Fin c, blockProb s (xs (σ.symm i)) = ∏ i : Fin c, blockProb s (xs i) :=
          Equiv.prod_comp σ.symm (fun i => blockProb s (xs i))
        simp only [eP, Equiv.coe_fn_mk, Function.comp_apply, hcnt, hpr]
      calc ∑ xs : Fin c → BlockOut, headWeight s k_jump xs * F xs
          = (∑ _ : Equiv.Perm (Fin c), ∑ xs : Fin c → BlockOut, headWeight s k_jump xs * F xs) /
              ((Fintype.card (Equiv.Perm (Fin c)) : ℕ) : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcardP_ne]
        _ = (∑ σ : Equiv.Perm (Fin c), ∑ xs : Fin c → BlockOut, headWeight s k_jump xs * F (xs ∘ σ)) /
              ((Fintype.card (Equiv.Perm (Fin c)) : ℕ) : ℚ) := by
            congr 1; refine Finset.sum_congr rfl fun σ _ => (hperm σ).symm
        _ = ∑ xs : Fin c → BlockOut, headWeight s k_jump xs * F_sym xs := by
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun xs _ => by rw [← Finset.mul_sum, mul_div_assoc]
    rw [hsym_eq]
    have hFsym_perm : ∀ (τ : Equiv.Perm (Fin c)) (xs : Fin c → BlockOut), F_sym (xs ∘ τ) = F_sym xs := by
      intro τ xs; unfold F_sym; congr 1
      let eT : Equiv.Perm (Fin c) ≃ Equiv.Perm (Fin c) := Equiv.mulLeft τ.symm
      rw [← eT.sum_comp]
      refine Finset.sum_congr rfl fun σ _ => by
        congr 1; funext i; simp [eT, Function.comp_apply]
    have hFsym_nn : ∀ xs, 0 ≤ F_sym xs := fun xs =>
      div_nonneg (Finset.sum_nonneg fun _ _ => hFnn _) (Nat.cast_nonneg _)
    have hFsym_le : ∀ xs (cs : CovSummary),
        CovSound cs
          (fun u => decide (∃ d : Fin c, bitAt (xs d).2.1.val u = true))
          (fun u => Finset.univ.filter fun d : Fin c => bitAt (xs d).2.2.val u = true) →
        F_sym xs ≤ W (subCountVec xs) cs := by
      intro xs cs hcs
      unfold F_sym
      rw [div_le_iff₀ (Nat.cast_pos.mpr hcardP)]
      calc ∑ σ : Equiv.Perm (Fin c), F (xs ∘ σ)
          ≤ ∑ _ : Equiv.Perm (Fin c), W (subCountVec xs) cs := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hcnt : subCountVec (xs ∘ σ) = subCountVec xs := by
              funext r; unfold subCountVec
              refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_)
                (fun _ _ _ _ h => σ.injective h) (fun j hj => ?_)
              · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
              · rw [Finset.mem_filter] at hj
                exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj.2⟩,
                  σ.apply_symm_apply j⟩
            rw [← hcnt]
            refine hF (xs ∘ σ) cs (covSound_eq ?_ ?_ (covSound_equiv σ.symm hcs))
            · funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Function.comp_apply]
              exact ⟨fun ⟨d, hd⟩ => ⟨σ.symm d, by simpa using hd⟩, fun ⟨d, hd⟩ => ⟨σ d, hd⟩⟩
            · funext u; ext d; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.toEmbedding_apply, Function.comp_apply]
              exact ⟨fun ⟨a, ha, heq⟩ => by rw [← heq, σ.apply_symm_apply]; exact ha,
                fun hd => ⟨σ d, hd, σ.symm_apply_apply d⟩⟩
        _ = W (subCountVec xs) cs * ((Fintype.card (Equiv.Perm (Fin c)) : ℕ) : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    let G : (Fin c → BlockOut) → ℚ := fun xs =>
      if (Finset.univ.filter fun i : Fin c => xs i ≠ stayOutOf s).card ≤ k_jump then F_sym xs else 0
    have hG_eq : ∀ xs, headWeight s k_jump xs * F_sym xs = (∏ i : Fin c, blockProb s (xs i)) * G xs := by
      intro xs; unfold headWeight G; split_ifs <;> ring
    have hG_perm : ∀ (σ : Equiv.Perm (Fin c)) (xs : Fin c → BlockOut), G (xs ∘ σ) = G xs := by
      intro σ xs; unfold G
      have hcnt : (Finset.univ.filter fun i : Fin c => xs (σ i) ≠ stayOutOf s).card =
          (Finset.univ.filter fun i : Fin c => xs i ≠ stayOutOf s).card := by
        refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_)
          (fun _ _ _ _ h => σ.injective h) (fun j hj => ?_)
        · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
        · rw [Finset.mem_filter] at hj
          exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj.2⟩,
            σ.apply_symm_apply j⟩
      change (if (Finset.univ.filter fun i : Fin c => xs (σ i) ≠ stayOutOf s).card ≤ k_jump then F_sym (xs ∘ σ) else 0) = _
      rw [hcnt, hFsym_perm σ xs]
    simp_rw [hG_eq]
    rw [iid_stay_leave_split (blockProb s) (stayOutOf s) c G hG_perm]
    have htrunc :
        (∑ kl ∈ Finset.range (c + 1),
          (Nat.choose c kl : ℚ) * stateStayProb s ^ (c - kl) *
            ∑ ys : Fin kl → BlockOut, (∏ j : Fin kl, stateLeaveProb s (ys j)) *
              G (fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s)) =
        ∑ kl ∈ Finset.range (min c k_jump + 1),
          (Nat.choose c kl : ℚ) * stateStayProb s ^ (c - kl) *
            ∑ ys : Fin kl → BlockOut, (∏ j : Fin kl, stateLeaveProb s (ys j)) *
              F_sym (fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (c + 1)) (fun kl => kl ≤ k_jump)]
      have h0 : ∑ kl ∈ (Finset.range (c + 1)).filter (fun kl => ¬ kl ≤ k_jump),
          (Nat.choose c kl : ℚ) * stateStayProb s ^ (c - kl) *
            ∑ ys : Fin kl → BlockOut, (∏ j : Fin kl, stateLeaveProb s (ys j)) *
              G (fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s) = 0 := by
        refine Finset.sum_eq_zero fun kl hkl => ?_
        have hgt : k_jump < kl := by have := (Finset.mem_filter.mp hkl).2; omega
        have hle : kl ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkl).1)
        have hys0 : ∑ ys : Fin kl → BlockOut, (∏ j : Fin kl, stateLeaveProb s (ys j)) *
            G (fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s) = 0 := by
          refine Finset.sum_eq_zero fun ys _ => ?_
          by_cases hall : ∀ j : Fin kl, ys j ≠ stayOutOf s
          · have hcard : (Finset.univ.filter fun d : Fin c =>
                (if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s) ≠ stayOutOf s).card = kl := by
              have hbij : (Finset.univ.filter fun d : Fin c =>
                  (if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s) ≠ stayOutOf s).card =
                  (Finset.univ : Finset (Fin kl)).card :=
                Finset.card_bij (fun d hd => ⟨d.val, by
                    by_contra hnot; have := (Finset.mem_filter.mp hd).2; simp [hnot] at this⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin kl => x.val) h))
                  (fun j _ => ⟨⟨j.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j.isLt, hall j]⟩, rfl⟩)
              rw [hbij, Finset.card_fin]
            have hG0 : G (fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s) = 0 := by
              unfold G; dsimp only; rw [hcard, if_neg (by omega)]
            rw [hG0, mul_zero]
          · obtain ⟨j0, hj0⟩ := Classical.not_forall.mp hall
            have hjeq : ys j0 = stayOutOf s := Classical.not_not.mp hj0
            rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [stateLeaveProb, hjeq]), zero_mul]
        rw [hys0, mul_zero]
      rw [h0, add_zero]
      have hset : (Finset.range (c + 1)).filter (fun kl => kl ≤ k_jump) =
          Finset.range (min c k_jump + 1) := by ext kl; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hset]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      have hkl_le : kl ≤ k_jump := by have := Finset.mem_range.mp hkl; omega
      have hkl_c : kl ≤ c := by have := Finset.mem_range.mp hkl; omega
      congr 1; refine Finset.sum_congr rfl fun ys _ => ?_
      have hcard_le : (Finset.univ.filter fun d : Fin c =>
          (if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s) ≠ stayOutOf s).card ≤ kl := by
        have hsub : (Finset.univ.filter fun d : Fin c =>
            (if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s) ≠ stayOutOf s) ⊆
            Finset.univ.filter fun d : Fin c => d.val < kl := by
          intro d hd; rw [Finset.mem_filter] at hd ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot; exact hd.2 (by simp [hnot])
        calc _ ≤ (Finset.univ.filter fun d : Fin c => d.val < kl).card := Finset.card_le_card hsub
          _ = kl := by
            have hbij : (Finset.univ.filter fun d : Fin c => d.val < kl).card =
                (Finset.univ : Finset (Fin kl)).card :=
              Finset.card_bij (fun d hd => ⟨d.val, (Finset.mem_filter.mp hd).2⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin kl => x.val) h))
                (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            rw [hbij, Finset.card_fin]
      simp only [G, if_pos (hcard_le.trans hkl_le)]
    change (∑ kl ∈ Finset.range (c + 1),
      (Nat.choose c kl : ℚ) * stateStayProb s ^ (c - kl) *
        ∑ ys : Fin kl → BlockOut, (∏ j : Fin kl, stateLeaveProb s (ys j)) *
          G (fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s)) ≤ _
    rw [htrunc]
    have hsum_le :
        (∑ kl ∈ Finset.range (min c k_jump + 1),
          (Nat.choose c kl : ℚ) * stateStayProb s ^ (c - kl) *
            ∑ ys : Fin kl → BlockOut, (∏ j : Fin kl, stateLeaveProb s (ys j)) *
              F_sym (fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s)) ≤
        (((List.range (min c k_jump + 1)).flatMap fun kl =>
          let w := chooseFastStep c kl * powScale D_PMF (stayProbNat s) (c - kl)
          (lvPows.getD kl []).map fun e =>
            ((pStep (e.1.1.addSlot (stayRState s) (c - kl)), e.1.2), w * e.2)).map
          fun e => (e.2 : ℚ) * W e.1.1.toStateVec e.1.2).sum / ((D_CONV * D_CONV : ℕ) : ℚ) := by
      rw [flatMap_range_sum_eq (G := fun x : Vec17 × CovSummary => W x.1.toStateVec x.2), Finset.sum_div]
      refine Finset.sum_le_sum fun kl hkl => ?_
      have hkl_lt : kl < min c k_jump + 1 := Finset.mem_range.mp hkl
      have hkl_c : kl ≤ c := by omega
      have hkl_q : kl < min q k_jump + 1 := by omega
      dsimp only
      rw [list_getD_map_range (min q k_jump + 1) _ [] kl hkl_q, chooseFastStep_eq]
      have hmul := map_mul_const_sum (convolvePow pStep (leaveDist1 s) D_PMF kl)
        (Nat.choose c kl * powScale D_PMF (stayProbNat s) (c - kl))
        (fun x : Vec17 × CovSummary => (pStep (x.1.addSlot (stayRState s) (c - kl)), x.2))
        (fun x : Vec17 × CovSummary => W x.1.toStateVec x.2)
      dsimp only at hmul
      rw [hmul]
      have hpow := groupDom_pow hDP (stateLeaveProb_nonneg s) (groupDom_leave1 s) pStep hp_sum hp_le kl
      have hlv_bd := hpow.2
        (fun v cs => W (vecAdd v (vecSingle (stayRState s) (c - kl))) cs)
        (fun _ _ => hWnn _ _) (fun _ _ _ hv => hWmono _ _ _ (vecLe_add_right hv _))
        (fun ys => F_sym (fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s))
        (fun _ => hFsym_nn _)
        (fun ys cs hcs => by
          let pad : Fin c → BlockOut := fun d => if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s
          have hcnt : subCountVec pad = vecAdd (subCountVec ys) (vecSingle (stayRState s) (c - kl)) := by
            funext r; unfold subCountVec vecAdd vecSingle pad
            have heq : {d : Fin c // (if h : d.val < kl then ys ⟨d.val, h⟩ else stayOutOf s).1 = r} ≃
                {j : Fin kl // (ys j).1 = r} ⊕ {d : Fin c // ¬ d.val < kl ∧ stayRState s = r} :=
              { toFun := fun ⟨d, hd⟩ =>
                  if h : d.val < kl then Sum.inl ⟨⟨d.val, h⟩, by simpa [h] using hd⟩
                  else Sum.inr ⟨d, h, by simpa [h, stayOutOf] using hd⟩
                invFun := fun y => match y with
                  | Sum.inl ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, by simpa [j.isLt] using hj⟩
                  | Sum.inr ⟨d, hn, hr⟩ => ⟨d, by simpa [hn, stayOutOf] using hr⟩
                left_inv := fun ⟨d, _⟩ => by by_cases h : d.val < kl <;> simp [h]
                right_inv := fun y => by
                  rcases y with ⟨j, hj⟩ | ⟨d, hd1, hd2⟩
                  · simp [j.isLt]
                  · simp [hd1] }
            simp only [← Fintype.card_subtype]
            rw [Fintype.card_congr heq, Fintype.card_sum]
            congr 1
            by_cases hr : r = stayRState s
            · subst hr; rw [if_pos rfl, Fintype.card_subtype]
              have hbij : (Finset.univ.filter fun d : Fin c => ¬ d.val < kl ∧ stayRState s = stayRState s).card =
                  (Finset.univ : Finset (Fin (c - kl))).card :=
                Finset.card_bij (fun d hd => ⟨d.val - kl, by have := (Finset.mem_filter.mp hd).2.1; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a ha b hb h => Fin.ext (by
                    have h1 := (Finset.mem_filter.mp ha).2.1
                    have h2 := (Finset.mem_filter.mp hb).2.1
                    have := congrArg (fun x : Fin (c - kl) => x.val) h; dsimp at this; omega))
                  (fun i _ => ⟨⟨kl + i.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, rfl⟩, Fin.ext (by dsimp; omega)⟩)
              rw [hbij, Finset.card_fin]
            · have hne : stayRState s ≠ r := Ne.symm hr
              rw [if_neg hr, Fintype.card_subtype]; simp [hne]
          rw [← hcnt]
          refine hFsym_le pad cs ?_
          let emb : Fin kl ↪ Fin c :=
            ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun x : Fin c => x.val) h)⟩
          have hembV : ∀ j : Fin kl, (emb j).val = j.val := fun _ => rfl
          have h1 := covSound_of_fin (covSound_embed_to_fin emb hcs)
          refine covSound_eq ?_ ?_ h1
          · funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨j, hj⟩; exact ⟨emb j, by simpa [pad, hembV, j.isLt] using hj⟩
            · rintro ⟨d, hd⟩
              by_cases h : d.val < kl
              · exact ⟨⟨d.val, h⟩, by simpa [pad, h] using hd⟩
              · simp [pad, h, stayOutOf, zeroMask5, bitAt] at hd
          · funext u; ext d; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩; simpa [pad, hembV, j.isLt] using hj
            · intro hd
              by_cases h : d.val < kl
              · exact ⟨⟨d.val, h⟩, by simpa [pad, h] using hd, rfl⟩
              · simp [pad, h, stayOutOf, zeroMask5, bitAt] at hd)
      have hp_step_le :
          ((convolvePow pStep (leaveDist1 s) D_PMF kl).map fun e =>
            (e.2 : ℚ) * W (vecAdd e.1.1.toStateVec (vecSingle (stayRState s) (c - kl))) e.1.2).sum ≤
          ((convolvePow pStep (leaveDist1 s) D_PMF kl).map fun e =>
            (e.2 : ℚ) * W (pStep (e.1.1.addSlot (stayRState s) (c - kl))).toStateVec e.1.2).sum := by
        generalize convolvePow pStep (leaveDist1 s) D_PMF kl = L
        induction L with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ih
          rw [← Vec17.toStateVec_addSlot]; exact hWmono _ _ _ (hp_le _)
      have hst_bd := rat_pow_le_powScale hDP (stateStayProb_nonneg s) (stateStayProb_le_nat s) (c - kl)
      have hprod := mul_le_mul hst_bd
        (hlv_bd.trans (div_le_div_of_nonneg_right hp_step_le (Nat.cast_nonneg _)))
        (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _) (hFsym_nn _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hm2 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (Nat.choose c kl))
      rw [mul_assoc]
      refine hm2.trans_eq ?_
      simp only [Nat.cast_mul]; ring
    refine hsum_le.trans ?_
    rw [← (bucketAggNat_sum_and_mem 5 hashVecCov
      (fun x : Vec17 × CovSummary => x.1.sum = c) _ hrawP (fun x => W x.1.toStateVec x.2)).2]
    unfold jumpHeadDist
    dsimp only
    generalize bucketAggNat 5 hashVecCov _ = agg
    have hceil := list_sum_div_le_ceilDiv agg (D_CONV * D_CONV) D_CONV hDC2 hDC
      (fun x => W x.1.toStateVec x.2) (fun x => hWnn _ _)
    refine hceil.trans_eq ?_
    congr 1; rw [List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    have hmul : ceilDiv (e.2 * D_CONV) (D_CONV * D_CONV) = ceilDiv e.2 D_CONV :=
      ceilDiv_mul_right e.2 D_CONV D_CONV hDC hDC
    simp only [Function.comp_def, hmul]

/-! #### Block-0 (`cb`) & Block-1 (`sb`) Exact `LastGroupDom` Engines (`J0`, `J1`) -/

def covAddRepeat (mc mw : ℕ) : ℕ → CovSummary → CovSummary
  | 0, cs => cs
  | n + 1, cs => covAddRepeat mc mw n (covAddMask cs mc mw)

theorem covAddRepeat_sound_fin {q : ℕ} (mc mw : ℕ) :
    ∀ (n : ℕ) (S T : Finset (Fin q)) (mc0 : Fin 5 → Bool) (D0 : Fin 5 → Finset (Fin q)) (cs : CovSummary),
      Disjoint S T → T.card = n → cs.Sound S mc0 D0 →
      (covAddRepeat mc mw n cs).Sound (S ∪ T)
        (fun u => mc0 u || decide (0 < n ∧ bitAt mc u = true))
        (fun u => D0 u ∪ if bitAt mw u = true then T else ∅)
  | 0, S, T, mc0, D0, cs, _, hcard, hcs => by
    have hT : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT
    have hmc : (fun u => mc0 u || decide (0 < 0 ∧ bitAt mc u = true)) = mc0 := by funext u; simp
    have hD : (fun u => D0 u ∪ if bitAt mw u = true then (∅ : Finset (Fin q)) else ∅) = D0 := by
      funext u; split_ifs <;> simp
    rw [covAddRepeat, Finset.union_empty, hmc, hD]; exact hcs
  | n + 1, S, T, mc0, D0, cs, hdisj, hcard, hcs => by
    obtain ⟨d, hdT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hdS : d ∉ S := fun hm => Finset.disjoint_left.mp hdisj hm hdT
    have h1 := CovSummary.Sound.addFresh hdS hcs
      (mc' := fun u => bitAt mc u) (D' := fun u => if bitAt mw u then {d} else ∅)
      (mc_d := mc) (mw_d := mw) (fun _ h => h)
      (fun u => by by_cases hb : bitAt mw u = true <;> simp [hb])
    have hdisj' : Disjoint (insert d S) (T.erase d) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_insert.mp hx1 with rfl | hxS
      · exact (Finset.mem_erase.mp hx2).1 rfl
      · exact Finset.disjoint_left.mp hdisj hxS (Finset.mem_erase.mp hx2).2
    have hcard' : (T.erase d).card = n := by rw [Finset.card_erase_of_mem hdT, hcard]; omega
    have ih := covAddRepeat_sound_fin mc mw n (insert d S) (T.erase d) _ _ (covAddMask cs mc mw)
      hdisj' hcard' h1
    have hST : insert d S ∪ T.erase d = S ∪ T := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((rfl | h) | ⟨_, h⟩); exact Or.inr hdT; exact Or.inl h; exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · by_cases hx : x = d; exact Or.inl (Or.inl hx); exact Or.inr ⟨hx, h⟩
    have hmc : (fun u => (mc0 u || bitAt mc u) || decide (0 < n ∧ bitAt mc u = true)) =
        fun u => mc0 u || decide (0 < n + 1 ∧ bitAt mc u = true) := by
      funext u; cases mc0 u <;> cases bitAt mc u <;> simp
    have hD : (fun u => (D0 u ∪ if bitAt mw u = true then {d} else ∅) ∪
          if bitAt mw u = true then T.erase d else ∅) =
        fun u => D0 u ∪ if bitAt mw u = true then T else ∅ := by
      funext u; by_cases hb : bitAt mw u = true
      · simp only [hb, ↓reduceIte]; ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro ((h | rfl) | ⟨_, h⟩); exact Or.inl h; exact Or.inr hdT; exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · by_cases hx : x = d; exact Or.inl (Or.inr hx); exact Or.inr ⟨hx, h⟩
      · simp [hb]
    rw [covAddRepeat]
    rwa [hST, hmc, hD] at ih

def cbMask3 (i : Fin 3) : Fin 32 × Fin 32 :=
  match i.val with
  | 0 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨4, by decide⟩, ⟨3, by decide⟩)
  | _ => (⟨8, by decide⟩, ⟨7, by decide⟩)

def cbWeight3 (i : Fin 3) : ℚ :=
  match i.val with
  | 0 => 4 / 7
  | 1 => 2 / 7
  | _ => 1 / 7

def cbProbMask (m : Fin 32 × Fin 32) : ℚ :=
  ∑ i : Fin 3, if cbMask3 i = m then cbWeight3 i else 0

def cbStepDist : List (CovSummary × ℕ) :=
  [ (oneCov (⟨2, by decide⟩, ⟨1, by decide⟩), 4),
    (oneCov (⟨4, by decide⟩, ⟨3, by decide⟩), 2),
    (oneCov (⟨8, by decide⟩, ⟨7, by decide⟩), 1) ]

def sbMask4 (i : Fin 4) : Fin 32 × Fin 32 :=
  match i.val with
  | 0 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨4, by decide⟩, ⟨3, by decide⟩)
  | 2 => (⟨8, by decide⟩, ⟨7, by decide⟩)
  | _ => (⟨16, by decide⟩, ⟨15, by decide⟩)

def sbWeight4 (i : Fin 4) : ℚ :=
  match i.val with
  | 0 => 8 / 15
  | 1 => 4 / 15
  | 2 => 2 / 15
  | _ => 1 / 15

def sbProbMask (m : Fin 32 × Fin 32) : ℚ :=
  ∑ i : Fin 4, if sbMask4 i = m then sbWeight4 i else 0

def sbStepDist : List (CovSummary × ℕ) :=
  [ (oneCov (⟨2, by decide⟩, ⟨1, by decide⟩), 8),
    (oneCov (⟨4, by decide⟩, ⟨3, by decide⟩), 4),
    (oneCov (⟨8, by decide⟩, ⟨7, by decide⟩), 2),
    (oneCov (⟨16, by decide⟩, ⟨15, by decide⟩), 1) ]

theorem cbProbMask_nonneg (m : Fin 32 × Fin 32) : 0 ≤ cbProbMask m :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    · fin_cases i <;> norm_num [cbWeight3]
    · exact le_rfl

theorem sbProbMask_nonneg (m : Fin 32 × Fin 32) : 0 ≤ sbProbMask m :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    · fin_cases i <;> norm_num [sbWeight4]
    · exact le_rfl

theorem lastGroupDom_cb1 : LastGroupDom (fun _ : Fin 1 => cbProbMask) 7 cbStepDist := by
  refine lastGroupDom_single_of_sound ?_ cbProbMask_nonneg
  refine ⟨oneCov, fun _ => Or.inl rfl, fun F _ => ?_⟩
  unfold cbProbMask; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 3,
      (∑ m : Fin 32 × Fin 32, (if cbMask3 i = m then cbWeight3 i else 0) * F (oneCov m)) =
      cbWeight3 i * F (oneCov (cbMask3 i)) := fun i => by
    rw [Finset.sum_eq_single (cbMask3 i)]
    · simp
    · intro m _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]; rw [Fin.sum_univ_three]
  simp only [cbWeight3, cbMask3, cbStepDist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine le_of_eq ?_; norm_num; ring

theorem lastGroupDom_sb1 : LastGroupDom (fun _ : Fin 1 => sbProbMask) 15 sbStepDist := by
  refine lastGroupDom_single_of_sound ?_ sbProbMask_nonneg
  refine ⟨oneCov, fun _ => Or.inl rfl, fun F _ => ?_⟩
  unfold sbProbMask; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 4,
      (∑ m : Fin 32 × Fin 32, (if sbMask4 i = m then sbWeight4 i else 0) * F (oneCov m)) =
      sbWeight4 i * F (oneCov (sbMask4 i)) := fun i => by
    rw [Finset.sum_eq_single (sbMask4 i)]
    · simp
    · intro m _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]; rw [Fin.sum_univ_four]
  simp only [sbWeight4, sbMask4, sbStepDist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine le_of_eq ?_; norm_num; ring

/-- Base deterministic block-0 `CovSummary` for `(ca, w, k)` (`c=1 → (1,0)`, `c=5 → (16,15)`, `c≥6 → (0,31)`). -/
def base0Cov (ca w k : ℕ) : CovSummary :=
  covAddRepeat 0 31 k (covAddRepeat 16 15 w (.cutOnly (if 0 < ca then 1 else 0)))

/-- Base deterministic block-1 `CovSummary` for `(sa, o)` (`c=6 → (1,0)`, `c=11 → (0,31)`). -/
def base1Cov (sa o : ℕ) : CovSummary :=
  covAddRepeat 0 31 o (.cutOnly (if 0 < sa then 1 else 0))

/-- Executable `D_CONV`-scaled upper bound for exact block-0 coverage expectation `J0(ca, cb, w, k)`. -/
def evalJ0Nat (cbPows : List (List (CovSummary × ℕ × ℕ))) (ca cb w k : ℕ) : ℕ :=
  if w == 0 && k == 0 then 0
  else
    let base := base0Cov ca w k
    let m0 := covMask base
    let raw := (cbPows.getD cb []).foldl (fun acc e =>
      if or5Fast m0 e.2.1 == 31 then acc + e.2.2 * covEvalNat (covMerge base e.1) else acc) 0
    ceilDiv raw D_COV

/-- Executable `D_CONV`-scaled upper bound for exact block-1 coverage expectation `J1(sa, sb, o)`. -/
def evalJ1Nat (sbPows : List (List (CovSummary × ℕ × ℕ))) (sa sb o : ℕ) : ℕ :=
  if sb == 0 && o == 0 then 0
  else
    let base := base1Cov sa o
    let m1 := covMask base
    let raw := (sbPows.getD sb []).foldl (fun acc e =>
      if or5Fast m1 e.2.1 == 31 then acc + e.2.2 * covEvalNat (covMerge base e.1) else acc) 0
    ceilDiv raw D_COV

theorem foldl_covMerge_eq (base : CovSummary) (l : List (CovSummary × ℕ)) :
    (l.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc e =>
      if or5Fast (covMask base) e.2.1 == 31 then acc + e.2.2 * covEvalNat (covMerge base e.1) else acc) 0 =
    (l.map fun e => e.2 * covEvalNat (covMerge base e.1)).sum := by
  have aux : ∀ (l' : List (CovSummary × ℕ)) (acc : ℕ),
      (l'.map fun e => (e.1, covMask e.1, e.2)).foldl (fun a e =>
        if or5Fast (covMask base) e.2.1 == 31 then a + e.2.2 * covEvalNat (covMerge base e.1) else a) acc =
      acc + (l'.map fun e => e.2 * covEvalNat (covMerge base e.1)).sum := by
    intro l'
    induction l' with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      by_cases hm : or5Fast (covMask base) (covMask hd.1) = 31
      · rw [if_pos (beq_iff_eq.mpr hm), ih]; omega
      · have h0 := covEvalNat_merge_zero_of_or5 hm
        rw [if_neg (by simp [beq_false_of_ne hm]), ih, h0, mul_zero]; omega
  simpa only [zero_add] using aux l 0

/-! #### Polymorphic Subset-Peeling Lemma (`sum_peel_pred`) -/

/-- Exact binomial subset-peeling decomposition: for ANY permutation-invariant `G : (Fin n → Ω) → ℚ`
    and ANY predicate `P : Ω → Prop`, groups `xs` by `k = #{i | P (xs i)}`. -/
theorem sum_peel_pred {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → Prop) [DecidablePred P] (n : ℕ) (G : (Fin n → Ω) → ℚ)
    (hG_perm : ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → Ω), G (xs ∘ σ) = G xs) :
    ∑ xs : Fin n → Ω, G xs =
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ) *
      ∑ ys : Fin k → {x : Ω // P x}, ∑ zs : Fin (n - k) → {x : Ω // ¬ P x},
        G (fun i => if h : i.val < k then (ys ⟨i.val, h⟩).1 else (zs ⟨i.val - k, by omega⟩).1) := by
  have hpartL : ∑ xs : Fin n → Ω, G xs =
      ∑ L : Finset (Fin n), ∑ xs : Fin n → Ω,
        if (Finset.univ.filter fun i : Fin n => P (xs i)) = L then G xs else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (Finset.univ.filter fun i : Fin n => P (xs i))]; simp
  rw [hpartL]
  have hL_eval : ∀ L : Finset (Fin n),
      (∑ xs : Fin n → Ω,
        if (Finset.univ.filter fun i : Fin n => P (xs i)) = L then G xs else 0) =
      ∑ ys : Fin L.card → {x : Ω // P x}, ∑ zs : Fin (n - L.card) → {x : Ω // ¬ P x},
        G (fun i => if h : i.val < L.card then (ys ⟨i.val, h⟩).1 else (zs ⟨i.val - L.card, by omega⟩).1) := by
    intro L
    set k := L.card
    have hk_le : k ≤ n := by simpa [k] using L.card_le_univ
    let S_k : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
    have hcard_Sk : S_k.card = k := by
      have hbij : S_k.card = (Finset.univ : Finset (Fin k)).card :=
        Finset.card_bij (fun d hd => ⟨d.val, (Finset.mem_filter.mp hd).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    let e1 : S_k ≃ L := Classical.choice ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard_Sk, k])⟩
    let e2 : {d : Fin n // d ∉ S_k} ≃ {d : Fin n // d ∉ L} := Classical.choice ⟨Fintype.equivOfCardEq (by
      have c1 : Fintype.card {d : Fin n // d ∉ S_k} = n - k := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun d : Fin n => d ∉ S_k) = Finset.univ \ S_k := by ext d; simp
        rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_Sk]
      have c2 : Fintype.card {d : Fin n // d ∉ L} = n - k := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun d : Fin n => d ∉ L) = Finset.univ \ L := by ext d; simp
        rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      exact c1.trans c2.symm)⟩
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun d => if h : d ∈ S_k then (e1 ⟨d, h⟩).val else (e2 ⟨d, h⟩).val
        invFun := fun d => if h : d ∈ L then (e1.symm ⟨d, h⟩).val else (e2.symm ⟨d, h⟩).val
        left_inv := fun d => by
          by_cases h : d ∈ S_k
          · simp only [dif_pos h, dif_pos (e1 ⟨d, h⟩).property, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp only [dif_neg h, dif_neg (e2 ⟨d, h⟩).property, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun d => by
          by_cases h : d ∈ L
          · simp only [dif_pos h, dif_pos (e1.symm ⟨d, h⟩).property, Subtype.coe_eta, Equiv.apply_symm_apply]
          · simp only [dif_neg h, dif_neg (e2.symm ⟨d, h⟩).property, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hσ_mem : ∀ d : Fin n, σ d ∈ L ↔ d ∈ S_k := fun d => by
      by_cases h : d ∈ S_k <;> simp [σ, h, (e1 ⟨d, _⟩).property, (e2 ⟨d, _⟩).property]
    let eFun : (Fin n → Ω) ≃ (Fin n → Ω) :=
      { toFun := fun xs => xs ∘ σ.symm, invFun := fun xs => xs ∘ σ,
        left_inv := fun xs => by funext d; simp, right_inv := fun xs => by funext d; simp }
    rw [← eFun.sum_comp]
    have hred : ∀ xs : Fin n → Ω,
        (if (Finset.univ.filter fun i : Fin n => P ((eFun xs) i)) = L then G (eFun xs) else 0) =
        (if (Finset.univ.filter fun i : Fin n => P (xs i)) = S_k then G xs else 0) := by
      intro xs
      have hfilt : ((Finset.univ.filter fun i : Fin n => P (xs (σ.symm i))) = L) ↔
          ((Finset.univ.filter fun i : Fin n => P (xs i)) = S_k) := by
        constructor
        · intro h; ext d; have hd := Finset.ext_iff.mp h (σ d)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, hσ_mem] at hd ⊢
          exact hd
        · intro h; ext d; have hd := Finset.ext_iff.mp h (σ.symm d)
          have hmem : σ.symm d ∈ S_k ↔ d ∈ L := by
            simpa only [Equiv.apply_symm_apply] using (hσ_mem (σ.symm d)).symm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hd ⊢; exact hd
      exact ite_congr (propext hfilt) (fun _ => hG_perm σ.symm xs) (fun _ => rfl)
    simp_rw [hred]
    -- Bijection between `{xs | filter P = S_k}` and `(Fin k → {x // P x}) × (Fin (n-k) → {x // ¬ P x})`!
    rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
    refine Finset.sum_bij
      (fun xs hxs =>
        (fun j => ⟨xs ⟨j.val, by omega⟩, by
            have hmem := Finset.ext_iff.mp (Finset.mem_filter.mp hxs).2 ⟨j.val, by omega⟩
            have hjl : j.val < k := j.isLt
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_k, hjl, iff_true] at hmem
            exact hmem⟩,
         fun j => ⟨xs ⟨k + j.val, by omega⟩, by
            have hmem := Finset.ext_iff.mp (Finset.mem_filter.mp hxs).2 ⟨k + j.val, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_k] at hmem
            have hnot : ¬ (k + j.val < k) := by omega
            simpa [hnot] using hmem⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun xs1 _ xs2 _ heq => by
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext i
        by_cases hi : i.val < k
        · have := congrArg Subtype.val (congrFun h1 ⟨i.val, hi⟩)
          simpa using this
        · have := congrArg Subtype.val (congrFun h2 ⟨i.val - k, by omega⟩)
          have hadd : k + (i.val - k) = i.val := by omega
          simpa [hadd] using this)
      (fun ⟨ys, zs⟩ _ => by
        let xs : Fin n → Ω := fun i =>
          if h : i.val < k then (ys ⟨i.val, h⟩).1 else (zs ⟨i.val - k, by omega⟩).1
        have hxs : xs ∈ Finset.univ.filter fun f : Fin n → Ω =>
            (Finset.univ.filter fun i : Fin n => P (f i)) = S_k := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_k, xs]
          by_cases hi : i.val < k
          · simp [hi, (ys ⟨i.val, hi⟩).2]
          · simp [hi, (zs ⟨i.val - k, by omega⟩).2]
        refine ⟨xs, hxs, ?_⟩
        apply Prod.ext <;> funext j <;> apply Subtype.ext
        · have hjl : j.val < k := j.isLt
          simp only [xs, dif_pos hjl]
        · have hn : ¬ (k + j.val < k) := by omega
          have hs : k + j.val - k = j.val := by omega
          simp only [xs, dif_neg hn, hs])
      (fun xs _ => by
        congr 1; funext i
        by_cases hi : i.val < L.card
        · simp only [dif_pos hi]
        · have hadd : k + (i.val - L.card) = i.val := by omega
          simp only [dif_neg hi, hadd])
  simp_rw [hL_eval]
  have hpart :
      ∑ L : Finset (Fin n),
        ∑ ys : Fin L.card → {x : Ω // P x}, ∑ zs : Fin (n - L.card) → {x : Ω // ¬ P x},
          G (fun i => if h : i.val < L.card then (ys ⟨i.val, h⟩).1 else (zs ⟨i.val - L.card, by omega⟩).1) =
      ∑ k ∈ Finset.range (n + 1), ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ ys : Fin L.card → {x : Ω // P x}, ∑ zs : Fin (n - L.card) → {x : Ω // ¬ P x},
          G (fun i => if h : i.val < L.card then (ys ⟨i.val, h⟩).1 else (zs ⟨i.val - L.card, by omega⟩).1) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext L
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨L.card, Nat.lt_succ_of_le (by simpa using L.card_le_univ), rfl⟩
    · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro L ha hb; rw [Finset.mem_powersetCard] at ha hb; exact hab (ha.2.symm.trans hb.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ L ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ ys : Fin L.card → {x : Ω // P x}, ∑ zs : Fin (n - L.card) → {x : Ω // ¬ P x},
        G (fun i => if h : i.val < L.card then (ys ⟨i.val, h⟩).1 else (zs ⟨i.val - L.card, by omega⟩).1)) =
      ∑ ys : Fin k → {x : Ω // P x}, ∑ zs : Fin (n - k) → {x : Ω // ¬ P x},
        G (fun i => if h : i.val < k then (ys ⟨i.val, h⟩).1 else (zs ⟨i.val - k, by omega⟩).1) := by
    intro L hL; have hcard : L.card = k := (Finset.mem_powersetCard.mp hL).2; subst hcard; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]

/-! #### Pure-`ℕ` Block-2 Active-Donor Evaluator & `seamCheckNat` -/

def evalB2HeadList (pStep : Vec17 → Vec17)
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtTagged : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (o ca cb ot : ℕ) : List (Vec17 × ℕ) :=
  let d0 := convolveDist pStep D_CONV D_CONV (gOn.getD o unitDist) (gCa.getD ca unitDist)
  let d1 := convolveDist pStep D_CONV D_CONV d0 (gCb.getD cb unitDist)
  let d1T := d1.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
  let otT := gOtTagged.getD ot []
  let raw := d1T.flatMap fun e1 =>
    otT.filterMap fun e2 =>
      if or5Fast e1.2.2.1 e2.2.2.1 == 31 then
        let c := covEvalNat (covMerge e1.2.1 e2.2.1)
        if c == 0 then none
        else some (pStep (e1.1.add e2.1), e1.2.2.2 * e2.2.2.2 * c)
      else none
  let agg := bucketAggNat 5 hashVec17 raw
  agg.map fun e => (e.1, ceilDiv e.2 (D_CONV * D_COV))

def evalB2TailNat (k_jump o ca cb ot : ℕ) (yOfOn : ℕ → ℕ) : ℕ :=
  let dOn := onDistStepN D_PMF (offEndNat .ON_0) (onEndNat .ON_0) o onDistUnit
  let tCa :=
    if k_jump < ca then
      let k0 := k_jump + 1
      let dBase := onDistStepN D_PMF (offEndNat .W2) (onEndNat .W2) ot
        (onDistStepN D_PMF (offEndNat .W1_b) (onEndNat .W1_b) cb dOn)
      tailStepLoop ca (stayProbNat .W1_a) (leaveOffNat .W1_a) (leaveOnNat .W1_a) yOfOn
        (ca - k_jump) k0 (chooseFastStep ca k0)
        (onDistStepN D_PMF (leaveOffNat .W1_a) (leaveOnNat .W1_a) k0 dBase) 0
    else 0
  let tCb :=
    if k_jump < cb then
      let k0 := k_jump + 1
      let dBase := onDistStepN D_PMF (offEndNat .W2) (onEndNat .W2) ot
        (onDistStepN D_PMF (offEndNat .W1_a) (onEndNat .W1_a) ca dOn)
      tailStepLoop cb (stayProbNat .W1_b) (leaveOffNat .W1_b) (leaveOnNat .W1_b) yOfOn
        (cb - k_jump) k0 (chooseFastStep cb k0)
        (onDistStepN D_PMF (leaveOffNat .W1_b) (leaveOnNat .W1_b) k0 dBase) 0
    else 0
  let tOt :=
    if k_jump < ot then
      let k0 := k_jump + 1
      let dBase := onDistStepN D_PMF (offEndNat .W1_b) (onEndNat .W1_b) cb
        (onDistStepN D_PMF (offEndNat .W1_a) (onEndNat .W1_a) ca dOn)
      tailStepLoop ot (stayProbNat .W2) (leaveOffNat .W2) (leaveOnNat .W2) yOfOn
        (ot - k_jump) k0 (chooseFastStep ot k0)
        (onDistStepN D_PMF (leaveOffNat .W2) (leaveOnNat .W2) k0 dBase) 0
    else 0
  ceilDiv (tCa + tCb + tOt) (D_CONV ^ 2)

def evalB2FastNat (o ca cb ot : ℕ) (yOfOn : ℕ → ℕ) : ℕ :=
  let dAll := onDistStepN D_PMF (offEndNat .W2) (onEndNat .W2) ot
    (onDistStepN D_PMF (offEndNat .W1_b) (onEndNat .W1_b) cb
      (onDistStepN D_PMF (offEndNat .W1_a) (onEndNat .W1_a) ca
        (onDistStepN D_PMF (offEndNat .ON_0) (onEndNat .ON_0) o onDistUnit)))
  ceilDiv (onDistEvalNat yOfOn dAll) D_CONV

def mkDetVec (sa sb w : ℕ) : Vec17 :=
  { Vec17.zero with nW1a := sa, nW1b := sb, nW2 := w }

def evalB2WithDet (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (b2Head : List (Vec17 × ℕ)) (b2Tail : ℕ) (sa sb w : ℕ) : ℕ :=
  let dv := mkDetVec sa sb w
  let hSum := b2Head.foldl (fun acc e => acc + e.2 * y6Trie.get 7 (proj (e.1.add dv))) 0
  ceilDiv hSum D_CONV + b2Tail

def evalSeamInnerList (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (ca cb o rem : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (rem + 1)).foldl (fun l1 w =>
    let r4 := rem - w
    let cW := chooseFastStep rem w * (32 ^ w)
    (List.range (r4 + 1)).foldl (fun l2 sa =>
      let sb := r4 - sa
      let j0 := evalJ0Nat cbPows ca cb w (sa + sb + o)
      if j0 == 0 then l2
      else
        let j1 := evalJ1Nat sbPows sa sb o
        if j1 == 0 then l2
        else
          let wIn := cW * chooseFastStep r4 sa * (16 ^ sa) * (15 ^ sb) * j0 * j1
          (sa, sb, w, wIn) :: l2) l1) []

def evalSeamInnerFn (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtT : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (yOfOn : ℕ → ℕ) (ot ca cb o : ℕ) : ℕ :=
  let rem := q - ot - ca - cb - o
  let innerList := evalSeamInnerList cbPows sbPows ca cb o rem
  let wOut := chooseFastStep q ot * (1024 ^ ot) * chooseFastStep (q - ot) ca * (512 ^ ca) *
      chooseFastStep (q - ot - ca) cb * (448 ^ cb) * chooseFastStep (q - ot - ca - cb) o
  if innerList.isEmpty then 0
  else if 4 < o || fastSeamPred o ca cb ot then
    wOut * (innerList.foldl (fun s e => s + e.2.2.2) 0) * evalB2FastNat o ca cb ot yOfOn
  else
    let b2Head := evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot
    let b2Tail := evalB2TailNat k_jump o ca cb ot yOfOn
    wOut * (innerList.foldl (fun s e =>
      s + e.2.2.2 * evalB2WithDet proj y6Trie b2Head b2Tail e.1 e.2.1 e.2.2.1) 0)

def evalSeamBody (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtT : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (yOfOn : ℕ → ℕ) : ℕ :=
  (List.range (q + 1)).foldl (fun acc0 ot =>
    let r1 := q - ot
    (List.range (r1 + 1)).foldl (fun acc1 ca =>
      let r2 := r1 - ca
      (List.range (r2 + 1)).foldl (fun acc2 cb =>
        let r3 := r2 - cb
        (List.range (r3 + 1)).foldl (fun acc3 o =>
          acc3 + evalSeamInnerFn q k_jump pStep fastSeamPred proj y6Trie
            cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o) acc2) acc1) acc0) 0

def seamCbPows (q : ℕ) : List (List (CovSummary × ℕ × ℕ)) :=
  (List.range (q + 1)).map fun c =>
    (convolveLastPow cbStepDist 7 c).map fun e => (e.1, covMask e.1, e.2)

def seamSbPows (q : ℕ) : List (List (CovSummary × ℕ × ℕ)) :=
  (List.range (q + 1)).map fun c =>
    (convolveLastPow sbStepDist 15 c).map fun e => (e.1, covMask e.1, e.2)

def seamGOn (q : ℕ) (pStep : Vec17 → Vec17) : List (List ((Vec17 × CovSummary) × ℕ)) :=
  (List.range (min q 4 + 1)).map (convolvePow pStep (blockDist1 .ON_0) D_PMF)

def seamGCa (q k_jump : ℕ) (pStep : Vec17 → Vec17) : List (List ((Vec17 × CovSummary) × ℕ)) :=
  let lvCa := (List.range (min q k_jump + 1)).map (convolvePow pStep (leaveDist1 .W1_a) D_PMF)
  (List.range (q + 1)).map (jumpHeadDist pStep .W1_a k_jump lvCa)

def seamGCb (q k_jump : ℕ) (pStep : Vec17 → Vec17) : List (List ((Vec17 × CovSummary) × ℕ)) :=
  let lvCb := (List.range (min q k_jump + 1)).map (convolvePow pStep (leaveDist1 .W1_b) D_PMF)
  (List.range (q + 1)).map (jumpHeadDist pStep .W1_b k_jump lvCb)

def seamGOtT (q k_jump : ℕ) (pStep : Vec17 → Vec17) : List (List (Vec17 × CovSummary × ℕ × ℕ)) :=
  let lvOt := (List.range (min q k_jump + 1)).map (convolvePow pStep (leaveDist1 .W2) D_PMF)
  (List.range (q + 1)).map fun c =>
    (jumpHeadDist pStep .W2 k_jump lvOt c).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)

/-- Accumulate the exact pure-`ℕ` seam numerator (exact denominator `2048^q * D_CONV^2 * S_Y`). -/
def evalSeamNumNat (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie) : ℕ :=
  let cbPows := seamCbPows q
  let sbPows := seamSbPows q
  let gOn := seamGOn q pStep
  let gCa := seamGCa q k_jump pStep
  let gCb := seamGCb q k_jump pStep
  let gOtT := seamGOtT q k_jump pStep
  let yOfOn : ℕ → ℕ := fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu))
  evalSeamBody q k_jump pStep fastSeamPred proj y6Trie cbPows sbPows gOn gCa gCb gOtT yOfOn

/-- Universal pure-`ℕ` executable Direct Seam Checker (`seamCheckNat`). -/
def seamCheckNat (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Nat : Array ℕ) (dirCapNat : ℕ) : Bool :=
  decide (0 < S_Y) &&
  decide (y6Nat.size ≤ 4 ^ 7) &&
  let y6Trie := NatLookupTrie.ofList 7 y6Nat.toList
  decide (evalSeamNumNat q k_jump pStep fastSeamPred proj y6Trie ≤
    dirCapNat * (2048 ^ q * D_CONV ^ 2))

/-! #### Soundness Proof of `evalJ0Nat`, `evalJ1Nat`, `evalB2*`, & `seamDirectExact_le_of_seamCheckNat` -/

/-- Canonical block-0 mask vector for `(ca, cb, w, k)` with `ys : Fin cb → Fin 3`. -/
def canonB0 (ca cb w k : ℕ) (ys : Fin cb → Fin 3) : Fin (ca + w + k + cb) → Fin 32 × Fin 32 :=
  fun i =>
    if _ : i.val < ca then (⟨1, by decide⟩, ⟨0, by decide⟩)
    else if _ : i.val < ca + w then (⟨16, by decide⟩, ⟨15, by decide⟩)
    else if h3 : i.val < ca + w + k then (⟨0, by decide⟩, ⟨31, by decide⟩)
    else cbMask3 (ys ⟨i.val - (ca + w + k), by omega⟩)

/-- Canonical block-1 mask vector for `(sa, sb, o)` with `ys : Fin sb → Fin 4`. -/
def canonB1 (sa sb o : ℕ) (ys : Fin sb → Fin 4) : Fin (sa + o + sb) → Fin 32 × Fin 32 :=
  fun i =>
    if _ : i.val < sa then (⟨1, by decide⟩, ⟨0, by decide⟩)
    else if h2 : i.val < sa + o then (⟨0, by decide⟩, ⟨31, by decide⟩)
    else sbMask4 (ys ⟨i.val - (sa + o), by omega⟩)

theorem evalJ0Nat_sound (q ca cb w k : ℕ) (hcb : cb ≤ q) :
    (∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w k ys)) ≤
      (evalJ0Nat (seamCbPows q) ca cb w k : ℚ) / (D_CONV : ℚ) := by
  unfold seamCbPows
  set cbPows := (List.range (q + 1)).map fun c =>
    (convolveLastPow cbStepDist 7 c).map fun e => (e.1, covMask e.1, e.2)
  have hD7 : (0 : ℕ) < 7 := by decide
  have hDC : 0 < D_CONV := by decide
  have hDCOV : 0 < D_COV := by decide
  unfold evalJ0Nat
  by_cases hwk : w = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hwk
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.cast_zero, zero_div]
    refine Finset.sum_nonpos fun ys _ => ?_
    have hcov0 : blockCovExact (canonB0 ca cb 0 0 ys) = 0 := by
      have hsound15 : (CovSummary.cutOnly 15).Sound Finset.univ
          (donorsMc fun i => (canonB0 ca cb 0 0 ys i).1)
          (donorsD fun i => (canonB0 ca cb 0 0 ys i).2) := by
        refine ⟨fun u hu => ?_, fun u hf => ?_⟩
        · unfold donorsMc at hu; rw [decide_eq_true_eq] at hu; obtain ⟨i, hi⟩ := hu
          have hu4 : u ≠ ⟨4, by decide⟩ := by
            intro h4; subst h4; unfold canonB0 at hi
            by_cases hca : i.val < ca
            · simp [hca, bitAt] at hi
            · have h2 : ¬ i.val < ca + 0 := by omega
              simp only [dif_neg hca, dif_neg h2] at hi
              generalize ys _ = j at hi; fin_cases j <;> simp [cbMask3, bitAt] at hi
          fin_cases u <;> first | decide | exact absurd rfl hu4
        · have hu4 : u = ⟨4, by decide⟩ := by fin_cases u <;> simp [bitAt] at hf ⊢
          subst hu4; ext i; simp only [donorsD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          unfold canonB0
          by_cases hca : i.val < ca
          · simp only [dif_pos hca]; decide
          · have h2 : ¬ i.val < ca + 0 := by omega
            simp only [dif_neg hca, dif_neg h2]
            generalize ys _ = j; fin_cases j <;> decide
      have hle := blockCovExact_le_covEval hsound15
      have h0 : covEval (.cutOnly 15) = 0 := by unfold covEval; decide
      exact le_antisymm (hle.trans_eq h0) (blockCovExact_nonneg _)
    rw [hcov0, mul_zero]
  · have hcond : ((w == 0) && (k == 0)) = false := by
      rcases not_and_or.mp hwk with hw | hk
      · simp [beq_false_of_ne hw]
      · simp [beq_false_of_ne hk]
    rw [if_neg (by simp [hcond])]
    dsimp only
    rw [list_getD_map_range (q + 1) _ [] cb (by omega), foldl_covMerge_eq]
    -- Rewrite `∑ ys : Fin cb → Fin 3` as `∑ ms : Fin cb → Fin 32 × Fin 32` under `cbProbMask`!
    let msOf : (Fin cb → Fin 32 × Fin 32) → Fin (ca + w + k + cb) → Fin 32 × Fin 32 := fun ms i =>
      if _ : i.val < ca then (⟨1, by decide⟩, ⟨0, by decide⟩)
      else if _ : i.val < ca + w then (⟨16, by decide⟩, ⟨15, by decide⟩)
      else if h3 : i.val < ca + w + k then (⟨0, by decide⟩, ⟨31, by decide⟩)
      else ms ⟨i.val - (ca + w + k), by omega⟩
    have hrew : (∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w k ys)) =
        ∑ ms : Fin cb → Fin 32 × Fin 32, (∏ i : Fin cb, cbProbMask (ms i)) * blockCovExact (msOf ms) := by
      have hprod : ∀ ms : Fin cb → Fin 32 × Fin 32,
          (∏ i : Fin cb, cbProbMask (ms i)) =
          ∑ ys : Fin cb → Fin 3, if (fun i => cbMask3 (ys i)) = ms then ∏ i : Fin cb, cbWeight3 (ys i) else 0 := by
        intro ms; simp only [cbProbMask, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun ys _ => ?_
        by_cases h : (fun i => cbMask3 (ys i)) = ms
        · rw [if_pos h]; refine Finset.prod_congr rfl fun i _ => by rw [if_pos (congrFun h i)]
        · rw [if_neg h]
          have hex : ∃ i, cbMask3 (ys i) ≠ ms i := by
            by_contra hall; push Not at hall; exact h (funext hall)
          obtain ⟨i0, hi0⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)
      simp_rw [hprod, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ys _ => ?_
      rw [Finset.sum_eq_single (fun i => cbMask3 (ys i))]
      · rw [if_pos rfl]; rfl
      · intro ms _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrew]
    -- Apply `lastGroupDom_pow` on `cbStepDist`!
    have hpow := lastGroupDom_pow hD7 cbProbMask_nonneg lastGroupDom_cb1 cb
    have hbd := hpow (fun cs => (covEvalNat (covMerge (base0Cov ca w k) cs) : ℚ) / (D_COV : ℚ))
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun ms => blockCovExact (msOf ms)) (fun _ => blockCovExact_nonneg _)
      (fun ms cs hcs => by
        -- Show `base0Cov ca w k` is Sound on `{i | i.val < ca + w + k}` and merge with `cs` on `{i | ca + w + k ≤ i.val}`!
        let N := ca + w + k + cb
        let S_ca : Finset (Fin N) := Finset.univ.filter fun i => i.val < ca
        let S_w  : Finset (Fin N) := Finset.univ.filter fun i => ca ≤ i.val ∧ i.val < ca + w
        let S_k  : Finset (Fin N) := Finset.univ.filter fun i => ca + w ≤ i.val ∧ i.val < ca + w + k
        let S_cb : Finset (Fin N) := Finset.univ.filter fun i => ca + w + k ≤ i.val
        have hcard_w : S_w.card = w := by
          have hb : S_w.card = (Finset.univ : Finset (Fin w)).card :=
            Finset.card_bij (fun i hi => ⟨i.val - ca, by have := (Finset.mem_filter.mp hi).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => Fin.ext (by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
                have := congrArg (fun x : Fin w => x.val) h; dsimp at this; omega))
              (fun j _ => ⟨⟨ca + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩)
          rw [hb, Finset.card_fin]
        have hcard_k : S_k.card = k := by
          have hb : S_k.card = (Finset.univ : Finset (Fin k)).card :=
            Finset.card_bij (fun i hi => ⟨i.val - (ca + w), by have := (Finset.mem_filter.mp hi).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => Fin.ext (by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
                have := congrArg (fun x : Fin k => x.val) h; dsimp at this; omega))
              (fun j _ => ⟨⟨ca + w + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩)
          rw [hb, Finset.card_fin]
        have hsound_ca : (CovSummary.cutOnly (if 0 < ca then 1 else 0)).Sound S_ca
            (fun u => decide (0 < ca ∧ bitAt 1 u = true)) (fun _ => ∅) := by
          refine ⟨fun u hu => ?_, fun _ _ => rfl⟩
          rw [decide_eq_true_eq] at hu; rw [if_pos hu.1]; exact hu.2
        have hd1 : Disjoint S_ca S_w := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hsound_w := covAddRepeat_sound_fin 16 15 w S_ca S_w _ _ _ hd1 hcard_w hsound_ca
        have hd2 : Disjoint (S_ca ∪ S_w) S_k := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_union.mp h1 with ha | hw
          · have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp h2).2; omega
          · have := (Finset.mem_filter.mp hw).2; have := (Finset.mem_filter.mp h2).2; omega
        have hsound_base := covAddRepeat_sound_fin 0 31 k (S_ca ∪ S_w) S_k _ _ _ hd2 hcard_k hsound_w
        let embCb : Fin cb ↪ Fin N :=
          ⟨fun j => ⟨ca + w + k + j.val, by omega⟩,
            fun _ _ h => Fin.ext (by have := congrArg (fun x : Fin N => x.val) h; dsimp at this; omega)⟩
        have hcb_fin : cs.Sound (Finset.univ.map embCb)
            (fun u => @decide (∃ j : Fin cb, bitAt (ms j).1.val u = true) Fintype.decidableExistsFintype)
            (fun u => (Finset.univ.filter fun j : Fin cb => bitAt (ms j).2.val u = true).map embCb) := by
          let e0 : Fin (Fintype.card (Fin cb)) ↪ Fin N :=
            (Fintype.equivFin (Fin cb)).symm.toEmbedding.trans embCb
          have hs := covSummary_sound_emb e0 hcs
          have hS : (Finset.univ : Finset (Fin (Fintype.card (Fin cb)))).map e0 = Finset.univ.map embCb := by
            ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, e0, Function.Embedding.trans_apply,
              Equiv.toEmbedding_apply]
            exact ⟨fun ⟨a, h⟩ => ⟨(Fintype.equivFin (Fin cb)).symm a, h⟩,
              fun ⟨j, h⟩ => ⟨Fintype.equivFin (Fin cb) j, by simpa using h⟩⟩
          have hD : (fun u => ((Finset.univ.filter fun j : Fin cb => bitAt (ms j).2.val u = true).map
              (Fintype.equivFin (Fin cb)).toEmbedding).map e0) =
              fun u => (Finset.univ.filter fun j : Fin cb => bitAt (ms j).2.val u = true).map embCb := by
            funext u; ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, e0,
              Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
            exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ => ⟨j, hj, by simpa using h⟩,
              fun ⟨j, hj, h⟩ => ⟨Fintype.equivFin (Fin cb) j, ⟨j, hj, rfl⟩, by simpa using h⟩⟩
          rwa [hS, hD] at hs
        have hembCb : ∀ j : Fin cb, (embCb j).val = ca + w + k + j.val := fun _ => rfl
        have hd3 : Disjoint (S_ca ∪ S_w ∪ S_k) (Finset.univ.map embCb) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h2
          have hjv := hembCb j
          rcases Finset.mem_union.mp h1 with h12 | hk
          · rcases Finset.mem_union.mp h12 with ha | hw
            · have := (Finset.mem_filter.mp ha).2; omega
            · have := (Finset.mem_filter.mp hw).2; omega
          · have := (Finset.mem_filter.mp hk).2; omega
        have hmer := covSummary_sound_mono_set (Finset.subset_univ _)
          (CovSummary.Sound.merge hd3 hsound_base hcb_fin)
        have hmc_eq :
            (fun u => ((decide (0 < ca ∧ bitAt 1 u = true) || decide (0 < w ∧ bitAt 16 u = true)) ||
                decide (0 < k ∧ bitAt 0 u = true)) ||
                @decide (∃ j : Fin cb, bitAt (ms j).1.val u = true) Fintype.decidableExistsFintype) =
            donorsMc (fun i => (msOf ms i).1) := by
          funext u; apply Bool.eq_iff_iff.mpr
          simp only [donorsMc, Bool.or_eq_true, decide_eq_true_eq,
            show bitAt 0 u = false by fin_cases u <;> decide, Bool.false_eq_true, and_false, or_false]
          constructor
          · rintro ((⟨hca, hb⟩ | ⟨hw, hb⟩) | ⟨j, hj⟩)
            · exact ⟨⟨0, by omega⟩, by simp [msOf, hca, hb]⟩
            · exact ⟨⟨ca, by omega⟩, by simp [msOf, hw, hb]⟩
            · exact ⟨⟨ca + w + k + j.val, by omega⟩, by
                have h1 : ¬ (ca + w + k + j.val < ca) := by omega
                have h2 : ¬ (ca + w + k + j.val < ca + w) := by omega
                have h3 : ¬ (ca + w + k + j.val < ca + w + k) := by omega
                have h4 : ca + w + k + j.val - (ca + w + k) = j.val := by omega
                simpa [msOf, h1, h2, h3, h4] using hj⟩
          · rintro ⟨i, hi⟩
            unfold msOf at hi
            split_ifs at hi with h1 h2 h3
            · exact Or.inl (Or.inl ⟨by omega, hi⟩)
            · exact Or.inl (Or.inr ⟨by omega, hi⟩)
            · simp [bitAt] at hi
            · exact Or.inr ⟨⟨i.val - (ca + w + k), by omega⟩, hi⟩
        have hD_eq :
            (fun u : Fin 5 =>
              ((∅ ∪ if bitAt 15 u = true then S_w else ∅) ∪ if bitAt 31 u = true then S_k else ∅) ∪
              (Finset.univ.filter fun j : Fin cb => bitAt (ms j).2.val u = true).map embCb) =
            donorsD (fun i => (msOf ms i).2) := by
          funext u; ext i
          simp only [donorsD, Finset.empty_union, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, show bitAt 31 u = true by fin_cases u <;> decide, ↓reduceIte]
          constructor
          · rintro ((hw | hk) | ⟨j, hj, rfl⟩)
            · split_ifs at hw with hb
              · have h := (Finset.mem_filter.mp hw).2
                have h1 : ¬ i.val < ca := by omega
                simp [msOf, h1, h.2, hb]
              · simp at hw
            · have h := (Finset.mem_filter.mp hk).2
              have h1 : ¬ i.val < ca := by omega
              have h2 : ¬ i.val < ca + w := by omega
              simp [msOf, h1, h2, h.2, show bitAt 31 u = true by fin_cases u <;> decide]
            · have h1 : ¬ (ca + w + k + j.val < ca) := by omega
              have h2 : ¬ (ca + w + k + j.val < ca + w) := by omega
              have h3 : ¬ (ca + w + k + j.val < ca + w + k) := by omega
              have h4 : ca + w + k + j.val - (ca + w + k) = j.val := by omega
              have hev : (embCb j).val = ca + w + k + j.val := rfl
              simpa [msOf, hev, h1, h2, h3, h4] using hj
          · intro hi
            unfold msOf at hi
            split_ifs at hi with h1 h2 h3
            · simp [bitAt] at hi
            · exact Or.inl (Or.inl (by rw [if_pos hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
            · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
            · exact Or.inr ⟨⟨i.val - (ca + w + k), by omega⟩, hi,
                Fin.ext (by rw [hembCb]; dsimp only; omega)⟩
        rw [hmc_eq, hD_eq] at hmer
        have hce := blockCovExact_le_covEval (ms := msOf ms) hmer
        exact hce.trans (by rw [show (D_COV : ℚ) = (10 ^ 9 : ℚ) by norm_num [D_COV]]; exact covEval_le_covEvalNat _)
      )
    refine hbd.trans ?_
    rw [list_sum_mul_div_const (convolveLastPow cbStepDist 7 cb)
      (fun cs => (covEvalNat (covMerge (base0Cov ca w k) cs) : ℚ)) (D_COV : ℚ)]
    have hcast :
        (((convolveLastPow cbStepDist 7 cb).map fun e =>
          (e.2 : ℚ) * (covEvalNat (covMerge (base0Cov ca w k) e.1) : ℚ)).sum) =
        (((convolveLastPow cbStepDist 7 cb).map fun e =>
          e.2 * covEvalNat (covMerge (base0Cov ca w k) e.1)).sum : ℚ) := by
      generalize convolveLastPow cbStepDist 7 cb = L
      induction L with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]
    rw [hcast]
    exact div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDCOV) (Nat.cast_nonneg _)

theorem evalJ1Nat_sound (q sa sb o : ℕ) (hsb : sb ≤ q) :
    (∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys)) ≤
      (evalJ1Nat (seamSbPows q) sa sb o : ℚ) / (D_CONV : ℚ) := by
  unfold seamSbPows
  set sbPows := (List.range (q + 1)).map fun c =>
    (convolveLastPow sbStepDist 15 c).map fun e => (e.1, covMask e.1, e.2)
  have hD15 : (0 : ℕ) < 15 := by decide
  have hDC : 0 < D_CONV := by decide
  have hDCOV : 0 < D_COV := by decide
  unfold evalJ1Nat
  by_cases hso : sb = 0 ∧ o = 0
  · obtain ⟨rfl, rfl⟩ := hso
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.cast_zero, zero_div]
    refine Finset.sum_nonpos fun ys _ => ?_
    have hcov0 : blockCovExact (canonB1 sa 0 0 ys) = 0 := by
      have hsound1 : (CovSummary.cutOnly 1).Sound Finset.univ
          (donorsMc fun i => (canonB1 sa 0 0 ys i).1)
          (donorsD fun i => (canonB1 sa 0 0 ys i).2) := by
        refine ⟨fun u hu => ?_, fun u _ => ?_⟩
        · unfold donorsMc at hu; rw [decide_eq_true_eq] at hu; obtain ⟨i, hi⟩ := hu
          unfold canonB1 at hi
          have hlt : i.val < sa := by omega
          simp only [dif_pos hlt] at hi; exact hi
        · ext i; simp only [donorsD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          unfold canonB1; have hlt : i.val < sa := by omega
          simp only [dif_pos hlt]; fin_cases u <;> decide
      have hle := blockCovExact_le_covEval hsound1
      have h0 : covEval (.cutOnly 1) = 0 := by unfold covEval; decide
      exact le_antisymm (hle.trans_eq h0) (blockCovExact_nonneg _)
    rw [hcov0, mul_zero]
  · have hcond : ((sb == 0) && (o == 0)) = false := by
      rcases not_and_or.mp hso with hsb0 | ho0
      · simp [beq_false_of_ne hsb0]
      · simp [beq_false_of_ne ho0]
    rw [if_neg (by simp [hcond])]
    dsimp only
    rw [list_getD_map_range (q + 1) _ [] sb (by omega), foldl_covMerge_eq]
    let msOf : (Fin sb → Fin 32 × Fin 32) → Fin (sa + o + sb) → Fin 32 × Fin 32 := fun ms i =>
      if _ : i.val < sa then (⟨1, by decide⟩, ⟨0, by decide⟩)
      else if h2 : i.val < sa + o then (⟨0, by decide⟩, ⟨31, by decide⟩)
      else ms ⟨i.val - (sa + o), by omega⟩
    have hrew : (∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys)) =
        ∑ ms : Fin sb → Fin 32 × Fin 32, (∏ j : Fin sb, sbProbMask (ms j)) * blockCovExact (msOf ms) := by
      have hprod : ∀ ms : Fin sb → Fin 32 × Fin 32,
          (∏ j : Fin sb, sbProbMask (ms j)) =
          ∑ ys : Fin sb → Fin 4, if (fun j => sbMask4 (ys j)) = ms then ∏ j : Fin sb, sbWeight4 (ys j) else 0 := by
        intro ms; simp only [sbProbMask, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun ys _ => ?_
        by_cases h : (fun j => sbMask4 (ys j)) = ms
        · rw [if_pos h]; refine Finset.prod_congr rfl fun j _ => by rw [if_pos (congrFun h j)]
        · rw [if_neg h]
          have hex : ∃ j, sbMask4 (ys j) ≠ ms j := by
            by_contra hall; push Not at hall; exact h (funext hall)
          obtain ⟨j0, hj0⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
      simp_rw [hprod, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ys _ => ?_
      rw [Finset.sum_eq_single (fun j => sbMask4 (ys j))]
      · rw [if_pos rfl]; rfl
      · intro ms _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrew]
    have hpow := lastGroupDom_pow hD15 sbProbMask_nonneg lastGroupDom_sb1 sb
    have hbd := hpow (fun cs => (covEvalNat (covMerge (base1Cov sa o) cs) : ℚ) / (D_COV : ℚ))
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun ms => blockCovExact (msOf ms)) (fun _ => blockCovExact_nonneg _)
      (fun ms cs hcs => by
        let N := sa + o + sb
        let S_sa : Finset (Fin N) := Finset.univ.filter fun i => i.val < sa
        let S_o  : Finset (Fin N) := Finset.univ.filter fun i => sa ≤ i.val ∧ i.val < sa + o
        have hcard_o : S_o.card = o := by
          have hb : S_o.card = (Finset.univ : Finset (Fin o)).card :=
            Finset.card_bij (fun i hi => ⟨i.val - sa, by have := (Finset.mem_filter.mp hi).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => Fin.ext (by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
                have := congrArg (fun x : Fin o => x.val) h; dsimp at this; omega))
              (fun j _ => ⟨⟨sa + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩)
          rw [hb, Finset.card_fin]
        have hsound_sa : (CovSummary.cutOnly (if 0 < sa then 1 else 0)).Sound S_sa
            (fun u => decide (0 < sa ∧ bitAt 1 u = true)) (fun _ => ∅) := by
          refine ⟨fun u hu => ?_, fun _ _ => rfl⟩
          rw [decide_eq_true_eq] at hu; rw [if_pos hu.1]; exact hu.2
        have hd1 : Disjoint S_sa S_o := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hsound_base := covAddRepeat_sound_fin 0 31 o S_sa S_o _ _ _ hd1 hcard_o hsound_sa
        let embSb : Fin sb ↪ Fin N :=
          ⟨fun j => ⟨sa + o + j.val, by omega⟩,
            fun _ _ h => Fin.ext (by have := congrArg (fun x : Fin N => x.val) h; dsimp at this; omega)⟩
        have hsb_fin : cs.Sound (Finset.univ.map embSb)
            (fun u => @decide (∃ j : Fin sb, bitAt (ms j).1.val u = true) Fintype.decidableExistsFintype)
            (fun u => (Finset.univ.filter fun j : Fin sb => bitAt (ms j).2.val u = true).map embSb) := by
          let e0 : Fin (Fintype.card (Fin sb)) ↪ Fin N :=
            (Fintype.equivFin (Fin sb)).symm.toEmbedding.trans embSb
          have hs := covSummary_sound_emb e0 hcs
          have hS : (Finset.univ : Finset (Fin (Fintype.card (Fin sb)))).map e0 = Finset.univ.map embSb := by
            ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, e0, Function.Embedding.trans_apply,
              Equiv.toEmbedding_apply]
            exact ⟨fun ⟨a, h⟩ => ⟨(Fintype.equivFin (Fin sb)).symm a, h⟩,
              fun ⟨j, h⟩ => ⟨Fintype.equivFin (Fin sb) j, by simpa using h⟩⟩
          have hD : (fun u => ((Finset.univ.filter fun j : Fin sb => bitAt (ms j).2.val u = true).map
              (Fintype.equivFin (Fin sb)).toEmbedding).map e0) =
              fun u => (Finset.univ.filter fun j : Fin sb => bitAt (ms j).2.val u = true).map embSb := by
            funext u; ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, e0,
              Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
            exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ => ⟨j, hj, by simpa using h⟩,
              fun ⟨j, hj, h⟩ => ⟨Fintype.equivFin (Fin sb) j, ⟨j, hj, rfl⟩, by simpa using h⟩⟩
          rwa [hS, hD] at hs
        have hembSb : ∀ j : Fin sb, (embSb j).val = sa + o + j.val := fun _ => rfl
        have hd2 : Disjoint (S_sa ∪ S_o) (Finset.univ.map embSb) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h2
          have hjv := hembSb j
          rcases Finset.mem_union.mp h1 with ha | ho
          · have := (Finset.mem_filter.mp ha).2; omega
          · have := (Finset.mem_filter.mp ho).2; omega
        have hmer := covSummary_sound_mono_set (Finset.subset_univ _)
          (CovSummary.Sound.merge hd2 hsound_base hsb_fin)
        have hmc_eq :
            (fun u => (decide (0 < sa ∧ bitAt 1 u = true) || decide (0 < o ∧ bitAt 0 u = true)) ||
              @decide (∃ j : Fin sb, bitAt (ms j).1.val u = true) Fintype.decidableExistsFintype) =
            donorsMc (fun i => (msOf ms i).1) := by
          funext u; apply Bool.eq_iff_iff.mpr
          simp only [donorsMc, Bool.or_eq_true, decide_eq_true_eq,
            show bitAt 0 u = false by fin_cases u <;> decide, Bool.false_eq_true, and_false, or_false]
          constructor
          · rintro (⟨hsa, hb⟩ | ⟨j, hj⟩)
            · exact ⟨⟨0, by omega⟩, by simp [msOf, hsa, hb]⟩
            · exact ⟨⟨sa + o + j.val, by omega⟩, by
                have h1 : ¬ (sa + o + j.val < sa) := by omega
                have h2 : ¬ (sa + o + j.val < sa + o) := by omega
                have h3 : sa + o + j.val - (sa + o) = j.val := by omega
                simpa [msOf, h1, h2, h3] using hj⟩
          · rintro ⟨i, hi⟩
            unfold msOf at hi
            split_ifs at hi with h1 h2
            · exact Or.inl ⟨by omega, hi⟩
            · simp [bitAt] at hi
            · exact Or.inr ⟨⟨i.val - (sa + o), by omega⟩, hi⟩
        have hD_eq :
            (fun u : Fin 5 => (∅ ∪ if bitAt 31 u = true then S_o else ∅) ∪
              (Finset.univ.filter fun j : Fin sb => bitAt (ms j).2.val u = true).map embSb) =
            donorsD (fun i => (msOf ms i).2) := by
          funext u; ext i
          simp only [donorsD, Finset.empty_union, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, show bitAt 31 u = true by fin_cases u <;> decide, ↓reduceIte]
          constructor
          · rintro (ho | ⟨j, hj, rfl⟩)
            · have h := (Finset.mem_filter.mp ho).2
              have h1 : ¬ i.val < sa := by omega
              simp [msOf, h1, h.2, show bitAt 31 u = true by fin_cases u <;> decide]
            · have h1 : ¬ (sa + o + j.val < sa) := by omega
              have h2 : ¬ (sa + o + j.val < sa + o) := by omega
              have h3 : sa + o + j.val - (sa + o) = j.val := by omega
              have hev : (embSb j).val = sa + o + j.val := rfl
              simpa [msOf, hev, h1, h2, h3] using hj
          · intro hi
            unfold msOf at hi
            split_ifs at hi with h1 h2
            · simp [bitAt] at hi
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            · exact Or.inr ⟨⟨i.val - (sa + o), by omega⟩, hi,
                Fin.ext (by rw [hembSb]; dsimp only; omega)⟩
        rw [hmc_eq, hD_eq] at hmer
        have hce := blockCovExact_le_covEval (ms := msOf ms) hmer
        exact hce.trans (by rw [show (D_COV : ℚ) = (10 ^ 9 : ℚ) by norm_num [D_COV]]; exact covEval_le_covEvalNat _)
      )
    refine hbd.trans ?_
    rw [list_sum_mul_div_const (convolveLastPow sbStepDist 15 sb)
      (fun cs => (covEvalNat (covMerge (base1Cov sa o) cs) : ℚ)) (D_COV : ℚ)]
    have hcast :
        (((convolveLastPow sbStepDist 15 sb).map fun e =>
          (e.2 : ℚ) * (covEvalNat (covMerge (base1Cov sa o) e.1) : ℚ)).sum) =
        (((convolveLastPow sbStepDist 15 sb).map fun e =>
          e.2 * covEvalNat (covMerge (base1Cov sa o) e.1)).sum : ℚ) := by
      generalize convolveLastPow sbStepDist 15 sb = L
      induction L with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]
    rw [hcast]
    exact div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDCOV) (Nat.cast_nonneg _)

/-- Adding zero-mask `(0, 0)` donors does not change `blockCovExact`. -/
theorem blockCovExact_embed_zero {m q : ℕ}
    (ms : Fin m → Fin 32 × Fin 32) (f : Fin q → Fin 32 × Fin 32)
    (emb : Fin m ↪ Fin q)
    (hemb : ∀ i : Fin m, f (emb i) = ms i)
    (hzero : ∀ j : Fin q, j ∉ Set.range emb → f j = zeroMask5) :
    blockCovExact f = blockCovExact ms := by
  unfold blockCovExact avgK
  let e : (Fin q → Fin rankCount) ≃ (Fin m → Fin rankCount) × ({j : Fin q // j ∉ Set.range emb} → Fin rankCount) :=
    { toFun := fun g => (fun i => g (emb i), fun j => g j.1)
      invFun := fun p j => if h : j ∈ Set.range emb then p.1 (Classical.choose h) else p.2 ⟨j, h⟩
      left_inv := fun g => by
        funext j; by_cases h : j ∈ Set.range emb
        · simp only [dif_pos h]; congr 1; exact Classical.choose_spec h
        · simp [h]
      right_inv := fun ⟨g1, g2⟩ => by
        apply Prod.ext <;> funext x
        · have h : emb x ∈ Set.range emb := ⟨x, rfl⟩
          simp only [dif_pos h]; congr 1; exact emb.injective (Classical.choose_spec h)
        · simp [x.2] }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hconst : ∀ (g1 : Fin m → Fin rankCount) (g2 : {j : Fin q // j ∉ Set.range emb} → Fin rankCount),
      blockHeight (donorsMc fun j => (f j).1) (donorsD fun j => (f j).2)
        (fun j => wordVec (e.symm (g1, g2) j)) =
      blockHeight (donorsMc fun i => (ms i).1) (donorsD fun i => (ms i).2)
        (fun i => wordVec (g1 i)) := by
    intro g1 g2; funext u; unfold blockHeight donorsMc donorsD
    have hmc : decide (∃ j : Fin q, bitAt (f j).1.val u = true) =
        decide (∃ i : Fin m, bitAt (ms i).1.val u = true) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hr : j ∈ Set.range emb
        · obtain ⟨i, rfl⟩ := hr; exact ⟨i, by rwa [hemb i] at hj⟩
        · rw [hzero j hr] at hj; simp [zeroMask5, bitAt] at hj
      · rintro ⟨i, hi⟩; exact ⟨emb i, by rwa [hemb i]⟩
    dsimp only
    simp only [hmc]
    split_ifs
    · rfl
    · have hD : (Finset.univ.filter fun j : Fin q => bitAt (f j).2.val u = true) =
          (Finset.univ.filter fun i : Fin m => bitAt (ms i).2.val u = true).map emb := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hj
          by_cases hr : j ∈ Set.range emb
          · obtain ⟨i, rfl⟩ := hr; exact ⟨i, by rwa [hemb i] at hj, rfl⟩
          · rw [hzero j hr] at hj; simp [zeroMask5, bitAt] at hj
        · rintro ⟨i, hi, rfl⟩; rwa [hemb i]
      rw [hD, Finset.sup_map]
      refine Finset.sup_congr rfl fun i _ => ?_
      have h : emb i ∈ Set.range emb := ⟨i, rfl⟩
      have hch : Classical.choose h = i := emb.injective (Classical.choose_spec h)
      have hev : e.symm (g1, g2) (emb i) = g1 i := by
        show (if h' : emb i ∈ Set.range emb then g1 (Classical.choose h') else g2 ⟨emb i, h'⟩) = g1 i
        rw [dif_pos h, hch]
      dsimp only [Function.comp_apply]
      rw [hev]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hcardC : Fintype.card {j : Fin q // j ∉ Set.range emb} = q - m := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun j : Fin q => j ∉ Set.range emb) =
        Finset.univ \ (Finset.univ.map emb) := by
      ext j; simp [Finset.mem_sdiff, Finset.mem_map, Set.mem_range]
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_map, Finset.card_fin, Finset.card_fin]
  have hm_le : m ≤ q := by
    have := Fintype.card_le_of_injective emb emb.injective
    simpa using this
  rw [Fintype.card_fun, Fintype.card_fin, hcardC, Nat.cast_pow, mul_div_assoc,
    show (rankCount : ℚ) ^ q = (rankCount : ℚ) ^ (q - m) * (rankCount : ℚ) ^ m by
      rw [← pow_add, Nat.sub_add_cancel hm_le]]
  have hrc : ((rankCount : ℚ) ^ (q - m)) ≠ 0 := pow_ne_zero _ (by norm_num [rankCount])
  rw [← mul_div_assoc, mul_div_mul_left _ _ hrc]

/-- Reusable exact block-2 expectation for fixed 7-role counts `(ot, ca, cb, o, w, sa, sb)` summing to `q`. -/
def b2ExactCounts (q ot ca cb o w sa sb : ℕ) (_hsum : ot + ca + cb + o + w + sa + sb = q) : ℚ :=
  let T := ((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot
  let probT : T → BlockOut → ℚ :=
    Sum.elim (Sum.elim (Sum.elim (fun _ => blockProb .ON_0) (fun _ => blockProb .W1_a))
      (fun _ => blockProb .W1_b)) (fun _ => blockProb .W2)
  let eT : T ≃ Fin (o + ca + cb + ot) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _) |>.trans finSumFinEquiv
  ∑ xs : T → BlockOut, (∏ d : T, probT d (xs d)) *
    (blockCovExact (fun i : Fin (o + ca + cb + ot) => (xs (eT.symm i)).2) *
     ringMultiValVec 6 (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec))

theorem evalB2FastNat_sound (S_Y q ot ca cb o w sa sb : ℕ) (_hSY : 0 < S_Y)
    (hsum : ot + ca + cb + o + w + sa + sb = q)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (hy6 : ∀ sts : Fin q → RState,
      ringMultiVal 6 sts ≤ (y6Trie.get 7 (proj (Vec17.ofStateVec (countVec sts))) : ℚ) / (S_Y : ℚ)) :
    b2ExactCounts q ot ca cb o w sa sb hsum ≤
      (evalB2FastNat o ca cb ot (fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu))) : ℚ) / (S_Y : ℚ) := by
  have hDP : 0 < D_PMF := by decide
  have hDC : 0 < D_CONV := by decide
  let yOfOn : ℕ → ℕ := fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu))
  let hOn := onDistDom_stepN (onDistDom_empty (fun _ => blockProb .ON_0)) hDP
    (blockProb_nonneg .ON_0) (blockProb_adj1_zero_all .ON_0) (offEndProb_le_nat .ON_0) (onEndProb_le_nat .ON_0) o
  have hOn' : OnDistDom (fun _ : Fin o => blockProb .ON_0) D_CONV
      (onDistStepN D_PMF (offEndNat .ON_0) (onEndNat .ON_0) o onDistUnit) := by
    let e0 : Fin 0 ⊕ Fin o ≃ Fin o :=
      { toFun := fun x => match x with | Sum.inl j => j.elim0 | Sum.inr i => i
        invFun := Sum.inr, left_inv := fun x => by cases x with | inl j => exact j.elim0 | inr _ => rfl
        right_inv := fun _ => rfl }
    refine onDistDom_equiv e0 ?_
    have heq : (fun x : Fin 0 ⊕ Fin o => blockProb .ON_0) =
        Sum.elim (fun _ : Fin 0 => blockProb .ON_0) (fun _ : Fin o => blockProb .ON_0) := by
      funext x; cases x <;> rfl
    rw [heq]; exact hOn
  have hCa := onDistDom_stepN hOn' hDP (blockProb_nonneg .W1_a) (blockProb_adj1_zero_all .W1_a)
    (offEndProb_le_nat .W1_a) (onEndProb_le_nat .W1_a) ca
  have hCb := onDistDom_stepN hCa hDP (blockProb_nonneg .W1_b) (blockProb_adj1_zero_all .W1_b)
    (offEndProb_le_nat .W1_b) (onEndProb_le_nat .W1_b) cb
  have hAll := onDistDom_stepN hCb hDP (blockProb_nonneg .W2) (blockProb_adj1_zero_all .W2)
    (offEndProb_le_nat .W2) (onEndProb_le_nat .W2) ot
  unfold b2ExactCounts evalB2FastNat
  dsimp only
  let eT : (((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot) ≃ Fin (o + ca + cb + ot) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _) |>.trans finSumFinEquiv
  have hbd := hAll (fun nu => (yOfOn nu : ℚ) / (S_Y : ℚ))
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun xs => blockCovExact (fun i : Fin (o + ca + cb + ot) => (xs (eT.symm i)).2) *
      ringMultiValVec 6 (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec))
    (fun _ => mul_nonneg (blockCovExact_nonneg _) (ringMultiValVec_nonneg 6 _))
    (fun xs hnadj => by
      have hcov1 : blockCovExact (fun i : Fin (o + ca + cb + ot) => (xs (eT.symm i)).2) *
            ringMultiValVec 6 (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec) ≤
          ringMultiValVec 6 (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (blockCovExact_le_one _) (ringMultiValVec_nonneg 6 _)
      refine hcov1.trans ?_
      set nu := (Finset.univ.filter fun i => isOnRState (xs i).1 = true).card
      have hnu_le : nu ≤ q := by
        have h1 := Finset.card_filter_le (Finset.univ : Finset (((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot))
          (fun i => isOnRState (xs i).1 = true)
        simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h1; omega
      -- Construct a `Fin q → RState` with `countVec = vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec`!
      have hv_sum : (Vec17.ofStateVec (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec)).sum = q := by
        rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec]
        simp only [vecAdd, Finset.sum_add_distrib, ← Vec17.sum_eq_finset_sum]
        have hs1 : ∑ s : RState, subCountVec xs s = o + ca + cb + ot := by
          have := sum_countVec (fun i : Fin (o + ca + cb + ot) => (xs (eT.symm i)).1)
          refine Eq.trans ?_ this
          refine Finset.sum_congr rfl fun s _ => ?_
          unfold subCountVec countVec
          refine Finset.card_bij (fun d _ => eT d) (fun d hd => ?_) (fun _ _ _ _ h => eT.injective h) (fun j hj => ?_)
          · rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, by simpa using hd.2⟩
          · rw [Finset.mem_filter] at hj
            exact ⟨eT.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, eT.apply_symm_apply j⟩
        have hs2 : (mkDetVec sa sb w).sum = sa + sb + w := by simp [mkDetVec, Vec17.sum, Vec17.zero]
        omega
      let stsTot : Fin q → RState := fun i =>
        Vec17.rep (Vec17.ofStateVec (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec)) (i.cast hv_sum.symm)
      have hcntTot : countVec stsTot = vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec := by
        have h1 := Vec17.countVec_rep (Vec17.ofStateVec (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec))
        rw [Vec17.toStateVec_ofStateVec] at h1
        refine Eq.trans ?_ h1; funext s; unfold countVec stsTot
        refine Finset.card_bij (fun i _ => i.cast hv_sum.symm) (fun i hi => ?_)
          (fun _ _ _ _ h => Fin.cast_injective _ h) (fun j hj => ?_)
        · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
        · rw [Finset.mem_filter] at hj
          exact ⟨j.cast hv_sum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact hj.2⟩, Fin.ext rfl⟩
      have hnadjTot : ∀ i : Fin q, stsTot i ≠ .ADJ1 := by
        intro i hi
        have hpos : 0 < countVec stsTot .ADJ1 :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        rw [hcntTot] at hpos
        have h0 : vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec .ADJ1 = 0 := by
          simp only [vecAdd, mkDetVec, Vec17.toStateVec, Vec17.get, Vec17.zero, add_zero, subCountVec]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro d _; exact hnadj d
        omega
      have honTot : (Finset.univ.filter fun i : Fin q => isOnRState (stsTot i) = true).card = nu := by
        have hsumOn : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : α → RState),
            (Finset.univ.filter fun i : α => isOnRState (f i) = true).card =
            (Finset.univ.filter fun i : α => f i = .ON_0).card +
            (Finset.univ.filter fun i : α => f i = .ON_W).card +
            (Finset.univ.filter fun i : α => f i = .ON_P).card := by
          intro α _ _ f
          have hdisj1 : Disjoint (Finset.univ.filter fun i : α => f i = .ON_0)
              (Finset.univ.filter fun i : α => f i = .ON_W) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            rw [e1] at e2; cases e2
          have hdisj2 : Disjoint ((Finset.univ.filter fun i : α => f i = .ON_0) ∪
              (Finset.univ.filter fun i : α => f i = .ON_W))
              (Finset.univ.filter fun i : α => f i = .ON_P) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have e2 := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_union.mp h1 with h1 | h1 <;>
              (have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e2; cases e2)
          have hunion : (Finset.univ.filter fun i : α => isOnRState (f i) = true) =
              ((Finset.univ.filter fun i : α => f i = .ON_0) ∪
               (Finset.univ.filter fun i : α => f i = .ON_W)) ∪
              (Finset.univ.filter fun i : α => f i = .ON_P) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            cases f i <;> decide
          rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
        dsimp only [nu]
        rw [hsumOn stsTot, hsumOn (fun i => (xs i).1)]
        have h0 := congrFun hcntTot .ON_0
        have hW := congrFun hcntTot .ON_W
        have hP := congrFun hcntTot .ON_P
        simp only [countVec, vecAdd, subCountVec, mkDetVec, Vec17.toStateVec, Vec17.get, Vec17.zero, add_zero] at h0 hW hP
        omega
      have hleMax : VecLe (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec) (Vec17.maxOnP q nu).toStateVec := by
        generalize stsTot = f at hcntTot hnadjTot honTot
        rw [← hcntTot, Vec17.toStateVec_maxOnP, ← honTot]
        exact countVec_le_vecMaxOnP (fun i => (f i, zeroMask5)) hnadjTot
      refine (ringMultiValVec_mono 6 hleMax).trans ?_
      have hsumMax : (Vec17.maxOnP q nu).sum = q := by simp only [Vec17.maxOnP, Vec17.sum, Vec17.zero]; omega
      exact ringMultiValVec_le_of_bound (proj := proj)
        (y := fun idx => (y6Trie.get 7 idx : ℚ) / (S_Y : ℚ)) hy6 (Vec17.maxOnP q nu) hsumMax)
  rw [onDistEvalNat_cast, div_div, mul_comm (S_Y : ℚ) (D_CONV : ℚ), ← div_div] at hbd
  exact hbd.trans (div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDC) (Nat.cast_nonneg _))

/-- Helper: 1-group jump-cap tail bound for `s ∈ {.W1_a, .W1_b, .W2}` (stay state off-path!). -/
theorem seam_one_tail_bound {ιRest : Type*} [Fintype ιRest] [DecidableEq ιRest]
    (S_Y _q k_jump c : ℕ) (_hSY : 0 < S_Y) (s : RState) (hstOff : isOnRState (stayRState s) = false)
    (hstNadj : stayRState s ≠ .ADJ1)
    {probRest : ιRest → BlockOut → ℚ} (hprobRest : ∀ d x, 0 ≤ probRest d x)
    {dRest : List ℕ} (hRestOn : OnDistDom probRest D_CONV dRest)
    (yOfOn : ℕ → ℕ)
    (F : (ιRest → BlockOut) → (Fin c → BlockOut) → ℚ)
    (hFnn : ∀ xr xc, 0 ≤ F xr xc)
    (hF_perm : ∀ xr (σ : Equiv.Perm (Fin c)) xc, F xr (xc ∘ σ) = F xr xc)
    (hF_bd : ∀ xr xc, (∀ i, (xr i).1 ≠ .ADJ1) → (∀ j, (xc j).1 ≠ .ADJ1) →
      F xr xc ≤ (yOfOn ((Finset.univ.filter fun i : ιRest => isOnRState (xr i).1 = true).card +
        (Finset.univ.filter fun j : Fin c => isOnRState (xc j).1 = true).card) : ℚ) / (S_Y : ℚ)) :
    (∑ xr : ιRest → BlockOut, ∑ xc : Fin c → BlockOut,
      if k_jump < (Finset.univ.filter fun j : Fin c => xc j ≠ stayOutOf s).card then
        (∏ i, probRest i (xr i)) * (∏ j, blockProb s (xc j)) * F xr xc
      else 0) ≤
    ((if k_jump < c then
        tailStepLoop c (stayProbNat s) (leaveOffNat s) (leaveOnNat s) yOfOn
          (c - k_jump) (k_jump + 1) (chooseFastStep c (k_jump + 1))
          (onDistStepN D_PMF (leaveOffNat s) (leaveOnNat s) (k_jump + 1) dRest) 0
      else 0 : ℕ) : ℚ) / (((D_CONV ^ 2 : ℕ) : ℚ) * (S_Y : ℚ)) := by
  have hDP : 0 < D_PMF := by decide
  have hDC : 0 < D_CONV := by decide
  rw [Finset.sum_comm]
  let G : (Fin c → BlockOut) → ℚ := fun xc =>
    if k_jump < (Finset.univ.filter fun j : Fin c => xc j ≠ stayOutOf s).card then
      ∑ xr : ιRest → BlockOut, (∏ i, probRest i (xr i)) * F xr xc
    else 0
  have hrew : (∑ xc : Fin c → BlockOut, ∑ xr : ιRest → BlockOut,
      if k_jump < (Finset.univ.filter fun j : Fin c => xc j ≠ stayOutOf s).card then
        (∏ i, probRest i (xr i)) * (∏ j, blockProb s (xc j)) * F xr xc else 0) =
      ∑ xc : Fin c → BlockOut, (∏ j : Fin c, blockProb s (xc j)) * G xc := by
    refine Finset.sum_congr rfl fun xc _ => ?_
    unfold G; split_ifs
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xr _ => by ring
    · simp
  rw [hrew]
  have hG_perm : ∀ (σ : Equiv.Perm (Fin c)) xc, G (xc ∘ σ) = G xc := by
    intro σ xc; unfold G
    have hcnt : (Finset.univ.filter fun j : Fin c => xc (σ j) ≠ stayOutOf s).card =
        (Finset.univ.filter fun j : Fin c => xc j ≠ stayOutOf s).card := by
      refine Finset.card_bij (fun j _ => σ j) (fun j hj => ?_)
        (fun _ _ _ _ h => σ.injective h) (fun j hj => ?_)
      · rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩
      · rw [Finset.mem_filter] at hj
        exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj.2⟩, σ.apply_symm_apply j⟩
    change (if k_jump < (Finset.univ.filter fun j : Fin c => xc (σ j) ≠ stayOutOf s).card then
        ∑ xr : ιRest → BlockOut, (∏ i, probRest i (xr i)) * F xr (xc ∘ σ) else 0) = _
    rw [hcnt]; split_ifs
    · refine Finset.sum_congr rfl fun xr _ => congrArg _ (hF_perm xr σ xc)
    · rfl
  rw [iid_stay_leave_split (blockProb s) (stayOutOf s) c G hG_perm]
  change (∑ m ∈ Finset.range (c + 1), (Nat.choose c m : ℚ) * stateStayProb s ^ (c - m) *
    ∑ ys : Fin m → BlockOut, (∏ j : Fin m, stateLeaveProb s (ys j)) *
      G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s)) ≤ _
  by_cases hkc : k_jump < c
  · rw [if_pos hkc, chooseFastStep_eq, tailStepLoop_eq]; simp only [zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (c + 1)) (fun m => k_jump < m)]
    have h0 : ∑ m ∈ (Finset.range (c + 1)).filter (fun m => ¬ k_jump < m),
        (Nat.choose c m : ℚ) * stateStayProb s ^ (c - m) *
          ∑ ys : Fin m → BlockOut, (∏ j : Fin m, stateLeaveProb s (ys j)) *
            G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_le : m ≤ k_jump := by have := (Finset.mem_filter.mp hm).2; omega
      have hm_c : m ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hys0 : ∑ ys : Fin m → BlockOut, (∏ j : Fin m, stateLeaveProb s (ys j)) *
          G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) = 0 := by
        refine Finset.sum_eq_zero fun ys _ => ?_
        have hcle : (Finset.univ.filter fun d : Fin c =>
            (if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) ≠ stayOutOf s).card ≤ m := by
          have hsub : (Finset.univ.filter fun d : Fin c =>
              (if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) ≠ stayOutOf s) ⊆
              Finset.univ.filter fun d : Fin c => d.val < m := by
            intro d hd; rw [Finset.mem_filter] at hd ⊢; refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot; exact hd.2 (by simp [hnot])
          calc _ ≤ (Finset.univ.filter fun d : Fin c => d.val < m).card := Finset.card_le_card hsub
            _ = m := by
              have hb : (Finset.univ.filter fun d : Fin c => d.val < m).card = (Finset.univ : Finset (Fin m)).card :=
                Finset.card_bij (fun d hd => ⟨d.val, (Finset.mem_filter.mp hd).2⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin m => x.val) h))
                  (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              rw [hb, Finset.card_fin]
        have hG0 : G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) = 0 := by
          unfold G; dsimp only; rw [if_neg (by omega)]
        rw [hG0, mul_zero]
      rw [hys0, mul_zero]
    rw [h0, add_zero]
    have hfilt : (Finset.range (c + 1)).filter (fun m => k_jump < m) =
        (Finset.range (c - k_jump)).image (fun j => k_jump + 1 + j) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨m - (k_jump + 1), by omega, by omega⟩, fun ⟨j, hj, heq⟩ => ⟨by omega, by omega⟩⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h => by omega), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < c - k_jump := Finset.mem_range.mp hj
    set m := k_jump + 1 + j
    have hm_c : m ≤ c := by omega
    have hnadj_lv : ∀ ms, stateLeaveProb s (.ADJ1, ms) = 0 := fun ms => by
      unfold stateLeaveProb; split_ifs; rfl; exact blockProb_adj1_zero_all s ms
    have hcomb := onDistDom_stepN hRestOn hDP (stateLeaveProb_nonneg s) hnadj_lv
      (stateLeaveOffProb_le_nat s) (stateLeaveOnProb_le_nat s) m
    have hinner :
        (∑ ys : Fin m → BlockOut, (∏ i : Fin m, stateLeaveProb s (ys i)) *
          G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s)) ≤
        (onDistEvalNat yOfOn (onDistStepN D_PMF (leaveOffNat s) (leaveOnNat s) m dRest) : ℚ) /
          ((D_CONV : ℚ) * (S_Y : ℚ)) := by
      have hGle : ∀ ys : Fin m → BlockOut,
          G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) ≤
          ∑ xr : ιRest → BlockOut, (∏ i, probRest i (xr i)) *
            F xr (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) := fun ys => by
        unfold G; split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun xr _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hprobRest _ _) (hFnn _ _)
      have hle1 :
          (∑ ys : Fin m → BlockOut, (∏ i : Fin m, stateLeaveProb s (ys i)) *
            G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s)) ≤
          ∑ z : ιRest ⊕ Fin m → BlockOut,
            (∏ u, Sum.elim probRest (fun _ : Fin m => stateLeaveProb s) u (z u)) *
            F (fun a => z (Sum.inl a))
              (fun d => if h : d.val < m then z (Sum.inr ⟨d.val, h⟩) else stayOutOf s) := by
        let eP : (ιRest → BlockOut) × (Fin m → BlockOut) ≃ (ιRest ⊕ Fin m → BlockOut) :=
          { toFun := fun p => Sum.elim p.1 p.2, invFun := fun z => (fun a => z (Sum.inl a), fun b => z (Sum.inr b)),
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun z => funext fun u => by cases u <;> rfl }
        rw [← eP.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_le_sum fun ys _ => ?_
        refine (mul_le_mul_of_nonneg_left (hGle ys) (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _)).trans_eq ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xr _ => ?_
        rw [Fintype.prod_sum_type]; simp [eP]; ring
      refine hle1.trans ?_
      have hbd := hcomb (fun nu => (yOfOn nu : ℚ) / (S_Y : ℚ))
        (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun z => F (fun a => z (Sum.inl a))
          (fun d => if h : d.val < m then z (Sum.inr ⟨d.val, h⟩) else stayOutOf s))
        (fun _ => hFnn _ _)
        (fun z hnadj => by
          have hn1 : ∀ a : ιRest, (z (Sum.inl a)).1 ≠ .ADJ1 := fun a => hnadj (Sum.inl a)
          have hn2 : ∀ d : Fin c, (if h : d.val < m then z (Sum.inr ⟨d.val, h⟩) else stayOutOf s).1 ≠ .ADJ1 := fun d => by
            split_ifs with h
            · exact hnadj (Sum.inr ⟨d.val, h⟩)
            · exact hstNadj
          have hcard :
              (Finset.univ.filter fun i : ιRest => isOnRState (z (Sum.inl i)).1 = true).card +
              (Finset.univ.filter fun d : Fin c =>
                isOnRState (if h : d.val < m then z (Sum.inr ⟨d.val, h⟩) else stayOutOf s).1 = true).card =
              (Finset.univ.filter fun u : ιRest ⊕ Fin m => isOnRState (z u).1 = true).card := by
            have hc2 :
                (Finset.univ.filter fun d : Fin c =>
                  isOnRState (if h : d.val < m then z (Sum.inr ⟨d.val, h⟩) else stayOutOf s).1 = true).card =
                (Finset.univ.filter fun i : Fin m => isOnRState (z (Sum.inr i)).1 = true).card := by
              refine Finset.card_bij
                (fun d hd => ⟨d.val, by
                  by_contra hnot; have := (Finset.mem_filter.mp hd).2
                  simp [hnot, stayOutOf, hstOff] at this⟩)
                (fun d hd => by
                  have hlt : d.val < m := by
                    by_contra hnot; have := (Finset.mem_filter.mp hd).2
                    simp [hnot, stayOutOf, hstOff] at this
                  rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  have := (Finset.mem_filter.mp hd).2; simpa [hlt] using this)
                (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin m => x.val) h))
                (fun i hi => ⟨⟨i.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i.isLt] using (Finset.mem_filter.mp hi).2⟩,
                  rfl⟩)
            rw [hc2]
            have heq : {u : ιRest ⊕ Fin m // isOnRState (z u).1 = true} ≃
                {i : ιRest // isOnRState (z (Sum.inl i)).1 = true} ⊕
                {i : Fin m // isOnRState (z (Sum.inr i)).1 = true} :=
              { toFun := fun ⟨u, hu⟩ => match u, hu with | Sum.inl a, ha => Sum.inl ⟨a, ha⟩ | Sum.inr b, hb => Sum.inr ⟨b, hb⟩
                invFun := fun x => match x with | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩ | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
                left_inv := fun ⟨u, _⟩ => by cases u <;> rfl
                right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
            simp only [← Fintype.card_subtype]; rw [Fintype.card_congr heq, Fintype.card_sum]
          rw [← hcard]; exact hF_bd _ _ hn1 hn2)
      refine hbd.trans_eq ?_
      rw [onDistEvalNat_cast, div_div, mul_comm (S_Y : ℚ) (D_CONV : ℚ)]
    have hst := rat_pow_le_powScale hDP (stateStayProb_nonneg s) (stateStayProb_le_nat s) (c - m)
    have hm1 := mul_le_mul hst hinner
      (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _)
        (by
          unfold G; split_ifs
          · exact Finset.sum_nonneg fun _ _ =>
              mul_nonneg (Finset.prod_nonneg fun _ _ => hprobRest _ _) (hFnn _ _)
          · exact le_rfl))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hm2 := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg (Nat.choose c m))
    rw [mul_assoc]
    refine hm2.trans_eq ?_
    simp only [Nat.cast_mul, Nat.cast_pow]; ring
  · rw [if_neg hkc, Nat.cast_zero, zero_div]
    refine Finset.sum_nonpos fun m hm => ?_
    have hm_le : m ≤ k_jump := by have := Finset.mem_range.mp hm; omega
    have hm_c : m ≤ c := by have := Finset.mem_range.mp hm; omega
    have hys0 : ∑ ys : Fin m → BlockOut, (∏ j : Fin m, stateLeaveProb s (ys j)) *
        G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) = 0 := by
      refine Finset.sum_eq_zero fun ys _ => ?_
      have hcle : (Finset.univ.filter fun d : Fin c =>
          (if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) ≠ stayOutOf s).card ≤ c := by
        calc _ ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_filter_le _ _
          _ = c := Finset.card_fin c
      have hG0 : G (fun d => if h : d.val < m then ys ⟨d.val, h⟩ else stayOutOf s) = 0 := by
        unfold G; dsimp only; rw [if_neg (by omega)]
      rw [hG0, mul_zero]
    rw [hys0, mul_zero]

theorem evalB2WithDet_sound (S_Y q k_jump ot ca cb o w sa sb : ℕ) (hSY : 0 < S_Y)
    (hsum : ot + ca + cb + o + w + sa + sb = q) (ho4 : o ≤ 4)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (hy6 : ∀ sts : Fin q → RState,
      ringMultiVal 6 sts ≤ (y6Trie.get 7 (proj (Vec17.ofStateVec (countVec sts))) : ℚ) / (S_Y : ℚ)) :
    b2ExactCounts q ot ca cb o w sa sb hsum ≤
      (evalB2WithDet proj y6Trie
        (evalB2HeadList pStep (seamGOn q pStep) (seamGCa q k_jump pStep) (seamGCb q k_jump pStep)
          (seamGOtT q k_jump pStep) o ca cb ot)
        (evalB2TailNat k_jump o ca cb ot (fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu)))) sa sb w : ℚ) / (S_Y : ℚ) := by
  unfold seamGOn seamGCa seamGCb seamGOtT
  set gOn := (List.range (min q 4 + 1)).map (convolvePow pStep (blockDist1 .ON_0) D_PMF)
  set lvCa := (List.range (min q k_jump + 1)).map (convolvePow pStep (leaveDist1 .W1_a) D_PMF)
  set lvCb := (List.range (min q k_jump + 1)).map (convolvePow pStep (leaveDist1 .W1_b) D_PMF)
  set lvOt := (List.range (min q k_jump + 1)).map (convolvePow pStep (leaveDist1 .W2) D_PMF)
  set gCa := (List.range (q + 1)).map (jumpHeadDist pStep .W1_a k_jump lvCa)
  set gCb := (List.range (q + 1)).map (jumpHeadDist pStep .W1_b k_jump lvCb)
  set gOtT := (List.range (q + 1)).map fun c =>
    (jumpHeadDist pStep .W2 k_jump lvOt c).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
  set yOfOn : ℕ → ℕ := fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu))
  have hDP : 0 < D_PMF := by decide
  have hDC : 0 < D_CONV := by decide
  have hDCOV : 0 < D_COV := by decide
  have hDC2 : 0 < D_CONV ^ 2 := by positivity
  have hD_CC : 0 < D_CONV * D_COV := Nat.mul_pos hDC hDCOV
  let T := ((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot
  let probT : T → BlockOut → ℚ :=
    Sum.elim (Sum.elim (Sum.elim (fun _ => blockProb .ON_0) (fun _ => blockProb .W1_a))
      (fun _ => blockProb .W1_b)) (fun _ => blockProb .W2)
  let eT : T ≃ Fin (o + ca + cb + ot) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _) |>.trans finSumFinEquiv
  let payoff : (T → BlockOut) → ℚ := fun xs =>
    blockCovExact (fun i : Fin (o + ca + cb + ot) => (xs (eT.symm i)).2) *
      ringMultiValVec 6 (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec)
  have hpay_nn : ∀ xs, 0 ≤ payoff xs := fun xs =>
    mul_nonneg (blockCovExact_nonneg _) (ringMultiValVec_nonneg 6 _)
  have hprobT_nn : ∀ d x, 0 ≤ probT d x := fun d x => by
    dsimp only [probT]
    rcases d with ((_ | _) | _) | _ <;> (simp only [Sum.elim_inl, Sum.elim_inr]; exact blockProb_nonneg _ x)
  -- Union bound: `1 ≤ 1_{A_ca ∧ A_cb ∧ A_ot} + 1_{¬A_ca} + 1_{¬A_cb} + 1_{¬A_ot}`
  let A_ca : (T → BlockOut) → Prop := fun xs =>
    (Finset.univ.filter fun j : Fin ca => xs (Sum.inl (Sum.inl (Sum.inr j))) ≠ stayOutOf .W1_a).card ≤ k_jump
  let A_cb : (T → BlockOut) → Prop := fun xs =>
    (Finset.univ.filter fun j : Fin cb => xs (Sum.inl (Sum.inr j)) ≠ stayOutOf .W1_b).card ≤ k_jump
  let A_ot : (T → BlockOut) → Prop := fun xs =>
    (Finset.univ.filter fun j : Fin ot => xs (Sum.inr j) ≠ stayOutOf .W2).card ≤ k_jump
  have hunion : b2ExactCounts q ot ca cb o w sa sb hsum ≤
      (∑ xs : T → BlockOut, if A_ca xs ∧ A_cb xs ∧ A_ot xs then (∏ d, probT d (xs d)) * payoff xs else 0) +
      ((∑ xs : T → BlockOut, if ¬ A_ca xs then (∏ d, probT d (xs d)) * payoff xs else 0) +
       (∑ xs : T → BlockOut, if ¬ A_cb xs then (∏ d, probT d (xs d)) * payoff xs else 0) +
       (∑ xs : T → BlockOut, if ¬ A_ot xs then (∏ d, probT d (xs d)) * payoff xs else 0)) := by
    change ∑ xs : T → BlockOut, (∏ d, probT d (xs d)) * payoff xs ≤ _
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun xs _ => ?_
    have hnn : 0 ≤ (∏ d, probT d (xs d)) * payoff xs :=
      mul_nonneg (Finset.prod_nonneg fun d _ => hprobT_nn d _) (hpay_nn xs)
    by_cases h1 : A_ca xs <;> by_cases h2 : A_cb xs <;> by_cases h3 : A_ot xs <;>
      simp [h1, h2, h3] <;> linarith
  -- Part 1: Head bound (`A_ca ∧ A_cb ∧ A_ot`) via `genGroupDom_convolve`!
  have hHead :
      (∑ xs : T → BlockOut, if A_ca xs ∧ A_cb xs ∧ A_ot xs then (∏ d, probT d (xs d)) * payoff xs else 0) ≤
      (ceilDiv ((evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot).foldl
        (fun acc e => acc + e.2 * y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w)))) 0) D_CONV : ℚ) / (S_Y : ℚ) := by
    have hOn_dom := groupDom_to_gen (groupDom_pow hDP (blockProb_nonneg .ON_0) (groupDom_block1 .ON_0) pStep hpStep_sum hpStep_le o)
    have hCa_dom := jumpHeadDist_sound .W1_a q k_jump ca (by omega) pStep hpStep_sum hpStep_le
    have hCb_dom := jumpHeadDist_sound .W1_b q k_jump cb (by omega) pStep hpStep_sum hpStep_le
    have hOt_dom := jumpHeadDist_sound .W2 q k_jump ot (by omega) pStep hpStep_sum hpStep_le
    have hgOn : gOn.getD o unitDist = convolvePow pStep (blockDist1 .ON_0) D_PMF o :=
      list_getD_map_range (min q 4 + 1) _ unitDist o (by omega)
    have hgCa : gCa.getD ca unitDist = jumpHeadDist pStep .W1_a k_jump lvCa ca :=
      list_getD_map_range (q + 1) _ unitDist ca (by omega)
    have hgCb : gCb.getD cb unitDist = jumpHeadDist pStep .W1_b k_jump lvCb cb :=
      list_getD_map_range (q + 1) _ unitDist cb (by omega)
    have hgOt : gOtT.getD ot [] = (jumpHeadDist pStep .W2 k_jump lvOt ot).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2) :=
      list_getD_map_range (q + 1) _ [] ot (by omega)
    have h01 := genGroupDom_convolve hDC hDC (fun _ => headWeight_nonneg _ _ _) hOn_dom hCa_dom pStep hpStep_sum hpStep_le
    have h012 := genGroupDom_convolve hDC hDC (fun _ => headWeight_nonneg _ _ _) h01 hCb_dom pStep hpStep_sum hpStep_le
    let d1 := convolveDist pStep D_CONV D_CONV
      (convolveDist pStep D_CONV D_CONV (convolvePow pStep (blockDist1 .ON_0) D_PMF o) (jumpHeadDist pStep .W1_a k_jump lvCa ca))
      (jumpHeadDist pStep .W1_b k_jump lvCb cb)
    let dOt := jumpHeadDist pStep .W2 k_jump lvOt ot
    let W0 : StateVec → CovSummary → ℚ := fun vt cs =>
      ((covEvalNat cs : ℚ) / (D_COV : ℚ)) * ringMultiValVec 6 (vecAdd vt (mkDetVec sa sb w).toStateVec)
    have hW0_nn : ∀ vt cs, 0 ≤ W0 vt cs := fun vt cs =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ringMultiValVec_nonneg 6 _)
    have hW0_mono : ∀ vt1 vt2 cs, VecLe vt1 vt2 → W0 vt1 cs ≤ W0 vt2 cs := fun vt1 vt2 cs hv =>
      mul_le_mul_of_nonneg_left (ringMultiValVec_mono 6 (vecLe_add_right hv _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    -- Express the head sum as `(P1 * P_ot) * payoff` over `((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot`
    let P1 : (((Fin o ⊕ Fin ca) ⊕ Fin cb) → BlockOut) → ℚ := fun x1 =>
      ((∏ i, blockProb .ON_0 (x1 (Sum.inl (Sum.inl i)))) *
       headWeight .W1_a k_jump (fun j => x1 (Sum.inl (Sum.inr j)))) *
      headWeight .W1_b k_jump (fun j => x1 (Sum.inr j))
    have hP_eq : ∀ xs : T → BlockOut,
        (if A_ca xs ∧ A_cb xs ∧ A_ot xs then (∏ d, probT d (xs d)) * payoff xs else 0) =
        (P1 (fun a => xs (Sum.inl a)) * headWeight .W2 k_jump (fun b => xs (Sum.inr b))) * payoff xs := by
      intro xs
      have hpr : (∏ d : T, probT d (xs d)) =
          ((∏ i, blockProb .ON_0 (xs (Sum.inl (Sum.inl (Sum.inl i))))) *
           (∏ j, blockProb .W1_a (xs (Sum.inl (Sum.inl (Sum.inr j)))))) *
          (∏ j, blockProb .W1_b (xs (Sum.inl (Sum.inr j)))) *
          (∏ j, blockProb .W2 (xs (Sum.inr j))) := by
        simp only [T, probT, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      unfold P1 headWeight A_ca A_cb A_ot at *
      by_cases h1 : (Finset.univ.filter fun j : Fin ca => xs (Sum.inl (Sum.inl (Sum.inr j))) ≠ stayOutOf .W1_a).card ≤ k_jump <;>
      by_cases h2 : (Finset.univ.filter fun j : Fin cb => xs (Sum.inl (Sum.inr j)) ≠ stayOutOf .W1_b).card ≤ k_jump <;>
      by_cases h3 : (Finset.univ.filter fun j : Fin ot => xs (Sum.inr j) ≠ stayOutOf .W2).card ≤ k_jump <;>
      simp [h1, h2, h3, hpr]
    simp_rw [hP_eq]
    -- Apply `h012` and `hOt_dom`!
    let eS : (((Fin o ⊕ Fin ca) ⊕ Fin cb) → BlockOut) × (Fin ot → BlockOut) ≃ (T → BlockOut) :=
      { toFun := fun p => Sum.elim p.1 p.2, invFun := fun xs => (fun a => xs (Sum.inl a), fun b => xs (Sum.inr b)),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun xs => funext fun u => by cases u <;> rfl }
    rw [← eS.sum_comp, Fintype.sum_prod_type]
    simp only [eS, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]
    let W1 : StateVec → CovSummary → ℚ := fun v1 cs1 =>
      (dOt.map fun e2 => (e2.2 : ℚ) * W0 (vecAdd v1 e2.1.1.toStateVec) (covMerge cs1 e2.1.2)).sum / (D_CONV : ℚ)
    have hW1_nn : ∀ v1 cs1, 0 ≤ W1 v1 cs1 := fun v1 cs1 =>
      div_nonneg (List.sum_nonneg fun y hy => by
        rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy
        exact mul_nonneg (Nat.cast_nonneg _) (hW0_nn _ _)) (Nat.cast_nonneg _)
    have hW1_mono : ∀ v1 v1' cs1, VecLe v1 v1' → W1 v1 cs1 ≤ W1 v1' cs1 := fun v1 v1' cs1 hv => by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      generalize dOt = L2
      induction L2 with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left (hW0_mono _ _ _ (vecLe_add_right hv _)) (Nat.cast_nonneg _)) ih
    have hstep1 := h012.2 W1 hW1_nn hW1_mono
      (fun x1 => ∑ x2 : Fin ot → BlockOut, headWeight .W2 k_jump x2 * payoff (Sum.elim x1 x2))
      (fun x1 => Finset.sum_nonneg fun x2 _ => mul_nonneg (headWeight_nonneg _ _ _) (hpay_nn _))
      (fun x1 cs1 hcs1 => hOt_dom.2
        (fun v2 cs2 => W0 (vecAdd (subCountVec x1) v2) (covMerge cs1 cs2))
        (fun _ _ => hW0_nn _ _) (fun _ _ _ hv => hW0_mono _ _ _ (vecLe_add_left _ hv))
        (fun x2 => payoff (Sum.elim x1 x2)) (fun _ => hpay_nn _)
        (fun x2 cs2 hcs2 => by
          have hcnt : subCountVec (Sum.elim x1 x2) = vecAdd (subCountVec x1) (subCountVec x2) := by
            funext r; unfold subCountVec vecAdd
            have heq : {d : T // (Sum.elim x1 x2 d).1 = r} ≃
                {a : (Fin o ⊕ Fin ca) ⊕ Fin cb // (x1 a).1 = r} ⊕ {b : Fin ot // (x2 b).1 = r} :=
              { toFun := fun ⟨d, hd⟩ => match d, hd with | Sum.inl a, ha => Sum.inl ⟨a, ha⟩ | Sum.inr b, hb => Sum.inr ⟨b, hb⟩
                invFun := fun y => match y with | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩ | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
                left_inv := fun ⟨d, _⟩ => by cases d <;> rfl
                right_inv := fun y => by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
            dsimp only
            rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
              Fintype.card_congr heq, Fintype.card_sum]
          have hmer := covMerge_sound_sum (m₁ := fun a => (x1 a).2) (m₂ := fun b => (x2 b).2) hcs1 hcs2
          have hfin := covSound_embed_to_fin eT.toEmbedding hmer
          have hmc : (fun u => decide (∃ d : T, bitAt (Sum.elim (fun a => (x1 a).2) (fun b => (x2 b).2) d).1.val u = true)) =
              fun u => decide (∃ i : Fin (o + ca + cb + ot), bitAt (Sum.elim x1 x2 (eT.symm i)).2.1.val u = true) := by
            funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            exact ⟨fun ⟨d, hd⟩ => ⟨eT d, by simpa [Sum.elim_inl, Sum.elim_inr] using (by cases d <;> exact hd)⟩,
              fun ⟨i, hi⟩ => ⟨eT.symm i, by cases h : eT.symm i <;> simpa [h] using hi⟩⟩
          have hD : (fun u => (Finset.univ.filter fun d : T =>
                bitAt (Sum.elim (fun a => (x1 a).2) (fun b => (x2 b).2) d).2.val u = true).map eT.toEmbedding) =
              fun u => Finset.univ.filter fun i : Fin (o + ca + cb + ot) =>
                bitAt (Sum.elim x1 x2 (eT.symm i)).2.2.val u = true := by
            funext u; ext i; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨d, hd, rfl⟩; simp only [Equiv.symm_apply_apply]; cases d <;> exact hd
            · intro hi; exact ⟨eT.symm i, by cases h : eT.symm i <;> simpa [h] using hi, eT.apply_symm_apply i⟩
          rw [hmc, hD] at hfin
          have hce : blockCovExact (fun i : Fin (o + ca + cb + ot) => (Sum.elim x1 x2 (eT.symm i)).2) ≤
              (covEvalNat (covMerge cs1 cs2) : ℚ) / (D_COV : ℚ) :=
            (blockCovExact_le_covEval (ms := fun i : Fin (o + ca + cb + ot) => (Sum.elim x1 x2 (eT.symm i)).2) hfin).trans
              (by rw [show (D_COV : ℚ) = (10 ^ 9 : ℚ) by norm_num [D_COV]]; exact covEval_le_covEvalNat _)
          unfold payoff W0; rw [hcnt]
          exact mul_le_mul_of_nonneg_right hce (ringMultiValVec_nonneg 6 _)))
    refine hstep1.trans ?_
    -- Connect `(d1, dOt)` double sum to `evalB2HeadList` + `evalB2WithDet`!
    let Vval : Vec17 → ℚ := fun v => ringMultiValVec 6 (vecAdd v.toStateVec (mkDetVec sa sb w).toStateVec)
    have hVnn : ∀ v, 0 ≤ Vval v := fun v => ringMultiValVec_nonneg 6 _
    have hraw_eq :
        (d1.map fun e1 => (e1.2 : ℚ) * W1 e1.1.1.toStateVec e1.1.2).sum / (D_CONV : ℚ) ≤
        (((d1.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).flatMap fun e1 =>
          (dOt.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).filterMap fun e2 =>
            if or5Fast e1.2.2.1 e2.2.2.1 == 31 then
              let c := covEvalNat (covMerge e1.2.1 e2.2.1)
              if c == 0 then none
              else some (pStep (e1.1.add e2.1), e1.2.2.2 * e2.2.2.2 * c)
            else none).map fun e => (e.2 : ℚ) * Vval e.1).sum / ((D_CONV * D_CONV * D_COV : ℕ) : ℚ) := by
      have hpull1 := list_sum_mul_div_const d1
        (fun x1 => (dOt.map fun e2 => (e2.2 : ℚ) * W0 (vecAdd x1.1.toStateVec e2.1.1.toStateVec) (covMerge x1.2 e2.1.2)).sum)
        (D_CONV : ℚ)
      simp only [W1, hpull1, div_div]
      have hpull2 : ∀ x1 : Vec17 × CovSummary,
          (dOt.map fun e2 => (e2.2 : ℚ) * W0 (vecAdd x1.1.toStateVec e2.1.1.toStateVec) (covMerge x1.2 e2.1.2)).sum =
          (dOt.map fun e2 => (e2.2 : ℚ) * ((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) *
            ringMultiValVec 6 (vecAdd (vecAdd x1.1.toStateVec e2.1.1.toStateVec) (mkDetVec sa sb w).toStateVec))).sum /
            (D_COV : ℚ) := fun x1 => by
        simpa only [W0, div_mul_eq_mul_div] using
          list_sum_mul_div_const dOt
            (fun x2 => (covEvalNat (covMerge x1.2 x2.2) : ℚ) *
              ringMultiValVec 6 (vecAdd (vecAdd x1.1.toStateVec x2.1.toStateVec) (mkDetVec sa sb w).toStateVec))
            (D_COV : ℚ)
      simp_rw [hpull2]
      rw [list_sum_mul_div_const d1
        (fun x1 => (dOt.map fun e2 => (e2.2 : ℚ) * ((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) *
          ringMultiValVec 6 (vecAdd (vecAdd x1.1.toStateVec e2.1.1.toStateVec) (mkDetVec sa sb w).toStateVec))).sum)
        (D_COV : ℚ), div_div]
      rw [show ((D_COV : ℚ) * ((D_CONV : ℚ) * (D_CONV : ℚ))) = ((D_CONV * D_CONV * D_COV : ℕ) : ℚ) by
        simp only [Nat.cast_mul]; ring]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      generalize d1 = L1
      generalize dOt = L2
      induction L1 with
      | nil => simp
      | cons e1 tl ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append, List.sum_cons]
        refine add_le_add ?_ ih
        clear ih
        induction L2 with
        | nil => simp
        | cons e2 t2 ih2 =>
          simp only [List.map_cons, List.filterMap_cons, List.sum_cons]
          have hstep_le :
              (e1.2 : ℚ) * ((e2.2 : ℚ) * ((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) *
                ringMultiValVec 6 (vecAdd (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (mkDetVec sa sb w).toStateVec))) ≤
              ((e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) : ℕ) : ℚ) * Vval (pStep (e1.1.1.add e2.1.1)) := by
            simp only [Nat.cast_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
              (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
            rw [← Vec17.toStateVec_add]
            exact ringMultiValVec_mono 6 (vecLe_add_right (hpStep_le _) _)
          by_cases hm : or5Fast (covMask e1.1.2) (covMask e2.1.2) = 31
          · rw [if_pos (beq_iff_eq.mpr hm)]
            by_cases hc : covEvalNat (covMerge e1.1.2 e2.1.2) = 0
            · rw [if_pos (beq_iff_eq.mpr hc), hc, Nat.cast_zero, zero_mul, mul_zero, zero_add]
              exact ih2
            · rw [if_neg (by simp [beq_false_of_ne hc]), List.map_cons, List.sum_cons, mul_add]
              exact add_le_add hstep_le ih2
          · have h0 := covEvalNat_merge_zero_of_or5 hm
            rw [if_neg (by simp [beq_false_of_ne hm]), h0, Nat.cast_zero, zero_mul, mul_zero, zero_add]
            exact ih2
    let rawList := (d1.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).flatMap fun e1 =>
      (dOt.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).filterMap fun e2 =>
        if or5Fast e1.2.2.1 e2.2.2.1 == 31 then
          let c := covEvalNat (covMerge e1.2.1 e2.2.1)
          if c == 0 then none
          else some (pStep (e1.1.add e2.1), e1.2.2.2 * e2.2.2.2 * c)
        else none
    have hrawSum : ∀ e ∈ rawList, e.1.sum = o + ca + cb + ot := by
      intro e he
      rw [List.mem_flatMap] at he; obtain ⟨e1', he1', hfm⟩ := he
      rw [List.mem_map] at he1'; obtain ⟨e1, he1, rfl⟩ := he1'
      rw [List.mem_filterMap] at hfm; obtain ⟨e2', he2', hsome⟩ := hfm
      rw [List.mem_map] at he2'; obtain ⟨e2, he2, rfl⟩ := he2'
      dsimp only at hsome
      split_ifs at hsome; all_goals cases hsome
      have hs1 : e1.1.1.sum = o + ca + cb := by
        simpa [Fintype.card_sum, Fintype.card_fin] using h012.1 e1 he1
      have hs2 : e2.1.1.sum = ot := by simpa using hOt_dom.1 e2 he2
      rw [hpStep_sum, Vec17.sum_add, hs1, hs2]
    have hagg := bucketAggNat_sum_and_mem 5 hashVec17 (fun v : Vec17 => v.sum = o + ca + cb + ot) rawList hrawSum Vval
    refine hraw_eq.trans ?_
    change ((rawList.map fun e => (e.2 : ℚ) * Vval e.1).sum / ((D_CONV * D_CONV * D_COV : ℕ) : ℚ)) ≤ _
    rw [← hagg.2]
    have hD3 : 0 < D_CONV * D_CONV * D_COV := by positivity
    have hhead_eq : evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot =
        (bucketAggNat 5 hashVec17 rawList).map fun e => (e.1, ceilDiv e.2 (D_CONV * D_COV)) := by
      unfold evalB2HeadList; rw [hgOn, hgCa, hgCb, hgOt]
    have hmul_c : ∀ n : ℕ, ceilDiv (n * D_CONV) (D_CONV * D_CONV * D_COV) = ceilDiv n (D_CONV * D_COV) := fun n => by
      rw [show D_CONV * D_CONV * D_COV = (D_CONV * D_COV) * D_CONV by ring]
      exact ceilDiv_mul_right n (D_CONV * D_COV) D_CONV hD_CC hDC
    have hmem_head : ∀ e ∈ evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot, e.1.sum = o + ca + cb + ot := by
      intro e he; rw [hhead_eq, List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he; exact hagg.1 e0 he0
    have hceil1 : ((bucketAggNat 5 hashVec17 rawList).map fun e => (e.2 : ℚ) * Vval e.1).sum /
          ((D_CONV * D_CONV * D_COV : ℕ) : ℚ) ≤
        ((evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot).map fun e => (e.2 : ℚ) * Vval e.1).sum /
          (D_CONV : ℚ) := by
      rw [hhead_eq]
      generalize bucketAggNat 5 hashVec17 rawList = agg
      have hc := list_sum_div_le_ceilDiv agg (D_CONV * D_CONV * D_COV) D_CONV hD3 hDC Vval hVnn
      refine hc.trans_eq ?_
      exact congrArg (fun l : List (Vec17 × ℕ) => (l.map fun e => (e.2 : ℚ) * Vval e.1).sum / (D_CONV : ℚ))
        (List.map_congr_left fun e _ => Prod.ext rfl (hmul_c e.2))
    refine hceil1.trans ?_
    -- Replace `Vval e.1` with `y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w))) / S_Y`!
    have hVle : ∀ e ∈ evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot,
        Vval e.1 ≤ (y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w))) : ℚ) / (S_Y : ℚ) := by
      intro e he
      unfold Vval; rw [← Vec17.toStateVec_add]
      have hsq : (e.1.add (mkDetVec sa sb w)).sum = q := by
        rw [Vec17.sum_add, hmem_head e he]
        simp only [mkDetVec, Vec17.sum, Vec17.zero]; omega
      exact ringMultiValVec_le_of_bound (proj := proj)
        (y := fun idx => (y6Trie.get 7 idx : ℚ) / (S_Y : ℚ)) hy6 _ hsq
    have hsum_y :
        ((evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot).map fun e => (e.2 : ℚ) * Vval e.1).sum ≤
        (((evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot).foldl
          (fun acc e => acc + e.2 * y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w)))) 0 : ℕ) : ℚ) / (S_Y : ℚ) := by
      have hfold_eq : ∀ (l : List (Vec17 × ℕ)) (acc : ℕ),
          ((l.foldl (fun a e => a + e.2 * y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w)))) acc : ℕ) : ℚ) =
          (acc : ℚ) + (l.map fun e => (e.2 : ℚ) * (y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w))) : ℚ)).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons hd tl ih =>
          intro acc; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]; ring
      rw [hfold_eq _ 0, Nat.cast_zero, zero_add,
        ← list_sum_mul_div_const (evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot)
          (fun v => (y6Trie.get 7 (proj (v.add (mkDetVec sa sb w))) : ℚ)) (S_Y : ℚ)]
      clear hceil1 hraw_eq hstep1 h012 hOt_dom hagg hmem_head
      generalize evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot = L at hVle ⊢
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left (hVle hd List.mem_cons_self) (Nat.cast_nonneg _))
          (ih fun e he => hVle e (List.mem_cons_of_mem _ he))
    refine (div_le_div_of_nonneg_right hsum_y (Nat.cast_nonneg _)).trans ?_
    rw [div_div, mul_comm (S_Y : ℚ) (D_CONV : ℚ), ← div_div]
    exact div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDC) (Nat.cast_nonneg _)
  -- Part 2: 3 Tail bounds (`¬A_ca`, `¬A_cb`, `¬A_ot`) via `seam_one_tail_bound`!
  have hPay_on : ∀ (xs : T → BlockOut), (∀ d, (xs d).1 ≠ .ADJ1) →
      payoff xs ≤ (yOfOn ((Finset.univ.filter fun d : T => isOnRState (xs d).1 = true).card) : ℚ) / (S_Y : ℚ) := by
    intro xs hnadj
    have hcov1 : payoff xs ≤ ringMultiValVec 6 (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec) := by
      simpa only [payoff, one_mul] using
        mul_le_mul_of_nonneg_right (blockCovExact_le_one _) (ringMultiValVec_nonneg 6 _)
    refine hcov1.trans ?_
    set nu := (Finset.univ.filter fun d : T => isOnRState (xs d).1 = true).card
    have hv_sum : (Vec17.ofStateVec (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec)).sum = q := by
      rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec]
      simp only [vecAdd, Finset.sum_add_distrib, ← Vec17.sum_eq_finset_sum]
      have hs1 : ∑ s : RState, subCountVec xs s = o + ca + cb + ot := by
        have := sum_countVec (fun i : Fin (o + ca + cb + ot) => (xs (eT.symm i)).1)
        refine Eq.trans ?_ this
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold subCountVec countVec
        refine Finset.card_bij (fun d _ => eT d) (fun d hd => ?_) (fun _ _ _ _ h => eT.injective h) (fun j hj => ?_)
        · rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, by simpa using hd.2⟩
        · rw [Finset.mem_filter] at hj
          exact ⟨eT.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, eT.apply_symm_apply j⟩
      have hs2 : (mkDetVec sa sb w).sum = sa + sb + w := by simp [mkDetVec, Vec17.sum, Vec17.zero]
      omega
    let stsTot : Fin q → RState := fun i =>
      Vec17.rep (Vec17.ofStateVec (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec)) (i.cast hv_sum.symm)
    have hcntTot : countVec stsTot = vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec := by
      have h1 := Vec17.countVec_rep (Vec17.ofStateVec (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec))
      rw [Vec17.toStateVec_ofStateVec] at h1
      refine Eq.trans ?_ h1; funext s; unfold countVec stsTot
      refine Finset.card_bij (fun i _ => i.cast hv_sum.symm) (fun i hi => ?_)
        (fun _ _ _ _ h => Fin.cast_injective _ h) (fun j hj => ?_)
      · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hj
        exact ⟨j.cast hv_sum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact hj.2⟩, Fin.ext rfl⟩
    have hnadjTot : ∀ i : Fin q, stsTot i ≠ .ADJ1 := by
      intro i hi
      have hpos : 0 < countVec stsTot .ADJ1 :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      rw [hcntTot] at hpos
      have h0 : vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec .ADJ1 = 0 := by
        simp only [vecAdd, mkDetVec, Vec17.toStateVec, Vec17.get, Vec17.zero, add_zero, subCountVec]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro d _; exact hnadj d
      omega
    have honTot : (Finset.univ.filter fun i : Fin q => isOnRState (stsTot i) = true).card = nu := by
      have hsumOn : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : α → RState),
          (Finset.univ.filter fun i : α => isOnRState (f i) = true).card =
          (Finset.univ.filter fun i : α => f i = .ON_0).card +
          (Finset.univ.filter fun i : α => f i = .ON_W).card +
          (Finset.univ.filter fun i : α => f i = .ON_P).card := by
        intro α _ _ f
        have hd1 : Disjoint (Finset.univ.filter fun i : α => f i = .ON_0)
            (Finset.univ.filter fun i : α => f i = .ON_W) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; cases e2
        have hd2 : Disjoint ((Finset.univ.filter fun i : α => f i = .ON_0) ∪
            (Finset.univ.filter fun i : α => f i = .ON_W))
            (Finset.univ.filter fun i : α => f i = .ON_P) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have e2 := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with h1 | h1 <;>
            (have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e2; cases e2)
        have hu : (Finset.univ.filter fun i : α => isOnRState (f i) = true) =
            ((Finset.univ.filter fun i : α => f i = .ON_0) ∪
             (Finset.univ.filter fun i : α => f i = .ON_W)) ∪
            (Finset.univ.filter fun i : α => f i = .ON_P) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; cases f i <;> decide
        rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      dsimp only [nu]
      rw [hsumOn stsTot, hsumOn (fun i => (xs i).1)]
      have h0 := congrFun hcntTot .ON_0
      have hW := congrFun hcntTot .ON_W
      have hP := congrFun hcntTot .ON_P
      simp only [countVec, vecAdd, subCountVec, mkDetVec, Vec17.toStateVec, Vec17.get, Vec17.zero, add_zero] at h0 hW hP
      omega
    have hnu_le : nu ≤ q := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset T) (fun d => isOnRState (xs d).1 = true)
      change nu ≤ (Finset.univ : Finset T).card at h1
      simp only [Finset.card_univ, T, Fintype.card_sum, Fintype.card_fin] at h1; omega
    have hleMax : VecLe (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec) (Vec17.maxOnP q nu).toStateVec := by
      generalize stsTot = f at hcntTot hnadjTot honTot
      rw [← hcntTot, Vec17.toStateVec_maxOnP, ← honTot]
      exact countVec_le_vecMaxOnP (fun i => (f i, zeroMask5)) hnadjTot
    refine (ringMultiValVec_mono 6 hleMax).trans ?_
    have hsumMax : (Vec17.maxOnP q nu).sum = q := by simp only [Vec17.maxOnP, Vec17.sum, Vec17.zero]; omega
    exact ringMultiValVec_le_of_bound (proj := proj)
      (y := fun idx => (y6Trie.get 7 idx : ℚ) / (S_Y : ℚ)) hy6 (Vec17.maxOnP q nu) hsumMax
  have hPay_perm : ∀ (τ : Equiv.Perm T) (xs : T → BlockOut), payoff (xs ∘ τ) = payoff xs := by
    intro τ xs; unfold payoff
    have h1 : blockCovExact (fun i => (xs (τ (eT.symm i))).2) = blockCovExact (fun i => (xs (eT.symm i)).2) := by
      let σ : Equiv.Perm (Fin (o + ca + cb + ot)) := eT.symm.trans (τ.trans eT)
      have heq : (fun i => (xs (τ (eT.symm i))).2) = (fun i => (xs (eT.symm i)).2) ∘ σ := by
        funext i; simp [σ]
      rw [heq]; exact blockCovExact_perm σ _
    have h2 : subCountVec (xs ∘ τ) = subCountVec xs := by
      funext r; unfold subCountVec
      refine Finset.card_bij (fun d _ => τ d) (fun d hd => ?_) (fun _ _ _ _ h => τ.injective h) (fun d hd => ?_)
      · rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, hd.2⟩
      · rw [Finset.mem_filter] at hd
        exact ⟨τ.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd.2⟩, τ.apply_symm_apply d⟩
    dsimp only [Function.comp_apply]
    rw [h1, h2]
  -- Helper to bound `∑ xs, if ¬ A_c xs then ...` given an equivalence `eSplit : ιRest ⊕ Fin c ≃ T`!
  have hTailGen : ∀ {ιRest : Type} [Fintype ιRest] [DecidableEq ιRest]
      (c : ℕ) (s : RState) (hstOff : isOnRState (stayRState s) = false) (hstNadj : stayRState s ≠ .ADJ1)
      (eSplit : ιRest ⊕ Fin c ≃ T) (probRest : ιRest → BlockOut → ℚ)
      (hprobRest : ∀ d x, 0 ≤ probRest d x)
      (hprob_eq : ∀ u, probT (eSplit u) = Sum.elim probRest (fun _ : Fin c => blockProb s) u)
      (dRest : List ℕ) (hRestOn : OnDistDom probRest D_CONV dRest),
      (∑ xs : T → BlockOut,
        if ¬ (Finset.univ.filter fun j : Fin c => xs (eSplit (Sum.inr j)) ≠ stayOutOf s).card ≤ k_jump
        then (∏ d, probT d (xs d)) * payoff xs else 0) ≤
      ((if k_jump < c then
          tailStepLoop c (stayProbNat s) (leaveOffNat s) (leaveOnNat s) yOfOn
            (c - k_jump) (k_jump + 1) (chooseFastStep c (k_jump + 1))
            (onDistStepN D_PMF (leaveOffNat s) (leaveOnNat s) (k_jump + 1) dRest) 0
        else 0 : ℕ) : ℚ) / (((D_CONV ^ 2 : ℕ) : ℚ) * (S_Y : ℚ)) := by
    intro ιRest _ _ c s hstOff hstNadj eSplit probRest hprobRest hprob_eq dRest hRestOn
    let eF : (ιRest → BlockOut) × (Fin c → BlockOut) ≃ (T → BlockOut) :=
      { toFun := fun p d => Sum.elim p.1 p.2 (eSplit.symm d)
        invFun := fun xs => (fun a => xs (eSplit (Sum.inl a)), fun b => xs (eSplit (Sum.inr b)))
        left_inv := fun ⟨p1, p2⟩ => by apply Prod.ext <;> funext x <;> simp
        right_inv := fun xs => by
          funext d; dsimp only
          cases h : eSplit.symm d with
          | inl a => rw [Sum.elim_inl, ← h, eSplit.apply_symm_apply]
          | inr b => rw [Sum.elim_inr, ← h, eSplit.apply_symm_apply] }
    rw [← eF.sum_comp, Fintype.sum_prod_type]
    have hrew : ∀ (xr : ιRest → BlockOut) (xc : Fin c → BlockOut),
        (if ¬ (Finset.univ.filter fun j : Fin c => eF (xr, xc) (eSplit (Sum.inr j)) ≠ stayOutOf s).card ≤ k_jump
         then (∏ d, probT d (eF (xr, xc) d)) * payoff (eF (xr, xc)) else 0) =
        if k_jump < (Finset.univ.filter fun j : Fin c => xc j ≠ stayOutOf s).card then
          (∏ i, probRest i (xr i)) * (∏ j, blockProb s (xc j)) * payoff (eF (xr, xc)) else 0 := by
      intro xr xc
      have hpr : (∏ d : T, probT d (eF (xr, xc) d)) =
          (∏ i : ιRest, probRest i (xr i)) * (∏ j : Fin c, blockProb s (xc j)) := by
        rw [← eSplit.prod_comp, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => by rw [hprob_eq (Sum.inl i)]; simp [eF]
        · refine Finset.prod_congr rfl fun j _ => by rw [hprob_eq (Sum.inr j)]; simp [eF]
      rw [hpr]
      simp only [eF, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr, not_le]
    simp_rw [hrew]
    refine seam_one_tail_bound S_Y q k_jump c hSY s hstOff hstNadj hprobRest hRestOn yOfOn
      (fun xr xc => payoff (eF (xr, xc))) (fun _ _ => hpay_nn _)
      (fun xr σ xc => by
        let τ : Equiv.Perm T := eSplit.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans eSplit)
        have heq : eF (xr, xc ∘ σ) = eF (xr, xc) ∘ τ := by
          funext d; simp only [eF, τ, Function.comp_apply, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply]
          cases eSplit.symm d <;> rfl
        rw [heq]; exact hPay_perm τ _)
      (fun xr xc hn1 hn2 => by
        have hnT : ∀ d : T, (eF (xr, xc) d).1 ≠ .ADJ1 := fun d => by
          change (Sum.elim xr xc (eSplit.symm d)).1 ≠ .ADJ1
          cases eSplit.symm d with | inl a => exact hn1 a | inr b => exact hn2 b
        have hcard :
            (Finset.univ.filter fun d : T => isOnRState (eF (xr, xc) d).1 = true).card =
            (Finset.univ.filter fun i : ιRest => isOnRState (xr i).1 = true).card +
            (Finset.univ.filter fun j : Fin c => isOnRState (xc j).1 = true).card := by
          have heq : {d : T // isOnRState (eF (xr, xc) d).1 = true} ≃
              {i : ιRest // isOnRState (xr i).1 = true} ⊕ {j : Fin c // isOnRState (xc j).1 = true} :=
            (Equiv.subtypeEquiv eSplit.symm (q := Sum.elim (fun i => isOnRState (xr i).1 = true) (fun j => isOnRState (xc j).1 = true)) fun d => by
              change isOnRState (Sum.elim xr xc (eSplit.symm d)).1 = true ↔
                Sum.elim (fun i => isOnRState (xr i).1 = true) (fun j => isOnRState (xc j).1 = true) (eSplit.symm d)
              cases eSplit.symm d <;> rfl).trans
            { toFun := fun ⟨x, hx⟩ => match x, hx with | .inl a, h => .inl ⟨a, h⟩ | .inr b, h => .inr ⟨b, h⟩
              invFun := fun y => match y with | .inl ⟨a, h⟩ => ⟨.inl a, h⟩ | .inr ⟨b, h⟩ => ⟨.inr b, h⟩
              left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
              right_inv := fun y => by cases y <;> rfl }
          simp only [← Fintype.card_subtype]; rw [Fintype.card_congr heq, Fintype.card_sum]
        rw [← hcard]; exact hPay_on _ hnT)
  -- Build `OnDistDom` for `o·ON_0`
  have hOn0 : OnDistDom (fun _ : Fin o => blockProb .ON_0) D_CONV
      (onDistStepN D_PMF (offEndNat .ON_0) (onEndNat .ON_0) o onDistUnit) := by
    have h0 := onDistDom_stepN (onDistDom_empty (fun _ => blockProb .ON_0)) hDP
      (blockProb_nonneg .ON_0) (blockProb_adj1_zero_all .ON_0) (offEndProb_le_nat .ON_0) (onEndProb_le_nat .ON_0) o
    let e0 : Fin 0 ⊕ Fin o ≃ Fin o :=
      { toFun := fun x => match x with | Sum.inl j => j.elim0 | Sum.inr i => i
        invFun := Sum.inr, left_inv := fun x => by cases x with | inl j => exact j.elim0 | inr _ => rfl
        right_inv := fun _ => rfl }
    refine onDistDom_equiv e0 ?_
    have heq : (fun x : Fin 0 ⊕ Fin o => blockProb .ON_0) =
        Sum.elim (fun _ : Fin 0 => blockProb .ON_0) (fun _ : Fin o => blockProb .ON_0) := by
      funext x; cases x <;> rfl
    rw [heq]; exact h0
  -- Tail 1 (`ca`): `((Fin o ⊕ Fin cb) ⊕ Fin ot) ⊕ Fin ca ≃ T`
  let eCa : ((Fin o ⊕ Fin cb) ⊕ Fin ot) ⊕ Fin ca ≃ T :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inr j)
        | Sum.inl (Sum.inr k) => Sum.inr k
        | Sum.inr j => Sum.inl (Sum.inl (Sum.inr j))
      invFun := fun x => match x with
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inr j
        | Sum.inl (Sum.inr j) => Sum.inl (Sum.inl (Sum.inr j))
        | Sum.inr k => Sum.inl (Sum.inr k)
      left_inv := fun x => by rcases x with ((_ | _) | _) | _ <;> rfl
      right_inv := fun x => by rcases x with ((_ | _) | _) | _ <;> rfl }
  have hTailCa := hTailGen ca .W1_a (by decide) (by decide) eCa
    (Sum.elim (Sum.elim (fun _ => blockProb .ON_0) (fun _ => blockProb .W1_b)) (fun _ => blockProb .W2))
    (fun d x => by rcases d with (_ | _) | _ <;> (simp only [Sum.elim_inl, Sum.elim_inr]; exact blockProb_nonneg _ x))
    (fun u => by rcases u with ((_ | _) | _) | _ <;> rfl)
    _ (onDistDom_stepN (onDistDom_stepN hOn0 hDP (blockProb_nonneg .W1_b) (blockProb_adj1_zero_all .W1_b)
        (offEndProb_le_nat .W1_b) (onEndProb_le_nat .W1_b) cb)
      hDP (blockProb_nonneg .W2) (blockProb_adj1_zero_all .W2) (offEndProb_le_nat .W2) (onEndProb_le_nat .W2) ot)
  -- Tail 2 (`cb`): `((Fin o ⊕ Fin ca) ⊕ Fin ot) ⊕ Fin cb ≃ T`
  let eCb : ((Fin o ⊕ Fin ca) ⊕ Fin ot) ⊕ Fin cb ≃ T :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inl (Sum.inr j))
        | Sum.inl (Sum.inr k) => Sum.inr k
        | Sum.inr j => Sum.inl (Sum.inr j)
      invFun := fun x => match x with
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inl (Sum.inr j))
        | Sum.inl (Sum.inr j) => Sum.inr j
        | Sum.inr k => Sum.inl (Sum.inr k)
      left_inv := fun x => by rcases x with ((_ | _) | _) | _ <;> rfl
      right_inv := fun x => by rcases x with ((_ | _) | _) | _ <;> rfl }
  have hTailCb := hTailGen cb .W1_b (by decide) (by decide) eCb
    (Sum.elim (Sum.elim (fun _ => blockProb .ON_0) (fun _ => blockProb .W1_a)) (fun _ => blockProb .W2))
    (fun d x => by rcases d with (_ | _) | _ <;> (simp only [Sum.elim_inl, Sum.elim_inr]; exact blockProb_nonneg _ x))
    (fun u => by rcases u with ((_ | _) | _) | _ <;> rfl)
    _ (onDistDom_stepN (onDistDom_stepN hOn0 hDP (blockProb_nonneg .W1_a) (blockProb_adj1_zero_all .W1_a)
        (offEndProb_le_nat .W1_a) (onEndProb_le_nat .W1_a) ca)
      hDP (blockProb_nonneg .W2) (blockProb_adj1_zero_all .W2) (offEndProb_le_nat .W2) (onEndProb_le_nat .W2) ot)
  -- Tail 3 (`ot`): `((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot ≃ T` (identity!)
  have hTailOt := hTailGen ot .W2 (by decide) (by decide) (Equiv.refl T)
    (Sum.elim (Sum.elim (fun _ => blockProb .ON_0) (fun _ => blockProb .W1_a)) (fun _ => blockProb .W1_b))
    (fun d x => by rcases d with (_ | _) | _ <;> (simp only [Sum.elim_inl, Sum.elim_inr]; exact blockProb_nonneg _ x))
    (fun u => by rcases u with ((_ | _) | _) | _ <;> rfl)
    _ (onDistDom_stepN (onDistDom_stepN hOn0 hDP (blockProb_nonneg .W1_a) (blockProb_adj1_zero_all .W1_a)
        (offEndProb_le_nat .W1_a) (onEndProb_le_nat .W1_a) ca)
      hDP (blockProb_nonneg .W1_b) (blockProb_adj1_zero_all .W1_b) (offEndProb_le_nat .W1_b) (onEndProb_le_nat .W1_b) cb)
  have hTails :
      ((∑ xs : T → BlockOut, if ¬ A_ca xs then (∏ d, probT d (xs d)) * payoff xs else 0) +
       (∑ xs : T → BlockOut, if ¬ A_cb xs then (∏ d, probT d (xs d)) * payoff xs else 0) +
       (∑ xs : T → BlockOut, if ¬ A_ot xs then (∏ d, probT d (xs d)) * payoff xs else 0)) ≤
      (evalB2TailNat k_jump o ca cb ot yOfOn : ℚ) / (S_Y : ℚ) := by
    have hsumT := add_le_add (add_le_add hTailCa hTailCb) hTailOt
    rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, ← div_div] at hsumT
    exact hsumT.trans (div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDC2) (Nat.cast_nonneg _))
  unfold evalB2WithDet
  rw [Nat.cast_add, add_div]
  exact hunion.trans (add_le_add hHead hTails)

/-! #### Main Seam Theorem: Exact 6-Peel Factorization & `seamDirectExact_le_of_seamCheckNat` -/

theorem foldl_range_add_eq (n : ℕ) (f : ℕ → ℕ) :
    ∀ acc : ℕ, (List.range n).foldl (fun a k => a + f k) acc = acc + ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    omega

/-- **Universal Certified Direct Seam Theorem (`seamDirectExact_le_of_seamCheckNat`)**:
    Given ANY load `q`, `k_jump`, `pStep`, `fastSeamPred`, `proj`, `y6Nat` (bounding `ringMultiVal 6`
    at denominator `S_Y`, e.g., directly from `ringMultiVal_le_of_dpCheckNat ... ⟨6, by decide⟩`),
    if `seamCheckNat S_Y q k_jump pStep fastSeamPred proj y6Nat dirCapNat = true`, then
    `seamDirectExact q ≤ dirCapNat / S_Y`! -/

def seamG0 (q : ℕ) (cs : Fin q → Fin 12) : ℚ :=
  (∏ d : Fin q, divWeight (cs d)) *
  (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) *
    ∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (cs d) (xs2 d)) *
      (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1)))

theorem seamG0_perm (q : ℕ) (σ : Equiv.Perm (Fin q)) (cs : Fin q → Fin 12) :
    seamG0 q (cs ∘ σ) = seamG0 q cs := by
  unfold seamG0
  have hp : (∏ d : Fin q, divWeight (cs (σ d))) = ∏ d : Fin q, divWeight (cs d) :=
    Equiv.prod_comp σ (fun d => divWeight (cs d))
  have hb0 : blockCovExact (fun d => b0Mask (cs (σ d))) = blockCovExact (fun d => b0Mask (cs d)) :=
    blockCovExact_perm σ (fun d => b0Mask (cs d))
  have hb1 : blockCovExact (fun d => b1Mask (cs (σ d))) = blockCovExact (fun d => b1Mask (cs d)) :=
    blockCovExact_perm σ (fun d => b1Mask (cs d))
  have hb2 :
      (∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (cs (σ d)) (xs2 d)) *
        (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1))) =
      ∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (cs d) (xs2 d)) *
        (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1)) := by
    let eX : (Fin q → BlockOut) ≃ (Fin q → BlockOut) :=
      { toFun := fun xs => xs ∘ σ, invFun := fun xs => xs ∘ σ.symm,
        left_inv := fun xs => by funext i; simp, right_inv := fun xs => by funext i; simp }
    rw [← eX.sum_comp]
    refine Finset.sum_congr rfl fun xs _ => ?_
    have hpr : (∏ d : Fin q, b2Prob (cs (σ d)) (xs (σ d))) = ∏ d : Fin q, b2Prob (cs d) (xs d) :=
      Equiv.prod_comp σ (fun d => b2Prob (cs d) (xs d))
    have hc2 : blockCovExact (fun d => (xs (σ d)).2) = blockCovExact (fun d => (xs d).2) :=
      blockCovExact_perm σ (fun d => (xs d).2)
    have hr6 : ringMultiVal 6 (fun d => (xs (σ d)).1) = ringMultiVal 6 (fun d => (xs d).1) :=
      ringMultiVal_eq_of_countVec_eq 6 (by
        funext s; unfold countVec
        refine Finset.card_bij (fun d _ => σ d) (fun d hd => ?_) (fun _ _ _ _ h => σ.injective h) (fun d hd => ?_)
        · rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, hd.2⟩
        · rw [Finset.mem_filter] at hd
          exact ⟨σ.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd.2⟩, σ.apply_symm_apply d⟩)
    simp only [eX, Equiv.coe_fn_mk, Function.comp_apply, hpr, hc2, hr6]
  simp only [Function.comp_apply, hp, hb0, hb1, hb2]

abbrev seamΩ1 := {c : Fin 12 // c.val ≠ 0}
abbrev seamΩ2 := {c : seamΩ1 // c.1.val ≠ 1}
abbrev seamΩ3 := {c : seamΩ2 // ¬ (c.1.1.val = 2 ∨ c.1.1.val = 3 ∨ c.1.1.val = 4)}
abbrev seamΩ4 := {c : seamΩ3 // c.1.1.1.val ≠ 11}
abbrev seamΩ5 := {c : seamΩ4 // c.1.1.1.1.val ≠ 5}
abbrev seamΩ6 := {c : seamΩ5 // c.1.1.1.1.1.val ≠ 6}

def seamECb3 : Fin 3 ≃ {c : seamΩ2 // c.1.1.val = 2 ∨ c.1.1.val = 3 ∨ c.1.1.val = 4} :=
  { toFun := fun i => match i with
      | ⟨0, _⟩ => ⟨⟨⟨⟨2, by decide⟩, by decide⟩, by decide⟩, Or.inl rfl⟩
      | ⟨1, _⟩ => ⟨⟨⟨⟨3, by decide⟩, by decide⟩, by decide⟩, Or.inr (Or.inl rfl)⟩
      | ⟨_, _⟩ => ⟨⟨⟨⟨4, by decide⟩, by decide⟩, by decide⟩, Or.inr (Or.inr rfl)⟩
    invFun := fun ⟨⟨⟨c, _⟩, _⟩, _⟩ =>
      if c.val = 2 then ⟨0, by decide⟩ else if c.val = 3 then ⟨1, by decide⟩ else ⟨2, by decide⟩
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun ⟨⟨⟨c, _⟩, _⟩, hc⟩ => by fin_cases c <;> simp at hc <;> rfl }

def seamESb4 : Fin 4 ≃ seamΩ6 :=
  { toFun := fun i => match i with
      | ⟨0, _⟩ => ⟨⟨⟨⟨⟨⟨⟨7, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
      | ⟨1, _⟩ => ⟨⟨⟨⟨⟨⟨⟨8, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
      | ⟨2, _⟩ => ⟨⟨⟨⟨⟨⟨⟨9, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
      | ⟨_, _⟩ => ⟨⟨⟨⟨⟨⟨⟨10, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
    invFun := fun ⟨⟨⟨⟨⟨⟨c, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ =>
      if c.val = 7 then ⟨0, by decide⟩ else if c.val = 8 then ⟨1, by decide⟩
      else if c.val = 9 then ⟨2, by decide⟩ else ⟨3, by decide⟩
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun ⟨⟨⟨⟨⟨⟨c, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => by
      fin_cases c <;> simp at h1 h2 h3 h4 h5 h6 ⊢ <;> rfl }

def seamCbFin12 (u : Fin 3) : Fin 12 :=
  match u.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨3, by decide⟩
  | _ => ⟨4, by decide⟩

def seamSbFin12 (u : Fin 4) : Fin 12 :=
  match u.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨9, by decide⟩
  | _ => ⟨10, by decide⟩

theorem seamECb3_val (u : Fin 3) : (seamECb3 u).1.1.1 = seamCbFin12 u := by
  fin_cases u <;> rfl

theorem seamESb4_val (u : Fin 4) : (seamESb4 u).1.1.1.1.1.1 = seamSbFin12 u := by
  fin_cases u <;> rfl

theorem divWeight_seamCbFin12 (u : Fin 3) :
    divWeight (seamCbFin12 u) = (448 / 2048 : ℚ) * cbWeight3 u := by
  fin_cases u
  · change (256 : ℚ) / 2048 = (448 / 2048 : ℚ) * (4 / 7); norm_num
  · change (128 : ℚ) / 2048 = (448 / 2048 : ℚ) * (2 / 7); norm_num
  · change (64 : ℚ) / 2048 = (448 / 2048 : ℚ) * (1 / 7); norm_num

theorem divWeight_seamSbFin12 (u : Fin 4) :
    divWeight (seamSbFin12 u) = (15 / 2048 : ℚ) * sbWeight4 u := by
  fin_cases u
  · change (8 : ℚ) / 2048 = (15 / 2048 : ℚ) * (8 / 15); norm_num
  · change (4 : ℚ) / 2048 = (15 / 2048 : ℚ) * (4 / 15); norm_num
  · change (2 : ℚ) / 2048 = (15 / 2048 : ℚ) * (2 / 15); norm_num
  · change (1 : ℚ) / 2048 = (15 / 2048 : ℚ) * (1 / 15); norm_num

theorem b2Prob_seamCbFin12 (u : Fin 3) (x : BlockOut) :
    b2Prob (seamCbFin12 u) x = blockProb .W1_b x := by
  fin_cases u <;> rfl

theorem b2Prob_seamSbFin12 (u : Fin 4) (x : BlockOut) :
    b2Prob (seamSbFin12 u) x = if x = (.W1_b, zeroMask5) then 1 else 0 := by
  fin_cases u <;> rfl

theorem b2Prob_seamSbFin12_self (u : Fin 4) :
    b2Prob (seamSbFin12 u) (.W1_b, zeroMask5) = 1 := by
  rw [b2Prob_seamSbFin12, if_pos rfl]

def seamCanonCS (q ot ca cb o w sa : ℕ) (_hle : ot + ca + cb + o + w + sa ≤ q)
    (ys_cb : Fin cb → Fin 3) (ys_sb : Fin (q - ot - ca - cb - o - w - sa) → Fin 4) : Fin q → Fin 12 :=
  fun i =>
    if i.val < ot then ⟨0, by decide⟩
    else if h2 : i.val < ot + ca then ⟨1, by decide⟩
    else if h3 : i.val < ot + ca + cb then seamCbFin12 (ys_cb ⟨i.val - (ot + ca), by omega⟩)
    else if i.val < ot + ca + cb + o then ⟨11, by decide⟩
    else if i.val < ot + ca + cb + o + w then ⟨5, by decide⟩
    else if h6 : i.val < ot + ca + cb + o + w + sa then ⟨6, by decide⟩
    else seamSbFin12 (ys_sb ⟨i.val - (ot + ca + cb + o + w + sa), by omega⟩)


theorem seamDirectExact_peel6 (q : ℕ) :
    seamDirectExact q =
      ∑ ot ∈ Finset.range (q + 1), (Nat.choose q ot : ℚ) *
      ∑ ca ∈ Finset.range (q - ot + 1), (Nat.choose (q - ot) ca : ℚ) *
      ∑ cb ∈ Finset.range (q - ot - ca + 1), (Nat.choose (q - ot - ca) cb : ℚ) *
      ∑ o ∈ Finset.range (q - ot - ca - cb + 1), (Nat.choose (q - ot - ca - cb) o : ℚ) *
      ∑ w ∈ Finset.range (q - ot - ca - cb - o + 1), (Nat.choose (q - ot - ca - cb - o) w : ℚ) *
      ∑ sa ∈ Finset.range (q - ot - ca - cb - o - w + 1), (Nat.choose (q - ot - ca - cb - o - w) sa : ℚ) *
        if hle : ot + ca + cb + o + w + sa ≤ q then
          ∑ ys_cb : Fin cb → Fin 3, ∑ ys_sb : Fin (q - ot - ca - cb - o - w - sa) → Fin 4,
            seamG0 q (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb)
        else 0 := by
  -- Helper: collapse a `∑ y : Fin k → {x // P x}` when `P` holds uniquely at `x0`
  have huniqP : ∀ {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
      (k : ℕ) (x0 : α) (hx0 : P x0) (hu : ∀ x, P x → x = x0) (F : (Fin k → {x : α // P x}) → ℚ),
      (∑ y : Fin k → {x : α // P x}, F y) = F (fun _ => ⟨x0, hx0⟩) := by
    intro α _ _ P _ k x0 hx0 hu F
    rw [Finset.sum_eq_single (fun _ => ⟨x0, hx0⟩)]
    · intro y _ hne; exfalso; apply hne; funext i; exact Subtype.ext (hu _ (y i).2)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Peel 1: `ot` (`c.val = 0`)
  change ∑ cs : Fin q → Fin 12, (seamG0 q) cs = _
  rw [sum_peel_pred (fun c : Fin 12 => c.val = 0) q (seamG0 q) (seamG0_perm q)]
  refine Finset.sum_congr rfl fun ot hot => ?_
  have hot_le : ot ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hot)
  congr 1
  rw [huniqP (fun c : Fin 12 => c.val = 0) ot ⟨0, by decide⟩ rfl (fun c hc => Fin.ext hc)]
  -- Peel 2: `ca` (`c.1.val = 1`)
  let G1 : (Fin (q - ot) → seamΩ1) → ℚ := fun z1 =>
    (seamG0 q) (fun i => if h : i.val < ot then ⟨0, by decide⟩ else (z1 ⟨i.val - ot, by omega⟩).1)
  have hG1_perm : ∀ (σ : Equiv.Perm (Fin (q - ot))) (z1 : Fin (q - ot) → seamΩ1), G1 (z1 ∘ σ) = G1 z1 := by
    intro σ z1
    let τ : Equiv.Perm (Fin q) :=
      { toFun := fun i => if h : i.val < ot then i else ⟨ot + (σ ⟨i.val - ot, by omega⟩).val, by omega⟩
        invFun := fun i => if h : i.val < ot then i else ⟨ot + (σ.symm ⟨i.val - ot, by omega⟩).val, by omega⟩
        left_inv := fun i => by
          by_cases h : i.val < ot
          · simp [h]
          · have hn : ¬ (ot + (σ ⟨i.val - ot, by omega⟩).val < ot) := by omega
            have hfin : (⟨ot + (σ ⟨i.val - ot, by omega⟩).val - ot, by omega⟩ : Fin (q - ot)) =
                σ ⟨i.val - ot, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp only [dif_neg h, dif_neg hn]
            ext; dsimp only; rw [hfin, σ.symm_apply_apply]; dsimp only; omega
        right_inv := fun i => by
          by_cases h : i.val < ot
          · simp [h]
          · have hn : ¬ (ot + (σ.symm ⟨i.val - ot, by omega⟩).val < ot) := by omega
            have hfin : (⟨ot + (σ.symm ⟨i.val - ot, by omega⟩).val - ot, by omega⟩ : Fin (q - ot)) =
                σ.symm ⟨i.val - ot, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp only [dif_neg h, dif_neg hn]
            ext; dsimp only; rw [hfin, σ.apply_symm_apply]; dsimp only; omega }
    have heq : (fun i : Fin q => if h : i.val < ot then (⟨0, by decide⟩ : Fin 12) else (z1 (σ ⟨i.val - ot, by omega⟩)).1) =
        (fun i : Fin q => if h : i.val < ot then (⟨0, by decide⟩ : Fin 12) else (z1 ⟨i.val - ot, by omega⟩).1) ∘ τ := by
      funext i; by_cases h : i.val < ot
      · simp [τ, h]
      · have hn : ¬ (ot + (σ ⟨i.val - ot, by omega⟩).val < ot) := by omega
        have hfin : (⟨ot + (σ ⟨i.val - ot, by omega⟩).val - ot, by omega⟩ : Fin (q - ot)) =
            σ ⟨i.val - ot, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [Function.comp_apply, τ, Equiv.coe_fn_mk, dif_neg h, dif_neg hn, hfin]
    unfold G1; simp only [Function.comp_apply]; rw [heq]; exact (seamG0_perm q) τ _
  change ∑ z1 : Fin (q - ot) → seamΩ1, G1 z1 = _
  rw [sum_peel_pred (fun c : seamΩ1 => c.1.val = 1) (q - ot) G1 hG1_perm]
  refine Finset.sum_congr rfl fun ca hca => ?_
  have hca_le : ca ≤ q - ot := Nat.lt_succ_iff.mp (Finset.mem_range.mp hca)
  congr 1
  rw [huniqP (fun c : seamΩ1 => c.1.val = 1) ca ⟨⟨1, by decide⟩, by decide⟩ rfl (fun c hc => Subtype.ext (Fin.ext hc))]
  -- Peel 3: `cb` (`c.1.1.val ∈ {2,3,4}`)
  let G2 : (Fin (q - ot - ca) → seamΩ2) → ℚ := fun z2 =>
    G1 (fun j => if h : j.val < ca then ⟨⟨1, by decide⟩, by decide⟩ else (z2 ⟨j.val - ca, by omega⟩).1)
  have hG2_perm : ∀ (σ : Equiv.Perm (Fin (q - ot - ca))) z2, G2 (z2 ∘ σ) = G2 z2 := by
    intro σ z2
    let τ : Equiv.Perm (Fin (q - ot)) :=
      { toFun := fun i => if h : i.val < ca then i else ⟨ca + (σ ⟨i.val - ca, by omega⟩).val, by omega⟩
        invFun := fun i => if h : i.val < ca then i else ⟨ca + (σ.symm ⟨i.val - ca, by omega⟩).val, by omega⟩
        left_inv := fun i => by
          by_cases h : i.val < ca
          · simp [h]
          · have hn : ¬ (ca + (σ ⟨i.val - ca, by omega⟩).val < ca) := by omega
            have hfin : (⟨ca + (σ ⟨i.val - ca, by omega⟩).val - ca, by omega⟩ : Fin (q - ot - ca)) =
                σ ⟨i.val - ca, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp only [dif_neg h, dif_neg hn]
            ext; dsimp only; rw [hfin, σ.symm_apply_apply]; dsimp only; omega
        right_inv := fun i => by
          by_cases h : i.val < ca
          · simp [h]
          · have hn : ¬ (ca + (σ.symm ⟨i.val - ca, by omega⟩).val < ca) := by omega
            have hfin : (⟨ca + (σ.symm ⟨i.val - ca, by omega⟩).val - ca, by omega⟩ : Fin (q - ot - ca)) =
                σ.symm ⟨i.val - ca, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp only [dif_neg h, dif_neg hn]
            ext; dsimp only; rw [hfin, σ.apply_symm_apply]; dsimp only; omega }
    have heq : (fun j : Fin (q - ot) => if h : j.val < ca then (⟨⟨1, by decide⟩, by decide⟩ : seamΩ1) else (z2 (σ ⟨j.val - ca, by omega⟩)).1) =
        (fun j : Fin (q - ot) => if h : j.val < ca then (⟨⟨1, by decide⟩, by decide⟩ : seamΩ1) else (z2 ⟨j.val - ca, by omega⟩).1) ∘ τ := by
      funext j; by_cases h : j.val < ca
      · simp [τ, h]
      · have hn : ¬ (ca + (σ ⟨j.val - ca, by omega⟩).val < ca) := by omega
        have hfin : (⟨ca + (σ ⟨j.val - ca, by omega⟩).val - ca, by omega⟩ : Fin (q - ot - ca)) =
            σ ⟨j.val - ca, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [Function.comp_apply, τ, Equiv.coe_fn_mk, dif_neg h, dif_neg hn, hfin]
    unfold G2; simp only [Function.comp_apply]; rw [heq]; exact hG1_perm τ _
  change ∑ z2 : Fin (q - ot - ca) → seamΩ2, G2 z2 = _
  rw [sum_peel_pred (fun c : seamΩ2 => c.1.1.val = 2 ∨ c.1.1.val = 3 ∨ c.1.1.val = 4) (q - ot - ca) G2 hG2_perm]
  refine Finset.sum_congr rfl fun cb hcb => ?_
  have hcb_le : cb ≤ q - ot - ca := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcb)
  congr 1
  -- Reindex `Fin cb → {c : seamΩ2 // ...}` via `seamECb3` and peel `o`, `w`, `sa` for fixed `ys_cb`!
  let eCbFun : (Fin cb → Fin 3) ≃ (Fin cb → {c : seamΩ2 // c.1.1.val = 2 ∨ c.1.1.val = 3 ∨ c.1.1.val = 4}) :=
    Equiv.arrowCongr (Equiv.refl _) seamECb3
  rw [← eCbFun.sum_comp]
  simp only [eCbFun, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
  have hfix_cb : ∀ ys_cb : Fin cb → Fin 3,
      (∑ z3 : Fin (q - ot - ca - cb) → seamΩ3,
        G2 (fun j => if h : j.val < cb then (seamECb3 (ys_cb ⟨j.val, h⟩)).1 else (z3 ⟨j.val - cb, by omega⟩).1)) =
      ∑ o ∈ Finset.range (q - ot - ca - cb + 1), (Nat.choose (q - ot - ca - cb) o : ℚ) *
      ∑ w ∈ Finset.range (q - ot - ca - cb - o + 1), (Nat.choose (q - ot - ca - cb - o) w : ℚ) *
      ∑ sa ∈ Finset.range (q - ot - ca - cb - o - w + 1), (Nat.choose (q - ot - ca - cb - o - w) sa : ℚ) *
        if hle : ot + ca + cb + o + w + sa ≤ q then
          ∑ ys_sb : Fin (q - ot - ca - cb - o - w - sa) → Fin 4,
            (seamG0 q) ((seamCanonCS q) ot ca cb o w sa hle ys_cb ys_sb)
        else 0 := by
    intro ys_cb
    let G3 : (Fin (q - ot - ca - cb) → seamΩ3) → ℚ := fun z3 =>
      G2 (fun j => if h : j.val < cb then (seamECb3 (ys_cb ⟨j.val, h⟩)).1 else (z3 ⟨j.val - cb, by omega⟩).1)
    have hG3_perm : ∀ (σ : Equiv.Perm (Fin (q - ot - ca - cb))) z3, G3 (z3 ∘ σ) = G3 z3 := by
      intro σ z3
      let τ : Equiv.Perm (Fin (q - ot - ca)) :=
        { toFun := fun i => if h : i.val < cb then i else ⟨cb + (σ ⟨i.val - cb, by omega⟩).val, by omega⟩
          invFun := fun i => if h : i.val < cb then i else ⟨cb + (σ.symm ⟨i.val - cb, by omega⟩).val, by omega⟩
          left_inv := fun i => by
            by_cases h : i.val < cb
            · simp [h]
            · have hn : ¬ (cb + (σ ⟨i.val - cb, by omega⟩).val < cb) := by omega
              have hfin : (⟨cb + (σ ⟨i.val - cb, by omega⟩).val - cb, by omega⟩ : Fin (q - ot - ca - cb)) =
                  σ ⟨i.val - cb, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp only [dif_neg h, dif_neg hn]
              ext; dsimp only; rw [hfin, σ.symm_apply_apply]; dsimp only; omega
          right_inv := fun i => by
            by_cases h : i.val < cb
            · simp [h]
            · have hn : ¬ (cb + (σ.symm ⟨i.val - cb, by omega⟩).val < cb) := by omega
              have hfin : (⟨cb + (σ.symm ⟨i.val - cb, by omega⟩).val - cb, by omega⟩ : Fin (q - ot - ca - cb)) =
                  σ.symm ⟨i.val - cb, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp only [dif_neg h, dif_neg hn]
              ext; dsimp only; rw [hfin, σ.apply_symm_apply]; dsimp only; omega }
      have heq : (fun j : Fin (q - ot - ca) => if h : j.val < cb then (seamECb3 (ys_cb ⟨j.val, h⟩)).1 else (z3 (σ ⟨j.val - cb, by omega⟩)).1) =
          (fun j : Fin (q - ot - ca) => if h : j.val < cb then (seamECb3 (ys_cb ⟨j.val, h⟩)).1 else (z3 ⟨j.val - cb, by omega⟩).1) ∘ τ := by
        funext j; by_cases h : j.val < cb
        · simp [τ, h]
        · have hn : ¬ (cb + (σ ⟨j.val - cb, by omega⟩).val < cb) := by omega
          have hfin : (⟨cb + (σ ⟨j.val - cb, by omega⟩).val - cb, by omega⟩ : Fin (q - ot - ca - cb)) =
              σ ⟨j.val - cb, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [Function.comp_apply, τ, Equiv.coe_fn_mk, dif_neg h, dif_neg hn, hfin]
      unfold G3; simp only [Function.comp_apply]; rw [heq]; exact hG2_perm τ _
    change ∑ z3 : Fin (q - ot - ca - cb) → seamΩ3, G3 z3 = _
    -- Peel 4: `o` (`c = 11`)
    rw [sum_peel_pred (fun c : seamΩ3 => c.1.1.1.val = 11) (q - ot - ca - cb) G3 hG3_perm]
    refine Finset.sum_congr rfl fun o ho => ?_
    have ho_le : o ≤ q - ot - ca - cb := Nat.lt_succ_iff.mp (Finset.mem_range.mp ho)
    congr 1
    let c11 : seamΩ3 := ⟨⟨⟨⟨11, by decide⟩, by decide⟩, by decide⟩, by decide⟩
    rw [huniqP (fun c : seamΩ3 => c.1.1.1.val = 11) o c11 rfl (fun c hc => Subtype.ext (Subtype.ext (Subtype.ext (Fin.ext hc))))]
    -- Peel 5: `w` (`c = 5`)
    let G4 : (Fin (q - ot - ca - cb - o) → seamΩ4) → ℚ := fun z4 =>
      G3 (fun j => if h : j.val < o then c11 else (z4 ⟨j.val - o, by omega⟩).1)
    have hG4_perm : ∀ (σ : Equiv.Perm (Fin (q - ot - ca - cb - o))) z4, G4 (z4 ∘ σ) = G4 z4 := by
      intro σ z4
      let τ : Equiv.Perm (Fin (q - ot - ca - cb)) :=
        { toFun := fun i => if h : i.val < o then i else ⟨o + (σ ⟨i.val - o, by omega⟩).val, by omega⟩
          invFun := fun i => if h : i.val < o then i else ⟨o + (σ.symm ⟨i.val - o, by omega⟩).val, by omega⟩
          left_inv := fun i => by
            by_cases h : i.val < o
            · simp [h]
            · have hn : ¬ (o + (σ ⟨i.val - o, by omega⟩).val < o) := by omega
              have hfin : (⟨o + (σ ⟨i.val - o, by omega⟩).val - o, by omega⟩ : Fin (q - ot - ca - cb - o)) =
                  σ ⟨i.val - o, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp only [dif_neg h, dif_neg hn]
              ext; dsimp only; rw [hfin, σ.symm_apply_apply]; dsimp only; omega
          right_inv := fun i => by
            by_cases h : i.val < o
            · simp [h]
            · have hn : ¬ (o + (σ.symm ⟨i.val - o, by omega⟩).val < o) := by omega
              have hfin : (⟨o + (σ.symm ⟨i.val - o, by omega⟩).val - o, by omega⟩ : Fin (q - ot - ca - cb - o)) =
                  σ.symm ⟨i.val - o, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp only [dif_neg h, dif_neg hn]
              ext; dsimp only; rw [hfin, σ.apply_symm_apply]; dsimp only; omega }
      have heq : (fun j : Fin (q - ot - ca - cb) => if h : j.val < o then c11 else (z4 (σ ⟨j.val - o, by omega⟩)).1) =
          (fun j : Fin (q - ot - ca - cb) => if h : j.val < o then c11 else (z4 ⟨j.val - o, by omega⟩).1) ∘ τ := by
        funext j; by_cases h : j.val < o
        · simp [τ, h]
        · have hn : ¬ (o + (σ ⟨j.val - o, by omega⟩).val < o) := by omega
          have hfin : (⟨o + (σ ⟨j.val - o, by omega⟩).val - o, by omega⟩ : Fin (q - ot - ca - cb - o)) =
              σ ⟨j.val - o, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [Function.comp_apply, τ, Equiv.coe_fn_mk, dif_neg h, dif_neg hn, hfin]
      unfold G4; simp only [Function.comp_apply]; rw [heq]; exact hG3_perm τ _
    change ∑ z4 : Fin (q - ot - ca - cb - o) → seamΩ4, G4 z4 = _
    rw [sum_peel_pred (fun c : seamΩ4 => c.1.1.1.1.val = 5) (q - ot - ca - cb - o) G4 hG4_perm]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw_le : w ≤ q - ot - ca - cb - o := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    congr 1
    let c5 : seamΩ4 := ⟨⟨⟨⟨⟨5, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
    rw [huniqP (fun c : seamΩ4 => c.1.1.1.1.val = 5) w c5 rfl (fun c hc => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (Fin.ext hc)))))]
    -- Peel 6: `sa` (`c = 6`)
    let G5 : (Fin (q - ot - ca - cb - o - w) → seamΩ5) → ℚ := fun z5 =>
      G4 (fun j => if h : j.val < w then c5 else (z5 ⟨j.val - w, by omega⟩).1)
    have hG5_perm : ∀ (σ : Equiv.Perm (Fin (q - ot - ca - cb - o - w))) z5, G5 (z5 ∘ σ) = G5 z5 := by
      intro σ z5
      let τ : Equiv.Perm (Fin (q - ot - ca - cb - o)) :=
        { toFun := fun i => if h : i.val < w then i else ⟨w + (σ ⟨i.val - w, by omega⟩).val, by omega⟩
          invFun := fun i => if h : i.val < w then i else ⟨w + (σ.symm ⟨i.val - w, by omega⟩).val, by omega⟩
          left_inv := fun i => by
            by_cases h : i.val < w
            · simp [h]
            · have hn : ¬ (w + (σ ⟨i.val - w, by omega⟩).val < w) := by omega
              have hfin : (⟨w + (σ ⟨i.val - w, by omega⟩).val - w, by omega⟩ : Fin (q - ot - ca - cb - o - w)) =
                  σ ⟨i.val - w, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp only [dif_neg h, dif_neg hn]
              ext; dsimp only; rw [hfin, σ.symm_apply_apply]; dsimp only; omega
          right_inv := fun i => by
            by_cases h : i.val < w
            · simp [h]
            · have hn : ¬ (w + (σ.symm ⟨i.val - w, by omega⟩).val < w) := by omega
              have hfin : (⟨w + (σ.symm ⟨i.val - w, by omega⟩).val - w, by omega⟩ : Fin (q - ot - ca - cb - o - w)) =
                  σ.symm ⟨i.val - w, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp only [dif_neg h, dif_neg hn]
              ext; dsimp only; rw [hfin, σ.apply_symm_apply]; dsimp only; omega }
      have heq : (fun j : Fin (q - ot - ca - cb - o) => if h : j.val < w then c5 else (z5 (σ ⟨j.val - w, by omega⟩)).1) =
          (fun j : Fin (q - ot - ca - cb - o) => if h : j.val < w then c5 else (z5 ⟨j.val - w, by omega⟩).1) ∘ τ := by
        funext j; by_cases h : j.val < w
        · simp [τ, h]
        · have hn : ¬ (w + (σ ⟨j.val - w, by omega⟩).val < w) := by omega
          have hfin : (⟨w + (σ ⟨j.val - w, by omega⟩).val - w, by omega⟩ : Fin (q - ot - ca - cb - o - w)) =
              σ ⟨j.val - w, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [Function.comp_apply, τ, Equiv.coe_fn_mk, dif_neg h, dif_neg hn, hfin]
      unfold G5; simp only [Function.comp_apply]; rw [heq]; exact hG4_perm τ _
    change ∑ z5 : Fin (q - ot - ca - cb - o - w) → seamΩ5, G5 z5 = _
    rw [sum_peel_pred (fun c : seamΩ5 => c.1.1.1.1.1.val = 6) (q - ot - ca - cb - o - w) G5 hG5_perm]
    refine Finset.sum_congr rfl fun sa hsa => ?_
    have hsa_le : sa ≤ q - ot - ca - cb - o - w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsa)
    have htot_le : ot + ca + cb + o + w + sa ≤ q := by omega
    congr 1
    let c6 : seamΩ5 := ⟨⟨⟨⟨⟨⟨6, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
    rw [huniqP (fun c : seamΩ5 => c.1.1.1.1.1.val = 6) sa c6 rfl (fun c hc => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (Fin.ext hc))))))]
    rw [dif_pos htot_le]
    let eSbFun : (Fin (q - ot - ca - cb - o - w - sa) → Fin 4) ≃
        (Fin (q - ot - ca - cb - o - w - sa) → seamΩ6) :=
      Equiv.arrowCongr (Equiv.refl _) seamESb4
    rw [← eSbFun.sum_comp]
    refine Finset.sum_congr rfl fun ys_sb _ => ?_
    unfold G5 G4 G3 G2 G1
    congr 1; funext i
    unfold seamCanonCS
    by_cases h1 : i.val < ot
    · simp [h1]
    · by_cases h2 : i.val < ot + ca
      · have h2' : i.val - ot < ca := by omega
        simp [h1, h2, h2']
      · by_cases h3 : i.val < ot + ca + cb
        · have h2' : ¬ i.val - ot < ca := by omega
          have h3' : i.val - ot - ca < cb := by omega
          have hidx : (⟨i.val - ot - ca, h3'⟩ : Fin cb) = ⟨i.val - (ot + ca), by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [dif_neg h1, dif_neg h2', dif_pos h3', if_neg h1, dif_neg h2, dif_pos h3, hidx, seamECb3_val]
        · by_cases h4 : i.val < ot + ca + cb + o
          · have h2' : ¬ i.val - ot < ca := by omega
            have h3' : ¬ i.val - ot - ca < cb := by omega
            have h4' : i.val - ot - ca - cb < o := by omega
            simp [h1, h2, h3, h4, h2', h3', h4', c11]
          · by_cases h5 : i.val < ot + ca + cb + o + w
            · have h2' : ¬ i.val - ot < ca := by omega
              have h3' : ¬ i.val - ot - ca < cb := by omega
              have h4' : ¬ i.val - ot - ca - cb < o := by omega
              have h5' : i.val - ot - ca - cb - o < w := by omega
              simp [h1, h2, h3, h4, h5, h2', h3', h4', h5', c5]
            · by_cases h6 : i.val < ot + ca + cb + o + w + sa
              · have h2' : ¬ i.val - ot < ca := by omega
                have h3' : ¬ i.val - ot - ca < cb := by omega
                have h4' : ¬ i.val - ot - ca - cb < o := by omega
                have h5' : ¬ i.val - ot - ca - cb - o < w := by omega
                have h6' : i.val - ot - ca - cb - o - w < sa := by omega
                simp [h1, h2, h3, h4, h5, h6, h2', h3', h4', h5', h6', c6]
              · have h2' : ¬ i.val - ot < ca := by omega
                have h3' : ¬ i.val - ot - ca < cb := by omega
                have h4' : ¬ i.val - ot - ca - cb < o := by omega
                have h5' : ¬ i.val - ot - ca - cb - o < w := by omega
                have h6' : ¬ i.val - ot - ca - cb - o - w < sa := by omega
                have hidx : (⟨i.val - ot - ca - cb - o - w - sa, by omega⟩ : Fin (q - ot - ca - cb - o - w - sa)) =
                    ⟨i.val - (ot + ca + cb + o + w + sa), by omega⟩ := Fin.ext (by dsimp only; omega)
                simp only [dif_neg h1, dif_neg h2', dif_neg h3', dif_neg h4', dif_neg h5', dif_neg h6',
                  if_neg h1, dif_neg h2, dif_neg h3, if_neg h4, if_neg h5, dif_neg h6, eSbFun,
                  Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, hidx, seamESb4_val]
  refine (Finset.sum_congr rfl fun ys_cb _ => hfix_cb ys_cb).trans ?_
  -- Push `∑ ys_cb` inside the 3 sums over `(o, w, sa)`!
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun sa _ => ?_
  by_cases hle : ot + ca + cb + o + w + sa ≤ q
  · simp only [dif_pos hle, ← Finset.mul_sum]
  · simp only [dif_neg hle, mul_zero, Finset.sum_const_zero]

theorem seamFactor_dw (q ot ca cb o w sa : ℕ) (hle : ot + ca + cb + o + w + sa ≤ q)
    (ys_cb : Fin cb → Fin 3) (ys_sb : Fin (q - ot - ca - cb - o - w - sa) → Fin 4) :
    let sb := q - ot - ca - cb - o - w - sa
    (∏ d : Fin q, divWeight (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb d)) =
    (((1024 ^ ot * 512 ^ ca * 448 ^ cb * 32 ^ w * 16 ^ sa * 15 ^ sb : ℕ) : ℚ) / ((2048 ^ q : ℕ) : ℚ)) *
    (∏ i : Fin cb, cbWeight3 (ys_cb i)) * (∏ j : Fin sb, sbWeight4 (ys_sb j)) := by
  intro sb
  have hsum : ot + ca + cb + o + w + sa + sb = q := by omega
  let cs := seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb
  let e7 : ((((((Fin ot ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin o) ⊕ Fin w) ⊕ Fin sa) ⊕ Fin sb) ≃ Fin q :=
    ((((((((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
      finSumFinEquiv).sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
      finSumFinEquiv).sumCongr (Equiv.refl _) |>.trans
      (finSumFinEquiv.trans (finCongr hsum))
  rw [← e7.prod_comp]
  simp only [Fintype.prod_sum_type]
  have p0 : ∏ i : Fin ot, divWeight (cs (e7 (.inl (.inl (.inl (.inl (.inl (.inl i)))))))) = (1024 / 2048 : ℚ) ^ ot := by
    have : ∀ i : Fin ot, divWeight (cs (e7 (.inl (.inl (.inl (.inl (.inl (.inl i)))))))) = 1024 / 2048 := fun i => by
      have hcs : cs (e7 (.inl (.inl (.inl (.inl (.inl (.inl i))))))) = ⟨0, by decide⟩ := by
        simp only [e7, cs, seamCanonCS, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd, if_pos i.isLt]
      rw [hcs]; rfl
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have p1 : ∏ i : Fin ca, divWeight (cs (e7 (.inl (.inl (.inl (.inl (.inl (.inr i)))))))) = (512 / 2048 : ℚ) ^ ca := by
    have : ∀ i : Fin ca, divWeight (cs (e7 (.inl (.inl (.inl (.inl (.inl (.inr i)))))))) = 512 / 2048 := fun i => by
      have h1 : ¬ (ot + i.val < ot) := by omega
      have h2 : ot + i.val < ot + ca := by omega
      have hcs : cs (e7 (.inl (.inl (.inl (.inl (.inl (.inr i))))))) = ⟨1, by decide⟩ := by
        simp only [e7, cs, seamCanonCS, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, if_neg h1, dif_pos h2]
      rw [hcs]; rfl
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have p2 : ∏ i : Fin cb, divWeight (cs (e7 (.inl (.inl (.inl (.inl (.inr i))))))) =
      (448 / 2048 : ℚ) ^ cb * ∏ i : Fin cb, cbWeight3 (ys_cb i) := by
    rw [show (448 / 2048 : ℚ) ^ cb = ∏ _i : Fin cb, (448 / 2048 : ℚ) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : ¬ (ot + ca + i.val < ot) := by omega
    have h2 : ¬ (ot + ca + i.val < ot + ca) := by omega
    have h3 : ot + ca + i.val < ot + ca + cb := by omega
    have hs : ot + ca + i.val - (ot + ca) = i.val := by omega
    simp only [e7, cs, seamCanonCS, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
      Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, if_neg h1, dif_neg h2, dif_pos h3]
    have hidx : (⟨ot + ca + i.val - (ot + ca), by omega⟩ : Fin cb) = i := Fin.ext hs
    rw [hidx, divWeight_seamCbFin12]
  have p3 : ∏ i : Fin o, divWeight (cs (e7 (.inl (.inl (.inl (.inr i)))))) = (1 / 2048 : ℚ) ^ o := by
    have : ∀ i : Fin o, divWeight (cs (e7 (.inl (.inl (.inl (.inr i)))))) = 1 / 2048 := fun i => by
      have h1 : ¬ (ot + ca + cb + i.val < ot) := by omega
      have h2 : ¬ (ot + ca + cb + i.val < ot + ca) := by omega
      have h3 : ¬ (ot + ca + cb + i.val < ot + ca + cb) := by omega
      have h4 : ot + ca + cb + i.val < ot + ca + cb + o := by omega
      have hcs : cs (e7 (.inl (.inl (.inl (.inr i))))) = ⟨11, by decide⟩ := by
        simp only [e7, cs, seamCanonCS, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
          Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, if_neg h1, dif_neg h2, dif_neg h3, if_pos h4]
      rw [hcs]; rfl
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have p4 : ∏ i : Fin w, divWeight (cs (e7 (.inl (.inl (.inr i))))) = (32 / 2048 : ℚ) ^ w := by
    have : ∀ i : Fin w, divWeight (cs (e7 (.inl (.inl (.inr i))))) = 32 / 2048 := fun i => by
      have h1 : ¬ (ot + ca + cb + o + i.val < ot) := by omega
      have h2 : ¬ (ot + ca + cb + o + i.val < ot + ca) := by omega
      have h3 : ¬ (ot + ca + cb + o + i.val < ot + ca + cb) := by omega
      have h4 : ¬ (ot + ca + cb + o + i.val < ot + ca + cb + o) := by omega
      have h5 : ot + ca + cb + o + i.val < ot + ca + cb + o + w := by omega
      have hcs : cs (e7 (.inl (.inl (.inr i)))) = ⟨5, by decide⟩ := by
        simp only [e7, cs, seamCanonCS, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
          Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, if_neg h1, dif_neg h2, dif_neg h3, if_neg h4, if_pos h5]
      rw [hcs]; rfl
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have p5 : ∏ i : Fin sa, divWeight (cs (e7 (.inl (.inr i)))) = (16 / 2048 : ℚ) ^ sa := by
    have : ∀ i : Fin sa, divWeight (cs (e7 (.inl (.inr i)))) = 16 / 2048 := fun i => by
      have h1 : ¬ (ot + ca + cb + o + w + i.val < ot) := by omega
      have h2 : ¬ (ot + ca + cb + o + w + i.val < ot + ca) := by omega
      have h3 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb) := by omega
      have h4 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o) := by omega
      have h5 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o + w) := by omega
      have h6 : ot + ca + cb + o + w + i.val < ot + ca + cb + o + w + sa := by omega
      have hcs : cs (e7 (.inl (.inr i))) = ⟨6, by decide⟩ := by
        simp only [e7, cs, seamCanonCS, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
          Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, if_neg h1, dif_neg h2, dif_neg h3, if_neg h4, if_neg h5, dif_pos h6]
      rw [hcs]; rfl
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have p6 : ∏ i : Fin sb, divWeight (cs (e7 (.inr i))) =
      (15 / 2048 : ℚ) ^ sb * ∏ i : Fin sb, sbWeight4 (ys_sb i) := by
    rw [show (15 / 2048 : ℚ) ^ sb = ∏ _i : Fin sb, (15 / 2048 : ℚ) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : ¬ (ot + ca + cb + o + w + sa + i.val < ot) := by omega
    have h2 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca) := by omega
    have h3 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb) := by omega
    have h4 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o) := by omega
    have h5 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w) := by omega
    have h6 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w + sa) := by omega
    have hs : ot + ca + cb + o + w + sa + i.val - (ot + ca + cb + o + w + sa) = i.val := by omega
    simp only [e7, cs, seamCanonCS, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
      Sum.map_inr, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd, if_neg h1, dif_neg h2,
      dif_neg h3, if_neg h4, if_neg h5, dif_neg h6]
    have hidx : (⟨ot + ca + cb + o + w + sa + i.val - (ot + ca + cb + o + w + sa), by omega⟩ : Fin sb) = i := Fin.ext hs
    rw [hidx, divWeight_seamSbFin12]
  rw [p0, p1, p2, p3, p4, p5, p6]
  simp only [div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_pow]
  have h2048 : (2048 : ℚ) ^ q = (2048 : ℚ) ^ ot * (2048 : ℚ) ^ ca * (2048 : ℚ) ^ cb *
      (2048 : ℚ) ^ o * (2048 : ℚ) ^ w * (2048 : ℚ) ^ sa * (2048 : ℚ) ^ sb := by
    rw [← hsum]; repeat rw [pow_add]
  rw [h2048]; ring

theorem seamFactor_b0 (q ot ca cb o w sa : ℕ) (hle : ot + ca + cb + o + w + sa ≤ q)
    (ys_cb : Fin cb → Fin 3) (ys_sb : Fin (q - ot - ca - cb - o - w - sa) → Fin 4) :
    let sb := q - ot - ca - cb - o - w - sa
    blockCovExact (fun d => b0Mask (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb d)) =
    blockCovExact (canonB0 ca cb w (sa + sb + o) ys_cb) := by
  intro sb
  have hsum : ot + ca + cb + o + w + sa + sb = q := by omega
  let cs := seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb
  -- Embed `Fin (ca + w + (sa + sb + o) + cb)` into `Fin q` (skipping `0..ot-1`!)
  let emb0 : Fin (ca + w + (sa + sb + o) + cb) ↪ Fin q :=
    ⟨fun i =>
      if h1 : i.val < ca then ⟨ot + i.val, by omega⟩
      else if h2 : i.val < ca + w then ⟨ot + ca + cb + o + (i.val - ca), by omega⟩
      else if h3 : i.val < ca + w + o then ⟨ot + ca + cb + (i.val - (ca + w)), by omega⟩
      else if h4 : i.val < ca + w + (sa + sb + o) then ⟨ot + ca + cb + o + w + (i.val - (ca + w + o)), by omega⟩
      else ⟨ot + ca + (i.val - (ca + w + (sa + sb + o))), by omega⟩,
     fun a b hab => by
      have hv := congrArg Fin.val hab
      dsimp only at hv; split_ifs at hv <;> (dsimp only at hv; ext; omega)⟩
  have hemb0 : ∀ i : Fin (ca + w + (sa + sb + o) + cb), (emb0 i).val =
      if i.val < ca then ot + i.val
      else if i.val < ca + w then ot + ca + cb + o + (i.val - ca)
      else if i.val < ca + w + o then ot + ca + cb + (i.val - (ca + w))
      else if i.val < ca + w + (sa + sb + o) then ot + ca + cb + o + w + (i.val - (ca + w + o))
      else ot + ca + (i.val - (ca + w + (sa + sb + o))) := fun i => by
    change (if h1 : i.val < ca then (⟨ot + i.val, _⟩ : Fin q)
      else if h2 : i.val < ca + w then ⟨ot + ca + cb + o + (i.val - ca), _⟩
      else if h3 : i.val < ca + w + o then ⟨ot + ca + cb + (i.val - (ca + w)), _⟩
      else if h4 : i.val < ca + w + (sa + sb + o) then ⟨ot + ca + cb + o + w + (i.val - (ca + w + o)), _⟩
      else ⟨ot + ca + (i.val - (ca + w + (sa + sb + o))), _⟩).val = _
    split_ifs <;> rfl
  refine blockCovExact_embed_zero (canonB0 ca cb w (sa + sb + o) ys_cb) (fun d => b0Mask (cs d)) emb0 ?_ ?_
  · intro i; unfold canonB0 cs seamCanonCS
    have hv := hemb0 i
    by_cases h1 : i.val < ca
    · simp only [if_pos h1] at hv
      have ha1 : ¬ ((emb0 i).val < ot) := by omega
      have ha2 : (emb0 i).val < ot + ca := by omega
      simp only [dif_pos h1, if_neg ha1, dif_pos ha2]; rfl
    · by_cases h2 : i.val < ca + w
      · simp only [if_neg h1, if_pos h2] at hv
        have ha1 : ¬ ((emb0 i).val < ot) := by omega
        have ha2 : ¬ ((emb0 i).val < ot + ca) := by omega
        have ha3 : ¬ ((emb0 i).val < ot + ca + cb) := by omega
        have ha4 : ¬ ((emb0 i).val < ot + ca + cb + o) := by omega
        have ha5 : (emb0 i).val < ot + ca + cb + o + w := by omega
        simp only [dif_neg h1, dif_pos h2, if_neg ha1, dif_neg ha2, dif_neg ha3, if_neg ha4, if_pos ha5]; rfl
      · by_cases h3 : i.val < ca + w + o
        · simp only [if_neg h1, if_neg h2, if_pos h3] at hv
          have h3' : i.val < ca + w + (sa + sb + o) := by omega
          have ha1 : ¬ ((emb0 i).val < ot) := by omega
          have ha2 : ¬ ((emb0 i).val < ot + ca) := by omega
          have ha3 : ¬ ((emb0 i).val < ot + ca + cb) := by omega
          have ha4 : (emb0 i).val < ot + ca + cb + o := by omega
          simp only [dif_neg h1, dif_neg h2, dif_pos h3', if_neg ha1, dif_neg ha2, dif_neg ha3, if_pos ha4]; rfl
        · by_cases h4 : i.val < ca + w + (sa + sb + o)
          · simp only [if_neg h1, if_neg h2, if_neg h3, if_pos h4] at hv
            have ha1 : ¬ ((emb0 i).val < ot) := by omega
            have ha2 : ¬ ((emb0 i).val < ot + ca) := by omega
            have ha3 : ¬ ((emb0 i).val < ot + ca + cb) := by omega
            have ha4 : ¬ ((emb0 i).val < ot + ca + cb + o) := by omega
            have ha5 : ¬ ((emb0 i).val < ot + ca + cb + o + w) := by omega
            simp only [dif_neg h1, dif_neg h2, dif_pos h4, if_neg ha1, dif_neg ha2,
              dif_neg ha3, if_neg ha4, if_neg ha5]
            split_ifs
            · rfl
            · generalize ys_sb _ = u; fin_cases u <;> rfl
          · simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hv
            have ha1 : ¬ ((emb0 i).val < ot) := by omega
            have ha2 : ¬ ((emb0 i).val < ot + ca) := by omega
            have ha3 : (emb0 i).val < ot + ca + cb := by omega
            have hsub : (emb0 i).val - (ot + ca) = i.val - (ca + w + (sa + sb + o)) := by omega
            simp only [dif_neg h1, dif_neg h2, dif_neg h4, if_neg ha1, dif_neg ha2, dif_pos ha3]
            have hidx : (⟨(emb0 i).val - (ot + ca), by omega⟩ : Fin cb) =
                ⟨i.val - (ca + w + (sa + sb + o)), by omega⟩ := Fin.ext hsub
            rw [hidx]; generalize ys_cb _ = u; fin_cases u <;> rfl
  · intro j hj
    have hlt : j.val < ot := by
      by_contra hge
      apply hj
      by_cases h1 : j.val < ot + ca
      · refine ⟨⟨j.val - ot, by omega⟩, Fin.ext ?_⟩
        rw [hemb0]; dsimp only; rw [if_pos (by omega)]; omega
      · by_cases h2 : j.val < ot + ca + cb
        · refine ⟨⟨ca + w + (sa + sb + o) + (j.val - (ot + ca)), by omega⟩, Fin.ext ?_⟩
          rw [hemb0]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
        · by_cases h3 : j.val < ot + ca + cb + o
          · refine ⟨⟨ca + w + (j.val - (ot + ca + cb)), by omega⟩, Fin.ext ?_⟩
            rw [hemb0]; dsimp only
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
          · by_cases h4 : j.val < ot + ca + cb + o + w
            · refine ⟨⟨ca + (j.val - (ot + ca + cb + o)), by omega⟩, Fin.ext ?_⟩
              rw [hemb0]; dsimp only
              rw [if_neg (by omega), if_pos (by omega)]; omega
            · refine ⟨⟨ca + w + o + (j.val - (ot + ca + cb + o + w)), by omega⟩, Fin.ext ?_⟩
              rw [hemb0]; dsimp only
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    unfold cs seamCanonCS; simp only [if_pos hlt]; rfl

theorem seamFactor_b1 (q ot ca cb o w sa : ℕ) (hle : ot + ca + cb + o + w + sa ≤ q)
    (ys_cb : Fin cb → Fin 3) (ys_sb : Fin (q - ot - ca - cb - o - w - sa) → Fin 4) :
    let sb := q - ot - ca - cb - o - w - sa
    blockCovExact (fun d => b1Mask (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb d)) =
    blockCovExact (canonB1 sa sb o ys_sb) := by
  intro sb
  have hsum : ot + ca + cb + o + w + sa + sb = q := by omega
  let cs := seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb
  let emb1 : Fin (sa + o + sb) ↪ Fin q :=
    ⟨fun i =>
      if h1 : i.val < sa then ⟨ot + ca + cb + o + w + i.val, by omega⟩
      else if h2 : i.val < sa + o then ⟨ot + ca + cb + (i.val - sa), by omega⟩
      else ⟨ot + ca + cb + o + w + sa + (i.val - (sa + o)), by omega⟩,
     fun a b hab => by
      have hv := congrArg Fin.val hab; dsimp only at hv; split_ifs at hv <;> (dsimp only at hv; ext; omega)⟩
  have hemb1 : ∀ i : Fin (sa + o + sb), (emb1 i).val =
      if i.val < sa then ot + ca + cb + o + w + i.val
      else if i.val < sa + o then ot + ca + cb + (i.val - sa)
      else ot + ca + cb + o + w + sa + (i.val - (sa + o)) := fun i => by
    change (if h1 : i.val < sa then (⟨ot + ca + cb + o + w + i.val, _⟩ : Fin q)
      else if h2 : i.val < sa + o then ⟨ot + ca + cb + (i.val - sa), _⟩
      else ⟨ot + ca + cb + o + w + sa + (i.val - (sa + o)), _⟩).val = _
    split_ifs <;> rfl
  refine blockCovExact_embed_zero (canonB1 sa sb o ys_sb) (fun d => b1Mask (cs d)) emb1 ?_ ?_
  · intro i; unfold canonB1 cs seamCanonCS
    have hv := hemb1 i
    by_cases h1 : i.val < sa
    · simp only [if_pos h1] at hv
      have ha1 : ¬ ((emb1 i).val < ot) := by omega
      have ha2 : ¬ ((emb1 i).val < ot + ca) := by omega
      have ha3 : ¬ ((emb1 i).val < ot + ca + cb) := by omega
      have ha4 : ¬ ((emb1 i).val < ot + ca + cb + o) := by omega
      have ha5 : ¬ ((emb1 i).val < ot + ca + cb + o + w) := by omega
      have ha6 : (emb1 i).val < ot + ca + cb + o + w + sa := by omega
      simp only [dif_pos h1, if_neg ha1, dif_neg ha2, dif_neg ha3, if_neg ha4, if_neg ha5, dif_pos ha6]; rfl
    · by_cases h2 : i.val < sa + o
      · simp only [if_neg h1, if_pos h2] at hv
        have ha1 : ¬ ((emb1 i).val < ot) := by omega
        have ha2 : ¬ ((emb1 i).val < ot + ca) := by omega
        have ha3 : ¬ ((emb1 i).val < ot + ca + cb) := by omega
        have ha4 : (emb1 i).val < ot + ca + cb + o := by omega
        simp only [dif_neg h1, dif_pos h2, if_neg ha1, dif_neg ha2, dif_neg ha3, if_pos ha4]; rfl
      · simp only [if_neg h1, if_neg h2] at hv
        have ha1 : ¬ ((emb1 i).val < ot) := by omega
        have ha2 : ¬ ((emb1 i).val < ot + ca) := by omega
        have ha3 : ¬ ((emb1 i).val < ot + ca + cb) := by omega
        have ha4 : ¬ ((emb1 i).val < ot + ca + cb + o) := by omega
        have ha5 : ¬ ((emb1 i).val < ot + ca + cb + o + w) := by omega
        have ha6 : ¬ ((emb1 i).val < ot + ca + cb + o + w + sa) := by omega
        have hsub : (emb1 i).val - (ot + ca + cb + o + w + sa) = i.val - (sa + o) := by omega
        simp only [dif_neg h1, dif_neg h2, if_neg ha1, dif_neg ha2, dif_neg ha3, if_neg ha4, if_neg ha5, dif_neg ha6]
        have hidx : (⟨(emb1 i).val - (ot + ca + cb + o + w + sa), by omega⟩ : Fin sb) =
            ⟨i.val - (sa + o), by omega⟩ := Fin.ext hsub
        rw [hidx]; generalize ys_sb _ = u; fin_cases u <;> rfl
  · intro j hj
    have hnot : (j.val < ot + ca + cb) ∨ (ot + ca + cb + o ≤ j.val ∧ j.val < ot + ca + cb + o + w) := by
      by_contra hbad; push Not at hbad; apply hj
      by_cases h1 : j.val < ot + ca + cb + o
      · refine ⟨⟨sa + (j.val - (ot + ca + cb)), by omega⟩, Fin.ext ?_⟩
        rw [hemb1]; dsimp only; rw [if_neg (by omega), if_pos (by omega)]; omega
      · by_cases h2 : j.val < ot + ca + cb + o + w + sa
        · refine ⟨⟨j.val - (ot + ca + cb + o + w), by omega⟩, Fin.ext ?_⟩
          rw [hemb1]; dsimp only; rw [if_pos (by omega)]; omega
        · refine ⟨⟨sa + o + (j.val - (ot + ca + cb + o + w + sa)), by omega⟩, Fin.ext ?_⟩
          rw [hemb1]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; omega
    unfold cs seamCanonCS
    rcases hnot with h1 | ⟨h1, h2⟩
    · by_cases ha1 : j.val < ot
      · simp only [if_pos ha1]; rfl
      · by_cases ha2 : j.val < ot + ca
        · simp only [if_neg ha1, dif_pos ha2]; rfl
        · simp only [if_neg ha1, dif_neg ha2, dif_pos h1]
          generalize ys_cb _ = u; fin_cases u <;> rfl
    · have ha1 : ¬ j.val < ot := by omega
      have ha2 : ¬ j.val < ot + ca := by omega
      have ha3 : ¬ j.val < ot + ca + cb := by omega
      have ha4 : ¬ j.val < ot + ca + cb + o := by omega
      simp only [if_neg ha1, dif_neg ha2, dif_neg ha3, if_neg ha4, if_pos h2]; rfl

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
