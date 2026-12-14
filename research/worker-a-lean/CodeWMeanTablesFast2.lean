import ShrincsGolfCandidate.Match.Tapered.CodeWMeanTablesFast

/-!
# Fast Single-Pass Sliceable Backward-DP Checker & Compressed Seam Bridge (`CodeWMeanTablesFast2`)

Connects `CodeWMeanTablesFast`'s compressed `convolvePowFast`/`convolveNonFarFast` and single-pass
sparse transition row `buildHeadRowNat` to:
1. `groupDom_nonFarFast` & `lastGroupDom_nonFarFast`
2. `evalLastRowFastNat_sound`
3. `evalStepRowFast_sound` (using `buildHeadRowNat_eval_eq` so ALL 6 layers `k = 0..5` share ONE
   sparse transition row `headRow` per state!)
4. `dpCheckFastSliceNat` & `ringMultiVal_le_of_dpCheckFastSlices` (sliceable across arbitrary
   index intervals `[lo, hi)` so every numerical `decide +kernel` shard stays `< 3 GiB` and `< 5s`!)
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

/-! ### 1. `groupDom_nonFarFast` & `lastGroupDom_nonFarFast` -/

theorem groupDom_stateListFast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sts : ι → RState) (v : Vec17)
    (hv : ∀ s : RState, (Finset.univ.filter fun d : ι => sts d = s).card = v.get s)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ w, (pStep w).sum = w.sum)
    (hpStep_le : ∀ w, VecLe w.toStateVec (pStep w).toStateVec) :
    ∀ L : List RState, L.Nodup →
      GroupDom (fun d : {d : ι // sts d ∈ L} => blockProb (sts d.1)) D_CONV
        (convolveStateListFast pStep v L)
  | [], _ => by
    let e0 : Fin 0 ≃ {d : ι // sts d ∈ ([] : List RState)} :=
      { toFun := Fin.elim0, invFun := fun ⟨_, h⟩ => absurd h List.not_mem_nil,
        left_inv := fun i => i.elim0, right_inv := fun ⟨_, h⟩ => absurd h List.not_mem_nil }
    exact groupDom_equiv e0 (groupDom_empty _)
  | s :: rest, hnd => by
    have hDC : 0 < D_CONV := by decide
    have hDP : 0 < D_PMF := by decide
    rw [List.nodup_cons] at hnd
    have ih := groupDom_stateListFast sts v hv pStep hpStep_sum hpStep_le rest hnd.2
    simp only [convolveStateListFast]
    by_cases hc : v.get s = 0
    · have hbeq : (v.get s == 0) = true := beq_iff_eq.mpr hc
      rw [if_pos hbeq]
      have hnone : ∀ d : ι, sts d ≠ s := by
        intro d hd
        have hpos : 0 < (Finset.univ.filter fun i : ι => sts i = s).card :=
          Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
        have hhs := hv s; omega
      let eR : {d : ι // sts d ∈ rest} ≃ {d : ι // sts d ∈ s :: rest} :=
        { toFun := fun ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
          invFun := fun ⟨d, hd⟩ => ⟨d, (List.mem_cons.mp hd).resolve_left (hnone d)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact groupDom_equiv eR ih
    · have hbeq : (v.get s == 0) = false := beq_false_of_ne hc
      rw [if_neg (by simp [hbeq])]
      have hcardS : Fintype.card {d : ι // sts d = s} = v.get s := by
        rw [Fintype.card_subtype]; exact hv s
      let eS : Fin (v.get s) ≃ {d : ι // sts d = s} :=
        (Fintype.equivFinOfCardEq hcardS).symm
      let eSplit : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) ≃ {d : ι // sts d ∈ s :: rest} :=
        { toFun := fun x => match x with
            | Sum.inl ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
            | Sum.inr j => ⟨(eS j).1, by rw [(eS j).2]; exact List.mem_cons_self⟩
          invFun := fun ⟨d, hd⟩ =>
            if h : sts d = s then Sum.inr (eS.symm ⟨d, h⟩)
            else Sum.inl ⟨d, (List.mem_cons.mp hd).resolve_left h⟩
          left_inv := fun x => by
            cases x with
            | inl d =>
              have hne : sts d.1 ≠ s := fun heq => hnd.1 (heq ▸ d.2)
              simp [hne]
            | inr j => simp [(eS j).2]
          right_inv := fun ⟨d, hd⟩ => by
            by_cases h : sts d = s <;> simp [h] }
      have hpow := groupDom_powFast hDP (blockProb_nonneg s) (groupDom_block1 s)
        pStep hpStep_sum hpStep_le (v.get s)
      have hconv := groupDom_convolve hDC hDC (fun _ x => blockProb_nonneg s x)
        ih hpow pStep hpStep_sum hpStep_le
      have hcomp := groupDom_compress hconv id id THR_E10 (fun _ => rfl) (fun _ => vecLe_refl _)
        (fun _ _ _ h => h)
      refine groupDom_equiv eSplit ?_
      have heq : (fun x : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) =>
            blockProb (sts (eSplit x).1)) =
          Sum.elim (fun d : {d : ι // sts d ∈ rest} => blockProb (sts d.1))
            (fun _ : Fin (v.get s) => blockProb s) := by
        funext x; cases x with
        | inl d => rfl
        | inr j => simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, (eS j).2]
      rw [heq]; exact hcomp

theorem groupDom_nonFarFast {q : ℕ} (sts : Fin q → RState) (v : Vec17)
    (hv : countVec sts = v.toStateVec)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ w, (pStep w).sum = w.sum)
    (hpStep_le : ∀ w, VecLe w.toStateVec (pStep w).toStateVec) :
    GroupDom (fun d : {d : Fin q // sts d ≠ .FAR} => blockProb (sts d.1)) D_CONV
      (convolveNonFarFast pStep v) := by
  have hhv : ∀ s : RState, (Finset.univ.filter fun d : Fin q => sts d = s).card = v.get s :=
    fun s => congrFun hv s
  let e : {d : Fin q // sts d ∈ nonFarStates} ≃ {d : Fin q // sts d ≠ .FAR} :=
    { toFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mp hd⟩
      invFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mpr hd⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact groupDom_equiv e (groupDom_stateListFast sts v hhv pStep hpStep_sum hpStep_le nonFarStates nonFarStates_nodup)

theorem lastGroupDom_stateListFast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sts : ι → RState) (v : Vec17)
    (hv : ∀ s : RState, (Finset.univ.filter fun d : ι => sts d = s).card = v.get s) :
    ∀ L : List RState, L.Nodup →
      LastGroupDom (fun d : {d : ι // sts d ∈ L} => lastBlockProb (sts d.1)) D_CONV
        (convolveLastStateListFast v L)
  | [], _ => by
    let e0 : Fin 0 ≃ {d : ι // sts d ∈ ([] : List RState)} :=
      { toFun := Fin.elim0, invFun := fun ⟨_, h⟩ => absurd h List.not_mem_nil,
        left_inv := fun i => i.elim0, right_inv := fun ⟨_, h⟩ => absurd h List.not_mem_nil }
    exact lastGroupDom_equiv e0 (lastGroupDom_empty _)
  | s :: rest, hnd => by
    have hDC : 0 < D_CONV := by decide
    have hDP : 0 < D_PMF := by decide
    rw [List.nodup_cons] at hnd
    have ih := lastGroupDom_stateListFast sts v hv rest hnd.2
    simp only [convolveLastStateListFast]
    by_cases hc : v.get s = 0
    · have hbeq : (v.get s == 0) = true := beq_iff_eq.mpr hc
      rw [if_pos hbeq]
      have hnone : ∀ d : ι, sts d ≠ s := by
        intro d hd
        have hpos : 0 < (Finset.univ.filter fun i : ι => sts i = s).card :=
          Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
        have hhs := hv s; omega
      let eR : {d : ι // sts d ∈ rest} ≃ {d : ι // sts d ∈ s :: rest} :=
        { toFun := fun ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
          invFun := fun ⟨d, hd⟩ => ⟨d, (List.mem_cons.mp hd).resolve_left (hnone d)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact lastGroupDom_equiv eR ih
    · have hbeq : (v.get s == 0) = false := beq_false_of_ne hc
      rw [if_neg (by simp [hbeq])]
      have hcardS : Fintype.card {d : ι // sts d = s} = v.get s := by
        rw [Fintype.card_subtype]; exact hv s
      let eS : Fin (v.get s) ≃ {d : ι // sts d = s} :=
        (Fintype.equivFinOfCardEq hcardS).symm
      let eSplit : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) ≃ {d : ι // sts d ∈ s :: rest} :=
        { toFun := fun x => match x with
            | Sum.inl ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
            | Sum.inr j => ⟨(eS j).1, by rw [(eS j).2]; exact List.mem_cons_self⟩
          invFun := fun ⟨d, hd⟩ =>
            if h : sts d = s then Sum.inr (eS.symm ⟨d, h⟩)
            else Sum.inl ⟨d, (List.mem_cons.mp hd).resolve_left h⟩
          left_inv := fun x => by
            cases x with
            | inl d =>
              have hne : sts d.1 ≠ s := fun heq => hnd.1 (heq ▸ d.2)
              simp [hne]
            | inr j => simp [(eS j).2]
          right_inv := fun ⟨d, hd⟩ => by
            by_cases h : sts d = s <;> simp [h] }
      have hpow := lastGroupDom_powFast hDP (lastBlockProb_nonneg s) (lastGroupDom_block1 s) (v.get s)
      have hconv := lastGroupDom_convolve hDC hDC (fun _ m => lastBlockProb_nonneg s m) ih hpow
      have hcomp := lastGroupDom_compress hconv id THR_E10 (fun _ _ _ h => h)
      refine lastGroupDom_equiv eSplit ?_
      have heq : (fun x : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) =>
            lastBlockProb (sts (eSplit x).1)) =
          Sum.elim (fun d : {d : ι // sts d ∈ rest} => lastBlockProb (sts d.1))
            (fun _ : Fin (v.get s) => lastBlockProb s) := by
        funext x; cases x with
        | inl d => rfl
        | inr j => simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, (eS j).2]
      rw [heq]; exact hcomp

theorem lastGroupDom_nonFarFast {q : ℕ} (sts : Fin q → RState) (v : Vec17)
    (hv : countVec sts = v.toStateVec) :
    LastGroupDom (fun d : {d : Fin q // sts d ≠ .FAR} => lastBlockProb (sts d.1)) D_CONV
      (convolveLastNonFarFast v) := by
  have hhv : ∀ s : RState, (Finset.univ.filter fun d : Fin q => sts d = s).card = v.get s :=
    fun s => congrFun hv s
  let e : {d : Fin q // sts d ∈ nonFarStates} ≃ {d : Fin q // sts d ≠ .FAR} :=
    { toFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mp hd⟩
      invFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mpr hd⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact lastGroupDom_equiv e (lastGroupDom_stateListFast sts v hhv nonFarStates nonFarStates_nodup)

/-! ### 2. Compressed Last-Block & Single-Pass Sparse Interior-Block Evaluators -/

def evalLastRowFastNat (S_Y k_jump : ℕ) (fastPred : Vec17 → Bool)
    (farLastPows : List (List (CovSummary × ℕ × ℕ))) (v : Vec17) : ℕ :=
  if fastPred v then S_Y
  else
    let nf := v.nFAR
    let distNF := (convolveLastNonFarFast v).map fun e => (e.1, covMask e.1, e.2)
    let kMax := min nf k_jump
    let headNum := sumLastHeadFastLoop nf farLastPows distNF (kMax + 1) 0 1 0
    let tailNum :=
      if k_jump < nf then
        sumLastTailLoop nf (nf - k_jump) (k_jump + 1) (chooseFastStep nf (k_jump + 1)) 0 *
          (D_CONV * D_COV)
      else 0
    ceilDiv ((headNum + tailNum) * S_Y) (D_CONV ^ 3 * D_COV)

def evalStepRowFastNat (q k_jump : ℕ) (pStep : Vec17 → Vec17) (fastPred : Vec17 → Bool)
    (proj : Vec17 → ℕ) (yPrevTrie : NatLookupTrie)
    (farPows : List (List (Vec17 × CovSummary × ℕ × ℕ))) (v : Vec17) : ℕ :=
  let yOfOn : ℕ → ℕ := fun nu => yPrevTrie.get 7 (proj (Vec17.maxOnP q nu))
  if fastPred v then
    ceilDiv (onDistEvalNat yOfOn (onDistOfVec v)) D_CONV
  else
    let nf := v.nFAR
    let distNF := (convolveNonFarFast pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    let kMax := min nf k_jump
    let headNum := sumStepHeadLoop nf proj yPrevTrie farPows distNF (kMax + 1) 0 1 0
    let tailNum :=
      if k_jump < nf then
        let k0 := k_jump + 1
        let d0 := onDistStepN D_PMF farLeaveOffNat farLeaveOnNat k0 (onDistOfNonFar v)
        tailStepLoop nf farStayNat farLeaveOffNat farLeaveOnNat yOfOn
          (nf - k_jump) k0 (chooseFastStep nf k0) d0 0 * (D_CONV * D_COV)
      else 0
    ceilDiv (headNum + tailNum) (D_CONV ^ 3 * D_COV)

theorem evalLastRowFastNat_sound (S_Y q k_jump : ℕ) (hSY : 0 < S_Y) (fastPred : Vec17 → Bool)
    (sts : Fin q → RState) (v : Vec17) (hv : countVec sts = v.toStateVec) :
    let farLastPows := (List.range (min q k_jump + 1)).map fun k =>
      (convolveLastPowFast farLastLeavePMFNat D_PMF k).map fun e => (e.1, covMask e.1, e.2)
    ringMultiVal 0 sts ≤ (evalLastRowFastNat S_Y k_jump fastPred farLastPows v : ℚ) / (S_Y : ℚ) := by
  intro farLastPows
  have hDP : 0 < D_PMF := by decide
  have hDC : 0 < D_CONV := by decide
  have hDCOV : 0 < D_COV := by decide
  have hD3 : 0 < D_CONV ^ 3 * D_COV := by positivity
  unfold ringMultiVal evalLastRowFastNat
  by_cases hfast : fastPred v = true
  · rw [if_pos hfast, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSY))]
    have hle1 : ∑ ms : Fin q → Fin 32 × Fin 32,
        (∏ d : Fin q, lastBlockProb (sts d) (ms d)) * blockCovExact ms ≤
        ∑ ms : Fin q → Fin 32 × Fin 32, (∏ d : Fin q, lastBlockProb (sts d) (ms d)) * 1 :=
      Finset.sum_le_sum fun ms _ =>
        mul_le_mul_of_nonneg_left (blockCovExact_le_one ms)
          (Finset.prod_nonneg fun d _ => lastBlockProb_nonneg _ _)
    refine hle1.trans ?_
    simp_rw [mul_one]; rw [← Fintype.prod_sum]
    have h1 : ∀ d : Fin q, ∑ m : Fin 32 × Fin 32, lastBlockProb (sts d) m = 1 := fun d => by
      simpa only [mul_one] using
        (lastBlockEval_eq_sum_lastBlockProb (sts d) (fun _ => 1)).symm.trans (lastBlockEval_const_one _)
    simp [h1]
  · rw [if_neg hfast]
    set nf := v.nFAR
    have hnf_card : Fintype.card {d : Fin q // sts d = .FAR} = nf := by
      rw [Fintype.card_subtype]; exact congrFun hv .FAR
    have hnf_le_q : nf ≤ q := by
      have := Fintype.card_subtype_le (fun d : Fin q => sts d = .FAR)
      rw [Fintype.card_fin] at this; omega
    let eFar : Fin nf ≃ {d : Fin q // sts d = .FAR} := (Fintype.equivFinOfCardEq hnf_card).symm
    let eSplit : {d : Fin q // sts d ≠ .FAR} ⊕ Fin nf ≃ Fin q :=
      { toFun := fun x => match x with | Sum.inl d => d.1 | Sum.inr j => (eFar j).1
        invFun := fun d => if h : sts d = .FAR then Sum.inr (eFar.symm ⟨d, h⟩) else Sum.inl ⟨d, h⟩
        left_inv := fun x => by cases x with | inl d => simp [d.2] | inr j => simp [(eFar j).2]
        right_inv := fun d => by by_cases h : sts d = .FAR <;> simp [h] }
    let eM : ({d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32) × (Fin nf → Fin 32 × Fin 32) ≃
        (Fin q → Fin 32 × Fin 32) :=
      { toFun := fun p d => Sum.elim p.1 p.2 (eSplit.symm d)
        invFun := fun ms => (fun d => ms d.1, fun j => ms (eFar j).1)
        left_inv := fun ⟨m1, m2⟩ => by
          apply Prod.ext
          · funext d; simp [eSplit, d.2]
          · funext j; simp [eSplit, (eFar j).2]
        right_inv := fun ms => by funext d; by_cases h : sts d = .FAR <;> simp [eSplit, h] }
    rw [← eM.sum_comp, Fintype.sum_prod_type]
    have hprodM : ∀ m1 m2,
        (∏ d : Fin q, lastBlockProb (sts d) (eM (m1, m2) d)) =
        (∏ d : {d : Fin q // sts d ≠ .FAR}, lastBlockProb (sts d.1) (m1 d)) *
        (∏ j : Fin nf, lastBlockProb .FAR (m2 j)) := fun m1 m2 => by
      rw [← eSplit.prod_comp, Fintype.prod_sum_type]; congr 1
      · refine Finset.prod_congr rfl fun d _ => by simp [eM, eSplit, d.2]
      · refine Finset.prod_congr rfl fun j _ => by simp [eM, eSplit, (eFar j).2]
    simp_rw [hprodM]; rw [Finset.sum_comm]
    let G : (Fin nf → Fin 32 × Fin 32) → ℚ := fun m2 =>
      ∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
        (∏ d, lastBlockProb (sts d.1) (m1 d)) * blockCovExact (eM (m1, m2))
    have houter_eq :
        (∑ m2 : Fin nf → Fin 32 × Fin 32, ∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
          (∏ d, lastBlockProb (sts d.1) (m1 d)) * (∏ j, lastBlockProb .FAR (m2 j)) *
            blockCovExact (eM (m1, m2))) =
        ∑ m2 : Fin nf → Fin 32 × Fin 32, (∏ j : Fin nf, lastBlockProb .FAR (m2 j)) * G m2 := by
      refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m1 _ => by ring
    rw [houter_eq]
    have hG_perm : ∀ (σ : Equiv.Perm (Fin nf)) (m2 : Fin nf → Fin 32 × Fin 32), G (m2 ∘ σ) = G m2 := by
      intro σ m2
      refine Finset.sum_congr rfl fun m1 _ => congrArg _ ?_
      let τ : Equiv.Perm (Fin q) := eSplit.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans eSplit)
      have heq : eM (m1, m2 ∘ σ) = eM (m1, m2) ∘ τ := by
        funext d; simp only [eM, τ, Function.comp_apply, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply]
        cases eSplit.symm d <;> rfl
      rw [heq]; exact blockCovExact_perm τ (eM (m1, m2))
    rw [show (∑ m2, (∏ j, lastBlockProb .FAR (m2 j)) * G m2) =
        ∑ k ∈ Finset.range (nf + 1),
          (Nat.choose nf k : ℚ) * farLastStayProb ^ (nf - k) *
            ∑ ys : Fin k → Fin 32 × Fin 32,
              (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5) from
      iid_stay_leave_split (lastBlockProb .FAR) zeroMask5 nf G hG_perm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (nf + 1)) (fun k => k ≤ k_jump)]
    have hhead_set : (Finset.range (nf + 1)).filter (fun k => k ≤ k_jump) =
        Finset.range (min nf k_jump + 1) := by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hhead_set]
    have hhead_le :
        (∑ k ∈ Finset.range (min nf k_jump + 1),
          (Nat.choose nf k : ℚ) * farLastStayProb ^ (nf - k) *
            ∑ ys : Fin k → Fin 32 × Fin 32,
              (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
        (sumLastHeadFastLoop nf farLastPows ((convolveLastNonFarFast v).map fun e => (e.1, covMask e.1, e.2))
          (min nf k_jump + 1) 0 1 0 : ℚ) / ((D_CONV ^ 3 * D_COV : ℕ) : ℚ) := by
      have hrawL : farLastPows = ((List.range (min q k_jump + 1)).map
          (convolveLastPowFast farLastLeavePMFNat D_PMF)).map
          (fun fp => fp.map fun e => (e.1, covMask e.1, e.2)) := by
        simp [farLastPows, List.map_map, Function.comp_def]
      have hfast_eq : sumLastHeadFastLoop nf farLastPows
            ((convolveLastNonFarFast v).map fun e => (e.1, covMask e.1, e.2)) (min nf k_jump + 1) 0 1 0 =
          sumLastHeadLoop nf farLastPows
            ((convolveLastNonFarFast v).map fun e => (e.1, covMask e.1, e.2)) (min nf k_jump + 1) 0 1 0 := by
        rw [hrawL]; exact sumLastHeadFastLoop_eq nf _ _ _ _ _ _
      rw [hfast_eq]
      have hloop := sumLastHeadLoop_eq nf farLastPows
        ((convolveLastNonFarFast v).map fun e => (e.1, covMask e.1, e.2)) (min nf k_jump + 1) 0 0
      simp only [Nat.choose_zero_right, zero_add] at hloop
      rw [hloop, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_lt : k < min nf k_jump + 1 := Finset.mem_range.mp hk
      have hk_le_nf : k ≤ nf := by omega
      have hk_lt_q : k < min q k_jump + 1 := by omega
      have hfp : farLastPows.getD k [] =
          (convolveLastPowFast farLastLeavePMFNat D_PMF k).map fun e => (e.1, covMask e.1, e.2) :=
        list_getD_map_range (min q k_jump + 1) _ [] k hk_lt_q
      rw [hfp, sumLastPairNat_eq]
      have hNF := lastGroupDom_nonFarFast sts v hv
      have hLV := lastGroupDom_powFast hDP farLastLeaveProb_nonneg lastGroupDom_farLeave1 k
      let W0 : CovSummary → ℚ := fun cs => (covEvalNat cs : ℚ) / (D_COV : ℚ)
      have hW0_nn : ∀ cs, 0 ≤ W0 cs := fun cs => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcov_bd : ∀ (m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32)
          (ys : Fin k → Fin 32 × Fin 32) (cs1 cs2 : CovSummary),
          CovSound cs1
            (fun u => decide (∃ d, bitAt (m1 d).1.val u = true))
            (fun u => Finset.univ.filter fun d => bitAt (m1 d).2.val u = true) →
          CovSound cs2
            (fun u => @decide (∃ j : Fin k, bitAt (ys j).1.val u = true) Fintype.decidableExistsFintype)
            (fun u => Finset.univ.filter fun j => bitAt (ys j).2.val u = true) →
          blockCovExact (eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
            W0 (covMerge cs1 cs2) := by
        intro m1 ys cs1 cs2 hcs1 hcs2
        have hmer := covMerge_sound_sum hcs1 hcs2
        let msTot : Fin q → Fin 32 × Fin 32 :=
          eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)
        let emb : {d : Fin q // sts d ≠ .FAR} ⊕ Fin k ↪ Fin q :=
          ⟨fun x => match x with | Sum.inl d => d.1 | Sum.inr j => (eFar ⟨j.val, by omega⟩).1,
           fun x y hxy => by
            dsimp only at hxy
            cases x with
            | inl d1 => cases y with
              | inl d2 => exact congrArg Sum.inl (Subtype.ext hxy)
              | inr j2 => exfalso; dsimp only at hxy; exact d1.2 (by rw [hxy]; exact (eFar ⟨j2.val, by omega⟩).2)
            | inr j1 => cases y with
              | inl d2 => exfalso; dsimp only at hxy; exact d2.2 (by rw [← hxy]; exact (eFar ⟨j1.val, by omega⟩).2)
              | inr j2 =>
                have : (⟨j1.val, by omega⟩ : Fin nf) = ⟨j2.val, by omega⟩ := eFar.injective (Subtype.ext hxy)
                exact congrArg Sum.inr (Fin.ext (congrArg (fun x : Fin nf => x.val) this))⟩
        have hsoundQ : (covMerge cs1 cs2).Sound Finset.univ
            (fun u => decide (∃ d : Fin q, bitAt (msTot d).1.val u = true))
            (fun u => Finset.univ.filter fun d : Fin q => bitAt (msTot d).2.val u = true) := by
          have h1 := covSound_embed_to_fin emb hmer
          have hmc_eq : (fun u => decide (∃ x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin k,
                bitAt (Sum.elim m1 ys x).1.val u = true)) =
              fun u => decide (∃ d : Fin q, bitAt (msTot d).1.val u = true) := by
            funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨x, hx⟩; cases x with
              | inl d => exact ⟨d.1, by simpa [msTot, eM, eSplit, d.2] using hx⟩
              | inr j => exact ⟨(eFar ⟨j.val, by omega⟩).1, by simpa [msTot, eM, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hx⟩
            · rintro ⟨d, hd⟩
              by_cases hf : sts d = .FAR
              · simp only [msTot, eM, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf, Sum.elim_inr] at hd
                split_ifs at hd with hlt
                · exact ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, hd⟩
                · simp [zeroMask5, bitAt] at hd
              · simp only [msTot, eM, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf, Sum.elim_inl] at hd
                exact ⟨Sum.inl ⟨d, hf⟩, hd⟩
          have hD_eq : ∀ u : Fin 5,
              (Finset.univ.filter fun x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin k =>
                bitAt (Sum.elim m1 ys x).2.val u = true).map emb =
              Finset.univ.filter fun d : Fin q => bitAt (msTot d).2.val u = true := by
            have hembL : ∀ d' : {d : Fin q // sts d ≠ .FAR}, emb (Sum.inl d') = d'.1 := fun _ => rfl
            have hembR : ∀ j : Fin k, emb (Sum.inr j) = (eFar ⟨j.val, by omega⟩).1 := fun _ => rfl
            intro u; ext d; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩; cases x with
              | inl d' => rw [hembL]; simpa [msTot, eM, eSplit, d'.2] using hx
              | inr j => rw [hembR]; simpa [msTot, eM, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hx
            · intro hd
              by_cases hf : sts d = .FAR
              · simp only [msTot, eM, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf, Sum.elim_inr] at hd
                split_ifs at hd with hlt
                · exact ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, hd, by
                    show (eFar ⟨(eFar.symm ⟨d, hf⟩).val, _⟩).1 = d
                    rw [show (⟨(eFar.symm ⟨d, hf⟩).val, _⟩ : Fin nf) = eFar.symm ⟨d, hf⟩ from Fin.ext rfl, eFar.apply_symm_apply]⟩
                · simp [zeroMask5, bitAt] at hd
              · simp only [msTot, eM, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf, Sum.elim_inl] at hd
                exact ⟨Sum.inl ⟨d, hf⟩, hd, rfl⟩
          have hD_fun : (fun u : Fin 5 =>
              (Finset.univ.filter fun x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin k =>
                bitAt (Sum.elim m1 ys x).2.val u = true).map emb) =
              fun u => Finset.univ.filter fun d : Fin q => bitAt (msTot d).2.val u = true := funext hD_eq
          rwa [hmc_eq, hD_fun] at h1
        exact (blockCovExact_le_covEval (ms := msTot) hsoundQ).trans
          (by dsimp only [W0]; rw [show (D_COV : ℚ) = (10 ^ 9 : ℚ) by norm_num [D_COV]]; exact covEval_le_covEvalNat _)
      have hinner_bd :
          (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) *
            G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
          (((convolveLastNonFarFast v).map fun e1 =>
            ((convolveLastPowFast farLastLeavePMFNat D_PMF k).map fun e2 =>
              e1.2 * e2.2 * covEvalNat (covMerge e1.1 e2.1)).sum).sum : ℚ) /
            ((D_CONV * D_CONV * D_COV : ℕ) : ℚ) := by
        rw [show (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) *
            G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) =
            ∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
              (∏ d, lastBlockProb (sts d.1) (m1 d)) *
              (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j, farLastLeaveProb (ys j)) *
                blockCovExact (eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5))) from by
          simp only [G, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun ys _ => by ring]
        let d2 := convolveLastPowFast farLastLeavePMFNat D_PMF k
        let W1 : CovSummary → ℚ := fun cs1 =>
          (d2.map fun e2 => (e2.2 : ℚ) * W0 (covMerge cs1 e2.1)).sum / (D_CONV : ℚ)
        have hW1_nn : ∀ cs1, 0 ≤ W1 cs1 := fun cs1 =>
          div_nonneg (List.sum_nonneg fun y hy => by
            rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy
            exact mul_nonneg (Nat.cast_nonneg _) (hW0_nn _)) (Nat.cast_nonneg _)
        have hstep := hNF W1 hW1_nn
          (fun m1 => ∑ ys : Fin k → Fin 32 × Fin 32, (∏ j, farLastLeaveProb (ys j)) *
            blockCovExact (eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)))
          (fun m1 => Finset.sum_nonneg fun ys _ =>
            mul_nonneg (Finset.prod_nonneg fun _ _ => farLastLeaveProb_nonneg _) (blockCovExact_nonneg _))
          (fun m1 cs1 hcs1 => hLV (fun cs2 => W0 (covMerge cs1 cs2)) (fun _ => hW0_nn _) _
            (fun _ => blockCovExact_nonneg _) (fun ys cs2 hcs2 => hcov_bd m1 ys cs1 cs2 hcs1 hcs2))
        refine hstep.trans_eq ?_
        have hpull1 := list_sum_mul_div_const (convolveLastNonFarFast v)
          (fun cs1 => (d2.map fun e2 => (e2.2 : ℚ) * W0 (covMerge cs1 e2.1)).sum) (D_CONV : ℚ)
        rw [hpull1, div_div]
        have hpull2 : ∀ cs1 : CovSummary,
            (d2.map fun e2 => (e2.2 : ℚ) * W0 (covMerge cs1 e2.1)).sum =
            (d2.map fun e2 => (e2.2 : ℚ) * (covEvalNat (covMerge cs1 e2.1) : ℚ)).sum / (D_COV : ℚ) := fun cs1 =>
          list_sum_mul_div_const d2 (fun cs2 => (covEvalNat (covMerge cs1 cs2) : ℚ)) (D_COV : ℚ)
        simp_rw [hpull2]
        rw [list_sum_mul_div_const (convolveLastNonFarFast v)
          (fun cs1 => (d2.map fun e2 => (e2.2 : ℚ) * (covEvalNat (covMerge cs1 e2.1) : ℚ)).sum)
          (D_COV : ℚ), div_div]
        congr 1
        · clear hNF hLV hstep hpull1 hpull2
          induction convolveLastNonFarFast v with
          | nil => simp
          | cons e1 tl ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
            congr 1
            change (e1.2 : ℚ) * (d2.map fun e2 => (e2.2 : ℚ) * (covEvalNat (covMerge e1.1 e2.1) : ℚ)).sum =
              ((d2.map fun e2 => e1.2 * e2.2 * covEvalNat (covMerge e1.1 e2.1)).sum : ℚ)
            generalize d2 = L2
            induction L2 with
            | nil => simp
            | cons e2 t2 ih2 => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ← ih2]; ring
        · simp only [Nat.cast_mul]; ring
      have hst_bd := rat_pow_le_powScale hDP farLastStayProb_nonneg farLastStayProb_le_nat (nf - k)
      have hmul := mul_le_mul hst_bd hinner_bd
        (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => farLastLeaveProb_nonneg _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => lastBlockProb_nonneg _ _)
            (blockCovExact_nonneg _)))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose nf k))
      rw [mul_assoc]; refine hmul2.trans_eq ?_; simp only [Nat.cast_mul, Nat.cast_pow]; ring
    have htail_le :
        (∑ k ∈ (Finset.range (nf + 1)).filter (fun k => ¬ k ≤ k_jump),
          (Nat.choose nf k : ℚ) * farLastStayProb ^ (nf - k) *
            ∑ ys : Fin k → Fin 32 × Fin 32,
              (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
        ((if k_jump < nf then
            sumLastTailLoop nf (nf - k_jump) (k_jump + 1) (chooseFastStep nf (k_jump + 1)) 0 *
              (D_CONV * D_COV)
          else 0 : ℕ) : ℚ) / ((D_CONV ^ 3 * D_COV : ℕ) : ℚ) := by
      by_cases hkn : k_jump < nf
      · rw [if_pos hkn, chooseFastStep_eq, sumLastTailLoop_eq]; simp only [zero_add]
        have hfilt : (Finset.range (nf + 1)).filter (fun k => ¬ k ≤ k_jump) =
            (Finset.range (nf - k_jump)).image (fun j => k_jump + 1 + j) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨k - (k_jump + 1), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hfilt, Finset.sum_image (fun a _ b _ h => by omega)]
        rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_le_sum fun j _ => ?_
        set k := k_jump + 1 + j
        have hG1 : ∀ m2, G m2 ≤ 1 := fun m2 => by
          calc G m2 ≤ ∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
                (∏ d, lastBlockProb (sts d.1) (m1 d)) * 1 :=
              Finset.sum_le_sum fun m1 _ =>
                mul_le_mul_of_nonneg_left (blockCovExact_le_one _)
                  (Finset.prod_nonneg fun d _ => lastBlockProb_nonneg _ _)
            _ = 1 := by
              simp_rw [mul_one]; rw [← Fintype.prod_sum]
              have h1 : ∀ d : {d : Fin q // sts d ≠ .FAR},
                  ∑ m : Fin 32 × Fin 32, lastBlockProb (sts d.1) m = 1 := fun d => by
                simpa only [mul_one] using
                  (lastBlockEval_eq_sum_lastBlockProb (sts d.1) (fun _ => 1)).symm.trans
                    (lastBlockEval_const_one _)
              simp [h1]
        have hys_bd :
            (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
            farLastLeaveMass ^ k := by
          calc _ ≤ ∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) * 1 :=
                Finset.sum_le_sum fun ys _ =>
                  mul_le_mul_of_nonneg_left (hG1 _) (Finset.prod_nonneg fun _ _ => farLastLeaveProb_nonneg _)
            _ = farLastLeaveMass ^ k := by
                simp_rw [mul_one]; rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
        have hst := rat_pow_le_powScale hDP farLastStayProb_nonneg farLastStayProb_le_nat (nf - k)
        have hlv := rat_pow_le_powScale hDP farLastLeaveMass_nonneg farLastLeaveMass_le_nat k
        have hprod_le : farLastStayProb ^ (nf - k) *
            (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
            ((powScale D_PMF farLastStayNat (nf - k) : ℚ) / (D_CONV : ℚ)) *
            ((powScale D_PMF farLastLeaveMassNat k : ℚ) / (D_CONV : ℚ)) :=
          mul_le_mul hst (hys_bd.trans hlv)
            (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => farLastLeaveProb_nonneg _)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => lastBlockProb_nonneg _ _)
                (blockCovExact_nonneg _)))
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hm2 := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg (Nat.choose nf k))
        rw [mul_assoc]; refine hm2.trans_eq ?_
        have hDC0 : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
        have hDCOV0 : (D_COV : ℚ) ≠ 0 := by norm_num [D_COV]
        simp only [Nat.cast_mul, Nat.cast_pow]; field_simp
      · rw [if_neg hkn]
        have hempty : (Finset.range (nf + 1)).filter (fun k => ¬ k ≤ k_jump) = ∅ := by ext k; simp; omega
        rw [hempty, Finset.sum_empty]; simp
    have hsum := add_le_add hhead_le htail_le
    rw [← add_div, ← Nat.cast_add] at hsum
    exact hsum.trans (div_le_ceilDiv_scaled hD3 hSY)

theorem evalStepRowFastNat_sound (S_Y q k_jump k : ℕ) (hSY : 0 < S_Y)
    (pStep : Vec17 → Vec17) (fastPred : Vec17 → Bool)
    (hpStep_sum : ∀ w, (pStep w).sum = w.sum)
    (hpStep_le : ∀ w, VecLe w.toStateVec (pStep w).toStateVec)
    (proj : Vec17 → ℕ) (yPrevTrie : NatLookupTrie)
    (hyPrev : ∀ sts' : Fin q → RState,
      ringMultiVal k sts' ≤ (yPrevTrie.get 7 (proj (Vec17.ofStateVec (countVec sts'))) : ℚ) / (S_Y : ℚ))
    (sts : Fin q → RState) (v : Vec17) (hv : countVec sts = v.toStateVec) :
    let farPows := (List.range (min q k_jump + 1)).map fun j =>
      (convolvePowFast pStep (leaveDist1 .FAR) D_PMF j).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    ringMultiVal (k + 1) sts ≤
      (evalStepRowFastNat q k_jump pStep fastPred proj yPrevTrie farPows v : ℚ) / (S_Y : ℚ) := by
  intro farPows
  have hDP : 0 < D_PMF := by decide
  have hDC : 0 < D_CONV := by decide
  have hDCOV : 0 < D_COV := by decide
  have hD3 : 0 < D_CONV ^ 3 * D_COV := by positivity
  unfold ringMultiVal
  let yOfOn : ℕ → ℕ := fun nu => yPrevTrie.get 7 (proj (Vec17.maxOnP q nu))
  have hval_bd : ∀ (xs : Fin q → BlockOut), (∀ d, (xs d).1 ≠ .ADJ1) →
      blockCovExact (fun d => (xs d).2) * ringMultiVal k (fun d => (xs d).1) ≤
        (yOfOn ((Finset.univ.filter fun d : Fin q => isOnRState (xs d).1 = true).card) : ℚ) / (S_Y : ℚ) := by
    intro xs hnadj
    set nu := (Finset.univ.filter fun d : Fin q => isOnRState (xs d).1 = true).card
    have hnu_le : nu ≤ q := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin q)) (fun d => isOnRState (xs d).1 = true)
      simpa using this
    have hcov1 : blockCovExact (fun d => (xs d).2) * ringMultiVal k (fun d => (xs d).1) ≤
        ringMultiVal k (fun d => (xs d).1) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (blockCovExact_le_one _) (ringMultiVal_nonneg k _)
    refine hcov1.trans ?_
    rw [ringMultiValVec_eq k (fun d => (xs d).1)]
    have hleMax : VecLe (countVec (fun d => (xs d).1)) (Vec17.maxOnP q nu).toStateVec := by
      rw [Vec17.toStateVec_maxOnP]; exact countVec_le_vecMaxOnP xs hnadj
    refine (ringMultiValVec_mono k hleMax).trans ?_
    have hsumMax : (Vec17.maxOnP q nu).sum = q := by
      simp only [Vec17.maxOnP, Vec17.sum, Vec17.zero]; omega
    exact ringMultiValVec_le_of_bound (proj := fun w => proj w)
      (y := fun idx => (yPrevTrie.get 7 idx : ℚ) / (S_Y : ℚ)) hyPrev (Vec17.maxOnP q nu) hsumMax
  unfold evalStepRowFastNat
  by_cases hfast : fastPred v = true
  · rw [if_pos hfast]
    have hdom := onDistDom_ofVec sts v hv
    have hbd := hdom (fun nu => (yOfOn nu : ℚ) / (S_Y : ℚ))
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun xs => blockCovExact (fun d => (xs d).2) * ringMultiVal k (fun d => (xs d).1))
      (fun _ => mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _)) hval_bd
    rw [onDistEvalNat_cast, div_div, mul_comm (S_Y : ℚ) (D_CONV : ℚ), ← div_div] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDC) (Nat.cast_nonneg _))
  · rw [if_neg hfast]
    set nf := v.nFAR
    have hnf_card : Fintype.card {d : Fin q // sts d = .FAR} = nf := by
      rw [Fintype.card_subtype]; exact congrFun hv .FAR
    have hnf_le_q : nf ≤ q := by
      have := Fintype.card_subtype_le (fun d : Fin q => sts d = .FAR)
      rw [Fintype.card_fin] at this; omega
    let eFar : Fin nf ≃ {d : Fin q // sts d = .FAR} := (Fintype.equivFinOfCardEq hnf_card).symm
    let eSplit : {d : Fin q // sts d ≠ .FAR} ⊕ Fin nf ≃ Fin q :=
      { toFun := fun x => match x with | Sum.inl d => d.1 | Sum.inr j => (eFar j).1
        invFun := fun d => if h : sts d = .FAR then Sum.inr (eFar.symm ⟨d, h⟩) else Sum.inl ⟨d, h⟩
        left_inv := fun x => by cases x with | inl d => simp [d.2] | inr j => simp [(eFar j).2]
        right_inv := fun d => by by_cases h : sts d = .FAR <;> simp [h] }
    let eX : ({d : Fin q // sts d ≠ .FAR} → BlockOut) × (Fin nf → BlockOut) ≃ (Fin q → BlockOut) :=
      { toFun := fun p d => Sum.elim p.1 p.2 (eSplit.symm d)
        invFun := fun xs => (fun d => xs d.1, fun j => xs (eFar j).1)
        left_inv := fun ⟨x1, x2⟩ => by
          apply Prod.ext
          · funext d; simp [eSplit, d.2]
          · funext j; simp [eSplit, (eFar j).2]
        right_inv := fun xs => by funext d; by_cases h : sts d = .FAR <;> simp [eSplit, h] }
    rw [← eX.sum_comp, Fintype.sum_prod_type]
    have hprodX : ∀ x1 x2,
        (∏ d : Fin q, blockProb (sts d) (eX (x1, x2) d)) =
        (∏ d : {d : Fin q // sts d ≠ .FAR}, blockProb (sts d.1) (x1 d)) *
        (∏ j : Fin nf, blockProb .FAR (x2 j)) := fun x1 x2 => by
      rw [← eSplit.prod_comp, Fintype.prod_sum_type]; congr 1
      · refine Finset.prod_congr rfl fun d _ => by simp [eX, eSplit, d.2]
      · refine Finset.prod_congr rfl fun j _ => by simp [eX, eSplit, (eFar j).2]
    simp_rw [hprodX]; rw [Finset.sum_comm]
    let G : (Fin nf → BlockOut) → ℚ := fun x2 =>
      ∑ x1 : {d : Fin q // sts d ≠ .FAR} → BlockOut,
        (∏ d, blockProb (sts d.1) (x1 d)) *
        (blockCovExact (fun d => (eX (x1, x2) d).2) * ringMultiVal k (fun d => (eX (x1, x2) d).1))
    have houter_eq :
        (∑ x2 : Fin nf → BlockOut, ∑ x1 : {d : Fin q // sts d ≠ .FAR} → BlockOut,
          (∏ d, blockProb (sts d.1) (x1 d)) * (∏ j, blockProb .FAR (x2 j)) *
            (blockCovExact (fun d => (eX (x1, x2) d).2) * ringMultiVal k (fun d => (eX (x1, x2) d).1))) =
        ∑ x2 : Fin nf → BlockOut, (∏ j : Fin nf, blockProb .FAR (x2 j)) * G x2 := by
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => by ring
    rw [houter_eq]
    have hG_perm : ∀ (σ : Equiv.Perm (Fin nf)) (x2 : Fin nf → BlockOut), G (x2 ∘ σ) = G x2 := by
      intro σ x2
      refine Finset.sum_congr rfl fun x1 _ => congrArg _ ?_
      let τ : Equiv.Perm (Fin q) := eSplit.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans eSplit)
      have heq : eX (x1, x2 ∘ σ) = eX (x1, x2) ∘ τ := by
        funext d; simp only [eX, τ, Function.comp_apply, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply]
        cases eSplit.symm d <;> rfl
      rw [heq]
      have h1 := blockCovExact_perm τ (fun d => (eX (x1, x2) d).2)
      have h2 : ringMultiVal k (fun d => (eX (x1, x2) (τ d)).1) =
          ringMultiVal k (fun d => (eX (x1, x2) d).1) :=
        ringMultiVal_eq_of_countVec_eq k (by
          funext s; unfold countVec
          refine Finset.card_bij (fun d _ => τ d) (fun d hd => ?_) (fun _ _ _ _ h => τ.injective h) (fun d hd => ?_)
          · rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, hd.2⟩
          · rw [Finset.mem_filter] at hd
            exact ⟨τ.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd.2⟩, τ.apply_symm_apply d⟩)
      dsimp only [Function.comp_apply]; exact congrArg₂ (· * ·) h1 h2
    rw [show (∑ x2, (∏ j, blockProb .FAR (x2 j)) * G x2) =
        ∑ m ∈ Finset.range (nf + 1),
          (Nat.choose nf m : ℚ) * stateStayProb .FAR ^ (nf - m) *
            ∑ ys : Fin m → BlockOut,
              (∏ j : Fin m, stateLeaveProb .FAR (ys j)) *
              G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) from
      iid_stay_leave_split (blockProb .FAR) (stayOutOf .FAR) nf G hG_perm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (nf + 1)) (fun m => m ≤ k_jump)]
    have hhead_set : (Finset.range (nf + 1)).filter (fun m => m ≤ k_jump) =
        Finset.range (min nf k_jump + 1) := by ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hhead_set]
    have hhead_le :
        (∑ m ∈ Finset.range (min nf k_jump + 1),
          (Nat.choose nf m : ℚ) * stateStayProb .FAR ^ (nf - m) *
            ∑ ys : Fin m → BlockOut,
              (∏ j : Fin m, stateLeaveProb .FAR (ys j)) *
              G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) ≤
        (sumStepHeadLoop nf proj yPrevTrie farPows
          ((convolveNonFarFast pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
          (min nf k_jump + 1) 0 1 0 : ℚ) / (((D_CONV ^ 3 * D_COV : ℕ) : ℚ) * (S_Y : ℚ)) := by
      have hloop := sumStepHeadLoop_eq nf proj yPrevTrie farPows
        ((convolveNonFarFast pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
        (min nf k_jump + 1) 0 0
      simp only [Nat.choose_zero_right, zero_add] at hloop
      rw [hloop, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_lt : m < min nf k_jump + 1 := Finset.mem_range.mp hm
      have hm_le_nf : m ≤ nf := by omega
      have hm_lt_q : m < min q k_jump + 1 := by omega
      have hfp : farPows.getD m [] =
          (convolvePowFast pStep (leaveDist1 .FAR) D_PMF m).map fun e =>
            (e.1.1, e.1.2, covMask e.1.2, e.2) :=
        list_getD_map_range (min q k_jump + 1) _ [] m hm_lt_q
      rw [hfp, sumStepPairNat_eq]
      have hNF := groupDom_nonFarFast sts v hv pStep hpStep_sum hpStep_le
      have hLV := groupDom_powFast hDP (stateLeaveProb_nonneg .FAR) (groupDom_leave1 .FAR)
        pStep hpStep_sum hpStep_le m
      let W0 : StateVec → CovSummary → ℚ := fun vtot cs =>
        ((covEvalNat cs : ℚ) / (D_COV : ℚ)) * ringMultiValVec k (vecAdd vtot (vecSingle .FAR (nf - m)))
      have hW0_nn : ∀ vt cs, 0 ≤ W0 vt cs := fun vt cs =>
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ringMultiValVec_nonneg k _)
      have hW0_mono : ∀ vt1 vt2 cs, VecLe vt1 vt2 → W0 vt1 cs ≤ W0 vt2 cs := fun vt1 vt2 cs hv12 =>
        mul_le_mul_of_nonneg_left (ringMultiValVec_mono k (vecLe_add_right hv12 _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hF_bd : ∀ (x1 : {d : Fin q // sts d ≠ .FAR} → BlockOut) (ys : Fin m → BlockOut)
          (cs1 cs2 : CovSummary),
          CovSound cs1
            (fun u => decide (∃ d, bitAt (x1 d).2.1.val u = true))
            (fun u => Finset.univ.filter fun d => bitAt (x1 d).2.2.val u = true) →
          CovSound cs2
            (fun u => @decide (∃ j : Fin m, bitAt (ys j).2.1.val u = true) Fintype.decidableExistsFintype)
            (fun u => Finset.univ.filter fun j => bitAt (ys j).2.2.val u = true) →
          blockCovExact (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
            ringMultiVal k (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).1) ≤
            W0 (vecAdd (subCountVec x1) (subCountVec ys)) (covMerge cs1 cs2) := by
        intro x1 ys cs1 cs2 hcs1 hcs2
        let xsTot := eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)
        have hcnt : countVec (fun d => (xsTot d).1) =
            vecAdd (vecAdd (subCountVec x1) (subCountVec ys)) (vecSingle .FAR (nf - m)) := by
          funext s
          have heq : {d : Fin q // (xsTot d).1 = s} ≃
              ({d : {d : Fin q // sts d ≠ .FAR} // (x1 d).1 = s} ⊕ {j : Fin m // (ys j).1 = s}) ⊕
              {j : Fin nf // ¬ j.val < m ∧ (.FAR : RState) = s} :=
            { toFun := fun ⟨d, hd⟩ =>
                if hf : sts d = .FAR then
                  if hlt : (eFar.symm ⟨d, hf⟩).val < m then
                    Sum.inl (Sum.inr ⟨⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, by
                      simpa only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                        dif_pos hf, Sum.elim_inr, dif_pos hlt] using hd⟩)
                  else
                    Sum.inr ⟨eFar.symm ⟨d, hf⟩, hlt, by
                      simpa only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                        dif_pos hf, Sum.elim_inr, dif_neg hlt, stayOutOf, stayRState, endState] using hd⟩
                else
                  Sum.inl (Sum.inl ⟨⟨d, hf⟩, by
                    simpa only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                      dif_neg hf, Sum.elim_inl] using hd⟩)
              invFun := fun y => match y with
                | Sum.inl (Sum.inl ⟨d, hd⟩) => ⟨d.1, by simpa [xsTot, eX, eSplit, d.2] using hd⟩
                | Sum.inl (Sum.inr ⟨j, hj⟩) => ⟨(eFar ⟨j.val, by omega⟩).1, by
                    simpa [xsTot, eX, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hj⟩
                | Sum.inr ⟨j, hnot, hs⟩ => ⟨(eFar j).1, by
                    simpa [xsTot, eX, eSplit, (eFar j).2, hnot, stayOutOf, stayRState, endState] using hs⟩
              left_inv := fun ⟨d, hd⟩ => by
                by_cases hf : sts d = .FAR
                · by_cases hlt : (eFar.symm ⟨d, hf⟩).val < m <;> simp [hf, hlt]
                · simp [hf]
              right_inv := fun y => by
                rcases y with (⟨d, hd⟩ | ⟨j, hj⟩) | ⟨j, hnot, hs⟩
                · simp [d.2]
                · simp [(eFar ⟨j.val, by omega⟩).2, j.isLt]
                · simp [(eFar j).2, hnot] }
          unfold countVec subCountVec vecAdd vecSingle
          simp only [← Fintype.card_subtype]
          rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_sum]; congr 1
          by_cases hs : s = .FAR
          · subst hs; rw [if_pos rfl, Fintype.card_subtype]
            have hbij : (Finset.univ.filter fun j : Fin nf => ¬ j.val < m ∧ (.FAR : RState) = .FAR).card =
                (Finset.univ : Finset (Fin (nf - m))).card :=
              Finset.card_bij (fun j hj => ⟨j.val - m, by have := (Finset.mem_filter.mp hj).2.1; omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb h => Fin.ext (by
                  have h1 := (Finset.mem_filter.mp ha).2.1; have h2 := (Finset.mem_filter.mp hb).2.1
                  have := congrArg (fun x : Fin (nf - m) => x.val) h; dsimp at this; omega))
                (fun r _ => ⟨⟨m + r.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, rfl⟩, Fin.ext (by dsimp; omega)⟩)
            rw [hbij, Finset.card_fin]
          · have hne : (.FAR : RState) ≠ s := Ne.symm hs
            rw [if_neg hs, Fintype.card_subtype]; simp [hne]
        have hmer := covMerge_sound_sum (m₁ := fun d => (x1 d).2) (m₂ := fun j => (ys j).2) hcs1 hcs2
        let emb : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m ↪ Fin q :=
          ⟨fun x => match x with | Sum.inl d => d.1 | Sum.inr j => (eFar ⟨j.val, by omega⟩).1,
           fun x y hxy => by
            dsimp only at hxy
            cases x with
            | inl d1 => cases y with
              | inl d2 => exact congrArg Sum.inl (Subtype.ext hxy)
              | inr j2 => exfalso; dsimp only at hxy; exact d1.2 (by rw [hxy]; exact (eFar ⟨j2.val, by omega⟩).2)
            | inr j1 => cases y with
              | inl d2 => exfalso; dsimp only at hxy; exact d2.2 (by rw [← hxy]; exact (eFar ⟨j1.val, by omega⟩).2)
              | inr j2 =>
                have : (⟨j1.val, by omega⟩ : Fin nf) = ⟨j2.val, by omega⟩ := eFar.injective (Subtype.ext hxy)
                exact congrArg Sum.inr (Fin.ext (congrArg (fun x : Fin nf => x.val) this))⟩
        have hmc_eq : (fun u => decide (∃ x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m,
              bitAt (Sum.elim (fun d => (x1 d).2) (fun j => (ys j).2) x).1.val u = true)) =
            fun u => decide (∃ d : Fin q, bitAt (xsTot d).2.1.val u = true) := by
          funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨x, hx⟩; cases x with
            | inl d => exact ⟨d.1, by simpa [xsTot, eX, eSplit, d.2] using hx⟩
            | inr j => exact ⟨(eFar ⟨j.val, by omega⟩).1, by simpa [xsTot, eX, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hx⟩
          · rintro ⟨d, hd⟩
            by_cases hf : sts d = .FAR
            · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf, Sum.elim_inr] at hd
              split_ifs at hd with hlt
              · exact ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, hd⟩
              · simp [stayOutOf, zeroMask5, bitAt] at hd
            · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf, Sum.elim_inl] at hd
              exact ⟨Sum.inl ⟨d, hf⟩, hd⟩
        have hD_eq : ∀ u : Fin 5,
            (Finset.univ.filter fun x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m =>
              bitAt (Sum.elim (fun d => (x1 d).2) (fun j => (ys j).2) x).2.val u = true).map emb =
            Finset.univ.filter fun d : Fin q => bitAt (xsTot d).2.2.val u = true := by
          have hembL : ∀ d' : {d : Fin q // sts d ≠ .FAR}, emb (Sum.inl d') = d'.1 := fun _ => rfl
          have hembR : ∀ j : Fin m, emb (Sum.inr j) = (eFar ⟨j.val, by omega⟩).1 := fun _ => rfl
          intro u; ext d; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; cases x with
            | inl d' => rw [hembL]; simpa [xsTot, eX, eSplit, d'.2] using hx
            | inr j => rw [hembR]; simpa [xsTot, eX, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hx
          · intro hd
            by_cases hf : sts d = .FAR
            · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf, Sum.elim_inr] at hd
              split_ifs at hd with hlt
              · exact ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, hd, by
                  show (eFar ⟨(eFar.symm ⟨d, hf⟩).val, _⟩).1 = d
                  rw [show (⟨(eFar.symm ⟨d, hf⟩).val, _⟩ : Fin nf) = eFar.symm ⟨d, hf⟩ from Fin.ext rfl, eFar.apply_symm_apply]⟩
              · simp [stayOutOf, zeroMask5, bitAt] at hd
            · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf, Sum.elim_inl] at hd
              exact ⟨Sum.inl ⟨d, hf⟩, hd, rfl⟩
        have hsoundQ : (covMerge cs1 cs2).Sound Finset.univ
            (fun u => decide (∃ d : Fin q, bitAt (xsTot d).2.1.val u = true))
            (fun u => Finset.univ.filter fun d : Fin q => bitAt (xsTot d).2.2.val u = true) := by
          have h1 := covSound_embed_to_fin emb hmer
          have hD_fun : (fun u : Fin 5 =>
              (Finset.univ.filter fun x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m =>
                bitAt (Sum.elim (fun d => (x1 d).2) (fun j => (ys j).2) x).2.val u = true).map emb) =
              fun u => Finset.univ.filter fun d : Fin q => bitAt (xsTot d).2.2.val u = true := funext hD_eq
          rwa [hmc_eq, hD_fun] at h1
        have hce : blockCovExact (fun d => (xsTot d).2) ≤ (covEvalNat (covMerge cs1 cs2) : ℚ) / (D_COV : ℚ) :=
          (blockCovExact_le_covEval (ms := fun d => (xsTot d).2) hsoundQ).trans
            (by rw [show (D_COV : ℚ) = (10 ^ 9 : ℚ) by norm_num [D_COV]]; exact covEval_le_covEvalNat _)
        rw [ringMultiValVec_eq k (fun d => (xsTot d).1), hcnt]
        exact mul_le_mul_of_nonneg_right hce (ringMultiValVec_nonneg k _)
      have hinner_bd :
          (∑ ys : Fin m → BlockOut, (∏ j : Fin m, stateLeaveProb .FAR (ys j)) *
            G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) ≤
          (((convolveNonFarFast pStep v).map fun e1 =>
            ((convolvePowFast pStep (leaveDist1 .FAR) D_PMF m).map fun e2 =>
              e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
                yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m)))).sum).sum : ℚ) /
            (((D_CONV * D_CONV * D_COV : ℕ) : ℚ) * (S_Y : ℚ)) := by
        rw [show (∑ ys : Fin m → BlockOut, (∏ j, stateLeaveProb .FAR (ys j)) *
            G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) =
            ∑ x1 : {d : Fin q // sts d ≠ .FAR} → BlockOut,
              (∏ d, blockProb (sts d.1) (x1 d)) *
              (∑ ys : Fin m → BlockOut, (∏ j, stateLeaveProb .FAR (ys j)) *
                (blockCovExact (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
                 ringMultiVal k (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).1))) from by
          simp only [G, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun ys _ => by ring]
        let d2 := convolvePowFast pStep (leaveDist1 .FAR) D_PMF m
        let W1 : StateVec → CovSummary → ℚ := fun v1 cs1 =>
          (d2.map fun e2 => (e2.2 : ℚ) * W0 (vecAdd v1 e2.1.1.toStateVec) (covMerge cs1 e2.1.2)).sum / (D_CONV : ℚ)
        have hW1_nn : ∀ v1 cs1, 0 ≤ W1 v1 cs1 := fun v1 cs1 =>
          div_nonneg (List.sum_nonneg fun y hy => by
            rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy
            exact mul_nonneg (Nat.cast_nonneg _) (hW0_nn _ _)) (Nat.cast_nonneg _)
        have hW1_mono : ∀ v1 v1' cs1, VecLe v1 v1' → W1 v1 cs1 ≤ W1 v1' cs1 := fun v1 v1' cs1 hv12 => by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          clear hLV hNF
          induction d2 with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (mul_le_mul_of_nonneg_left (hW0_mono _ _ _ (vecLe_add_right hv12 _))
              (Nat.cast_nonneg _)) ih
        have hstep := hNF.2 W1 hW1_nn hW1_mono
          (fun x1 => ∑ ys : Fin m → BlockOut, (∏ j, stateLeaveProb .FAR (ys j)) *
            (blockCovExact (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
             ringMultiVal k (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).1)))
          (fun x1 => Finset.sum_nonneg fun ys _ =>
            mul_nonneg (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _)
              (mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _)))
          (fun x1 cs1 hcs1 => hLV.2
            (fun v2 cs2 => W0 (vecAdd (subCountVec x1) v2) (covMerge cs1 cs2))
            (fun _ _ => hW0_nn _ _) (fun _ _ _ hv2 => hW0_mono _ _ _ (vecLe_add_left _ hv2))
            _ (fun _ => mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))
            (fun ys cs2 hcs2 => hF_bd x1 ys cs1 cs2 hcs1 hcs2))
        refine hstep.trans ?_
        have hcardNF : Fintype.card {d : Fin q // sts d ≠ .FAR} = q - nf := by
          rw [Fintype.card_subtype]
          have hcomp : (Finset.univ.filter fun d : Fin q => sts d ≠ .FAR) =
              Finset.univ \ (Finset.univ.filter fun d : Fin q => sts d = .FAR) := by ext d; simp
          rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
          have : (Finset.univ.filter fun d : Fin q => sts d = .FAR).card = nf := congrFun hv .FAR
          rw [this]
        have hW0_to_y : ∀ e1 ∈ convolveNonFarFast pStep v, ∀ e2 ∈ d2,
            W0 (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (covMerge e1.1.2 e2.1.2) ≤
            ((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
            ((yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)) := by
          intro e1 he1 e2 he2
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          rw [← Vec17.toStateVec_add, ← Vec17.toStateVec_addSlot]
          have hsumTot : ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m)).sum = q := by
            have hs1 : e1.1.1.sum = q - nf := (hNF.1 e1 he1).trans hcardNF
            have hs2 : e2.1.1.sum = m := by simpa using hLV.1 e2 he2
            have hsadd : ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m)).sum =
                e1.1.1.sum + e2.1.1.sum + (nf - m) := by
              rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_addSlot, Vec17.toStateVec_add]
              have h1 := Vec17.sum_eq_finset_sum e1.1.1
              have h2 := Vec17.sum_eq_finset_sum e2.1.1
              have h3 := Vec17.sum_single .FAR (nf - m)
              rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_single] at h3
              simp only [vecAdd, Finset.sum_add_distrib]; omega
            omega
          exact ringMultiValVec_le_of_bound (proj := fun w => proj w)
            (y := fun idx => (yPrevTrie.get 7 idx : ℚ) / (S_Y : ℚ)) hyPrev _ hsumTot
        have hsum_le :
            ((convolveNonFarFast pStep v).map fun e1 => (e1.2 : ℚ) * W1 e1.1.1.toStateVec e1.1.2).sum / (D_CONV : ℚ) ≤
            ((convolveNonFarFast pStep v).map fun e1 => (e1.2 : ℚ) *
              ((d2.map fun e2 => (e2.2 : ℚ) *
                (((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
                 ((yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)))).sum /
                (D_CONV : ℚ))).sum / (D_CONV : ℚ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hmem : ∀ (l1 : List ((Vec17 × CovSummary) × ℕ)),
              (∀ e1 ∈ l1, ∀ e2 ∈ d2,
                W0 (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (covMerge e1.1.2 e2.1.2) ≤
                ((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
                ((yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ))) →
              (l1.map fun e1 => (e1.2 : ℚ) * W1 e1.1.1.toStateVec e1.1.2).sum ≤
              (l1.map fun e1 => (e1.2 : ℚ) *
                ((d2.map fun e2 => (e2.2 : ℚ) *
                  (((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
                   ((yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)))).sum /
                  (D_CONV : ℚ))).sum := by
            intro l1 hl1; induction l1 with
            | nil => simp
            | cons e1 tl ih =>
              simp only [List.map_cons, List.sum_cons]
              refine add_le_add (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (ih fun a ha => hl1 a (List.mem_cons_of_mem _ ha))
              have he1 := hl1 e1 List.mem_cons_self
              clear ih hl1 hW0_to_y hstep hNF hLV; generalize d2 = L2 at he1 ⊢
              induction L2 with
              | nil => simp
              | cons e2 t2 ih2 =>
                simp only [List.map_cons, List.sum_cons]
                exact add_le_add (mul_le_mul_of_nonneg_left (he1 e2 List.mem_cons_self) (Nat.cast_nonneg _))
                  (ih2 fun b hb => he1 b (List.mem_cons_of_mem _ hb))
          exact hmem _ hW0_to_y
        refine hsum_le.trans_eq ?_
        have hpull1 := list_sum_mul_div_const (convolveNonFarFast pStep v)
          (fun x1 => (d2.map fun e2 => (e2.2 : ℚ) *
            (((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
             ((yPrevTrie.get 7 (proj ((x1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)))).sum) (D_CONV : ℚ)
        rw [hpull1, div_div]
        have hpull2 : ∀ x1 : Vec17 × CovSummary,
            (d2.map fun e2 => (e2.2 : ℚ) *
              (((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
               ((yPrevTrie.get 7 (proj ((x1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)))).sum =
            (d2.map fun e2 => (e2.2 : ℚ) *
              ((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) *
               (yPrevTrie.get 7 (proj ((x1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ))).sum /
              ((D_COV : ℚ) * (S_Y : ℚ)) := fun x1 => by
          simpa only [div_mul_div_comm] using
            list_sum_mul_div_const d2 (fun x2 => (covEvalNat (covMerge x1.2 x2.2) : ℚ) *
              (yPrevTrie.get 7 (proj ((x1.1.add x2.1).addSlot .FAR (nf - m))) : ℚ)) ((D_COV : ℚ) * (S_Y : ℚ))
        simp_rw [hpull2]
        rw [list_sum_mul_div_const (convolveNonFarFast pStep v)
          (fun x1 => (d2.map fun e2 => (e2.2 : ℚ) *
            ((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) *
             (yPrevTrie.get 7 (proj ((x1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ))).sum)
          ((D_COV : ℚ) * (S_Y : ℚ)), div_div]
        congr 1
        · clear hNF hLV hstep hW0_to_y hsum_le hpull1 hpull2
          induction convolveNonFarFast pStep v with
          | nil => simp
          | cons e1 tl ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
            congr 1
            change (e1.2 : ℚ) * (d2.map fun e2 => (e2.2 : ℚ) *
                ((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) *
                 (yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ))).sum =
              ((d2.map fun e2 => e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
                yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m)))).sum : ℚ)
            generalize d2 = L2
            induction L2 with
            | nil => simp
            | cons e2 t2 ih2 => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ← ih2]; ring
        · simp only [Nat.cast_mul]; ring
      have hst_bd := rat_pow_le_powScale hDP (stateStayProb_nonneg .FAR) (stateStayProb_le_nat .FAR) (nf - m)
      have hmul := mul_le_mul hst_bd hinner_bd
        (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => blockProb_nonneg _ _)
            (mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose nf m))
      rw [mul_assoc]; refine hmul2.trans_eq ?_; simp only [farStayNat, Nat.cast_mul, Nat.cast_pow]; ring
    have htail_le :
        (∑ m ∈ (Finset.range (nf + 1)).filter (fun m => ¬ m ≤ k_jump),
          (Nat.choose nf m : ℚ) * stateStayProb .FAR ^ (nf - m) *
            ∑ ys : Fin m → BlockOut,
              (∏ j : Fin m, stateLeaveProb .FAR (ys j)) *
              G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) ≤
        ((if k_jump < nf then
            tailStepLoop nf farStayNat farLeaveOffNat farLeaveOnNat yOfOn
              (nf - k_jump) (k_jump + 1) (chooseFastStep nf (k_jump + 1))
              (onDistStepN D_PMF farLeaveOffNat farLeaveOnNat (k_jump + 1) (onDistOfNonFar v)) 0 *
              (D_CONV * D_COV)
          else 0 : ℕ) : ℚ) / (((D_CONV ^ 3 * D_COV : ℕ) : ℚ) * (S_Y : ℚ)) := by
      by_cases hkn : k_jump < nf
      · rw [if_pos hkn, chooseFastStep_eq, tailStepLoop_eq]; simp only [zero_add]
        have hfilt : (Finset.range (nf + 1)).filter (fun m => ¬ m ≤ k_jump) =
            (Finset.range (nf - k_jump)).image (fun j => k_jump + 1 + j) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨m - (k_jump + 1), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hfilt, Finset.sum_image (fun a _ b _ h => by omega)]
        rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < nf - k_jump := Finset.mem_range.mp hj
        set m := k_jump + 1 + j
        have hm_le_nf : m ≤ nf := by omega
        have hNFon := onDistDom_ofNonFar sts v hv
        have hnadj_lv : ∀ ms, stateLeaveProb .FAR (.ADJ1, ms) = 0 := fun ms => by
          unfold stateLeaveProb; split_ifs; rfl; exact blockProb_adj1_zero_all .FAR ms
        have hcomb := onDistDom_stepN hNFon hDP (stateLeaveProb_nonneg .FAR) hnadj_lv
          (stateLeaveOffProb_le_nat .FAR) (stateLeaveOnProb_le_nat .FAR) m
        have hinner_tail :
            (∑ ys : Fin m → BlockOut, (∏ i : Fin m, stateLeaveProb .FAR (ys i)) *
              G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) ≤
            ((onDistEvalNat yOfOn (onDistStepN D_PMF farLeaveOffNat farLeaveOnNat m (onDistOfNonFar v)) : ℚ) /
              ((D_CONV : ℚ) * (S_Y : ℚ))) := by
          let ePair : ({d : Fin q // sts d ≠ .FAR} ⊕ Fin m → BlockOut) ≃
              ({d : Fin q // sts d ≠ .FAR} → BlockOut) × (Fin m → BlockOut) :=
            { toFun := fun f => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
              invFun := fun p => Sum.elim p.1 p.2
              left_inv := fun f => funext fun x => by cases x <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          have hrew :
              (∑ ys : Fin m → BlockOut, (∏ i : Fin m, stateLeaveProb .FAR (ys i)) *
                G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) =
              ∑ z : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m → BlockOut,
                (∏ u, Sum.elim (fun d : {d : Fin q // sts d ≠ .FAR} => blockProb (sts d.1))
                  (fun _ : Fin m => stateLeaveProb .FAR) u (z u)) *
                (blockCovExact (fun d => (eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
                 ringMultiVal k (fun d => (eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR) d).1)) := by
            rw [← ePair.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun ys _ => ?_
            simp only [G, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Fintype.prod_sum_type]; simp [ePair]; ring
          rw [hrew]
          have hbd := hcomb (fun nu => (yOfOn nu : ℚ) / (S_Y : ℚ))
            (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (fun z => blockCovExact (fun d => (eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
              ringMultiVal k (fun d => (eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR) d).1))
            (fun _ => mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))
            (fun z hnadj => by
              let xsTot := eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR)
              have hnadj_tot : ∀ d : Fin q, (xsTot d).1 ≠ .ADJ1 := fun d => by
                by_cases hf : sts d = .FAR
                · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf, Sum.elim_inr]
                  split_ifs with hlt
                  · exact hnadj (Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩)
                  · decide
                · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf, Sum.elim_inl]
                  exact hnadj (Sum.inl ⟨d, hf⟩)
              have hcard_on : (Finset.univ.filter fun d : Fin q => isOnRState (xsTot d).1 = true).card =
                  (Finset.univ.filter fun u : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m => isOnRState (z u).1 = true).card := by
                have heq : {d : Fin q // isOnRState (xsTot d).1 = true} ≃
                    {u : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m // isOnRState (z u).1 = true} :=
                  { toFun := fun ⟨d, hd⟩ =>
                      if hf : sts d = .FAR then
                        if hlt : (eFar.symm ⟨d, hf⟩).val < m then
                          ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, by simpa [xsTot, eX, eSplit, ePair, hf, hlt] using hd⟩
                        else
                          False.elim (by simp [xsTot, eX, eSplit, hf, hlt, stayOutOf, stayRState, endState, isOnRState] at hd)
                      else ⟨Sum.inl ⟨d, hf⟩, by simpa [xsTot, eX, eSplit, ePair, hf] using hd⟩
                    invFun := fun ⟨u, hu⟩ => match u, hu with
                      | Sum.inl d, hd => ⟨d.1, by simpa [xsTot, eX, eSplit, ePair, d.2] using hd⟩
                      | Sum.inr j, hj => ⟨(eFar ⟨j.val, by omega⟩).1, by simpa [xsTot, eX, eSplit, ePair, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hj⟩
                    left_inv := fun ⟨d, hd⟩ => by
                      dsimp only; by_cases hf : sts d = .FAR
                      · by_cases hlt : (eFar.symm ⟨d, hf⟩).val < m
                        · rw [dif_pos hf, dif_pos hlt]
                          exact Subtype.ext (by
                            show (eFar ⟨(eFar.symm ⟨d, hf⟩).val, _⟩).1 = d
                            rw [show (⟨(eFar.symm ⟨d, hf⟩).val, _⟩ : Fin nf) = eFar.symm ⟨d, hf⟩ from Fin.ext rfl, eFar.apply_symm_apply])
                        · exfalso; simp [xsTot, eX, eSplit, hf, hlt, stayOutOf, stayRState, endState, isOnRState] at hd
                      · rw [dif_neg hf]
                    right_inv := fun ⟨u, hu⟩ => by
                      cases u with | inl d => simp [d.2] | inr j => simp [(eFar ⟨j.val, by omega⟩).2, j.isLt] }
                simp only [← Fintype.card_subtype]; exact Fintype.card_congr heq
              rw [← hcard_on]; exact hval_bd xsTot hnadj_tot)
          refine hbd.trans_eq ?_; rw [onDistEvalNat_cast, div_div, mul_comm (S_Y : ℚ) (D_CONV : ℚ)]; rfl
        have hst := rat_pow_le_powScale hDP (stateStayProb_nonneg .FAR) (stateStayProb_le_nat .FAR) (nf - m)
        have hprod := mul_le_mul hst hinner_tail
          (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => blockProb_nonneg _ _)
              (mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hm2 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (Nat.choose nf m))
        rw [mul_assoc]; refine hm2.trans_eq ?_
        have hDC0 : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
        have hDCOV0 : (D_COV : ℚ) ≠ 0 := by norm_num [D_COV]
        have hSY0 : (S_Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSY)
        simp only [farStayNat, Nat.cast_mul, Nat.cast_pow]; field_simp
      · rw [if_neg hkn]
        have hempty : (Finset.range (nf + 1)).filter (fun m => ¬ m ≤ k_jump) = ∅ := by ext m; simp; omega
        rw [hempty, Finset.sum_empty]; simp
    have hsum := add_le_add hhead_le htail_le
    rw [← add_div, ← Nat.cast_add, ← div_div] at hsum
    exact hsum.trans (div_le_div_of_nonneg_right (div_le_ceilDiv_rat hD3) (Nat.cast_nonneg _))

/-! ### 3. Precomputed Non-FAR Power Tables, Single-Pass All-Layer Checker, & Sliceable `dpCheckFastSliceNat` -/

def rstateIdx : RState → ℕ
  | .ON_0 => 0 | .FAR => 1 | .S1_a => 2 | .S1_b => 3 | .ON_W => 4
  | .S1_W => 5 | .W1_a => 6 | .W1_b => 7 | .W1_W => 8 | .W2L => 9
  | .W2 => 10 | .C4_1 => 11 | .C4_2 => 12 | .MAX => 13 | .ON_P => 14
  | .ADJ1 => 15 | .C4_1W => 16

def maxSlotInSlice (states : Array Vec17) (lo hi : ℕ) (s : RState) : ℕ :=
  (List.range (hi - lo)).foldl (fun m d => max m ((states.getD (lo + d) Vec17.zero).get s)) 0

theorem le_maxSlotInSlice (states : Array Vec17) (lo hi i : ℕ) (hlo : lo ≤ i) (hhi : i < hi) (s : RState) :
    (states.getD i Vec17.zero).get s ≤ maxSlotInSlice states lo hi s := by
  unfold maxSlotInSlice
  have haux : ∀ (l : List ℕ) (init : ℕ),
      init ≤ l.foldl (fun m d => max m ((states.getD (lo + d) Vec17.zero).get s)) init ∧
      ∀ x ∈ l, (states.getD (lo + x) Vec17.zero).get s ≤
        l.foldl (fun m d => max m ((states.getD (lo + d) Vec17.zero).get s)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => absurd h List.not_mem_nil⟩
    | cons hd tl ih =>
      intro init; simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (max init ((states.getD (lo + hd) Vec17.zero).get s))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  have hmem := (haux (List.range (hi - lo)) 0).2 (i - lo) (List.mem_range.mpr (by omega))
  rwa [show lo + (i - lo) = i by omega] at hmem

def buildNfPows (pStep : Vec17 → Vec17) (states : Array Vec17) (lo hi : ℕ) :
    Array (Array (List ((Vec17 × CovSummary) × ℕ))) :=
  #[convolvePowFastArr pStep (blockDist1 .ON_0) D_PMF (maxSlotInSlice states lo hi .ON_0),
    #[],
    convolvePowFastArr pStep (blockDist1 .S1_a) D_PMF (maxSlotInSlice states lo hi .S1_a),
    convolvePowFastArr pStep (blockDist1 .S1_b) D_PMF (maxSlotInSlice states lo hi .S1_b),
    convolvePowFastArr pStep (blockDist1 .ON_W) D_PMF (maxSlotInSlice states lo hi .ON_W),
    convolvePowFastArr pStep (blockDist1 .S1_W) D_PMF (maxSlotInSlice states lo hi .S1_W),
    convolvePowFastArr pStep (blockDist1 .W1_a) D_PMF (maxSlotInSlice states lo hi .W1_a),
    convolvePowFastArr pStep (blockDist1 .W1_b) D_PMF (maxSlotInSlice states lo hi .W1_b),
    convolvePowFastArr pStep (blockDist1 .W1_W) D_PMF (maxSlotInSlice states lo hi .W1_W),
    convolvePowFastArr pStep (blockDist1 .W2L) D_PMF (maxSlotInSlice states lo hi .W2L),
    convolvePowFastArr pStep (blockDist1 .W2) D_PMF (maxSlotInSlice states lo hi .W2),
    convolvePowFastArr pStep (blockDist1 .C4_1) D_PMF (maxSlotInSlice states lo hi .C4_1),
    convolvePowFastArr pStep (blockDist1 .C4_2) D_PMF (maxSlotInSlice states lo hi .C4_2),
    convolvePowFastArr pStep (blockDist1 .MAX) D_PMF (maxSlotInSlice states lo hi .MAX),
    convolvePowFastArr pStep (blockDist1 .ON_P) D_PMF (maxSlotInSlice states lo hi .ON_P),
    convolvePowFastArr pStep (blockDist1 .ADJ1) D_PMF (maxSlotInSlice states lo hi .ADJ1),
    convolvePowFastArr pStep (blockDist1 .C4_1W) D_PMF (maxSlotInSlice states lo hi .C4_1W)]

def buildNfLastPows (states : Array Vec17) (lo hi : ℕ) :
    Array (Array (List (CovSummary × ℕ))) :=
  #[convolveLastPowFastArr (lastBlockPMFNat .ON_0) D_PMF (maxSlotInSlice states lo hi .ON_0),
    #[],
    convolveLastPowFastArr (lastBlockPMFNat .S1_a) D_PMF (maxSlotInSlice states lo hi .S1_a),
    convolveLastPowFastArr (lastBlockPMFNat .S1_b) D_PMF (maxSlotInSlice states lo hi .S1_b),
    convolveLastPowFastArr (lastBlockPMFNat .ON_W) D_PMF (maxSlotInSlice states lo hi .ON_W),
    convolveLastPowFastArr (lastBlockPMFNat .S1_W) D_PMF (maxSlotInSlice states lo hi .S1_W),
    convolveLastPowFastArr (lastBlockPMFNat .W1_a) D_PMF (maxSlotInSlice states lo hi .W1_a),
    convolveLastPowFastArr (lastBlockPMFNat .W1_b) D_PMF (maxSlotInSlice states lo hi .W1_b),
    convolveLastPowFastArr (lastBlockPMFNat .W1_W) D_PMF (maxSlotInSlice states lo hi .W1_W),
    convolveLastPowFastArr (lastBlockPMFNat .W2L) D_PMF (maxSlotInSlice states lo hi .W2L),
    convolveLastPowFastArr (lastBlockPMFNat .W2) D_PMF (maxSlotInSlice states lo hi .W2),
    convolveLastPowFastArr (lastBlockPMFNat .C4_1) D_PMF (maxSlotInSlice states lo hi .C4_1),
    convolveLastPowFastArr (lastBlockPMFNat .C4_2) D_PMF (maxSlotInSlice states lo hi .C4_2),
    convolveLastPowFastArr (lastBlockPMFNat .MAX) D_PMF (maxSlotInSlice states lo hi .MAX),
    convolveLastPowFastArr (lastBlockPMFNat .ON_P) D_PMF (maxSlotInSlice states lo hi .ON_P),
    convolveLastPowFastArr (lastBlockPMFNat .ADJ1) D_PMF (maxSlotInSlice states lo hi .ADJ1),
    convolveLastPowFastArr (lastBlockPMFNat .C4_1W) D_PMF (maxSlotInSlice states lo hi .C4_1W)]

def convolveStateListArr (nfPows : Array (Array (List ((Vec17 × CovSummary) × ℕ))))
    (pStep : Vec17 → Vec17) (v : Vec17) : List RState → List ((Vec17 × CovSummary) × ℕ)
  | [] => [((Vec17.zero, .cutOnly 0), D_CONV)]
  | s :: rest =>
    let acc := convolveStateListArr nfPows pStep v rest
    let c := v.get s
    if c == 0 then acc
    else
      let pw := (nfPows.getD (rstateIdx s) #[]).getD c []
      compressGroup id id THR_E10 (convolveDist pStep D_CONV D_CONV acc pw)

def convolveLastStateListArr (nfLastPows : Array (Array (List (CovSummary × ℕ))))
    (v : Vec17) : List RState → List (CovSummary × ℕ)
  | [] => [(.cutOnly 0, D_CONV)]
  | s :: rest =>
    let acc := convolveLastStateListArr nfLastPows v rest
    let c := v.get s
    if c == 0 then acc
    else
      let pw := (nfLastPows.getD (rstateIdx s) #[]).getD c []
      compressLastGroup id THR_E10 (convolveLastDist D_CONV D_CONV acc pw)

lemma convolveStateListArr_eq (pStep : Vec17 → Vec17) (states : Array Vec17) (lo hi : ℕ) (v : Vec17)
    (L : List RState) (hL : ∀ s ∈ L, s ≠ .FAR ∧ v.get s ≤ maxSlotInSlice states lo hi s) :
    convolveStateListArr (buildNfPows pStep states lo hi) pStep v L =
      convolveStateListFast pStep v L := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    simp only [convolveStateListArr, convolveStateListFast]
    have ⟨hne, hle⟩ := hL s List.mem_cons_self
    rw [ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
    by_cases hc : v.get s = 0
    · simp [hc]
    · have hb : (v.get s == 0) = false := beq_false_of_ne hc
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpw : ((buildNfPows pStep states lo hi).getD (rstateIdx s) #[]).getD (v.get s) [] =
          convolvePowFast pStep (blockDist1 s) D_PMF (v.get s) := by
        cases s with
        | FAR => exact absurd rfl hne
        | _ => exact (convolvePowFastArr_spec pStep (blockDist1 _) D_PMF _).2 _ hle
      rw [hpw]

lemma convolveLastStateListArr_eq (states : Array Vec17) (lo hi : ℕ) (v : Vec17)
    (L : List RState) (hL : ∀ s ∈ L, s ≠ .FAR ∧ v.get s ≤ maxSlotInSlice states lo hi s) :
    convolveLastStateListArr (buildNfLastPows states lo hi) v L =
      convolveLastStateListFast v L := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    simp only [convolveLastStateListArr, convolveLastStateListFast]
    have ⟨hne, hle⟩ := hL s List.mem_cons_self
    rw [ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
    by_cases hc : v.get s = 0
    · simp [hc]
    · have hb : (v.get s == 0) = false := beq_false_of_ne hc
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpw : ((buildNfLastPows states lo hi).getD (rstateIdx s) #[]).getD (v.get s) [] =
          convolveLastPowFast (lastBlockPMFNat s) D_PMF (v.get s) := by
        cases s with
        | FAR => exact absurd rfl hne
        | _ => exact (convolveLastPowFastArr_spec (lastBlockPMFNat _) D_PMF _).2 _ hle
      rw [hpw]

lemma convolvePowFastArr_toList (pStep : Vec17 → Vec17) (stepDist : List ((Vec17 × CovSummary) × ℕ))
    (D_step maxK : ℕ) :
    (convolvePowFastArr pStep stepDist D_step maxK).toList =
      (List.range (maxK + 1)).map (convolvePowFast pStep stepDist D_step) := by
  have ⟨hsz, hget⟩ := convolvePowFastArr_spec pStep stepDist D_step maxK
  apply List.ext_getElem
  · simp [hsz]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i ≤ maxK := by simp [hsz] at h1; omega
    have hg := hget i hi
    have hlt : i < (convolvePowFastArr pStep stepDist D_step maxK).size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hg
    simpa [Array.getElem_toList] using hg

lemma convolveLastPowFastArr_toList (stepDist : List (CovSummary × ℕ)) (D_step maxK : ℕ) :
    (convolveLastPowFastArr stepDist D_step maxK).toList =
      (List.range (maxK + 1)).map (convolveLastPowFast stepDist D_step) := by
  have ⟨hsz, hget⟩ := convolveLastPowFastArr_spec stepDist D_step maxK
  apply List.ext_getElem
  · simp [hsz]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i ≤ maxK := by simp [hsz] at h1; omega
    have hg := hget i hi
    have hlt : i < (convolveLastPowFastArr stepDist D_step maxK).size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hg
    simpa [Array.getElem_toList] using hg

/-- Check header dimensions of `(S_Y, states, yNat)`. -/
def dpFastHeaderOk (S_Y : ℕ) (states : Array Vec17) (yNat : Array (Array ℕ)) : Bool :=
  let N := states.size
  decide (0 < S_Y) &&
  decide (N ≤ 4 ^ 7) &&
  decide (yNat.size = 7) &&
  (yNat.toList.all fun row => decide (row.size = N))

/-- Single-pass check of ALL 7 layers (`k = 0..6`) for ONE state `v` at index `i`, using
    precomputed `nfPows`/`nfLastPows` and computing `headRow` ONCE across all 6 interior layers! -/
def checkStateAllLayersArrNat (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastPred : Vec17 → Bool) (proj : Vec17 → ℕ)
    (farLastPows : List (List (CovSummary × ℕ × ℕ)))
    (farPows : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (nfLastPows : Array (Array (List (CovSummary × ℕ))))
    (nfPows : Array (Array (List ((Vec17 × CovSummary) × ℕ))))
    (yTries : Array NatLookupTrie) (yNat : Array (Array ℕ))
    (i : ℕ) (v : Vec17) : Bool :=
  let y0Val :=
    if fastPred v then S_Y
    else
      let nf := v.nFAR
      let distNF := (convolveLastStateListArr nfLastPows v nonFarStates).map fun e => (e.1, covMask e.1, e.2)
      let kMax := min nf k_jump
      let headNum := sumLastHeadFastLoop nf farLastPows distNF (kMax + 1) 0 1 0
      let tailNum :=
        if k_jump < nf then
          sumLastTailLoop nf (nf - k_jump) (k_jump + 1) (chooseFastStep nf (k_jump + 1)) 0 *
            (D_CONV * D_COV)
        else 0
      ceilDiv ((headNum + tailNum) * S_Y) (D_CONV ^ 3 * D_COV)
  if !decide (y0Val ≤ (yNat.getD 0 #[]).getD i 0) then false
  else if fastPred v then
    let onD := onDistOfVec v
    (List.range 6).all fun k =>
      let yTrie := yTries.getD k .empty
      let yOfOn : ℕ → ℕ := fun nu => yTrie.get 7 (proj (Vec17.maxOnP q nu))
      decide (ceilDiv (onDistEvalNat yOfOn onD) D_CONV ≤ (yNat.getD (k + 1) #[]).getD i 0)
  else
    let nf := v.nFAR
    let distNF := (convolveStateListArr nfPows pStep v nonFarStates).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    let headRow := buildHeadRowNat nf k_jump proj farPows distNF
    let onNF := onDistOfNonFar v
    (List.range 6).all fun k =>
      let yTrie := yTries.getD k .empty
      let yOfOn : ℕ → ℕ := fun nu => yTrie.get 7 (proj (Vec17.maxOnP q nu))
      let headNum := evalSparseRowNat headRow yTrie
      let tailNum :=
        if k_jump < nf then
          let k0 := k_jump + 1
          let d0 := onDistStepN D_PMF farLeaveOffNat farLeaveOnNat k0 onNF
          tailStepLoop nf farStayNat farLeaveOffNat farLeaveOnNat yOfOn
            (nf - k_jump) k0 (chooseFastStep nf k0) d0 0 * (D_CONV * D_COV)
        else 0
      decide (ceilDiv (headNum + tailNum) (D_CONV ^ 3 * D_COV) ≤ (yNat.getD (k + 1) #[]).getD i 0)

/-- Single-pass check of ALL 7 layers (`k = 0..6`) for ONE state `v` at index `i`. -/
def checkStateAllLayersNat (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastPred : Vec17 → Bool) (proj : Vec17 → ℕ)
    (farLastPows : List (List (CovSummary × ℕ × ℕ)))
    (farPows : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (yTries : Array NatLookupTrie) (yNat : Array (Array ℕ))
    (i : ℕ) (v : Vec17) : Bool :=
  let ok0 := decide (evalLastRowFastNat S_Y k_jump fastPred farLastPows v ≤ (yNat.getD 0 #[]).getD i 0)
  if !ok0 then false
  else if fastPred v then
    let onD := onDistOfVec v
    (List.range 6).all fun k =>
      let yTrie := yTries.getD k .empty
      let yOfOn : ℕ → ℕ := fun nu => yTrie.get 7 (proj (Vec17.maxOnP q nu))
      decide (ceilDiv (onDistEvalNat yOfOn onD) D_CONV ≤ (yNat.getD (k + 1) #[]).getD i 0)
  else
    let nf := v.nFAR
    let distNF := (convolveNonFarFast pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    let headRow := buildHeadRowNat nf k_jump proj farPows distNF
    let onNF := onDistOfNonFar v
    (List.range 6).all fun k =>
      let yTrie := yTries.getD k .empty
      let yOfOn : ℕ → ℕ := fun nu => yTrie.get 7 (proj (Vec17.maxOnP q nu))
      let headNum := evalSparseRowNat headRow yTrie
      let tailNum :=
        if k_jump < nf then
          let k0 := k_jump + 1
          let d0 := onDistStepN D_PMF farLeaveOffNat farLeaveOnNat k0 onNF
          tailStepLoop nf farStayNat farLeaveOffNat farLeaveOnNat yOfOn
            (nf - k_jump) k0 (chooseFastStep nf k0) d0 0 * (D_CONV * D_COV)
        else 0
      decide (ceilDiv (headNum + tailNum) (D_CONV ^ 3 * D_COV) ≤ (yNat.getD (k + 1) #[]).getD i 0)

/-- Sliceable single-pass DP checker for indices `i ∈ [lo, hi)`, precomputing `farPows`,
    `farLastPows`, `nfPows`, and `nfLastPows` ONCE per slice! -/
def dpCheckFastSliceNat (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastPred : Vec17 → Bool) (states : Array Vec17) (proj : Vec17 → ℕ)
    (yNat : Array (Array ℕ)) (lo hi : ℕ) : Bool :=
  let farLastPows := (convolveLastPowFastArr farLastLeavePMFNat D_PMF (min q k_jump)).toList.map
    fun l => l.map fun e => (e.1, covMask e.1, e.2)
  let farPows := (convolvePowFastArr pStep (leaveDist1 .FAR) D_PMF (min q k_jump)).toList.map
    fun l => l.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
  let nfLastPows := buildNfLastPows states lo hi
  let nfPows := buildNfPows pStep states lo hi
  let yTries : Array NatLookupTrie := ((List.range 6).map fun k =>
    NatLookupTrie.ofList 7 (yNat.getD k #[]).toList).toArray
  (List.range (hi - lo)).all fun d =>
    let i := lo + d
    checkStateAllLayersArrNat S_Y q k_jump pStep fastPred proj farLastPows farPows nfLastPows nfPows
      yTries yNat i (states.getD i Vec17.zero)

theorem checkStateAllLayersNat_spec (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastPred : Vec17 → Bool) (proj : Vec17 → ℕ) (hproj_lt4 : ∀ v, proj v < 4 ^ 7)
    (yNat : Array (Array ℕ)) (i : ℕ) (v : Vec17) :
    let farLastPows := (List.range (min q k_jump + 1)).map fun k =>
      (convolveLastPowFast farLastLeavePMFNat D_PMF k).map fun e => (e.1, covMask e.1, e.2)
    let farPows := (List.range (min q k_jump + 1)).map fun k =>
      (convolvePowFast pStep (leaveDist1 .FAR) D_PMF k).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    let yTries : Array NatLookupTrie := ((List.range 6).map fun k =>
      NatLookupTrie.ofList 7 (yNat.getD k #[]).toList).toArray
    checkStateAllLayersNat S_Y q k_jump pStep fastPred proj farLastPows farPows yTries yNat i v = true →
    evalLastRowFastNat S_Y k_jump fastPred farLastPows v ≤ (yNat.getD 0 #[]).getD i 0 ∧
    ∀ k < 6, evalStepRowFastNat q k_jump pStep fastPred proj
      (NatLookupTrie.ofList 7 (yNat.getD k #[]).toList) farPows v ≤ (yNat.getD (k + 1) #[]).getD i 0 := by
  intro farLastPows farPows yTries hok
  unfold checkStateAllLayersNat at hok
  dsimp only at hok
  have hok0 : evalLastRowFastNat S_Y k_jump fastPred farLastPows v ≤ (yNat.getD 0 #[]).getD i 0 := by
    by_cases h0 : evalLastRowFastNat S_Y k_jump fastPred farLastPows v ≤ (yNat.getD 0 #[]).getD i 0
    · exact h0
    · rw [decide_eq_false h0] at hok; simp at hok
  refine ⟨hok0, fun k hk => ?_⟩
  have h0t : (decide (evalLastRowFastNat S_Y k_jump fastPred farLastPows v ≤ (yNat.getD 0 #[]).getD i 0)) = true :=
    decide_eq_true hok0
  rw [h0t] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hyT : yTries.getD k .empty = NatLookupTrie.ofList 7 (yNat.getD k #[]).toList := by
    have hlt : k < yTries.size := by simp [yTries, hk]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simp [yTries]
  unfold evalStepRowFastNat
  by_cases hfast : fastPred v = true
  · rw [if_pos hfast] at hok ⊢
    rw [List.all_eq_true] at hok
    have hk_ok := hok k (List.mem_range.mpr hk)
    rw [hyT, decide_eq_true_eq] at hk_ok
    exact hk_ok
  · rw [if_neg hfast] at hok ⊢
    rw [List.all_eq_true] at hok
    have hk_ok := hok k (List.mem_range.mpr hk)
    rw [hyT, decide_eq_true_eq] at hk_ok
    have hraw : farPows = ((List.range (min q k_jump + 1)).map (convolvePowFast pStep (leaveDist1 .FAR) D_PMF)).map
        (fun fp => fp.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)) := by
      simp [farPows, List.map_map, Function.comp_def]
    have hsp : evalSparseRowNat (buildHeadRowNat v.nFAR k_jump proj farPows
        ((convolveNonFarFast pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)))
        (NatLookupTrie.ofList 7 (yNat.getD k #[]).toList) =
        sumStepHeadLoop v.nFAR proj (NatLookupTrie.ofList 7 (yNat.getD k #[]).toList) farPows
          ((convolveNonFarFast pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
          (min v.nFAR k_jump + 1) 0 1 0 := by
      have hq := buildHeadRowNat_eval_eq v.nFAR k_jump proj hproj_lt4
        ((List.range (min q k_jump + 1)).map (convolvePowFast pStep (leaveDist1 .FAR) D_PMF))
        (convolveNonFarFast pStep v) (NatLookupTrie.ofList 7 (yNat.getD k #[]).toList)
      dsimp only at hq
      rw [← hraw] at hq
      exact_mod_cast hq
    rwa [hsp] at hk_ok

/-- Universal Soundness Theorem for Sliceable Single-Pass Fast DP! -/
theorem ringMultiVal_le_of_dpCheckFastSlices
    (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17) (fastPred : Vec17 → Bool)
    (states : Array Vec17) (proj : Vec17 → ℕ) (yNat : Array (Array ℕ))
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec)
    (hstates_sum : ∀ i : Fin states.size, (states[i]).sum = q)
    (hproj_lt : ∀ v : Vec17, v.sum = q → proj v < states.size)
    (hproj_all_lt : ∀ v : Vec17, proj v < 4 ^ 7)
    (hproj_le : ∀ (v : Vec17) (hv : v.sum = q),
      VecLe v.toStateVec (states[proj v]'(hproj_lt v hv)).toStateVec)
    (hhdr : dpFastHeaderOk S_Y states yNat = true)
    (hslices : ∀ i < states.size, ∃ lo hi, lo ≤ i ∧ i < hi ∧
      dpCheckFastSliceNat S_Y q k_jump pStep fastPred states proj yNat lo hi = true) :
    ∀ (k : Fin 7) (sts : Fin q → RState),
      ringMultiVal k.val sts ≤
        ((yNat.getD k.val #[]).getD (proj (Vec17.ofStateVec (countVec sts))) 0 : ℚ) / (S_Y : ℚ) := by
  unfold dpFastHeaderOk at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hhdr
  obtain ⟨⟨⟨hSY, hNle⟩, hySize⟩, hrowSizes⟩ := hhdr
  have hrow_sz : ∀ k < 7, (yNat.getD k #[]).size = states.size := by
    intro k hk
    have hlt : k < yNat.size := hySize ▸ hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    exact hrowSizes (yNat[k]'hlt) (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
  have hpoint : ∀ i (hi : i < states.size),
      evalLastRowFastNat S_Y k_jump fastPred
        ((List.range (min q k_jump + 1)).map fun j =>
          (convolveLastPowFast farLastLeavePMFNat D_PMF j).map fun e => (e.1, covMask e.1, e.2))
        (states[i]'hi) ≤ (yNat.getD 0 #[]).getD i 0 ∧
      ∀ k < 6, evalStepRowFastNat q k_jump pStep fastPred proj
        (NatLookupTrie.ofList 7 (yNat.getD k #[]).toList)
        ((List.range (min q k_jump + 1)).map fun j =>
          (convolvePowFast pStep (leaveDist1 .FAR) D_PMF j).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
        (states[i]'hi) ≤ (yNat.getD (k + 1) #[]).getD i 0 := by
    intro i hi
    obtain ⟨lo, hiB, hlo, hhi, hsl⟩ := hslices i hi
    unfold dpCheckFastSliceNat at hsl
    rw [List.all_eq_true] at hsl
    have hd := hsl (i - lo) (List.mem_range.mpr (by omega))
    have hiEq : lo + (i - lo) = i := by omega
    rw [hiEq] at hd
    have hgetS : states.getD i Vec17.zero = states[i]'hi := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    dsimp only at hd
    have hfpL : (convolveLastPowFastArr farLastLeavePMFNat D_PMF (min q k_jump)).toList.map
        (fun l => l.map fun e => (e.1, covMask e.1, e.2)) =
        (List.range (min q k_jump + 1)).map fun j =>
          (convolveLastPowFast farLastLeavePMFNat D_PMF j).map fun e => (e.1, covMask e.1, e.2) := by
      rw [convolveLastPowFastArr_toList, List.map_map]; rfl
    have hfpR : (convolvePowFastArr pStep (leaveDist1 .FAR) D_PMF (min q k_jump)).toList.map
        (fun l => l.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)) =
        (List.range (min q k_jump + 1)).map fun j =>
          (convolvePowFast pStep (leaveDist1 .FAR) D_PMF j).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2) := by
      rw [convolvePowFastArr_toList, List.map_map]; rfl
    have hnf_cond : ∀ s ∈ nonFarStates, s ≠ .FAR ∧ (states[i]'hi).get s ≤ maxSlotInSlice states lo hiB s :=
      fun s hs => ⟨(mem_nonFarStates_iff s).mp hs, by rw [← hgetS]; exact le_maxSlotInSlice states lo hiB i hlo hhi s⟩
    have hArrEq : checkStateAllLayersArrNat S_Y q k_jump pStep fastPred proj
        ((convolveLastPowFastArr farLastLeavePMFNat D_PMF (min q k_jump)).toList.map fun l => l.map fun e => (e.1, covMask e.1, e.2))
        ((convolvePowFastArr pStep (leaveDist1 .FAR) D_PMF (min q k_jump)).toList.map fun l => l.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
        (buildNfLastPows states lo hiB) (buildNfPows pStep states lo hiB)
        ((List.range 6).map fun k => NatLookupTrie.ofList 7 (yNat.getD k #[]).toList).toArray yNat i
        (states[i]'hi) =
        checkStateAllLayersNat S_Y q k_jump pStep fastPred proj
        ((List.range (min q k_jump + 1)).map fun j => (convolveLastPowFast farLastLeavePMFNat D_PMF j).map fun e => (e.1, covMask e.1, e.2))
        ((List.range (min q k_jump + 1)).map fun j => (convolvePowFast pStep (leaveDist1 .FAR) D_PMF j).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
        ((List.range 6).map fun k => NatLookupTrie.ofList 7 (yNat.getD k #[]).toList).toArray yNat i
        (states[i]'hi) := by
      rw [hfpL, hfpR]
      unfold checkStateAllLayersArrNat checkStateAllLayersNat evalLastRowFastNat convolveLastNonFarFast convolveNonFarFast
      rw [convolveLastStateListArr_eq states lo hiB (states[i]'hi) nonFarStates hnf_cond,
          convolveStateListArr_eq pStep states lo hiB (states[i]'hi) nonFarStates hnf_cond]
    rw [hgetS, hArrEq] at hd
    exact checkStateAllLayersNat_spec S_Y q k_jump pStep fastPred proj hproj_all_lt yNat i (states[i]'hi) hd
  suffices hmain : ∀ k : ℕ, (hk : k < 7) → ∀ sts : Fin q → RState,
      ringMultiVal k sts ≤
        ((yNat.getD k #[]).getD (proj (Vec17.ofStateVec (countVec sts))) 0 : ℚ) / (S_Y : ℚ) by
    intro k sts; exact hmain k.val k.isLt sts
  intro k; induction k with
  | zero =>
    intro _ sts
    set v := Vec17.ofStateVec (countVec sts)
    have hv_sum : v.sum = q := by rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
    have hidx_lt : proj v < states.size := hproj_lt v hv_sum
    set w := states[proj v]'hidx_lt
    have hw_sum : w.sum = q := hstates_sum ⟨proj v, hidx_lt⟩
    have hle_w : VecLe (countVec sts) w.toStateVec := by
      have := hproj_le v hv_sum; rwa [Vec17.toStateVec_ofStateVec] at this
    let stsW : Fin q → RState := fun i => Vec17.rep w (i.cast hw_sum.symm)
    have hcntW : countVec stsW = w.toStateVec := by
      have h1 := Vec17.countVec_rep w; refine Eq.trans ?_ h1; funext s; unfold countVec stsW
      refine Finset.card_bij (fun i _ => i.cast hw_sum.symm) (fun i hi => ?_)
        (fun _ _ _ _ h => Fin.cast_injective hw_sum.symm h) (fun j hj => ?_)
      · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hj
        exact ⟨j.cast hw_sum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, by ext; rfl⟩
    refine (ringMultiVal_le_of_vecLe 0 (by rw [hcntW]; exact hle_w)).trans
      ((evalLastRowFastNat_sound S_Y q k_jump hSY fastPred stsW w hcntW).trans ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hpoint (proj v) hidx_lt).1) (Nat.cast_nonneg _)
  | succ k ih =>
    intro hk sts
    have hk6 : k < 6 := by omega
    have hk7 : k < 7 := by omega
    set v := Vec17.ofStateVec (countVec sts)
    have hv_sum : v.sum = q := by rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
    have hidx_lt : proj v < states.size := hproj_lt v hv_sum
    set w := states[proj v]'hidx_lt
    have hw_sum : w.sum = q := hstates_sum ⟨proj v, hidx_lt⟩
    have hle_w : VecLe (countVec sts) w.toStateVec := by
      have := hproj_le v hv_sum; rwa [Vec17.toStateVec_ofStateVec] at this
    let stsW : Fin q → RState := fun i => Vec17.rep w (i.cast hw_sum.symm)
    have hcntW : countVec stsW = w.toStateVec := by
      have h1 := Vec17.countVec_rep w; refine Eq.trans ?_ h1; funext s; unfold countVec stsW
      refine Finset.card_bij (fun i _ => i.cast hw_sum.symm) (fun i hi => ?_)
        (fun _ _ _ _ h => Fin.cast_injective hw_sum.symm h) (fun j hj => ?_)
      · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hj
        exact ⟨j.cast hw_sum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, by ext; rfl⟩
    let yPrevTrie := NatLookupTrie.ofList 7 (yNat.getD k #[]).toList
    have hyPrev : ∀ sts' : Fin q → RState,
        ringMultiVal k sts' ≤ (yPrevTrie.get 7 (proj (Vec17.ofStateVec (countVec sts'))) : ℚ) / (S_Y : ℚ) := by
      intro sts'
      have hs' : (Vec17.ofStateVec (countVec sts')).sum = q := by
        rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
      have hlt' : proj (Vec17.ofStateVec (countVec sts')) < (yNat.getD k #[]).toList.length := by
        simp only [Array.length_toList, hrow_sz k hk7]; exact hproj_lt _ hs'
      have hlen' : (yNat.getD k #[]).toList.length ≤ 4 ^ 7 := by
        simp only [Array.length_toList, hrow_sz k hk7]; exact hNle
      rw [NatLookupTrie.get_ofList 7 _ hlen' _ hlt']
      have hget : (yNat.getD k #[]).toList.getD (proj (Vec17.ofStateVec (countVec sts'))) 0 =
          (yNat.getD k #[]).getD (proj (Vec17.ofStateVec (countVec sts'))) 0 := by
        have hltA : proj (Vec17.ofStateVec (countVec sts')) < (yNat.getD k #[]).size := by simpa using hlt'
        generalize yNat.getD k #[] = arr at hlt' hltA ⊢
        rw [List.getD_eq_getElem _ _ hlt', Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltA, Option.getD_some]; rfl
      rw [hget]; exact ih hk7 sts'
    refine (ringMultiVal_le_of_vecLe (k + 1) (by rw [hcntW]; exact hle_w)).trans
      ((evalStepRowFastNat_sound S_Y q k_jump k hSY pStep fastPred hpStep_sum hpStep_le
        proj yPrevTrie hyPrev stsW w hcntW).trans ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hpoint (proj v) hidx_lt).2 k hk6) (Nat.cast_nonneg _)

/-- Total-bounded `tierProj` wrapper (`< 4^7` even on out-of-sum `v` via `min`). -/
def tierProjBound (states : Array Vec17) (lut : StateLUT) (v : Vec17) : ℕ :=
  let idx := tierProj states lut v
  if idx < states.size then idx else 0

theorem tierProjBound_eq {q : ℕ} {states : Array Vec17} (lut : StateLUT)
    (hhdr : checkStatesHeader q states = true) (v : Vec17) (hv : v.sum = q) :
    tierProjBound states lut v = tierProj states lut v := by
  unfold tierProjBound; rw [if_pos (tierProj_lt lut hhdr v hv)]

theorem tierProjBound_lt4 {states : Array Vec17} (lut : StateLUT)
    (hsz : states.size ≤ 4 ^ 7) (v : Vec17) :
    tierProjBound states lut v < 4 ^ 7 := by
  unfold tierProjBound; dsimp only; split_ifs with h <;> omega

/-- Self-contained Tier-LUT sliceable DP checker (binds `lut := StateLUT.ofArray states` ONCE!). -/
def dpCheckTierSliceNat (S_Y q k_jump : ℕ) (fastPred : Vec17 → Bool)
    (states : Array Vec17) (yNat : Array (Array ℕ)) (lo hi : ℕ) : Bool :=
  let lut := StateLUT.ofArray states
  dpCheckFastSliceNat S_Y q k_jump (tierPStep lut) fastPred states (tierProjBound states lut) yNat lo hi

/-- One-shot sliceable certification wrapper: proves `seamDirectExact q ≤ dirCapNat / S_Y`
    from `checkStatesHeader`, `dpFastHeaderOk`, per-slice `dpCheckFastSliceNat`, and `seamCheckNat`! -/
theorem seamDirectExact_le_of_tierFastSlices
    (S_Y q k_jump : ℕ) (fastPred : Vec17 → Bool)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (states : Array Vec17) (yNat : Array (Array ℕ)) (dirCapNat : ℕ)
    (hhdr : checkStatesHeader q states = true)
    (hdpHdr : dpFastHeaderOk S_Y states yNat = true)
    (hslices : ∀ i < states.size, ∃ lo hi, lo ≤ i ∧ i < hi ∧
      dpCheckFastSliceNat S_Y q k_jump (tierPStep (StateLUT.ofArray states)) fastPred
        states (tierProjBound states (StateLUT.ofArray states)) yNat lo hi = true)
    (hseam : seamCheckNat S_Y q k_jump (tierPStep (StateLUT.ofArray states)) fastSeamPred
      (tierProjBound states (StateLUT.ofArray states)) (yNat.getD 6 #[]) dirCapNat = true) :
    seamDirectExact q ≤ (dirCapNat : ℚ) / (S_Y : ℚ) := by
  let lut := StateLUT.ofArray states
  have hNle : states.size ≤ 4 ^ 7 := by
    unfold dpFastHeaderOk at hdpHdr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdpHdr
    exact hdpHdr.1.1.2
  have hproj_lt : ∀ v : Vec17, v.sum = q → tierProjBound states lut v < states.size := fun v hv => by
    rw [tierProjBound_eq lut hhdr v hv]; exact tierProj_lt lut hhdr v hv
  have hproj_le : ∀ (v : Vec17) (hv : v.sum = q),
      VecLe v.toStateVec (states[tierProjBound states lut v]'(hproj_lt v hv)).toStateVec := fun v hv => by
    have heq : tierProjBound states lut v = tierProj states lut v := tierProjBound_eq lut hhdr v hv
    have hget : states[tierProjBound states lut v]'(hproj_lt v hv) =
        states[tierProj states lut v]'(tierProj_lt lut hhdr v hv) := by simp only [heq]
    rw [hget]; exact tierProj_le lut hhdr v hv
  have hdp_all := ringMultiVal_le_of_dpCheckFastSlices S_Y q k_jump
    (tierPStep lut) fastPred states (tierProjBound states lut) yNat
    (tierPStep_sum lut) (tierPStep_le lut) (checkStatesHeader_sum hhdr)
    hproj_lt (tierProjBound_lt4 lut hNle) hproj_le hdpHdr hslices
  have hy6_sz : (yNat.getD 6 #[]).size = states.size := by
    unfold dpFastHeaderOk at hdpHdr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdpHdr
    have hy7 : 6 < yNat.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hy7, Option.getD_some]
    exact hdpHdr.2 (yNat[6]'hy7) (Array.mem_toList_iff.mpr (Array.getElem_mem hy7))
  exact seamDirectExact_le_of_seamCheckNat S_Y q k_jump (tierPStep lut) fastSeamPred
    (tierProjBound states lut) (yNat.getD 6 #[]) dirCapNat
    (tierPStep_sum lut) (tierPStep_le lut)
    (fun v hv => by rw [hy6_sz]; exact hproj_lt v hv)
    (hdp_all ⟨6, by decide⟩) hseam

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
