import ShrincsGolfCandidate.Match.Tapered.CodeWMeanTablesFast2

/-!
# Fast Compressed Direct Seam Checker (`CodeWMeanSeamFast`)

Replaces the uncompressed `convolvePow` tables (`seamGOn`, `seamGCa`, `seamGCb`, `seamGOtT`) and
slow `covEvalNat` inside `CodeWMeanTables.seamCheckNat` with:
1. Linear-pass `convolvePowFastArr` + `compressGroup id id THR_E10` (`jumpHeadDistFast`, `seamG*Fast`),
2. Linear-pass `convolveLastPowArr` (`seamCbPowsFast`, `seamSbPowsFast`, exact equality with `seamCbPows`/`seamSbPows`),
3. `covEvalFastNat` (+ `.cutOnly × .cutOnly => D_COV` shortcut) inside `evalJ0FastNat`, `evalJ1FastNat`, `evalB2HeadListFast`,
4. `seamCheckTierFastNat` (binds `lut := StateLUT.ofArray states` ONCE!) and one-shot
   `seamDirectExact_le_of_tierFastSlicesFast` combining `dpCheckTierSliceNat` + `seamCheckTierFastNat`!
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

/-! ### 1. Linear-Pass `convolveLastPowArr` & Fast `evalJ0FastNat` / `evalJ1FastNat` -/

def convolveLastPowArr (stepDist : List (CovSummary × ℕ)) (D_step maxK : ℕ) :
    Array (List (CovSummary × ℕ)) :=
  (List.range maxK).foldl (fun acc n =>
    acc.push (convolveLastDist D_CONV D_step (acc.getD n []) stepDist))
    #[ [(.cutOnly 0, D_CONV)] ]

theorem convolveLastPowArr_spec (stepDist : List (CovSummary × ℕ)) (D_step : ℕ) : ∀ maxK : ℕ,
    (convolveLastPowArr stepDist D_step maxK).size = maxK + 1 ∧
    ∀ k ≤ maxK, (convolveLastPowArr stepDist D_step maxK).getD k [] =
      convolveLastPow stepDist D_step k
  | 0 => ⟨rfl, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl⟩
  | m + 1 => by
    have ⟨hsz, hget⟩ := convolveLastPowArr_spec stepDist D_step m
    set v := convolveLastDist D_CONV D_step ((convolveLastPowArr stepDist D_step m).getD m []) stepDist
    have hstep : convolveLastPowArr stepDist D_step (m + 1) =
        (convolveLastPowArr stepDist D_step m).push v := by
      unfold convolveLastPowArr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    rw [hstep]
    refine ⟨by simp [hsz], fun k hk => ?_⟩
    by_cases hkm : k ≤ m
    · have hlt : k < (convolveLastPowArr stepDist D_step m).size := by omega
      have hlt2 : k < ((convolveLastPowArr stepDist D_step m).push v).size := by simp [hsz]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some,
          Array.getElem_push_lt hlt]
      have hg := hget k hkm
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hg
      exact hg
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hlt2 : m + 1 < ((convolveLastPowArr stepDist D_step m).push v).size := by simp [hsz]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some]
      have hpush : ((convolveLastPowArr stepDist D_step m).push v)[m + 1]'hlt2 = v := by
        have hidx : m + 1 = (convolveLastPowArr stepDist D_step m).size := hsz.symm
        simp only [hidx, Array.getElem_push_eq]
      rw [hpush]; dsimp only [v]; rw [hget m (le_refl m)]; rfl

lemma convolveLastPowArr_toList (stepDist : List (CovSummary × ℕ)) (D_step maxK : ℕ) :
    (convolveLastPowArr stepDist D_step maxK).toList =
      (List.range (maxK + 1)).map (convolveLastPow stepDist D_step) := by
  have ⟨hsz, hget⟩ := convolveLastPowArr_spec stepDist D_step maxK
  apply List.ext_getElem
  · simp [hsz]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i ≤ maxK := by simp [hsz] at h1; omega
    have hg := hget i hi
    have hlt : i < (convolveLastPowArr stepDist D_step maxK).size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hg
    simpa [Array.getElem_toList] using hg

def seamCbPowsFast (q : ℕ) : List (List (CovSummary × ℕ × ℕ)) :=
  (convolveLastPowArr cbStepDist 7 q).toList.map fun l => l.map fun e => (e.1, covMask e.1, e.2)

def seamSbPowsFast (q : ℕ) : List (List (CovSummary × ℕ × ℕ)) :=
  (convolveLastPowArr sbStepDist 15 q).toList.map fun l => l.map fun e => (e.1, covMask e.1, e.2)

lemma seamCbPowsFast_eq (q : ℕ) : seamCbPowsFast q = seamCbPows q := by
  unfold seamCbPowsFast seamCbPows
  rw [convolveLastPowArr_toList, List.map_map]; rfl

lemma seamSbPowsFast_eq (q : ℕ) : seamSbPowsFast q = seamSbPows q := by
  unfold seamSbPowsFast seamSbPows
  rw [convolveLastPowArr_toList, List.map_map]; rfl

def evalJ0FastNat (cbPows : List (List (CovSummary × ℕ × ℕ))) (ca cb w k : ℕ) : ℕ :=
  if w == 0 && k == 0 then 0
  else
    let base := base0Cov ca w k
    let m0 := covMask base
    let raw := (cbPows.getD cb []).foldl (fun acc e =>
      if or5Fast m0 e.2.1 == 31 then acc + e.2.2 * covEvalFastNat (covMerge base e.1) else acc) 0
    ceilDiv raw D_COV

def evalJ1FastNat (sbPows : List (List (CovSummary × ℕ × ℕ))) (sa sb o : ℕ) : ℕ :=
  if sb == 0 && o == 0 then 0
  else
    let base := base1Cov sa o
    let m1 := covMask base
    let raw := (sbPows.getD sb []).foldl (fun acc e =>
      if or5Fast m1 e.2.1 == 31 then acc + e.2.2 * covEvalFastNat (covMerge base e.1) else acc) 0
    ceilDiv raw D_COV

lemma evalJ0FastNat_eq (cbPows : List (List (CovSummary × ℕ × ℕ))) (ca cb w k : ℕ) :
    evalJ0FastNat cbPows ca cb w k = evalJ0Nat cbPows ca cb w k := by
  unfold evalJ0FastNat evalJ0Nat; simp only [covEvalFastNat_eq]

lemma evalJ1FastNat_eq (sbPows : List (List (CovSummary × ℕ × ℕ))) (sa sb o : ℕ) :
    evalJ1FastNat sbPows sa sb o = evalJ1Nat sbPows sa sb o := by
  unfold evalJ1FastNat evalJ1Nat; simp only [covEvalFastNat_eq]

/-! ### 2. Compressed `jumpHeadDistFast` & `evalB2HeadListFast` -/

theorem jumpHeadDist_sound_fast (s : RState) (q k_jump c : ℕ) (hc : c ≤ q)
    (pStep : Vec17 → Vec17)
    (hp_sum : ∀ v, (pStep v).sum = v.sum)
    (hp_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec) :
    let lvPows := (List.range (min q k_jump + 1)).map (convolvePowFast pStep (leaveDist1 s) D_PMF)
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
    have hpow := groupDom_powFast hDP (stateLeaveProb_nonneg s) (groupDom_leave1 s) pStep hp_sum hp_le kl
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
        rw [hcomp]; refine congrArg (· * F xs) ?_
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
      refine Finset.sum_congr rfl fun σ _ => by congr 1; funext i; simp [eT, Function.comp_apply]
    have hFsym_nn : ∀ xs, 0 ≤ F_sym xs := fun xs =>
      div_nonneg (Finset.sum_nonneg fun _ _ => hFnn _) (Nat.cast_nonneg _)
    have hFsym_le : ∀ xs (cs : CovSummary),
        CovSound cs
          (fun u => decide (∃ d : Fin c, bitAt (xs d).2.1.val u = true))
          (fun u => Finset.univ.filter fun d : Fin c => bitAt (xs d).2.2.val u = true) →
        F_sym xs ≤ W (subCountVec xs) cs := by
      intro xs cs hcs; unfold F_sym; rw [div_le_iff₀ (Nat.cast_pos.mpr hcardP)]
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
          refine ⟨Finset.mem_univ _, ?_⟩; by_contra hnot; exact hd.2 (by simp [hnot])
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
      have hmul := map_mul_const_sum (convolvePowFast pStep (leaveDist1 s) D_PMF kl)
        (Nat.choose c kl * powScale D_PMF (stayProbNat s) (c - kl))
        (fun x : Vec17 × CovSummary => (pStep (x.1.addSlot (stayRState s) (c - kl)), x.2))
        (fun x : Vec17 × CovSummary => W x.1.toStateVec x.2)
      dsimp only at hmul; rw [hmul]
      have hpow := groupDom_powFast hDP (stateLeaveProb_nonneg s) (groupDom_leave1 s) pStep hp_sum hp_le kl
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
            simp only [← Fintype.card_subtype]; rw [Fintype.card_congr heq, Fintype.card_sum]; congr 1
            by_cases hr : r = stayRState s
            · subst hr; rw [if_pos rfl, Fintype.card_subtype]
              have hbij : (Finset.univ.filter fun d : Fin c => ¬ d.val < kl ∧ stayRState s = stayRState s).card =
                  (Finset.univ : Finset (Fin (c - kl))).card :=
                Finset.card_bij (fun d hd => ⟨d.val - kl, by have := (Finset.mem_filter.mp hd).2.1; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a ha b hb h => Fin.ext (by
                    have h1 := (Finset.mem_filter.mp ha).2.1; have h2 := (Finset.mem_filter.mp hb).2.1
                    have := congrArg (fun x : Fin (c - kl) => x.val) h; dsimp at this; omega))
                  (fun i _ => ⟨⟨kl + i.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, rfl⟩, Fin.ext (by dsimp; omega)⟩)
              rw [hbij, Finset.card_fin]
            · have hne : stayRState s ≠ r := Ne.symm hr
              rw [if_neg hr, Fintype.card_subtype]; simp [hne]
          rw [← hcnt]; refine hFsym_le pad cs ?_
          let emb : Fin kl ↪ Fin c :=
            ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun x : Fin c => x.val) h)⟩
          have hembV : ∀ j : Fin kl, (emb j).val = j.val := fun _ => rfl
          have h1 := covSound_of_fin (covSound_embed_to_fin emb hcs)
          refine covSound_eq ?_ ?_ h1
          · funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨j, hj⟩; exact ⟨emb j, by simpa [pad, hembV, j.isLt] using hj⟩
            · rintro ⟨d, hd⟩; by_cases h : d.val < kl
              · exact ⟨⟨d.val, h⟩, by simpa [pad, h] using hd⟩
              · simp [pad, h, stayOutOf, zeroMask5, bitAt] at hd
          · funext u; ext d; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩; simpa [pad, hembV, j.isLt] using hj
            · intro hd; by_cases h : d.val < kl
              · exact ⟨⟨d.val, h⟩, by simpa [pad, h] using hd, rfl⟩
              · simp [pad, h, stayOutOf, zeroMask5, bitAt] at hd)
      have hp_step_le :
          ((convolvePowFast pStep (leaveDist1 s) D_PMF kl).map fun e =>
            (e.2 : ℚ) * W (vecAdd e.1.1.toStateVec (vecSingle (stayRState s) (c - kl))) e.1.2).sum ≤
          ((convolvePowFast pStep (leaveDist1 s) D_PMF kl).map fun e =>
            (e.2 : ℚ) * W (pStep (e.1.1.addSlot (stayRState s) (c - kl))).toStateVec e.1.2).sum := by
        generalize convolvePowFast pStep (leaveDist1 s) D_PMF kl = L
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
      rw [mul_assoc]; refine hm2.trans_eq ?_; simp only [Nat.cast_mul]; ring
    refine hsum_le.trans ?_
    rw [← (bucketAggNat_sum_and_mem 5 hashVecCov
      (fun x : Vec17 × CovSummary => x.1.sum = c) _ hrawP (fun x => W x.1.toStateVec x.2)).2]
    unfold jumpHeadDist; dsimp only
    generalize bucketAggNat 5 hashVecCov _ = agg
    have hceil := list_sum_div_le_ceilDiv agg (D_CONV * D_CONV) D_CONV hDC2 hDC
      (fun x => W x.1.toStateVec x.2) (fun x => hWnn _ _)
    refine hceil.trans_eq ?_
    congr 1; rw [List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    have hcm := ceilDiv_mul_right e.2 D_CONV D_CONV hDC hDC
    simp only [Function.comp_apply, hcm]

def seamGOnFast (q : ℕ) (pStep : Vec17 → Vec17) : List (List ((Vec17 × CovSummary) × ℕ)) :=
  (convolvePowFastArr pStep (blockDist1 .ON_0) D_PMF (min q 4)).toList

def seamGCaFast (q k_jump : ℕ) (pStep : Vec17 → Vec17) : List (List ((Vec17 × CovSummary) × ℕ)) :=
  let lvCa := (convolvePowFastArr pStep (leaveDist1 .W1_a) D_PMF (min q k_jump)).toList
  (List.range (q + 1)).map fun c => compressGroup id id THR_E10 (jumpHeadDist pStep .W1_a k_jump lvCa c)

def seamGCbFast (q k_jump : ℕ) (pStep : Vec17 → Vec17) : List (List ((Vec17 × CovSummary) × ℕ)) :=
  let lvCb := (convolvePowFastArr pStep (leaveDist1 .W1_b) D_PMF (min q k_jump)).toList
  (List.range (q + 1)).map fun c => compressGroup id id THR_E10 (jumpHeadDist pStep .W1_b k_jump lvCb c)

def seamGOtTFast (q k_jump : ℕ) (pStep : Vec17 → Vec17) : List (List (Vec17 × CovSummary × ℕ × ℕ)) :=
  let lvOt := (convolvePowFastArr pStep (leaveDist1 .W2) D_PMF (min q k_jump)).toList
  (List.range (q + 1)).map fun c =>
    (compressGroup id id THR_E10 (jumpHeadDist pStep .W2 k_jump lvOt c)).map fun e =>
      (e.1.1, e.1.2, covMask e.1.2, e.2)

def evalB2HeadListFast (pStep : Vec17 → Vec17)
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtTagged : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (o ca cb ot : ℕ) : List (Vec17 × ℕ) :=
  let d0 := compressGroup id id THR_E10 (convolveDist pStep D_CONV D_CONV (gOn.getD o unitDist) (gCa.getD ca unitDist))
  let d1 := compressGroup id id THR_E10 (convolveDist pStep D_CONV D_CONV d0 (gCb.getD cb unitDist))
  let d1T := d1.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
  let otT := gOtTagged.getD ot []
  let raw := d1T.flatMap fun e1 =>
    otT.filterMap fun e2 =>
      if or5Fast e1.2.2.1 e2.2.2.1 == 31 then
        let c := match e1.2.1, e2.2.1 with
          | .cutOnly _, .cutOnly _ => D_COV
          | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)
        if c == 0 then none
        else some (pStep (e1.1.add e2.1), e1.2.2.2 * e2.2.2.2 * c)
      else none
  let agg := bucketAggNat 5 hashVec17 raw
  agg.map fun e => (e.1, ceilDiv e.2 (D_CONV * D_COV))

def evalSeamInnerListFast (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (ca cb o rem : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (rem + 1)).foldl (fun l1 w =>
    let r4 := rem - w
    let cW := chooseFastStep rem w * (32 ^ w)
    (List.range (r4 + 1)).foldl (fun l2 sa =>
      let sb := r4 - sa
      let j0 := evalJ0FastNat cbPows ca cb w (sa + sb + o)
      if j0 == 0 then l2
      else
        let j1 := evalJ1FastNat sbPows sa sb o
        if j1 == 0 then l2
        else
          let wIn := cW * chooseFastStep r4 sa * (16 ^ sa) * (15 ^ sb) * j0 * j1
          (sa, sb, w, wIn) :: l2) l1) []

lemma evalSeamInnerListFast_eq (cbPows sbPows : List (List (CovSummary × ℕ × ℕ))) (ca cb o rem : ℕ) :
    evalSeamInnerListFast cbPows sbPows ca cb o rem = evalSeamInnerList cbPows sbPows ca cb o rem := by
  unfold evalSeamInnerListFast evalSeamInnerList
  simp only [evalJ0FastNat_eq, evalJ1FastNat_eq]

def evalSeamInnerFnFast (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtT : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (yOfOn : ℕ → ℕ) (ot ca cb o : ℕ) : ℕ :=
  let rem := q - ot - ca - cb - o
  let innerList := evalSeamInnerListFast cbPows sbPows ca cb o rem
  let wOut := chooseFastStep q ot * (1024 ^ ot) * chooseFastStep (q - ot) ca * (512 ^ ca) *
      chooseFastStep (q - ot - ca) cb * (448 ^ cb) * chooseFastStep (q - ot - ca - cb) o
  if innerList.isEmpty then 0
  else if 4 < o || fastSeamPred o ca cb ot then
    wOut * (innerList.foldl (fun s e => s + e.2.2.2) 0) * evalB2FastNat o ca cb ot yOfOn
  else
    let b2Head := evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot
    let b2Tail := evalB2TailNat k_jump o ca cb ot yOfOn
    wOut * (innerList.foldl (fun s e =>
      s + e.2.2.2 * evalB2WithDet proj y6Trie b2Head b2Tail e.1 e.2.1 e.2.2.1) 0)

def evalSeamBodyFast (q k_jump : ℕ) (pStep : Vec17 → Vec17)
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
          acc3 + evalSeamInnerFnFast q k_jump pStep fastSeamPred proj y6Trie
            cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o) acc2) acc1) acc0) 0

def evalSeamNumFastNat (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie) : ℕ :=
  let cbPows := seamCbPowsFast q
  let sbPows := seamSbPowsFast q
  let gOn := seamGOnFast q pStep
  let gCa := seamGCaFast q k_jump pStep
  let gCb := seamGCbFast q k_jump pStep
  let gOtT := seamGOtTFast q k_jump pStep
  let yOfOn : ℕ → ℕ := fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu))
  evalSeamBodyFast q k_jump pStep fastSeamPred proj y6Trie cbPows sbPows gOn gCa gCb gOtT yOfOn

def seamCheckFastNat (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Nat : Array ℕ) (dirCapNat : ℕ) : Bool :=
  decide (0 < S_Y) &&
  decide (y6Nat.size ≤ 4 ^ 7) &&
  let y6Trie := NatLookupTrie.ofList 7 y6Nat.toList
  decide (evalSeamNumFastNat q k_jump pStep fastSeamPred proj y6Trie ≤
    dirCapNat * (2048 ^ q * D_CONV ^ 2))

def seamCheckTierFastNat (S_Y q k_jump : ℕ)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (states : Array Vec17) (y6Nat : Array ℕ) (dirCapNat : ℕ) : Bool :=
  let lut := StateLUT.ofArray states
  seamCheckFastNat S_Y q k_jump (tierPStep lut) fastSeamPred (tierProjBound states lut) y6Nat dirCapNat

/-! ### 3. Soundness Proof of `evalB2WithDetFast_sound` & `seamCheckFastNat` -/

theorem evalB2WithDetFast_sound (S_Y q k_jump ot ca cb o w sa sb : ℕ) (hSY : 0 < S_Y)
    (hsum : ot + ca + cb + o + w + sa + sb = q) (ho4 : o ≤ 4)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (hy6 : ∀ sts : Fin q → RState,
      ringMultiVal 6 sts ≤ (y6Trie.get 7 (proj (Vec17.ofStateVec (countVec sts))) : ℚ) / (S_Y : ℚ)) :
    b2ExactCounts q ot ca cb o w sa sb hsum ≤
      (evalB2WithDet proj y6Trie
        (evalB2HeadListFast pStep (seamGOnFast q pStep) (seamGCaFast q k_jump pStep)
          (seamGCbFast q k_jump pStep) (seamGOtTFast q k_jump pStep) o ca cb ot)
        (evalB2TailNat k_jump o ca cb ot (fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu)))) sa sb w : ℚ) / (S_Y : ℚ) := by
  unfold seamGOnFast seamGCaFast seamGCbFast seamGOtTFast
  rw [convolvePowFastArr_toList, convolvePowFastArr_toList, convolvePowFastArr_toList, convolvePowFastArr_toList]
  set gOn := (List.range (min q 4 + 1)).map (convolvePowFast pStep (blockDist1 .ON_0) D_PMF)
  set lvCa := (List.range (min q k_jump + 1)).map (convolvePowFast pStep (leaveDist1 .W1_a) D_PMF)
  set lvCb := (List.range (min q k_jump + 1)).map (convolvePowFast pStep (leaveDist1 .W1_b) D_PMF)
  set lvOt := (List.range (min q k_jump + 1)).map (convolvePowFast pStep (leaveDist1 .W2) D_PMF)
  set gCa := (List.range (q + 1)).map fun c => compressGroup id id THR_E10 (jumpHeadDist pStep .W1_a k_jump lvCa c)
  set gCb := (List.range (q + 1)).map fun c => compressGroup id id THR_E10 (jumpHeadDist pStep .W1_b k_jump lvCb c)
  set gOtT := (List.range (q + 1)).map fun c =>
    (compressGroup id id THR_E10 (jumpHeadDist pStep .W2 k_jump lvOt c)).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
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
    dsimp only [probT]; rcases d with ((_ | _) | _) | _ <;> (simp only [Sum.elim_inl, Sum.elim_inr]; exact blockProb_nonneg _ x)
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
  have hHead :
      (∑ xs : T → BlockOut, if A_ca xs ∧ A_cb xs ∧ A_ot xs then (∏ d, probT d (xs d)) * payoff xs else 0) ≤
      (ceilDiv ((evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot).foldl
        (fun acc e => acc + e.2 * y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w)))) 0) D_CONV : ℚ) / (S_Y : ℚ) := by
    have hOn_dom := groupDom_to_gen (groupDom_powFast hDP (blockProb_nonneg .ON_0) (groupDom_block1 .ON_0) pStep hpStep_sum hpStep_le o)
    have hCa_dom := genGroupDom_compress (jumpHeadDist_sound_fast .W1_a q k_jump ca (by omega) pStep hpStep_sum hpStep_le)
      id id THR_E10 (fun _ => rfl) (fun _ => vecLe_refl _) (fun _ _ _ h => h)
    have hCb_dom := genGroupDom_compress (jumpHeadDist_sound_fast .W1_b q k_jump cb (by omega) pStep hpStep_sum hpStep_le)
      id id THR_E10 (fun _ => rfl) (fun _ => vecLe_refl _) (fun _ _ _ h => h)
    have hOt_dom := genGroupDom_compress (jumpHeadDist_sound_fast .W2 q k_jump ot (by omega) pStep hpStep_sum hpStep_le)
      id id THR_E10 (fun _ => rfl) (fun _ => vecLe_refl _) (fun _ _ _ h => h)
    have hgOn : gOn.getD o unitDist = convolvePowFast pStep (blockDist1 .ON_0) D_PMF o :=
      list_getD_map_range (min q 4 + 1) _ unitDist o (by omega)
    have hgCa : gCa.getD ca unitDist = compressGroup id id THR_E10 (jumpHeadDist pStep .W1_a k_jump lvCa ca) :=
      list_getD_map_range (q + 1) _ unitDist ca (by omega)
    have hgCb : gCb.getD cb unitDist = compressGroup id id THR_E10 (jumpHeadDist pStep .W1_b k_jump lvCb cb) :=
      list_getD_map_range (q + 1) _ unitDist cb (by omega)
    have hgOt : gOtT.getD ot [] = (compressGroup id id THR_E10 (jumpHeadDist pStep .W2 k_jump lvOt ot)).map
        fun e => (e.1.1, e.1.2, covMask e.1.2, e.2) :=
      list_getD_map_range (q + 1) _ [] ot (by omega)
    have h01 := genGroupDom_compress
      (genGroupDom_convolve hDC hDC (fun _ => headWeight_nonneg _ _ _) hOn_dom hCa_dom pStep hpStep_sum hpStep_le)
      id id THR_E10 (fun _ => rfl) (fun _ => vecLe_refl _) (fun _ _ _ h => h)
    have h012 := genGroupDom_compress
      (genGroupDom_convolve hDC hDC (fun _ => headWeight_nonneg _ _ _) h01 hCb_dom pStep hpStep_sum hpStep_le)
      id id THR_E10 (fun _ => rfl) (fun _ => vecLe_refl _) (fun _ _ _ h => h)
    let d1 := compressGroup id id THR_E10 (convolveDist pStep D_CONV D_CONV
      (compressGroup id id THR_E10 (convolveDist pStep D_CONV D_CONV
        (convolvePowFast pStep (blockDist1 .ON_0) D_PMF o)
        (compressGroup id id THR_E10 (jumpHeadDist pStep .W1_a k_jump lvCa ca))))
      (compressGroup id id THR_E10 (jumpHeadDist pStep .W1_b k_jump lvCb cb)))
    let dOt := compressGroup id id THR_E10 (jumpHeadDist pStep .W2 k_jump lvOt ot)
    let W0 : StateVec → CovSummary → ℚ := fun vt cs =>
      ((covEvalNat cs : ℚ) / (D_COV : ℚ)) * ringMultiValVec 6 (vecAdd vt (mkDetVec sa sb w).toStateVec)
    have hW0_nn : ∀ vt cs, 0 ≤ W0 vt cs := fun vt cs =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ringMultiValVec_nonneg 6 _)
    have hW0_mono : ∀ vt1 vt2 cs, VecLe vt1 vt2 → W0 vt1 cs ≤ W0 vt2 cs := fun vt1 vt2 cs hv =>
      mul_le_mul_of_nonneg_left (ringMultiValVec_mono 6 (vecLe_add_right hv _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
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
      generalize dOt = L2; induction L2 with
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
            dsimp only; rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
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
    let Vval : Vec17 → ℚ := fun v => ringMultiValVec 6 (vecAdd v.toStateVec (mkDetVec sa sb w).toStateVec)
    have hVnn : ∀ v, 0 ≤ Vval v := fun v => ringMultiValVec_nonneg 6 _
    let rawList := (d1.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).flatMap fun e1 =>
      (dOt.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).filterMap fun e2 =>
        if or5Fast e1.2.2.1 e2.2.2.1 == 31 then
          let c := match e1.2.1, e2.2.1 with
            | .cutOnly _, .cutOnly _ => D_COV
            | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)
          if c == 0 then none
          else some (pStep (e1.1.add e2.1), e1.2.2.2 * e2.2.2.2 * c)
        else none
    have hraw_eq :
        (d1.map fun e1 => (e1.2 : ℚ) * W1 e1.1.1.toStateVec e1.1.2).sum / (D_CONV : ℚ) ≤
        (rawList.map fun e => (e.2 : ℚ) * Vval e.1).sum / ((D_CONV * D_CONV * D_COV : ℕ) : ℚ) := by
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
      dsimp only [rawList]
      generalize d1 = L1; generalize dOt = L2
      induction L1 with
      | nil => simp
      | cons e1 tl ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append, List.sum_cons]
        refine add_le_add ?_ ih; clear ih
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
            have hceq : (match e1.1.2, e2.1.2 with
                | .cutOnly _, .cutOnly _ => D_COV
                | cs1, cs2 => covEvalFastNat (covMerge cs1 cs2)) = covEvalNat (covMerge e1.1.2 e2.1.2) := by
              cases h1 : e1.1.2 <;> cases h2 : e2.1.2 <;> simp only [covEvalFastNat_eq]
              rw [h1, h2] at hm; exact (covEvalFastNat_cutOnly_merge _ _ hm).symm
            rw [hceq]
            by_cases hc : covEvalNat (covMerge e1.1.2 e2.1.2) = 0
            · rw [if_pos (beq_iff_eq.mpr hc), hc, Nat.cast_zero, zero_mul, mul_zero, zero_add]; exact ih2
            · rw [if_neg (by simp [beq_false_of_ne hc]), List.map_cons, List.sum_cons, mul_add]
              exact add_le_add hstep_le ih2
          · have h0 := covEvalNat_merge_zero_of_or5 hm
            rw [if_neg (by simp [beq_false_of_ne hm]), h0, Nat.cast_zero, zero_mul, mul_zero, zero_add]; exact ih2
    have hrawSum : ∀ e ∈ rawList, e.1.sum = o + ca + cb + ot := by
      intro e he
      rw [List.mem_flatMap] at he; obtain ⟨e1', he1', hfm⟩ := he
      rw [List.mem_map] at he1'; obtain ⟨e1, he1, rfl⟩ := he1'
      rw [List.mem_filterMap] at hfm; obtain ⟨e2', he2', hsome⟩ := hfm
      rw [List.mem_map] at he2'; obtain ⟨e2, he2, rfl⟩ := he2'
      dsimp only at hsome; split_ifs at hsome; all_goals cases hsome
      have hs1 : e1.1.1.sum = o + ca + cb := by simpa [Fintype.card_sum, Fintype.card_fin] using h012.1 e1 he1
      have hs2 : e2.1.1.sum = ot := by simpa using hOt_dom.1 e2 he2
      rw [hpStep_sum, Vec17.sum_add, hs1, hs2]
    have hagg := bucketAggNat_sum_and_mem 5 hashVec17 (fun v : Vec17 => v.sum = o + ca + cb + ot) rawList hrawSum Vval
    refine hraw_eq.trans ?_
    rw [← hagg.2]
    have hD3 : 0 < D_CONV * D_CONV * D_COV := by positivity
    have hhead_eq : evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot =
        (bucketAggNat 5 hashVec17 rawList).map fun e => (e.1, ceilDiv e.2 (D_CONV * D_COV)) := by
      unfold evalB2HeadListFast; rw [hgOn, hgCa, hgCb, hgOt]
    have hmul_c : ∀ n : ℕ, ceilDiv (n * D_CONV) (D_CONV * D_CONV * D_COV) = ceilDiv n (D_CONV * D_COV) := fun n => by
      rw [show D_CONV * D_CONV * D_COV = (D_CONV * D_COV) * D_CONV by ring]
      exact ceilDiv_mul_right n (D_CONV * D_COV) D_CONV hD_CC hDC
    have hmem_head : ∀ e ∈ evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot, e.1.sum = o + ca + cb + ot := by
      intro e he; rw [hhead_eq, List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he; exact hagg.1 e0 he0
    have hceil1 : ((bucketAggNat 5 hashVec17 rawList).map fun e => (e.2 : ℚ) * Vval e.1).sum /
          ((D_CONV * D_CONV * D_COV : ℕ) : ℚ) ≤
        ((evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot).map fun e => (e.2 : ℚ) * Vval e.1).sum /
          (D_CONV : ℚ) := by
      rw [hhead_eq]; generalize bucketAggNat 5 hashVec17 rawList = agg
      have hc := list_sum_div_le_ceilDiv agg (D_CONV * D_CONV * D_COV) D_CONV hD3 hDC Vval hVnn
      refine hc.trans_eq ?_
      exact congrArg (fun l : List (Vec17 × ℕ) => (l.map fun e => (e.2 : ℚ) * Vval e.1).sum / (D_CONV : ℚ))
        (List.map_congr_left fun e _ => Prod.ext rfl (hmul_c e.2))
    refine hceil1.trans ?_
    have hVle : ∀ e ∈ evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot,
        Vval e.1 ≤ (y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w))) : ℚ) / (S_Y : ℚ) := by
      intro e he; unfold Vval; rw [← Vec17.toStateVec_add]
      have hsq : (e.1.add (mkDetVec sa sb w)).sum = q := by
        rw [Vec17.sum_add, hmem_head e he]; simp only [mkDetVec, Vec17.sum, Vec17.zero]; omega
      exact ringMultiValVec_le_of_bound (proj := proj)
        (y := fun idx => (y6Trie.get 7 idx : ℚ) / (S_Y : ℚ)) hy6 _ hsq
    have hsum_y :
        ((evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot).map fun e => (e.2 : ℚ) * Vval e.1).sum ≤
        (((evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot).foldl
          (fun acc e => acc + e.2 * y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w)))) 0 : ℕ) : ℚ) / (S_Y : ℚ) := by
      have hfold_eq : ∀ (l : List (Vec17 × ℕ)) (acc : ℕ),
          ((l.foldl (fun a e => a + e.2 * y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w)))) acc : ℕ) : ℚ) =
          (acc : ℚ) + (l.map fun e => (e.2 : ℚ) * (y6Trie.get 7 (proj (e.1.add (mkDetVec sa sb w))) : ℚ)).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons hd tl ih =>
          intro acc; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]; ring
      rw [hfold_eq _ 0, Nat.cast_zero, zero_add,
        ← list_sum_mul_div_const (evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot)
          (fun v => (y6Trie.get 7 (proj (v.add (mkDetVec sa sb w))) : ℚ)) (S_Y : ℚ)]
      clear hceil1 hraw_eq hstep1 h012 hOt_dom hagg hmem_head
      generalize evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot = L at hVle ⊢
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left (hVle hd List.mem_cons_self) (Nat.cast_nonneg _))
          (ih fun e he => hVle e (List.mem_cons_of_mem _ he))
    refine (div_le_div_of_nonneg_right hsum_y (Nat.cast_nonneg _)).trans ?_
    rw [div_div, mul_comm (S_Y : ℚ) (D_CONV : ℚ), ← div_div]
    exact div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDC) (Nat.cast_nonneg _)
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
      dsimp only [nu]; rw [hsumOn stsTot, hsumOn (fun i => (xs i).1)]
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
    have hsumMax : (Vec17.maxOnP q nu).sum = q := by
      have hnu_le : nu ≤ q := by
        have h1 := Finset.card_filter_le (Finset.univ : Finset T) (fun d => isOnRState (xs d).1 = true)
        change nu ≤ (Finset.univ : Finset T).card at h1
        simp only [Finset.card_univ, T, Fintype.card_sum, Fintype.card_fin] at h1; omega
      simp only [Vec17.maxOnP, Vec17.sum, Vec17.zero]; omega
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
    dsimp only [Function.comp_apply]; rw [h2]; exact congrArg (· * _) h1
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
        left_inv := fun ⟨_, _⟩ => by apply Prod.ext <;> funext x <;> simp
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
        rw [← eSplit.prod_comp, Fintype.prod_sum_type]; congr 1
        · refine Finset.prod_congr rfl fun i _ => by rw [hprob_eq (Sum.inl i)]; simp [eF]
        · refine Finset.prod_congr rfl fun j _ => by rw [hprob_eq (Sum.inr j)]; simp [eF]
      rw [hpr]; simp only [eF, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr, not_le]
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
    have hsum3 := add_le_add (add_le_add hTailCa hTailCb) hTailOt
    rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, ← div_div] at hsum3
    exact hsum3.trans (div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDC2) (Nat.cast_nonneg _))
  unfold evalB2WithDet
  rw [Nat.cast_add, add_div]
  exact hunion.trans (add_le_add hHead hTails)

/-! ### 4. Top-Level Fast Seam & One-Shot Sliceable Wrapper -/

private theorem seamFactor_b2_fast (q ot ca cb o w sa : ℕ) (hle : ot + ca + cb + o + w + sa ≤ q)
    (ys_cb : Fin cb → Fin 3) (ys_sb : Fin (q - ot - ca - cb - o - w - sa) → Fin 4)
    (hsum : ot + ca + cb + o + w + sa + (q - ot - ca - cb - o - w - sa) = q) :
    let sb := q - ot - ca - cb - o - w - sa
    (∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb d) (xs2 d)) *
      (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1))) =
    b2ExactCounts q ot ca cb o w sa sb hsum := by
  intro sb
  let cs := seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb
  let T := ((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot
  let Dset := (Fin w ⊕ Fin sa) ⊕ Fin sb
  let eT : T ≃ Fin (o + ca + cb + ot) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _) |>.trans finSumFinEquiv
  let eQ : T ⊕ Dset ≃ Fin q :=
    { toFun := fun x => match x with
        | Sum.inl (.inl (.inl (.inl i))) => ⟨ot + ca + cb + i.val, by omega⟩
        | Sum.inl (.inl (.inl (.inr i))) => ⟨ot + i.val, by omega⟩
        | Sum.inl (.inl (.inr i)) => ⟨ot + ca + i.val, by omega⟩
        | Sum.inl (.inr i) => ⟨i.val, by omega⟩
        | Sum.inr (.inl (.inl i)) => ⟨ot + ca + cb + o + i.val, by omega⟩
        | Sum.inr (.inl (.inr i)) => ⟨ot + ca + cb + o + w + i.val, by omega⟩
        | Sum.inr (.inr i) => ⟨ot + ca + cb + o + w + sa + i.val, by omega⟩
      invFun := fun j =>
        if h1 : j.val < ot then Sum.inl (.inr ⟨j.val, h1⟩)
        else if h2 : j.val < ot + ca then Sum.inl (.inl (.inl (.inr ⟨j.val - ot, by omega⟩)))
        else if h3 : j.val < ot + ca + cb then Sum.inl (.inl (.inr ⟨j.val - (ot + ca), by omega⟩))
        else if h4 : j.val < ot + ca + cb + o then Sum.inl (.inl (.inl (.inl ⟨j.val - (ot + ca + cb), by omega⟩)))
        else if h5 : j.val < ot + ca + cb + o + w then Sum.inr (.inl (.inl ⟨j.val - (ot + ca + cb + o), by omega⟩))
        else if h6 : j.val < ot + ca + cb + o + w + sa then Sum.inr (.inl (.inr ⟨j.val - (ot + ca + cb + o + w), by omega⟩))
        else Sum.inr (.inr ⟨j.val - (ot + ca + cb + o + w + sa), by omega⟩)
      left_inv := fun x => by
        rcases x with (((i | i) | i) | i) | ((i | i) | i)
        · simp [show ¬ (ot + ca + cb + i.val < ot) by omega, show ¬ (ot + ca + cb + i.val < ot + ca) by omega,
            show ¬ (ot + ca + cb + i.val < ot + ca + cb) by omega, show ot + ca + cb + i.val < ot + ca + cb + o by omega]
        · simp [show ¬ (ot + i.val < ot) by omega, show ot + i.val < ot + ca by omega]
        · simp [show ¬ (ot + ca + i.val < ot) by omega, show ¬ (ot + ca + i.val < ot + ca) by omega,
            show ot + ca + i.val < ot + ca + cb by omega]
        · simp [i.isLt]
        · simp [show ¬ (ot + ca + cb + o + i.val < ot) by omega, show ¬ (ot + ca + cb + o + i.val < ot + ca) by omega,
            show ¬ (ot + ca + cb + o + i.val < ot + ca + cb) by omega, show ¬ (ot + ca + cb + o + i.val < ot + ca + cb + o) by omega,
            show ot + ca + cb + o + i.val < ot + ca + cb + o + w by omega]
        · simp [show ¬ (ot + ca + cb + o + w + i.val < ot) by omega, show ¬ (ot + ca + cb + o + w + i.val < ot + ca) by omega,
            show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb) by omega, show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o) by omega,
            show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o + w) by omega, show ot + ca + cb + o + w + i.val < ot + ca + cb + o + w + sa by omega]
        · simp [show ¬ (ot + ca + cb + o + w + sa + i.val < ot) by omega, show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca) by omega,
            show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb) by omega, show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o) by omega,
            show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w) by omega, show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w + sa) by omega]
      right_inv := fun j => by
        by_cases h1 : j.val < ot
        · simp [h1]
        · by_cases h2 : j.val < ot + ca
          · simp [h1, h2]; ext; dsimp only; omega
          · by_cases h3 : j.val < ot + ca + cb
            · simp [h1, h2, h3]; ext; dsimp only; omega
            · by_cases h4 : j.val < ot + ca + cb + o
              · simp [h1, h2, h3, h4]; ext; dsimp only; omega
              · by_cases h5 : j.val < ot + ca + cb + o + w
                · simp [h1, h2, h3, h4, h5]; ext; dsimp only; omega
                · by_cases h6 : j.val < ot + ca + cb + o + w + sa
                  · simp [h1, h2, h3, h4, h5, h6]; ext; dsimp only; omega
                  · simp [h1, h2, h3, h4, h5, h6]; ext; dsimp only; omega }
  let eX : (T → BlockOut) × (Dset → BlockOut) ≃ (Fin q → BlockOut) :=
    { toFun := fun p d => Sum.elim p.1 p.2 (eQ.symm d)
      invFun := fun xs => (fun a => xs (eQ (Sum.inl a)), fun b => xs (eQ (Sum.inr b)))
      left_inv := fun ⟨_, _⟩ => by apply Prod.ext <;> funext x <;> simp
      right_inv := fun xs => by
        funext d; dsimp only
        cases h : eQ.symm d with
        | inl a => rw [Sum.elim_inl, ← h, eQ.apply_symm_apply]
        | inr b => rw [Sum.elim_inr, ← h, eQ.apply_symm_apply] }
  rw [← eX.sum_comp, Fintype.sum_prod_type]
  let detOut : Dset → BlockOut := fun b => match b with
    | .inl (.inl _) => (.W2, zeroMask5)
    | .inl (.inr _) => (.W1_a, zeroMask5)
    | .inr _ => (.W1_b, zeroMask5)
  unfold b2ExactCounts
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.sum_eq_single detOut]
  · have hpr : (∏ d : Fin q, b2Prob (cs d) (eX (xs, detOut) d)) =
        ∏ a : T, Sum.elim (Sum.elim (Sum.elim (fun _ => blockProb .ON_0) (fun _ => blockProb .W1_a))
          (fun _ => blockProb .W1_b)) (fun _ => blockProb .W2) a (xs a) := by
      rw [← eQ.prod_comp, Fintype.prod_sum_type]
      have hdet1 : ∏ b : Dset, b2Prob (cs (eQ (Sum.inr b))) (eX (xs, detOut) (eQ (Sum.inr b))) = 1 := by
        refine Finset.prod_eq_one fun b _ => ?_
        simp only [eX, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr]
        rcases b with (i | i) | i
        · have hcs : cs (eQ (Sum.inr (.inl (.inl i)))) = ⟨5, by decide⟩ := by
            simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
              if_neg (show ¬ (ot + ca + cb + o + i.val < ot) by omega),
              dif_neg (show ¬ (ot + ca + cb + o + i.val < ot + ca) by omega),
              dif_neg (show ¬ (ot + ca + cb + o + i.val < ot + ca + cb) by omega),
              if_neg (show ¬ (ot + ca + cb + o + i.val < ot + ca + cb + o) by omega),
              if_pos (show ot + ca + cb + o + i.val < ot + ca + cb + o + w by omega)]
          rw [hcs]; rfl
        · have hcs : cs (eQ (Sum.inr (.inl (.inr i)))) = ⟨6, by decide⟩ := by
            simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
              if_neg (show ¬ (ot + ca + cb + o + w + i.val < ot) by omega),
              dif_neg (show ¬ (ot + ca + cb + o + w + i.val < ot + ca) by omega),
              dif_neg (show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb) by omega),
              if_neg (show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o) by omega),
              if_neg (show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o + w) by omega),
              dif_pos (show ot + ca + cb + o + w + i.val < ot + ca + cb + o + w + sa by omega)]
          rw [hcs]; rfl
        · simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
            if_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot) by omega),
            dif_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca) by omega),
            dif_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb) by omega),
            if_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o) by omega),
            if_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w) by omega),
            dif_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w + sa) by omega), detOut]
          exact b2Prob_seamSbFin12_self _
      rw [hdet1, mul_one]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [eX, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inl]
      rcases a with ((i | i) | i) | i
      · have hcs : cs (eQ (Sum.inl (.inl (.inl (.inl i))))) = ⟨11, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
            if_neg (show ¬ (ot + ca + cb + i.val < ot) by omega),
            dif_neg (show ¬ (ot + ca + cb + i.val < ot + ca) by omega),
            dif_neg (show ¬ (ot + ca + cb + i.val < ot + ca + cb) by omega),
            if_pos (show ot + ca + cb + i.val < ot + ca + cb + o by omega)]
        rw [hcs]; rfl
      · have hcs : cs (eQ (Sum.inl (.inl (.inl (.inr i))))) = ⟨1, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
            if_neg (show ¬ (ot + i.val < ot) by omega),
            dif_pos (show ot + i.val < ot + ca by omega)]
        rw [hcs]; rfl
      · simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
          if_neg (show ¬ (ot + ca + i.val < ot) by omega),
          dif_neg (show ¬ (ot + ca + i.val < ot + ca) by omega),
          dif_pos (show ot + ca + i.val < ot + ca + cb by omega), Sum.elim_inl, Sum.elim_inr]
        exact b2Prob_seamCbFin12 _ _
      · have hcs : cs (eQ (Sum.inl (.inr i))) = ⟨0, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_pos i.isLt]
        rw [hcs]; rfl
    have hcov : blockCovExact (fun d => (eX (xs, detOut) d).2) =
        blockCovExact (fun i : Fin (o + ca + cb + ot) => (xs (eT.symm i)).2) := by
      let embT : Fin (o + ca + cb + ot) ↪ Fin q :=
        ⟨fun i => eQ (Sum.inl (eT.symm i)), fun _ _ h => eT.symm.injective (Sum.inl.inj (eQ.injective h))⟩
      refine blockCovExact_embed_zero _ _ embT (fun i => by
        change (eX (xs, detOut) (eQ (Sum.inl (eT.symm i)))).2 = _
        simp only [eX, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inl]) (fun j hj => ?_)
      cases h : eQ.symm j with
      | inl a =>
        exfalso; refine hj ⟨eT a, ?_⟩
        change eQ (Sum.inl (eT.symm (eT a))) = j
        rw [Equiv.symm_apply_apply, ← h, eQ.apply_symm_apply]
      | inr b => simp only [eX, Equiv.coe_fn_mk, h, Sum.elim_inr]; rcases b with (_ | _) | _ <;> rfl
    have hrv : ringMultiVal 6 (fun d => (eX (xs, detOut) d).1) =
        ringMultiValVec 6 (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec) := by
      rw [ringMultiValVec_eq]; congr 1; funext s
      have heq : {d : Fin q // (eX (xs, detOut) d).1 = s} ≃
          {a : T // (xs a).1 = s} ⊕ {b : Dset // (detOut b).1 = s} :=
        (Equiv.subtypeEquiv eQ.symm (q := Sum.elim (fun a => (xs a).1 = s) (fun b => (detOut b).1 = s)) fun d => by
          change (Sum.elim xs detOut (eQ.symm d)).1 = s ↔
            Sum.elim (fun a => (xs a).1 = s) (fun b => (detOut b).1 = s) (eQ.symm d)
          cases eQ.symm d <;> rfl).trans
        { toFun := fun ⟨x, hx⟩ => match x, hx with | .inl a, h => .inl ⟨a, h⟩ | .inr b, h => .inr ⟨b, h⟩
          invFun := fun y => match y with | .inl ⟨a, h⟩ => ⟨.inl a, h⟩ | .inr ⟨b, h⟩ => ⟨.inr b, h⟩
          left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
          right_inv := fun y => by cases y <;> rfl }
      unfold countVec subCountVec vecAdd
      simp only [← Fintype.card_subtype]; rw [Fintype.card_congr heq, Fintype.card_sum]; congr 1
      have hsplit : {b : Dset // (detOut b).1 = s} ≃
          ({i : Fin w // (.W2 : RState) = s} ⊕ {i : Fin sa // (.W1_a : RState) = s}) ⊕
          {i : Fin sb // (.W1_b : RState) = s} :=
        { toFun := fun ⟨b, hb⟩ => match b, hb with
            | .inl (.inl i), h => .inl (.inl ⟨i, h⟩) | .inl (.inr i), h => .inl (.inr ⟨i, h⟩) | .inr i, h => .inr ⟨i, h⟩
          invFun := fun y => match y with
            | .inl (.inl ⟨i, h⟩) => ⟨.inl (.inl i), h⟩ | .inl (.inr ⟨i, h⟩) => ⟨.inl (.inr i), h⟩ | .inr ⟨i, h⟩ => ⟨.inr i, h⟩
          left_inv := fun ⟨b, _⟩ => by rcases b with (_ | _) | _ <;> rfl
          right_inv := fun y => by rcases y with (_ | _) | _ <;> rfl }
      rw [Fintype.card_congr hsplit, Fintype.card_sum, Fintype.card_sum]
      cases s <;> simp [mkDetVec, Vec17.toStateVec, Vec17.get, Vec17.zero]
    rw [hpr, hcov, hrv]
  · intro yd _ hne
    have hex : ∃ b : Dset, yd b ≠ detOut b := by by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨b0, hb0⟩ := hex
    have h0 : b2Prob (cs (eQ (Sum.inr b0))) (eX (xs, yd) (eQ (Sum.inr b0))) = 0 := by
      simp only [eX, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr]
      rcases b0 with (i | i) | i
      · have hcs : cs (eQ (Sum.inr (.inl (.inl i)))) = ⟨5, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
            if_neg (show ¬ (ot + ca + cb + o + i.val < ot) by omega),
            dif_neg (show ¬ (ot + ca + cb + o + i.val < ot + ca) by omega),
            dif_neg (show ¬ (ot + ca + cb + o + i.val < ot + ca + cb) by omega),
            if_neg (show ¬ (ot + ca + cb + o + i.val < ot + ca + cb + o) by omega),
            if_pos (show ot + ca + cb + o + i.val < ot + ca + cb + o + w by omega)]
        rw [hcs]; change (if yd (.inl (.inl i)) = detOut (.inl (.inl i)) then (1 : ℚ) else 0) = 0; exact if_neg hb0
      · have hcs : cs (eQ (Sum.inr (.inl (.inr i)))) = ⟨6, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
            if_neg (show ¬ (ot + ca + cb + o + w + i.val < ot) by omega),
            dif_neg (show ¬ (ot + ca + cb + o + w + i.val < ot + ca) by omega),
            dif_neg (show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb) by omega),
            if_neg (show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o) by omega),
            if_neg (show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o + w) by omega),
            dif_pos (show ot + ca + cb + o + w + i.val < ot + ca + cb + o + w + sa by omega)]
        rw [hcs]; change (if yd (.inl (.inr i)) = detOut (.inl (.inr i)) then (1 : ℚ) else 0) = 0; exact if_neg hb0
      · simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk,
          if_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot) by omega),
          dif_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca) by omega),
          dif_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb) by omega),
          if_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o) by omega),
          if_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w) by omega),
          dif_neg (show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w + sa) by omega)]
        rw [b2Prob_seamSbFin12]; exact if_neg hb0
    rw [Finset.prod_eq_zero (Finset.mem_univ (eQ (Sum.inr b0))) h0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem seamDirectExact_factor_fast (q ot ca cb o w sa : ℕ) (hle : ot + ca + cb + o + w + sa ≤ q) :
    let sb := q - ot - ca - cb - o - w - sa
    have hsum : ot + ca + cb + o + w + sa + sb = q := by omega
    (∑ ys_cb : Fin cb → Fin 3, ∑ ys_sb : Fin sb → Fin 4,
      seamG0 q (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb)) =
    ((1024 ^ ot * 512 ^ ca * 448 ^ cb * 32 ^ w * 16 ^ sa * 15 ^ sb : ℕ) : ℚ) / ((2048 ^ q : ℕ) : ℚ) *
    (∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys)) *
    (∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys)) *
    b2ExactCounts q ot ca cb o w sa sb hsum := by
  intro sb hsum
  have hpt : ∀ (ys_cb : Fin cb → Fin 3) (ys_sb : Fin sb → Fin 4),
      seamG0 q (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb) =
      (((1024 ^ ot * 512 ^ ca * 448 ^ cb * 32 ^ w * 16 ^ sa * 15 ^ sb : ℕ) : ℚ) / ((2048 ^ q : ℕ) : ℚ)) *
      ((∏ i : Fin cb, cbWeight3 (ys_cb i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys_cb)) *
      ((∏ j : Fin sb, sbWeight4 (ys_sb j)) * blockCovExact (canonB1 sa sb o ys_sb)) *
      b2ExactCounts q ot ca cb o w sa sb hsum := fun ys_cb ys_sb => by
    unfold seamG0
    rw [seamFactor_dw q ot ca cb o w sa hle ys_cb ys_sb,
        seamFactor_b0 q ot ca cb o w sa hle ys_cb ys_sb,
        seamFactor_b1 q ot ca cb o w sa hle ys_cb ys_sb,
        seamFactor_b2_fast q ot ca cb o w sa hle ys_cb ys_sb hsum]; ring
  simp_rw [hpt, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

private theorem evalSeamBodyFast_eq_sum (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtT : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (yOfOn : ℕ → ℕ) :
    evalSeamBodyFast q k_jump pStep fastSeamPred proj y6Trie cbPows sbPows gOn gCa gCb gOtT yOfOn =
    ∑ ot ∈ Finset.range (q + 1), ∑ ca ∈ Finset.range (q - ot + 1),
    ∑ cb ∈ Finset.range (q - ot - ca + 1), ∑ o ∈ Finset.range (q - ot - ca - cb + 1),
      evalSeamInnerFnFast q k_jump pStep fastSeamPred proj y6Trie
        cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o := by
  unfold evalSeamBodyFast
  have h1 : ∀ (n : ℕ) (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ),
      (∀ a k, f a k = a + g k) → ∀ acc, (List.range n).foldl f acc = acc + ∑ k ∈ Finset.range n, g k := by
    intro n f g hfg acc
    have : (List.range n).foldl f acc = (List.range n).foldl (fun a k => a + g k) acc := by
      congr 1; funext a k; exact hfg a k
    rw [this, foldl_range_add_eq]
  refine (h1 (q + 1) _ (fun ot => ∑ ca ∈ Finset.range (q - ot + 1),
      ∑ cb ∈ Finset.range (q - ot - ca + 1), ∑ o ∈ Finset.range (q - ot - ca - cb + 1),
        evalSeamInnerFnFast q k_jump pStep fastSeamPred proj y6Trie
          cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o) (fun acc0 ot => ?_) 0).trans (zero_add _)
  refine h1 (q - ot + 1) _ (fun ca => ∑ cb ∈ Finset.range (q - ot - ca + 1),
      ∑ o ∈ Finset.range (q - ot - ca - cb + 1),
        evalSeamInnerFnFast q k_jump pStep fastSeamPred proj y6Trie
          cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o) (fun acc1 ca => ?_) acc0
  refine h1 (q - ot - ca + 1) _ (fun cb => ∑ o ∈ Finset.range (q - ot - ca - cb + 1),
      evalSeamInnerFnFast q k_jump pStep fastSeamPred proj y6Trie
        cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o) (fun acc2 cb => ?_) acc1
  exact foldl_range_add_eq (q - ot - ca - cb + 1) _ acc2

private theorem evalSeamInnerList_fold_fast (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (ca cb o rem : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    (evalSeamInnerList cbPows sbPows ca cb o rem).foldl (fun s e => s + e.2.2.2 * f e.1 e.2.1 e.2.2.1) 0 =
    ∑ w ∈ Finset.range (rem + 1), ∑ sa ∈ Finset.range (rem - w + 1),
      Nat.choose rem w * 32 ^ w * Nat.choose (rem - w) sa * 16 ^ sa * 15 ^ (rem - w - sa) *
      evalJ0Nat cbPows ca cb w (sa + (rem - w - sa) + o) * evalJ1Nat sbPows sa (rem - w - sa) o *
      f sa (rem - w - sa) w := by
  unfold evalSeamInnerList
  have hfl : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      l.foldl (fun s e => s + e.2.2.2 * f e.1 e.2.1 e.2.2.1) acc =
      acc + (l.map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons hd tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfl _ 0, zero_add]
  have hgen_sa : ∀ (w m : ℕ) (init : List (ℕ × ℕ × ℕ × ℕ)),
      (((List.range m).foldl (fun l2 sa =>
        let r4 := rem - w
        let sb := r4 - sa
        let j0 := evalJ0Nat cbPows ca cb w (sa + sb + o)
        if j0 == 0 then l2
        else
          let j1 := evalJ1Nat sbPows sa sb o
          if j1 == 0 then l2
          else
            let wIn := chooseFastStep rem w * 32 ^ w * chooseFastStep r4 sa * 16 ^ sa * 15 ^ sb * j0 * j1
            (sa, sb, w, wIn) :: l2) init).map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum =
      (init.map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum +
      ∑ sa ∈ Finset.range m,
        Nat.choose rem w * 32 ^ w * Nat.choose (rem - w) sa * 16 ^ sa * 15 ^ (rem - w - sa) *
        evalJ0Nat cbPows ca cb w (sa + (rem - w - sa) + o) * evalJ1Nat sbPows sa (rem - w - sa) o *
        f sa (rem - w - sa) w := by
    intro w m; induction m with
    | zero => intro init; simp
    | succ k ih =>
      intro init; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      by_cases hj0 : evalJ0Nat cbPows ca cb w (k + (rem - w - k) + o) = 0
      · simp only [hj0, beq_self_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero]; exact ih init
      · have hb0 : (evalJ0Nat cbPows ca cb w (k + (rem - w - k) + o) == 0) = false := beq_false_of_ne hj0
        by_cases hj1 : evalJ1Nat sbPows k (rem - w - k) o = 0
        · simp only [hb0, Bool.false_eq_true, ↓reduceIte, hj1, beq_self_eq_true, mul_zero, zero_mul, add_zero]; exact ih init
        · have hb1 : (evalJ1Nat sbPows k (rem - w - k) o == 0) = false := beq_false_of_ne hj1
          simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [ih init]; simp only [chooseFastStep_eq]; ring
  have hgen_w : ∀ (n : ℕ) (init : List (ℕ × ℕ × ℕ × ℕ)),
      (((List.range n).foldl (fun l1 w =>
        let r4 := rem - w
        let cW := chooseFastStep rem w * 32 ^ w
        (List.range (r4 + 1)).foldl (fun l2 sa =>
          let sb := r4 - sa
          let j0 := evalJ0Nat cbPows ca cb w (sa + sb + o)
          if j0 == 0 then l2
          else
            let j1 := evalJ1Nat sbPows sa sb o
            if j1 == 0 then l2
            else
              let wIn := cW * chooseFastStep r4 sa * 16 ^ sa * 15 ^ sb * j0 * j1
              (sa, sb, w, wIn) :: l2) l1) init).map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum =
      (init.map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum +
      ∑ w ∈ Finset.range n, ∑ sa ∈ Finset.range (rem - w + 1),
        Nat.choose rem w * 32 ^ w * Nat.choose (rem - w) sa * 16 ^ sa * 15 ^ (rem - w - sa) *
        evalJ0Nat cbPows ca cb w (sa + (rem - w - sa) + o) * evalJ1Nat sbPows sa (rem - w - sa) o *
        f sa (rem - w - sa) w := by
    intro n; induction n with
    | zero => intro init; simp
    | succ k ih =>
      intro init; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only
      rw [hgen_sa, ih init, Finset.sum_range_succ (n := k)]; exact Nat.add_assoc _ _ _
  simpa only [List.map_nil, List.sum_nil, zero_add] using hgen_w (rem + 1) []

private theorem evalSeamInnerFnFast_abstract
    (wOut : ℕ) (iL : List (ℕ × ℕ × ℕ × ℕ)) (cond : Bool)
    (B_fast : ℕ) (B_det : ℕ → ℕ → ℕ → ℕ) (S_fast S_det : ℕ)
    (hfast_eq : iL.foldl (fun s e => s + e.2.2.2 * B_fast) 0 = S_fast)
    (hdet_eq : iL.foldl (fun s e => s + e.2.2.2 * B_det e.1 e.2.1 e.2.2.1) 0 = S_det) :
    (if iL.isEmpty = true then 0
     else if cond = true then wOut * iL.foldl (fun s e => s + e.2.2.2) 0 * B_fast
     else wOut * iL.foldl (fun s e => s + e.2.2.2 * B_det e.1 e.2.1 e.2.2.1) 0) =
    wOut * (if cond = true then S_fast else S_det) := by
  by_cases hemp : iL.isEmpty = true
  · rw [if_pos hemp]; have hnil : iL = [] := List.isEmpty_iff.mp hemp; subst hnil
    simp only [List.foldl_nil] at hfast_eq hdet_eq
    by_cases hc : cond = true <;> simp [hc, ← hfast_eq, ← hdet_eq]
  · rw [if_neg hemp]
    by_cases hc : cond = true
    · rw [if_pos hc, if_pos hc]
      have aux : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ),
          l.foldl (fun s e => s + e.2.2.2) a * B_fast =
          l.foldl (fun s e => s + e.2.2.2 * B_fast) (a * B_fast) := by
        intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [List.foldl_cons, ih, add_mul]
      rw [mul_assoc, show iL.foldl (fun s e => s + e.2.2.2) 0 * B_fast =
        iL.foldl (fun s e => s + e.2.2.2 * B_fast) 0 by simpa only [zero_mul] using aux iL 0, hfast_eq]
    · rw [if_neg hc, if_neg hc, hdet_eq]

private theorem evalSeamInnerFnFast_eq (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtT : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (yOfOn : ℕ → ℕ) (ot ca cb o : ℕ) :
    let rem := q - ot - ca - cb - o
    let b2Bound : ℕ → ℕ → ℕ → ℕ :=
      if 4 < o || fastSeamPred o ca cb ot then fun _ _ _ => evalB2FastNat o ca cb ot yOfOn
      else fun sa sb w => evalB2WithDet proj y6Trie (evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot)
        (evalB2TailNat k_jump o ca cb ot yOfOn) sa sb w
    evalSeamInnerFnFast q k_jump pStep fastSeamPred proj y6Trie
      cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o =
    (Nat.choose q ot * 1024 ^ ot * Nat.choose (q - ot) ca * 512 ^ ca *
     Nat.choose (q - ot - ca) cb * 448 ^ cb * Nat.choose (q - ot - ca - cb) o) *
    ∑ w ∈ Finset.range (rem + 1), ∑ sa ∈ Finset.range (rem - w + 1),
      Nat.choose rem w * 32 ^ w * Nat.choose (rem - w) sa * 16 ^ sa * 15 ^ (rem - w - sa) *
      evalJ0Nat cbPows ca cb w (sa + (rem - w - sa) + o) * evalJ1Nat sbPows sa (rem - w - sa) o *
      b2Bound sa (rem - w - sa) w := by
  intro rem b2Bound
  have h1 := evalSeamInnerFnFast_abstract
    (chooseFastStep q ot * (1024 ^ ot) * chooseFastStep (q - ot) ca * (512 ^ ca) *
      chooseFastStep (q - ot - ca) cb * (448 ^ cb) * chooseFastStep (q - ot - ca - cb) o)
    (evalSeamInnerList cbPows sbPows ca cb o rem)
    (decide (4 < o) || fastSeamPred o ca cb ot)
    (evalB2FastNat o ca cb ot yOfOn)
    (evalB2WithDet proj y6Trie (evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot)
      (evalB2TailNat k_jump o ca cb ot yOfOn))
    _ _
    (evalSeamInnerList_fold_fast cbPows sbPows ca cb o rem (fun _ _ _ => evalB2FastNat o ca cb ot yOfOn))
    (evalSeamInnerList_fold_fast cbPows sbPows ca cb o rem
      (evalB2WithDet proj y6Trie (evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot)
        (evalB2TailNat k_jump o ca cb ot yOfOn)))
  have hEq : evalSeamInnerFnFast q k_jump pStep fastSeamPred proj y6Trie
      cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o =
      (if (evalSeamInnerList cbPows sbPows ca cb o rem).isEmpty = true then 0
       else if (decide (4 < o) || fastSeamPred o ca cb ot) = true then
         (chooseFastStep q ot * (1024 ^ ot) * chooseFastStep (q - ot) ca * (512 ^ ca) *
          chooseFastStep (q - ot - ca) cb * (448 ^ cb) * chooseFastStep (q - ot - ca - cb) o) *
          (evalSeamInnerList cbPows sbPows ca cb o rem).foldl (fun s e => s + e.2.2.2) 0 *
          evalB2FastNat o ca cb ot yOfOn
       else
         (chooseFastStep q ot * (1024 ^ ot) * chooseFastStep (q - ot) ca * (512 ^ ca) *
          chooseFastStep (q - ot - ca) cb * (448 ^ cb) * chooseFastStep (q - ot - ca - cb) o) *
          (evalSeamInnerList cbPows sbPows ca cb o rem).foldl (fun s e =>
            s + e.2.2.2 * evalB2WithDet proj y6Trie
              (evalB2HeadListFast pStep gOn gCa gCb gOtT o ca cb ot)
              (evalB2TailNat k_jump o ca cb ot yOfOn) e.1 e.2.1 e.2.2.1) 0) := by
    unfold evalSeamInnerFnFast; simp only [evalSeamInnerListFast_eq]; rfl
  rw [hEq, h1]
  have hwOut : chooseFastStep q ot * (1024 ^ ot) * chooseFastStep (q - ot) ca * (512 ^ ca) *
      chooseFastStep (q - ot - ca) cb * (448 ^ cb) * chooseFastStep (q - ot - ca - cb) o =
      Nat.choose q ot * 1024 ^ ot * Nat.choose (q - ot) ca * 512 ^ ca *
      Nat.choose (q - ot - ca) cb * 448 ^ cb * Nat.choose (q - ot - ca - cb) o := by
    simp only [chooseFastStep_eq]
  rw [hwOut]
  by_cases hc : (decide (4 < o) || fastSeamPred o ca cb ot) = true
  · rw [if_pos hc]; dsimp only [b2Bound]; rw [if_pos hc]
  · rw [if_neg hc]; dsimp only [b2Bound]; rw [if_neg hc]

theorem seamDirectExact_le_of_seamCheckFastNat
    (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Nat : Array ℕ) (dirCapNat : ℕ)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec)
    (hproj_lt : ∀ v : Vec17, v.sum = q → proj v < y6Nat.size)
    (hy6 : ∀ sts : Fin q → RState,
      ringMultiVal 6 sts ≤ (y6Nat.getD (proj (Vec17.ofStateVec (countVec sts))) 0 : ℚ) / (S_Y : ℚ))
    (hcheck : seamCheckFastNat S_Y q k_jump pStep fastSeamPred proj y6Nat dirCapNat = true) :
    seamDirectExact q ≤ (dirCapNat : ℚ) / (S_Y : ℚ) := by
  unfold seamCheckFastNat at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hSY, hySz⟩, hnumLe⟩ := hcheck
  let y6Trie := NatLookupTrie.ofList 7 y6Nat.toList
  have hy6Trie : ∀ sts : Fin q → RState,
      ringMultiVal 6 sts ≤ (y6Trie.get 7 (proj (Vec17.ofStateVec (countVec sts))) : ℚ) / (S_Y : ℚ) := by
    intro sts
    have hs : (Vec17.ofStateVec (countVec sts)).sum = q := by
      rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
    have hlt : proj (Vec17.ofStateVec (countVec sts)) < y6Nat.toList.length := by simpa using hproj_lt _ hs
    rw [NatLookupTrie.get_ofList 7 _ (by simpa using hySz) _ hlt]
    have hget : y6Nat.toList.getD (proj (Vec17.ofStateVec (countVec sts))) 0 =
        y6Nat.getD (proj (Vec17.ofStateVec (countVec sts))) 0 := by
      have hltA : proj (Vec17.ofStateVec (countVec sts)) < y6Nat.size := hproj_lt _ hs
      rw [List.getD_eq_getElem _ _ hlt, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hltA, Option.getD_some]; rfl
    rw [hget]; exact hy6 sts
  have hmain : seamDirectExact q ≤
      (evalSeamNumFastNat q k_jump pStep fastSeamPred proj y6Trie : ℚ) /
        (((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ) * (S_Y : ℚ)) := by
    unfold evalSeamNumFastNat; dsimp only
    rw [seamCbPowsFast_eq, seamSbPowsFast_eq]
    let yOfOn : ℕ → ℕ := fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu))
    rw [seamDirectExact_peel6 q, evalSeamBodyFast_eq_sum]
    simp only [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun ot hot => ?_
    have hot_le : ot ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hot)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ca hca => ?_
    have hca_le : ca ≤ q - ot := Nat.lt_succ_iff.mp (Finset.mem_range.mp hca)
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun cb hcb => ?_
    have hcb_le : cb ≤ q - ot - ca := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcb)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun o ho => ?_
    have ho_le : o ≤ q - ot - ca - cb := Nat.lt_succ_iff.mp (Finset.mem_range.mp ho)
    set rem := q - ot - ca - cb - o
    rw [evalSeamInnerFnFast_eq]
    set b2Bound : ℕ → ℕ → ℕ → ℕ :=
      if 4 < o || fastSeamPred o ca cb ot then fun _ _ _ => evalB2FastNat o ca cb ot yOfOn
      else fun sa sb w => evalB2WithDet proj y6Trie
        (evalB2HeadListFast pStep (seamGOnFast q pStep) (seamGCaFast q k_jump pStep)
          (seamGCbFast q k_jump pStep) (seamGOtTFast q k_jump pStep) o ca cb ot)
        (evalB2TailNat k_jump o ca cb ot yOfOn) sa sb w
    simp only [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun w hw => ?_
    have hw_le : w ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    refine Finset.sum_le_sum fun sa hsa => ?_
    have hsa_le : sa ≤ rem - w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsa)
    have htot_le : ot + ca + cb + o + w + sa ≤ q := by omega
    rw [dif_pos htot_le, seamDirectExact_factor_fast q ot ca cb o w sa htot_le]
    set sb := q - ot - ca - cb - o - w - sa
    have hsum : ot + ca + cb + o + w + sa + sb = q := by omega
    have hJ0 := evalJ0Nat_sound q ca cb w (sa + sb + o) (by omega)
    have hJ1 := evalJ1Nat_sound q sa sb o (by omega)
    have hB2 : b2ExactCounts q ot ca cb o w sa sb hsum ≤ (b2Bound sa sb w : ℚ) / (S_Y : ℚ) := by
      dsimp only [b2Bound]
      by_cases hfast : (4 < o || fastSeamPred o ca cb ot) = true
      · rw [if_pos hfast]
        exact evalB2FastNat_sound S_Y q ot ca cb o w sa sb hSY hsum proj y6Trie hy6Trie
      · rw [if_neg hfast]
        have ho4 : o ≤ 4 := by have : ¬ (4 < o) := fun h => hfast (by simp [h]); omega
        exact evalB2WithDetFast_sound S_Y q k_jump ot ca cb o w sa sb hSY hsum ho4
          pStep hpStep_sum hpStep_le proj y6Trie hy6Trie
    have hJ0_nn : 0 ≤ ∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys) :=
      Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun i _ => by generalize ys i = u; fin_cases u <;> norm_num [cbWeight3]) (blockCovExact_nonneg _)
    have hJ1_nn : 0 ≤ ∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys) :=
      Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun j _ => by generalize ys j = u; fin_cases u <;> norm_num [sbWeight4]) (blockCovExact_nonneg _)
    have hB2_nn : 0 ≤ b2ExactCounts q ot ca cb o w sa sb hsum :=
      Finset.sum_nonneg fun xs _ => mul_nonneg
        (Finset.prod_nonneg fun d _ => by
          rcases d with ((_ | _) | _) | _ <;> (simp only [Sum.elim_inl, Sum.elim_inr]; exact blockProb_nonneg _ _))
        (mul_nonneg (blockCovExact_nonneg _) (ringMultiValVec_nonneg 6 _))
    have hprod3 :
        (∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys)) *
        (∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys)) *
        b2ExactCounts q ot ca cb o w sa sb hsum ≤
        ((evalJ0Nat (seamCbPows q) ca cb w (sa + sb + o) : ℚ) / (D_CONV : ℚ)) *
        ((evalJ1Nat (seamSbPows q) sa sb o : ℚ) / (D_CONV : ℚ)) *
        ((b2Bound sa sb w : ℚ) / (S_Y : ℚ)) :=
      mul_le_mul (mul_le_mul hJ0 hJ1 hJ1_nn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        hB2 hB2_nn (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hCnn : 0 ≤ (Nat.choose q ot : ℚ) * (Nat.choose (q - ot) ca : ℚ) * (Nat.choose (q - ot - ca) cb : ℚ) *
        (Nat.choose (q - ot - ca - cb) o : ℚ) * (Nat.choose rem w : ℚ) * (Nat.choose (rem - w) sa : ℚ) *
        (((1024 ^ ot * 512 ^ ca * 448 ^ cb * 32 ^ w * 16 ^ sa * 15 ^ sb : ℕ) : ℚ) / ((2048 ^ q : ℕ) : ℚ)) := by
      positivity
    have hfinal := mul_le_mul_of_nonneg_left hprod3 hCnn
    generalize (∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys)) = X0 at hfinal ⊢
    generalize (∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys)) = X1 at hfinal ⊢
    generalize b2ExactCounts q ot ca cb o w sa sb hsum = X2 at hfinal ⊢
    generalize (evalJ0Nat (seamCbPows q) ca cb w (sa + sb + o) : ℚ) = Y0 at hfinal ⊢
    generalize (evalJ1Nat (seamSbPows q) sa sb o : ℚ) = Y1 at hfinal ⊢
    generalize (b2Bound sa sb w : ℚ) = Y2 at hfinal ⊢
    refine (le_of_eq (by ring)).trans (hfinal.trans (le_of_eq ?_))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  refine hmain.trans ?_
  have hden_pos : (0 : ℚ) < ((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ) * (S_Y : ℚ) := by
    have hD : 0 < D_CONV := by decide
    have h1 : 0 < 2048 ^ q * D_CONV ^ 2 := by positivity
    exact mul_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr hSY)
  rw [div_le_div_iff₀ hden_pos (Nat.cast_pos.mpr hSY)]
  have hcast : (evalSeamNumFastNat q k_jump pStep fastSeamPred proj y6Trie : ℚ) ≤
      (dirCapNat : ℚ) * ((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ) := by exact_mod_cast hnumLe
  calc (evalSeamNumFastNat q k_jump pStep fastSeamPred proj y6Trie : ℚ) * (S_Y : ℚ)
      ≤ ((dirCapNat : ℚ) * ((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ)) * (S_Y : ℚ) :=
        mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg _)
    _ = (dirCapNat : ℚ) * (((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ) * (S_Y : ℚ)) := mul_assoc _ _ _

/-- One-shot fast sliceable certification wrapper: uses `dpCheckTierSliceNat` + `seamCheckTierFastNat`! -/
theorem seamDirectExact_le_of_tierFastSlicesFast
    (S_Y q k_jump : ℕ) (fastPred : Vec17 → Bool)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (states : Array Vec17) (yNat : Array (Array ℕ)) (dirCapNat : ℕ)
    (hhdr : checkStatesHeader q states = true)
    (hdpHdr : dpFastHeaderOk S_Y states yNat = true)
    (hslices : ∀ i < states.size, ∃ lo hi, lo ≤ i ∧ i < hi ∧
      dpCheckTierSliceNat S_Y q k_jump fastPred states yNat lo hi = true)
    (hseam : seamCheckTierFastNat S_Y q k_jump fastSeamPred states (yNat.getD 6 #[]) dirCapNat = true) :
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
  exact seamDirectExact_le_of_seamCheckFastNat S_Y q k_jump (tierPStep lut) fastSeamPred
    (tierProjBound states lut) (yNat.getD 6 #[]) dirCapNat
    (tierPStep_sum lut) (tierPStep_le lut)
    (fun v hv => by rw [hy6_sz]; exact hproj_lt v hv)
    (hdp_all ⟨6, by decide⟩) hseam

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
