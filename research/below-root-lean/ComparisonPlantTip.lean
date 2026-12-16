import ComparisonPlantClimb
import ComparisonShift
import ComparisonQueryFree

/-!
# ofIdeal (toIdeal c) Invariance and Tip/Non-Tip Query Characterization (ComparisonPlantTip.lean)
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (Tr Ctx VT Judge St Half agree PairGood merkleNodeOf
  nextM addM batchM fillM lastM restU searchM fullU)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795 (SKIP_K)
open ShrincsGolfCandidate.S2795.Budgets (extend)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Red.Gen (Plan unif)
open scoped ENNReal

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape searchM fullU leafList srchCap srchVal encode packHT packFts

noncomputable section

/-! ### 1. `ofIdeal (toIdeal c)` Invariance -/

theorem grpCoefsOf_ofIdeal_toIdeal (c : HTab) (g : GrpIdx) :
    grpCoefsOf (ofIdeal (toIdeal c)) g = grpCoefsOf c g := by
  rw [grpCoefsOf_ofIdeal, grpCoefsOf_eq_toIdeal]

theorem ofIdeal_toIdeal_fts (c : HTab) (k : FtsKey) : ofIdeal (toIdeal c) (.fts k) = c (.fts k) := rfl
theorem ofIdeal_toIdeal_chain (c : HTab) (k : ChainKey) : ofIdeal (toIdeal c) (.chain k) = c (.chain k) := rfl
theorem ofIdeal_toIdeal_leaf (c : HTab) (k : LeafIdx) : ofIdeal (toIdeal c) (.leaf k) = c (.leaf k) := rfl
theorem ofIdeal_toIdeal_ctr (c : HTab) (p : Pos) (i : Fin (CR 0)) : ofIdeal (toIdeal c) (.ctr p i) = c (.ctr p i) := rfl
theorem ofIdeal_toIdeal_srch (c : HTab) (k : SrchKey) : ofIdeal (toIdeal c) (.srch k) = c (.srch k) := rfl
theorem ofIdeal_toIdeal_root (c : HTab) : ofIdeal (toIdeal c) .root = c .root := rfl

theorem ftsRoots_ofIdeal_toIdeal (c : HTab) (p : Pos) :
    ftsRoots (ofIdeal (toIdeal c)) p = ftsRoots c p := rfl

theorem leafVal_ofIdeal_toIdeal (c : HTab) (lf : LeafIdx) :
    leafVal (ofIdeal (toIdeal c)) lf = leafVal c lf := rfl

theorem leafList_ofIdeal_toIdeal (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) :
    leafList (ofIdeal (toIdeal c)) l tr = leafList c l tr := by
  unfold leafList; rfl

theorem srchRun_ofIdeal_toIdeal (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) :
    srchRun (ofIdeal (toIdeal c)) l tr = srchRun c l tr :=
  srchRun_congr _ c l tr (fun _ => rfl) (fun _ => rfl)

theorem srchVal_ofIdeal_toIdeal (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) :
    srchVal (ofIdeal (toIdeal c)) l tr = srchVal c l tr := by
  unfold srchVal; exact congrArg Prod.fst (srchRun_ofIdeal_toIdeal c l tr)

theorem ctrRes_ofIdeal_toIdeal (c : HTab) (p : Pos) :
    ctrRes (ofIdeal (toIdeal c)) p = ctrRes c p := rfl

theorem chainInput_ofIdeal_toIdeal (c : HTab) (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)) :
    chainInput (ofIdeal (toIdeal c)) lf ci st = chainInput c lf ci st := by
  rcases st with ⟨s, hs⟩
  cases s with
  | zero => simp only [chainInput, grpCoefsOf_ofIdeal_toIdeal]
  | succ _ => rfl

theorem chainNode_ofIdeal_toIdeal (c : HTab) (lf : LeafIdx) (ci : Fin (L lf.1.val)) (k : Nat) :
    chainNode (ofIdeal (toIdeal c)) lf ci k = chainNode c lf ci k := by
  unfold chainNode
  split_ifs with h
  · exact chainInput_ofIdeal_toIdeal c lf ci ⟨k, h⟩
  · rfl

theorem chainOf_ofIdeal_toIdeal (c : HTab) (lf : LeafIdx) (ds : List Nat) (ci : Fin (L lf.1.val)) :
    chainOf (ofIdeal (toIdeal c)) lf ds ci = chainOf c lf ds ci := by
  unfold chainOf
  split_ifs <;> simp only [chainNode_ofIdeal_toIdeal] <;> rfl

theorem leavesOf_ofIdeal_toIdeal (c : HTab) (p : Pos) (l : Fin 4) (ds : List Nat) :
    leavesOf (ofIdeal (toIdeal c)) p l ds = leavesOf c p l ds := by
  unfold leavesOf
  refine congrArg List.ofFn (funext fun i => ?_)
  unfold leafOf
  simp only [leafVal_ofIdeal_toIdeal, chainOf_ofIdeal_toIdeal]

theorem signTreeOf_ofIdeal_toIdeal (c : HTab) (p : Pos) (l : Fin 4) (hl : l.val < 3) (ds : List Nat) :
    signTreeOf (ofIdeal (toIdeal c)) p l hl ds = signTreeOf c p l hl ds := by
  unfold signTreeOf srchWordAns; dsimp only
  rw [leavesOf_ofIdeal_toIdeal, srchVal_ofIdeal_toIdeal, srchRun_ofIdeal_toIdeal]
  rfl

theorem openTopOf_ofIdeal_toIdeal (c : HTab) (pair : VT × VT) (p : Pos) (ds : List Nat) :
    openTopOf (ofIdeal (toIdeal c)) pair p ds = openTopOf c pair p ds := by
  unfold openTopOf
  simp only [leafVal_ofIdeal_toIdeal, chainNode_ofIdeal_toIdeal]

theorem plantHtSpec_ofIdeal_toIdeal_eq (c : HTab) :
    ∀ p l hl ds,
      (plantHtSpec (ofIdeal (toIdeal c))).ctrRes p = (plantHtSpec c).ctrRes p ∧
      (plantHtSpec (ofIdeal (toIdeal c))).signTreeOf p l hl ds = (plantHtSpec c).signTreeOf p l hl ds ∧
      (plantHtSpec (ofIdeal (toIdeal c))).srchVal = (plantHtSpec c).srchVal := by
  intro p l hl ds
  refine ⟨rfl, signTreeOf_ofIdeal_toIdeal c p l hl ds, ?_⟩
  funext l' tr'
  exact srchVal_ofIdeal_toIdeal c l' tr'

/-! ### 2. Stream Helpers & `runS'` Equivalence -/

theorem runS'_eq_runS {α : Type} (f : Nat → Answer) (p : OracleComp HashSpec α) (i : Nat) :
    runS' f p i = runS f p i := by
  induction p generalizing i with
  | pure a => rfl
  | queryBind q k ih =>
    cases q with
    | mk idx v =>
      dsimp only [runS', runS]
      rw [ih (f i) (i + 1)]

theorem srchRun_updSrchSlice (ic0 : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (X : Fin (srchCap l.val) → Answer) :
    srchRun (ofIdeal (updSrchSlice ic0 l tr X)) l tr =
      runS' (extFin' X) (srchProg0 (ofIdeal ic0) l tr) 0 := by
  rw [runS'_eq_runS]
  unfold srchRun
  have hll : leafList (ofIdeal (updSrchSlice ic0 l tr X)) l tr = leafList (ofIdeal ic0) l tr := by
    unfold leafList; rfl
  have hprog : srchProg0 (ofIdeal (updSrchSlice ic0 l tr X)) l tr = srchProg0 (ofIdeal ic0) l tr := by
    unfold srchProg0; rw [hll]
  have hst : srchStream (ofIdeal (updSrchSlice ic0 l tr X)) l tr = extFin' X := by
    funext i
    unfold srchStream extFin'
    split_ifs with hi
    · rw [ofIdeal_srch]; unfold updSrchSlice; dsimp only; rw [dif_pos ⟨rfl, rfl⟩]
    · rfl
  rw [hprog, hst]

theorem srchVal_updSrchSlice (ic0 : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (X : Fin (srchCap l.val) → Answer) :
    srchVal (ofIdeal (updSrchSlice ic0 l tr X)) l tr =
      (runS' (extFin' X) (srchProg0 (ofIdeal ic0) l tr) 0).1 := by
  unfold srchVal; exact congrArg Prod.fst (srchRun_updSrchSlice ic0 l tr X)

/-! ### 3. Exact Tip / Non-Tip Query Characterization (`fit_shape_qs`) -/

private theorem fit_shape_qs {h : Hash} {c : Ctx} {l nd : Nat} (hnd_even : nd % 2 = 0) :
    ∀ m d i0 (L : Lt),
      (m = 0 → i0 < nd) →
      Fit h c (shape l nd m d i0) (m + 1) i0 L →
      ∀ q ∈ L.qs c (m + 1) i0,
        ∃ j i n a b,
          At (shape l nd m d i0) (m + 1) i0 j i n ∧
          q = c.ask j i n a b ∧
          (j = 1 → i < nd) ∧
          ((j - 1 = 0 ∨ (j - 1 = 1 ∧ nd ≤ 2 * i)) → (a, b) = c.lv j i) ∧
          (¬ (j - 1 = 0 ∨ (j - 1 = 1 ∧ nd ≤ 2 * i)) → n = 0)
  | 0, d, i0, L, hi0, hfit, q, hq => by
    unfold shape at hfit ⊢
    cases L with
    | tip ns =>
      simp only [Lt.qs, List.mem_map] at hq
      obtain ⟨n, hn, rfl⟩ := hq
      exact ⟨1, i0, n, (c.lv 1 i0).1, (c.lv 1 i0).2, ⟨rfl, rfl, hfit.2.2 n hn⟩, rfl,
        fun _ => hi0 rfl, fun _ => rfl, fun hnot => (hnot (Or.inl rfl)).elim⟩
    | join _ _ _ => exact hfit.elim
  | m + 1, d, i0, L, _, hfit, q, hq => by
    unfold shape at hfit ⊢
    by_cases htip : m = 0 ∧ nd ≤ 2 * i0
    · rw [if_pos htip] at hfit ⊢
      cases L with
      | tip ns =>
        simp only [Lt.qs, List.mem_map] at hq
        obtain ⟨n, hn, rfl⟩ := hq
        exact ⟨m + 2, i0, n, (c.lv (m + 2) i0).1, (c.lv (m + 2) i0).2, ⟨rfl, rfl, hfit.2.2 n hn⟩, rfl,
          fun h1 => by omega, fun _ => rfl, fun hnot => (hnot (Or.inr ⟨by omega, htip.2⟩)).elim⟩
      | join _ _ _ => exact hfit.elim
    · rw [if_neg htip] at hfit ⊢
      cases L with
      | tip _ => exact hfit.elim
      | join J La Lb =>
        simp only [Lt.qs, List.mem_append, List.mem_map] at hq
        rcases hq with ⟨ab, _, rfl⟩ | hq | hq
        · refine ⟨m + 2, i0, 0, ab.1, ab.2, Or.inl ⟨rfl, rfl, rfl⟩, rfl,
            fun h1 => by omega, fun htp => ?_, fun _ => rfl⟩
          rcases htp with h0 | ⟨h1, hge⟩
          · omega
          · exact (htip ⟨by omega, hge⟩).elim
        · have hsub : m = 0 → 2 * i0 < nd := fun hm0 => by
            by_contra hge; exact htip ⟨hm0, by omega⟩
          rw [Nat.add_sub_cancel] at hq
          obtain ⟨j, i, n, a, b, hat, hq_eq, hj1, htp, hnt⟩ :=
            fit_shape_qs hnd_even m (d + 1) (2 * i0) La hsub (by simpa only [Nat.add_sub_cancel] using hfit.2.2.2.1) q hq
          exact ⟨j, i, n, a, b, Or.inr (Or.inl (by simpa only [Nat.add_sub_cancel] using hat)), hq_eq, hj1, htp, hnt⟩
        · have hsub : m = 0 → 2 * i0 + 1 < nd := fun hm0 => by
            have hlt : 2 * i0 < nd := by by_contra hge; exact htip ⟨hm0, by omega⟩
            omega
          rw [Nat.add_sub_cancel] at hq
          obtain ⟨j, i, n, a, b, hat, hq_eq, hj1, htp, hnt⟩ :=
            fit_shape_qs hnd_even m (d + 1) (2 * i0 + 1) Lb hsub (by simpa only [Nat.add_sub_cancel] using hfit.2.2.2.2) q hq
          exact ⟨j, i, n, a, b, Or.inr (Or.inr (by simpa only [Nat.add_sub_cancel] using hat)), hq_eq, hj1, htp, hnt⟩

private theorem deep_half_even (l : Fin 4) : deep l.val / 2 % 2 = 0 := by fin_cases l <;> decide
private theorem deep_le_N (l : Fin 4) : deep l.val ≤ N l.val := by fin_cases l <;> decide
private theorem shallow_top_N (l : Fin 4) : deep l.val + (2 ^ (ht l.val - 1) - deep l.val / 2) = N l.val := by
  fin_cases l <;> decide
theorem ht_ge_9 (l : Fin 4) : 9 ≤ ht l.val := by fin_cases l <;> decide

theorem srchRun_tip_nontip (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (q : Query) (hq : q ∈ (srchRun c l tr).2) :
    (∃ idx height salt ab,
      idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧
      q = asQuery (HT.parent l.val tr.val idx height salt ab) ∧
      (isTipParent l height idx →
        ∃ lf1 lf2, tipLeafPair l tr height idx = some (lf1, lf2) ∧
          ab = (leafVal c ⟨l, tr, lf1⟩, leafVal c ⟨l, tr, lf2⟩)) ∧
      (¬ isTipParent l height idx → salt = 0)) ∨
    (∃ (hl : l.val < 3) (p : Pos) (ab : Node × Node),
      HT.tree p l.val = tr.val ∧ q = asQuery (HT.wordBlock p (l.val + 1) 0 ab)) := by
  set p := posOf l tr ⟨0, N_pos l⟩
  set ctx := context p l.val (leafList c l tr)
  have htr : HT.tree p l.val = tr.val := tree_posOf l tr ⟨0, N_pos l⟩
  have hwf := okb_sound (Budget.wellformed l.val l.isLt).1
  have hfits : Fits (treeShape l.val) (ht l.val) := hwf.1
  have hht_le : ht l.val ≤ 10 := treeShape_ht l
  have hht9 : 9 ≤ ht l.val := ht_ge_9 l
  have hshape_eq : treeShape l.val = shape l.val (deep l.val / 2) (ht l.val - 1) 0 0 := by
    unfold treeShape; rfl
  have hsub_from_Fit : ∀ (h0 : Hash) (c' : Ctx) (hlv : c'.lv = ctx.lv)
      (hask_lt : ∀ j i n a b, j < ht l.val → c'.ask j i n a b = ctx.ask j i n a b)
      (b : Nat) (tl tr' : Tr) (La Lb : Lt),
      treeShape l.val = .join b (if l.val < 3 then mT l.val else 1) tl tr' →
      Fit h0 c' tl (ht l.val - 1) 0 La →
      Fit h0 c' tr' (ht l.val - 1) 1 Lb →
      (q ∈ La.qs c' (ht l.val - 1) 0 ∨ q ∈ Lb.qs c' (ht l.val - 1) 1) →
      ∃ idx height salt ab,
        idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧
        q = asQuery (HT.parent l.val tr.val idx height salt ab) ∧
        (isTipParent l height idx →
          ∃ lf1 lf2, tipLeafPair l tr height idx = some (lf1, lf2) ∧
            ab = (leafVal c ⟨l, tr, lf1⟩, leafVal c ⟨l, tr, lf2⟩)) ∧
        (¬ isTipParent l height idx → salt = 0) := by
    intro h0 c' hlv hask_lt b tl tr' La Lb hsh hfitL hfitR hmem
    have hsh_sub : shape l.val (deep l.val / 2) (ht l.val - 1) 0 0 =
        .join b (if l.val < 3 then mT l.val else 1) tl tr' := hshape_eq.symm.trans hsh
    have hshape_step : ∀ (m : Nat),
        shape l.val (deep l.val / 2) (m + 1) 0 0 =
          .join b (if l.val < 3 then mT l.val else 1) tl tr' →
        tl = shape l.val (deep l.val / 2) m 1 0 ∧ tr' = shape l.val (deep l.val / 2) m 1 1 := by
      intro m heq
      unfold shape at heq
      by_cases hc : m = 0 ∧ deep l.val / 2 ≤ 2 * 0
      · rw [if_pos hc] at heq; cases heq
      · rw [if_neg hc] at heq
        injection heq with _ _ h1 h2
        exact ⟨h1.symm, h2.symm⟩
    have hht_eq1 : ht l.val - 2 + 1 = ht l.val - 1 := by omega
    obtain ⟨htl, htr'⟩ := hshape_step (ht l.val - 2) (by rwa [hht_eq1])
    have hfits_j : Fits (.join b (if l.val < 3 then mT l.val else 1) tl tr') (ht l.val) := by
      rwa [← hsh]
    have hq_ex : ∃ j i n a b,
        At (treeShape l.val) (ht l.val) 0 j i n ∧ j < ht l.val ∧
        q = c'.ask j i n a b ∧
        (j = 1 → i < deep l.val / 2) ∧
        (isTipParent l (j - 1) i → (a, b) = c'.lv j i) ∧
        (¬ isTipParent l (j - 1) i → n = 0) := by
      rcases hmem with hmem | hmem
      · rw [← hht_eq1] at hmem
        obtain ⟨j, i, n, a, b, hat, hq_eq, hj1, htp, hnt⟩ :=
          fit_shape_qs (deep_half_even l) (ht l.val - 2) 1 0 La (fun hm0 => by omega)
            (by rwa [← htl, hht_eq1]) q hmem
        have hat_tl : At tl (ht l.val - 1) 0 j i n := by rwa [htl, ← hht_eq1]
        have hat_top : At (treeShape l.val) (ht l.val) 0 j i n := by
          rw [hsh]; exact Or.inr (Or.inl hat_tl)
        have hj_lt : j < ht l.val := by have := (At.anc hfits_j.2.1 hat_tl).1; omega
        exact ⟨j, i, n, a, b, hat_top, hj_lt, hq_eq, hj1, htp, hnt⟩
      · rw [← hht_eq1] at hmem
        obtain ⟨j, i, n, a, b, hat, hq_eq, hj1, htp, hnt⟩ :=
          fit_shape_qs (deep_half_even l) (ht l.val - 2) 1 1 Lb (fun hm0 => by omega)
            (by rwa [← htr', hht_eq1]) q hmem
        have hat_tr : At tr' (ht l.val - 1) 1 j i n := by rwa [htr', ← hht_eq1]
        have hat_top : At (treeShape l.val) (ht l.val) 0 j i n := by
          rw [hsh]; exact Or.inr (Or.inr hat_tr)
        have hj_lt : j < ht l.val := by have := (At.anc hfits_j.2.2 hat_tr).1; omega
        exact ⟨j, i, n, a, b, hat_top, hj_lt, hq_eq, hj1, htp, hnt⟩
    obtain ⟨j, i, n, a, b, hat, hj_lt, hq_eq, hj1, htp, hnt⟩ := hq_ex
    have ⟨hj_ge1, hn128, _⟩ := hwf.2.2.2 0 j i n hat
    have ⟨_, hi_div⟩ := hat.anc hfits
    have hi_lt_pow : i < 2 ^ (ht l.val - j) := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hi_div
    have hpow1024 : 2 ^ (ht l.val - j) ≤ 1024 :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show ht l.val - j ≤ 10 by omega)).trans (by decide)
    have hq_par : q = asQuery (HT.parent l.val tr.val i (j - 1) n (a, b)) := by
      rw [hq_eq, hask_lt j i n a b hj_lt]; simp only [ctx, context, htr]
    refine ⟨i, j - 1, n, (a, b), lt_of_lt_of_le hi_lt_pow hpow1024, by omega, hn128, hq_par, ?_, hnt⟩
    intro his
    have hab := htp his
    rw [hlv] at hab
    have hltN : leafAt l.val (j - 1) (2 * i) < N l.val ∧ leafAt l.val (j - 1) (2 * i + 1) < N l.val := by
      unfold isTipParent at his
      rcases his with h0 | ⟨h1, hge⟩
      · have hj1_i : i < deep l.val / 2 := hj1 (by omega)
        have hdn := deep_le_N l
        unfold leafAt; rw [if_pos h0, if_pos h0]; omega
      · have hi_pow2 : i < 2 ^ (ht l.val - 2) := by
          have : ht l.val - j = ht l.val - 2 := by omega
          rwa [this] at hi_lt_pow
        have h2pow : 2 * 2 ^ (ht l.val - 2) = 2 ^ (ht l.val - 1) := by
          rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
        have hstN := shallow_top_N l
        unfold leafAt; rw [if_neg (by omega), if_neg (by omega)]; omega
    refine ⟨⟨leafAt l.val (j - 1) (2 * i), hltN.1⟩, ⟨leafAt l.val (j - 1) (2 * i + 1), hltN.2⟩, ?_, ?_⟩
    · unfold tipLeafPair; dsimp only; rw [dif_pos hltN]
    · rw [hab]; simp only [ctx, context]
      rw [leafList_getD c l tr ⟨leafAt l.val (j - 1) (2 * i), hltN.1⟩,
          leafList_getD c l tr ⟨leafAt l.val (j - 1) (2 * i + 1), hltN.2⟩]
  obtain ⟨b, tl, tr', hsh⟩ := treeShape_join l
  by_cases hl : l.val < 3
  · have hnd_h : ∀ h : Hash, (asked h (srchProg0 c l tr)).Nodup := by
      intro h
      simp only [srchProg0, if_pos hl, hsh]
      exact fullU_nodup h (up ctx p l.val) (judge (l.val + 1) 0) b (mT l.val) tl tr' (ht l.val)
        (by have := Budget.up_inj p l.val hl (leafList c l tr); rwa [hsh, if_pos hl] at this)
        (by rwa [hsh, if_pos hl] at hfits)
    obtain ⟨h0, _, _, hask, _⟩ :=
      hash_of_stream (f := srchStream c l tr) (srchProg0 c l tr) 0 (fun _ => none)
        (fun h _ => ⟨hnd_h h, fun _ _ => rfl⟩)
    unfold srchRun at hq; rw [← hask] at hq
    simp only [srchProg0, if_pos hl, hsh] at hq
    obtain ⟨qsL, qsR, offs, hL, hR, hperm, _, _, _, _⟩ :=
      fullU_log h0 (up ctx p l.val) (judge (l.val + 1) 0) b (mT l.val) tl tr' (ht l.val)
    rcases List.mem_append.1 (hperm.mem_iff.1 hq) with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · left; exact hsub_from_Fit h0 (up ctx p l.val) rfl
          (fun j i n a b hj => by simp [up, Nat.ne_of_lt hj]) b tl tr' _ _ hsh
          (fit_Lx h0 _ _ _ _) (fit_Lx h0 _ _ _ _) (Or.inl (hL.1 _ hm))
      · left; exact hsub_from_Fit h0 (up ctx p l.val) rfl
          (fun j i n a b hj => by simp [up, Nat.ne_of_lt hj]) b tl tr' _ _ hsh
          (fit_Lx h0 _ _ _ _) (fit_Lx h0 _ _ _ _) (Or.inr (hR.1 _ hm))
    · right
      obtain ⟨ab, _, rfl⟩ := List.mem_map.1 hm
      exact ⟨hl, p, ab, htr, by simp [up]⟩
  · have hl3 : l.val = 3 := by have := l.isLt; omega
    have hnd_h : ∀ h : Hash, (asked h (srchProg0 c l tr)).Nodup := by
      intro h
      simp only [srchProg0, if_neg hl]
      exact search2_nodup h ctx (treeShape 3) (ht 3)
        (by
          have hinj := Budget.context_inj p 3 (by decide) (leafList c l tr)
          have ectx : ctx = context p 3 (leafList c l tr) := by simp only [ctx, hl3]
          rwa [ectx])
        (by rw [← hl3]; exact hfits)
    obtain ⟨h0, _, _, hask, _⟩ :=
      hash_of_stream (f := srchStream c l tr) (srchProg0 c l tr) 0 (fun _ => none)
        (fun h _ => ⟨hnd_h h, fun _ _ => rfl⟩)
    unfold srchRun at hq; rw [← hask] at hq
    simp only [srchProg0, if_neg hl] at hq
    rw [← hl3] at hq
    have hsh3 : treeShape l.val = .join b 1 tl tr' := by simpa only [if_neg hl] using hsh
    rw [hsh3] at hq
    obtain ⟨La, Lb, hperm, hfitL, hfitR, _⟩ := search2_log h0 ctx b 1 tl tr' (ht l.val)
    rcases List.mem_append.1 (hperm.mem_iff.1 hq) with hm | hm
    · left; exact hsub_from_Fit h0 ctx rfl (fun _ _ _ _ _ _ => rfl) b tl tr' La Lb hsh hfitL hfitR (Or.inl hm)
    · left; exact hsub_from_Fit h0 ctx rfl (fun _ _ _ _ _ _ => rfl) b tl tr' La Lb hsh hfitL hfitR (Or.inr hm)


end

end ShrincsGolfCandidate.Match.Tapered.Comparison
