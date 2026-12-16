import ComparisonShiftAct

/-!
# Shift-Symmetry Bounds for Hypertree Search Streams (`ComparisonShift.lean`)

Lightweight shift-symmetry proof (imports ONLY `ComparisonShiftAct`, RSS ~3.2 GiB).
Proves `srch_nontip_shift_bound` and `root_early_shift_bound` over `runS'`,
decoupled from `ComparisonPlan` / `ComparisonStream`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769 (Tr VT Ctx agree searchM fullU)
open ShrincsGolfCandidate.S2795.Red.Gen (unif prob_unif)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

private theorem treeShape_join' (l : Fin 4) :
    ∃ b tl tr, treeShape l.val = .join b (if l.val < 3 then mT l.val else 1) tl tr := by
  fin_cases l <;> exact ⟨_, _, _, rfl⟩

attribute [local irreducible] treeShape leafList srchCap encode packHT packFts

section

def extFin' {n : Nat} (f : Fin n → Answer) (i : Nat) : Answer :=
  if h : i < n then f ⟨i, h⟩ else 0

private def actFin (l : Fin 4) (tr : Fin (treeCount l.val)) (c0 : HTab)
    (k0 i0 : Nat) (SL SR : NodeShift) (X : Fin (srchCap l.val) → Answer) :
    Fin (srchCap l.val) → Answer :=
  let qs := (runS' (extFin' X) (srchProg0 c0 l tr) 0).2
  fun j =>
    match qs[j.val]? with
    | some q => mkAct l tr k0 i0 SL SR q (X j)
    | none => X j

private theorem srchProg0_act {c0 : HTab} {l : Fin 4} {tr : Fin (treeCount l.val)}
    (hlen_cap : ∀ X : Fin (srchCap l.val) → Answer,
      (runS' (extFin' X) (srchProg0 c0 l tr) 0).2.length ≤ srchCap l.val)
    {k0 i0 : Nat} (hk0 : 2 ≤ k0) (hk0_le : k0 ≤ ht l.val)
    (hi0_lt : i0 < 1024) (hi0_top : k0 = ht l.val → i0 = 0)
    (hnot_tip : k0 < ht l.val → ¬ (k0 - 1 = 0 ∨ (k0 - 1 = 1 ∧ deep l.val / 2 ≤ 2 * i0)))
    {SL SR : NodeShift}
    (hagree : ∀ b, (k0 < ht l.val ∨ l.val < 3 → b ≤ 9) → b ≤ 19 →
      ∀ x y, agree b (SL.ψ x) (SR.ψ y) = agree b x y)
    (X : Fin (srchCap l.val) → Answer) :
    let p0 := posOf l tr ⟨0, N_pos l⟩
    let c := if l.val < 3 then up (context p0 l.val (leafList c0 l tr)) p0 l.val
             else context p0 l.val (leafList c0 l tr)
    let r1 := runS' (extFin' X) (srchProg0 c0 l tr) 0
    let r2 := runS' (extFin' (actFin l tr c0 k0 i0 SL SR X)) (srchProg0 c0 l tr) 0
    Option.Rel (fun p q =>
      q.1.val = nodeFn k0 i0 SL SR (ht l.val - 1) 0 p.1.val ∧
      q.2.val = nodeFn k0 i0 SL SR (ht l.val - 1) 1 p.2.val) r1.1 r2.1 ∧
    List.Forall₂ (QRel c k0 i0 SL SR) r1.2 r2.2 := by
  intro p0 c r1 r2
  have hchk := checkTree_ok l
  have hok := treeShiftOk_of_check (l := l) (tr := tr) (leaves := leafList c0 l tr)
    hk0 hk0_le hi0_lt hi0_top hnot_tip hagree (treeShape l.val) (ht l.val) 0 hchk
  have heq_stream : runS' (extFin' (actFin l tr c0 k0 i0 SL SR X)) (srchProg0 c0 l tr) 0 =
      runS' (mapStream (mkAct l tr k0 i0 SL SR) r1.2 (extFin' X) 0) (srchProg0 c0 l tr) 0 := by
    have hlen_r2 : r2.2.length ≤ srchCap l.val := hlen_cap _
    refine runS'_congr (srchProg0 c0 l tr) (fun j _ hj => ?_)
    rw [Nat.zero_add] at hj
    have hj_cap : j < srchCap l.val := lt_of_lt_of_le hj hlen_r2
    simp only [extFin', dif_pos hj_cap, actFin, mapStream, Nat.zero_le, Nat.sub_zero, true_and]
    by_cases hj1 : j < r1.2.length
    · rw [dif_pos hj1, List.getElem?_eq_getElem hj1]
    · rw [dif_neg hj1, List.getElem?_eq_none (Nat.le_of_not_lt hj1)]
  change Option.Rel _ r1.1 r2.1 ∧ List.Forall₂ (QRel c k0 i0 SL SR) r1.2 r2.2
  dsimp only [r2]
  rw [heq_stream]
  obtain ⟨b, tl, tr', hsh⟩ := treeShape_join' l
  by_cases hl3 : l.val < 3
  · rw [if_pos hl3] at hsh
    have hok' : TreeShiftOk c (mkAct l tr k0 i0 SL SR) k0 i0 SL SR (.join b (mT l.val) tl tr') (ht l.val) 0 := by
      rwa [← hsh]
    have hprog : srchProg0 c0 l tr = fullU c (judge (l.val + 1) 0) (.join b (mT l.val) tl tr') (ht l.val) := by
      unfold srchProg0; simp only [c, p0, if_pos hl3, hsh]
    have hact_top : ∀ a b', mkAct l tr k0 i0 SL SR (c.ask (ht l.val) 0 0 a b') = id := by
      intro a b'; funext y
      have hq_wb : c.ask (ht l.val) 0 0 a b' = asQuery (HT.wordBlock p0 (l.val + 1) 0 (a, b')) := by
        simp [c, hl3, up]
      rw [hq_wb]; unfold mkAct
      rw [isNodeTag7_wordBlock, isNodeTag7_wordBlock]; rfl
    have ha := fullU_act (A := judge (l.val + 1) 0) hk0 hok' hact_top (extFin' X) 0
    dsimp only [r1]; rw [hprog]; exact ha
  · rw [if_neg hl3] at hsh
    have hl_eq3 : l.val = 3 := by have := l.isLt; omega
    have hok' : TreeShiftOk c (mkAct l tr k0 i0 SL SR) k0 i0 SL SR (.join b 1 tl tr') (ht l.val) 0 := by
      rwa [← hsh]
    have hprog : srchProg0 c0 l tr = searchM c (.join b 1 tl tr') (ht l.val) := by
      unfold srchProg0; simp only [c, p0, if_neg hl3]; rw [← hl_eq3, hsh]
    have ha := searchM_act hk0 hok' (extFin' X) 0
    dsimp only [r1]; rw [hprog]; exact ha

private theorem actFin_inv {c0 : HTab} {l : Fin 4} {tr : Fin (treeCount l.val)}
    (hlen_cap : ∀ X : Fin (srchCap l.val) → Answer,
      (runS' (extFin' X) (srchProg0 c0 l tr) 0).2.length ≤ srchCap l.val)
    {k0 i0 : Nat} (hk0 : 2 ≤ k0) (hk0_le : k0 ≤ ht l.val)
    (hi0_lt : i0 < 1024) (hi0_top : k0 = ht l.val → i0 = 0)
    (hnot_tip : k0 < ht l.val → ¬ (k0 - 1 = 0 ∨ (k0 - 1 = 1 ∧ deep l.val / 2 ≤ 2 * i0)))
    {SL SR : NodeShift}
    (hagree : ∀ b, (k0 < ht l.val ∨ l.val < 3 → b ≤ 9) → b ≤ 19 →
      ∀ x y, agree b (SL.ψ x) (SR.ψ y) = agree b x y)
    (X : Fin (srchCap l.val) → Answer) :
    actFin l tr c0 k0 i0 SL.symm SR.symm (actFin l tr c0 k0 i0 SL SR X) = X := by
  obtain ⟨_, hqs⟩ := srchProg0_act hlen_cap hk0 hk0_le hi0_lt hi0_top hnot_tip hagree X
  funext j
  have hlen : (runS' (extFin' (actFin l tr c0 k0 i0 SL SR X)) (srchProg0 c0 l tr) 0).2.length =
      (runS' (extFin' X) (srchProg0 c0 l tr) 0).2.length := hqs.length_eq.symm
  change (match (runS' (extFin' (actFin l tr c0 k0 i0 SL SR X)) (srchProg0 c0 l tr) 0).2[j.val]? with
    | some q => mkAct l tr k0 i0 SL.symm SR.symm q (actFin l tr c0 k0 i0 SL SR X j)
    | none => actFin l tr c0 k0 i0 SL SR X j) = X j
  by_cases hj : j.val < (runS' (extFin' X) (srchProg0 c0 l tr) 0).2.length
  · have hj2 : j.val < (runS' (extFin' (actFin l tr c0 k0 i0 SL SR X)) (srchProg0 c0 l tr) 0).2.length := by omega
    rw [List.getElem?_eq_getElem hj2]
    dsimp only
    change mkAct l tr k0 i0 SL.symm SR.symm _
      (match (runS' (extFin' X) (srchProg0 c0 l tr) 0).2[j.val]? with
       | some q => mkAct l tr k0 i0 SL SR q (X j)
       | none => X j) = X j
    rw [List.getElem?_eq_getElem hj]
    dsimp only
    have hrel := (List.forall₂_iff_get.mp hqs).2 j.val hj hj2
    simp only [List.get_eq_getElem] at hrel
    have hL := qRel_preserves_isNodeTag7 (l := l) (tr := tr) (leaves := leafList c0 l tr)
      hk0 hk0_le hi0_lt hi0_top (k' := k0 - 1) (i' := 2 * i0) (by omega) hrel
    have hR := qRel_preserves_isNodeTag7 (l := l) (tr := tr) (leaves := leafList c0 l tr)
      hk0 hk0_le hi0_lt hi0_top (k' := k0 - 1) (i' := 2 * i0 + 1) (by omega) hrel
    unfold mkAct
    rw [hL, hR]
    split_ifs
    · exact SL.φ.symm_apply_apply (X j)
    · exact SR.φ.symm_apply_apply (X j)
    · rfl
  · have hj2 : ¬ j.val < (runS' (extFin' (actFin l tr c0 k0 i0 SL SR X)) (srchProg0 c0 l tr) 0).2.length := by omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hj2)]
    dsimp only
    change (match (runS' (extFin' X) (srchProg0 c0 l tr) 0).2[j.val]? with
      | some q => mkAct l tr k0 i0 SL SR q (X j)
      | none => X j) = X j
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]

/-- **Shift-Symmetry Theorem 1 (`srch_nontip_shift_bound`)**:
Discharges `IdealSpec.srch_nontip_bound` for all non-tip parent queries and `wordBlock` queries. -/
theorem srch_nontip_shift_bound (c0 : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) (q : Query)
    (hlen_cap : ∀ X : Fin (srchCap l.val) → Answer,
      (runS' (extFin' X) (srchProg0 c0 l tr) 0).2.length ≤ srchCap l.val)
    (hnontip_salt0 : ∀ (X : Fin (srchCap l.val) → Answer) (idx height salt : Nat) (ab : Node × Node),
      idx < 1024 → height + 1 < ht l.val → salt < 128 →
      ¬ (height = 0 ∨ (height = 1 ∧ deep l.val / 2 ≤ 2 * idx)) →
      asQuery (HT.parent l.val tr.val idx height salt ab) ∈ (runS' (extFin' X) (srchProg0 c0 l tr) 0).2 →
      salt = 0)
    (hq : (∃ idx height salt ab, idx < 1024 ∧ height + 1 < ht l.val ∧ salt < 128 ∧
            ¬ (height = 0 ∨ (height = 1 ∧ deep l.val / 2 ≤ 2 * idx)) ∧
            q = asQuery (HT.parent l.val tr.val idx height salt ab)) ∨
          (l.val < 3 ∧ ∃ p ab, HT.tree p l.val = tr.val ∧ q = asQuery (HT.wordBlock p (l.val + 1) 0 ab)))
    (X0 : Fin (srchCap l.val) → Answer) :
    let res := fun X : Fin (srchCap l.val) → Answer => runS' (extFin' X) (srchProg0 c0 l tr) 0
    let Ssub : (Fin (srchCap l.val) → Answer) → Prop := fun X =>
      if l.val < 3 then (res X).1.isSome = (res X0).1.isSome
      else (res X).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2)) =
           (res X0).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2))
    Pr[fun X => q ∈ (res X).2 | unif Ssub ⟨X0, by dsimp only [Ssub]; split_ifs <;> rfl⟩] ≤
      ((srchCap l.val ^ 2 : Nat) : ℝ≥0∞) / ((2 ^ 222 : Nat) : ℝ≥0∞) := by
  classical
  intro res Ssub
  let p0 := posOf l tr ⟨0, N_pos l⟩
  let c := if l.val < 3 then up (context p0 l.val (leafList c0 l tr)) p0 l.val
           else context p0 l.val (leafList c0 l tr)
  have hex : ∃ (k0 i0 : Nat), 2 ≤ k0 ∧ k0 ≤ ht l.val ∧ i0 < 1024 ∧ (k0 = ht l.val → i0 = 0) ∧
      (k0 < ht l.val ∨ l.val < 3) ∧
      (k0 < ht l.val → ¬ (k0 - 1 = 0 ∨ (k0 - 1 = 1 ∧ deep l.val / 2 ≤ 2 * i0))) ∧
      (∀ X : Fin (srchCap l.val) → Answer, ∀ q' ∈ (res X).2, q' = q → ∃ a b, q' = c.ask k0 i0 0 a b) := by
    rcases hq with ⟨idx, height, salt, ab, hidx, hht, hsalt, hnt, hq_eq⟩ | ⟨hl3, p, ab, htrp, hq_eq⟩
    · refine ⟨height + 1, idx, ?_, by omega, hidx, fun h => by omega, Or.inl (by omega),
        fun _ => by simpa only [Nat.add_sub_cancel] using hnt, ?_⟩
      · by_contra hlt; apply hnt; left; omega
      · intro X q' hmem hqq
        subst hqq
        have hsalt0 : salt = 0 := hnontip_salt0 X idx height salt ab hidx hht hsalt hnt (hq_eq ▸ hmem)
        subst hsalt0
        refine ⟨ab.1, ab.2, ?_⟩
        rw [hq_eq]
        have htr_p0 : HT.tree p0 l.val = tr.val := tree_posOf l tr ⟨0, N_pos l⟩
        dsimp only [c]; split_ifs
        · simp only [up, if_neg (by omega : height + 1 ≠ ht l.val), context, htr_p0, Nat.add_sub_cancel]
        · simp only [context, htr_p0, Nat.add_sub_cancel]
    · have hht2 : 2 ≤ ht l.val := by fin_cases l <;> decide
      refine ⟨ht l.val, 0, hht2, le_rfl, by decide, fun _ => rfl, Or.inr hl3, fun h => absurd h (Nat.lt_irrefl _), ?_⟩
      intro X q' _ hqq
      subst hqq
      refine ⟨ab.1, ab.2, ?_⟩
      rw [hq_eq, wordBlock_eq_of_tree_eq hl3 htrp]
      simp [c, hl3, up, p0]
  rcases hex with ⟨k0, i0, hk0, hk0_le, hi0_lt, hi0_top, hk0_or, hnt, hq_form⟩
  let ι := Fin (2 ^ 111) × Fin (2 ^ 111)
  let act : ι → (Fin (srchCap l.val) → Answer) → (Fin (srchCap l.val) → Answer) :=
    fun g X => actFin l tr c0 k0 i0 (shift111 g.1) (shift111 g.2) X
  let actInv : ι → (Fin (srchCap l.val) → Answer) → (Fin (srchCap l.val) → Answer) :=
    fun g X => actFin l tr c0 k0 i0 (shift111 g.1).symm (shift111 g.2).symm X
  have hagree : ∀ g : ι, ∀ b, (k0 < ht l.val ∨ l.val < 3 → b ≤ 9) → b ≤ 19 →
      ∀ x y, agree b ((shift111 g.1).ψ x) ((shift111 g.2).ψ y) = agree b x y :=
    fun g b hb9 _ x y => shift111_agree g.1 g.2 (hb9 hk0_or) x y
  have hagree_symm : ∀ g : ι, ∀ b, (k0 < ht l.val ∨ l.val < 3 → b ≤ 9) → b ≤ 19 →
      ∀ x y, agree b ((shift111 g.1).symm.ψ x) ((shift111 g.2).symm.ψ y) = agree b x y := by
    intro g b hb9 _ x y
    have := shift111_agree g.1 g.2 (hb9 hk0_or) ((shift111 g.1).symm.ψ x) ((shift111 g.2).symm.ψ y)
    change agree b ((shift111 g.1).ψ ((shift111 g.1).ψ.symm x)) ((shift111 g.2).ψ ((shift111 g.2).ψ.symm y)) = _ at this
    rw [(shift111 g.1).ψ.apply_symm_apply, (shift111 g.2).ψ.apply_symm_apply] at this
    exact this.symm
  have hS_pres : ∀ (SL SR : NodeShift),
      (∀ b, (k0 < ht l.val ∨ l.val < 3 → b ≤ 9) → b ≤ 19 → ∀ x y, agree b (SL.ψ x) (SR.ψ y) = agree b x y) →
      ∀ X, Ssub X → Ssub (actFin l tr c0 k0 i0 SL SR X) := by
    intro SL SR hag X hX
    obtain ⟨hopt, _⟩ := srchProg0_act hlen_cap hk0 hk0_le hi0_lt hi0_top hnt hag X
    dsimp only [Ssub] at hX ⊢
    by_cases hl3 : l.val < 3
    · rw [if_pos hl3] at hX ⊢
      rw [← hX]
      change Option.Rel _ (res X).1 (res (actFin l tr c0 k0 i0 SL SR X)).1 at hopt
      generalize (res X).1 = o1 at hopt ⊢
      generalize (res (actFin l tr c0 k0 i0 SL SR X)).1 = o2 at hopt ⊢
      cases hopt <;> rfl
    · rw [if_neg hl3] at hX ⊢
      have hk0_lt : k0 < ht l.val := hk0_or.resolve_right hl3
      rw [← hX]
      change Option.Rel _ (res X).1 (res (actFin l tr c0 k0 i0 SL SR X)).1 at hopt
      generalize (res X).1 = o1 at hopt ⊢
      generalize (res (actFin l tr c0 k0 i0 SL SR X)).1 = o2 at hopt ⊢
      cases hopt with
      | none => rfl
      | some hp =>
        simp only [Option.map_some]
        have hL : nodeFn k0 i0 SL SR (ht l.val - 1) 0 = id := by
          funext x; unfold nodeFn; rw [if_neg (by omega), if_neg (by omega)]
        have hR : nodeFn k0 i0 SL SR (ht l.val - 1) 1 = id := by
          funext x; unfold nodeFn; rw [if_neg (by omega), if_neg (by omega)]
        rw [hL, hR] at hp
        simp only [hp.1, hp.2, id_eq]
  have hcard_ι : Fintype.card ι = 2 ^ 222 := by
    rw [show Fintype.card ι = Fintype.card (Fin (2 ^ 111)) * Fintype.card (Fin (2 ^ 111)) from Fintype.card_prod _ _,
        Fintype.card_fin, ← Nat.pow_add]
  have hι_pos : 0 < Fintype.card ι := by rw [hcard_ι]; exact Nat.pow_pos (by decide)
  have hbound := double_count_unif hι_pos Ssub ⟨X0, by dsimp only [Ssub]; split_ifs <;> rfl⟩
    (fun X => q ∈ (res X).2) act actInv
    (fun g X => actFin_inv hlen_cap hk0 hk0_le hi0_lt hi0_top hnt (hagree g) X)
    (fun g X => by
      dsimp only [act, actInv]
      have := actFin_inv hlen_cap hk0 hk0_le hi0_lt hi0_top hnt (hagree_symm g) X
      simpa only [NodeShift.symm, Equiv.symm_symm] using this)
    (fun g X hX => hS_pres _ _ (hagree g) X hX)
    (fun g X hX => hS_pres _ _ (hagree_symm g) X hX)
    (srchCap l.val) (fun X _ => by
      let f : {g : ι // q ∈ (res (act g X)).2} → Fin (srchCap l.val) := fun x =>
        let hex := List.mem_iff_getElem.mp x.2
        ⟨Classical.choose hex, lt_of_lt_of_le (Classical.choose_spec hex).1 (hlen_cap (act x.1 X))⟩
      have hfinj : Function.Injective f := by
        rintro ⟨g1, hg1⟩ ⟨g2, hg2⟩ hfeq
        have hj_eq : Classical.choose (List.mem_iff_getElem.mp hg1) =
            Classical.choose (List.mem_iff_getElem.mp hg2) := congrArg Fin.val hfeq
        set j := Classical.choose (List.mem_iff_getElem.mp hg1)
        have hspec1 := Classical.choose_spec (List.mem_iff_getElem.mp hg1)
        have hspec2 := Classical.choose_spec (List.mem_iff_getElem.mp hg2)
        have hj1 : j < (res (act g1 X)).2.length := hspec1.1
        have h1 : (res (act g1 X)).2[j] = q := hspec1.2
        have hj2 : j < (res (act g2 X)).2.length := hj_eq ▸ hspec2.1
        have h2 : (res (act g2 X)).2[j] = q := by simpa only [hj_eq] using hspec2.2
        obtain ⟨_, hqs1⟩ := srchProg0_act hlen_cap hk0 hk0_le hi0_lt hi0_top hnt (hagree g1) X
        obtain ⟨_, hqs2⟩ := srchProg0_act hlen_cap hk0 hk0_le hi0_lt hi0_top hnt (hagree g2) X
        have hj_lt : j < (res X).2.length := by rw [hqs1.length_eq]; exact hj1
        have hr1 := (List.forall₂_iff_get.mp hqs1).2 j hj_lt hj1
        have hr2 := (List.forall₂_iff_get.mp hqs2).2 j hj_lt hj2
        dsimp only [res, act] at h1 h2
        simp only [List.get_eq_getElem, h1, h2] at hr1 hr2
        obtain ⟨aq, bq, hq_ask⟩ := hq_form (act g1 X) q hg1 rfl
        rcases hr1 with ⟨hq1, hno1⟩ | ⟨a1, b1, hx1, heq1⟩
        · exact absurd hq_ask (by rw [hq1]; exact hno1 aq bq)
        rcases hr2 with ⟨hq2, hno2⟩ | ⟨a2, b2, hx2, heq2⟩
        · exact absurd hx1 (hno2 a1 b1)
        obtain ⟨ha12, hb12⟩ := ask_inj_ab hk0 hk0_le hi0_lt hi0_top (hx1.symm.trans hx2)
        subst ha12; subst hb12
        obtain ⟨hL, hR⟩ := ask_inj_ab hk0 hk0_le hi0_lt hi0_top (heq1.symm.trans heq2)
        exact Subtype.ext (Prod.ext (shift111_inj a1 hL) (shift111_inj b1 hR))
      calc Nat.card {g : ι // q ∈ (res (act g X)).2}
          ≤ Nat.card (Fin (srchCap l.val)) := Nat.card_le_card_of_injective f hfinj
        _ = srchCap l.val := Nat.card_fin _)
  rw [hcard_ι] at hbound
  refine hbound.trans ?_
  have hsq : srchCap l.val ≤ srchCap l.val ^ 2 := by
    rw [sq]; exact Nat.le_mul_self _
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hsq) _

/-- General shift-symmetry bound for the top tree (abstract `lTop`, `trTop` so the kernel
never unfolds `treeShape 3`). -/
private theorem root_early_shift_bound_aux (c0 : HTab) (ab : Node × Node)
    (lTop : Fin 4) (trTop : Fin (treeCount lTop.val)) (hlTop : lTop.val = 3)
    (hlen_cap : ∀ X : Fin (srchCap lTop.val) → Answer,
      (runS' (extFin' X) (srchProg0 c0 lTop trTop) 0).2.length ≤ srchCap lTop.val)
    (X0 : Fin (srchCap lTop.val) → Answer) :
    let res := fun X : Fin (srchCap lTop.val) → Answer => runS' (extFin' X) (srchProg0 c0 lTop trTop) 0
    let Ssub : (Fin (srchCap lTop.val) → Answer) → Prop := fun X =>
      (res X).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2)) =
      (res X0).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2))
    Pr[fun X => ∃ pair, (res X).1 = some pair ∧ ab = nodes pair |
        unif Ssub ⟨X0, rfl⟩] ≤
      ((1 : Nat) : ℝ≥0∞) / (((2 ^ 101 / 154000) ^ 2 : Nat) : ℝ≥0∞) := by
  classical
  intro res Ssub
  let ι := Fin Q_TOP × Fin Q_TOP
  let k0 : Nat := ht lTop.val
  let i0 : Nat := 0
  have hk0 : 2 ≤ k0 := by dsimp only [k0]; rw [hlTop]; decide
  have hk0_le : k0 ≤ ht lTop.val := le_rfl
  have hi0_lt : i0 < 1024 := by decide
  have hi0_top : k0 = ht lTop.val → i0 = 0 := fun _ => rfl
  have hnt : k0 < ht lTop.val → ¬ (k0 - 1 = 0 ∨ (k0 - 1 = 1 ∧ deep lTop.val / 2 ≤ 2 * i0)) :=
    fun h => absurd h (Nat.lt_irrefl _)
  let act : ι → (Fin (srchCap lTop.val) → Answer) → (Fin (srchCap lTop.val) → Answer) :=
    fun g X => actFin lTop trTop c0 k0 i0 (rotTop g.1.val) (rotTop g.2.val) X
  let actInv : ι → (Fin (srchCap lTop.val) → Answer) → (Fin (srchCap lTop.val) → Answer) :=
    fun g X => actFin lTop trTop c0 k0 i0 (rotTop g.1.val).symm (rotTop g.2.val).symm X
  have hagree : ∀ g : ι, ∀ b, (k0 < ht lTop.val ∨ lTop.val < 3 → b ≤ 9) → b ≤ 19 →
      ∀ x y, agree b ((rotTop g.1.val).ψ x) ((rotTop g.2.val).ψ y) = agree b x y :=
    fun g b _ hb19 x y => rotTop_agree g.1.val g.2.val hb19 x y
  have hagree_symm : ∀ g : ι, ∀ b, (k0 < ht lTop.val ∨ lTop.val < 3 → b ≤ 9) → b ≤ 19 →
      ∀ x y, agree b ((rotTop g.1.val).symm.ψ x) ((rotTop g.2.val).symm.ψ y) = agree b x y := by
    intro g b _ hb19 x y
    have := rotTop_agree g.1.val g.2.val hb19 ((rotTop g.1.val).symm.ψ x) ((rotTop g.2.val).symm.ψ y)
    change agree b ((rotTop g.1.val).ψ ((rotTop g.1.val).ψ.symm x)) ((rotTop g.2.val).ψ ((rotTop g.2.val).ψ.symm y)) = _ at this
    rw [(rotTop g.1.val).ψ.apply_symm_apply, (rotTop g.2.val).ψ.apply_symm_apply] at this
    exact this.symm
  have htop_pres : ∀ (SL SR : NodeShift),
      (∀ x, (topStrip (SL.ψ x)).2 = (topStrip x).2) →
      (∀ x, (topStrip (SR.ψ x)).2 = (topStrip x).2) →
      (∀ b, (k0 < ht lTop.val ∨ lTop.val < 3 → b ≤ 9) → b ≤ 19 → ∀ x y, agree b (SL.ψ x) (SR.ψ y) = agree b x y) →
      ∀ X, Ssub X → Ssub (actFin lTop trTop c0 k0 i0 SL SR X) := by
    intro SL SR hL_ts hR_ts hag X hX
    obtain ⟨hopt, _⟩ := srchProg0_act hlen_cap hk0 hk0_le hi0_lt hi0_top hnt hag X
    dsimp only [Ssub] at hX ⊢
    rw [← hX]
    change Option.Rel _ (res X).1 (res (actFin lTop trTop c0 k0 i0 SL SR X)).1 at hopt
    generalize (res X).1 = o1 at hopt ⊢
    generalize (res (actFin lTop trTop c0 k0 i0 SL SR X)).1 = o2 at hopt ⊢
    cases hopt with
    | none => rfl
    | some hp =>
      have hL := nodeFn_child_left hk0 (show 1 ≤ k0 by omega) (i0 := 0) (i := 0) SL SR
      have hR := nodeFn_child_right hk0 (show 1 ≤ k0 by omega) (i0 := 0) (i := 0) SL SR
      simp only [Nat.mul_zero, Nat.zero_add, and_self, ↓reduceIte] at hL hR
      rw [hL, hR] at hp
      simp only [Option.map_some, hp.1, hp.2, hL_ts, hR_ts]
  have hts_symm : ∀ d x, (topStrip ((rotTop d).symm.ψ x)).2 = (topStrip x).2 := by
    intro d x
    have := rotTop_topStrip d ((rotTop d).symm.ψ x)
    change (topStrip ((rotTop d).ψ ((rotTop d).ψ.symm x))).2 = _ at this
    rw [(rotTop d).ψ.apply_symm_apply] at this
    exact this.symm
  have hcard : Fintype.card ι = (2 ^ 101 / 154000) ^ 2 := by
    rw [show Fintype.card ι = Fintype.card (Fin Q_TOP) * Fintype.card (Fin Q_TOP) from Fintype.card_prod _ _,
        Fintype.card_fin, ← sq]; rfl
  have hι_pos : 0 < Fintype.card ι := by rw [hcard]; exact Nat.pow_pos Q_TOP_pos
  have hbound := double_count_unif hι_pos Ssub ⟨X0, rfl⟩
    (fun X => ∃ pair, (res X).1 = some pair ∧ ab = nodes pair) act actInv
    (fun g X => actFin_inv hlen_cap hk0 hk0_le hi0_lt hi0_top hnt (hagree g) X)
    (fun g X => by
      dsimp only [act, actInv]
      have := actFin_inv hlen_cap hk0 hk0_le hi0_lt hi0_top hnt (hagree_symm g) X
      simpa only [NodeShift.symm, Equiv.symm_symm] using this)
    (fun g X hX => htop_pres _ _ (rotTop_topStrip g.1.val) (rotTop_topStrip g.2.val) (hagree g) X hX)
    (fun g X hX => htop_pres _ _ (hts_symm g.1.val) (hts_symm g.2.val) (hagree_symm g) X hX)
    1 (fun X _ => by
      have huniq : ∀ x y : {g : ι // ∃ pair, (res (act g X)).1 = some pair ∧ ab = nodes pair}, x = y := by
        rintro ⟨g1, p1, hp1, hab1⟩ ⟨g2, p2, hp2, hab2⟩
        obtain ⟨ho1, _⟩ := srchProg0_act hlen_cap hk0 hk0_le hi0_lt hi0_top hnt (hagree g1) X
        obtain ⟨ho2, _⟩ := srchProg0_act hlen_cap hk0 hk0_le hi0_lt hi0_top hnt (hagree g2) X
        cases hX : (res X).1 with
        | none => rw [hX, hp1] at ho1; cases ho1
        | some p0 =>
          rw [hX, hp1] at ho1; rw [hX, hp2] at ho2
          cases ho1 with
          | some h1 =>
            cases ho2 with
            | some h2 =>
              have hL1 := nodeFn_child_left hk0 (show 1 ≤ k0 by omega) (i0 := 0) (i := 0) (rotTop g1.1.val) (rotTop g1.2.val)
              have hR1 := nodeFn_child_right hk0 (show 1 ≤ k0 by omega) (i0 := 0) (i := 0) (rotTop g1.1.val) (rotTop g1.2.val)
              have hL2 := nodeFn_child_left hk0 (show 1 ≤ k0 by omega) (i0 := 0) (i := 0) (rotTop g2.1.val) (rotTop g2.2.val)
              have hR2 := nodeFn_child_right hk0 (show 1 ≤ k0 by omega) (i0 := 0) (i := 0) (rotTop g2.1.val) (rotTop g2.2.val)
              simp only [Nat.mul_zero, Nat.zero_add, and_self, ↓reduceIte] at hL1 hR1 hL2 hR2
              rw [hL1, hR1] at h1; rw [hL2, hR2] at h2
              have heq := hab1.symm.trans hab2
              unfold nodes at heq
              have he1 : p1.1.val = p2.1.val := congrArg Prod.fst heq
              have he2 : p1.2.val = p2.2.val := congrArg Prod.snd heq
              rw [h1.1, h2.1] at he1; rw [h1.2, h2.2] at he2
              exact Subtype.ext (Prod.ext (rotTop_inj p0.1.val he1) (rotTop_inj p0.2.val he2))
      calc Nat.card {g : ι // ∃ pair, (res (act g X)).1 = some pair ∧ ab = nodes pair}
          ≤ Nat.card (Fin 1) := Nat.card_le_card_of_injective (fun _ => (⟨0, by decide⟩ : Fin 1)) (fun a b _ => huniq a b)
        _ = 1 := Nat.card_fin 1)
  rwa [hcard] at hbound

/-- **Shift-Symmetry Theorem 2 (`root_early_shift_bound`)**:
Discharges `IdealSpec.root_early_bound` for the top tree `(⟨3, _⟩, ⟨0, _⟩)` via `rotTop`. -/
theorem root_early_shift_bound (c0 : HTab) (ab : Node × Node)
    (hlen_cap : ∀ X : Fin (srchCap 3) → Answer,
      (runS' (extFin' X) (srchProg0 c0 ⟨3, by decide⟩ ⟨0, by decide⟩) 0).2.length ≤ srchCap 3)
    (X0 : Fin (srchCap 3) → Answer) :
    let lTop : Fin 4 := ⟨3, by decide⟩
    let trTop : Fin (treeCount lTop.val) := ⟨0, by decide⟩
    let res := fun X : Fin (srchCap 3) → Answer => runS' (extFin' X) (srchProg0 c0 lTop trTop) 0
    let Ssub : (Fin (srchCap 3) → Answer) → Prop := fun X =>
      (res X).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2)) =
      (res X0).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2))
    Pr[fun X => ∃ pair, (res X).1 = some pair ∧ ab = nodes pair |
        unif Ssub ⟨X0, rfl⟩] ≤
      ((1 : Nat) : ℝ≥0∞) / (((2 ^ 101 / 154000) ^ 2 : Nat) : ℝ≥0∞) :=
  root_early_shift_bound_aux c0 ab ⟨3, by decide⟩ ⟨0, by decide⟩ rfl hlen_cap X0

end

#print axioms srch_nontip_shift_bound
#print axioms root_early_shift_bound

end ShrincsGolfCandidate.Match.Tapered.Comparison
