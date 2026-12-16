import ComparisonEvalLeaf

/-!
# Abstract evaluation of `attemptM` (`ComparisonEvalAttempt.lean`)

Proves `eval_attemptM_of` and `eval_attemptM_isRight_iff` parametrically over
an abstract `HtSpec c` and `AgreesHt seed c S h`, keeping RSS ~3.15 GiB.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769 (VT fullU)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape fullU leafList srchCap encode packHT packFts

/-- Pure specification of counter and upper-tree search outcomes for `c : HTab`. -/
structure HtSpec (c : HTab) where
  ctrRes : Pos → Option (Nat × List Nat)
  srchVal : (l : Fin 4) → Fin (treeCount l.val) → Option (VT × VT)
  signTreeOf : Pos → (l : Fin 4) → l.val < 3 → List Nat → Option (OpenLayer × List Nat)
  signTreeOf_isNone : ∀ p l hl ds,
    (signTreeOf p l hl ds).isNone =
      (srchVal l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩).isNone

/-- Oracle `h` agrees with `c` on FTS, HT leaves, counters, and `signTreeM`. -/
structure AgreesHt (seed : Seed) (c : HTab) (S : HtSpec c) (h : Hash) : Prop where
  agreesFts : AgreesFts seed c h
  agreesLeaf : AgreesLeaf seed c h
  eval_ctr : ∀ p,
    evalWithAnswerFn h (counterM p (sibLeaf0 c p) (ftsRoots c p)) = S.ctrRes p
  eval_signTree : ∀ p (l : Fin 4) (hl : l.val < 3) ds, DigitsLt l.val ds →
    evalWithAnswerFn h (signTreeM seed p l.val ds
      (sibLeafUp c l hl ⟨HT.tree p l.val, tree_lt_treeCount p l⟩)) =
    S.signTreeOf p l hl ds

noncomputable def attemptOf {c : HTab} (S : HtSpec c) (pair : VT × VT) (n : Nonce) (d : Digest) : Nat ⊕ Sig :=
  let p := d.1
  let f := ftsSignOf c d.route
  match S.ctrRes p with
  | none => .inl 0
  | some (ctr, ds) =>
    match S.signTreeOf p ⟨0, by decide⟩ (by decide) ds with
    | none => .inl 1
    | some (a, u) =>
      match S.signTreeOf p ⟨1, by decide⟩ (by decide) u with
      | none => .inl 2
      | some (b, v) =>
        match S.signTreeOf p ⟨2, by decide⟩ (by decide) v with
        | none => .inl 3
        | some (o2, z) =>
          let o := openTopOf c pair p z
          let hd : Header := (n.1, n.2, low (2 ^ 24) ctr)
          .inr (encode (hd, packFts f, packHT p a b o2 o))

private theorem signTree_next_valid (h : Hash) (seed : Seed) (p : Pos) (l : Nat) (ds : List Nat) (above : Node)
    {o : OpenLayer} {ys : List Nat}
    (e : evalWithAnswerFn h (signTreeM seed p l ds above) = some (o, ys)) :
    HT.validDigits (l + 1) ys = true := by
  rw [signTreeM, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  generalize eq : evalWithAnswerFn h (fullU ..) = out at e
  cases out with
  | none => cases e
  | some q =>
    obtain ⟨-, zs, hy, hok⟩ := SearchProof.up_good h _ p l _ q eq
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_ask, hy,
        Option.getD_some, Option.some.injEq, Prod.mk.injEq] at e
    exact e.2 ▸ hok

private theorem eval_sibling3_of (c : HTab) (h : Hash) (seed : Seed) (pair : VT × VT) (p : Pos) :
    evalWithAnswerFn h
      (siblingM seed ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair⟩ p 3) =
    sibLeafUp c ⟨2, by decide⟩ (by decide) ⟨HT.tree p 2, tree_lt_treeCount p ⟨2, by decide⟩⟩ := by
  rw [siblingM, if_pos rfl, evalWithAnswerFn_pure]
  have hsi : HT.leaf p 3 ^^^ 1 < N 3 := xor_one_lt_N l3 (leaf_lt_N p l3)
  have htr0 : (⟨HT.tree ⟨0, by decide⟩ l3.val, tree_lt_treeCount ⟨0, by decide⟩ l3⟩ : Fin (treeCount l3.val)) = tr3 :=
    Fin.ext (by decide)
  unfold leavesOf
  rw [List.getD_eq_getElem _ _ (by simp [hsi]), List.getElem_ofFn, ite_self, htr0]
  unfold leafOf sibLeafUp
  dsimp only
  have heq := tree_up_eq p 2 (by decide)
  have hN : 0 < N 3 := N_pos l3
  have hlf : HT.leaf p 3 < N 3 := leaf_lt_N p l3
  have hdiv : HT.tree p 2 / N 3 = HT.tree p 3 := by
    rw [heq, Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hlf, Nat.add_zero]
  have hmod : HT.tree p 2 % N 3 = HT.leaf p 3 := by
    rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlf]
  have htr_p : HT.tree p 3 = 0 := by
    have hlt : HT.tree p 3 < treeCount 3 := tree_lt_treeCount p l3
    have : treeCount 3 = 1 := rfl; omega
  refine congrArg (leafVal c) (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))
  · exact Fin.ext (by dsimp only; rw [hdiv, htr_p])
  · exact Fin.ext (by dsimp only; rw [hmod])

theorem eval_attemptM_of {seed : Seed} {c : HTab} {S : HtSpec c} {h : Hash}
    (hA : AgreesHt seed c S h) (pair : VT × VT) (n : Nonce) (d : Digest) :
    evalWithAnswerFn h
      (attemptM seed ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair⟩ n d) =
    attemptOf S pair n d := by
  rw [attemptM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
      eval_saveM_node0_of hA.agreesLeaf,
      eval_ftsSignM_of hA.agreesFts]
  have hctr_eq : evalWithAnswerFn h (counterM d.1 (sibLeaf0 c d.1) (ftsSignOf c d.route).roots) = S.ctrRes d.1 :=
    hA.eval_ctr d.1
  unfold attemptOf
  dsimp only
  cases hctr : S.ctrRes d.1 with
  | none =>
    rw [hctr_eq, hctr]; exact evalWithAnswerFn_pure _ _
  | some x =>
    rcases x with ⟨ctr, ds⟩
    rw [hctr_eq, hctr]
    dsimp only
    have hds_ok : DigitsLt 0 ds :=
      valid_digits_lt (counter_spec h d.1 (sibLeaf0 c d.1) (ftsRoots c d.1) (hctr_eq.trans hctr)).2.1
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, cached_eval,
        eval_saveM_node_up_of hA.agreesLeaf d.1 ⟨0, by decide⟩ (by decide)]
    have hst0 := hA.eval_signTree d.1 ⟨0, by decide⟩ (by decide) ds hds_ok
    dsimp only at hst0
    cases hs0 : S.signTreeOf d.1 ⟨0, by decide⟩ (by decide) ds with
    | none =>
      rw [hst0, hs0]; exact evalWithAnswerFn_pure _ _
    | some y0 =>
      rcases y0 with ⟨a, u⟩
      rw [hst0, hs0]
      dsimp only
      have hu_ok : DigitsLt 1 u :=
        valid_digits_lt (signTree_next_valid h seed d.1 0 ds _ (hst0.trans hs0))
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, cached_eval,
          eval_saveM_node_up_of hA.agreesLeaf d.1 ⟨1, by decide⟩ (by decide)]
      have hst1 := hA.eval_signTree d.1 ⟨1, by decide⟩ (by decide) u hu_ok
      dsimp only at hst1
      cases hs1 : S.signTreeOf d.1 ⟨1, by decide⟩ (by decide) u with
      | none =>
        rw [hst1, hs1]; exact evalWithAnswerFn_pure _ _
      | some y1 =>
        rcases y1 with ⟨b, v⟩
        rw [hst1, hs1]
        dsimp only
        have hv_ok : DigitsLt 2 v :=
          valid_digits_lt (signTree_next_valid h seed d.1 1 u _ (hst1.trans hs1))
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, cached_eval,
            eval_sibling3_of c h seed pair d.1]
        have hst2 := hA.eval_signTree d.1 ⟨2, by decide⟩ (by decide) v hv_ok
        dsimp only at hst2
        cases hs2 : S.signTreeOf d.1 ⟨2, by decide⟩ (by decide) v with
        | none =>
          rw [hst2, hs2]; exact evalWithAnswerFn_pure _ _
        | some y2 =>
          rcases y2 with ⟨o2, z⟩
          rw [hst2, hs2]
          dsimp only
          have hz_ok : DigitsLt 3 z :=
            valid_digits_lt (signTree_next_valid h seed d.1 2 v _ (hst2.trans hs2))
          rw [evalWithAnswerFn_bind, eval_openTopM_of hA.agreesLeaf pair d.1 z hz_ok]
          refine (evalWithAnswerFn_pure _ _).trans ?_
          rfl

/-- Layer failure status of `S` at position `p`. -/
def layerFailed {c : HTab} (S : HtSpec c) (p : Pos) : Fin 4 → Bool
  | ⟨0, _⟩ => (S.ctrRes p).isNone
  | ⟨1, _⟩ => (S.srchVal ⟨0, by decide⟩ ⟨HT.tree p 0, tree_lt_treeCount p ⟨0, by decide⟩⟩).isNone
  | ⟨2, _⟩ => (S.srchVal ⟨1, by decide⟩ ⟨HT.tree p 1, tree_lt_treeCount p ⟨1, by decide⟩⟩).isNone
  | ⟨3, _⟩ => (S.srchVal ⟨2, by decide⟩ ⟨HT.tree p 2, tree_lt_treeCount p ⟨2, by decide⟩⟩).isNone

theorem attemptOf_isRight_iff {c : HTab} (S : HtSpec c) (pair : VT × VT)
    (n : Nonce) (d : Digest) :
    (attemptOf S pair n d).isRight = true ↔ ∀ l : Fin 4, layerFailed S d.1 l = false := by
  unfold attemptOf
  dsimp only
  cases hc : S.ctrRes d.1 with
  | none =>
    simp only [Sum.isRight_inl, Bool.false_eq_true, false_iff, not_forall]
    exact ⟨⟨0, by decide⟩, by simp [layerFailed, hc]⟩
  | some x =>
    rcases x with ⟨ctr, ds⟩
    dsimp only
    have h0 := S.signTreeOf_isNone d.1 ⟨0, by decide⟩ (by decide) ds
    cases hs0 : S.signTreeOf d.1 ⟨0, by decide⟩ (by decide) ds with
    | none =>
      rw [hs0] at h0
      simp only [Sum.isRight_inl, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨⟨1, by decide⟩, by dsimp only [layerFailed]; rw [← h0]; decide⟩
    | some y0 =>
      rcases y0 with ⟨a, u⟩
      rw [hs0] at h0
      dsimp only
      have h1 := S.signTreeOf_isNone d.1 ⟨1, by decide⟩ (by decide) u
      cases hs1 : S.signTreeOf d.1 ⟨1, by decide⟩ (by decide) u with
      | none =>
        rw [hs1] at h1
        simp only [Sum.isRight_inl, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨⟨2, by decide⟩, by dsimp only [layerFailed]; rw [← h1]; decide⟩
      | some y1 =>
        rcases y1 with ⟨b, v⟩
        rw [hs1] at h1
        dsimp only
        have h2 := S.signTreeOf_isNone d.1 ⟨2, by decide⟩ (by decide) v
        cases hs2 : S.signTreeOf d.1 ⟨2, by decide⟩ (by decide) v with
        | none =>
          rw [hs2] at h2
          simp only [Sum.isRight_inl, Bool.false_eq_true, false_iff, not_forall]
          exact ⟨⟨3, by decide⟩, by dsimp only [layerFailed]; rw [← h2]; decide⟩
        | some y2 =>
          rw [hs2] at h2
          simp only [Sum.isRight_inr, true_iff]
          intro l; fin_cases l
          · simp [layerFailed, hc]
          · dsimp only [layerFailed]; exact h0.symm
          · dsimp only [layerFailed]; exact h1.symm
          · dsimp only [layerFailed]; exact h2.symm

#print axioms eval_attemptM_of
#print axioms attemptOf_isRight_iff

end ShrincsGolfCandidate.Match.Tapered.Comparison
