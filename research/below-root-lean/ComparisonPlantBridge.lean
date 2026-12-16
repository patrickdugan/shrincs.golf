import ComparisonPlantSpec
import ComparisonLazy

/-!
# Planted Lazy Oracle & Coupling Bridge (`ComparisonPlantBridge.lean`)

1. Instantiates `plantLazyOracle : LazyOracle plantIdealSpec` (`plantSrchAns` + `plantReplyOpt`)
   and proves `SeenEq` invariance (`replyOpt_seenEq`).
2. Proves `plant_agreesAll : AgreesAll plantIdealSpec plantLazyOracle seed (toIdeal c) g (plantH seed c g)`,
   connecting `ComparisonLazy.lazy_coupled` directly to `plantH seed c g`.
3. Proves `querySafe_toIdeal_to_htab` and `plantReplyOpt_toIdeal`, transferring
   `QuerySafe` and signing replies cleanly from `ofIdeal (toIdeal c)` to `c`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure
  (histAt onPath cut known knownRev covered covL)
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (VT grpLeaves grpCoefs nGrps startOf P_F)
open ShrincsGolfCandidate.S2795.Red.Gen (Plan)
open scoped ENNReal

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 2048

attribute [local irreducible] treeShape leafList srchCap srchVal encode packHT packFts

noncomputable section

/-! ### 1. `plantSrchAns` and `plantReplyOpt` -/

def plantSrchAns (ic : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val)) (q : Query) : Option Answer :=
  let c := ofIdeal ic
  let qs := (srchRun c l tr).2
  cif (q ∈ qs)
    (fun h =>
      let i : Fin (srchCap l.val) :=
        ⟨qs.idxOf q, lt_of_lt_of_le (List.idxOf_lt_length_iff.2 h) (srchRun_props c l tr).2.1⟩
      some (keyEnc c (.srch ⟨l, tr, i⟩) (c (.srch ⟨l, tr, i⟩))))
    (fun _ => none)

private theorem plantSrchAns_some_iff (ic : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val)) (q : Query) :
    (plantSrchAns ic l tr q).isSome ↔ q ∈ (srchRun (ofIdeal ic) l tr).2 := by
  unfold plantSrchAns
  rcases Classical.em (q ∈ (srchRun (ofIdeal ic) l tr).2) with h | h
  · rw [cif_pos h]; simp [h]
  · rw [cif_neg h]; simp [h]

private theorem plantSrchAns_dep (ic ic' : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (hl : ∀ i : Fin (N l.val), ic.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.1 ⟨l, tr, i⟩)
    (hsib : ∀ h : l.val < 3, sibLeafUp (ofIdeal ic) l h tr = sibLeafUp (ofIdeal ic') l h tr)
    (hs : ∀ i : Fin (srchCap l.val), ic.2.2.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.2.2.1 ⟨l, tr, i⟩)
    (q : Query) :
    plantSrchAns ic l tr q = plantSrchAns ic' l tr q := by
  have hrun : srchRun (ofIdeal ic) l tr = srchRun (ofIdeal ic') l tr :=
    srchRun_congr (ofIdeal ic) (ofIdeal ic') l tr hl hs
  unfold plantSrchAns
  rcases Classical.em (q ∈ (srchRun (ofIdeal ic') l tr).2) with h | h
  · have h1 : q ∈ (srchRun (ofIdeal ic) l tr).2 := hrun.symm ▸ h
    rw [cif_pos h1, cif_pos h]
    dsimp only; congr 1
    have hi_eq : (⟨(srchRun (ofIdeal ic) l tr).2.idxOf q,
        lt_of_lt_of_le (List.idxOf_lt_length_iff.2 h1) (srchRun_props (ofIdeal ic) l tr).2.1⟩ : Fin (srchCap l.val)) =
      ⟨(srchRun (ofIdeal ic') l tr).2.idxOf q,
        lt_of_lt_of_le (List.idxOf_lt_length_iff.2 h) (srchRun_props (ofIdeal ic') l tr).2.1⟩ :=
      Fin.ext (by dsimp only; rw [hrun])
    rw [hi_eq]
    have hval : ofIdeal ic (.srch ⟨l, tr, ⟨(srchRun (ofIdeal ic') l tr).2.idxOf q,
        lt_of_lt_of_le (List.idxOf_lt_length_iff.2 h) (srchRun_props (ofIdeal ic') l tr).2.1⟩⟩) =
      ofIdeal ic' (.srch ⟨l, tr, ⟨(srchRun (ofIdeal ic') l tr).2.idxOf q,
        lt_of_lt_of_le (List.idxOf_lt_length_iff.2 h) (srchRun_props (ofIdeal ic') l tr).2.1⟩⟩) := hs _
    rw [hval]
    unfold keyEnc
    dsimp only
    by_cases hlt3 : l.val < 3
    · rw [dif_pos hlt3, dif_pos hlt3, hrun, hsib hlt3]
    · rw [dif_neg hlt3, dif_neg hlt3]
  · have h1 : q ∉ (srchRun (ofIdeal ic) l tr).2 := by rwa [hrun]
    rw [cif_neg h1, cif_neg h]

private def replyOptOf (a : Option (VT × VT)) (f : VT × VT → Nat ⊕ Sig) : Option Sig :=
  match a with
  | none => none
  | some pair =>
    match f pair with
    | .inl _ => none
    | .inr sig => some sig

private theorem replyOptOf_congr {a1 a2 : Option (VT × VT)}
    {f1 f2 : VT × VT → Nat ⊕ Sig}
    (ha : a1 = a2) (hf : ∀ pair, a2 = some pair → f1 pair = f2 pair) :
    replyOptOf a1 f1 = replyOptOf a2 f2 := by
  subst ha
  cases a1 with
  | none => rfl
  | some pair => unfold replyOptOf; dsimp only; rw [hf pair rfl]

def plantReplyOpt (ic : IdealTab) (n : Nonce) (d : Digest) : Option Sig :=
  replyOptOf (srchVal (ofIdeal ic) l3 tr3) (fun pair => attemptOf (plantHtSpec (ofIdeal ic)) pair n d)

/-! ### 2. `SeenEq` Invariance of `plantReplyOpt` -/

private theorem seenEq_ftsIncVal {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq plantIdealSpec sd askedG ω0 ω) {d : Digest} (hd : d ∈ sd)
    (l : Nat) (hl : l < 49) :
    let n : Fin 49 := ⟨48 - l, by omega⟩
    have hs_lt : d.route.sibling l < width (49 - n.val) :=
      Nat.lt_of_lt_of_eq (d.route.sibling_lt l) (congrArg width (by dsimp only [n]; omega))
    ftsIncVal (ofIdeal ω.2.2) d.route.pos n ⟨d.route.sibling l, hs_lt⟩ (6 - (d.route.depth l).val) =
    ftsIncVal (ofIdeal ω0.2.2) d.route.pos n ⟨d.route.sibling l, hs_lt⟩ (6 - (d.route.depth l).val) := by
  intro n hs_lt
  have hrpos : d.route.pos = d.1 := by unfold Digest.route Route.ofRank; rfl
  have hr : d.route ∈ histAt sd d.1 := ⟨d.2, hd, rfl⟩
  have hdep_le : (d.route.depth l).val ≤ 6 := Nat.le_of_lt_succ (d.route.depth l).isLt
  have hgo : ∀ (nv : Nat) (hnv : nv < 49) (hn : nv = 48 - l)
      (i : Fin (width (49 - nv))) (hi : i.val = d.route.sibling l)
      (k : Nat) (hk : k = 6 - (d.route.depth l).val),
      ftsIncVal (ofIdeal ω.2.2) d.route.pos ⟨nv, hnv⟩ i k =
      ftsIncVal (ofIdeal ω0.2.2) d.route.pos ⟨nv, hnv⟩ i k := by
    intro nv hnv hn i hi k hk
    cases k with
    | zero =>
      cases nv with
      | zero =>
        unfold ftsIncVal ftsNode; dsimp only; simp only [ofIdeal_fts]
        have hl48 : l = 48 := by omega
        have hex : OutExposedFts sd (.bot d.route.pos ⟨i.val, lt_of_lt_of_le i.isLt (width_le_ring _)⟩) := by
          rw [hrpos]; right
          exact ⟨d.route, hr, by rw [hi, hl48], by change 6 ≤ (d.route.depth 48).val; rw [← hl48]; omega⟩
        rw [h.2.1 _ hex]
      | succ m =>
        unfold ftsIncVal ftsNode; dsimp only; simp only [ofIdeal_fts]
        have hml : 47 - m = l := by omega
        have hm48 : m ≠ 48 := by omega
        have hi' : i.val < width (48 - m) :=
          Nat.lt_of_lt_of_eq i.isLt (congrArg width (by omega : 49 - (m + 1) = 48 - m))
        have hex : OutExposedFts sd (.mrg d.route.pos ⟨m, by omega⟩ ⟨i.val, hi'⟩) := by
          rw [hrpos]; unfold OutExposedFts; dsimp only; rw [if_neg hm48]
          exact Or.inr ⟨d.route, hr, by rw [hi, hml], by change 6 ≤ (d.route.depth (47 - m)).val; rw [hml]; omega⟩
        rw [h.2.1 _ hex]
    | succ s =>
      unfold ftsIncVal; dsimp only
      have hs6 : s < 6 := by omega
      rw [dif_pos hs6, dif_pos hs6]
      unfold ftsNode; simp only [ofIdeal_fts]
      have hex : OutExposedFts sd (.inc d.route.pos ⟨nv, hnv⟩ i ⟨s, hs6⟩) := by
        rw [hrpos]; right
        refine ⟨d.route, hr, ?_, ?_⟩
        · dsimp only; rw [show 48 - nv = l by omega, hi]
        · change 5 - s ≤ (d.route.depth (48 - nv)).val; rw [show 48 - nv = l by omega]; omega
      rw [h.2.1 _ hex]
  exact hgo (48 - l) (by omega) rfl ⟨d.route.sibling l, hs_lt⟩ rfl (6 - (d.route.depth l).val) rfl

private theorem seenEq_ftsSignOf {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq plantIdealSpec sd askedG ω0 ω) {d : Digest} (hd : d ∈ sd) :
    ftsSignOf (ofIdeal ω.2.2) d.route = ftsSignOf (ofIdeal ω0.2.2) d.route := by
  have hrpos : d.route.pos = d.1 := by unfold Digest.route Route.ofRank; rfl
  have hr : d.route ∈ histAt sd d.1 := ⟨d.2, hd, rfl⟩
  have hroots : ftsRoots (ofIdeal ω.2.2) d.route.pos = ftsRoots (ofIdeal ω0.2.2) d.route.pos := by
    rw [hrpos]; exact seenEq_ftsRoots h ⟨d, hd, rfl⟩
  have hother : ftsNode (ofIdeal ω.2.2) (.mrg d.route.pos ⟨48, by decide⟩ ⟨(!d.route.root).toNat, by cases d.route.root <;> decide⟩) =
      ftsNode (ofIdeal ω0.2.2) (.mrg d.route.pos ⟨48, by decide⟩ ⟨(!d.route.root).toNat, by cases d.route.root <;> decide⟩) := by
    unfold ftsNode; simp only [ofIdeal_fts]
    have hex : OutExposedFts sd (.mrg d.route.pos ⟨48, by decide⟩ ⟨(!d.route.root).toNat, by cases d.route.root <;> decide⟩) := by
      simp [OutExposedFts, hrpos]; exact ⟨d.route, hr⟩
    rw [h.2.1 _ hex]
  have hproof : ftsOpeningOf (ofIdeal ω.2.2) d.route 49 = ftsOpeningOf (ofIdeal ω0.2.2) d.route 49 := by
    unfold ftsOpeningOf
    congr 1
    · set i : Fin RING_M := ⟨d.route.index 49, lt_of_lt_of_le (d.route.index_lt 49) (width_le_ring _)⟩
      have hdep_le : (d.route.depth 49).val ≤ 6 := Nat.le_of_lt_succ (d.route.depth 49).isLt
      have hterm : ∀ k, k = 6 - (d.route.depth 49).val →
          ftsTermVal (ofIdeal ω.2.2) d.route.pos i k = ftsTermVal (ofIdeal ω0.2.2) d.route.pos i k := by
        intro k hk
        cases k with
        | zero =>
          unfold ftsTermVal ftsSeedNode
          have hshe : SeedHalfExposed sd d.route.pos i := by
            rw [hrpos]; exact ⟨d.route, hr, rfl, by omega⟩
          have hsh := h.1 d.route.pos i hshe
          unfold getSeedHalf at hsh
          simp only [ofIdeal_fts]; exact congrArg (fun x : BitVec 128 => x.setWidth 129) hsh
        | succ s =>
          unfold ftsTermVal; dsimp only
          have hs6 : s < 6 := by omega
          rw [dif_pos hs6, dif_pos hs6]
          unfold ftsNode; simp only [ofIdeal_fts]
          have hex : OutExposedFts sd (.term d.route.pos i ⟨s, hs6⟩) := by
            rw [hrpos]; exact ⟨d.route, hr, rfl, by dsimp only; omega⟩
          rw [h.2.1 _ hex]
      exact hterm (6 - (d.route.depth 49).val) rfl
    · funext l
      split_ifs with hl
      · exact seenEq_ftsIncVal h hd l hl.2
      · rfl
  unfold ftsSignOf; rw [hroots, hother, hproof]

private theorem seenEq_chainNode_at_cut {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq plantIdealSpec sd askedG ω0 ω) {lf : LeafIdx} (hls : LeafSigned sd lf)
    {ds : List Nat} (hiw : issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd lf = some ds)
    (hval : HT.validDigits lf.1.val ds = true) (ci : Fin (L lf.1.val)) :
    chainNode (ofIdeal ω.2.2) lf ci (w lf.1.val - 1 - ds.getD ci.val 0) =
    chainNode (ofIdeal ω0.2.2) lf ci (w lf.1.val - 1 - ds.getD ci.val 0) := by
  have hd_lt : ds.getD ci.val 0 < w lf.1.val := valid_digits_lt hval ci.val
  have hdisc : UpperTree.disclosed (issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd lf) ci.val = ds.getD ci.val 0 := by
    rw [hiw]; rfl
  cases hk : w lf.1.val - 1 - ds.getD ci.val 0 with
  | zero =>
    have hw_pos : 0 < w lf.1.val - 1 := by rcases lf with ⟨l, _, _⟩; dsimp only; fin_cases l <;> decide
    unfold chainNode; rw [dif_pos hw_pos, dif_pos hw_pos]
    unfold chainInput; dsimp only
    rw [startOf_ofIdeal, startOf_ofIdeal]
    have hdisc_eq : UpperTree.disclosed (issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd lf) ci.val = w lf.1.val - 1 := by
      rw [hdisc]; omega
    exact congrArg (fun x : Fin P_F => BitVec.ofNat 129 x.val) (h.2.2.1 lf ci hls hdisc_eq)
  | succ s =>
    have hlt_w : s < w lf.1.val - 1 := by omega
    have hle_st : w lf.1.val - 1 - UpperTree.disclosed (issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd lf) ci.val ≤ s + 1 := by
      rw [hdisc]; omega
    have hch : ω.2.2.2.2.1 ⟨lf, ci, ⟨s, hlt_w⟩⟩ = ω0.2.2.2.2.1 ⟨lf, ci, ⟨s, hlt_w⟩⟩ :=
      h.2.2.2.1 lf ci ⟨s, hlt_w⟩ hls hle_st
    unfold chainNode
    by_cases hlt : s + 1 < w lf.1.val - 1
    · rw [dif_pos hlt, dif_pos hlt]
      unfold chainInput; dsimp only
      simp only [ofIdeal_chain, hch]
    · rw [dif_neg hlt, dif_neg hlt]
      have hs_eq : (⟨s, hlt_w⟩ : Fin (w lf.1.val - 1)) = ⟨w lf.1.val - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hs_eq] at hch
      unfold chainEnd; simp only [ofIdeal_chain, hch]

private theorem signTreeOf_wordAt (c : HTab) (p : Pos) (l : Fin 4) (hl : l.val < 3)
    (ds : List Nat) (o : OpenLayer) (ys : List Nat)
    (hs : signTreeOf c p l hl ds = some (o, ys)) :
    wordAt (plantHtSpec c) ⟨⟨l.val + 1, by omega⟩,
      ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
      ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ = some ys := by
  let l1 : Fin 4 := ⟨l.val + 1, by omega⟩
  let lf : LeafIdx := ⟨l1, ⟨HT.tree p l1.val, tree_lt_treeCount p l1⟩, ⟨HT.leaf p l1.val, leaf_lt_N p l1⟩⟩
  have htr_pos : HT.tree (posOf l1 lf.2.1 lf.2.2) l.val = HT.tree p l.val := by
    rw [tree_up_eq _ l.val hl, tree_up_eq p l.val hl, tree_posOf, leaf_posOf]
  unfold wordAt; rw [dif_neg (by dsimp only [lf, l1]; omega)]
  dsimp only [plantHtSpec]
  have hcongr : ∀ (l' : Fin 4) (hl' : l'.val < 3), l' = l →
      (signTreeOf c (posOf lf.1 lf.2.1 lf.2.2) l' hl' []).map Prod.snd = some ys := by
    intro l' hl' heq; subst heq
    unfold signTreeOf at hs ⊢; dsimp only at hs ⊢
    have htr_fin : (⟨HT.tree (posOf lf.1 lf.2.1 lf.2.2) l'.val, tree_lt_treeCount _ l'⟩ : Fin (treeCount l'.val)) =
        ⟨HT.tree p l'.val, tree_lt_treeCount p l'⟩ := Fin.ext htr_pos
    rw [htr_fin]
    cases hval : srchVal c l' ⟨HT.tree p l'.val, tree_lt_treeCount p l'⟩ with
    | none => rw [hval] at hs; cases hs
    | some q =>
      rw [hval] at hs; dsimp only at hs ⊢
      have hwb_eq : HT.wordBlock (posOf lf.1 lf.2.1 lf.2.2) (l'.val + 1) 0 (nodes q) =
          HT.wordBlock p (l'.val + 1) 0 (nodes q) := by
        unfold HT.wordBlock; rw [tree_posOf, leaf_posOf]
      rw [hwb_eq]
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      rfl
  exact hcongr ⟨lf.1.val - 1, by dsimp only [lf, l1]; omega⟩ (by dsimp only [lf, l1]; omega)
    (Fin.ext (by dsimp only [lf, l1]; omega))

private theorem seenEq_signTreeOf {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq plantIdealSpec sd askedG ω0 ω) {d : Digest} (hd : d ∈ sd)
    (l : Fin 4) (hl : l.val < 3) (ds : List Nat)
    (hiw : issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd
      ⟨l, ⟨HT.tree d.1 l.val, tree_lt_treeCount d.1 l⟩, ⟨HT.leaf d.1 l.val, leaf_lt_N d.1 l⟩⟩ = some ds)
    (hvd : HT.validDigits l.val ds = true) :
    signTreeOf (ofIdeal ω.2.2) d.1 l hl ds = signTreeOf (ofIdeal ω0.2.2) d.1 l hl ds := by
  let tr : Fin (treeCount l.val) := ⟨HT.tree d.1 l.val, tree_lt_treeCount d.1 l⟩
  let lf : LeafIdx := ⟨l, tr, ⟨HT.leaf d.1 l.val, leaf_lt_N d.1 l⟩⟩
  let sibLf : LeafIdx := ⟨l, tr, ⟨HT.leaf d.1 l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N d.1 l)⟩⟩
  have hpub : Pub sd l tr := ⟨d, hd, rfl⟩
  have hls : LeafSigned sd lf := ⟨d, hd, rfl, rfl⟩
  have hrun : srchRun (ofIdeal ω.2.2) l tr = srchRun (ofIdeal ω0.2.2) l tr :=
    srchRun_congr _ _ l tr (fun i => h.2.2.2.2.1 ⟨l, tr, i⟩ hpub) (h.2.2.2.2.2.2.2.1 l tr hpub)
  have hval : srchVal (ofIdeal ω.2.2) l tr = srchVal (ofIdeal ω0.2.2) l tr := by
    unfold srchVal; exact congrArg Prod.fst hrun
  have hst : srchStream (ofIdeal ω.2.2) l tr = srchStream (ofIdeal ω0.2.2) l tr := by
    funext i; unfold srchStream; split_ifs with hi
    · exact h.2.2.2.2.2.2.2.1 l tr hpub ⟨i, hi⟩
    · rfl
  unfold signTreeOf; dsimp only
  change (match srchVal (ofIdeal ω.2.2) l tr with | none => _ | some q => _) =
         (match srchVal (ofIdeal ω0.2.2) l tr with | none => _ | some q => _)
  rw [hval]
  cases srchVal (ofIdeal ω0.2.2) l tr with
  | none => rfl
  | some q =>
    dsimp only
    refine congrArg some (Prod.ext ?_ ?_)
    · refine congrArg₂ (fun s cs => OpenLayer.mk s (topPath d.1 l.val q).1 (topPath d.1 l.val q).2 cs) ?_ ?_
      · have hlt_sib : HT.leaf d.1 l.val ^^^ 1 < (leavesOf (ofIdeal ω.2.2) d.1 l ds).length := by
          simp [leavesOf, xor_one_lt_N l (leaf_lt_N d.1 l)]
        have hlt_sib0 : HT.leaf d.1 l.val ^^^ 1 < (leavesOf (ofIdeal ω0.2.2) d.1 l ds).length := by
          simp [leavesOf, xor_one_lt_N l (leaf_lt_N d.1 l)]
        rw [List.getD_eq_getElem _ _ hlt_sib, List.getD_eq_getElem _ _ hlt_sib0]
        simp only [leavesOf, List.getElem_ofFn, leafOf, leafVal, ofIdeal_leaf]
        exact congrArg (reduce merkleRadix) (h.2.2.2.2.1 sibLf hpub)
      · have hlt_l : HT.leaf d.1 l.val < (leavesOf (ofIdeal ω.2.2) d.1 l ds).length := by
          simp [leavesOf, leaf_lt_N d.1 l]
        have hlt_l0 : HT.leaf d.1 l.val < (leavesOf (ofIdeal ω0.2.2) d.1 l ds).length := by
          simp [leavesOf, leaf_lt_N d.1 l]
        rw [List.getD_eq_getElem _ _ hlt_l, List.getD_eq_getElem _ _ hlt_l0]
        simp only [leavesOf, List.getElem_ofFn, ↓reduceIte, leafOf, List.map_append, List.map_ofFn]
        have hcut_eq : ∀ ci : Fin (L l.val),
            (chainOf (ofIdeal ω.2.2) lf ds ci).cut = (chainOf (ofIdeal ω0.2.2) lf ds ci).cut := by
          intro ci
          unfold chainOf; dsimp only [lf]; rw [if_neg (by omega), if_neg (by omega)]
          exact seenEq_chainNode_at_cut h hls hiw hvd ci
        congr 1
        · exact congrArg List.ofFn (funext fun _ => hcut_eq _)
        · exact congrArg List.ofFn (funext fun _ => hcut_eq _)
    · unfold srchWordAns; rw [hst, hrun]

private theorem seenEq_openTopOf {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq plantIdealSpec sd askedG ω0 ω) {d : Digest} (hd : d ∈ sd)
    (pair : VT × VT) (z : List Nat)
    (hiw : issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd
      ⟨l3, ⟨HT.tree d.1 3, tree_lt_treeCount d.1 l3⟩, ⟨HT.leaf d.1 3, leaf_lt_N d.1 l3⟩⟩ = some z)
    (hvd : HT.validDigits 3 z = true) :
    openTopOf (ofIdeal ω.2.2) pair d.1 z = openTopOf (ofIdeal ω0.2.2) pair d.1 z := by
  have htr3 : tr3 = ⟨HT.tree d.1 3, tree_lt_treeCount d.1 l3⟩ := by
    apply Fin.ext; have h1 := tree_lt_treeCount d.1 l3; change 0 = HT.tree d.1 3; change HT.tree d.1 3 < 1 at h1; omega
  have hpub3 : Pub sd l3 tr3 := ⟨d, hd, htr3.symm ▸ rfl⟩
  let lf3 : LeafIdx := ⟨l3, ⟨HT.tree d.1 3, tree_lt_treeCount d.1 l3⟩, ⟨HT.leaf d.1 3, leaf_lt_N d.1 l3⟩⟩
  have hls3 : LeafSigned sd lf3 := ⟨d, hd, rfl, rfl⟩
  unfold openTopOf
  refine congrArg₂ (fun s cs => OpenLayer.mk s (topPath d.1 3 pair).1 (topPath d.1 3 pair).2 cs) ?_ ?_
  · unfold leafVal; simp only [ofIdeal_leaf]
    exact congrArg (reduce merkleRadix)
      (h.2.2.2.2.1 ⟨l3, tr3, ⟨HT.leaf d.1 3 ^^^ 1, xor_one_lt_N l3 (leaf_lt_N d.1 l3)⟩⟩ hpub3)
  · refine congrArg List.ofFn (funext fun ci => ?_)
    rw [htr3]
    exact seenEq_chainNode_at_cut h hls3 hiw hvd ci

/-- Abstract congruence for `attemptOf`, preventing kernel unfolding of `plantHtSpec`/`packHT`. -/
private theorem attemptOf_congr {c1 c2 : HTab} {S1 : HtSpec c1} {S2 : HtSpec c2}
    {pair : VT × VT} {n : Nonce} {d : Digest}
    (hfts : ftsSignOf c1 d.route = ftsSignOf c2 d.route)
    (hctr : S1.ctrRes d.1 = S2.ctrRes d.1)
    (hs0 : ∀ (l : Fin 4) (hl : l.val < 3), l.val = 0 → ∀ ctr ds, S2.ctrRes d.1 = some (ctr, ds) →
      S1.signTreeOf d.1 l hl ds = S2.signTreeOf d.1 l hl ds)
    (hs1 : ∀ (l0 l1 : Fin 4) (hl0 : l0.val < 3) (hl1 : l1.val < 3), l0.val = 0 → l1.val = 1 →
      ∀ ds a u, S2.signTreeOf d.1 l0 hl0 ds = some (a, u) →
      S1.signTreeOf d.1 l1 hl1 u = S2.signTreeOf d.1 l1 hl1 u)
    (hs2 : ∀ (l1 l2 : Fin 4) (hl1 : l1.val < 3) (hl2 : l2.val < 3), l1.val = 1 → l2.val = 2 →
      ∀ u b v, S2.signTreeOf d.1 l1 hl1 u = some (b, v) →
      S1.signTreeOf d.1 l2 hl2 v = S2.signTreeOf d.1 l2 hl2 v)
    (hot : ∀ (l2 : Fin 4) (hl2 : l2.val < 3), l2.val = 2 →
      ∀ v o2 z, S2.signTreeOf d.1 l2 hl2 v = some (o2, z) →
      openTopOf c1 pair d.1 z = openTopOf c2 pair d.1 z) :
    attemptOf S1 pair n d = attemptOf S2 pair n d := by
  unfold attemptOf; dsimp only
  rw [hfts, hctr]
  cases hc : S2.ctrRes d.1 with
  | none => rfl
  | some ctr_ds =>
    rcases ctr_ds with ⟨ctr, ds⟩
    dsimp only; rw [hs0 _ _ rfl ctr ds hc]
    cases h0 : S2.signTreeOf d.1 ⟨0, by decide⟩ (by decide) ds with
    | none => rfl
    | some au =>
      rcases au with ⟨a, u⟩
      dsimp only; rw [hs1 _ _ _ _ rfl rfl ds a u h0]
      cases h1 : S2.signTreeOf d.1 ⟨1, by decide⟩ (by decide) u with
      | none => rfl
      | some bv =>
        rcases bv with ⟨b, v⟩
        dsimp only; rw [hs2 _ _ _ _ rfl rfl u b v h1]
        cases h2 : S2.signTreeOf d.1 ⟨2, by decide⟩ (by decide) v with
        | none => rfl
        | some o2z =>
          rcases o2z with ⟨o2, z⟩
          dsimp only; rw [hot _ _ rfl v o2 z h2]

private theorem posOf_zero_tree_leaf (p : Pos) (l : Fin 4) (hl0 : l.val = 0) :
    posOf l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ ⟨HT.leaf p l.val, leaf_lt_N p l⟩ = p := by
  apply Fin.ext
  unfold posOf; dsimp only; rw [hl0]
  unfold HT.tree HT.leaf HT.span
  simp only [Nat.div_one, HT.span, Nat.one_mul, Nat.mul_one]
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem signTreeOf_wordAt_gen (c : HTab) (p : Pos) (l l' : Fin 4) (hl : l.val < 3)
    (hsucc : l'.val = l.val + 1) (ds : List Nat) (o : OpenLayer) (ys : List Nat)
    (hs : signTreeOf c p l hl ds = some (o, ys)) :
    wordAt (plantHtSpec c) ⟨l',
      ⟨HT.tree p l'.val, tree_lt_treeCount p l'⟩,
      ⟨HT.leaf p l'.val, leaf_lt_N p l'⟩⟩ = some ys := by
  have hgo : ∀ l1 : Fin 4, l1 = ⟨l.val + 1, by omega⟩ →
      wordAt (plantHtSpec c) ⟨l1, ⟨HT.tree p l1.val, tree_lt_treeCount p l1⟩,
        ⟨HT.leaf p l1.val, leaf_lt_N p l1⟩⟩ = some ys := by
    rintro l1 rfl; exact signTreeOf_wordAt c p l hl ds o ys hs
  exact hgo l' (Fin.ext hsucc)

private theorem plantReplyOpt_seenEq (sd : List Digest) (askedG : Finset Query) (ω0 ω : Ω)
    (x : Nonce) (d : Digest) (hd : d ∈ sd) (h : SeenEq plantIdealSpec sd askedG ω0 ω) :
    plantReplyOpt ω.2.2 x d = plantReplyOpt ω0.2.2 x d := by
  have htr3 : tr3 = ⟨HT.tree d.1 3, tree_lt_treeCount d.1 l3⟩ := by
    apply Fin.ext; have h1 := tree_lt_treeCount d.1 l3; change 0 = HT.tree d.1 3; change HT.tree d.1 3 < 1 at h1; omega
  have hpub3 : Pub sd l3 tr3 := ⟨d, hd, htr3.symm ▸ rfl⟩
  have hsrch3 : srchVal (ofIdeal ω.2.2) l3 tr3 = srchVal (ofIdeal ω0.2.2) l3 tr3 :=
    plantIdealSpec.srchVal_dep ω.2.2 ω0.2.2 l3 tr3 (h.2.2.2.2.2.2.2.1 l3 tr3 hpub3)
  refine replyOptOf_congr hsrch3 fun pair _ => ?_
  refine attemptOf_congr (seenEq_ftsSignOf h hd) (h.2.2.2.2.2.2.1 d.1 ⟨d, hd, rfl⟩).1
    (fun l hl hl0 ctr ds hc => ?_)
    (fun l0 l1 hl0 hl1 h0v h1v ds a u h0 => ?_)
    (fun l1 l2 hl1 hl2 h1v h2v u b v h1 => ?_)
    (fun l2 hl2 h2v v o2 z h2 => ?_)
  · let lf0 : LeafIdx := ⟨l, ⟨HT.tree d.1 l.val, tree_lt_treeCount d.1 l⟩,
      ⟨HT.leaf d.1 l.val, leaf_lt_N d.1 l⟩⟩
    have hw0 : wordAt (plantHtSpec (ofIdeal ω0.2.2)) lf0 = some ds := by
      unfold wordAt; rw [dif_pos hl0]
      have hpos0 : posOf lf0.1 lf0.2.1 lf0.2.2 = d.1 := posOf_zero_tree_leaf d.1 l hl0
      rw [hpos0, hc]; rfl
    have hiw0 : issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd lf0 = some ds := by
      unfold issuedWord; rw [if_pos ⟨d, hd, rfl, rfl⟩]; exact hw0
    exact seenEq_signTreeOf h hd l hl ds hiw0 (plantIdealSpec.word_valid ω0.2.2 lf0 ds hw0)
  · let lf1 : LeafIdx := ⟨l1, ⟨HT.tree d.1 l1.val, tree_lt_treeCount d.1 l1⟩,
      ⟨HT.leaf d.1 l1.val, leaf_lt_N d.1 l1⟩⟩
    have hw1 : wordAt (plantHtSpec (ofIdeal ω0.2.2)) lf1 = some u :=
      signTreeOf_wordAt_gen (ofIdeal ω0.2.2) d.1 l0 l1 hl0 (by omega) ds a u h0
    have hiw1 : issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd lf1 = some u := by
      unfold issuedWord; rw [if_pos ⟨d, hd, rfl, rfl⟩]; exact hw1
    exact seenEq_signTreeOf h hd l1 hl1 u hiw1 (plantIdealSpec.word_valid ω0.2.2 lf1 u hw1)
  · let lf2 : LeafIdx := ⟨l2, ⟨HT.tree d.1 l2.val, tree_lt_treeCount d.1 l2⟩,
      ⟨HT.leaf d.1 l2.val, leaf_lt_N d.1 l2⟩⟩
    have hw2 : wordAt (plantHtSpec (ofIdeal ω0.2.2)) lf2 = some v :=
      signTreeOf_wordAt_gen (ofIdeal ω0.2.2) d.1 l1 l2 hl1 (by omega) u b v h1
    have hiw2 : issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd lf2 = some v := by
      unfold issuedWord; rw [if_pos ⟨d, hd, rfl, rfl⟩]; exact hw2
    exact seenEq_signTreeOf h hd l2 hl2 v hiw2 (plantIdealSpec.word_valid ω0.2.2 lf2 v hw2)
  · let lf3 : LeafIdx := ⟨l3, ⟨HT.tree d.1 3, tree_lt_treeCount d.1 l3⟩,
      ⟨HT.leaf d.1 3, leaf_lt_N d.1 l3⟩⟩
    have hw3 : wordAt (plantHtSpec (ofIdeal ω0.2.2)) lf3 = some z :=
      signTreeOf_wordAt_gen (ofIdeal ω0.2.2) d.1 l2 l3 hl2 (by dsimp only [l3]; omega) v o2 z h2
    have hiw3 : issuedWord (plantHtSpec (ofIdeal ω0.2.2)) sd lf3 = some z := by
      unfold issuedWord; rw [if_pos ⟨d, hd, rfl, rfl⟩]; exact hw3
    exact seenEq_openTopOf h hd pair z hiw3 (plantIdealSpec.word_valid ω0.2.2 lf3 z hw3)

def plantLazyOracle : LazyOracle plantIdealSpec where
  srchAns := plantSrchAns
  srchAns_some_iff := plantSrchAns_some_iff
  srchAns_dep := plantSrchAns_dep
  replyOpt := plantReplyOpt
  replyOpt_seenEq := plantReplyOpt_seenEq

/-! ### 3. `plant_agreesAll` (Exact Agreement between Lazy Oracle and `plantH`) -/

private theorem ftsArgs_ofIdeal_toIdeal_indep (seed : Seed) (c : HTab) {k : FtsKey}
    (hne : ∀ p j, k ≠ .seed p j) :
    ftsArgs 0 (ofIdeal (toIdeal c)) k = ftsArgs seed c k := by
  cases k with
  | seed p j => exact absurd rfl (hne p j)
  | term _ _ st => cases st with | mk s _ => cases s <;> rfl
  | bot _ _ => rfl
  | inc _ n _ st => cases n with | mk nv _ => cases nv <;> cases st with | mk s _ => cases s <;> rfl
  | mrg _ _ _ => rfl

private theorem plantSrchAns_agrees (seed : Seed) (c : HTab) (g : Hash)
    (l : Fin 4) (tr : Fin (treeCount l.val)) (q : Query) (a : Answer)
    (h : plantSrchAns (toIdeal c) l tr q = some a) :
    plantH seed c g q = a := by
  unfold plantSrchAns at h
  rcases Classical.em (q ∈ (srchRun (ofIdeal (toIdeal c)) l tr).2) with hm | hm
  · rw [cif_pos hm, Option.some.injEq] at h
    have hrun := srchRun_ofIdeal_toIdeal c l tr
    have hm_c : q ∈ (srchRun c l tr).2 := hrun ▸ hm
    let i : Fin (srchCap l.val) :=
      ⟨(srchRun c l tr).2.idxOf q, lt_of_lt_of_le (List.idxOf_lt_length_iff.2 hm_c) (srchRun_props c l tr).2.1⟩
    have hloc : (plantPlan seed).loc c (.srch ⟨l, tr, i⟩) = some q := by
      change (srchRun c l tr).2[i.val]? = some q
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hm_c)]
      exact congrArg some (List.getElem_idxOf _)
    rw [plantH, (plantPlan seed).plant_some hloc, ← h]
    have hi_eq : (⟨(srchRun (ofIdeal (toIdeal c)) l tr).2.idxOf q,
        lt_of_lt_of_le (List.idxOf_lt_length_iff.2 hm) (srchRun_props (ofIdeal (toIdeal c)) l tr).2.1⟩ : Fin (srchCap l.val)) = i :=
      Fin.ext (by dsimp only [i]; rw [hrun])
    rw [hi_eq, ofIdeal_toIdeal_srch]
    unfold plantPlan keyEnc; dsimp only
    by_cases hlt3 : l.val < 3
    · rw [dif_pos hlt3, dif_pos hlt3, hrun]; rfl
    · rw [dif_neg hlt3, dif_neg hlt3]
  · rw [cif_neg hm] at h; cases h

private theorem topPair_eq_srchVal_bridge (c : HTab) : topPair c = srchVal c l3 tr3 := by
  have hcongr : ∀ (l1 l2 : Fin 4) (t1 : Fin (treeCount l1.val)) (t2 : Fin (treeCount l2.val)),
      l1 = l2 → HEq t1 t2 → srchVal c l1 t1 = srchVal c l2 t2 := by
    intro l1 l2 t1 t2 hl ht; subst hl; cases ht; rfl
  exact hcongr lTop l3 trTop tr3 (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))

private theorem wire_tag_64 (s : Site) (a b : Node) : (asQuery (wire s a b)).2.toNat % 256 = 64 := by
  unfold wire blockNum asQuery; dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega

private theorem plant_agrees_exposed1 (seed : Seed) (c : HTab) (g : Hash)
    (sd : List Digest) (q : Query) (a : Answer)
    (hex : exposed1Ans plantIdealSpec plantLazyOracle.srchAns sd (toIdeal c) q = some a) :
    plantH seed c g q = a := by
  unfold exposed1Ans at hex; dsimp only [plantIdealSpec, plantLazyOracle] at hex
  by_cases ht64 : q.2.toNat % 256 = 64
  · rw [if_pos ht64] at hex
    rcases Classical.em (∃ k : FtsKey, KeyExposedFts sd k ∧
        q = asQuery (wire k.site (ftsArgs 0 (ofIdeal (toIdeal c)) k).1 (ftsArgs 0 (ofIdeal (toIdeal c)) k).2)) with h0 | h0
    · rw [cif_pos h0, Option.some.injEq] at hex
      obtain ⟨hk_exp, hq_eq⟩ := h0.choose_spec
      have hloc : (plantPlan seed).loc c (.fts h0.choose) = some q := by
        change some (asQuery (wire h0.choose.site (ftsArgs seed c h0.choose).1 (ftsArgs seed c h0.choose).2)) = some q
        rw [← ftsArgs_ofIdeal_toIdeal_indep seed c (keyExposedFts_ne_seed hk_exp)]
        exact congrArg some hq_eq.symm
      rw [plantH, (plantPlan seed).plant_some hloc, ← hex]; rfl
    · rw [cif_neg h0] at hex; cases hex
  · rw [if_neg ht64] at hex
    by_cases ht5 : q.2.toNat % 256 = 5
    · rw [if_pos ht5] at hex
      rcases Classical.em (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
          KeyExposedHt (plantHtSpec (ofIdeal (toIdeal c))) sd (.chain ⟨lf, ci, st⟩) ∧
          q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
            (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds (ofIdeal (toIdeal c)) lf)
            (chainInput (ofIdeal (toIdeal c)) lf ci st))) with h0 | h0
      · rw [cif_pos h0, Option.some.injEq] at hex
        have hq_eq := h0.choose_spec.choose_spec.choose_spec.2
        have hloc : (plantPlan seed).loc c (.chain ⟨h0.choose, h0.choose_spec.choose, h0.choose_spec.choose_spec.choose⟩) = some q := by
          change some (asQuery (HT.step _ _ _ _ _ _)) = some q
          have hstep_eq : HT.step (posOf h0.choose.1 h0.choose.2.1 h0.choose.2.2) h0.choose.1.val
              h0.choose_spec.choose.val h0.choose_spec.choose_spec.choose.val
              (if h0.choose_spec.choose.val < L h0.choose.1.val - 3 then [] else nonAbsEnds c h0.choose)
              (chainInput c h0.choose h0.choose_spec.choose h0.choose_spec.choose_spec.choose) =
            HT.step (posOf h0.choose.1 h0.choose.2.1 h0.choose.2.2) h0.choose.1.val
              h0.choose_spec.choose.val h0.choose_spec.choose_spec.choose.val
              (if h0.choose_spec.choose.val < L h0.choose.1.val - 3 then [] else nonAbsEnds (ofIdeal (toIdeal c)) h0.choose)
              (chainInput (ofIdeal (toIdeal c)) h0.choose h0.choose_spec.choose h0.choose_spec.choose_spec.choose) := by
            rw [chainInput_ofIdeal_toIdeal]; rfl
          exact congrArg some ((congrArg asQuery hstep_eq).trans hq_eq.symm)
        rw [plantH, (plantPlan seed).plant_some hloc, ← hex]; rfl
      · rw [cif_neg h0] at hex; cases hex
    · rw [if_neg ht5] at hex
      by_cases ht6 : q.2.toNat % 256 = 6
      · rw [if_pos ht6] at hex
        rcases Classical.em (∃ lf : LeafIdx, LeafSigned sd lf ∧
            q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds (ofIdeal (toIdeal c)) lf))) with h0 | h0
        · rw [cif_pos h0, Option.some.injEq] at hex
          have hq_eq := h0.choose_spec.2
          have hloc : (plantPlan seed).loc c (.leaf h0.choose) = some q := by
            change some (asQuery (HT.leafBlock _ _ (absEnds c h0.choose))) = some q
            exact congrArg some hq_eq.symm
          rw [plantH, (plantPlan seed).plant_some hloc, ← hex]; rfl
        · rw [cif_neg h0] at hex; cases hex
      · rw [if_neg ht6] at hex
        by_cases ht7 : q.2.toNat % 256 = 7
        · rw [if_pos ht7] at hex
          rcases Classical.em (sd ≠ [] ∧ ∃ pair, (plantHtSpec (ofIdeal (toIdeal c))).srchVal l3 tr3 = some pair ∧
              q = asQuery (HT.parent 3 0 0 8 0 (nodes pair))) with h0 | h0
          · rw [cif_pos h0, Option.some.injEq] at hex
            obtain ⟨_, pair, hp3, hq_eq⟩ := h0
            dsimp only [plantHtSpec] at hp3; rw [srchVal_ofIdeal_toIdeal] at hp3
            have hloc : (plantPlan seed).loc c .root = some q := by
              change rootLocOf (topPair c) = some q
              unfold rootLocOf; rw [topPair_eq_srchVal_bridge, hp3, Option.map_some, hq_eq]
            rw [plantH, (plantPlan seed).plant_some hloc, ← hex]; rfl
          · rw [cif_neg h0] at hex
            rcases Classical.em (∃ (l : Fin 4) (tr : Fin (treeCount l.val)),
                Pub sd l tr ∧ q ∈ (srchRun (ofIdeal (toIdeal c)) l tr).2) with h2 | h2
            · rw [cif_pos h2] at hex
              exact plantSrchAns_agrees seed c g _ _ q a hex
            · rw [cif_neg h2] at hex; cases hex
        · rw [if_neg ht7] at hex
          by_cases ht8 : q.2.toNat % 256 = 8
          · rw [if_pos ht8] at hex
            rcases Classical.em (∃ (p : Pos) (i : Fin (CR 0)),
                (∃ d ∈ sd, d.1 = p) ∧
                (∀ ctr0 ds0, (plantHtSpec (ofIdeal (toIdeal c))).ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0) ∧
                q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal (toIdeal c)) p))) with h0 | h0
            · rw [cif_pos h0, Option.some.injEq] at hex
              have hq_eq := h0.choose_spec.choose_spec.2.2
              have hloc : (plantPlan seed).loc c (.ctr h0.choose h0.choose_spec.choose) = some q := by
                change some (asQuery (HT.wordBlock _ 0 _ (ftsRoots c _))) = some q
                exact congrArg some hq_eq.symm
              rw [plantH, (plantPlan seed).plant_some hloc, ← hex]; rfl
            · rw [cif_neg h0] at hex
              rcases Classical.em (∃ (l : Fin 4) (tr : Fin (treeCount l.val)),
                  Pub sd l tr ∧ q ∈ (srchRun (ofIdeal (toIdeal c)) l tr).2) with h2 | h2
              · rw [cif_pos h2] at hex
                exact plantSrchAns_agrees seed c g _ _ q a hex
              · rw [cif_neg h2] at hex; cases hex
          · rw [if_neg ht8] at hex; cases hex

private theorem plant_agrees_postCtr (seed : Seed) (c : HTab) (g : Hash)
    (sd : List Digest) (q : Query) (a : Answer)
    (hpc : postCtrAns plantIdealSpec sd (toIdeal c) q = some a) :
    plantH seed c g q = a := by
  unfold postCtrAns at hpc; dsimp only [plantIdealSpec] at hpc
  rcases Classical.em (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
      (∃ d ∈ sd, d.1 = p) ∧ (plantHtSpec (ofIdeal (toIdeal c))).ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
      q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal (toIdeal c)) p))) with h0 | h0
  · rw [cif_pos h0, Option.some.injEq] at hpc
    have hq_eq := h0.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    have hloc : (plantPlan seed).loc c (.ctr h0.choose h0.choose_spec.choose) = some q := by
      change some (asQuery (HT.wordBlock _ 0 _ (ftsRoots c _))) = some q
      exact congrArg some hq_eq.symm
    rw [plantH, (plantPlan seed).plant_some hloc, ← hpc]; rfl
  · rw [cif_neg h0] at hpc; cases hpc

private theorem plant_agrees_unplanted (seed : Seed) (c : HTab) (g : Hash)
    (sd : List Digest) (q : Query)
    (hex : exposed1Ans plantIdealSpec plantLazyOracle.srchAns sd (toIdeal c) q = none)
    (hpc : postCtrAns plantIdealSpec sd (toIdeal c) q = none)
    (hnf : ¬ FtsEarlyHit seed (ofIdeal (toIdeal c)) sd q)
    (hnh : ¬ HtEarlyHit seed (ofIdeal (toIdeal c)) (plantIdealSpec.S (toIdeal c)) (plantIdealSpec.srchQ (toIdeal c)) sd q) :
    plantH seed c g q = g q := by
  rw [plantH]
  refine (plantPlan seed).plant_none (fun k hk => ?_) g
  cases k with
  | fts k =>
    have hq_eq : q = ftsLoc seed c k := (Option.some.inj hk).symm
    by_cases hke : KeyExposedFts sd k
    · have htag : q.2.toNat % 256 = 64 := by rw [hq_eq]; exact wire_tag_64 _ _ _
      unfold exposed1Ans at hex; dsimp only [plantIdealSpec, plantLazyOracle] at hex
      rw [if_pos htag] at hex
      have h0 : ∃ k : FtsKey, KeyExposedFts sd k ∧
          q = asQuery (wire k.site (ftsArgs 0 (ofIdeal (toIdeal c)) k).1 (ftsArgs 0 (ofIdeal (toIdeal c)) k).2) :=
        ⟨k, hke, by rw [hq_eq, ftsArgs_ofIdeal_toIdeal_indep seed c (keyExposedFts_ne_seed hke)]; rfl⟩
      rw [cif_pos h0] at hex; cases hex
    · exact hnf ⟨k, hke, by
        rw [hq_eq]; unfold ftsLoc
        cases k with
        | seed p j => rfl
        | term _ _ st => cases st with | mk s _ => cases s <;> rfl
        | bot _ _ => rfl
        | inc _ n _ st => cases n with | mk nv _ => cases nv <;> cases st with | mk s _ => cases s <;> rfl
        | mrg _ _ _ => rfl⟩
  | prf pk =>
    exact hnh (Or.inl ⟨pk, (Option.some.inj hk).symm⟩)
  | chain ck =>
    rcases ck with ⟨lf, ci, st⟩
    have hq_eq : q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
        (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds (ofIdeal (toIdeal c)) lf)
        (chainInput (ofIdeal (toIdeal c)) lf ci st)) := by
      have h1 := (Option.some.inj hk).symm
      rw [h1, chainInput_ofIdeal_toIdeal]; rfl
    by_cases hke : KeyExposedHt (plantHtSpec (ofIdeal (toIdeal c))) sd (.chain ⟨lf, ci, st⟩)
    · have htag : q.2.toNat % 256 = 5 := by rw [hq_eq]; exact htBlock_tag (by decide)
      unfold exposed1Ans at hex; dsimp only [plantIdealSpec, plantLazyOracle] at hex
      rw [if_neg (by omega), if_pos htag] at hex
      rw [cif_pos ⟨lf, ci, st, hke, hq_eq⟩] at hex; cases hex
    · exact hnh (Or.inr (Or.inl ⟨lf, ci, st, hke, hq_eq⟩))
  | leaf lf =>
    have hq_eq : q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds (ofIdeal (toIdeal c)) lf)) :=
      (Option.some.inj hk).symm
    by_cases hls : LeafSigned sd lf
    · have htag : q.2.toNat % 256 = 6 := by rw [hq_eq]; exact htBlock_tag (by decide)
      unfold exposed1Ans at hex; dsimp only [plantIdealSpec, plantLazyOracle] at hex
      rw [if_neg (by omega), if_neg (by omega), if_pos htag] at hex
      rw [cif_pos ⟨lf, hls, hq_eq⟩] at hex; cases hex
    · exact hnh (Or.inr (Or.inr (Or.inl ⟨lf, hls, hq_eq⟩)))
  | ctr p i =>
    have hq_eq : q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal (toIdeal c)) p)) :=
      (Option.some.inj hk).symm
    by_cases hp : ∃ d ∈ sd, d.1 = p
    · by_cases hle : ∀ ctr0 ds0, (plantHtSpec (ofIdeal (toIdeal c))).ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0
      · have htag : q.2.toNat % 256 = 8 := by rw [hq_eq]; exact htBlock_tag (by decide)
        unfold exposed1Ans at hex; dsimp only [plantIdealSpec, plantLazyOracle] at hex
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos htag] at hex
        rw [cif_pos ⟨p, i, hp, hle, hq_eq⟩] at hex; cases hex
      · simp only [not_forall, not_le] at hle
        obtain ⟨ctr0, ds0, hctr, hgt⟩ := hle
        unfold postCtrAns at hpc; dsimp only [plantIdealSpec] at hpc
        rw [cif_pos ⟨p, i, ctr0, ds0, hp, hctr, hgt, hq_eq⟩] at hpc; cases hpc
    · exact hnh (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, i, hp, hq_eq⟩))))
  | srch sk =>
    rcases sk with ⟨l, tr, i⟩
    have hmem : q ∈ (srchRun (ofIdeal (toIdeal c)) l tr).2 := by
      rw [srchRun_ofIdeal_toIdeal]; exact List.mem_of_getElem? hk
    by_cases hpub : Pub sd l tr
    · have h2 : ∃ (l : Fin 4) (tr : Fin (treeCount l.val)),
          Pub sd l tr ∧ q ∈ (srchRun (ofIdeal (toIdeal c)) l tr).2 := ⟨l, tr, hpub, hmem⟩
      rcases (srchRun_props (ofIdeal (toIdeal c)) l tr).2.2 q hmem with
        ⟨_, _, _, _, _, _, _, _, _, _, _, hq_p⟩ | ⟨_, _, _, hq_w⟩
      · have htag : q.2.toNat % 256 = 7 := by rw [hq_p]; exact htBlock_tag (by decide)
        unfold exposed1Ans at hex; dsimp only [plantIdealSpec, plantLazyOracle] at hex
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos htag] at hex
        rcases Classical.em (sd ≠ [] ∧ ∃ pair, (plantHtSpec (ofIdeal (toIdeal c))).srchVal l3 tr3 = some pair ∧
            q = asQuery (HT.parent 3 0 0 8 0 (nodes pair))) with hr | hr
        · rw [cif_pos hr] at hex; cases hex
        · rw [cif_neg hr, cif_pos h2] at hex
          have hne := (plantSrchAns_some_iff (toIdeal c) h2.choose h2.choose_spec.choose q).2 h2.choose_spec.choose_spec.2
          rw [hex] at hne; cases hne
      · have htag : q.2.toNat % 256 = 8 := by rw [hq_w]; exact htBlock_tag (by decide)
        unfold exposed1Ans at hex; dsimp only [plantIdealSpec, plantLazyOracle] at hex
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos htag] at hex
        rcases Classical.em (∃ (p : Pos) (i : Fin (CR 0)),
            (∃ d ∈ sd, d.1 = p) ∧
            (∀ ctr0 ds0, (plantHtSpec (ofIdeal (toIdeal c))).ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0) ∧
            q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal (toIdeal c)) p))) with hc | hc
        · rw [cif_pos hc] at hex; cases hex
        · rw [cif_neg hc, cif_pos h2] at hex
          have hne := (plantSrchAns_some_iff (toIdeal c) h2.choose h2.choose_spec.choose q).2 h2.choose_spec.choose_spec.2
          rw [hex] at hne; cases hne
    · exact hnh (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, tr, hpub, hmem⟩)))))
  | root =>
    change rootLocOf (topPair c) = some q at hk
    unfold rootLocOf at hk; rw [topPair_eq_srchVal_bridge] at hk
    cases hp3 : srchVal c l3 tr3 with
    | none => rw [hp3] at hk; cases hk
    | some pair =>
      rw [hp3, Option.map_some, Option.some.injEq] at hk
      have hp3' : (plantHtSpec (ofIdeal (toIdeal c))).srchVal l3 tr3 = some pair := by
        dsimp only [plantHtSpec]; rw [srchVal_ofIdeal_toIdeal]; exact hp3
      by_cases hsd : sd = []
      · exact hnh (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsd, pair, hp3', hk.symm⟩)))))
      · have htag : q.2.toNat % 256 = 7 := by rw [← hk]; exact htBlock_tag (by decide)
        unfold exposed1Ans at hex; dsimp only [plantIdealSpec, plantLazyOracle] at hex
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos htag] at hex
        rw [cif_pos ⟨hsd, pair, hp3', hk.symm⟩] at hex; cases hex

theorem plant_agreesAll (seed : Seed) (c : HTab) (g : Hash) :
    AgreesAll plantIdealSpec plantLazyOracle seed (toIdeal c) g (plantH seed c g) where
  agrees_exposed1 := plant_agrees_exposed1 seed c g
  agrees_postCtr := plant_agrees_postCtr seed c g
  agrees_unplanted := plant_agrees_unplanted seed c g

/-! ### 4. `QuerySafe` & `plantReplyOpt` Transfer (`ofIdeal (toIdeal c)` → `c`) -/

theorem querySafe_toIdeal_to_htab (seed r : Seed) (c : HTab) (h : Hash) (sd : List Digest) (q : Query)
    (hs : QuerySafe plantIdealSpec (seed, r, toIdeal c) h sd q) :
    ¬ SaltHit1 q r ∧
    ¬ FtsEarlyHit seed c sd q ∧
    ¬ FtsCollHit seed c h q ∧
    ¬ HtEarlyHit seed c (plantHtSpec c) (fun l tr => (srchRun c l tr).2) sd q ∧
    ¬ HtCollHit c (plantHtSpec c) (fun l tr => (srchRun c l tr).2) sd q (h q) ∧
    ¬ HtCtrCollHit c (plantHtSpec c) sd q (h q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  have hftsLoc_eq : ∀ k : FtsKey, ftsLoc seed (ofIdeal (toIdeal c)) k = ftsLoc seed c k := fun k => by
    unfold ftsLoc
    cases k with
    | seed _ _ => rfl
    | term _ _ st => cases st with | mk s _ => cases s <;> rfl
    | bot _ _ => rfl
    | inc _ n _ st => cases n with | mk nv _ => cases nv <;> cases st with | mk s _ => cases s <;> rfl
    | mrg _ _ _ => rfl
  have hwa_eq : ∀ lf, wordAt (plantHtSpec (ofIdeal (toIdeal c))) lf = wordAt (plantHtSpec c) lf := fun lf => by
    unfold wordAt; split_ifs with h0
    · rfl
    · dsimp only [plantHtSpec]; rw [signTreeOf_ofIdeal_toIdeal]
  have hiw_eq : ∀ lf, issuedWord (plantHtSpec (ofIdeal (toIdeal c))) sd lf = issuedWord (plantHtSpec c) sd lf := fun lf => by
    unfold issuedWord; split_ifs <;> simp only [hwa_eq]
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hne, hq⟩; exact h2 ⟨k, hne, by rwa [hftsLoc_eq]⟩
  · rintro ⟨k, hop, a, b, hq, hne, hred⟩; exact h3 ⟨k, hop, a, b, hq, by rwa [hftsLoc_eq], hred⟩
  · rintro (hA | ⟨lf, ci, st, hne, hq⟩ | ⟨lf, hne, hq⟩ | ⟨p, i, hne, hq⟩ | ⟨l, tr, hne, hm⟩ | ⟨hsd, pair, hp, hq⟩)
    · exact h4 (Or.inl hA)
    · refine h4 (Or.inr (Or.inl ⟨lf, ci, st, ?_, ?_⟩))
      · intro hx; apply hne; rcases hx with ⟨h1', h2'⟩; dsimp only [plantIdealSpec] at h2'; exact ⟨h1', by rwa [hiw_eq] at h2'⟩
      · rw [hq, chainInput_ofIdeal_toIdeal]; rfl
    · exact h4 (Or.inr (Or.inr (Or.inl ⟨lf, hne, hq⟩)))
    · exact h4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, i, hne, hq⟩))))
    · exact h4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, tr, hne, by dsimp only [plantIdealSpec]; rwa [srchRun_ofIdeal_toIdeal]⟩)))))
    · exact h4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsd, pair, by dsimp only [plantIdealSpec, plantHtSpec]; rw [srchVal_ofIdeal_toIdeal]; exact hp, hq⟩)))))
  · rintro (⟨lf, ci, st, es, x, hq, hne, hred⟩ | ⟨lf, ts, hq, hne, hred⟩ |
            ⟨l, tr, idx, hght, salt, ab, pair, h1', h2', h3', h4', h5', h6', h7'⟩ |
            ⟨ab, pair, hq, hp, hne, hred⟩ |
            ⟨p, ctr, ab, h1', h2', h3', h4'⟩ |
            ⟨l, hl, tr, p, ctr, ab, ds, htr, hq, hnm, hpub, hwa, hdec⟩)
    · refine h5 (Or.inl ⟨lf, ci, st, es, x, hq, ?_, by rwa [chainNode_ofIdeal_toIdeal]⟩)
      rwa [chainInput_ofIdeal_toIdeal]
    · exact h5 (Or.inr (Or.inl ⟨lf, ts, hq, hne, hred⟩))
    · exact h5 (Or.inr (Or.inr (Or.inl ⟨l, tr, idx, hght, salt, ab, pair, h1', h2', h3', h4',
        by dsimp only [plantIdealSpec]; rwa [srchRun_ofIdeal_toIdeal],
        by dsimp only [plantIdealSpec, plantHtSpec]; rwa [srchVal_ofIdeal_toIdeal], h7'⟩)))
    · exact h5 (Or.inr (Or.inr (Or.inr (Or.inl ⟨ab, pair, hq,
        by dsimp only [plantIdealSpec, plantHtSpec]; rwa [srchVal_ofIdeal_toIdeal], hne, hred⟩))))
    · exact h5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, ctr, ab, h1', h2', h3', h4'⟩)))))
    · exact h5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl, tr, p, ctr, ab, ds, htr, hq,
        by dsimp only [plantIdealSpec]; rwa [srchRun_ofIdeal_toIdeal], hpub,
        by dsimp only [plantIdealSpec]; rwa [hwa_eq], hdec⟩)))))
  · exact h6

def htReplyOpt (c : HTab) (n : Nonce) (d : Digest) : Option Sig :=
  replyOptOf (srchVal c l3 tr3) (fun pair => attemptOf (plantHtSpec c) pair n d)

private theorem replyOptOf_some {a : Option (VT × VT)} {f : VT × VT → Nat ⊕ Sig} {pair : VT × VT}
    (h : a = some pair) :
    replyOptOf a f = match f pair with | .inl _ => none | .inr sig => some sig := by
  subst h; rfl

theorem htReplyOpt_of_some (c : HTab) (n : Nonce) (d : Digest) (pair : VT × VT)
    (h : srchVal c l3 tr3 = some pair) :
    htReplyOpt c n d =
      match attemptOf (plantHtSpec c) pair n d with
      | .inl _ => none
      | .inr sig => some sig :=
  replyOptOf_some h

theorem plantReplyOpt_toIdeal (c : HTab) (n : Nonce) (d : Digest) :
    plantReplyOpt (toIdeal c) n d = htReplyOpt c n d :=
  replyOptOf_congr (srchVal_ofIdeal_toIdeal c l3 tr3) fun pair _ =>
    attemptOf_congr rfl (ctrRes_ofIdeal_toIdeal c d.1)
      (fun l hl _ _ ds _ => signTreeOf_ofIdeal_toIdeal c d.1 l hl ds)
      (fun _ l1 _ hl1 _ _ _ _ u _ => signTreeOf_ofIdeal_toIdeal c d.1 l1 hl1 u)
      (fun _ l2 _ hl2 _ _ _ _ v _ => signTreeOf_ofIdeal_toIdeal c d.1 l2 hl2 v)
      (fun _ _ _ _ _ z _ => openTopOf_ofIdeal_toIdeal c pair d.1 z)

end

#print axioms plantLazyOracle
#print axioms plant_agreesAll
#print axioms querySafe_toIdeal_to_htab
#print axioms plantReplyOpt_toIdeal

end ShrincsGolfCandidate.Match.Tapered.Comparison
