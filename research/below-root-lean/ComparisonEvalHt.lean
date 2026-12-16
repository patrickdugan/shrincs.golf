import ComparisonPlanInj
import ComparisonEvalAttempt

/-!
# Planted oracle evaluation of `counterM`, `fullU`, `makeTopM`, `rootM`, `signTreeM`, `attemptM` (`ComparisonEvalHt.lean`)
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769 (Tr Ctx VT Judge searchM fullU)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795 (SKIP_K)
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Red.Gen (Plan)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 1000

private theorem srchVal_def (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) :
    srchVal c l tr = (srchRun c l tr).1 := rfl

attribute [local irreducible] treeShape searchM fullU leafList srchCap srchVal encode packHT packFts

noncomputable abbrev plantH (seed : Seed) (c : HTab) (g : Hash) : Hash :=
  (plantPlan seed).plant c g

theorem plant_agreesFts (seed : Seed) (c : HTab) (g : Hash) :
    AgreesFts seed c (plantH seed c g) :=
  fun k => (plantPlan seed).plant_some (k := .fts k) rfl g

theorem plant_agreesLeaf (seed : Seed) (c : HTab) (g : Hash) :
    AgreesLeaf seed c (plantH seed c g) where
  prf pk := (plantPlan seed).plant_some (k := .prf pk) rfl g
  chain lf ci st := (plantPlan seed).plant_some (k := .chain ⟨lf, ci, st⟩) rfl g
  leaf lf := (plantPlan seed).plant_some (k := .leaf lf) rfl g

theorem plant_ctr (seed : Seed) (c : HTab) (g : Hash) (p : Pos) (i : Fin (CR 0)) :
    plantH seed c g (asQuery (HT.wordBlock p 0 i.val (ftsRoots c p))) =
      shiftAns 0 ((sibLeaf0 c p).toNat % CT 0) (c (.ctr p i)) :=
  (plantPlan seed).plant_some (k := .ctr p i) rfl g

theorem plant_srch (seed : Seed) (c : HTab) (g : Hash) (l : Fin 4) (tr : Fin (treeCount l.val))
    (i : Nat) (q : Query) (hq : (srchRun c l tr).2[i]? = some q) :
    plantH seed c g q =
      if hl : l.val < 3 then
        if q.2.toNat % 256 = 8 then
          shiftAns (l.val + 1) ((sibLeafUp c l hl tr).toNat % CT (l.val + 1)) (srchStream c l tr i)
        else srchStream c l tr i
      else srchStream c l tr i := by
  have hlt : i < srchCap l.val :=
    lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hq).1 (srchRun_props c l tr).2.1
  have hps := (plantPlan seed).plant_some (c := c) (k := .srch ⟨l, tr, ⟨i, hlt⟩⟩) hq g
  unfold plantH
  rw [hps]
  change keyEnc c (.srch ⟨l, tr, ⟨i, hlt⟩⟩) (c (.srch ⟨l, tr, ⟨i, hlt⟩⟩)) = _
  unfold srchStream; rw [dif_pos hlt]
  dsimp only [keyEnc]
  by_cases hl : l.val < 3
  · rw [dif_pos hl, dif_pos hl, hq]
    dsimp only [Option.map_some, beq_iff_eq]
    by_cases h8 : q.2.toNat % 256 = 8
    · rw [if_pos (by simp [h8]), if_pos h8]; rfl
    · rw [if_neg (by simp [h8]), if_neg h8]; rfl
  · rw [dif_neg hl, dif_neg hl]; rfl

theorem plant_root (seed : Seed) (c : HTab) (g : Hash) (pair : VT × VT)
    (hp : topPair c = some pair) :
    plantH seed c g (asQuery (HT.parent 3 0 0 8 0 (nodes pair))) = c .root := by
  have hloc : (plantPlan seed).loc c .root = some (asQuery (HT.parent 3 0 0 8 0 (nodes pair))) := by
    change rootLocOf (topPair c) = _
    rw [hp]; rfl
  exact (plantPlan seed).plant_some hloc g

theorem plant_low_tag (seed : Seed) (c : HTab) (g : Hash) (q : Query)
    (hq : q.2.toNat % 256 < 5) :
    plantH seed c g q = g q := by
  refine (plantPlan seed).plant_none (fun k hk => ?_) g
  have h5 := keyLoc_treeTag seed c hk
  omega

/-! ### 1. Counter and tree-search evaluation -/

theorem eval_counterM_plant (seed : Seed) (c : HTab) (g : Hash) (p : Pos) :
    evalWithAnswerFn (plantH seed c g) (counterM p (sibLeaf0 c p) (ftsRoots c p)) = ctrRes c p := by
  let tr : Query → Answer → Answer := fun _ a => shiftAns 0 ((sibLeaf0 c p).toNat % CT 0) a
  have hrel := searchSkipM_relQ
    (fun ctr => asQuery (HT.wordBlock p 0 ctr (ftsRoots c p)))
    tr (hit 0 0) (hit 0 ((sibLeaf0 c p).toNat % CT 0)) (HT.validDigits 0)
    (fun _ a => hit_shiftAns ⟨0, by decide⟩ (Nat.mod_lt _ (by decide)) a) (CR 0) 0 SKIP_K
  obtain ⟨hlen, hget⟩ := searchSkipM_runS (ctrStream c p)
    (fun ctr => asQuery (HT.wordBlock p 0 ctr (ftsRoots c p)))
    (hit 0 0) (HT.validDigits 0) (CR 0) 0 SKIP_K 0
  refine (hrel (ctrStream c p) (plantH seed c g) 0 fun j hj => ?_).1
  have hqj := hget j hj
  rw [Nat.zero_add] at hqj ⊢
  rw [hqj, Option.getD_some]
  have hjlt : j < CR 0 := lt_of_lt_of_le hj hlen
  unfold ctrStream; rw [dif_pos hjlt]
  exact plant_ctr seed c g p ⟨j, hjlt⟩

private theorem up_context_eq_posOf (p : Pos) (l : Fin 4) (hl : l.val < 3) (leaves : List Node) :
    let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
    let p0 := posOf l tr ⟨0, N_pos l⟩
    up (context p l.val leaves) p l.val = up (context p0 l.val leaves) p0 l.val := by
  intro tr p0
  have ht0 : HT.tree p0 l.val = HT.tree p l.val := tree_posOf l tr ⟨0, N_pos l⟩
  have hup := tree_up_eq p l.val hl
  have hN : 0 < N (l.val + 1) := N_pos ⟨l.val + 1, by omega⟩
  have hlf : HT.leaf p (l.val + 1) < N (l.val + 1) := leaf_lt_N p ⟨l.val + 1, by omega⟩
  have hdiv : HT.tree p l.val / N (l.val + 1) = HT.tree p (l.val + 1) := by
    rw [hup, Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hlf, Nat.add_zero]
  have hmod : HT.tree p l.val % N (l.val + 1) = HT.leaf p (l.val + 1) := by
    rw [hup, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlf]
  obtain ⟨ht1, hl1⟩ := tree_posOf_zero_up l hl tr
  have htr1 : HT.tree p0 (l.val + 1) = HT.tree p (l.val + 1) := ht1.trans hdiv
  have hlf1 : HT.leaf p0 (l.val + 1) = HT.leaf p (l.val + 1) := hl1.trans hmod
  have hwb : ∀ a b, HT.wordBlock p (l.val + 1) 0 (a, b) = HT.wordBlock p0 (l.val + 1) 0 (a, b) := by
    intro a b; unfold HT.wordBlock; rw [htr1, hlf1]
  have hctx : context p l.val leaves = context p0 l.val leaves := by unfold context; rw [ht0]
  unfold up; rw [hctx]
  congr 1; funext k i n a b; simp only [hwb]

private theorem parent_low_byte (l tr i h s : Nat) (ab : Node × Node) :
    (asQuery (HT.parent l tr i h s ab)).2.toNat % 256 = 7 := by
  simp only [HT.parent, HT.block, asQuery, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]
  omega

theorem eval_fullU_plant (seed : Seed) (c : HTab) (g : Hash) (p : Pos) (l : Fin 4) (hl : l.val < 3) :
    let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
    let tgt := (sibLeafUp c l hl tr).toNat % CT (l.val + 1)
    let ctx := up (context p l.val (leafList c l tr)) p l.val
    evalWithAnswerFn (plantH seed c g) (fullU ctx (judge (l.val + 1) tgt) (treeShape l.val) (ht l.val)) =
      srchVal c l tr ∧
    asked (plantH seed c g) (fullU ctx (judge (l.val + 1) tgt) (treeShape l.val) (ht l.val)) =
      (srchRun c l tr).2 := by
  intro tr tgt ctx
  set p0 := posOf l tr ⟨0, N_pos l⟩
  have hctx : ctx = up (context p0 l.val (leafList c l tr)) p0 l.val := up_context_eq_posOf p l hl _
  rw [hctx]
  obtain ⟨b, tl, tr', hsh⟩ := treeShape_join l
  rw [if_pos hl] at hsh
  have hfits : Fits (.join b (mT l.val) tl tr') (ht l.val) := hsh ▸ treeShape_fits l
  have hlow : ∀ j < ht l.val, ∀ i m a b' y,
      trTag8 ⟨l.val + 1, by omega⟩ tgt ((up (context p0 l.val (leafList c l tr)) p0 l.val).ask j i m a b') y = y := by
    intro j hj i m a b' y
    have hq : (up (context p0 l.val (leafList c l tr)) p0 l.val).ask j i m a b' =
        asQuery (HT.parent l.val (HT.tree p0 l.val) i (j - 1) m (a, b')) :=
      if_neg (Nat.ne_of_lt hj)
    rw [hq]; unfold trTag8; rw [parent_low_byte]; rfl
  have hA : ∀ a b' y,
      (judge (l.val + 1) tgt).ok (trTag8 ⟨l.val + 1, by omega⟩ tgt
        ((up (context p0 l.val (leafList c l tr)) p0 l.val).ask (ht l.val) 0 0 a b') y) =
      (judge (l.val + 1) 0).ok y ∧
      (judge (l.val + 1) tgt).bad (trTag8 ⟨l.val + 1, by omega⟩ tgt
        ((up (context p0 l.val (leafList c l tr)) p0 l.val).ask (ht l.val) 0 0 a b') y) =
      (judge (l.val + 1) 0).bad y := by
    intro a b' y
    have hq : (up (context p0 l.val (leafList c l tr)) p0 l.val).ask (ht l.val) 0 0 a b' =
        asQuery (HT.wordBlock p0 (l.val + 1) 0 (a, b')) :=
      if_pos rfl
    rw [hq]; unfold trTag8
    have h8 : (asQuery (HT.wordBlock p0 (l.val + 1) 0 (a, b'))).2.toNat % 256 = 8 :=
      wordBlock_tag_eq8 (by omega) (by decide)
    rw [h8]; simp only [beq_self_eq_true, if_true]
    have hct : 0 < CT (l.val + 1) := by fin_cases l <;> simp at hl ⊢ <;> decide
    exact judge_shiftAns ⟨l.val + 1, by omega⟩ (Nat.mod_lt _ hct) y
  have hrel := fullU_relQ (tr := trTag8 ⟨l.val + 1, by omega⟩ tgt)
    (up (context p0 l.val (leafList c l tr)) p0 l.val)
    (judge (l.val + 1) 0) (judge (l.val + 1) tgt) b (mT l.val) tl tr' (ht l.val) hfits hlow hA
  rw [hsh]
  have hprog : srchProg0 c l tr =
      fullU (up (context p0 l.val (leafList c l tr)) p0 l.val) (judge (l.val + 1) 0) (.join b (mT l.val) tl tr') (ht l.val) := by
    unfold srchProg0; rw [if_pos hl, hsh]
  have hres := hrel (srchStream c l tr) (plantH seed c g) 0 fun j hj => by
    rw [Nat.zero_add]
    have hmem : (runS (srchStream c l tr) (srchProg0 c l tr) 0).2[j]? =
        some ((runS (srchStream c l tr) (srchProg0 c l tr) 0).2[j]?.getD default) := by
      have hj' : j < (runS (srchStream c l tr) (srchProg0 c l tr) 0).2.length := by rwa [hprog]
      rw [List.getElem?_eq_getElem hj', Option.getD_some]
    rw [← hprog] at hj ⊢
    have hps := plant_srch seed c g l tr j _ hmem
    rw [dif_pos hl] at hps
    rw [hps]
    unfold trTag8
    by_cases h8 : ((runS (srchStream c l tr) (srchProg0 c l tr) 0).2[j]?.getD default).2.toNat % 256 = 8
    · rw [if_pos h8, if_pos (by simp [h8])]
    · rw [if_neg h8, if_neg (by simp [h8])]
  rw [← hprog] at hres
  rw [srchVal_def]
  exact ⟨hres.1, hres.2⟩

theorem eval_searchM_ge3_plant (seed : Seed) (c : HTab) (g : Hash) (l : Fin 4)
    (tr : Fin (treeCount l.val)) (hl : ¬ l.val < 3) :
    evalWithAnswerFn (plantH seed c g)
      (searchM (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr)) (treeShape 3) (ht 3)) =
    srchVal c l tr := by
  have hprog : srchProg0 c l tr =
      searchM (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr)) (treeShape 3) (ht 3) := by
    unfold srchProg0; rw [if_neg hl]
  rw [← hprog, srchVal_def]
  refine eval_runS (srchProg0 c l tr) fun i q hq => ?_
  have hps := plant_srch seed c g l tr i q hq
  rwa [dif_neg hl] at hps

/-! ### 2. `makeTopM`, `rootM`, `signTreeM`, and `attemptM` evaluation -/

def topOf (c : HTab) : Option Top :=
  (topPair c).map fun pair => ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair⟩

def rootPkOf (c : HTab) : BitVec 128 :=
  (c .root).extractLsb' 0 128

theorem eval_makeTopM_plant (seed : Seed) (c : HTab) (g : Hash) :
    evalWithAnswerFn (plantH seed c g) (makeTopM seed) = topOf c := by
  rw [makeTopM, evalWithAnswerFn_bind,
      eval_leavesM_of (plant_agreesLeaf seed c g) ⟨0, by decide⟩ l3 [] (empty_digits _),
      leavesOf_nodes]
  have hp0 : posOf lTop trTop ⟨0, N_pos lTop⟩ = ⟨0, by decide⟩ := Fin.ext (by decide)
  have htr0 : (⟨HT.tree ⟨0, by decide⟩ l3.val, tree_lt_treeCount ⟨0, by decide⟩ l3⟩ : Fin (treeCount l3.val)) = trTop :=
    Fin.ext (by decide)
  rw [htr0, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have hs3 := eval_searchM_ge3_plant seed c g lTop trTop (by decide)
  have hl3 : lTop.val = 3 := rfl
  rw [hp0, hl3] at hs3
  unfold topOf
  have hl_eq : leafList c l3 trTop = leafList c lTop trTop := rfl
  rw [hl_eq]
  exact congrArg (Option.map fun pair => Contest.Top.mk (leavesOf c ⟨0, by decide⟩ l3 []) pair) hs3

theorem eval_rootM_plant (seed : Seed) (c : HTab) (g : Hash) (pair : VT × VT)
    (hp : topPair c = some pair) :
    evalWithAnswerFn (plantH seed c g) (HT.rootM ask (nodes pair)) = rootPkOf c := by
  rw [HT.rootM, evalWithAnswerFn_bind, eval_ask, evalWithAnswerFn_pure, plant_root seed c g pair hp]
  rfl

noncomputable def srchWordAns (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) (q : Query) : Answer :=
  srchStream c l tr ((srchRun c l tr).2.idxOf q)

noncomputable def signTreeOf (c : HTab) (p : Pos) (l : Fin 4) (_hl : l.val < 3) (ds : List Nat) :
    Option (OpenLayer × List Nat) :=
  let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
  let leaves := leavesOf c p l ds
  match srchVal c l tr with
  | none => none
  | some q =>
    let q0 := asQuery (HT.wordBlock p (l.val + 1) 0 (nodes q))
    let i := HT.leaf p l.val
    let path := topPath p l.val q
    let o := OpenLayer.mk (leaves.getD (i ^^^ 1) default).node path.1 path.2
      ((leaves.getD i default).chains.map Chain.cut)
    some (o, (hit (l.val + 1) 0 (srchWordAns c l tr q0)).getD [])

theorem eval_signTreeM_plant (seed : Seed) (c : HTab) (g : Hash) (p : Pos) (l : Fin 4) (hl : l.val < 3)
    (ds : List Nat) (hd : DigitsLt l.val ds) :
    let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
    evalWithAnswerFn (plantH seed c g)
      (signTreeM seed p l.val ds (sibLeafUp c l hl tr)) =
    signTreeOf c p l hl ds := by
  intro tr
  rw [signTreeM, evalWithAnswerFn_bind, eval_leavesM_of (plant_agreesLeaf seed c g) p l ds hd,
      leavesOf_nodes, evalWithAnswerFn_bind]
  obtain ⟨hev, hask⟩ := eval_fullU_plant seed c g p l hl
  rw [hev]
  unfold signTreeOf
  dsimp only [tr]
  cases hval : srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ with
  | none => exact evalWithAnswerFn_pure _ _
  | some q =>
    rw [evalWithAnswerFn_bind, eval_ask, evalWithAnswerFn_pure]
    obtain ⟨b, tl, tr', hsh⟩ := treeShape_join l
    rw [if_pos hl] at hsh
    have hev' : evalWithAnswerFn (plantH seed c g)
        (fullU (up (context p l.val (leafList c l tr)) p l.val)
          (judge (l.val + 1) ((sibLeafUp c l hl tr).toNat % CT (l.val + 1)))
          (.join b (mT l.val) tl tr') (ht l.val)) = some q := by
      rwa [← hsh, hev]
    obtain ⟨qsL, qsR, offs, _, _, hperm, _, _, hres, _⟩ :=
      fullU_log (plantH seed c g) (up (context p l.val (leafList c l tr)) p l.val)
        (judge (l.val + 1) ((sibLeafUp c l hl tr).toNat % CT (l.val + 1))) b (mT l.val) tl tr' (ht l.val)
    obtain ⟨_, _, _, _, _, _, _, _, _, hmem_off, _⟩ := hres q hev'
    have hmem_ask : asQuery (HT.wordBlock p (l.val + 1) 0 (nodes q)) ∈ (srchRun c l tr).2 := by
      rw [← hask, hsh]
      refine hperm.mem_iff.2 (List.mem_append_right _ ?_)
      exact List.mem_map.2 ⟨(q.1.val, q.2.val), hmem_off, by simp [up, nodes]⟩
    set q0 := asQuery (HT.wordBlock p (l.val + 1) 0 (nodes q))
    have hget : (srchRun c l tr).2[(srchRun c l tr).2.idxOf q0]? = some q0 := by
      have hlt : (srchRun c l tr).2.idxOf q0 < (srchRun c l tr).2.length :=
        List.idxOf_lt_length_of_mem hmem_ask
      rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]
    have hps := plant_srch seed c g l tr _ q0 hget
    have h8 : q0.2.toNat % 256 = 8 := wordBlock_tag_eq8 (by omega) (by decide)
    rw [dif_pos hl, if_pos h8] at hps
    rw [hps]
    have hct : 0 < CT (l.val + 1) := by fin_cases l <;> simp at hl ⊢ <;> decide
    have hhit := hit_shiftAns ⟨l.val + 1, by omega⟩ (Nat.mod_lt (sibLeafUp c l hl tr).toNat hct) (srchWordAns c l tr q0)
    dsimp only at hhit
    unfold srchWordAns at hhit
    dsimp only [tr] at hhit ⊢
    rw [hhit]
    rfl

theorem signTreeOf_isNone (c : HTab) (p : Pos) (l : Fin 4) (hl : l.val < 3) (ds : List Nat) :
    (signTreeOf c p l hl ds).isNone =
      (srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩).isNone := by
  unfold signTreeOf
  dsimp only
  cases srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ <;> rfl

noncomputable def plantHtSpec (c : HTab) : HtSpec c where
  ctrRes := ctrRes c
  srchVal := srchVal c
  signTreeOf := signTreeOf c
  signTreeOf_isNone := signTreeOf_isNone c

theorem plant_agreesHt (seed : Seed) (c : HTab) (g : Hash) :
    AgreesHt seed c (plantHtSpec c) (plantH seed c g) where
  agreesFts := plant_agreesFts seed c g
  agreesLeaf := plant_agreesLeaf seed c g
  eval_ctr := eval_counterM_plant seed c g
  eval_signTree p l hl ds hd := eval_signTreeM_plant seed c g p l hl ds hd

theorem eval_attemptM_plant (seed : Seed) (c : HTab) (g : Hash) (pair : VT × VT)
    (n : Nonce) (d : Digest) :
    evalWithAnswerFn (plantH seed c g)
      (attemptM seed ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair⟩ n d) =
    attemptOf (plantHtSpec c) pair n d :=
  eval_attemptM_of (plant_agreesHt seed c g) pair n d

#print axioms plant_low_tag
#print axioms eval_counterM_plant
#print axioms eval_fullU_plant
#print axioms eval_searchM_ge3_plant
#print axioms eval_makeTopM_plant
#print axioms eval_rootM_plant
#print axioms eval_signTreeM_plant
#print axioms eval_attemptM_plant

end ShrincsGolfCandidate.Match.Tapered.Comparison
