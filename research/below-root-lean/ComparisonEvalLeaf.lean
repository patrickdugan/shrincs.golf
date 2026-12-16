import ComparisonEvalFts

/-!
# WOTS+C leaf, sibling, and `openTopM` evaluation under `AgreesLeaf` (`ComparisonEvalLeaf.lean`)

Lightweight module (imports only `ComparisonEvalFts`, keeping RSS ~3.08 GiB under `-M3750`).
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769 (VT startOf nGrps grpLeaves grpCalls grpCoefs)
open ShrincsGolfCandidate.S2795.Scheme (eval_seqM)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape leafList srchCap

structure AgreesLeaf (seed : Seed) (c : HTab) (h : Hash) : Prop where
  prf : ∀ pk : PrfKey,
    h (asQuery (HT.block 9 pk.1.1.val pk.1.2.1.val pk.1.2.2.val pk.2.val 0 0
      (seed.setWidth 129) 0 0)) = c (.prf pk)
  chain : ∀ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
    h (asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
      (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds c lf) (chainInput c lf ci st))) =
      c (.chain ⟨lf, ci, st⟩)
  leaf : ∀ lf : LeafIdx,
    h (asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds c lf))) =
      c (.leaf lf)

def chainNode (c : HTab) (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Nat) : Node :=
  if h : st < w lf.1.val - 1 then chainInput c lf ci ⟨st, h⟩ else chainEnd c lf ci

theorem eval_coeffsM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h)
    (p : Pos) (l : Fin 4) (gi : Fin (nGrps l.val)) :
    evalWithAnswerFn h (coeffsM seed p l.val gi.val) =
      grpCoefsOf c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, gi⟩ := by
  rw [coeffsM, evalWithAnswerFn_bind, eval_seqM, evalWithAnswerFn_pure]
  unfold grpCoefsOf
  congr 2
  rw [← List.range_eq_range']
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [eval_ask]
    exact hh.prf ⟨⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, gi⟩, ⟨k, by simpa using hk1⟩⟩

theorem eval_htWalkM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h)
    (lf : LeafIdx) (ci : Fin (L lf.1.val)) (k : Nat) :
    ∀ st, st + k ≤ w lf.1.val - 1 →
      evalWithAnswerFn h
        (HT.walkM ask (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val
          (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds c lf) k st (chainNode c lf ci st)) =
      chainNode c lf ci (st + k) := by
  induction k with
  | zero => intro st _; exact evalWithAnswerFn_pure _ _
  | succ k ih =>
    intro st hsk
    have hst : st < w lf.1.val - 1 := by omega
    rw [HT.walkM, evalWithAnswerFn_bind, eval_ask]
    have hcn : chainNode c lf ci st = chainInput c lf ci ⟨st, hst⟩ := dif_pos hst
    rw [hcn, hh.chain lf ci ⟨st, hst⟩]
    have hnext : reduce chainRadix (c (.chain ⟨lf, ci, ⟨st, hst⟩⟩)) = chainNode c lf ci (st + 1) := by
      unfold chainNode
      by_cases h1 : st + 1 < w lf.1.val - 1
      · rw [dif_pos h1]; rfl
      · rw [dif_neg h1]
        have hlast : st = w lf.1.val - 2 := by have := w_ge_2 lf.1; omega
        unfold chainEnd
        exact congrArg (fun x => reduce chainRadix (c (.chain ⟨lf, ci, x⟩))) (Fin.ext hlast)
    rw [hnext, show st + (k + 1) = (st + 1) + k by omega]
    exact ih (st + 1) (by omega)

def chainOf (c : HTab) (lf : LeafIdx) (ds : List Nat) (ci : Fin (L lf.1.val)) : Chain :=
  if lf.1.val = 3 then
    ⟨chainEnd c lf ci, chainNode c lf ci 0,
     [chainNode c lf ci 0, chainNode c lf ci 8, chainNode c lf ci 16,
      chainNode c lf ci 24, chainNode c lf ci 32, chainNode c lf ci 40, chainEnd c lf ci]⟩
  else
    let d := ds.getD ci.val 0
    ⟨chainEnd c lf ci, chainNode c lf ci (w lf.1.val - 1 - d), []⟩

theorem chainOf_last (c : HTab) (lf : LeafIdx) (ds : List Nat) (ci : Fin (L lf.1.val)) :
    (chainOf c lf ds ci).last = chainEnd c lf ci := by
  unfold chainOf; split_ifs <;> rfl

theorem eval_chainM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h)
    (lf : LeafIdx) (ds : List Nat) (hd : DigitsLt lf.1.val ds) (ci : Fin (L lf.1.val)) :
    evalWithAnswerFn h
      (chainM (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (grpCoefsOf c (leafGrp lf)) ds
        (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds c lf) ci.val) =
    chainOf c lf ds ci := by
  have hw2 : 2 ≤ w lf.1.val := w_ge_2 lf.1
  have h0 : startOf (grpCoefsOf c (leafGrp lf)) (HT.leaf (posOf lf.1 lf.2.1 lf.2.2) lf.1.val) ci.val =
      chainNode c lf ci 0 := by
    rw [leaf_posOf]
    unfold chainNode; rw [dif_pos (by omega)]; rfl
  unfold chainM chainOf
  rw [h0]
  by_cases h3 : lf.1.val = 3
  · rw [if_pos h3, if_pos h3]
    have hw3 : w lf.1.val = 43 := by rw [h3]; rfl
    unfold sparseM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [eval_htWalkM_of hh lf ci 8 0 (by omega),
        eval_htWalkM_of hh lf ci 8 8 (by omega),
        eval_htWalkM_of hh lf ci 8 16 (by omega),
        eval_htWalkM_of hh lf ci 8 24 (by omega),
        eval_htWalkM_of hh lf ci 8 32 (by omega),
        eval_htWalkM_of hh lf ci 2 40 (by omega)]
    have h42 : chainNode c lf ci 42 = chainEnd c lf ci := by
      unfold chainNode; rw [dif_neg (by omega)]
    simp only [Nat.zero_add, h42]
  · rw [if_neg h3, if_neg h3]
    have hdci : ds.getD ci.val 0 < w lf.1.val := hd ci.val
    rw [evalWithAnswerFn_bind, eval_htWalkM_of hh lf ci _ 0 (by omega),
        Nat.zero_add, evalWithAnswerFn_bind,
        eval_htWalkM_of hh lf ci _ _ (by omega), evalWithAnswerFn_pure]
    have hfin : chainNode c lf ci (w lf.1.val - 1 - ds.getD ci.val 0 + ds.getD ci.val 0) =
        chainEnd c lf ci := by
      unfold chainNode; rw [dif_neg (by omega)]
    rw [hfin]

def leafOf (c : HTab) (lf : LeafIdx) (ds : List Nat) : Leaf :=
  ⟨leafVal c lf,
   (List.ofFn fun i : Fin (L lf.1.val - 3) => chainOf c lf ds ⟨i.val, by have := i.isLt; omega⟩) ++
   (List.ofFn fun i : Fin 3 => chainOf c lf ds ⟨L lf.1.val - 3 + i.val, by have := L_ge_3 lf.1; have := i.isLt; omega⟩)⟩

theorem eval_buildLeafM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h)
    (lf : LeafIdx) (ds : List Nat) (hd : DigitsLt lf.1.val ds) :
    evalWithAnswerFn h
      (buildLeafM (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (grpCoefsOf c (leafGrp lf)) ds) =
    leafOf c lf ds := by
  have hl3 : 3 ≤ L lf.1.val := L_ge_3 lf.1
  rw [buildLeafM, evalWithAnswerFn_bind, eval_seqM]
  have hxs : (List.range' 0 (L lf.1.val - 3)).map
      (fun ci => evalWithAnswerFn h
        (chainM (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (grpCoefsOf c (leafGrp lf)) ds [] ci)) =
      List.ofFn fun i : Fin (L lf.1.val - 3) => chainOf c lf ds ⟨i.val, by have := i.isLt; omega⟩ := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hlt : k < L lf.1.val - 3 := by simpa using hk1
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn]
      have := eval_chainM_of hh lf ds hd ⟨k, by omega⟩
      rwa [if_pos hlt] at this
  rw [hxs]
  have hna : (List.ofFn fun i : Fin (L lf.1.val - 3) => chainOf c lf ds ⟨i.val, by have := i.isLt; omega⟩).map
      Chain.last = nonAbsEnds c lf := by
    rw [List.map_ofFn]; unfold nonAbsEnds
    exact congrArg List.ofFn (funext fun i => chainOf_last c lf ds _)
  rw [hna, evalWithAnswerFn_bind, eval_seqM]
  have hts : (List.range' (L lf.1.val - 3) 3).map
      (fun ci => evalWithAnswerFn h
        (chainM (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (grpCoefsOf c (leafGrp lf)) ds (nonAbsEnds c lf) ci)) =
      List.ofFn fun i : Fin 3 => chainOf c lf ds ⟨L lf.1.val - 3 + i.val, by have := L_ge_3 lf.1; have := i.isLt; omega⟩ := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hlt : k < 3 := by simpa using hk1
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getElem_ofFn]
      have := eval_chainM_of hh lf ds hd ⟨L lf.1.val - 3 + k, by omega⟩
      rwa [if_neg (show ¬ (L lf.1.val - 3 + k < L lf.1.val - 3) by omega)] at this
  rw [hts]
  have hae : (List.ofFn fun i : Fin 3 => chainOf c lf ds ⟨L lf.1.val - 3 + i.val, by have := L_ge_3 lf.1; have := i.isLt; omega⟩).map
      Chain.last = absEnds c lf := by
    rw [List.map_ofFn]; unfold absEnds
    exact congrArg List.ofFn (funext fun i => chainOf_last c lf ds _)
  rw [hae, evalWithAnswerFn_bind, eval_ask, hh.leaf lf, evalWithAnswerFn_pure]
  rfl

def leavesOf (c : HTab) (p : Pos) (l : Fin 4) (ds : List Nat) : List Leaf :=
  let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
  List.ofFn fun i : Fin (N l.val) => leafOf c ⟨l, tr, i⟩ (if i.val = HT.leaf p l.val then ds else [])

theorem leavesOf_nodes (c : HTab) (p : Pos) (l : Fin 4) (ds : List Nat) :
    (leavesOf c p l ds).map Leaf.node = leafList c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ := by
  unfold leavesOf leafList
  rw [List.map_ofFn]; rfl

private theorem group_indices_fin (l : Fin 4) :
    ((List.range (nGrps l.val)).map fun gi =>
      (List.range (grpLeaves l.val gi)).map fun j => 12 * gi + j).flatten = List.range (N l.val) := by
  fin_cases l <;> decide

theorem eval_leavesM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h)
    (p : Pos) (l : Fin 4) (ds : List Nat) (hd : DigitsLt l.val ds) :
    evalWithAnswerFn h (leavesM seed p l.val ds) = leavesOf c p l ds := by
  set f : Nat → Leaf := fun i =>
    if hi : i < N l.val then
      leafOf c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨i, hi⟩⟩ (if i = HT.leaf p l.val then ds else [])
    else default
  have hl_eq : leavesOf c p l ds = (List.range (N l.val)).map f := by
    apply List.ext_getElem
    · unfold leavesOf; simp
    · intro k hk1 hk2
      have hk : k < N l.val := by simpa [leavesOf] using hk1
      simp only [leavesOf, List.getElem_ofFn, List.getElem_map, List.getElem_range, f, dif_pos hk]
  rw [leavesM, evalWithAnswerFn_bind, eval_seqM, evalWithAnswerFn_pure, ← List.range_eq_range',
      hl_eq, ← group_indices_fin l, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun gi hgi => ?_
  have hgi_lt : gi < nGrps l.val := List.mem_range.1 hgi
  dsimp only [Function.comp_apply]
  rw [evalWithAnswerFn_bind, eval_coeffsM_of hh p l ⟨gi, hgi_lt⟩,
      eval_seqM, ← List.range_eq_range', List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj_lt : j < grpLeaves l.val gi := List.mem_range.1 hj
  have hij_lt : 12 * gi + j < N l.val := by
    have : 12 * gi + j ∈ List.range (N l.val) := by
      rw [← group_indices_fin l]
      exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨gi, hgi, rfl⟩, List.mem_map.2 ⟨j, hj, rfl⟩⟩
    exact List.mem_range.1 this
  have hdiv : (12 * gi + j) / 12 = gi := by unfold grpLeaves at hj_lt; omega
  dsimp only [Function.comp_apply, f]
  rw [dif_pos hij_lt]
  set lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨12 * gi + j, hij_lt⟩⟩
  have hlg : leafGrp lf = ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨gi, hgi_lt⟩⟩ := by
    simp only [leafGrp, lf]; congr 1; congr 1; exact Fin.ext hdiv
  obtain ⟨hlf, htr⟩ := atLeaf_spec p l.val (12 * gi + j) l.isLt hij_lt
  have hsame : buildLeafM (atLeaf p l.val (12 * gi + j)) l.val (grpCoefsOf c (leafGrp lf))
      (if 12 * gi + j = HT.leaf p l.val then ds else []) =
      buildLeafM (posOf lf.1 lf.2.1 lf.2.2) l.val (grpCoefsOf c (leafGrp lf))
      (if 12 * gi + j = HT.leaf p l.val then ds else []) :=
    Wots.same_leaf _ l.val _
      (htr.trans (tree_posOf lf.1 lf.2.1 lf.2.2).symm)
      (hlf.trans (leaf_posOf lf.1 lf.2.1 lf.2.2).symm) _ _
  rw [← hlg, hsame]
  exact eval_buildLeafM_of hh lf _ (by split_ifs <;> [exact hd; exact empty_digits _])

theorem eval_saveM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h)
    (p : Pos) (l : Fin 4) :
    let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
    let si : Fin (N l.val) := ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩
    let lf : LeafIdx := ⟨l, tr, si⟩
    evalWithAnswerFn h (saveM seed p l.val) = ⟨grpCoefsOf c (leafGrp lf), leafOf c lf []⟩ := by
  intro tr si lf
  rw [saveM, evalWithAnswerFn_bind]
  have hgi_lt : sibIndex p l.val / 12 < nGrps l.val := by
    have h1 : HT.leaf p l.val ^^^ 1 < N l.val := si.isLt
    have h2 := htN_eq_N l; unfold nGrps sibIndex; omega
  have hlg : leafGrp lf = ⟨l, tr, ⟨sibIndex p l.val / 12, hgi_lt⟩⟩ := by
    simp only [leafGrp, lf, si, sibIndex]
  rw [eval_coeffsM_of hh p l ⟨sibIndex p l.val / 12, hgi_lt⟩, ← hlg,
      evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  obtain ⟨hlf, htr⟩ := atLeaf_spec p l.val (sibIndex p l.val) l.isLt si.isLt
  have hsame : buildLeafM (atLeaf p l.val (sibIndex p l.val)) l.val (grpCoefsOf c (leafGrp lf)) [] =
      buildLeafM (posOf lf.1 lf.2.1 lf.2.2) l.val (grpCoefsOf c (leafGrp lf)) [] :=
    Wots.same_leaf _ l.val _
      (htr.trans (tree_posOf lf.1 lf.2.1 lf.2.2).symm)
      (hlf.trans (leaf_posOf lf.1 lf.2.1 lf.2.2).symm) _ _
  rw [hsame, eval_buildLeafM_of hh lf [] (empty_digits _)]

theorem eval_saveM_node0_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h) (p : Pos) :
    (evalWithAnswerFn h (saveM seed p 0)).leaf.node = sibLeaf0 c p := by
  rw [eval_saveM_of hh p ⟨0, by decide⟩]; rfl

theorem eval_saveM_node_up_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h)
    (p : Pos) (l : Fin 4) (hl : l.val < 3) :
    (evalWithAnswerFn h (saveM seed p (l.val + 1))).leaf.node =
      sibLeafUp c l hl ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ := by
  have heq := tree_up_eq p l.val hl
  have hN : 0 < N (l.val + 1) := N_pos ⟨l.val + 1, by omega⟩
  have hlf : HT.leaf p (l.val + 1) < N (l.val + 1) := leaf_lt_N p ⟨l.val + 1, by omega⟩
  have hdiv : HT.tree p l.val / N (l.val + 1) = HT.tree p (l.val + 1) := by
    rw [heq, Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hlf, Nat.add_zero]
  have hmod : HT.tree p l.val % N (l.val + 1) = HT.leaf p (l.val + 1) := by
    rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlf]
  rw [eval_saveM_of hh p ⟨l.val + 1, by omega⟩]
  unfold leafOf sibLeafUp
  dsimp only
  refine congrArg (leafVal c) (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))
  · exact Fin.ext hdiv.symm
  · exact Fin.ext (by dsimp only; rw [hmod])

private theorem htWalkM_congr_pos (p q : Pos) (l ci : Nat) (es1 es2 : List Node)
    (htr : HT.tree p l = HT.tree q l) (hlf : HT.leaf p l = HT.leaf q l)
    (hes : ci < L l - 3 ∨ es1 = es2) (k : Nat) :
    ∀ st x, HT.walkM ask p l ci es1 k st x = HT.walkM ask q l ci es2 k st x := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro st x
    have hstep : HT.step p l ci st es1 x = HT.step q l ci st es2 x := by
      unfold HT.step
      rw [htr, hlf]
      rcases hes with hlt | rfl
      · simp only [if_pos hlt]
      · rfl
    rw [HT.walkM, HT.walkM, hstep]
    congr 1; funext a; exact ih (st + 1) _

abbrev l3 : Fin 4 := ⟨3, by decide⟩
abbrev tr3 : Fin (treeCount l3.val) := ⟨0, by decide⟩

def openTopOf (c : HTab) (pair : VT × VT) (p : Pos) (ds : List Nat) : OpenLayer :=
  let lf : LeafIdx := ⟨l3, tr3, ⟨HT.leaf p 3, leaf_lt_N p l3⟩⟩
  let sibLf : LeafIdx := ⟨l3, tr3, ⟨HT.leaf p 3 ^^^ 1, xor_one_lt_N l3 (leaf_lt_N p l3)⟩⟩
  let path := topPath p 3 pair
  let cuts := List.ofFn fun ci : Fin (L 3) => chainNode c lf ci (w 3 - 1 - ds.getD ci.val 0)
  ⟨leafVal c sibLf, path.1, path.2, cuts⟩

theorem eval_openTopM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesLeaf seed c h)
    (pair : VT × VT) (p : Pos) (ds : List Nat) (hd : DigitsLt 3 ds) :
    evalWithAnswerFn h (openTopM ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair⟩ p ds) =
    openTopOf c pair p ds := by
  have hi : HT.leaf p 3 < N 3 := leaf_lt_N p l3
  have hsi : HT.leaf p 3 ^^^ 1 < N 3 := xor_one_lt_N l3 hi
  have htr0 : (⟨HT.tree ⟨0, by decide⟩ l3.val, tree_lt_treeCount ⟨0, by decide⟩ l3⟩ : Fin (treeCount l3.val)) = tr3 :=
    Fin.ext (by decide)
  have htr_p : HT.tree p 3 = 0 := by
    have hlt : HT.tree p 3 < treeCount 3 := tree_lt_treeCount p l3
    have htc : treeCount 3 = 1 := rfl
    omega
  set lf : LeafIdx := ⟨l3, tr3, ⟨HT.leaf p 3, hi⟩⟩
  set sibLf : LeafIdx := ⟨l3, tr3, ⟨HT.leaf p 3 ^^^ 1, hsi⟩⟩
  have hget_at : ∀ (k : Nat) (hk : k < N 3),
      (leavesOf c ⟨0, by decide⟩ l3 []).getD k default = leafOf c ⟨l3, tr3, ⟨k, hk⟩⟩ [] := by
    intro k hk
    unfold leavesOf
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn, ite_self, htr0]
  have hget_lf : (leavesOf c ⟨0, by decide⟩ l3 []).getD (HT.leaf p 3) default = leafOf c lf [] :=
    hget_at (HT.leaf p 3) hi
  have hget_sib : (leavesOf c ⟨0, by decide⟩ l3 []).getD (HT.leaf p 3 ^^^ 1) default = leafOf c sibLf [] :=
    hget_at (HT.leaf p 3 ^^^ 1) hsi
  have htake_last : (((leafOf c lf []).chains).take (L 3 - 3)).map Chain.last = nonAbsEnds c lf := by
    unfold leafOf
    rw [List.take_left' (by simp [lf]), List.map_ofFn]
    unfold nonAbsEnds
    exact congrArg List.ofFn (funext fun i => chainOf_last c lf [] _)
  have hchain_get : ∀ (k : Nat) (hk : k < L 3),
      ((leafOf c lf []).chains).getD k default = chainOf c lf [] ⟨k, hk⟩ := by
    intro k hk
    unfold leafOf
    by_cases hlt : k < L 3 - 3
    · rw [List.getD_eq_getElem _ _ (by simp [lf]; omega),
          List.getElem_append_left (by simp [lf]; exact hlt), List.getElem_ofFn]
    · rw [List.getD_eq_getElem _ _ (by simp [lf]; omega),
          List.getElem_append_right (by simp [lf]; omega), List.getElem_ofFn]
      congr 1; exact Fin.ext (by simp only [List.length_ofFn, lf]; omega)
  rw [openTopM, evalWithAnswerFn_bind, eval_seqM, evalWithAnswerFn_pure, hget_lf, hget_sib, htake_last]
  unfold openTopOf
  dsimp only
  congr 1
  rw [← List.range_eq_range']
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hk : k < L 3 := by simpa using hk1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hchain_get k hk]
    set ci : Fin (L 3) := ⟨k, hk⟩
    have hd_lt : ds.getD k 0 < w 3 := hd k
    set st := w 3 - 1 - ds.getD k 0
    have hst_le : st ≤ 42 := by have : w 3 = 43 := rfl; omega
    have hckpt : (chainOf c lf [] ci).checkpoints.getD (st / 8) 0 = chainNode c lf ci (8 * (st / 8)) := by
      unfold chainOf; rw [if_pos (by rfl : lf.1.val = 3)]
      have hq : st / 8 = 0 ∨ st / 8 = 1 ∨ st / 8 = 2 ∨ st / 8 = 3 ∨ st / 8 = 4 ∨ st / 8 = 5 := by omega
      rcases hq with hq | hq | hq | hq | hq | hq <;> simp [hq]
    rw [hckpt]
    have hpos_tr : HT.tree p 3 = HT.tree (posOf lf.1 lf.2.1 lf.2.2) 3 := by
      rw [htr_p, tree_posOf l3 tr3 ⟨HT.leaf p 3, hi⟩]
    have hpos_lf : HT.leaf p 3 = HT.leaf (posOf lf.1 lf.2.1 lf.2.2) 3 :=
      (leaf_posOf l3 tr3 ⟨HT.leaf p 3, hi⟩).symm
    have hwalk_eq : HT.walkM ask p 3 k (nonAbsEnds c lf) (st % 8) (8 * (st / 8)) (chainNode c lf ci (8 * (st / 8))) =
        HT.walkM ask (posOf lf.1 lf.2.1 lf.2.2) 3 k (if k < L 3 - 3 then [] else nonAbsEnds c lf)
          (st % 8) (8 * (st / 8)) (chainNode c lf ci (8 * (st / 8))) :=
      htWalkM_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) 3 k _ _ hpos_tr hpos_lf
        (by by_cases hlt : k < L 3 - 3 <;> [exact .inl hlt; exact .inr (if_neg hlt).symm]) _ _ _
    rw [hwalk_eq]
    have hev := eval_htWalkM_of hh lf ci (st % 8) (8 * (st / 8)) (by
      have : w lf.1.val = 43 := rfl; have := Nat.div_add_mod st 8; omega)
    rw [show 8 * (st / 8) + st % 8 = st by exact Nat.div_add_mod st 8] at hev
    exact hev

#print axioms eval_coeffsM_of
#print axioms eval_buildLeafM_of
#print axioms eval_leavesM_of
#print axioms eval_saveM_of
#print axioms eval_openTopM_of

end ShrincsGolfCandidate.Match.Tapered.Comparison
