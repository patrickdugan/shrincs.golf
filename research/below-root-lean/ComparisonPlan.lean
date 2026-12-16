import ComparisonPlanDef
import ComparisonRelQ

/-!
# Planted table plan core (`ComparisonPlan.lean`)

Defines `srchRun`, `topPair`, `ctrRes`, `keyLoc`, `keyEnc`, and proves:
- outcome independence (`ctrRes_indep`, `srchRun_indep`)
- dependency axioms (`keyLoc_dep`, `keyEnc_dep`)
- search log properties (`srchRun_props`)
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769 (Tr Ctx VT Judge searchM fullU startOf)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795 (SKIP_K)
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM)
open ShrincsGolfCandidate.S2795.Red (asked)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape searchM fullU leafList srchCap

def srchRun (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) : Option (VT × VT) × List Query :=
  runS (srchStream c l tr) (srchProg0 c l tr) 0

def srchVal (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) : Option (VT × VT) :=
  (srchRun c l tr).1

def lTop : Fin 4 := ⟨3, by decide⟩
def trTop : Fin (treeCount lTop.val) := ⟨0, by decide⟩

abbrev topPair (c : HTab) : Option (VT × VT) :=
  srchVal c lTop trTop

def ctrRes (c : HTab) (p : Pos) : Option (Nat × List Nat) :=
  (runS (ctrStream c p) (ctrProg0 c p) 0).1

/-! ### 1. Outcome independence from lower layers -/

theorem ctrRes_indep (c c' : HTab) (p : Pos)
    (h : ∀ i : Fin (CR 0), c (.ctr p i) = c' (.ctr p i)) :
    ctrRes c p = ctrRes c' p := by
  have hs : ctrStream c p = ctrStream c' p := by
    funext i; unfold ctrStream; split_ifs with hi
    · exact h ⟨i, hi⟩
    · rfl
  unfold ctrRes
  rw [hs]
  exact (searchSkipM_sim _ _ (hit 0 0) (HT.validDigits 0) (CR 0) 0 SKIP_K (ctrStream c' p) 0).1

theorem srchRun_indep (c c' : HTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (h : ∀ i : Fin (srchCap l.val), c (.srch ⟨l, tr, i⟩) = c' (.srch ⟨l, tr, i⟩)) :
    (srchRun c l tr).1 = (srchRun c' l tr).1 ∧ (srchRun c l tr).2.length = (srchRun c' l tr).2.length := by
  have hs : srchStream c l tr = srchStream c' l tr := by
    funext i; unfold srchStream; split_ifs with hi
    · exact h ⟨i, hi⟩
    · rfl
  unfold srchRun
  rw [hs]
  unfold srchProg0
  dsimp only
  split_ifs with hl
  · have hlike := fullU_like
      (up (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr)) (posOf l tr ⟨0, N_pos l⟩) l.val).ask
      (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr)).lv
      (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c' l tr)).lv
      (judge (l.val + 1) 0) (treeShape l.val) (ht l.val)
    exact hlike.sim (srchStream c' l tr) 0
  · have hlike := searchM_like
      (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr)).ask
      (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr)).lv
      (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c' l tr)).lv
      (treeShape 3) (ht 3)
    exact hlike.sim (srchStream c' l tr) 0

/-! ### 2. Locations, encodings, and dependency axioms -/

def rootLocOf (o : Option (VT × VT)) : Option Query :=
  o.map fun pair => asQuery (HT.parent 3 0 0 8 0 (nodes pair))

def keyLoc (seed : Seed) (c : HTab) : HKey → Option Query
  | .fts k =>
    let ab := ftsArgs seed c k
    some (asQuery (wire k.site ab.1 ab.2))
  | .prf ⟨⟨l, tr, g⟩, k⟩ =>
    some (asQuery (HT.block 9 l.val tr.val g.val k.val 0 0 (seed.setWidth 129) 0 0))
  | .chain ⟨lf, ci, st⟩ =>
    let p := posOf lf.1 lf.2.1 lf.2.2
    let es := if ci.val < L lf.1.val - 3 then [] else nonAbsEnds c lf
    some (asQuery (HT.step p lf.1.val ci.val st.val es (chainInput c lf ci st)))
  | .leaf lf =>
    let p := posOf lf.1 lf.2.1 lf.2.2
    some (asQuery (HT.leafBlock p lf.1.val (absEnds c lf)))
  | .ctr p i =>
    some (asQuery (HT.wordBlock p 0 i.val (ftsRoots c p)))
  | .srch ⟨l, tr, i⟩ =>
    (srchRun c l tr).2[i.val]?
  | .root =>
    rootLocOf (topPair c)

def keyEnc (c : HTab) : HKey → Answer ≃ Answer
  | .ctr p _ => shiftEquiv ⟨0, by decide⟩ ((sibLeaf0 c p).toNat % CT 0)
  | .srch ⟨l, tr, i⟩ =>
    if h : l.val < 3 then
      if ((srchRun c l tr).2[i.val]?.map fun q => q.2.toNat % 256 == 8) == some true then
        shiftEquiv ⟨l.val + 1, by omega⟩ ((sibLeafUp c l h tr).toNat % CT (l.val + 1))
      else Equiv.refl Answer
    else Equiv.refl Answer
  | _ => Equiv.refl Answer

private theorem rk_prf_lt_chain (pk : PrfKey) (ck : ChainKey) :
    (HKey.prf pk).rk < (HKey.chain ck).rk := by
  rcases ck with ⟨lf, ci, st⟩
  change 0 < if ci.val < L lf.1.val - 3 then 1000 + st.val else 1100 + st.val
  split_ifs <;> omega

private theorem rk_chain_step_lt (lf : LeafIdx) (ci : Fin (L lf.1.val)) (s : Nat)
    (hs1 : s + 1 < w lf.1.val - 1) :
    (HKey.chain ⟨lf, ci, ⟨s, Nat.lt_of_succ_lt hs1⟩⟩).rk < (HKey.chain ⟨lf, ci, ⟨s + 1, hs1⟩⟩).rk := by
  change (if ci.val < L lf.1.val - 3 then 1000 + s else 1100 + s) <
    (if ci.val < L lf.1.val - 3 then 1000 + (s + 1) else 1100 + (s + 1))
  split_ifs <;> omega

private theorem rk_chain_nonAbs_lt_abs (lf : LeafIdx) (ci1 ci2 : Fin (L lf.1.val))
    (st1 st2 : Fin (w lf.1.val - 1))
    (h1 : ci1.val < L lf.1.val - 3) (h2 : ¬ ci2.val < L lf.1.val - 3) :
    (HKey.chain ⟨lf, ci1, st1⟩).rk < (HKey.chain ⟨lf, ci2, st2⟩).rk := by
  change (if ci1.val < L lf.1.val - 3 then 1000 + st1.val else 1100 + st1.val) <
    (if ci2.val < L lf.1.val - 3 then 1000 + st2.val else 1100 + st2.val)
  rw [if_pos h1, if_neg h2]
  have hw := w_le_66 lf.1
  have hst := st1.isLt
  omega

private theorem rk_chain_lt_leaf (ck : ChainKey) (lf : LeafIdx) :
    (HKey.chain ck).rk < (HKey.leaf lf).rk := by
  rcases ck with ⟨lf', ci, st⟩
  change (if ci.val < L lf'.1.val - 3 then 1000 + st.val else 1100 + st.val) < 1200
  have hw := w_le_66 lf'.1
  have hst := st.isLt
  split_ifs <;> omega

private theorem rk_mrg48_lt_ctr (p : Pos) (i : Fin (width (48 - 48))) (p' : Pos) (j : Fin (CR 0)) :
    (HKey.fts (.mrg p ⟨48, by decide⟩ i)).rk < (HKey.ctr p' j).rk := by
  change 8 + 7 * 48 + 6 < 1300; decide

private theorem rk_leaf_lt_ctr (lf : LeafIdx) (p : Pos) (i : Fin (CR 0)) :
    (HKey.leaf lf).rk < (HKey.ctr p i).rk := by
  change 1200 < 1300; decide

private theorem rk_leaf_lt_srch (lf : LeafIdx) (sk : SrchKey) :
    (HKey.leaf lf).rk < (HKey.srch sk).rk := by
  rcases sk with ⟨l, tr, i⟩
  change 1200 < 2000 + i.val; omega

private theorem rk_srch_lt_srch (l : Fin 4) (tr : Fin (treeCount l.val))
    (j i : Fin (srchCap l.val)) (hji : j.val < i.val) :
    (HKey.srch ⟨l, tr, j⟩).rk < (HKey.srch ⟨l, tr, i⟩).rk := by
  change 2000 + j.val < 2000 + i.val; omega

private theorem rk_leaf_lt_root (lf : LeafIdx) :
    (HKey.leaf lf).rk < HKey.root.rk := by
  change 1200 < 2000 + srchCap 3; omega

private theorem rk_srch3_lt_root (j : Fin (srchCap lTop.val)) :
    (HKey.srch ⟨lTop, trTop, j⟩).rk < HKey.root.rk := by
  change 2000 + j.val < 2000 + srchCap 3
  exact Nat.add_lt_add_left j.isLt 2000

theorem srchRun_congr (c c' : HTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (hl : ∀ idx, c (.leaf ⟨l, tr, idx⟩) = c' (.leaf ⟨l, tr, idx⟩))
    (hs : ∀ i : Fin (srchCap l.val), c (.srch ⟨l, tr, i⟩) = c' (.srch ⟨l, tr, i⟩)) :
    srchRun c l tr = srchRun c' l tr := by
  have hll : leafList c l tr = leafList c' l tr := leafList_dep c c' l tr hl
  have hp : srchProg0 c l tr = srchProg0 c' l tr := by unfold srchProg0; rw [hll]
  have hst : srchStream c l tr = srchStream c' l tr := by
    funext j; unfold srchStream
    by_cases hj : j < srchCap l.val
    · rw [dif_pos hj, dif_pos hj]; exact hs ⟨j, hj⟩
    · rw [dif_neg hj, dif_neg hj]
  unfold srchRun
  exact congrArg₂ (fun f p => runS f p 0) hst hp

private theorem keyLoc_dep_chain (seed : Seed) (c c' : HTab) (ck : ChainKey)
    (h : ∀ j, j.rk < (HKey.chain ck).rk → c j = c' j) :
    keyLoc seed c (.chain ck) = keyLoc seed c' (.chain ck) := by
  rcases ck with ⟨lf, ci, st⟩
  have hprf : grpCoefsOf c (leafGrp lf) = grpCoefsOf c' (leafGrp lf) :=
    grpCoefsOf_dep c c' _ fun k => h (.prf ⟨leafGrp lf, k⟩) (rk_prf_lt_chain _ _)
  have hci : chainInput c lf ci st = chainInput c' lf ci st := by
    rcases st with ⟨s, hs⟩
    cases s with
    | zero => change startOf (grpCoefsOf c _) _ _ = startOf (grpCoefsOf c' _) _ _; rw [hprf]
    | succ s =>
      change reduce chainRadix (c (.chain ⟨lf, ci, ⟨s, _⟩⟩)) =
        reduce chainRadix (c' (.chain ⟨lf, ci, ⟨s, _⟩⟩))
      rw [h (.chain ⟨lf, ci, ⟨s, Nat.lt_of_succ_lt hs⟩⟩) (rk_chain_step_lt lf ci s hs)]
  have hna : ci.val < L lf.1.val - 3 ∨ nonAbsEnds c lf = nonAbsEnds c' lf := by
    by_cases hlt : ci.val < L lf.1.val - 3
    · exact .inl hlt
    · right
      unfold nonAbsEnds chainEnd
      exact congrArg List.ofFn (funext fun i => by
        rw [h (.chain ⟨lf, ⟨i.val, _⟩, ⟨w lf.1.val - 2, _⟩⟩)
          (rk_chain_nonAbs_lt_abs lf ⟨i.val, _⟩ ci _ st i.isLt hlt)])
  dsimp only [keyLoc]
  rw [hci]
  rcases hna with hlt | heq
  · rw [if_pos hlt, if_pos hlt]
  · by_cases hlt : ci.val < L lf.1.val - 3
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt, heq]

private theorem keyLoc_dep_leaf (seed : Seed) (c c' : HTab) (lf : LeafIdx)
    (h : ∀ j, j.rk < (HKey.leaf lf).rk → c j = c' j) :
    keyLoc seed c (.leaf lf) = keyLoc seed c' (.leaf lf) := by
  dsimp only [keyLoc]
  have hae : absEnds c lf = absEnds c' lf := by
    unfold absEnds chainEnd
    exact congrArg List.ofFn (funext fun i => by
      rw [h (.chain _) (rk_chain_lt_leaf _ lf)])
  rw [hae]

private theorem keyLoc_dep_srch (seed : Seed) (c c' : HTab) (sk : SrchKey)
    (h : ∀ j, j.rk < (HKey.srch sk).rk → c j = c' j) :
    keyLoc seed c (.srch sk) = keyLoc seed c' (.srch sk) := by
  rcases sk with ⟨l, tr, i⟩
  have hll : leafList c l tr = leafList c' l tr :=
    leafList_dep c c' l tr fun idx => h (.leaf ⟨l, tr, idx⟩) (rk_leaf_lt_srch _ _)
  have hp : srchProg0 c l tr = srchProg0 c' l tr := by unfold srchProg0; rw [hll]
  dsimp only [keyLoc]
  unfold srchRun
  rw [hp]
  exact runS_dep (srchProg0 c' l tr) fun j hj => by
    have hjc : j < srchCap l.val := lt_trans hj i.isLt
    unfold srchStream
    rw [dif_pos hjc, dif_pos hjc]
    exact h (.srch ⟨l, tr, ⟨j, hjc⟩⟩) (rk_srch_lt_srch l tr ⟨j, hjc⟩ i hj)

theorem srchVal_congr (c c' : HTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (hl : ∀ idx, c (.leaf ⟨l, tr, idx⟩) = c' (.leaf ⟨l, tr, idx⟩))
    (hs : ∀ j : Fin (srchCap l.val), c (.srch ⟨l, tr, j⟩) = c' (.srch ⟨l, tr, j⟩)) :
    srchVal c l tr = srchVal c' l tr :=
  congrArg Prod.fst (srchRun_congr c c' l tr hl hs)

private theorem keyLoc_dep_root (seed : Seed) (c c' : HTab)
    (h : ∀ j, j.rk < HKey.root.rk → c j = c' j) :
    keyLoc seed c .root = keyLoc seed c' .root :=
  congrArg rootLocOf <|
    srchVal_congr c c' lTop trTop
      (fun idx => h (.leaf ⟨lTop, trTop, idx⟩) (rk_leaf_lt_root _))
      (fun j => h (.srch ⟨lTop, trTop, j⟩) (rk_srch3_lt_root j))

theorem keyLoc_dep (seed : Seed) (c c' : HTab) (k : HKey)
    (h : ∀ j, j.rk < k.rk → c j = c' j) :
    keyLoc seed c k = keyLoc seed c' k := by
  cases k with
  | fts fk =>
    dsimp only [keyLoc]
    rw [ftsArgs_dep seed c c' fk h]
  | prf _ => rfl
  | chain ck => exact keyLoc_dep_chain seed c c' ck h
  | leaf lf => exact keyLoc_dep_leaf seed c c' lf h
  | ctr p i =>
    dsimp only [keyLoc, ftsRoots, ftsNode]
    rw [h (.fts (.mrg p ⟨48, by decide⟩ ⟨0, by decide⟩)) (rk_mrg48_lt_ctr p _ p i),
        h (.fts (.mrg p ⟨48, by decide⟩ ⟨1, by decide⟩)) (rk_mrg48_lt_ctr p _ p i)]
  | srch sk => exact keyLoc_dep_srch seed c c' sk h
  | root => exact keyLoc_dep_root seed c c' h

theorem keyEnc_dep (c c' : HTab) (k : HKey)
    (h : ∀ j, j.rk < k.rk → c j = c' j) :
    keyEnc c k = keyEnc c' k := by
  cases k with
  | ctr p i =>
    dsimp only [keyEnc, sibLeaf0, leafVal]
    rw [h (.leaf _) (rk_leaf_lt_ctr _ p i)]
  | srch sk =>
    rcases sk with ⟨l, tr, i⟩
    dsimp only [keyEnc]
    by_cases hl : l.val < 3
    · rw [dif_pos hl, dif_pos hl]
      have hll : leafList c l tr = leafList c' l tr :=
        leafList_dep c c' l tr fun idx => h (.leaf ⟨l, tr, idx⟩) (rk_leaf_lt_srch _ _)
      have hp : srchProg0 c l tr = srchProg0 c' l tr := by unfold srchProg0; rw [hll]
      have hq : (srchRun c l tr).2[i.val]? = (srchRun c' l tr).2[i.val]? := by
        unfold srchRun; rw [hp]
        exact runS_dep (srchProg0 c' l tr) fun j hj => by
          have hjc : j < srchCap l.val := lt_trans hj i.isLt
          unfold srchStream
          rw [dif_pos hjc, dif_pos hjc]
          exact h (.srch ⟨l, tr, ⟨j, hjc⟩⟩) (rk_srch_lt_srch l tr ⟨j, hjc⟩ i hj)
      have hsib : sibLeafUp c l hl tr = sibLeafUp c' l hl tr := by
        dsimp only [sibLeafUp, leafVal]
        rw [h (.leaf _) (rk_leaf_lt_srch _ _)]
      rw [hq, hsib]
    · rw [dif_neg hl, dif_neg hl]
  | fts _ | prf _ | chain _ | leaf _ | root => rfl

/-! ### 3. Search log properties -/

theorem treeShape_fits (l : Fin 4) : Fits (treeShape l.val) (ht l.val) :=
  (okb_sound (Budget.wellformed l.val l.isLt).1).1

theorem treeShape_ht (l : Fin 4) : ht l.val ≤ 10 :=
  (Budget.wellformed l.val l.isLt).2.2.2

theorem srchRun_props (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) :
    (srchRun c l tr).2.Nodup ∧
    (srchRun c l tr).2.length ≤ srchCap l.val ∧
    ∀ q ∈ (srchRun c l tr).2,
      (∃ j i n a b, At (treeShape l.val) (ht l.val) 0 j i n ∧
        j < ht l.val ∧ 1 ≤ j ∧ j ≤ 10 ∧ i < 1024 ∧ n < 128 ∧
        q = asQuery (HT.parent l.val tr.val i (j - 1) n (a, b))) ∨
      (∃ (hl : l.val < 3) (a b : Node),
        q = asQuery (HT.wordBlock (posOf l tr ⟨0, N_pos l⟩) (l.val + 1) 0 (a, b))) := by
  set p := posOf l tr ⟨0, N_pos l⟩
  set ctx := context p l.val (leafList c l tr)
  have htr : HT.tree p l.val = tr.val := tree_posOf l tr ⟨0, N_pos l⟩
  have hwf := okb_sound (Budget.wellformed l.val l.isLt).1
  have hfits : Fits (treeShape l.val) (ht l.val) := hwf.1
  have hht_le : ht l.val ≤ 10 := treeShape_ht l
  have hhard : (treeShape l.val).hard = HB l.val := treeShape_hard l
  have hsite : ∀ j i n, At (treeShape l.val) (ht l.val) 0 j i n →
      1 ≤ j ∧ j ≤ 10 ∧ i < 1024 ∧ n < 128 := by
    intro j i n ha
    have ⟨hj1, hn, _⟩ := hwf.2.2.2 0 j i n ha
    have ⟨hj2, hi⟩ := ha.anc hfits
    have hi' := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hi
    have hpow : 2 ^ (ht l.val - j) ≤ 1024 :=
      (Nat.pow_le_pow_right (by decide) (show ht l.val - j ≤ 10 by omega)).trans (by decide)
    exact ⟨hj1, hj2.trans hht_le, hi'.trans_le hpow, hn⟩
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
    have hnd : (srchRun c l tr).2.Nodup := by unfold srchRun; rw [← hask]; exact hnd_h h0
    have hlen : (srchRun c l tr).2.length ≤ srchCap l.val := by
      unfold srchRun srchCap
      rw [← hask, if_pos hl, ← hhard]
      simp only [srchProg0, if_pos hl, hsh]
      exact fullU_calls h0 (up ctx p l.val) (judge (l.val + 1) 0) b (mT l.val) tl tr' (ht l.val)
    refine ⟨hnd, hlen, fun q hq => ?_⟩
    unfold srchRun at hq; rw [← hask] at hq
    simp only [srchProg0, if_pos hl, hsh] at hq
    obtain ⟨qsL, qsR, offs, hL, hR, hperm, _, _, _, _⟩ :=
      fullU_log h0 (up ctx p l.val) (judge (l.val + 1) 0) b (mT l.val) tl tr' (ht l.val)
    have hfits' : Fits (.join b (mT l.val) tl tr') (ht l.val) := by
      rwa [hsh, if_pos hl] at hfits
    rcases List.mem_append.1 (hperm.mem_iff.1 hq) with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨j, i, n, a, b', gat, rfl⟩ := (fit_Lx h0 _ tl (ht l.val - 1) 0).at _ _ _ (hL.1 _ hm)
        have hlt : j < ht l.val := by have := (gat.anc hfits'.2.1).1; have := hfits'.1; omega
        have hat : At (treeShape l.val) (ht l.val) 0 j i n := by
          rw [hsh, if_pos hl]; exact .inr (.inl gat)
        obtain ⟨hj1, hj2, hi, hn⟩ := hsite j i n hat
        left
        refine ⟨j, i, n, a, b', hat, hlt, hj1, hj2, hi, hn, ?_⟩
        simp only [up, if_neg (Nat.ne_of_lt hlt), ctx, context, htr]
      · obtain ⟨j, i, n, a, b', gat, rfl⟩ := (fit_Lx h0 _ tr' (ht l.val - 1) 1).at _ _ _ (hR.1 _ hm)
        have hlt : j < ht l.val := by have := (gat.anc hfits'.2.2).1; have := hfits'.1; omega
        have hat : At (treeShape l.val) (ht l.val) 0 j i n := by
          rw [hsh, if_pos hl]; exact .inr (.inr gat)
        obtain ⟨hj1, hj2, hi, hn⟩ := hsite j i n hat
        left
        refine ⟨j, i, n, a, b', hat, hlt, hj1, hj2, hi, hn, ?_⟩
        simp only [up, if_neg (Nat.ne_of_lt hlt), ctx, context, htr]
    · obtain ⟨pr, _, rfl⟩ := List.mem_map.1 hm
      right
      refine ⟨hl, pr.1, pr.2, ?_⟩
      simp only [up, if_true]
  · have hl3 : l.val = 3 := by omega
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
    have hnd : (srchRun c l tr).2.Nodup := by unfold srchRun; rw [← hask]; exact hnd_h h0
    have hlen : (srchRun c l tr).2.length ≤ srchCap l.val := by
      unfold srchRun srchCap
      rw [← hask, if_neg hl, ← hl3, ← hhard, hl3]
      simp only [srchProg0, if_neg hl]
      exact search2_calls h0 ctx (treeShape 3) (ht 3)
    refine ⟨hnd, hlen, fun q hq => ?_⟩
    unfold srchRun at hq; rw [← hask] at hq
    simp only [srchProg0, if_neg hl] at hq
    have hsh3 : treeShape 3 = .join b 1 tl tr' := by simpa [hl3, hl] using hsh
    rw [hsh3] at hq
    have hfits3 : Fits (.join b 1 tl tr') (ht 3) := by rw [← hsh3, ← hl3]; exact hfits
    obtain ⟨j, i, n, a, b', hatLR, rfl⟩ := onlyQueries_mem_asked (onlyQ_searchM_at ctx b 1 tl tr' (ht 3)) h0 q hq
    have hat : At (treeShape l.val) (ht l.val) 0 j i n := by
      rw [hl3, hsh3]
      rcases hatLR with h1 | h2
      · exact .inr (.inl h1)
      · exact .inr (.inr h2)
    have hlt : j < ht l.val := by
      rw [hl3]
      have := hfits3.1
      rcases hatLR with h1 | h2
      · have := (h1.anc hfits3.2.1).1; omega
      · have := (h2.anc hfits3.2.2).1; omega
    obtain ⟨hj1, hj2, hi, hn⟩ := hsite j i n hat
    left
    refine ⟨j, i, n, a, b', hat, hlt, hj1, hj2, hi, hn, ?_⟩
    simp only [ctx, context, htr]

#print axioms ctrRes_indep
#print axioms srchRun_indep
#print axioms keyLoc_dep
#print axioms keyEnc_dep
#print axioms srchRun_props

end ShrincsGolfCandidate.Match.Tapered.Comparison
