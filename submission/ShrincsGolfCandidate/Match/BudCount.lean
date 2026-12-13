import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.Counts
import ShrincsGolfCandidate.S2795.Infra
import ShrincsGolfCandidate.Match.NumSheet

/-!
# Compressions of verify (`BudCount.lean`)

From `S2795/Counts.lean`. `compBlocks_verifyIdeal_le`: at most `VERIFY_COMPS + 2` for every oracle and every input.
-/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.S2795.Scheme.Counts (cntRow cntRow_eq totRow totRow_eq unrankHalf_spec splitFind_spec sum_getD)
open ShrincsGolfCandidate.S2795 (cntW splitFind unrankHalf)
open ShrincsGolfCandidate.CodeW (words words_spec words_length)

/-! ### Parts -/

theorem totRow_all : ∀ l < 4, N_HTX l = totRow (htW l) (htV l) (htLeft l) (htRight l) := by decide +kernel

/-- Length and digit sum of word number `r`. -/
theorem unrankWots_sum {l r : Nat} (hl : l < 4) (hr : r < N_HTX l) : (unrankWots l r).length = htL l ∧ (unrankWots l r).sum = htV l := by
  have hh : htLeft l + htRight l = htL l := by unfold htLeft htRight; omega
  rw [totRow_all l hl, totRow_eq (by interval_cases l <;> decide)] at hr
  have h1 := splitFind_spec (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r (by omega) (by simpa only [Nat.zero_add] using hr)
  simp only [unrankWots]
  generalize splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r = x at h1 ⊢
  have hR : 0 < cntW (htW l) (htRight l) (htV l - x.1) := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h1; simp at h1
  have a := unrankHalf_spec (htW l) (htLeft l) x.1 _ ((Nat.div_lt_iff_lt_mul hR).2 h1.2)
  have b := unrankHalf_spec (htW l) (htRight l) (htV l - x.1) _ (Nat.mod_lt x.2 hR)
  rw [List.length_append, List.sum_append, a.1, a.2, b.1, b.2]
  omega

theorem cost_htChain (h : Hash) (l tree lf ch : Nat) : ∀ n st nd, compBlocks h (htChainM l tree lf ch st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [htChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireF, cost_htChain h l tree lf ch n]; omega

theorem foldA_add (l : Nat) : Fold.foldA l + 3 = htL l := by unfold Fold.foldA htL; split <;> omega

theorem blocks_wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : (Scheme.Fold.wireFold l tree lf c st x t).blocks = 1 := mkQuery_blocks 1 (by decide) _
theorem blocks_wireFoldLeaf (l tree lf : Nat) (es : List Node) : (Scheme.Fold.wireFoldLeaf l tree lf es).blocks = 1 := mkQuery_blocks 1 (by decide) _

theorem cost_foldChain (h : Hash) (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, compBlocks h (Scheme.Fold.foldChainM l tree lf ch es st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [Scheme.Fold.foldChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireFold, cost_foldChain h l tree lf ch es n]; omega

theorem cost_ftsChain (h : Hash) (pos r ow d idx : Nat) : ∀ n st nd, compBlocks h (ftsChainM pos r ow d idx st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [ftsChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, cost_ftsChain h pos r ow d idx n]; omega

theorem cost_coefs (h : Hash) (seed : BitVec 128) (l tree g : Nat) : compBlocks h (coefsM seed l tree g) = grpCalls l g := by
  rw [coefsM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Finset.sum_congr rfl fun j _ => by
    rw [compBlocks_hQuery, blocks_wirePrfHt], Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- A leaf, for digits of the right size. -/
theorem cost_htLeafD (h : Hash) (l tree lf : Nat) (coefs ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeafM l tree lf coefs ds) = htL l * (htW l - 1) + 1 + dblN l := by
  have e : ∀ c, htW l - 1 - ds.getD c 0 + ds.getD c 0 = htW l - 1 := fun c => Nat.sub_add_cancel (hd c)
  simp only [htLeafM, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wireFoldLeaf, Scheme.Fold.cost_leafFinM, compBlocks_seqM, cost_htChain, cost_foldChain, Nat.add_zero, e, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [← foldA_add l, Nat.add_mul]; omega

theorem cost_htLeaf (h : Hash) (l tree lf : Nat) (coefs : List Nat) :
    compBlocks h (htLeafM l tree lf coefs []) = htL l * (htW l - 1) + 1 + dblN l := cost_htLeafD h l tree lf coefs [] (by simp)

theorem cost_htLeaves (h : Hash) (seed : BitVec 128) (l tree : Nat) : compBlocks h (htLeavesM seed l tree none []) =
    ∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * (htL l * (htW l - 1) + 1 + dblN l)) := by
  rw [htLeavesM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Nat.add_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, compBlocks_bind, cost_coefs, compBlocks_seqM, Finset.sum_congr rfl fun j _ => cost_htLeaf h l tree _ _,
    Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem keygen_leaves : ∑ g ∈ Finset.range (nGrps 3), (grpCalls 3 g + grpLeaves 3 g * (htL 3 * (htW 3 - 1) + 1 + dblN 3)) = KEYGEN_LEAVES := by
  decide +kernel

theorem cost_ftsNode (h : Hash) (pos r ow d idx : Nat) (a b : Node) : compBlocks h (ftsNodeM pos r ow d idx a b) = 1 := by
  rw [ftsNodeM, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wireBgsNode]

theorem cost_ftsClimb (h : Hash) (pos r ow : Nat) (ds : List Nat) (eds : Nat → Node) : ∀ n idx cur,
    compBlocks h (ftsVerifyClimbM pos r ow ds eds n idx cur) =
      (∑ d ∈ Finset.range n, (cap r d + ds.getD d 0)) + (n - 1)
  | 0, _, _ => by rw [ftsVerifyClimbM, compBlocks_pure, Finset.sum_range_zero]
  | d + 1, idx, cur => by
    rw [ftsVerifyClimbM, Finset.sum_range_succ]
    simp only [compBlocks_bind, cost_ftsChain]
    by_cases c : d = 0
    · subst c
      rw [if_pos rfl, compBlocks_pure, Finset.sum_range_zero]; omega
    · rw [if_neg c, compBlocks_bind, cost_ftsNode, cost_ftsClimb h pos r ow ds eds d]
      omega

theorem digits_mem (c : Choice) {r : Nat} (hr : r < 15) : c.digits r ∈ words r := by
  rw [Choice.digits, dif_pos hr, digitsOf]
  have : (c.wd ⟨r, hr⟩).val < (words r).length := (c.wd ⟨r, hr⟩).isLt.trans_eq (words_length r hr).symm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
  exact List.getElem_mem this

/-- Cost of round `r`. -/
def rdCost (r : Nat) : Nat :=
  (∑ d ∈ Finset.range (roundL r), cap r d) + roundE r + (roundL r - 1) + if r = 14 then 0 else 1

theorem caps_length : ∀ r < 15, (caps r).length = roundL r + if r = 14 then 1 else 0 := by decide

/-! ### Extra merge calls on a verification path -/

open ShrincsGolfCandidate.CodeW.Mean (owner_succ leaf_lt)

private theorem lane_lt (U : Nat) (c : Choice) {r : Nat} (hr : 0 < r) :
    smLane (owner U c r) < 8 := by
  obtain _ | r := r
  · omega
  unfold smLane
  rw [CodeW.owner]
  unfold child
  split <;> omega

/-- Each middle round shifts the two low octal digits up one place. -/
private theorem lane_shift (U : Nat) (c : Choice) {r : Nat} (lo : 2 ≤ r) (hi : r < 14) :
    smLane (owner U c (r + 1)) = owner U c r / 8 % 8 ∧
    owner U c (r + 1) / 8 % 8 = owner U c r % 8 := by
  have hl := leaf_lt c r
  have e : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos hi]
  rw [e] at hl
  have shift : owner U c (r + 1) / 8 = owner U c r % 64 := by
    rw [owner_succ U c (by omega), e, Nat.mod_mul_right_div_self _ 8 64]
    congr 1
    omega
  unfold smLane
  rw [← Nat.div_div_eq_div_mul _ 8 8, shift, Nat.mod_mul_right_div_self _ 8 8,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 64)]
  exact ⟨rfl, rfl⟩

private theorem lane_digit (U : Nat) (c : Choice) {r i : Nat}
    (lo : 2 ≤ r) (hi : r + i < 14) (hi' : i < 3) :
    owner U c r / 8 ^ (2 - i) % 8 = smLane (owner U c (r + i)) := by
  interval_cases i
  · exact Nat.mod_eq_of_lt (lane_lt U c (r := r) (by omega))
  · exact (lane_shift U c lo (by omega)).1.symm
  · rw [(lane_shift U c (r := r + 1) (by omega) (by omega)).1,
      (lane_shift U c lo (by omega)).2]
    exact congrArg (· % 8) (Nat.div_one _)

/-- The mask counts low lanes strictly later in the same four-round block. -/
private theorem ahead_path (U : Nat) (c : Choice) {r n : Nat}
    (lo : 2 ≤ r) (hi : r + n ≤ 14) (hn : n ≤ 3) :
    smAhead (owner U c r) n =
      (((List.range n).map fun i => smLane (owner U c (r + i))).filter (· < 3)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smAhead, lane_digit U c lo (by omega) (by omega), ih (by omega) (by omega),
      List.range_succ, List.map_append, List.map_singleton]
    simp only [← List.countP_eq_length_filter, List.countP_append, List.countP_singleton,
      decide_eq_true_eq]

private theorem extra_block (U : Nat) (c : Choice) (r : Nat)
    (lo : 2 ≤ r) (hi : r + 4 ≤ 14) (start : (r - 2) % 4 = 0) :
    (((List.range 4).map (r + ·)).filter fun k =>
      smExtra k (owner U c k) (c.leaf k)).length ≤ 2 := by
  rw [List.filter_map, List.length_map]
  have lanes := smExtra_lanes _ (lane_lt U c (r := r) (by omega))
    _ (lane_lt U c (r := r + 1) (by omega)) _ (lane_lt U c (r := r + 2) (by omega))
    _ (lane_lt U c (r := r + 3) (by omega))
  refine le_of_eq_of_le (congrArg List.length (List.filter_congr ?_)) lanes
  intro i hi'
  rw [List.mem_range] at hi'
  have rest : smRest (r + i) = 3 - i := by unfold smRest; omega
  have step : child (r + i) (owner U c (r + i)) (c.leaf (r + i)) =
      owner U c (r + i + 1) := (owner_succ U c (by omega)).symm
  simp only [Function.comp_apply, smExtra, smMasked, step, rest, show 2 ≤ r + i by omega,
    show r + i < 14 by omega, true_and]
  rw [ahead_path U c (by omega) (by omega) (by omega), Bool.and_comm]
  interval_cases i <;> rfl

private theorem extra_off {r : Nat} (hr : r < 2 ∨ 14 ≤ r) (ow lf : Nat) :
    smExtra r ow lf = false := by
  have h : smMasked r (child r ow lf) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := smMasked_round h
    omega
  simp only [smExtra, h, Bool.false_and]

theorem smExtra_path (U : Nat) (c : Choice) :
    ((List.range 15).filter fun r => smExtra r (owner U c r) (c.leaf r)).length ≤ 6 := by
  rw [show List.range 15 = [0, 1] ++ (List.range 4).map (2 + ·) ++
      (List.range 4).map (6 + ·) ++ (List.range 4).map (10 + ·) ++ [14] from rfl]
  simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil,
    extra_off (r := 0) (by decide), extra_off (r := 1) (by decide),
    extra_off (r := 14) (by decide), Bool.false_eq_true, if_false, List.length_nil]
  have b0 := extra_block U c 2 (by decide) (by decide) (by decide)
  have b1 := extra_block U c 6 (by decide) (by decide) (by decide)
  have b2 := extra_block U c 10 (by decide) (by decide) (by decide)
  omega

theorem cost_ftsVerifyMerge (h : Hash) (pos r ow lf : Nat) (t : Node × Node) :
    compBlocks h (ftsVerifyMergeM pos r ow lf t) = 1 + if smExtra r ow lf then 1 else 0 := by
  by_cases e : smExtra r ow lf <;>
    simp only [ftsVerifyMergeM, e, Bool.false_eq_true, ↓reduceIte, compBlocks_bind, compBlocks_hQuery,
      blocks_wireBgsMerge, compBlocks_pure, Nat.add_zero]

private theorem filter_step (f : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter f).length =
      ((List.range n).filter f).length + if f n then 1 else 0 := by
  rw [List.range_succ, ← List.countP_eq_length_filter, List.countP_append,
    List.countP_singleton, List.countP_eq_length_filter]

theorem cost_ftsRounds (h : Hash) (gd : GoodDigest) (p : ParsedSig) : ∀ n t, n ≤ 15 →
    compBlocks h (ftsVerifyRoundsM gd p n t) = (∑ r ∈ Finset.range n, rdCost r) +
      ((List.range n).filter fun r => smExtra r (gd.owner r) (gd.ch.leaf r)).length
  | 0, _, _ => rfl
  | r + 1, t, hn => by
    have hw := words_spec r (by omega) _ (digits_mem gd.ch (r := r) (by omega))
    have hs := sum_getD _ _ (hw.1.trans (caps_length r (by omega)))
    rw [hw.2.1] at hs
    rw [ftsVerifyRoundsM, Finset.sum_range_succ, filter_step]
    rw [rdCost]
    by_cases c : r = 14
    · subst c
      rw [if_pos rfl, Finset.sum_range_succ] at hs
      simp only [if_true, compBlocks_bind, cost_ftsChain, cost_ftsClimb,
        extra_off (r := 14) (by decide), Bool.false_eq_true, if_false]
      rw [cost_ftsRounds h gd p 14 _ (by omega), Finset.sum_add_distrib]
      change _ + (gd.ch.digits 14).getD 2 0 = _ at hs
      omega
    · rw [if_neg c, Nat.add_zero] at hs
      simp only [if_neg c, compBlocks_bind, cost_ftsVerifyMerge, cost_ftsClimb]
      rw [cost_ftsRounds h gd p r _ (by omega), Finset.sum_add_distrib, hs]
      omega

theorem rounds_total : ∑ r ∈ Finset.range 15, rdCost r = 525 := by decide +kernel

theorem cost_ftsRounds_full (h : Hash) (gd : GoodDigest) (p : ParsedSig) (t : Node × Node) :
    compBlocks h (ftsVerifyRoundsM gd p ROUNDS t) = 525 +
      ((List.range 15).filter fun r => smExtra r (gd.owner r) (gd.ch.leaf r)).length := by
  rw [cost_ftsRounds h gd p 15 t le_rfl, rounds_total]

theorem decodeHWots_sum {l : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} {c : Nat} (e : decodeHWots l a = some (ds, c)) :
    ds.length = htL l ∧ ds.sum = htV l := by
  simp only [decodeHWots] at e
  split_ifs at e
  have e1 : unrankWots l (hWotsX a % N_HTX l) = ds := congrArg Prod.fst (Option.some.inj e)
  rw [← e1]
  exact unrankWots_sum hl (Nat.mod_lt _ (by interval_cases l <;> decide))

theorem climb_cost (h : Hash) {ask : Nat → Nat → Node → Node → Query} (ha : ∀ k i a b, (ask k i a b).blocks = 1) (sib : Nat → Node → Node) :
    ∀ n k idx cur, compBlocks h (climbM ask sib n k idx cur) = n
  | 0, _, _, _ => rfl
  | n + 1, k, idx, cur => by
    rw [climbM]
    simp only [compBlocks_bind, compBlocks_hQuery, ha, climb_cost h ha sib n]
    omega

theorem blocks_HN (l tree i k n : Nat) (a b : Node) : (wireHN l tree i k n a b).blocks = 1 := mkQuery_blocks 1 (by decide) _
theorem blocks_rootN (pos ow n : Nat) (a b : Node) : (wireRootN pos ow n a b).blocks = 1 := mkQuery_blocks 1 (by decide) _

theorem cost_ftsVerify (h : Hash) (gd : GoodDigest) (p : ParsedSig) : compBlocks h (ftsVerifyM gd p) = 529 + gd.pos.sh +
    ((List.range 15).filter fun r => smExtra r (gd.owner r) (gd.ch.leaf r)).length := by
  rw [ftsVerifyM]
  simp only [compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_rootN, climb_cost h (fun k i a b => blocks_wireBgsMerkle _ k i a b)]
  rw [cost_ftsRounds_full, HTPos.uLog]
  omega

theorem cost_pkChainM (h : Hash) (p : Node × Node) : compBlocks h (pkChainM p) = 3 := by
  simp only [pkChainM, compBlocks_bind, compBlocks_hQuery, blocks_HN, blocks_wireHRep, compBlocks_pure]

/-- Cost of layer `l`, plus 1 for a shallow leaf. -/
def lyCost (l : Nat) : Nat := htV l + htHeight l + 1 + dblN l + if l = 3 then 3 else 0

theorem cost_layer (h : Hash) (p : HTPos) (sg : ParsedSig) (pkSum authTop : Nat) {l : Nat} (hl : l < 4) (msg : Node × Node) :
    compBlocks h (verifyLayerM p sg pkSum authTop l msg) + shallow l (p.leafAt l) ≤ lyCost l := by
  have hs : shallow l (p.leafAt l) < 2 := by unfold shallow; split_ifs <;> omega
  have hH : 9 ≤ htHeight l := by interval_cases l <;> decide
  rw [verifyLayerM]
  simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots]
  generalize evalWithAnswerFn h (hQuery _) = a
  rcases e : decodeHWots l a with _ | ⟨ds, carry⟩
  · simp only [compBlocks_pure, lyCost]; omega
  have hd := decodeHWots_sum hl e
  have hd' := sum_getD _ _ hd.1
  rw [hd.2, ← foldA_add l, Finset.sum_range_add] at hd'
  dsimp only
  by_cases ok : Fold.FoldOK l ds
  swap
  · rw [if_pos ok]; simp only [compBlocks_pure, lyCost]; omega
  rw [if_neg (not_not.2 ok)]
  rcases auth0Join l (sg.carried l) carry with _ | auth0
  · simp only [compBlocks_pure, lyCost]; omega
  simp only [Scheme.Fold.foldLeafM, Scheme.Fold.lowM, Scheme.Fold.highM, compBlocks_bind, compBlocks_seqM, cost_htChain, cost_foldChain, Nat.zero_add, compBlocks_hQuery, blocks_wireFoldLeaf,
    Scheme.Fold.cost_leafFinM, compBlocks_pure, lyCost, blocks_HN, climb_cost h (fun k i a b => blocks_HN l _ i k 0 a b), pathLen]
  by_cases c : l = 3
  · simp only [if_pos c, compBlocks_bind, compBlocks_pure, cost_pkChainM]
    omega
  · simp only [if_neg c, compBlocks_pure]
    omega

theorem layers_total : lyCost 0 + lyCost 1 + lyCost 2 + lyCost 3 = 1720 + (dblN 0 + dblN 1 + dblN 2 + dblN 3) := by decide

private theorem compBlocks_verifyBody_le (h : Hash)
    (dec : Option ParsedSig) (qMsg : ParsedSig → Query)
    (decH : BitVec 256 → Option (GoodDigest × Nat)) (join : ParsedSig → Nat → Option Nat)
    (pad : GoodDigest → ParsedSig → Bool)
    (fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node))
    (lay : GoodDigest → ParsedSig → Nat → Nat → Node × Node → OracleComp HashSpec (Option ((Node × Node) × PublicKey)))
    (pk : PublicKey) (B : Nat)
    (hq : ∀ sg, compBlocks h (hQuery (qMsg sg)) ≤ B)
    (hsum : ∀ sg gd authTop m0 m1 m2 m3,
      compBlocks h (hQuery (qMsg sg)) + compBlocks h (fts gd sg) +
      compBlocks h (lay gd sg authTop 0 m0) + compBlocks h (lay gd sg authTop 1 m1) +
      compBlocks h (lay gd sg authTop 2 m2) + compBlocks h (lay gd sg authTop 3 m3) ≤ B) :
    compBlocks h (verifyBody dec qMsg decH join pad fts lay pk) ≤ B := by
  unfold verifyBody
  rcases dec with _ | sg
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  have hq' := hq sg
  rcases decH (evalWithAnswerFn h (hQuery (qMsg sg))) with _ | ⟨gd, carry⟩
  · simp only [compBlocks_pure]; omega
  dsimp only
  rcases join sg carry with _ | authTop
  · simp only [compBlocks_pure]; omega
  dsimp only
  by_cases hpad : (!pad gd sg) = true
  · rw [if_pos hpad]; simp only [compBlocks_pure]; omega
  rw [if_neg hpad]
  simp only [compBlocks_bind]
  generalize evalWithAnswerFn h (fts gd sg) = m0
  have hb := fun m1 m2 m3 => hsum sg gd authTop m0 m1 m2 m3
  rcases evalWithAnswerFn h (lay gd sg authTop 0 m0) with _ | ⟨m1, _⟩
  · simp only [compBlocks_pure]; have := hb 0 0 0; omega
  simp only [compBlocks_bind]
  rcases evalWithAnswerFn h (lay gd sg authTop 1 m1) with _ | ⟨m2, _⟩
  · simp only [compBlocks_pure]; have := hb m1 0 0; omega
  simp only [compBlocks_bind]
  rcases evalWithAnswerFn h (lay gd sg authTop 2 m2) with _ | ⟨m3, _⟩
  · simp only [compBlocks_pure]; have := hb m1 m2 0; omega
  simp only [compBlocks_bind]
  rcases evalWithAnswerFn h (lay gd sg authTop 3 m3) with _ | ⟨_, _⟩
  · simp only [compBlocks_pure]; have := hb m1 m2 m3; omega
  simp only [compBlocks_pure]; have := hb m1 m2 m3; omega

/-- On every route; a rejected signature may cost less. -/
theorem compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : Sig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS + 2 := by
  have T := layers_total
  refine compBlocks_verifyBody_le h (decodeSig sig) (fun sg => wireHMsg (widen sg.r) msg) decodeHMsg
    (fun sg c => authTopJoin sg.authTopRem c) (fun gd sg => padOK gd.pos sg)
    ftsVerifyM (fun gd sg authTop l m => verifyLayerM gd.pos sg (pkUnpackSum pk) authTop l m) pk
    (VERIFY_COMPS + 2)
    (fun sg => by simp only [compBlocks_hQuery, blocks_wireHMsg, VERIFY_COMPS]; omega)
    (fun sg gd authTop m0 m1 m2 m3 => by
      simp only [compBlocks_hQuery, blocks_wireHMsg, cost_ftsVerify, VERIFY_COMPS]
      have hextra := smExtra_path gd.pos.U gd.ch
      unfold GoodDigest.owner
      have c0 := cost_layer h gd.pos sg (pkUnpackSum pk) authTop (l := 0) (by decide) m0
      have c1 := cost_layer h gd.pos sg (pkUnpackSum pk) authTop (l := 1) (by decide) m1
      have c2 := cost_layer h gd.pos sg (pkUnpackSum pk) authTop (l := 2) (by decide) m2
      have c3 := cost_layer h gd.pos sg (pkUnpackSum pk) authTop (l := 3) (by decide) m3
      have hsh : gd.pos.sh = shallow 1 (gd.pos.leafAt 1) + shallow 3 (gd.pos.leafAt 3) := rfl
      omega)

end ShrincsGolfCandidate.S2769.Bud
