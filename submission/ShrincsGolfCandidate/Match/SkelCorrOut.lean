import ShrincsGolfCandidate.Match.SparseCorrect
import ShrincsGolfCandidate.Match.SignerUnsent
import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.Match.SkelCorrHt
import ShrincsGolfCandidate.Match.Bind2

/-! # The entire layer output agrees with recomputation for the same oracle. -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769.Scheme

attribute [local irreducible] evalWithAnswerFn Sparse.treeM Sparse.openM htTreeM htLeafM coefsM

theorem eval_signTopM (h : Hash) (seed : BitVec 128) (nds : List Node) (pair : VT × VT)
    (p : HTPos) (hlf : p.leafAt 3 < htN 3) (ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW 3 - 1) :
    evalWithAnswerFn h (signTopM seed ⟨nds, pair, cache3 h seed⟩ p ds) =
    evalWithAnswerFn h (do
      let co ← coefsM seed 3 0 (p.leafAt 3 / 12)
      let x ← htLeafM 3 0 (p.leafAt 3) co ds
      let path := authPath 3 (p.leafAt 3) nds pair
      pure (⟨0, path.2, x.2, path.1, (0, 0)⟩ : LayerOut)) := by
  have e := eval_leaf h seed 3 0 (p.leafAt 3) hd
  rw [coef] at e
  simp only [signTopM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_openM h seed _ hlf, e]

end ShrincsGolfCandidate.S2769.Corr

section E1SkelCorrLay

/-! # One layer, signed and verified (`SkelCorrLay.lean`): `signTreeM_made`, `signTopM_made`, `layer_fwd` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range xor_one_eq)
open ShrincsGolfCandidate.S2795.Correct (searchSkipM_spec)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafIdx_top leafAt_lt topM restM verifyLayerM_eq decode_spec wotsOK_getD)

variable (h : Hash)

theorem decodeTarget {l t : Nat} {a : BitVec 256} {ds : List Nat} (e : decodeHWotsTarget l t a = some ds) : decodeHWots l a = some (ds, t) := by
  unfold decodeHWotsTarget at e
  rcases hd : decodeHWots l a with _ | ⟨x, c⟩
  · rw [hd] at e; cases e
  · rw [hd] at e
    dsimp only at e
    split_ifs at e with hc
    rw [Option.some.injEq] at e
    rw [hc, e]

/-- Places of a leaf and of its sibling. -/
theorem leafAtIdx_self : ∀ l < 4, ∀ lf < htN l, leafAtIdx l (shallow l lf) (leafIdx l lf) = lf ∧ leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 ∧ lf ^^^ 1 < htN l ∧
    2 ≤ pathLen l lf := by
  decide +kernel

/-- Output of a successful layer. -/
structure Made (seed : BitVec 128) (p : HTPos) (l : Nat) (msg : Node × Node) (o : LayerOut) (ds : List Nat) (q : VT × VT) : Prop where
  ctr : o.ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) o.ctr msg.1 msg.2)) = some (ds, (auth0Strip l (leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1))).2)
  chains : o.chains = opened h seed l (htTree l p.nat) ds (p.leafAt l)
  pair : PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) q
  path : o.path = leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1) :: (openPair q (leafRoute l (p.leafAt l))).1
  nonce : o.nonce = (openPair q (leafRoute l (p.leafAt l))).2
  top : l ≠ 3 → o.top = nodesOf q

theorem authPath_eq (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 4) (tree : Nat) (q : VT × VT) : authPath l (p.leafAt l) (nodesL h seed l tree) q =
    (leafN h seed l tree (p.leafAt l ^^^ 1) :: (openPair q (leafRoute l (p.leafAt l))).1, (openPair q (leafRoute l (p.leafAt l))).2) := by
  obtain ⟨-, e, hx, -⟩ := leafAtIdx_self l hl _ (leafAt_lt p l hl)
  unfold authPath
  dsimp only
  rw [e, nodesL, getD_map_range _ _ hx]

/-- The search returns only words that pass `ok`. -/
theorem searchSkipM_ok {β : Type} (inp : Nat → Query) (dec : BitVec 256 → Option β) (ok : β → Bool) : ∀ fuel ctr k c x,
    evalWithAnswerFn h (searchSkipM inp dec ok fuel ctr k) = some (c, x) → ok x = true
  | 0, _, _, _, _, e => by rw [searchSkipM, evalWithAnswerFn_pure] at e; cases e
  | fuel + 1, ctr, k, c, x, e => by
    rw [searchSkipM.eq_def] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rcases hd : dec (h (inp ctr)) with _ | y
    · rw [hd] at e; exact searchSkipM_ok inp dec ok fuel _ _ c x e
    · rw [hd] at e
      dsimp only at e
      split_ifs at e with ho
      · rw [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ho
      · rcases k with _ | k
        · rw [evalWithAnswerFn_pure] at e; cases e
        · exact searchSkipM_ok inp dec ok fuel _ _ c x e

theorem skipOK_rule {l : Nat} {ds : List Nat} (e : skipOK l ds = true) : FoldOK l ds := (of_decide_eq_true e).2

/-- The leaf of layer `l` signs `msg` with the counter `ctr` and the word `ds`. -/
structure WordAt (seed : BitVec 128) (p : HTPos) (l : Nat) (msg : Node × Node) (ctr : Nat) (ds : List Nat) : Prop where
  lim : ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, (auth0Strip l (leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1))).2)

theorem eval_sib (seed : BitVec 128) (p : HTPos) (q3 : VT × VT) {l : Nat} (hl : l < 4) : ∃ co, (l ≠ 3 → co = coef h seed l (htTree l p.nat) ((p.leafAt l ^^^ 1) / 12)) ∧
    evalWithAnswerFn h (sibM seed ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ p l) = ⟨p.leafAt l ^^^ 1, co, leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1)⟩ := by
  by_cases hl3 : l = 3
  · subst hl3
    refine ⟨[], fun h => absurd rfl h, ?_⟩
    rw [sibM, if_pos rfl, evalWithAnswerFn_pure]
    dsimp only
    rw [authPath_eq h seed p hl, Bind2.tree_three p, List.getD_cons_zero]
  · have hg : (p.leafAt l ^^^ 1) / 12 = p.leafAt l / 12 := by rw [xor_one_eq]; split_ifs <;> omega
    have hsib := eval_leaf h seed l (htTree l p.nat) (p.leafAt l ^^^ 1) (ds := []) (fun c => by simp)
    rw [hg] at hsib
    refine ⟨_, fun _ => rfl, ?_⟩
    rw [sibM, if_neg hl3, evalWithAnswerFn_bind, evalWithAnswerFn_bind, hg,
      show evalWithAnswerFn h (coefsM seed l (htTree l p.nat) (p.leafAt l / 12)) = coef h seed l (htTree l p.nat) (p.leafAt l / 12) from rfl, hsib, evalWithAnswerFn_pure]

theorem accU_some {l cr : Nat} {a : BitVec 256} (e : accU (skipOK l) l cr a = true) : ∃ ds, decodeHWotsTarget l cr a = some ds ∧ skipOK l ds = true := by
  change (decodeHWotsTarget l cr a).any (skipOK l) = true at e
  rcases hd : decodeHWotsTarget l cr a with _ | ds
  · rw [hd] at e; cases e
  · rw [hd] at e; exact ⟨ds, rfl, e⟩

attribute [local irreducible] decodeHWotsTarget wireHWots wireHN merkleNodeOf in
/-- **One signed layer below the top**: it signs `msg`, and its top pair gives the leaf above its word, with counter 0. -/
theorem signTreeM_made (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) {msg : Node × Node} {ctr : Nat} {ds : List Nat} (hw : WordAt h seed p l msg ctr ds)
    {pre up : Pre} (h1 : pre.lf = p.leafAt l ^^^ 1) (h2 : pre.coefs = coef h seed l (htTree l p.nat) (pre.lf / 12)) (h3 : pre.nd = leafN h seed l (htTree l p.nat) pre.lf)
    (h4 : up.nd = leafN h seed (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1) ^^^ 1)) {o : LayerOut} {ds' : List Nat}
    (e : evalWithAnswerFn h (signTreeM seed p l ctr pre up ds) = .inr (o, ds')) : (∃ q, Made h seed p l msg o ds q) ∧ WordAt h seed p (l + 1) o.top 0 ds' := by
  have hl4 : l < 4 := by omega
  have hf := leafAt_lt p l hl4
  have hds := wotsOK_getD (decode_spec hl4 hw.dec).1
  have hK : 0 < htHeight l := by interval_cases l <;> decide
  have e1 : ((List.range (htN l)).map (leafOut h seed l (htTree l p.nat) (some pre) ds)).map Prod.fst = nodesL h seed l (htTree l p.nat) := List.map_map
  have e2 : ((List.range (htN l)).map (leafOut h seed l (htTree l p.nat) (some pre) ds)).map Prod.snd =
      (List.range (htN l)).map fun lf => (leafOut h seed l (htTree l p.nat) (some pre) ds lf).2 := List.map_map
  rw [signTreeM, evalWithAnswerFn_bind, eval_leaves h seed hl4 _ _ hds (by rintro q ⟨⟩; exact ⟨h2, h3⟩)] at e
  dsimp only at e
  rw [e1, e2, evalWithAnswerFn_bind] at e
  generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · cases e
  obtain ⟨g1, g2⟩ := Signer.fullU_good h _ _ _ _ _ hq
  have g1 := Signer.pair_congr h (c := upCtx (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)))
    (c' := htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) rfl hK (fun j hj => by
    funext i n a b; exact if_neg hj.ne) g1
  rw [show (upCtx (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))).ask (htHeight l) 0 0 q.1.val q.2.val =
    wireHWots (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) 0 q.1.val q.2.val from if_pos rfl] at g2
  obtain ⟨d, d1, d2⟩ := accU_some g2
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, d1, authPath_eq h seed p hl4] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
  refine ⟨⟨q, hw.lim, hw.rule, hw.dec, ?_, g1, rfl, rfl, fun _ => rfl⟩, ?_, skipOK_rule d2, ?_⟩
  · dsimp only
    rw [getD_map_range _ _ hf, leafOut]
    dsimp only
    rw [if_neg]
    simp only [Option.map_some, Option.some.injEq, h1]
    rw [xor_one_eq]; split_ifs <;> omega
  · show 0 < htMaxCtr (l + 1)
    interval_cases l <;> decide
  · rw [← h4]; exact decodeTarget d1

/-- **The signed top layer.** -/
theorem signTopM_made (seed : BitVec 128) (p : HTPos) (q3 : VT × VT) (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3) {msg : Node × Node} {ds : List Nat}
    (hw : WordAt h seed p 3 msg 0 ds) : Made h seed p 3 msg (evalWithAnswerFn h (signTopM seed ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ p ds)) ds q3 := by
  have ht := Bind2.tree_three p
  have hd := wotsOK_getD (decode_spec (by decide) hw.dec).1
  have hlf := eval_leaf h seed 3 0 (p.leafAt 3) hd
  rw [coef] at hlf
  rw [eval_signTopM h seed _ q3 p (leafAt_lt p 3 (by decide)) ds hd]
  dsimp only
  rw [authPath_eq h seed p (by decide)]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hlf]
  refine ⟨hw.lim, hw.rule, hw.dec, ?_, ?_, ?_, rfl, fun h => absurd rfl h⟩
  · rw [ht]
  · rw [ht]; exact h3
  · rw [ht]

/-! ### The verifier -/

theorem climb_congr (ask : Nat → Nat → Node → Node → Query) {s1 s2 : Nat → Node → Node} : ∀ n k idx cur, (∀ j < n, s1 (k + j) = s2 (k + j)) →
    climbM ask s1 n k idx cur = climbM ask s2 n k idx cur
  | 0, _, _, _, _ => rfl
  | n + 1, k, idx, cur, e => by
    have e0 : s1 k = s2 k := e 0 (Nat.succ_pos _)
    rw [climbM, climbM, e0]
    congr 1; funext a
    exact climb_congr ask n (k + 1) _ _ fun j hj => by rw [show k + 1 + j = k + (j + 1) by omega]; exact e _ (by omega)

/-- What the signature must hold at layer `l`. -/
structure Sent (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (o : LayerOut) : Prop where
  ctr : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = o.ctr
  non : sg.non l = o.nonce
  rem : sg.carried l = (auth0Strip l (o.path.getD 0 0)).1
  chain : ∀ c < htL l, sg.chainLike (1 + htChainOff l + c) = o.chains.getD c 0
  sib : ∀ j ≤ lvls l (p.leafAt l), ∀ cur, agree (layBits l (p.leafAt l) (j + 1)) cur (o.path.getD (j + 1) 0) = true →
    (l = 3 → j = lvls l (p.leafAt l) → pkSum % PK_R = pkSumOf cur (o.path.getD (j + 1) 0)) →
    sibOf p sg pkSum authTop l j cur = o.path.getD (j + 1) 0

/-- The end of a layer, from its ordered top pair. -/
theorem topM_fwd {p : HTPos} {sg : ParsedSig} {pkSum authTop l : Nat} {nd : Node} {t : Node × Node}
    (e : order (leafIdx l (p.leafAt l) / 2 ^ (lvls l (p.leafAt l) + 1)) nd (sibOf p sg pkSum authTop l (lvls l (p.leafAt l)) nd) = t) :
    evalWithAnswerFn h (topM p sg pkSum authTop l nd) = some (if l = 3 then ((0, 0), evalWithAnswerFn h (pkChainM t)) else (t, 0)) := by
  have hs : sibOf p sg pkSum authTop l (lvls l (p.leafAt l)) nd = if l = 3 then topJoin pkSum authTop nd else sibAt p sg (laySlot p l + lvls l (p.leafAt l)) nd := by simp [sibOf]
  rw [hs] at e
  have e2 : topM p sg pkSum authTop l nd = if l = 3 then pkChainM t >>= fun root => pure (some ((0, 0), root)) else pure (some (t, 0)) := by
    rw [← e]; rfl
  rw [e2]
  by_cases h3 : l = 3
  · subst h3
    rw [if_pos rfl, if_pos rfl, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  · rw [if_neg h3, if_neg h3, evalWithAnswerFn_pure]

/-- The climb, from the two leaves below the nonce node to the top pair. -/
theorem path_fwd {seed : BitVec 128} {l tree lf : Nat} (hl : l < 4) (hf : lf < htN l) {q : VT × VT}
    (hp : PairGood h (htCtx l tree (nodesL h seed l tree)) (htShape l) (htHeight l) q) :
    (openPair q (leafRoute l lf)).1.length = lvls l lf + 1 ∧ (openPair q (leafRoute l lf)).2 < mNonce l ∧ (∀ x ∈ (openPair q (leafRoute l lf)).1, InMerkle x) ∧
    ∀ sib : Nat → Node → Node, (∀ j ≤ lvls l lf, ∀ cur, agree (layBits l lf (j + 1)) cur ((openPair q (leafRoute l lf)).1.getD j 0) = true →
        (j = lvls l lf → pkSumOf cur ((openPair q (leafRoute l lf)).1.getD j 0) = pkSumOf q.1.val q.2.val) →
        sib j cur = (openPair q (leafRoute l lf)).1.getD j 0) →
      ∃ nd, evalWithAnswerFn h (climbM (fun k i => wireHN l tree i k 0) (fun k => sib (k - shallow l lf - 1)) (lvls l lf) (shallow l lf + 1) (leafIdx l lf / 2)
        (merkleNodeOf (h (wireHN l tree (leafIdx l lf / 2) (shallow l lf) (openPair q (leafRoute l lf)).2
          (order (leafIdx l lf) (leafN h seed l tree lf) (leafN h seed l tree (lf ^^^ 1))).1
          (order (leafIdx l lf) (leafN h seed l tree lf) (leafN h seed l tree (lf ^^^ 1))).2)))) = nd ∧
        order (leafIdx l lf / 2 ^ (lvls l lf + 1)) nd (sib (lvls l lf) nd) = nodesOf q := by
  obtain ⟨i1, i2, hx, hlen⟩ := leafAtIdx_self l hl _ hf
  obtain ⟨hi, hk⟩ := leafIdx_top l hl _ hf
  have hB := bits_ht l hl _ hf
  have hord := S2795.Correct.order_nodes (fun j => (nodesL h seed l tree).getD (leafAtIdx l (shallow l lf) j) 0) (leafIdx l lf)
  rw [i1, i2, nodesL, getD_map_range _ _ hf, getD_map_range _ _ hx, ← nodesL] at hord
  have hL : pathLen l lf - 1 = lvls l lf + 1 := by unfold lvls; omega
  have hH : htHeight l = shallow l lf + 1 + lvls l lf + 1 := by
    have : 0 < htHeight l := by interval_cases l <;> decide
    omega
  rw [leafRoute, hL] at hB ⊢
  rw [hH] at hp
  clear i1 i2 hx hlen hL hH hk
  generalize lvls l lf = m at *
  generalize shallow l lf = s at *
  generalize leafIdx l lf = i at *
  have hdiv : i / 2 / 2 ^ m = i / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
  have hidx : i / 2 < 2 ^ (m + 1) := by
    rw [pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hdiv]; exact hi
  obtain ⟨t1, t2, t3, t4⟩ := tree_fwd h _ hp hB hidx
  refine ⟨t1, t2, t3, fun sib hs => ?_⟩
  obtain ⟨nd, n1, n2⟩ := t4 (fun k => sib (k - s - 1)) (fun j hj cur ha hsum => by
    rw [getD_map_range _ _ hj] at ha
    rw [show s + 1 + j - s - 1 = j by omega]
    exact hs j (by omega) cur ha hsum)
  rw [hord]
  refine ⟨nd, n1, ?_⟩
  rw [← hdiv, ← n2]
  rw [show s + 1 + m - s - 1 = m by omega]

theorem ends_fwd (seed : BitVec 128) (l tree lf : Nat) (hl : l < 4) {ds : List Nat} (hds : ∀ c, ds.getD c 0 ≤ htW l - 1) {x : Nat → Node}
    (hx : ∀ c < htL l, x c = (opened h seed l tree ds lf).getD c 0) : evalWithAnswerFn h (Scheme.Fold.foldLeafM l tree lf ds x) = leafN h seed l tree lf := by
  have hA := foldA_seven l
  have hx' {c : Nat} (hc : c < htL l) : x c = cval h seed l tree lf c (htW l - 1 - ds.getD c 0) := by rw [hx c hc, opened, getD_map_range _ _ hc]
  have e1 : evalWithAnswerFn h (Scheme.Fold.lowM l tree lf ds x) = lowEs h seed l tree lf := by
    rw [Scheme.Fold.lowM, eval_seqM_range, ← lowEs_eq]
    refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    rw [hx' (by omega)]
    exact low_end h seed _ _ _ _ hc (hds c)
  have e2 : evalWithAnswerFn h (Scheme.Fold.highM l tree lf ds x (lowEs h seed l tree lf)) = (List.range 3).map fun j => cval h seed l tree lf (foldA l + j) (htW l - 1) := by
    rw [Scheme.Fold.highM, eval_seq7]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [hx' (by omega)]
    exact high_end h seed _ _ _ _ (Nat.le_add_right _ _) (hds _)
  rw [Scheme.Fold.foldLeafM, evalWithAnswerFn_bind, e1, evalWithAnswerFn_bind, e2, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, Scheme.Fold.eval_leafFinM, leafN]

attribute [local irreducible] decodeHWots auth0Join wireHWots restM in
/-- The verifier's two checks pass. -/
theorem layer_run {p : HTPos} {sg : ParsedSig} {pkSum authTop l ctr c : Nat} {msg : Node × Node} {ds : List Nat} {a0 : Node} (hc : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = ctr)
    (hd : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, c)) (hr : FoldOK l ds) (hj : auth0Join l (sg.carried l) c = some a0) :
    evalWithAnswerFn h (verifyLayerM p sg pkSum authTop l msg) = evalWithAnswerFn h (restM p sg pkSum authTop l ds a0) := by
  subst hc
  rw [verifyLayerM_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  generalize decodeHWots l _ = x at hd ⊢
  subst hd
  dsimp only
  rw [if_neg (not_not.2 hr)]
  generalize auth0Join l (sg.carried l) c = y at hj ⊢
  subst hj
  rfl

attribute [local irreducible] wireHN wireHWots merkleNodeOf decodeHWots in
/-- **One verified layer.** -/
theorem layer_fwd {seed : BitVec 128} {p : HTPos} {l : Nat} (hl : l < 4) {msg : Node × Node} {o : LayerOut} {ds : List Nat} {q : VT × VT} (hm : Made h seed p l msg o ds q)
    {sg : ParsedSig} {pkSum authTop : Nat} (hs : Sent p sg pkSum authTop l o)
    (hsum : l = 3 → pkSum % PK_R = pkSumOf q.1.val q.2.val) : evalWithAnswerFn h (verifyLayerM p sg pkSum authTop l msg) =
      some (if l = 3 then ((0, 0), evalWithAnswerFn h (pkChainM (nodesOf q))) else (nodesOf q, 0)) := by
  have hds := wotsOK_getD (decode_spec hl hm.dec).1
  have hjoin : auth0Join l (sg.carried l) (auth0Strip l (leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1))).2 = some (leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1)) := by
    rw [hs.rem, hm.path, List.getD_cons_zero]; exact auth0_join l (Scheme.Fold.inLeaf_leafVal _ _ _ _ _)
  have hends := ends_fwd h seed l (htTree l p.nat) (p.leafAt l) hl hds (x := fun c => sg.chainLike (1 + htChainOff l + c)) fun c hc => by rw [← hm.chains]; exact hs.chain c hc
  obtain ⟨nd, n1, n2⟩ := (path_fwd h hl (leafAt_lt p l hl) hm.pair).2.2.2 (sibOf p sg pkSum authTop l) (fun j hj cur ha htop => by
    have e := hs.sib j hj cur
    rw [hm.path, List.getD_cons_succ] at e
    exact e ha (fun h3 hj => (hsum h3).trans (htop hj).symm))
  rw [climb_congr _ (s2 := fun k => sibAt p sg (laySlot p l + (k - shallow l (p.leafAt l) - 1))) _ _ _ _ (fun j hj => by
    funext cur
    rw [sibOf, if_neg (by omega)])] at n1
  rw [layer_run h hs.ctr hm.dec hm.rule hjoin, restM, evalWithAnswerFn_bind, hends, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, hs.non, hm.nonce, n1]
  exact topM_fwd h n2

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrLay

section E1SkelCorrOut

/-! # The signature holds the signer's values (`SkelCorrOut.lean`): `out_sent`, `out_fts`, `out_encodable` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafAt_lt)
open ShrincsGolfCandidate.S2769.Bind2 (lvls_len laySlot_four)

theorem cval_in (h : Hash) (seed : BitVec 128) (l tree lf c : Nat) : ∀ n, InChain (cval h seed l tree lf c n)
  | 0 => by rw [cval]; split_ifs <;> exact start_in _ _ _
  | n + 1 => by
    rw [cval]
    split_ifs
    · rw [lowV, hchain_add, htChainM, evalWithAnswerFn_bind]; exact inChain_chainNodeOf _
    · rw [foldchain_add, Scheme.Fold.foldChainM, evalWithAnswerFn_bind]; exact inChain_chainNodeOf _

section
variable {h : Hash} {seed : BitVec 128} {gd : GoodDigest} (r : MRVal) {f : FtsOut} {q : VT × VT} (hf : FMade h seed gd f q) {o : Nat → LayerOut} {msg : Nat → Node × Node}
  {ds : Nat → List Nat} {w : Nat → VT × VT} (hm : ∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l))
include hm

theorem path_len {l : Nat} (hl : l < 4) : (o l).path.length = lvls l (gd.pos.leafAt l) + 2 := by
  rw [(hm l hl).path, List.length_cons, (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).1]
theorem path_in {l : Nat} (hl : l < 4) : ∀ x ∈ (o l).path, InMerkle x := by
  intro x hx
  rw [(hm l hl).path] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact (Scheme.Fold.inLeaf_leafVal _ _ _ _ _).inMerkle
  · exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).2.2.1 x hx
/-- The sibling leaf at the head of the path is in the leaf range of its layer. -/
theorem path_head_in {l : Nat} (hl : l < 4) : InLeaf l ((o l).path.getD 0 0) := by
  rw [(hm l hl).path, List.getD_cons_zero]; exact Scheme.Fold.inLeaf_leafVal _ _ _ _ _

theorem blk_len {l : Nat} (hl : l < 4) : (blk o l).length = layLen gd.pos l := by
  have e := path_len hm hl
  unfold blk layLen
  rw [lvls_len]
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]; omega
  · rw [List.length_drop, e]; omega
theorem blk_getD {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (blk o l).getD j 0 = (o l).path.getD (j + 1) 0 := by
  have e := blk_len hm hl
  have e2 : (blk o l).getD j 0 = ((o l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]; simp [List.getD_eq_getElem?_getD, Nat.add_comm]

include hf
theorem sent_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (sentNodes f o).getD (laySlot gd.pos l + j) 0 = (o l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk o) (laySlot gd.pos) (layLen gd.pos) (fpath h hf).1 (fun _ _ => rfl) (fun l hl => blk_len hm hl) hl hj, blk_getD hm hl hj]
omit hm in
theorem sent_fts {j : Nat} (hj : j < gd.pos.uLog) : (sentNodes f o).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [(fpath h hf).1]; exact hj)

theorem top_last : (o 3).path.getLastD 0 = (o 3).path.getD (lvls 3 (gd.pos.leafAt 3) + 1) 0 := by
  have e := path_len hm (l := 3) (by decide)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, e, List.getD_eq_getElem?_getD]; rfl
theorem top_in : InMerkle ((o 3).path.getLastD 0) := by
  rw [top_last hf hm]; exact getD_in (by decide) (path_in hm (by decide)) _

theorem edges_len : f.edges.length = 46 := by
  rw [hf.edges, rounds_length h seed gd 15 le_rfl]; rfl

theorem chain_lay {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) : (mkSig r gd.pos f o).chainLike (1 + htChainOff l + c) = (o l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have hlen : ∀ l < 4, (o l).chains.length = htL l := fun l hl => by rw [(hm l hl).chains, opened, List.length_map, List.length_range]
  have e := block_getD 0 f.edges (fun l => (o l).chains) htChainOff htL (edges_len hf hm) (fun _ _ => rfl) hlen hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e

theorem sib_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) (cur : Node) (ha : agree (layBits l (gd.pos.leafAt l) (j + 1)) cur ((o l).path.getD (j + 1) 0) = true) :
    sibAt gd.pos (mkSig r gd.pos f o) (laySlot gd.pos l + j) cur = (o l).path.getD (j + 1) 0 := by
  rw [← slot_lay gd.pos hl hj, ← sent_lay hf hm hl hj] at ha
  rw [← sent_lay hf hm hl hj]
  exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (slot_lt _ hl hj) cur ha

theorem out_sent (pkSum : Nat) {l : Nat} (hl : l < 4) : Sent gd.pos (mkSig r gd.pos f o) pkSum (((o 3).path.getLastD 0).toNat / 2 ^ mBit 3 1 / PK_R) l (o l) where
  ctr := by rw [dif_pos hl]; rfl
  non := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact if_pos hl
  rem := by unfold ParsedSig.carried; rw [dif_pos hl]; rfl
  chain := fun c hc => chain_lay r hf hm hl hc
  sib := fun j hj cur ha hsum => by
    unfold sibOf
    split_ifs with h3
    · obtain ⟨rfl, rfl⟩ := h3
      have hb : layBits 3 (gd.pos.leafAt 3) (lvls 3 (gd.pos.leafAt 3) + 1) = mBit 3 1 := by
        have e1 := lvls_len 3 (gd.pos.leafAt 3)
        have e2 : pathLen 3 (gd.pos.leafAt 3) = lvls 3 (gd.pos.leafAt 3) + 2 := by omega
        have e3 : 8 ≤ pathLen 3 (gd.pos.leafAt 3) := by have := Bind2.shallow_lt 3 (gd.pos.leafAt 3); unfold pathLen; rw [show htHeight 3 = 9 from rfl]; omega
        unfold layBits; rw [if_neg (by omega)]; congr 1; omega
      rw [hb] at ha
      rw [top_last hf hm]; exact topJoin_fwd ha (hsum rfl rfl)
    · have hlt : j < layLen gd.pos l := by
        unfold layLen; rw [lvls_len]; split_ifs <;> omega
      exact sib_lay r hf hm hl hlt cur ha

theorem out_fts : evalWithAnswerFn h (ftsVerifyM gd (mkSig r gd.pos f o)) = f.top := by
  refine (fpath h hf).2.2.2 _ ?_ rfl (fun i hi => ?_) (fun j hj cur ha => ?_)
  · unfold ParsedSig.non; rw [dif_pos (by decide)]; rfl
  · have hn : i < N_CHAINS := hi.trans (by decide)
    unfold ParsedSig.chainLike
    rw [if_neg (by omega), dif_pos (by omega)]
    unfold mkSig
    dsimp only
    rw [Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
    exact List.getD_append _ _ _ _ (by rw [edges_len hf hm]; exact hi)
  · rw [← slot_fts _ hj, ← sent_fts (o := o) hf hj] at ha
    rw [← sent_fts (o := o) hf hj]
    exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (fts_lt _ hj) cur ha

theorem out_encodable : Encodable (mkSig r gd.pos f o) := by
  have hR := rounds_in h seed gd 15 le_rfl []
  refine ⟨fun l => (hm l.val l.isLt).ctr, fun t => ?_, authTop_rem (top_in hf hm), fun l => ?_, ?_, fun i => ?_, fun j => ?_⟩
  · change (if t.val < 4 then (o t.val).nonce else f.nonce) < _
    split_ifs with ht
    · rw [(hm _ ht).nonce]; exact (path_fwd h ht (leafAt_lt _ _ ht) (hm _ ht).pair).2.1
    · rw [show t.val = 4 by omega]; exact (fpath h hf).2.1
  · exact auth0_rem l.isLt (path_head_in hm l.isLt)
  · change InStep1 f.guard; rw [hf.guard]; exact hR.1
  · refine getD_in zero_chain (fun x hx => ?_) _
    have hc : ∀ l < 4, ∀ x ∈ (o l).chains, InChain x := fun l hl x hx => by
      rw [(hm l hl).chains] at hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact cval_in h seed _ _ _ _ _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · rw [hf.edges] at hx; exact hR.2 x hx
    · exact hc 0 (by decide) x hx
    · exact hc 1 (by decide) x hx
    · exact hc 2 (by decide) x hx
    · exact hc 3 (by decide) x hx
  · have hb : ∀ l < 4, ∀ x ∈ blk o l, InMerkle x := fun l hl x hx => by
      unfold blk at hx
      split_ifs at hx with h3
      · exact path_in hm (l := 3) (by decide) x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
      · exact path_in hm hl x (List.mem_of_mem_drop hx)
    have : InMerkle ((sentNodes f o).getD j.val 0) := getD_in (by decide) (fun x hx => by
      rw [sent_eq] at hx
      simp only [List.mem_append] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact (fpath h hf).2.2.1 x hx
      · exact hb 0 (by decide) x hx
      · exact hb 1 (by decide) x hx
      · exact hb 2 (by decide) x hx
      · exact hb 3 (by decide) x hx) _
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)

end

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrOut
