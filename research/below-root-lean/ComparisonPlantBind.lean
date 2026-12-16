import ComparisonPlantBridge
import ComparisonPlantHtBind

/-!
# Planted Verification Binding, Top/Pool Bridge, and Rate Arithmetic (`ComparisonPlantBind.lean`)

Connects `plantHtBindProps` (`ComparisonPlantHtBind`), `ht_binding`, `fts_binding`,
`querySafe_toIdeal_to_htab` (`ComparisonPlantBridge`), and `SkelCodec.encode_decode`:
1. `topTarget_eq_summary`: `topTarget ⟨leaves, pair⟩ p` depends only on `topSummaryOf (some pair)`.
2. `eval_rootPK_plant` & `eval_attemptM_plant_of_top`: exact evaluation of `rootPK` and `attemptM`
   under `plantH seed c g` whenever `makeTopM seed` returns `some u`.
3. `verifyPath_onlyQueries_ne3`: every query of `HT.verifyPath` has tag `≠ 3` (non-HMsg).
4. `plant_verifyPath_binding`: if `HT.verifyPath` succeeds on a decoded signature under `plantH seed c g`
   and every asked query satisfies `QuerySafe`, then the carry matches `topTarget`, all 4 layers are
   live, `attemptOf` reproduces the exact signature `sig`, and `covL sd d` holds.
5. `K_BIAS_ge_one` and `K_BIAS_sq_le_one_plus`: exact bias inequalities `1 ≤ K_BIAS^2 ≤ 1 + 2^{-80}`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure (covL)
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (VT)
open ShrincsGolfCandidate.S2795.Budgets
  (OnlyQueries onlyQueries_bind onlyQueries_pure evalWithAnswerFn_congr_of_onlyQueries)
open scoped ENNReal

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 2048

attribute [local irreducible] treeShape leafList srchCap srchVal encode packHT packFts

noncomputable section

/-! ### 1. Top Target Summary, `topOf`, `rootPK`, and `attemptM` -/

def topTargetOfSummary (cs : Carry × Carry) (p : Pos) : Carry :=
  let n := HT.pathLen p 3 - 1
  let i := HT.index p 3 / 2
  if !(i.testBit (n - 1)) then cs.2 else cs.1

private theorem getLastD_append_singleton {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getLastD d = x := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => exact ih

theorem topTarget_eq_summary (leaves : List Leaf) (pair : VT × VT) (p : Pos) :
    topTarget ⟨leaves, pair⟩ p =
      topTargetOfSummary ((topStrip pair.1.val).2, (topStrip pair.2.val).2) p := by
  unfold topTarget topPath topTargetOfSummary
  dsimp only
  rw [getLastD_append_singleton]
  split_ifs <;> rfl

theorem topPair_eq_srchVal_bind (c : HTab) : topPair c = srchVal c l3 tr3 := by
  have hcongr : ∀ (l1 l2 : Fin 4) (t1 : Fin (treeCount l1.val)) (t2 : Fin (treeCount l2.val)),
      l1 = l2 → HEq t1 t2 → srchVal c l1 t1 = srchVal c l2 t2 := by
    intro l1 l2 t1 t2 hl ht; subst hl; cases ht; rfl
  exact hcongr lTop l3 trTop tr3 (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))

theorem topOf_eq_srchVal (c : HTab) :
    topOf c = (srchVal c l3 tr3).map fun pair => ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair⟩ := by
  unfold topOf
  rw [topPair_eq_srchVal_bind]

theorem makeTopM_plant_some {seed : Seed} {c : HTab} {g : Hash} {u : Contest.Top}
    (hu : evalWithAnswerFn (plantH seed c g) (makeTopM seed) = some u) :
    ∃ pair, srchVal c l3 tr3 = some pair ∧ u = ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair⟩ := by
  rw [eval_makeTopM_plant, topOf_eq_srchVal, Option.map_eq_some_iff] at hu
  obtain ⟨pair, hp, rfl⟩ := hu
  exact ⟨pair, hp, rfl⟩

theorem makeTopM_plant_isSome_iff (seed : Seed) (c : HTab) (g : Hash) :
    (evalWithAnswerFn (plantH seed c g) (makeTopM seed)).isSome = (srchVal c l3 tr3).isSome := by
  rw [eval_makeTopM_plant, topOf_eq_srchVal, Option.isSome_map]

theorem eval_rootPK_plant (seed : Seed) (c : HTab) (g : Hash) (u : Contest.Top)
    (hu : evalWithAnswerFn (plantH seed c g) (makeTopM seed) = some u) :
    rootPK (plantH seed c g) u = rootPkVal c := by
  obtain ⟨pair, hp, rfl⟩ := makeTopM_plant_some hu
  unfold rootPK
  have hp' : topPair c = some pair := (topPair_eq_srchVal_bind c).trans hp
  exact eval_rootM_plant seed c g pair hp'

theorem eval_attemptM_plant_of_top (seed : Seed) (c : HTab) (g : Hash) (u : Contest.Top)
    (hu : evalWithAnswerFn (plantH seed c g) (makeTopM seed) = some u) (n : Nonce) (d : Digest) :
    (match evalWithAnswerFn (plantH seed c g) (attemptM seed u n d) with
     | .inl _ => none
     | .inr sig => some sig) = plantReplyOpt (toIdeal c) n d := by
  obtain ⟨pair, hp, rfl⟩ := makeTopM_plant_some hu
  rw [plantReplyOpt_toIdeal, htReplyOpt_of_some c n d pair hp]
  have ha := eval_attemptM_plant seed c g pair n d
  generalize evalWithAnswerFn (plantH seed c g)
    (attemptM seed { leaves := leavesOf c ⟨0, by decide⟩ l3 [], pair := pair } n d) = x at ha ⊢
  generalize attemptOf (plantHtSpec c) pair n d = y at ha ⊢
  subst ha; cases x <;> rfl

/-! ### 2. `qAsked` Helpers & Non-HMsg Tag Property of `HT.verifyPath` -/

theorem qAsked_eq_asked {α : Type} (h : Hash) (oa : OracleComp HashSpec α) :
    qAsked h oa = S2795.Red.asked h oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: qAsked h (k (h q)) = q :: S2795.Red.asked h (k (h q))
    rw [ih]

theorem eval_and_qAsked_congr {α : Type} {h1 h2 : Hash} {oa : OracleComp HashSpec α}
    (he : ∀ q ∈ qAsked h1 oa, h1 q = h2 q) :
    evalWithAnswerFn h1 oa = evalWithAnswerFn h2 oa ∧ qAsked h1 oa = qAsked h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨rfl, rfl⟩
  | query_bind u k ih =>
    have hu : h1 u = h2 u := he u List.mem_cons_self
    have htl : ∀ q ∈ qAsked h1 (k (h1 u)), h1 q = h2 q := fun q hq => he q (List.mem_cons_of_mem u hq)
    obtain ⟨hev, hqa⟩ := ih (h1 u) htl
    refine ⟨?_, ?_⟩
    · change evalWithAnswerFn h1 (k (h1 u)) = evalWithAnswerFn h2 (k (h2 u))
      rw [← hu]; exact hev
    · change u :: qAsked h1 (k (h1 u)) = u :: qAsked h2 (k (h2 u))
      rw [← hu, hqa]

private theorem qAsked_ask_eq (h : Hash) (b : Block) :
    qAsked h (ask b) = [asQuery b] := rfl

private theorem wire_tag_ne3 (s : Site) (a b : Node) : (asQuery (wire s a b)).2.toNat % 256 ≠ 3 := by
  have h64 : (asQuery (wire s a b)).2.toNat % 256 = 64 := by
    unfold wire blockNum asQuery; dsimp only
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega
  omega

private theorem qAsked_walk_ne3 (h : Hash) (s : Site) (n st : Nat) (x : Node) :
    ∀ q ∈ qAsked h (walk ask s n st x), q.2.toNat % 256 ≠ 3 := by
  induction n generalizing st x with
  | zero => intro q hq; cases hq
  | succ n ih =>
    intro q hq
    rw [walk, qAsked_bind, qAsked_ask_eq, List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | hq
    · exact wire_tag_ne3 _ _ _
    · exact ih _ _ q hq

private theorem qAsked_ftsVerifyM_ne3 (h : Hash) (r : Route) (op : Opening) (oth : Node) :
    ∀ q ∈ qAsked h (ftsVerifyM ask r op oth), q.2.toNat % 256 ≠ 3 := by
  have hrounds : ∀ k, ∀ q ∈ qAsked h (ftsVerifyRoundsM ask r op k), q.2.toNat % 256 ≠ 3 := by
    intro k
    induction k with
    | zero =>
      intro q hq
      rw [ftsVerifyRoundsM, qAsked_bind, qAsked_bind, qAsked_ask_eq, qAsked_pure, List.append_nil] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact qAsked_walk_ne3 _ _ _ _ _ q h1
      · rcases List.mem_singleton.mp h2 with rfl; exact wire_tag_ne3 _ _ _
    | succ k ih =>
      intro q hq
      rw [ftsVerifyRoundsM, qAsked_bind, qAsked_bind, qAsked_bind, qAsked_bind,
          qAsked_ask_eq, qAsked_pure, List.append_nil] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact ih q h1
      · rcases List.mem_append.mp h2 with h2 | h3
        · exact qAsked_walk_ne3 _ _ _ _ _ q h2
        · rcases List.mem_append.mp h3 with h3 | h4
          · exact qAsked_walk_ne3 _ _ _ _ _ q h3
          · rcases List.mem_singleton.mp h4 with rfl; exact wire_tag_ne3 _ _ _
  intro q hq
  rw [ftsVerifyM, qAsked_bind, qAsked_pure, List.append_nil] at hq
  exact hrounds 49 q hq

private theorem qAsked_htWalkM_ne3 (h : Hash) (p : Pos) (l ci : Nat) (es : List Node) (n st : Nat) (x : Node) :
    ∀ q ∈ qAsked h (HT.walkM ask p l ci es n st x), q.2.toNat % 256 ≠ 3 := by
  induction n generalizing st x with
  | zero => intro q hq; cases hq
  | succ n ih =>
    intro q hq
    rw [HT.walkM, qAsked_bind, qAsked_ask_eq, List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | hq
    · rw [HT.step, htBlock_tag (by decide)]; decide
    · exact ih _ _ q hq

private theorem qAsked_htEndsM_ne3 (h : Hash) (p : Pos) (s : HTFields) (l : Nat) (es : List Node)
    (ds : List Nat) (ci : Nat) :
    ∀ q ∈ qAsked h (HT.endsM ask p s l es ds ci), q.2.toNat % 256 ≠ 3 := by
  induction ds generalizing ci with
  | nil => intro q hq; cases hq
  | cons d ds ih =>
    intro q hq
    rw [HT.endsM, qAsked_bind, qAsked_bind, qAsked_pure, List.append_nil, List.mem_append] at hq
    rcases hq with h1 | h2
    · exact qAsked_htWalkM_ne3 _ _ _ _ _ _ _ _ q h1
    · exact ih _ q h2

private theorem qAsked_htClimbM_ne3 (h : Hash) (p : Pos) (s : HTFields) (l top n j i : Nat) (cur : Node) :
    ∀ q ∈ qAsked h (HT.climbM ask p s l top n j i cur), q.2.toNat % 256 ≠ 3 := by
  induction n generalizing j i cur with
  | zero => intro q hq; cases hq
  | succ n ih =>
    intro q hq
    rw [HT.climbM, qAsked_bind, qAsked_ask_eq, List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | hq
    · rw [HT.parent, htBlock_tag (by decide)]; decide
    · exact ih _ _ _ q hq

theorem qAsked_levelsM_ne3 (h : Hash) (pk : BitVec 128) (p : Pos) (s : HTFields) (ctr top : Nat)
    (ls : List Nat) (roots : Node × Node) :
    ∀ q ∈ qAsked h (HT.levelsM ask pk p s ctr top ls roots), q.2.toNat % 256 ≠ 3 := by
  induction ls generalizing roots with
  | nil =>
    intro q hq
    rw [HT.levelsM, HT.rootM, qAsked_bind, qAsked_bind, qAsked_ask_eq, qAsked_pure, qAsked_pure,
        List.append_nil, List.append_nil, List.mem_singleton] at hq
    subst hq; rw [HT.parent, htBlock_tag (by decide)]; decide
  | cons l ls ih =>
    intro q hq
    rw [HT.levelsM, qAsked_bind, List.mem_append] at hq
    rcases hq with h1 | h2
    · rw [HT.layerM, qAsked_bind, qAsked_ask_eq, List.mem_append, List.mem_singleton] at h1
      rcases h1 with rfl | h1
      · rw [HT.wordBlock, htBlock_tag (by decide)]; decide
      · cases hdec : HT.decodeWord l (evalWithAnswerFn h (ask (HT.wordBlock p l ctr roots))) with
        | none => rw [hdec] at h1; cases h1
        | some dsc =>
          rcases dsc with ⟨ds, cv⟩
          rw [hdec] at h1; dsimp only at h1
          cases hjl : HT.joinLeaf s l cv with
          | none => rw [hjl] at h1; cases h1
          | some sib =>
            rw [hjl] at h1; dsimp only at h1
            rw [qAsked_bind, qAsked_pure, List.append_nil] at h1
            rw [HT.pathM, qAsked_bind, qAsked_bind, qAsked_ask_eq, List.mem_append, List.mem_append] at h1
            rcases h1 with hleaf | (hp | hcl)
            · rw [HT.leafM, qAsked_bind, qAsked_bind, qAsked_bind, qAsked_ask_eq, qAsked_pure,
                  List.append_nil, List.mem_append, List.mem_append] at hleaf
              rcases hleaf with he1 | (he2 | hlb)
              · exact qAsked_htEndsM_ne3 _ _ _ _ _ _ _ q he1
              · exact qAsked_htEndsM_ne3 _ _ _ _ _ _ _ q he2
              · rcases List.mem_singleton.mp hlb with rfl
                rw [HT.leafBlock, htBlock_tag (by decide)]; decide
            · rcases List.mem_singleton.mp hp with rfl
              rw [HT.parent, htBlock_tag (by decide)]; decide
            · exact qAsked_htClimbM_ne3 _ _ _ _ _ _ _ _ _ q hcl
    · cases hlay : evalWithAnswerFn h (HT.layerM ask p s ctr top l roots) with
      | none => rw [hlay] at h2; cases h2
      | some pair => rw [hlay] at h2; exact ih pair q h2

theorem qAsked_verifyPath_ne3 (h : Hash) (pk : BitVec 128) (x : ParsedSig) (p : Pos) (r : Route) (top : Nat) :
    ∀ q ∈ qAsked h (HT.verifyPath ask pk x p r top), q.2.toNat % 256 ≠ 3 := by
  intro q hq
  rw [HT.verifyPath, qAsked_bind, List.mem_append] at hq
  rcases hq with h1 | h2
  · exact qAsked_ftsVerifyM_ne3 _ _ _ _ q h1
  · exact qAsked_levelsM_ne3 _ _ _ _ _ _ _ _ q h2

/-! ### 3. Unified Verification Binding (`plant_verifyPath_binding`) -/

private theorem attemptOf_eq_inr {c : HTab} {S : HtSpec c} {pair : VT × VT} {n : Nonce} {d : Digest}
    {ctr0 : Nat} {ds0 : List Nat} {a : OpenLayer} {u : List Nat}
    {b : OpenLayer} {v : List Nat} {o2 : OpenLayer} {z : List Nat}
    (hc : S.ctrRes d.1 = some (ctr0, ds0))
    (h0 : S.signTreeOf d.1 ⟨0, by decide⟩ (by decide) ds0 = some (a, u))
    (h1 : S.signTreeOf d.1 ⟨1, by decide⟩ (by decide) u = some (b, v))
    (h2 : S.signTreeOf d.1 ⟨2, by decide⟩ (by decide) v = some (o2, z)) :
    attemptOf S pair n d =
      .inr (encode ((n.1, n.2, low (2 ^ 24) ctr0), packFts (ftsSignOf c d.route),
        packHT d.1 a b o2 (openTopOf c pair d.1 z))) := by
  unfold attemptOf; dsimp only; rw [hc]; dsimp only; rw [h0]; dsimp only; rw [h1]; dsimp only; rw [h2]

private theorem verifyPath_binding_gen {seed : Seed} {c : HTab} {S : HtSpec c}
    {srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query} {h : Hash}
    (hP : HtBindProps seed c S srchQ h) (sd : List Digest)
    (hLiveSd : ∀ d ∈ sd, ∀ l : Fin 4, layerFailed S d.1 l = false)
    (pair3 : VT × VT) (hroot : S.srchVal l3 tr3 = some pair3)
    (sig : Sig) (x : ParsedSig) (hx : decode sig = some x)
    (c_carry : Carry) (d : Digest) (u_top : Nat)
    (hjt : HT.joinTop x.2.2 c_carry = some u_top)
    (hpad : HT.padOK d.1 x.2.2 = true)
    (hvp : evalWithAnswerFn h (HT.verifyPath ask (rootPkVal c) x d.1 d.route u_top) = true)
    (hNoFts : ∀ q ∈ qAsked h (HT.verifyPath ask (rootPkVal c) x d.1 d.route u_top),
      ¬ FtsEarlyHit seed c sd q ∧ ¬ FtsCollHit seed c h q)
    (hNoHt : ∀ q ∈ qAsked h (HT.verifyPath ask (rootPkVal c) x d.1 d.route u_top),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q) ∧ ¬ HtCtrCollHit c S sd q (h q)) :
    c_carry = topTarget ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair3⟩ d.1 ∧
    (∀ l : Fin 4, layerFailed S d.1 l = false) ∧
    attemptOf S pair3 (x.1.1, x.1.2.1) d = .inr sig ∧
    covL sd d := by
  unfold HT.verifyPath at hvp hNoFts hNoHt
  rw [evalWithAnswerFn_bind] at hvp
  rw [qAsked_bind] at hNoFts hNoHt
  set roots := evalWithAnswerFn h (ftsVerifyM ask d.route x.2.1.opening x.2.1.other)
  have hNoFts' : ∀ q ∈ qAsked h (ftsVerifyM ask d.route x.2.1.opening x.2.1.other),
      ¬ FtsEarlyHit seed c sd q ∧ ¬ FtsCollHit seed c h q :=
    fun q hq => hNoFts q (List.mem_append_left _ hq)
  have hNoHt' : ∀ q ∈ qAsked h (HT.levelsM ask (rootPkVal c) d.1 x.2.2 x.1.2.2.val u_top [0, 1, 2, 3] roots),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q) ∧ ¬ HtCtrCollHit c S sd q (h q) :=
    fun q hq => hNoHt q (List.mem_append_right _ hq)
  obtain ⟨hcarry, hlive, hroots, ctr0, ds0, a, u, b, v, o2, z, hctr_res, hctr_eq, hst0, hst1, hst2, hht_eq⟩ :=
    ht_binding hP sd hLiveSd pair3 hroot d.1 x.2.2 x.1.2.2.val u_top c_carry roots x.1.2.2.isLt hjt hpad hvp hNoHt'
  obtain ⟨hfts_eq, hcov⟩ := fts_binding sd d x.2.1 hNoFts' hroots
  have hhdr_ctr : low (2 ^ 24) ctr0 = x.1.2.2 := by
    apply Fin.ext
    unfold low; dsimp only
    rw [← hctr_eq, Nat.mod_eq_of_lt x.1.2.2.isLt]
  have hx_eq : ((x.1.1, x.1.2.1, low (2 ^ 24) ctr0), packFts (ftsSignOf c d.route),
      packHT d.1 a b o2 (openTopOf c pair3 d.1 z)) = x := by
    rw [hhdr_ctr, ← hfts_eq, ← hht_eq]
  have hatt : attemptOf S pair3 (x.1.1, x.1.2.1) d = .inr sig := by
    rw [attemptOf_eq_inr hctr_res hst0 hst1 hst2, hx_eq, encode_decode hx]
  exact ⟨hcarry, hlive, hatt, hcov⟩

theorem plant_verifyPath_binding {seed r : Seed} {c : HTab} {g : Hash}
    (sd : List Digest)
    (hLiveSd : ∀ d ∈ sd, ∀ l : Fin 4, layerFailed (plantHtSpec c) d.1 l = false)
    (pair3 : VT × VT) (hroot : srchVal c l3 tr3 = some pair3)
    (sig : Sig) (x : ParsedSig) (hx : decode sig = some x)
    (c_carry : Carry) (d : Digest) (u_top : Nat)
    (hjt : HT.joinTop x.2.2 c_carry = some u_top)
    (hpad : HT.padOK d.1 x.2.2 = true)
    (hvp : evalWithAnswerFn (plantH seed c g) (HT.verifyPath ask (rootPkVal c) x d.1 d.route u_top) = true)
    (hSafe : ∀ q ∈ qAsked (plantH seed c g) (HT.verifyPath ask (rootPkVal c) x d.1 d.route u_top),
      QuerySafe plantIdealSpec (seed, r, toIdeal c) (plantH seed c g) sd q) :
    c_carry = topTarget ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair3⟩ d.1 ∧
    (∀ l : Fin 4, layerFailed (plantHtSpec c) d.1 l = false) ∧
    attemptOf (plantHtSpec c) pair3 (x.1.1, x.1.2.1) d = .inr sig ∧
    covL sd d :=
  verifyPath_binding_gen (plantHtBindProps seed c g) sd hLiveSd pair3 hroot sig x hx c_carry d u_top
    hjt hpad hvp
    (fun q hq => let h := querySafe_toIdeal_to_htab seed r c (plantH seed c g) sd q (hSafe q hq); ⟨h.2.1, h.2.2.1⟩)
    (fun q hq => let h := querySafe_toIdeal_to_htab seed r c (plantH seed c g) sd q (hSafe q hq); ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)

/-! ### 4. `K_BIAS` Arithmetic Helpers -/

theorem K_BIAS_ge_one : (1 : ℝ≥0∞) ≤ K_BIAS * K_BIAS := by
  have h1 : (1 : ℝ≥0∞) ≤ K_BIAS := by unfold K_BIAS; exact le_self_add
  calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
    _ ≤ K_BIAS * K_BIAS := mul_le_mul' h1 h1

theorem K_BIAS_sq_le_one_plus : K_BIAS * K_BIAS ≤ ENNReal.ofReal (1 + 1 / (2 : ℝ) ^ 80) := by
  have hK : K_BIAS = ENNReal.ofReal (1 + 1 / (2 : ℝ) ^ 89) := by
    unfold K_BIAS
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div]
    congr 2
    rw [show ((2 : ℝ) ^ 89) = ((2 ^ 89 : Nat) : ℝ) by norm_num]
    exact (ENNReal.ofReal_natCast _).symm
  rw [hK, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he_pos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 89 := by positivity
  have he_le1 : 1 / (2 : ℝ) ^ 89 ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h3e : 3 * (1 / (2 : ℝ) ^ 89) ≤ 1 / (2 : ℝ) ^ 80 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (2 : ℝ) ^ 89 = (2 : ℝ) ^ 80 * (2 : ℝ) ^ 9 := by rw [← pow_add]
    rw [h2]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 80 by positivity, show (2 : ℝ) ^ 9 = 512 by norm_num]
  nlinarith

end

#print axioms topTarget_eq_summary
#print axioms eval_rootPK_plant
#print axioms eval_attemptM_plant_of_top
#print axioms qAsked_verifyPath_ne3
#print axioms plant_verifyPath_binding
#print axioms K_BIAS_ge_one
#print axioms K_BIAS_sq_le_one_plus

end ShrincsGolfCandidate.Match.Tapered.Comparison
