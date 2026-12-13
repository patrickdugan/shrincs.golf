import ShrincsGolfCandidate.Match.SkelCorrOut
import ShrincsGolfCandidate.Match.Bind2Dec

/-!
# Correctness (`SkelCorrect.lean`)

`verify_sign`: whenever the signer returns a signature, the verifier accepts it, for every hash, key and message.
-/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2769.Bind (leafAt_lt)

attribute [local irreducible] decodeHMsg decodeHMsgTarget authTopJoin decodeSig encodeSig wireHMsg wireHN merkleNodeOf

/-- A signature made of signed layers. -/
def Signed (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : GoodDigest) (r : MRVal) (sig : Sig) : Prop :=
  ∃ (f : FtsOut) (q : VT × VT) (o : Nat → LayerOut) (msg : Nat → Node × Node) (ds : Nat → List Nat) (w : Nat → VT × VT), FMade h seed gd f q ∧
    (∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l)) ∧ w 3 = q3 ∧ msg 0 = f.top ∧ msg 1 = (o 0).top ∧ msg 2 = (o 1).top ∧ msg 3 = (o 2).top ∧
    sig = encodeSig (mkSig r gd.pos f o)

theorem uLog_pos (p : HTPos) : 0 < p.uLog := by unfold HTPos.uLog; omega

attribute [local irreducible] decodeHWotsTarget wireHWots in
/-- **The few-time top with offers**: its pair is the honest one, and the leaf of layer 0 signs it with counter 0. -/
theorem ftsOfferM_made (h : Hash) (seed : BitVec 128) (gd : GoodDigest) {f : FtsOut} {d0 : List Nat}
    (e : evalWithAnswerFn h (ftsOfferM seed gd (leafN h seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1))) = some (f, d0)) :
    (∃ q, FMade h seed gd f q) ∧ WordAt h seed gd.pos 0 f.top 0 d0 := by
  rw [ftsOfferM, evalWithAnswerFn_bind] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · rw [evalWithAnswerFn_pure] at e; cases e
  obtain ⟨g1, g2⟩ := Signer.fullU_good h _ _ _ _ _ hq
  have g1 := Signer.pair_congr h (c := upCtx (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (c' := ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).1) rfl (uLog_pos gd.pos)
    (fun j hj => by funext i n a b; exact if_neg hj.ne) g1
  rw [show (upCtx (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)).ask
    gd.pos.uLog 0 0 q.1.val q.2.val = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val from if_pos rfl] at g2
  obtain ⟨d, d1, d2⟩ := accU_some g2
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, d1] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨⟨q, rfl, rfl, g1, rfl, rfl, rfl⟩, by decide, skipOK_rule d2, decodeTarget d1⟩

section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3

theorem attempt_signed (r : MRVal) (gd : GoodDigest) (sig : Sig) (e : evalWithAnswerFn h (signAttemptM seed ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ r gd) = .inr sig) :
    Signed h seed q3 gd r sig := by
  obtain ⟨c0, k0, s0⟩ := eval_sib h seed gd.pos q3 (l := 0) (by decide)
  obtain ⟨c1, k1, s1⟩ := eval_sib h seed gd.pos q3 (l := 1) (by decide)
  obtain ⟨c2, k2, s2⟩ := eval_sib h seed gd.pos q3 (l := 2) (by decide)
  obtain ⟨c3, -, s3⟩ := eval_sib h seed gd.pos q3 (l := 3) (by decide)
  rw [signAttemptM, evalWithAnswerFn_bind, s0, evalWithAnswerFn_bind] at e
  rcases hf : evalWithAnswerFn h (ftsOfferM seed gd (leafN h seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1))) with _ | ⟨f, d0⟩
  · rw [hf] at e; cases e
  rw [hf] at e; dsimp only at e; rw [evalWithAnswerFn_bind, s1, evalWithAnswerFn_bind] at e
  obtain ⟨⟨q, hq⟩, w0⟩ := ftsOfferM_made h seed gd hf
  rcases e1 : evalWithAnswerFn h (signTreeM seed gd.pos 0 0 ⟨_, c0, leafN h seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1)⟩
    ⟨_, c1, leafN h seed 1 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1 ^^^ 1)⟩ d0) with _ | ⟨o0, d1⟩
  · rw [e1] at e; cases e
  rw [e1] at e; dsimp only at e; rw [evalWithAnswerFn_bind, s2, evalWithAnswerFn_bind] at e
  obtain ⟨⟨v0, m0⟩, w1⟩ := signTreeM_made h seed gd.pos (by decide) w0 rfl (k0 (by decide)) rfl rfl e1
  rcases e2 : evalWithAnswerFn h (signTreeM seed gd.pos 1 0 ⟨_, c1, leafN h seed 1 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1 ^^^ 1)⟩
    ⟨_, c2, leafN h seed 2 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2 ^^^ 1)⟩ d1) with _ | ⟨o1, d2⟩
  · rw [e2] at e; cases e
  rw [e2] at e; dsimp only at e; rw [evalWithAnswerFn_bind, s3, evalWithAnswerFn_bind] at e
  obtain ⟨⟨v1, m1⟩, w2⟩ := signTreeM_made h seed gd.pos (by decide) w1 rfl (k1 (by decide)) rfl rfl e2
  rcases e3 : evalWithAnswerFn h (signTreeM seed gd.pos 2 0 ⟨_, c2, leafN h seed 2 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2 ^^^ 1)⟩
    ⟨_, c3, leafN h seed 3 (htTree 3 gd.pos.nat) (gd.pos.leafAt 3 ^^^ 1)⟩ d2) with _ | ⟨o2, d3⟩
  · rw [e3] at e; cases e
  rw [e3] at e; dsimp only at e; rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Sum.inr.injEq] at e
  obtain ⟨⟨v2, m2⟩, w3⟩ := signTreeM_made h seed gd.pos (by decide) w2 rfl (k2 (by decide)) rfl rfl e3
  have m3 := signTopM_made h seed gd.pos q3 h3 w3
  generalize evalWithAnswerFn h (signTopM seed ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ gd.pos d3) = o3 at e m3
  refine ⟨f, q, fun l => [o0, o1, o2, o3].getD l o3, fun l => [f.top, o0.top, o1.top, o2.top].getD l 0, fun l => [d0, d1, d2, d3].getD l [],
    fun l => [v0, v1, v2, q3].getD l q3, hq, fun l hl => ?_, rfl, rfl, rfl, rfl, rfl, e.symm⟩
  interval_cases l
  · exact m0
  · exact m1
  · exact m2
  · exact m3

omit h3 in
attribute [local semireducible] decodeHMsgTarget in
theorem digestTarget {t : Nat → Nat} {a : BitVec 256} {gd : GoodDigest} (e : decodeHMsgTarget t a = some gd) : decodeHMsg a = some (gd, t gd.pos.lf3.val) := by
  unfold decodeHMsgTarget at e
  rcases hd : decodeHMsg a with _ | ⟨g, c⟩
  · rw [hd] at e; cases e
  · rw [hd] at e
    dsimp only at e
    split_ifs at e with hc
    rw [Option.some.injEq] at e
    subst e; rw [hc]

theorem loop_signed (msg : Message) (r0 : MRVal) (sig : Sig) : ∀ fuel trial rej bad3 bad2,
    evalWithAnswerFn h (signLoopM seed msg ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ r0 fuel trial rej bad3 bad2) = some sig →
    ∃ r : MRVal, ∃ gd, decodeHMsg (h (wireHMsg (widen r) msg)) = some (gd, (authTopStrip (topSib ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ gd.pos.lf3.val)).2) ∧ Signed h seed q3 gd r sig := by
  intro fuel
  induction fuel with
  | zero => intro trial rej bad3 bad2 e; rw [signLoopM, evalWithAnswerFn_pure] at e; cases e
  | succ fuel ih =>
    intro trial rej bad3 bad2 e
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rcases hd : decodeHMsgTarget (fun lf3 => (authTopStrip (topSib ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ lf3)).2) (h (wireHMsg (widen (rAtM r0 trial)) msg)) with _ | gd
    · rw [hd] at e; exact ih _ _ _ _ e
    · rw [hd] at e
      dsimp only at e
      by_cases hb : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hb] at e; exact ih _ _ _ _ e
      · rw [if_neg hb, evalWithAnswerFn_bind] at e
        rcases hs : evalWithAnswerFn h (signAttemptM seed ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ (rAtM r0 trial) gd) with l | s
        · rw [hs] at e
          dsimp only at e
          by_cases h4 : 3 < l
          · rw [if_pos h4, evalWithAnswerFn_pure] at e; cases e
          rw [if_neg h4] at e
          by_cases hr : rej + 1 > REJ_CAP
          · rw [if_pos hr, evalWithAnswerFn_pure] at e; cases e
          · rw [if_neg hr] at e; exact ih _ _ _ _ e
        · rw [hs] at e
          dsimp only at e
          rw [evalWithAnswerFn_pure, Option.some.injEq] at e
          subst e
          exact ⟨_, gd, digestTarget hd, attempt_signed h3 _ gd s hs⟩

end

/-! ### The verifier -/

private theorem verifyBody_eval
    {h : Hash} {dec : Option ParsedSig} {qMsg : ParsedSig → Query}
    {decH : BitVec 256 → Option (GoodDigest × Nat)} {join : ParsedSig → Nat → Option Nat}
    {pad : GoodDigest → ParsedSig → Bool}
    {fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node)}
    {lay : GoodDigest → ParsedSig → Nat → Nat → Node × Node → OracleComp HashSpec (Option ((Node × Node) × PublicKey))}
    {pk pk' : PublicKey} {sg : ParsedSig} {gd : GoodDigest} {c t : Nat}
    {m0 m1 m2 m3 m4 : Node × Node} {a0 a1 a2 : PublicKey}
    (h1 : dec = some sg) (h3 : decH (h (qMsg sg)) = some (gd, c))
    (h4 : join sg c = some t) (hp : pad gd sg = true) (h5 : evalWithAnswerFn h (fts gd sg) = m0)
    (l0 : evalWithAnswerFn h (lay gd sg t 0 m0) = some (m1, a0))
    (l1 : evalWithAnswerFn h (lay gd sg t 1 m1) = some (m2, a1))
    (l2 : evalWithAnswerFn h (lay gd sg t 2 m2) = some (m3, a2))
    (l3 : evalWithAnswerFn h (lay gd sg t 3 m3) = some (m4, pk')) :
    evalWithAnswerFn h (verifyBody dec qMsg decH join pad fts lay pk) = (pk' == pk) := by
  unfold verifyBody
  rw [h1]; dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, h3]; dsimp only
  rw [h4]; dsimp only
  rw [hp, Bool.not_true, if_neg Bool.false_ne_true, evalWithAnswerFn_bind, h5, evalWithAnswerFn_bind, l0]; dsimp only
  rw [evalWithAnswerFn_bind, l1]; dsimp only
  rw [evalWithAnswerFn_bind, l2]; dsimp only
  rw [evalWithAnswerFn_bind, l3]; dsimp only
  rw [evalWithAnswerFn_pure]

theorem verify_run {h : Hash} {pk pk' : PublicKey} {msg : Message} {sig : Sig} {sg : ParsedSig} {r : MRVal} {gd : GoodDigest} {c t : Nat}
    {m0 m1 m2 m3 m4 : Node × Node} {a0 a1 a2 : PublicKey} (h1 : decodeSig sig = some sg) (h2 : sg.r = r) (h3 : decodeHMsg (h (wireHMsg (widen r) msg)) = some (gd, c))
    (h4 : authTopJoin sg.authTopRem c = some t) (hp : padOK gd.pos sg = true) (h5 : evalWithAnswerFn h (ftsVerifyM gd sg) = m0)
    (l0 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 0 m0) = some (m1, a0)) (l1 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 1 m1) = some (m2, a1))
    (l2 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 2 m2) = some (m3, a2)) (l3 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 3 m3) = some (m4, pk')) :
    evalWithAnswerFn h (verifyIdeal pk msg sig) = (pk' == pk) := by
  subst h2
  exact verifyBody_eval h1 h3 h4 hp h5 l0 l1 l2 l3

theorem out_top (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).authTopRem = (authTopStrip ((o 3).path.getLastD 0)).1 := by rw [mkSig]

theorem verify_signed (hde : ∀ p : ParsedSig, Encodable p → decodeSig (encodeSig p) = some p) {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (msg : Message) (r : MRVal)
    (gd : GoodDigest) (sig : Sig) (hd : decodeHMsg (h (wireHMsg (widen r) msg)) = some (gd, (authTopStrip (topSib ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ gd.pos.lf3.val)).2))
    (hs : Signed h seed q3 gd r sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (pkChainM (nodesOf q3))) msg sig) = true := by
  obtain ⟨f, q, o, m, ds, w, hf, hm, hw, e0, e1, e2, e3, rfl⟩ := hs
  let pk := evalWithAnswerFn h (pkChainM (nodesOf q3))
  have hl := fun l hl => layer_fwd h hl (hm l hl) (out_sent r hf hm (pkUnpackSum pk) hl) (by
    rintro rfl
    rw [hw, show pkUnpackSum pk = _ from pkChainM_sum h (nodesOf q3), Nat.mod_eq_of_lt (pkSumOf_lt _ _)]
    rfl)
  have l0 := hl 0 (by decide); have l1 := hl 1 (by decide); have l2 := hl 2 (by decide); have l3 := hl 3 (by decide)
  rw [if_neg (by decide), ← (hm 0 (by decide)).top (by decide), e0] at l0
  rw [if_neg (by decide), ← (hm 1 (by decide)).top (by decide), e1] at l1
  rw [if_neg (by decide), ← (hm 2 (by decide)).top (by decide), e2] at l2
  rw [if_pos rfl, hw, e3] at l3
  have ht : topSib ⟨nodesL h seed 3 0, q3, cache3 h seed⟩ gd.pos.lf3.val = (o 3).path.getLastD 0 := by
    have e := authPath_eq h seed gd.pos (l := 3) (by decide) 0 q3
    have e' := (hm 3 (by decide)).path
    rw [hw, Bind2.tree_three] at e'
    rw [e']; unfold topSib
    exact congrArg (fun x => x.1.getLastD 0) e
  rw [ht] at hd
  rw [verify_run (hde _ (out_encodable r hf hm)) rfl hd (by rw [out_top]; exact authTop_join (top_in hf hm)) (pad_fwd (out_stream r gd.pos f o)) (out_fts r hf hm) l0 l1 l2 l3]
  exact beq_self_eq_true _

section
attribute [local irreducible] htShape searchM signLoopM htTreeM nodesL pkRootOf

theorem keygen_eq {h : Hash} {sk : SecretKey} {t : TreeOut} {q3 : VT × VT} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0 none []) = t) (hq : t.top = some q3) :
    evalWithAnswerFn h (keygenIdeal sk) = evalWithAnswerFn h (pkChainM (nodesOf q3)) := by
  unfold keygenIdeal
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, ht, hq, Option.map_some, Option.getD_some]

theorem sign_inv {h : Hash} {sk : SecretKey} {t : TreeOut} {msg : Message} {sig : Sig} {fuel : Nat} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0 none []) = t)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) :
    ∃ q3 r0, t.top = some q3 ∧ evalWithAnswerFn h (signLoopM (skSeedOf sk) msg ⟨t.nds, q3, cache3 h (skSeedOf sk)⟩ r0 fuel 0 0 [] []) = some sig := by
  unfold signWithFuel at hs
  rw [evalWithAnswerFn_bind, eval_sparse_tree, ht] at hs
  obtain ⟨nds, mids, _ | q3⟩ := t
  · dsimp only at hs; rw [evalWithAnswerFn_pure] at hs; cases hs
  · dsimp only at hs; rw [evalWithAnswerFn_bind] at hs; exact ⟨q3, _, rfl, hs⟩

theorem verify_fuel (hde : ∀ p : ParsedSig, Encodable p → decodeSig (encodeSig p) = some p) (fuel : Nat) (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  have ht := eval_tree h (skSeedOf sk) (l := 3) (by decide) 0 none (ds := []) (fun c => by rw [List.getD_nil]; exact Nat.zero_le _) (fun _ hp => by cases hp)
  obtain ⟨q3, r0, hq, hs⟩ := sign_inv ht hs
  rw [keygen_eq ht hq]
  obtain ⟨r, gd, hd, hsig⟩ := loop_signed (Signer.search2M_good h _ _ _ _ hq) msg r0 sig _ _ _ _ _ hs
  exact verify_signed hde msg r gd sig hd hsig

end

/-- **Whenever the signer returns a signature, the verifier accepts it**, for every hash, key and message. -/
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  unfold signIdeal at hs
  exact verify_fuel (fun _ => Bind2.decode_encode) _ h sk msg sig hs

end ShrincsGolfCandidate.S2769.Corr
