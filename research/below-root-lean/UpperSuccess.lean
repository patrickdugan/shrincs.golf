import UpperSigner

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
open ShrincsGolf OracleComp Contest
open ShrincsGolfCandidate.S2769 (VT)
set_option Elab.async false
set_option maxHeartbeats 600000
attribute [local irreducible] attemptM cachedTreeM saveM signTreeM ftsSignM openTopM counterM siblingM
  HT.rootM encode signLoopM HT.levelsM

variable (h : Hash) (seed : Seed) (t : Top) (n : Nonce) (d : Digest) (sig : Sig)

/-- The layer references are tied to the encoded output of the real attempt. -/
structure ByLayer (f : Signed) where
  ctr : Nat
  words : Nat → List Nat
  fields : Nat → OpenLayer
  pairs : Nat → VT × VT
  finalPair : pairs 3 = t.pair
  fits : FitsLayers d.1 fields
  encoded : sig = encode ((n.1,n.2,low (2^24) ctr),
    packFts f, packed d.1 fields)
  layers : ∀ i, i < 4 → LayerWitness h seed d.1 i ctr
    (if i = 0 then f.roots
     else nodes (pairs (i-1))) (words i) (fields i) (pairs i)

private theorem assemble (f : Signed) (ctr : Nat) {a b c last : OpenLayer}
    {ds u v z : List Nat} {qa qb qc : VT × VT}
    (wa : LayerWitness h seed d.1 0 ctr
      f.roots ds a qa)
    (wb : LayerWitness h seed d.1 1 ctr (nodes qa) u b qb)
    (wc : LayerWitness h seed d.1 2 ctr (nodes qb) v c qc)
    (wd : LayerWitness h seed d.1 3 ctr (nodes qc) z last t.pair) :
    Nonempty (ByLayer h seed t n d (encode ((n.1,n.2,low (2^24) ctr),
      packFts f, packHT d.1 a b c last)) f) := by
  have fit := (levels_verify h seed wa wb wc wd).1
  let words : Nat → List Nat
    | 0 => ds
    | 1 => u
    | 2 => v
    | _ => z
  let pairs : Nat → VT × VT
    | 0 => qa
    | 1 => qb
    | 2 => qc
    | _ => t.pair
  refine ⟨⟨ctr,words,_,pairs,rfl,fit,rfl,?_⟩⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact wa
  · exact wb
  · exact wc
  · exact wd

abbrev Issued := ByLayer h seed t n d sig (evalWithAnswerFn h (ftsSignM ask d.route seed))

/-- Retain the witnesses produced along the cached signer computation.
The evaluation steps follow Contest.attempt_verified. -/
theorem issued_of_success (ht : TopOK h seed t)
    (e : evalWithAnswerFn h (attemptM seed t n d) = .inr sig) :
    Nonempty (Issued h seed t n d sig) := by
  rw [attemptM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  rw [saved_node h seed d.1 0 t (by decide)] at e
  generalize hx : evalWithAnswerFn h (counterM ..) = x at e
  rcases x with _|⟨ctr,ds⟩
  · cases e
  obtain ⟨hctr,hvalid,hword⟩ := counter_spec h _ _ _ hx
  rw [sibling_ok h seed d.1 ht (by decide)] at hword
  have hw : WordOK h seed d.1 0 ctr (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots ds :=
    ⟨hvalid,hword⟩
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  rw [cached_eval, saved_node h seed d.1 1 t (by decide)] at e
  generalize ha : evalWithAnswerFn h (signTreeM ..) = a at e
  rcases a with _|⟨a,u⟩
  · cases e
  obtain ⟨qa,wa,hb0⟩ := sign_step h seed d.1 ht (by decide) ctr hw ha
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  rw [cached_eval, saved_node h seed d.1 2 t (by decide)] at e
  generalize hb : evalWithAnswerFn h (signTreeM ..) = b at e
  rcases b with _|⟨b,v⟩
  · cases e
  obtain ⟨qb,wb,hc0⟩ := sign_step h seed d.1 ht (by decide) ctr hb0 hb
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  rw [cached_eval] at e
  generalize hc : evalWithAnswerFn h (signTreeM ..) = c at e
  rcases c with _|⟨c,z⟩
  · cases e
  obtain ⟨qc,wc,hd0⟩ := sign_step h seed d.1 ht (by decide) ctr hc0 hc
  have wd := open_step h seed d.1 ht ctr hd0
  dsimp only at e
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Sum.inr.injEq] at e
  subst sig
  exact assemble h seed t n d (evalWithAnswerFn h (ftsSignM ask d.route seed)) ctr wa wb wc wd

/-- A successful attempt and a verifier starting at a different pair.
No layer correctness or compatibility hypotheses are supplied by the caller. -/
theorem successful_change (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (e : evalWithAnswerFn h (attemptM seed t n d) = .inr sig)
    (s : HTFields) (k top : Nat) (start : Node × Node)
    (he : evalWithAnswerFn h (HT.levelsM ask (rootPK h t) d.1 s k top [0,1,2,3] start) = true)
    (hne : start ≠ (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots) (hc : k < CR 0) :
    let H := fun b => h (asQuery b)
    ∃ w : Issued h seed t n d sig,
    (∃ v, Reached H d.1 s k top start 4 v ∧ rootQuery v ≠ rootQuery (nodes (w.pairs 3)) ∧
      HT.rootM (M:=Id) H v = HT.rootM (M:=Id) H (nodes (w.pairs 3))) ∨
    (∃ i, ∃ hi : i < 4, ∃ v, Reached H d.1 s k top start i v ∧
      (∀ j < CR 0, HT.wordBlock d.1 i k v ≠ HT.wordBlock d.1 i j
        (if i = 0 then (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots
         else nodes (w.pairs (i-1)))) ∧
      evidence H d.1 s k top v i (signedAttempt (w.layers i hi) hi w.fits true)) := by
  obtain ⟨w⟩ := issued_of_success h seed t n d sig (top_ok h seed ht) e
  refine ⟨w,?_⟩
  unfold rootPK at he
  rw [← w.finalPair] at he
  exact signed_levels w.pairs w.words _ w.fits w.layers s k top start he hne hc

#print axioms issued_of_success
#print axioms successful_change
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
