import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkI1
import ShrincsGolfCandidate.Match.RedPlantOver3
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.RedBillGen
import ShrincsGolfCandidate.Match.RedPkFPrice
import ShrincsGolfCandidate.Match.RedPkKFloor
import ShrincsGolfCandidate.S2795.RedHtMain
import ShrincsGolfCandidate.Match.RedPkELaw
import ShrincsGolfCandidate.Match.RedPkERep
import ShrincsGolfCandidate.Match.RedPlantOver4

section
/-! # Package I: search failure on the streams of a uniform table (`PkI.lean`). `trees_fail` is F2 -/

namespace ShrincsGolfCandidate.S2769.Red.PkI

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.BudF (pr pr_mono pr_or_le pr_exists_le pr_equiv pr_prod sum_div_card_le)
open ShrincsGolfCandidate.S2795.Security (ofQ)
open scoped ENNReal BigOperators

/-- A bound for every value of the rest is a bound. -/
theorem pr_side {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty B] (e : A ≃ C × B) (P : B → Prop) {w : ℝ≥0∞} (h : pr P ≤ w) :
    pr (fun a => P (e a).2) ≤ w := by
  rw [pr_equiv e fun x => P x.2, pr_prod]
  exact sum_div_card_le _ _ fun _ => h

theorem finite_tree : Finite STree :=
  Finite.of_injective (β := (Σ l : Fin 4, TreeN l.val) ⊕ PosN) (fun t => match t with | .ht l tr => .inl ⟨l, tr⟩ | .fts pos => .inr pos) fun a b e => by
    cases a <;> cases b <;> simp at e ⊢
    all_goals exact e

/-- Failure of tree `t`, over uniform secrets. -/
theorem plant_fail [Fintype Plant] (t : STree) : pr (fun w : Plant => pairOf (w.sr t) t = none) ≤ ENNReal.ofReal (wT t) := by
  classical
  have : Finite STree := finite_tree
  -- everything but the stream of `t`
  let e : Plant ≃ ({x : Plant // x.sr t = fun _ => 0}) × (TimeN → BitVec 256) :=
    { toFun := fun w => (⟨{ w with sr := Function.update w.sr t fun _ => 0 }, by simp⟩, w.sr t)
      invFun := fun x => { x.1.1 with sr := Function.update x.1.1.sr t x.2 }
      left_inv := fun w => by simp
      right_inv := fun x => by
        obtain ⟨⟨w, hw⟩, f⟩ := x
        have : Function.update w.sr t (fun _ => 0) = w.sr := by rw [← hw]; exact Function.update_eq_self t w.sr
        refine Prod.ext (Subtype.ext ?_) (Function.update_self ..)
        simp only [Function.update_idem]
        rw [this] }
  let _ : Fintype {x : Plant // x.sr t = fun _ => 0} := Subtype.fintype _
  exact pr_side e (fun f => pairOf f t = none) (pair_fail t)

theorem many {Ω : Type} [Fintype Ω] {n : Nat} (P : Fin n → Ω → Prop) (w : ℝ) (h : ∀ i, pr (P i) ≤ ENNReal.ofReal w) :
    pr (fun x => ∃ i, P i x) ≤ ENNReal.ofReal (n * w) := by
  refine (pr_mono fun x ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩).trans ((pr_exists_le Finset.univ P).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- F2 as a share of the plants. -/
theorem trees_share [Fintype Plant] : pr (fun w : Plant => ¬ TreesOk w.sr) ≤ ofQ (33 / 10 / 2 ^ 130) := by
  let T : Plant → Prop := fun w => ∃ tr : TreeN (3 : Fin 4).val, pairOf (w.sr (.ht 3 tr)) (.ht 3 tr) = none
  have cov : ∀ w : Plant, ¬ TreesOk w.sr → T w := fun w hw => ⟨⟨0, by decide⟩, Option.not_isSome_iff_eq_none.1 hw⟩
  have hT : pr T ≤ ENNReal.ofReal ((2 ^ htTreeBits 3 : Nat) * wHt 3) := many _ _ fun tr => plant_fail (.ht 3 tr)
  refine (pr_mono cov).trans (hT.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [htTreeBits]
  push_cast
  norm_num [wHt]

/-- F2. **Search failure**. -/
theorem trees_fail : Pr[fun w : Plant => ¬ TreesOk w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130) := by
  let _ : Fintype Plant := Fintype.ofFinite _
  exact (@probEvent_uniformSample _ _ _ _ fun _ => Classical.propDecidable _).trans_le trees_share

end ShrincsGolfCandidate.S2769.Red.PkI

/-! # `BillLaw.lean`, part 3 (`RedBillLaw3.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE HalfBad RootBad)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- D3. **Signing shows more.** -/
theorem rem_reveal {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) (hp : ∀ t, Pub sd sw t → Pub sd' sw' t)
    (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd' sw' a b → f a = f b) :
    expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) (f w)) = expectedValue (rem sd sw w0) fun w => f w w :=
  PkE.rem_reveal hm hp f hf

theorem plant_rem (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd sw a b → f a = f b) :
    expectedValue ($ᵗ Plant) (fun w => expectedValue (rem sd sw w) (f w)) = expectedValue ($ᵗ Plant) fun w => f w w :=
  PkE.plant_rem f hf

/-- B0. **A search below a leaf of layers 1 to 3 succeeds at least half the time**, and fails with a chance that is not tiny: at most `mTop` offers, each accepted with
chance at most `1 / 48000`, and `(1 - 1 / m) ^ m ≥ 1 / 4`. `rem` fixes which of the two holds (`Seen.al`), so it raises the chance of a guess by at most these factors. -/
theorem unsent_alive (w : WotsLeaf) (h0 : w.l.val ≠ 0) : 1 / 2 ≤ Pr[fun f : TimeN → BitVec 256 => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ (TimeN → BitVec 256)] := Leak.alive w h0

theorem unsent_dead (w : WotsLeaf) (h0 : w.l.val ≠ 0) : 1 / 2 ^ 60 ≤ Pr[fun f : TimeN → BitVec 256 => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → BitVec 256)] := Leak.dead w h0

/-- B1. Numbers: room for the guess, at a node and in the message hash; in a failed tree there is nothing to hit, only a guess (`dead_sq`). -/
theorem merkle_sq : mM + 2 * mG ≤ cE := Leak.merkle_sq

theorem wots_sq : mW + 2 * mG ≤ cE := Leak.wots_sq

theorem dead_sq : 2 ^ 60 * mG ≤ cE := Leak.dead_sq

/-- B2. **Two hidden values of a search** (`guess` and `early` of `Law3.lean`): a given pair is the top pair, or an examined input. -/
theorem pair_hidden {t : STree} (ht : ¬ Pub sd sw t) (p : Node × Node) : Pr[fun w => topA (w.sr t) t = some p | rem sd sw w0] ≤ (if (pairA (w0.sr t) t).isSome then 2 else 2 ^ 60) * mG :=
  (PkF.pair_hidden ht p).trans (mul_le_mul_left (PkF.fac_le w0 t) _)

theorem early_hidden (hc : SignedConsistent sd sw) {c : NodeCall} (hk : c.Ok) (ht : ¬ Pub sd sw c.t) :
    Pr[EarlyNode sd sw c | rem sd sw w0] ≤ (if (pairA (w0.sr c.t) c.t).isSome then 2 else 2 ^ 60) * mG :=
  (PkF.early_hidden hc hk ht).trans (mul_le_mul_left (PkF.fac_le w0 c.t) _)

/-- The same for the message calls of a search; rejected pairs count too. -/
theorem msg_hidden (hc : SignedConsistent sd sw) (f : WotsLeaf) (q : Query) (p : Node × Node) (hq : q = msgQ f p.1 p.2) :
    Pr[EarlyMsg sw f q p | rem sd sw w0] ≤ (if (pairA (w0.sr f.sub) f.sub).isSome then 2 else 2 ^ 60) * mG :=
  hq ▸ (PkF.msg_hidden hc f (by decide) p).trans (mul_le_mul_left (PkF.fac_le w0 f.sub) _)

/-- B3. Site calls: as at 2,790, without doubled nodes. -/
theorem site_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) {q : Query} (h : (frame q).isSome) : price raw sd sw w0 q + repCost q ≤ cE + cE * surcharge sd :=
  PkE.site_price raw hk hc h

/-- B4. **Calls at matched trees.** -/
theorem node_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) {q : Query} (h : (nodeFrame q).isSome) :
    price raw sd sw w0 q + repCost q ≤ cE + cE * surcharge sd :=
  PkF.node_price raw hk hc h

/-- B5. Counter hash, public root, keys, and calls that mean nothing. -/
theorem other_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) {q : Query} (h : frame q = none) (h' : nodeFrame q = none) :
    price raw sd sw w0 q + repCost q ≤ cE :=
  PkF.other_price raw hk hc h h'

/-- **The price of one hash call.** -/
theorem query_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) (w0 : Plant) (q : Query) :
    price raw sd sw w0 q + repCost q ≤ cE + cE * surcharge sd := by
  rcases hf : frame q with _ | a
  · rcases hn : nodeFrame q with _ | c
    · exact (other_price raw hk hc hf hn).trans le_self_add
    · exact node_price raw hk hc (by rw [hn]; rfl)
  · exact site_price raw hk hc (by rw [hf]; rfl)

end ShrincsGolfCandidate.S2769.Red

-- Generated by link.py; do not edit.

/-! # Package K in the words of the outline (`PkK.lean`): H1 and H2 of `BillDet.lean` -/

namespace ShrincsGolfCandidate.S2769.Red.PkK

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Security (keyCost FailLaw IsKey alive Q_KEYGEN ofQ)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)
open scoped ENNReal

/-- H1. -/
theorem bill_wide (hW : KeyW.Security.WinBill94) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
    (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e)) {Q : Nat} (h1 : Q_KEYGEN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ LOSS ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  Security.bill_wide hW σ fails P A hF hP h1 h2

/-- H2. -/
theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_KEYGEN) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  security_below_keygen_of idealProgram Q_KEYGEN
    (fun h sk => by change Q_KEYGEN ≤ calls h (some <$> keygenIdeal sk); rw [calls_map]; exact calls_keygenIdeal_ge h sk) adv Q hQ

end ShrincsGolfCandidate.S2769.Red.PkK

/-! # `BillDet.lean`, part 3 (`RedBillDet3.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_KEYGEN ofQ)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

open ShrincsGolfCandidate.S2795.Red (hMsgFrame ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

section

open Classical

end

section

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}

include hpa

end

section

open Classical

end

/-- F2. **Search failure**, from `SearchCaps` on the streams of a uniform table. -/
theorem trees_fail : Pr[fun w : Plant => ¬ TreesOk w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130) :=
  PkI.trees_fail

/-- H2. No forgery is cheaper than keygen. -/
theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_KEYGEN) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  PkK.security_below_keygen adv Q hQ

end ShrincsGolfCandidate.S2769.Red

/-!
# The potential (`PkEPot.lean`)

Package E, B6 of `BillLaw.lean`, from `S2795/RedBillPot.lean`: the bad checks, plus the repeat potential of the doubled leaves
(`PkERep.lean`, `0` when no layer is doubled).
-/

namespace ShrincsGolfCandidate.S2769.Red.PkE

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Security (cE)
open ShrincsGolfCandidate.S2795.Red (Gen.call_eq)
open scoped ENNReal

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- A call adds its price to the bad checks, exactly. -/
theorem bad_call (raw : CtrTab) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => Pr[fun w => Check.bad (wordsOf w.sr raw).words (sd, sw, q, y) w | rem sd sw w0]) = price raw sd sw w0 q :=
  (Gen.call_eq (rem sd sw w0) fun x : BitVec 256 × Plant => queryBad (wordsOf x.2.sr raw).words sd sw q x.1 x.2).symm

theorem ev_const_rem (c : ℝ≥0∞) : expectedValue (rem sd sw w0) (fun _ => c) = c := expectedValue_const (by simp) c

/-- A call raises the mean of the repeat potential by at most its payment. -/
theorem rep_call (checks : List Check) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => expectedValue (rem sd sw w0) fun w => repPot w ((sd, sw, q, y) :: checks)) ≤
      expectedValue (rem sd sw w0) (fun w => repPot w checks) + repCost q := by
  rw [S2795.Red.Gen.ev_swap]
  calc _ ≤ expectedValue (rem sd sw w0) (fun w => repPot w checks + repCost q) :=
        expectedValue_mono_of_support fun w _ => repPot_step_le w checks sd sw q
    _ = _ := by rw [expectedValue_add, ev_const_rem]

/-- B6. A fresh call, from `query_price`. -/
theorem pot_query (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) (checks : List Check) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => pot raw sd sw w0 ((sd, sw, q, y) :: checks)) ≤ pot raw sd sw w0 checks + (cE + cE * surcharge sd) := by
  unfold pot
  simp only [List.map_cons, List.sum_cons]
  rw [expectedValue_add, expectedValue_add, bad_call, expectedValue_const (probFailure_uniformSample _)]
  refine (add_le_add le_rfl (rep_call checks q)).trans ?_
  rw [show ∀ a b c d : ℝ≥0∞, a + b + (c + d) = b + c + (a + d) from fun a b c d => by ring]
  exact add_le_add le_rfl (query_price raw hk hc w0 q)

theorem prob_eq_ev (m : ProbComp Plant) (P : Plant → Prop) [DecidablePred P] : Pr[P | m] = expectedValue m fun w => if P w then 1 else 0 := by
  rw [probEvent_eq_tsum_ite, expectedValue_def]; exact tsum_congr fun w => by split_ifs <;> simp

/-- B6. **A signature** does not change the mean. -/
theorem pot_reveal (raw : CtrTab) {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u)
    (hp : ∀ t, Pub sd sw t → Pub sd' sw' t) (checks : List Check) :
    expectedValue (rem sd sw w0) (fun w => pot raw sd' sw' w checks) = pot raw sd sw w0 checks := by
  classical
  have key : ∀ f : Plant → ℝ≥0∞, expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) f) = expectedValue (rem sd sw w0) f :=
    fun f => rem_reveal hm hp (fun _ => f) fun _ _ _ => rfl
  have hS : expectedValue (rem sd sw w0) (fun w => (checks.map fun ch => Pr[fun w' => ch.bad (wordsOf w'.sr raw).words w' | rem sd' sw' w]).sum) =
      (checks.map fun ch => Pr[fun w => ch.bad (wordsOf w.sr raw).words w | rem sd sw w0]).sum := by
    induction checks with
    | nil => simp [expectedValue_def]
    | cons ch l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [expectedValue_add, ih, prob_eq_ev (rem sd sw w0)]
      simp only [prob_eq_ev (rem sd' sw' _) (fun w : Plant => ch.bad (wordsOf w.sr raw).words w)]
      rw [key]
  unfold pot
  rw [expectedValue_add, hS, key]

theorem bad_le_sum (raw : CtrTab) (checks : List Check) : Pr[fun w => ∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w | rem sd sw w0] ≤
    (checks.map fun ch => Pr[fun w => ch.bad (wordsOf w.sr raw).words w | rem sd sw w0]).sum := by
  induction checks with
  | nil => rw [probEvent_eq_zero_iff.2 fun w _ h => by obtain ⟨_, h, _⟩ := h; cases h]; exact bot_le
  | cons ch l ih =>
    refine le_trans ((probEvent_mono fun w _ h => ?_).trans (probEvent_or_le _ (fun w : Plant => ch.bad (wordsOf w.sr raw).words w) fun w => ∃ ch ∈ l, ch.bad (wordsOf w.sr raw).words w)) (add_le_add le_rfl ih)
    obtain ⟨c, hc, h⟩ := h
    rcases List.mem_cons.1 hc with rfl | hc
    exacts [.inl h, .inr ⟨c, hc, h⟩]

/-- B6. **At the end**, for records with distinct queries. -/
theorem bad_le_pot (raw : CtrTab) (checks : List Check) (hn : (checks.map fun ch => ch.2.2.1).Nodup) :
    Pr[fun w => (∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w) ∨ RepHit w checks | rem sd sw w0] ≤ pot raw sd sw w0 checks := by
  classical
  refine (probEvent_or_le _ _ _).trans (add_le_add (bad_le_sum raw checks) ?_)
  rw [prob_eq_ev]
  exact expectedValue_mono_of_support fun w _ => by split_ifs with h; exacts [one_le_repPot hn h, bot_le]

end ShrincsGolfCandidate.S2769.Red.PkE

end

/-! # `BillLaw.lean`, part 4 (`RedBillLaw4.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE HalfBad RootBad)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- B6. A call adds its price, a signature adds nothing, and the potential bounds the wins. -/
theorem pot_query (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) (checks : List Check) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => pot raw sd sw w0 ((sd, sw, q, y) :: checks)) ≤ pot raw sd sw w0 checks + (cE + cE * surcharge sd) :=
  PkE.pot_query raw hk hc checks q

theorem pot_reveal (raw : CtrTab) {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u)
    (hp : ∀ t, Pub sd sw t → Pub sd' sw' t) (checks : List Check) :
    expectedValue (rem sd sw w0) (fun w => pot raw sd' sw' w checks) = pot raw sd sw w0 checks :=
  PkE.pot_reveal raw hm hp checks

theorem bad_le_pot (raw : CtrTab) (checks : List Check) (hn : (checks.map fun ch => ch.2.2.1).Nodup) :
    Pr[fun w => (∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w) ∨ RepHit w checks | rem sd sw w0] ≤ pot raw sd sw w0 checks :=
  PkE.bad_le_pot raw checks hn

end ShrincsGolfCandidate.S2769.Red
