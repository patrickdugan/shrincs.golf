import ShrincsGolfCandidate.Match.RedPlantOver4
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.RedBillGen
import ShrincsGolfCandidate.Match.RedBillDet3
import ShrincsGolfCandidate.Match.RedPkELaw

/-!
# The potential (`PkEPot.lean`)

Package E, B6 of `BillLaw.lean`, from `S2795/RedBillPot.lean` without doubled nodes.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkE

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Security (cE)
open ShrincsGolfCandidate.S2795.Red (Gen.call_eq)
open scoped ENNReal

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- A call adds its price, exactly. -/
theorem pot_call (raw : CtrTab) (checks : List Check) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => pot raw sd sw w0 ((sd, sw, q, y) :: checks)) = pot raw sd sw w0 checks + price raw sd sw w0 q := by
  have h1 : expectedValue ($ᵗ BitVec 256) (fun y => Pr[fun w => Check.bad (wordsOf w.sr raw).words (sd, sw, q, y) w | rem sd sw w0]) = price raw sd sw w0 q :=
    (Gen.call_eq (rem sd sw w0) fun x : BitVec 256 × Plant => queryBad (wordsOf x.2.sr raw).words sd sw q x.1 x.2).symm
  unfold pot
  simp only [List.map_cons, List.sum_cons]
  rw [expectedValue_add, h1, expectedValue_const (probFailure_uniformSample _), add_comm]

/-- B6. A fresh call, from `query_price`. -/
theorem pot_query (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) (checks : List Check) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => pot raw sd sw w0 ((sd, sw, q, y) :: checks)) ≤ pot raw sd sw w0 checks + (cE + cE * surcharge sd) :=
  (pot_call raw checks q).trans_le (add_le_add le_rfl (query_price raw hk hc w0 q))

theorem prob_eq_ev (m : ProbComp Plant) (P : Plant → Prop) [DecidablePred P] : Pr[P | m] = expectedValue m fun w => if P w then 1 else 0 := by
  rw [probEvent_eq_tsum_ite, expectedValue_def]; exact tsum_congr fun w => by split_ifs <;> simp

/-- B6. **A signature** does not change the mean. -/
theorem pot_reveal (raw : CtrTab) {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u)
    (hp : ∀ t, Pub sd sw t → Pub sd' sw' t) (checks : List Check) :
    expectedValue (rem sd sw w0) (fun w => pot raw sd' sw' w checks) = pot raw sd sw w0 checks := by
  classical
  have key : ∀ f : Plant → ℝ≥0∞, expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) f) = expectedValue (rem sd sw w0) f :=
    fun f => rem_reveal hm hp (fun _ => f) fun _ _ _ => rfl
  unfold pot
  induction checks with
  | nil => simp [expectedValue_def]
  | cons ch l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [expectedValue_add, ih, prob_eq_ev (rem sd sw w0)]
    simp only [prob_eq_ev (rem sd' sw' _) (fun w : Plant => ch.bad (wordsOf w.sr raw).words w)]
    rw [key]

/-- B6. **At the end.** -/
theorem bad_le_pot (raw : CtrTab) (checks : List Check) : Pr[fun w => ∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w | rem sd sw w0] ≤ pot raw sd sw w0 checks := by
  induction checks with
  | nil => rw [probEvent_eq_zero_iff.2 fun w _ h => by obtain ⟨_, h, _⟩ := h; cases h]; exact bot_le
  | cons ch l ih =>
    refine le_trans ((probEvent_mono fun w _ h => ?_).trans (probEvent_or_le _ (fun w : Plant => ch.bad (wordsOf w.sr raw).words w) fun w => ∃ ch ∈ l, ch.bad (wordsOf w.sr raw).words w)) (add_le_add le_rfl ih)
    obtain ⟨c, hc, h⟩ := h
    rcases List.mem_cons.1 hc with rfl | hc
    exacts [.inl h, .inr ⟨c, hc, h⟩]

end ShrincsGolfCandidate.S2769.Red.PkE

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

theorem bad_le_pot (raw : CtrTab) (checks : List Check) : Pr[fun w => ∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w | rem sd sw w0] ≤ pot raw sd sw w0 checks :=
  PkE.bad_le_pot raw checks

end ShrincsGolfCandidate.S2769.Red
