import ShrincsGolfCandidate.Match.RedPlantTree2
import ShrincsGolfCandidate.Match.RedPkD2
import ShrincsGolfCandidate.S2795.RedOverLaw
import ShrincsGolfCandidate.Match.RedRepDef
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.RedBillGen
import ShrincsGolfCandidate.Match.RedPkKBill
import ShrincsGolfCandidate.S2795.RedHtMain

section
/-! # `PlantOver.lean`, part 2 (`RedPlantOver2.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795 (joinAns)

open ShrincsGolfCandidate.S2795.Wire (wireBgsPrf wirePrfHt wirePrfMsg)

open ShrincsGolfCandidate.S2795.Red (searchV ReadsFrom CtrN ctrN finSampler finite_bitVec256 finite_bitVec128 BIAS decodeBy gameSk)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)

open scoped ENNReal

/-- Counter answers, and the message answers inside a search, are planted for the carry of their leaf. -/
noncomputable def keyEnc (t : HTab) : HKey → BitVec 256 ≃ BitVec 256
  | .srch x i => match x.up, (callsOf t.vals (t.sr x) x)[i.val]? with
    | some w, some q => Unsent4.encU t.vals w q
    | _, _ => Equiv.refl _
  | .wots w _ => shiftAns w.l (auth0CarryOf t.vals w)
  | _ => Equiv.refl _

/-- P3. Everything is finite. -/
theorem finite_hTab : Finite HTab :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.finite_hTab

theorem finite_plant : Finite Plant :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.finite_plant

theorem finite_prfTab : Finite PrfTab :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.finite_prfTab

theorem finite_ctrTab : Finite CtrTab :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.finite_ctrTab

instance : Finite Plant := finite_plant

noncomputable instance : SampleableType HTab := have := finite_hTab; finSampler _

noncomputable instance : SampleableType Plant := finSampler _

noncomputable instance : SampleableType CtrTab := have := finite_ctrTab; finSampler _

/-- P3. Every choice of starts comes from some PRF answers. -/
theorem prfPlant_surj : Function.Surjective prfPlant :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.prfPlant_surj

/-- PRF answers that fit the secrets `w`, uniformly. -/
noncomputable def prfGiven (w : Plant) : ProbComp PrfTab := have := finite_prfTab; S2795.Red.Gen.fib prfPlant_surj (w.gs, w.co)

end ShrincsGolfCandidate.S2769.Red

/-! # `BillLaw.lean`, part 2 (`RedBillLaw2.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE HalfBad RootBad)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

/-- **Secrets given the shown values.** -/
noncomputable def rem (sd : List GoodDigest) (sw : Words) (w0 : Plant) : ProbComp Plant := S2795.Red.Gen.unif (Seen sd sw w0) ⟨w0, Seen.refl w0⟩

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- D1. The tree below a leaf is published exactly when the leaf has signed. -/
theorem pub_sub (hc : SignedConsistent sd sw) (w : WotsLeaf) : Pub sd sw w.sub ↔ (sw w).isSome :=
  @ShrincsGolfCandidate.S2769.Red.PkE.pub_sub sd sw hc w

/-- D2. In an unpublished tree every value below a nonce node is hidden. -/
theorem low_hidden (hc : SignedConsistent sd sw) {t : STree} (ht : ¬ Pub sd sw t) {k i : Nat} {u : Label × Label} (hu : t.inputs k i = some u) :
    ¬ Disclosed sd sw u.1 ∧ ¬ Disclosed sd sw u.2 :=
  @ShrincsGolfCandidate.S2769.Red.PkE.low_hidden sd sw hc t ht k i u hu

/-- D2. One of the two is disclosed without the other only at a round-0 owner, after `HalfBad`. -/
theorem low_half (hc : SignedConsistent sd sw) {t : STree} {k i : Nat} {u : Label × Label} (hu : t.inputs k i = some u)
    (h : ¬ (Disclosed sd sw u.1 ↔ Disclosed sd sw u.2)) : HalfBad sd :=
  @ShrincsGolfCandidate.S2769.Red.PkE.low_half sd sw hc t k i u hu h

/-- What a call costs, in the state `sd`, `sw`. -/
noncomputable def price (raw : CtrTab) (sd : List GoodDigest) (sw : Words) (w0 : Plant) (q : Query) : ℝ≥0∞ :=
  Pr[fun x : BitVec 256 × Plant => queryBad (wordsOf x.2.sr raw).words sd sw q x.1 x.2 | S2795.Red.Gen.call (BitVec 256) (rem sd sw w0)]

/-- Bad checks, plus the potential of the doubled leaves (`0` when no layer is doubled). -/
noncomputable def pot (raw : CtrTab) (sd : List GoodDigest) (sw : Words) (w0 : Plant) (checks : List Check) : ℝ≥0∞ :=
  (checks.map fun ch => Pr[fun w => ch.bad (wordsOf w.sr raw).words w | rem sd sw w0]).sum + expectedValue (rem sd sw w0) fun w => repPot w checks

end ShrincsGolfCandidate.S2769.Red

end

/-! # `BillDet.lean`, part 2 (`RedBillDet2.lean`) -/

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

/-- The answer to `q`, if the signatures `sd`, `sw` give it away. -/
noncomputable def openAns (w : Plant) (_raw : CtrTab) (sd : List GoodDigest) (sw : Words) (q : Query) : Option (BitVec 256) :=
  match frame q with
  | some (s, xs) => if xs = (parents s).map (labelNode w.vals) ∧ InOpen sd sw s then some (w.firstAns s) else none
  | none => match nodeFrame q with
    | some c => if h : (Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i) ∧ ∃ j, (callsOf w.vals (w.sr c.t) c.t)[j]? = some q then
        some (stream (w.sr c.t) h.2.choose) else none
    | none => match rootFrame q with
      | some p => if p = rootPair w.sr then some w.rt.first else none
      | none => match wotsFrame q with
        | some (f, _, _, _) =>
          if h : (sw f).isSome ∧ ∃ j, (callsOf w.vals (w.sr f.sub) f.sub)[j]? = some q then some (shiftAns f.l (auth0CarryOf w.vals f) (stream (w.sr f.sub) h.2.choose)) else none
        | none => match leafFrame q with
          | some (m, x) => if x = w.mid m ∧ InOpen sd sw m.site then some (w.av m.site) else none
          | none => match rootRepFrame q with
            | some (j, x) => if x = w.rt.input j then some (w.rt.rep j) else none
            | none => none

end

section

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}

include hpa

end

section

open Classical

end

noncomputable def detCall (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : OracleComp World (BitVec 256 × DetSt) :=
  match openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
  | some a => pure (a, st)
  | none => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => pure (y, st.record (wordsOf w.sr raw) q y)

/-- The run of a forger with `rem` calls and `srem` signatures left. -/
noncomputable def detRun (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type} : OracleComp (World + SigningSpec Sizes69) α →
    Nat → Nat → DetSt → OracleComp World (DetOut α) :=
  OracleComp.construct (fun a rem srem st => pure (some (a, rem, srem), st)) fun q _ next rem srem st =>
    match q, next with
    | .inl (.inl coin), next => (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => next x rem srem st
    | .inl (.inr q), next => match rem with
      | 0 => pure (none, st)
      | rem + 1 => detCall w raw st q >>= fun p => next p.1 rem srem p.2
    | .inr m, next => match rem, srem with
      | rem + 1, srem + 1 => detSign w pm raw st m >>= fun p => next p.1 rem srem p.2
      | _, _ => pure (none, st)

noncomputable def detGame (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes69) : OracleComp World DetSt :=
  Prod.snd <$> detRun w pm raw (withVerify adv w.pk) Q LIFETIME ⟨[], [], []⟩

noncomputable def detExp (Q : Nat) (adv : Adversary Sizes69) : ProbComp (Plant × CtrTab × DetSt) := do
  let w ← $ᵗ Plant
  let pm ← $ᵗ MsgTab
  let raw ← $ᵗ CtrTab
  let st ← (simulateQ shared (detGame w pm raw Q adv)).run' ∅
  return (w, raw, st)

/-- H1. `CovClose.bill_le` with the larger loss. It costs `1.6e-5` of the `2.8e-3` that the sheet leaves. -/
theorem bill_wide (hW : KeyW.Security.WinBill94) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
    (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e)) {Q : Nat} (h1 : Q_KEYGEN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ LOSS ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  @ShrincsGolfCandidate.S2769.Security.bill_wide hW Env σ fails P A hF hP Q h1 h2

end ShrincsGolfCandidate.S2769.Red
