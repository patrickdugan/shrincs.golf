import ShrincsGolfCandidate.Match.RedBillLaw3
import ShrincsGolfCandidate.Match.RedPkI
import ShrincsGolfCandidate.S2795.RedHtMain
import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkKFloor

/-! # Package K in the words of the outline (`PkK.lean`): H1 and H2 of `BillDet.lean` -/

namespace ShrincsGolfCandidate.S2769.Red.PkK

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Security (keyCost FailLaw IsKey alive Q_MIN ofQ)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)
open scoped ENNReal

/-- H1. -/
theorem bill_wide {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm S2795.Security.Salt GoodDigest)
    (A : Env → Adv S2795.Security.Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e)) {Q : Nat} (h1 : Q_MIN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ LOSS ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  Security.bill_wide σ fails P A hF hP h1 h2

/-- H2. -/
theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_MIN) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  security_below_keygen_of idealProgram Q_MIN
    (fun h sk => by change Q_MIN ≤ calls h (some <$> keygenIdeal sk); rw [calls_map]; exact calls_keygenIdeal_ge h sk) adv Q hQ

end ShrincsGolfCandidate.S2769.Red.PkK

/-! # `BillDet.lean`, part 3 (`RedBillDet3.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_MIN ofQ)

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
theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_MIN) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  PkK.security_below_keygen adv Q hQ

end ShrincsGolfCandidate.S2769.Red
