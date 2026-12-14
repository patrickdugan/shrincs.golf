import ShrincsGolfCandidate.Match.SmEvents
import ShrincsGolfCandidate.Match.RedPkJBill
import ShrincsGolfCandidate.Match.RedBillDet9
import ShrincsGolfCandidate.S2795.RedHtMain

section
namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

open PkJ.RunBill (sh sh_bind sh_hash sh_coin sh_pure ev_fix ev_avg Inv find_inv)
open Bgs4.Ext2899.R97 (ind)

/-- Use the minimum hazard and scale one. This form applies to a random
number of recorded checks and charges nothing for steps without a record. -/
theorem additive_step (w : Plant) (raw : CtrTab) (st : DetSt) (hv : Valid st.sd st.checks)
    (q : Query) (hd : hMsgFrameM q = none) (hm : memo st q = none) :
    priceR1 w st q + weight w raw st.checks ≤
      cE + expectedValue ($ᵗ BitVec 256)
        (fun y => weight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
  let h := cE - PkE.nS
  have he : PkE.nS + h = cE := add_tsub_cancel_of_le J4.nS_le_cE
  have hh : h ≠ ⊤ := ne_top_of_le_ne_top J4.cE_ne_top tsub_le_self
  have step := weight_step w raw hh he.ge st hv q hd hm 1 le_rfl
  rw [one_mul,one_mul] at step
  let a := weight w raw st.checks
  have ha : a ≤ a * (1 - h) + h := by
    calc a = a * 1 := (mul_one _).symm
      _ ≤ a * (1 - h + h) := mul_le_mul' le_rfl le_tsub_add
      _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' (weight_le ..))
  refine (add_le_add le_rfl ha).trans ?_
  rw [← add_assoc]
  refine (add_le_add step le_rfl).trans ?_
  rw [add_right_comm, he]

def spent (xs : List Check) := (xs.map fun _ => cE).sum
def result (w : Plant) (raw : CtrTab) (xs : List Check) :=
  ind (billed w raw xs) + guessSumR1 w xs

def Paid {α : Type} (w : Plant) (raw : CtrTab) (xs : List Check) (c : QueryCache HashSpec)
    (p : OracleComp World (DetOut α)) : Prop :=
  sh p c (fun x => result w raw x.1.2.checks) + (weight w raw xs + spent xs) ≤
    (1 + guessSumR1 w xs) + sh p c (fun x => spent x.1.2.checks)

theorem stop {α : Type} (w : Plant) (raw : CtrTab) (st : DetSt) (hv : Valid st.sd st.checks)
    (c : QueryCache HashSpec) (o : Option (α × ℕ × ℕ)) :
    Paid w raw st.checks c (pure (o,st)) := by
  have h : ind (billed w raw st.checks) + weight w raw st.checks ≤ 1 := by
    unfold ind
    split_ifs with hb
    · rw [weight_zero w raw hv.consistent hb, add_zero]
    · rw [zero_add]; exact weight_le ..
  rw [Paid,sh_pure,sh_pure,result,← add_assoc,add_right_comm (ind _) (guessSumR1 _ _) (weight _ _ _)]
  exact add_le_add (add_le_add h le_rfl) le_rfl

private theorem settle {p a b e r f g : ℝ≥0∞} (hp : p ≠ ⊤)
    (step : p + a ≤ cE + e) (ih : f + (e + (cE + b)) ≤ 1 + (p + r) + g) :
    f + (a + b) ≤ 1 + r + g := by
  refine ENNReal.le_of_add_le_add_right hp ?_
  calc _ = f + ((p + a) + b) := by ac_rfl
    _ ≤ f + ((cE + e) + b) := add_le_add le_rfl (add_le_add step le_rfl)
    _ = f + (e + (cE + b)) := by ac_rfl
    _ ≤ _ := ih
    _ = _ := by ac_rfl

theorem fresh {α : Type} (w : Plant) (raw : CtrTab) (st : DetSt)
    (hv : Valid st.sd st.checks) (c : QueryCache HashSpec) (q : Query)
    (hd : hMsgFrameM q = none) (hm : memo st q = none) (hq : c q = none)
    (D : BitVec 256 → OracleComp World (DetOut α))
    (ih : ∀ y, Paid w raw (st.record (wordsOf w.sr raw) q y).checks (c.cacheQuery q y) (D y)) :
    Paid w raw st.checks c
      ((liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= D) := by
  have hr : (HashSpec.randomOracle q).run c = ($ᵗ BitVec 256) >>= fun y => pure (y, c.cacheQuery q y) := by
    rw [randomOracle.run_eq,hq]
  unfold Paid at ih ⊢
  simp only [sh_bind,sh_hash,hr,expectedValue_bind,expectedValue_pure]
  refine settle (ne_top_of_le_ne_top J4.nS_ne_top (baseGuessR1_le_nS w st.checks st.sd q))
    (additive_step w raw st hv q hd hm) ?_
  have hsp (y) : spent (st.record (wordsOf w.sr raw) q y).checks = cE + spent st.checks := by
    rw [record_fresh st _ hd hm]; rfl
  have hgs (y) : guessSumR1 w (st.record (wordsOf w.sr raw) q y).checks =
      priceR1 w st q + guessSumR1 w st.checks := by
    rw [record_fresh st _ hd hm, guessSumR1]; rfl
  simp only [hsp,hgs] at ih
  have h := expectedValue_mono ($ᵗ BitVec 256) ih
  simp only [expectedValue_add,ev_fix] at h
  exact h

end
end ShrincsGolfCandidate.J8.Shared

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

open PkJ.RunBill (sh sh_bind sh_hash sh_coin sh_pure ev_fix ev_avg Inv find_inv)
open Bgs4.Ext2899.R97 (ind probEvent_eq_ev_ind)

theorem inv_fresh {W : CWords} {st : DetSt} {c : QueryCache HashSpec}
    (hi : Inv W st c) {q : Query} (hd : hMsgFrameM q = none) (hm : memo st q = none) :
    c q = none ∧ ∀ y, Inv W (st.record W q y) (c.cacheQuery q y) := by
  constructor
  · by_contra hn
    rcases hi.seen q (Option.isSome_iff_ne_none.mpr hn) with h | h
    · rw [hd] at h; cases h
    · exact memo_none hm h
  · intro y
    rw [record_fresh st W hd hm]
    refine ⟨hi.alive,fun t ht => ?_,List.nodup_cons.mpr ⟨?_,hi.nodup⟩⟩
    · by_cases e : t = q
      · exact .inr ⟨_,List.mem_cons_self,e.symm⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ e] at ht
        exact (hi.seen t ht).imp_right fun ⟨a,ha,ea⟩ => ⟨a,List.mem_cons_of_mem _ ha,ea⟩
    · intro h
      obtain ⟨a,ha,e⟩ := List.mem_map.mp h
      exact memo_none hm ⟨a,ha,e⟩

theorem inv_sign (w : Plant) (raw : CtrTab) {st : DetSt} {c : QueryCache HashSpec}
    (hi : Inv (wordsOf w.sr raw) st c) (m : Message) (o : Option (MRVal × GoodDigest))
    (ha : ∀ y, o = some y → AliveAt (wordsOf w.sr raw) y.2.pos) :
    Inv (wordsOf w.sr raw) (signDone w raw st m o).2 c := by
  rcases o with _ | ⟨r,g⟩
  · exact hi
  · refine ⟨fun x hx => ?_,by rw [PkJ.signDone_checks]; exact hi.seen,
      by rw [PkJ.signDone_checks]; exact hi.nodup⟩
    rcases (PkJ.addSig_mem st (m,r,g) x).mp hx with rfl | hx
    · exact ha _ rfl
    · exact hi.alive x hx

private theorem average {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x + a ≤ b + g x) :
    expectedValue mx f + a ≤ b + expectedValue mx g :=
  (ev_avg (p := fun _ => b) mx h).trans (add_le_add (ev_fix mx b).le le_rfl)

theorem run_paid (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ n s st c, Inv (wordsOf w.sr raw) st c → Valid st.sd st.checks →
      Paid w raw st.checks c (detRun w pm raw p n s st) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro n s st c hi hv
    exact stop w raw st hv c _
  | query_bind q k ih =>
    intro n s st c hi hv
    rcases q with (a | q) | m
    · rw [PkJ.detRun_coin]
      rw [Paid,sh_bind,sh_bind,sh_coin a,sh_coin a]
      exact average _ fun y _ => ih y n s st c hi hv
    · cases n with
      | zero => rw [PkJ.detRun_hash_zero]; exact stop w raw st hv c _
      | succ n =>
        rw [PkJ.detRun_hash, detCall]
        cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
        | some a => simp only [pure_bind]; exact ih a n s st c hi hv
        | none =>
          simp only [bind_assoc,pure_bind]
          let W := wordsOf w.sr raw
          by_cases hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
          · simp only [Paid,sh_bind,sh_hash]
            refine average _ fun y hy => ?_
            have hi' := hi.ro hq hy
            have he : (st.record W q y.1).sigs = st.sigs ∧ (st.record W q y.1).checks = st.checks := by
              unfold DetSt.record
              cases hd : hMsgFrameM q with
              | none => dsimp only; rw [if_pos (hq.resolve_left (by simp [hd]))]; exact ⟨rfl,rfl⟩
              | some p => obtain ⟨r,m⟩ := p; exact ⟨rfl,rfl⟩
            have ih' := ih y.1 n s (st.record W q y.1) y.2
              ⟨by rw [he.1]; exact hi'.alive,by rw [he.2]; exact hi'.seen,by rw [he.2]; exact hi'.nodup⟩
              (hv.record _ q _)
            rw [he.2] at ih'
            exact ih'
          · have hd : hMsgFrameM q = none := by
              by_contra hn; exact hq (.inl (Option.isSome_iff_ne_none.mpr hn))
            have hm : memo st q = none := by
              cases e : memo st q with
              | none => rfl
              | some z =>
                obtain ⟨a,ha,eq,-⟩ := memo_some e
                exact (hq (.inr ⟨a,ha,eq⟩)).elim
            obtain ⟨hc,hi'⟩ := inv_fresh hi hd hm
            exact fresh w raw st hv c q hd hm hc _ fun y =>
              ih y n s _ _ (hi' y) (hv.record W q y)
    · by_cases hz : n = 0 ∨ s = 0
      · rw [PkJ.detRun_sign_stop _ _ _ _ _ _ _ _ hz]; exact stop w raw st hv c _
      push Not at hz
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.1
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.2
      rw [PkJ.detRun_sign,detSign]
      simp only [bind_assoc,pure_bind,Paid,sh_bind]
      unfold sh
      refine average _ fun x hx => ?_
      obtain ⟨hi',ha⟩ := find_inv (l3CarryOf w.sr) (rOfAnsM (pm m)) m M_FTS 0 c hi x hx
      have ih' := ih (signDone w raw st m x.1).1 n s _ x.2
        (inv_sign w raw hi' m x.1 ha) (hv.sign w raw m x.1)
      rw [PkJ.signDone_checks] at ih'
      exact ih'

theorem additive_mean (adv : Adversary Sizes69) (Q : ℕ) :
    expectedValue (detExp Q adv) (fun x => result x.1 x.2.1 x.2.2.checks) ≤
      expectedValue (detExp Q adv) (fun x => spent x.2.2.checks) := by
  unfold detExp
  simp only [expectedValue_bind,expectedValue_pure]
  refine expectedValue_mono _ fun w => expectedValue_mono _ fun pm =>
    expectedValue_mono _ fun raw => ?_
  have h := run_paid w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[],[],[]⟩ ∅
    ⟨fun _ h => (List.not_mem_nil h).elim,fun _ h => by simp at h,List.nodup_nil⟩ (valid_nil _)
  simp only [Paid,weight_nil,spent,List.map_nil,List.sum_nil,guessSumR1,add_zero] at h
  rw [add_comm 1] at h
  unfold detGame
  simp only [simulateQ_map,StateT.run'_eq,StateT.run_map,expectedValue_map]
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top h

theorem spent_half_le (xs : List Check) :
    spent xs + (xs.map fun ch => J4.halfBadCharge ch.1).sum ≤
      (xs.map fun ch => cE + cE * surcharge ch.1).sum := by
  induction xs with
  | nil => simp [spent]
  | cons c xs ih =>
    simp only [spent,List.map_cons,List.sum_cons]
    rw [add_add_add_comm]
    exact add_le_add (add_le_add le_rfl (J4.halfBadCharge_le_surcharge c.1)) ih

theorem strikes_le (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ RootHit x.1 x.2.2.checks) ∨
      Red.SynHit x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x =>
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) := by
  have h0 : Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ RootHit x.1 x.2.2.checks) ∨
      Red.SynHit x.1 x.2.2.checks | detExp Q adv] ≤
      Pr[fun x => billed x.1 x.2.1 x.2.2.checks | detExp Q adv] +
      Pr[fun x => guessChecks x.1 x.2.2.checks | detExp Q adv] :=
    (probEvent_mono fun x _ h => (extracted x.1 x.2.1 x.2.2).mp h).trans (probEvent_or_le _ _ _)
  refine h0.trans ((add_le_add le_rfl (guessChecks_le_split_R1 adv Q)).trans ?_)
  rw [probEvent_eq_ev_ind,← add_assoc,← expectedValue_add]
  refine (add_le_add (additive_mean adv Q) le_rfl).trans ?_
  rw [← expectedValue_add]
  exact expectedValue_mono _ fun x => spent_half_le x.2.2.checks

end
end ShrincsGolfCandidate.J8.Shared

end

/-! # `BillDet.lean`, part 10 (`RedBillDet10.lean`) -/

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

/-- G3. **Projection to the digest game**: covered digests, and the sum of the charges. -/
theorem det_bill (adv : Adversary Sizes69) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
      (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest), FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun x => HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
          expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) ≤
        expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 366) :=
  PkJ.det_bill adv Q hQ

/-- Difference between the full strike probability and the additive bill. -/
noncomputable def strikeExcess (adv : Adversary Sizes69) (Q : Nat) : ℝ≥0∞ :=
  Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ SynHit x.1 x.2.2.checks | detExp Q adv] -
    expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum)

theorem strikeExcess_le (adv : Adversary Sizes69) (Q : Nat) :
    strikeExcess adv Q ≤ Pr[fun x => ¬ Struck x.1 x.2.1 x.2.2 ∧
      (J8.RootHit x.1 x.2.2.checks ∨ SynHit x.1 x.2.2.checks) | detExp Q adv] := by
  apply tsub_le_iff_right.mpr
  refine (probEvent_mono fun x _ h => ?_).trans
    ((probEvent_or_le _ _ _).trans (add_le_add le_rfl (struck_le adv Q)))
  by_cases hs : Struck x.1 x.2.1 x.2.2
  · exact .inr hs
  · exact .inl ⟨hs, h.imp_left fun hr => hr.resolve_left hs⟩

/-- Unconditional reduction with the excess left visible. -/
theorem reduction69_with_hits (adv : Adversary Sizes69) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
      (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest), FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ LOSS + BIAS * strikeExcess adv Q := by
  obtain ⟨Env, σ, fails, P, A, hF, hP, h⟩ := det_bill adv Q hQ
  refine ⟨Env, σ, fails, P, A, hF, hP, (real_le_det adv Q).trans ?_⟩
  have h1 : Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨
      SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      strikeExcess adv Q + (expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 366)) := by
    refine (probEvent_or_le _ _ _).trans (le_trans ?_ (add_le_add le_rfl h))
    rw [add_comm (Pr[fun x => HWin x.1 x.2.1 x.2.2 | detExp Q adv]), ← add_assoc]
    exact add_le_add le_tsub_add le_rfl
  refine (add_le_add (mul_le_mul' le_rfl (add_le_add h1 le_rfl)) le_rfl).trans ?_
  rw [add_assoc (strikeExcess adv Q), mul_add, add_assoc, add_comm (BIAS * strikeExcess adv Q)]
  refine add_le_add ?_ le_rfl
  rw [add_assoc, mul_add, add_assoc]
  exact add_le_add le_rfl loss_le

/-- All recorded output tests, including synthesized and root hits, fit the additive bill. -/
theorem strikeExcess_zero (adv : Adversary Sizes69) (Q : Nat) : strikeExcess adv Q = 0 :=
  tsub_eq_zero_of_le (J8.Shared.strikes_le adv Q)

/-- The additive reduction for the shared-merge scheme. -/
theorem reduction69 (adv : Adversary Sizes69) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
      (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest), FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ LOSS := by
  simpa only [strikeExcess_zero, mul_zero, add_zero] using reduction69_with_hits adv Q hQ

/-- Ideal security given the window bound. -/
theorem ideal_secure66 (hW : KeyW.Security.WinBill94) : IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_KEYGEN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q ≤ 2 ^ 127
  · obtain ⟨Env, σ, fails, P, A, hF, hP, hle⟩ := reduction69 adv Q h2
    exact hle.trans (bill_wide hW σ fails P A hF hP (Nat.le_of_not_lt h1) h2)
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h2).le

end ShrincsGolfCandidate.S2769.Red
