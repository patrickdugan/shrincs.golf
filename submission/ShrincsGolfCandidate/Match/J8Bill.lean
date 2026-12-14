import ShrincsGolfCandidate.Match.SmEvents
import ShrincsGolfCandidate.Match.J7Bill

section
namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open PkJ (FibTab FSpec record_hMsg)
open S2795.Security.Proj (Tape)
open SpikeJ (play J pr_split)
open SpikeJ.Real (memo)
open J3 (lazyTree callStep playerY checkFlag CState)
open J4 (nS_ne_top)
open scoped ENNReal

open Shared (billed weight weight_le weight_nil valid_nil flagged_step)

/-- Every lazy run of `playerY` for `billed` + `priceR1` satisfies `GoodW PkE.nS h`
with weight `weight w raw st.checks`. -/
theorem playerY_goodW_R1 (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    (P : Prm Salt GoodDigest) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    {α : Type} (p : OracleComp FSpec α) :
    ∀ i (st : DetSt) l s, Shared.Valid st.sd st.checks →
      GoodW PkE.nS h (weight w raw st.checks)
        (lazyTree P flagH
          (playerY w raw fib tp (checkFlag w raw (billed w raw)) (priceR1 w) p i st)
          l s) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i st l s hv
    exact weight_le w raw st.checks
  | query_bind q k ih =>
    intro i st l s hv
    rcases q with (a | q) | m
    · exact ih _ (i + 1) st l s hv
    · change GoodW PkE.nS h (weight w raw st.checks)
        (lazyTree P flagH
          (J3.hashY w raw fib (checkFlag w raw (billed w raw)) (priceR1 w) st q
            (fun y => playerY w raw fib tp _ _ (k y) i)) l s)
      unfold J3.hashY
      cases hd : hMsgFrameM q with
      | some rm =>
        obtain ⟨r, m⟩ := rm
        simp only [lazyTree, J3.tree]
        refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
          fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun res => ?_⟩
        · have hE_eq : expectedValue (hqStep P (ofR r) m s)
              (fun res => if flagH s res.2 then (0 : ℝ≥0∞) else weight w raw st.checks) =
              (expectedValue (hqStep P (ofR r) m s) fun res => if flagH s res.2 then (0 : ℝ≥0∞) else 1) *
              weight w raw st.checks := by
            rw [← expectedValue_mul_const]
            congr 1; funext res; cases flagH s res.2 <;> simp
          have hM_le : weight w raw st.checks ≤
              expectedValue (hqStep P (ofR r) m s)
                (fun res => if flagH s res.2 then (0 : ℝ≥0∞) else weight w raw st.checks) +
              (PkE.nS + h) * weight w raw st.checks := by
            rw [hE_eq, ← add_mul]
            calc weight w raw st.checks = 1 * weight w raw st.checks := (one_mul _).symm
              _ = ((expectedValue (hqStep P (ofR r) m s) fun res => if flagH s res.2 then (0 : ℝ≥0∞) else 1) +
                    Pr[fun res => flagH s res.2 = true | hqStep P (ofR r) m s]) * weight w raw st.checks := by
                  rw [pr_split]
              _ ≤ _ := mul_le_mul' (add_le_add le_rfl (hhq (ofR r) m s)) le_rfl
          exact step_scaled (weight_le w raw st.checks) hsv hh bot_le (by rw [zero_add]) hM_le
        · have hrec : (st.record (wordsOf w.sr raw) q (fib ((r, m), res.1))).checks = st.checks := by
            rw [record_hMsg _ st hd]
          rw [← hrec]
          exact ih _ i _ l res.2 (hv.record _ q _)
      | none =>
        cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
        | some a =>
          simp only [lazyTree, J3.tree]
          refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
            fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun s' => ih a i st l s' hv⟩
          simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
          exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
        | none =>
          cases hm : memo st q with
          | some y =>
            simp only [lazyTree, J3.tree]
            refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
              fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun s' => ih y i st l s' hv⟩
            simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
            exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
          | none =>
            simp only [lazyTree, J3.tree]
            refine ⟨weight_le w raw st.checks, baseGuessR1_le_nS w st.checks st.sd q,
              fun res => weight w raw (st.record (wordsOf w.sr raw) q res.1).checks,
              fun res => weight_le w raw _, fun sv hsv => ?_, fun res => ih res.1 i _ l res.2 (hv.record _ q res.1)⟩
            have hcall : expectedValue (callStep P s ($ᵗ BitVec 256))
                (fun res => if checkFlag w raw (billed w raw) st q res.1 then (0 : ℝ≥0∞)
                  else weight w raw (st.record (wordsOf w.sr raw) q res.1).checks) =
                expectedValue ($ᵗ BitVec 256)
                (fun y => if checkFlag w raw (billed w raw) st q y then (0 : ℝ≥0∞)
                  else weight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
              simp only [callStep, expectedValue_bind, expectedValue_pure, ev_const]
            rw [hcall]
            exact flagged_step w raw hh hc st hv q hd hm sv hsv
    · cases l with
      | zero =>
        simp only [lazyTree]
        exact weight_le w raw st.checks
      | succ l =>
        simp only [lazyTree]
        refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
          fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun res => ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
          exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
        · rw [← Shared.weight_sign w raw st m (res.1.map fun y => (toR y.1, y.2))]
          exact ih _ i _ l res.2 (hv.sign w raw m _)

theorem pricedPlayerR1_goodW (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    (P : Prm Salt GoodDigest) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    (adv : Adversary Sizes69) (l : ℕ) (s : CState) :
    GoodW PkE.nS h 1 (lazyTree P flagH
      (pricedPlayerR1 billed adv w raw fib tp) l s) := by
  have hg := playerY_goodW_R1 w raw fib tp P flagH hh hc hhq (PkJ.prog adv w)
    0 ⟨[], [], []⟩ l s (valid_nil _)
  rw [weight_nil] at hg
  exact hg

/-- Lazy survival with all output hits in the hazard and the R1 guess price. -/
theorem lazy_J_le_R1 (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    (P : Prm Salt GoodDigest) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    (adv : Adversary Sizes69) (l n : ℕ) (s : CState) :
    expectedValue (play (lazyTree P flagH
      (pricedPlayerR1 billed adv w raw fib tp) l s) n) J ≤
      PkE.nS * (n : ℝ≥0∞) + (1 - (1 - h) ^ n) := by
  exact lemmaSW_one PkE.nS h nS_ne_top _
    (pricedPlayerR1_goodW w raw fib tp P flagH hh hc hhq adv l s) n

end ShrincsGolfCandidate.J8

end

/-!
# Shared merge survival bill

The R1 projection charges guesses once per hidden set. The fixed-plant
weight prices all outputs, doubled leaves, root stages and syntheses.
The older fixed-price core remains available for single-answer clients.
-/

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr)
open PkJ (PEnv dK decPrm penv)
open S2795.Budgets (extend tableDraw tableSampler)
open S2769.Security (cE covL ofQ)
open J3 (Bound CheckEvent Draws tapes mean outputHazard exists_player_domain tape_lengths
  eager_lazy player_eq_empty hq_hazard EarlyException tagFlag CState)
open J4 (baseGuess halfBadCharge halfBad_surcharge_le_penv halfCost_mean_le_explicit
  pricedPlayer projection_Y blind_average_Y blind_bill_Y mean_add_const
  outputHazard_lt_one nS_le_cE nS_ne_top nS_le_repFloor repFloor repFloor_le_cE
  survivalHazard one_sub_pow_le_mul)
open J7 (earlyStrongCap earlyMean_le_cap mean_tape_eq_noAdv)
open scoped ENNReal

/-! ### 1. The J8 survival hazard `max cE Ycov - nS` -/

/-- Per-query survival hazard in J8: absorbs `cE - nS`, all of `Ycov - cE`, AND doubled-leaf
repeats (`RepHit`), leaving only the guess floor `PkE.nS = 1 / 2^128` in the linear part. -/
noncomputable def hazardJ8 : Bound := fun w raw b e => outputHazard w raw b e - PkE.nS

theorem nS_add_hazardJ8 (w : Plant) (raw : CtrTab) (b e : List GoodDigest) :
    PkE.nS + hazardJ8 w raw b e = outputHazard w raw b e :=
  add_tsub_cancel_of_le (nS_le_cE.trans (le_max_left _ _))

theorem hazardJ8_le_outputHazard (w : Plant) (raw : CtrTab) (b e : List GoodDigest) :
    hazardJ8 w raw b e ≤ outputHazard w raw b e :=
  tsub_le_self

theorem hazardJ8_lt_one (w : Plant) (raw : CtrTab) (b e : List GoodDigest) :
    hazardJ8 w raw b e < 1 :=
  lt_of_le_of_lt tsub_le_self (outputHazard_lt_one w raw b e)

theorem hazardJ8_ne_top (w : Plant) (raw : CtrTab) (b e : List GoodDigest) :
    hazardJ8 w raw b e ≠ ⊤ :=
  ne_top_of_lt ((hazardJ8_lt_one w raw b e).trans ENNReal.one_lt_top)

/-! ### 2. Core J8 priced survival projection and headline bill -/

/-- Core J8 projection: bounds `E[1[(outputChecks ∨ RepHit) ∨ HWin] + Σ baseGuess]` by
the J8 survival mean `mean_cap(nS * Q + (1 - (1 - hazardJ8)^Q))` plus the early-exception
probability on `e.A adv`. -/
theorem priced_survival_core_j8 (adv : Adversary Sizes69) (Q cap : ℕ) :
    ∃ D : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) ∧
      expectedValue (detExp Q adv) (fun x =>
          ind (outOrRepOrPkChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
            (x.2.2.checks.map fun ch => baseGuess x.1 ch.2.2.1).sum) ≤
        (mean adv cap fun w raw z =>
          PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - hazardJ8 w raw z.base z.early) ^ Q)) +
        expectedValue (penv D adv) (fun e =>
          expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
            expectedValue (sampleList e.P.dist cap) (fun er =>
              Pr[fun s => EarlyException covL b er s.core |
                run e.P (e.A adv) Q ShrincsGolf.LIFETIME (initSt b er)]))) := by
  classical
  obtain ⟨D, hD, valid⟩ := exists_player_domain adv Q
  refine ⟨D, hD, (projection_Y outOrRepOrPkChecks outOrRepOrPkChecks_nil baseGuess adv Q D hD).trans ?_⟩
  rw [blind_average_Y outOrRepOrPkChecks baseGuess adv Q cap D]
  have hEarlyMean :
      expectedValue (penv D adv) (fun e =>
        expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
          expectedValue (sampleList e.P.dist cap) (fun er =>
            Pr[fun s => EarlyException covL b er s.core |
              run e.P (e.A adv) Q ShrincsGolf.LIFETIME (initSt b er)]))) =
      mean adv cap (fun w raw z => expectedValue (tableDraw D) fun t =>
        Pr[fun s => EarlyException covL z.base z.early s.core |
          run (decPrm (dK w raw))
            (J3.toAdv (extend D ∅ t) (pricedPlayer outOrRepOrPkChecks baseGuess adv w raw z.fib z.tp))
            Q ShrincsGolf.LIFETIME (initSt z.base z.early)]) := by
    unfold penv mean
    simp only [expectedValue_bind, expectedValue_pure, PEnv.P, PkJ.PEnv.A]
    congr 1; funext w; congr 1; funext raw
    rw [ev_swap (tapes adv w raw cap) (tableDraw D)]
    congr 1; funext t
    unfold tapes
    simp only [expectedValue_bind, expectedValue_pure]
    congr 1; funext fib; congr 1; funext tp
    rw [player_eq_empty w raw fib tp (J3.checkFlag w raw (outOrRepOrPkChecks w raw))
      (fun _ q => baseGuess w q) (extend D ∅ t) (PkJ.prog adv w)]
  rw [hEarlyMean]
  unfold mean
  rw [← expectedValue_add]
  apply expectedValue_mono; intro w
  rw [← expectedValue_add]
  apply expectedValue_mono; intro raw
  rw [← expectedValue_add]
  apply expectedValue_mono_of_support; intro z hz
  let A := pricedPlayer outOrRepOrPkChecks baseGuess adv w raw z.fib z.tp
  let P := decPrm (dK w raw)
  let f : CState → CState → Bool := tagFlag covL (z.base ++ z.early)
  let s : CState := initSt z.base z.early
  let h0 := hazardJ8 w raw z.base z.early
  have cmp (t : D → BitVec 256) := blind_bill_Y (dK w raw) A (extend D ∅ t) Q ShrincsGolf.LIFETIME
    z.base z.early (tape_lengths hz).1.ge
  refine (expectedValue_mono (tableDraw D) cmp).trans ?_
  rw [expectedValue_add]
  apply add_le_add_left
  let := tableSampler D
  obtain ⟨hf, hi⟩ := valid w raw z.fib z.tp (J3.checkFlag w raw (outOrRepOrPkChecks w raw))
    (fun _ q => baseGuess w q)
  change expectedValue ($ᵗ (D → BitVec 256)) (fun t => expectedValue (SpikeJ.play
    (J3.eagerTree P f (extend D ∅ t) A ShrincsGolf.LIFETIME s) Q) SpikeJ.J) ≤
    PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - h0) ^ Q)
  rw [eager_lazy P f D (extend D ∅) (SpikeJ.Real.extend_in D) (fun u v q hq => by simp [extend, hq])
    A ∅ hf hi]
  exact lazy_J_le_rep w raw z.fib z.tp P f (hazardJ8_ne_top w raw z.base z.early)
    (by rw [nS_add_hazardJ8]; exact le_max_left _ _)
    (fun r m st => (hq_hazard P covL (z.base ++ z.early) r m st).trans
      (by change _ ≤ PkE.nS + hazardJ8 w raw z.base z.early; rw [nS_add_hazardJ8]; exact le_max_right _ _))
    adv ShrincsGolf.LIFETIME Q s

theorem priced_survival_core_j8_R1 (adv : Adversary Sizes69) (Q cap : ℕ) :
    ∃ D : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) ∧
      expectedValue (detExp Q adv) (fun x =>
          ind (Shared.billed x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
            guessSumR1 x.1 x.2.2.checks) ≤
        (mean adv cap fun w raw z =>
          PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - hazardJ8 w raw z.base z.early) ^ Q)) +
        expectedValue (penv D adv) (fun e =>
          expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
            expectedValue (sampleList e.P.dist cap) (fun er =>
              Pr[fun s => EarlyException covL b er s.core |
                run e.P (e.A adv) Q ShrincsGolf.LIFETIME (initSt b er)]))) := by
  classical
  obtain ⟨D, hD, valid⟩ := exists_player_domain adv Q
  refine ⟨D, hD, (projection_Y_R1 Shared.billed Shared.billed_nil adv Q D hD).trans ?_⟩
  rw [blind_average_Y_R1 Shared.billed adv Q cap D]
  have hEarlyMean :
      expectedValue (penv D adv) (fun e =>
        expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
          expectedValue (sampleList e.P.dist cap) (fun er =>
            Pr[fun s => EarlyException covL b er s.core |
              run e.P (e.A adv) Q ShrincsGolf.LIFETIME (initSt b er)]))) =
      mean adv cap (fun w raw z => expectedValue (tableDraw D) fun t =>
        Pr[fun s => EarlyException covL z.base z.early s.core |
          run (decPrm (dK w raw))
            (J3.toAdv (extend D ∅ t) (pricedPlayerR1 Shared.billed adv w raw z.fib z.tp))
            Q ShrincsGolf.LIFETIME (initSt z.base z.early)]) := by
    unfold penv mean
    simp only [expectedValue_bind, expectedValue_pure, PEnv.P, PkJ.PEnv.A]
    congr 1; funext w; congr 1; funext raw
    rw [ev_swap (tapes adv w raw cap) (tableDraw D)]
    congr 1; funext t
    unfold tapes
    simp only [expectedValue_bind, expectedValue_pure]
    congr 1; funext fib; congr 1; funext tp
    rw [player_eq_empty w raw fib tp (J3.checkFlag w raw (Shared.billed w raw))
      (priceR1 w) (extend D ∅ t) (PkJ.prog adv w)]
  rw [hEarlyMean]
  unfold mean
  rw [← expectedValue_add]
  apply expectedValue_mono; intro w
  rw [← expectedValue_add]
  apply expectedValue_mono; intro raw
  rw [← expectedValue_add]
  apply expectedValue_mono_of_support; intro z hz
  let A := pricedPlayerR1 Shared.billed adv w raw z.fib z.tp
  let P := decPrm (dK w raw)
  let f : CState → CState → Bool := tagFlag covL (z.base ++ z.early)
  let s : CState := initSt z.base z.early
  let h0 := hazardJ8 w raw z.base z.early
  have cmp (t : D → BitVec 256) := blind_bill_Y (dK w raw) A (extend D ∅ t) Q ShrincsGolf.LIFETIME
    z.base z.early (tape_lengths hz).1.ge
  refine (expectedValue_mono (tableDraw D) cmp).trans ?_
  rw [expectedValue_add]
  apply add_le_add_left
  let := tableSampler D
  obtain ⟨hf, hi⟩ := valid w raw z.fib z.tp (J3.checkFlag w raw (Shared.billed w raw))
    (priceR1 w)
  change expectedValue ($ᵗ (D → BitVec 256)) (fun t => expectedValue (SpikeJ.play
    (J3.eagerTree P f (extend D ∅ t) A ShrincsGolf.LIFETIME s) Q) SpikeJ.J) ≤
    PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - h0) ^ Q)
  rw [eager_lazy P f D (extend D ∅) (SpikeJ.Real.extend_in D) (fun u v q hq => by simp [extend, hq])
    A ∅ hf hi]
  exact lazy_J_le_R1 w raw z.fib z.tp P f (hazardJ8_ne_top w raw z.base z.early)
    (by rw [nS_add_hazardJ8]; exact le_max_left _ _)
    (fun r m st => (hq_hazard P covL (z.base ++ z.early) r m st).trans
      (by change _ ≤ PkE.nS + hazardJ8 w raw z.base z.early; rw [nS_add_hazardJ8]; exact le_max_right _ _))
    adv ShrincsGolf.LIFETIME Q s

/-- **Headline J8 survival bill**: for every `adv`, `Q ≤ 2 ^ 127`, and arbitrary early cap `cap : ℕ`,
moves the doubled-leaf repeat event completely into the per-query survival hazard `hazardJ8`,
dropping the linear floor to `PkE.nS = 1 / 2^128` with NO `Q * mRep` term and the exact same
early and `HalfBad` residual terms as J7. -/
theorem real_survival_bill_j8_cap (adv : Adversary Sizes69) (Q cap : ℕ) (hQ : Q ≤ 2 ^ 127) :
    Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      (mean adv cap fun w raw z =>
        PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - hazardJ8 w raw z.base z.early) ^ Q)) +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap cap Q + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
        ofQ (1 / 2 ^ 366)) := by
  classical
  obtain ⟨D, hD, hcore⟩ := priced_survival_core_j8_R1 adv Q cap
  have hsplit : Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x =>
        ind (Shared.billed x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
          guessSumR1 x.1 x.2.2.checks) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    have h0 : Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        Pr[fun x => Shared.billed x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
        Pr[fun x => guessChecks x.1 x.2.2.checks | detExp Q adv] := by
      refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_or_le _ _ _)
      rcases hx with hs | hh
      · exact ((Shared.extracted _ _ _).mp hs).imp_left Or.inl
      · exact .inl (.inr hh)
    refine h0.trans ((add_le_add le_rfl (guessChecks_le_split_R1 adv Q)).trans (le_of_eq ?_))
    rw [probEvent_eq_ev_ind, ← add_assoc, ← expectedValue_add]
  exact hsplit.trans (add_le_add
    (hcore.trans (add_le_add le_rfl (earlyMean_le_cap adv Q cap hQ D (fun e => e.A adv))))
    ((halfBad_surcharge_le_penv hQ hD).trans (add_le_add (halfCost_mean_le_explicit adv Q D) le_rfl)))

/-- Adversary-free tape expectation identity for the J8 survival mean. -/
theorem mean_survival_j8_eq_tape (adv : Adversary Sizes69) (Q cap : ℕ) :
    (mean adv cap fun w raw z =>
        PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - hazardJ8 w raw z.base z.early) ^ Q)) =
      expectedValue ($ᵗ Plant) fun w =>
        expectedValue ($ᵗ CtrTab) fun raw =>
          expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + cap)) fun t =>
            PkE.nS * (Q : ℝ≥0∞) +
              (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - PkE.nS)) ^ Q) :=
  mean_tape_eq_noAdv adv cap fun w raw t =>
    PkE.nS * (Q : ℝ≥0∞) +
      (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - PkE.nS)) ^ Q)

/-! ### 3. Pointwise dominance over J7 and the additive bill -/

/-- Lowering the linear floor `a ≤ b ≤ m` always improves (decreases) `x * Q + (1 - (1 - (m - x))^Q)`. -/
theorem survival_floor_mono {a b m : ℝ≥0∞} (hab : a ≤ b) (hbm : b ≤ m) (Q : ℕ) :
    a * (Q : ℝ≥0∞) + (1 - (1 - (m - a)) ^ Q) ≤ b * (Q : ℝ≥0∞) + (1 - (1 - (m - b)) ^ Q) := by
  set x := m - b
  set d := b - a
  have hba : a + d = b := add_tsub_cancel_of_le hab
  have hma : m - a = x + d := by
    have h1 : m - b + (b - a) = m - a := by
      rcases eq_or_ne m ⊤ with rfl | hm
      · rcases eq_or_ne b ⊤ with rfl | hb
        · simp
        · rw [ENNReal.top_sub (ne_top_of_le_ne_top hb hab), ENNReal.top_sub hb, top_add]
      · have hb : b ≠ ⊤ := ne_top_of_le_ne_top hm hbm
        have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
        refine ENNReal.eq_sub_of_add_eq ha ?_
        rw [add_assoc, tsub_add_cancel_of_le hab, tsub_add_cancel_of_le hbm]
    exact h1.symm
  have hstep : 1 - x ≤ (1 - (x + d)) + d := by
    refine tsub_le_iff_right.2 ?_
    rw [add_assoc, add_comm d x]
    exact le_tsub_add
  have hpow : ∀ n : ℕ, (1 - x) ^ n ≤ (1 - (x + d)) ^ n + (n : ℝ≥0∞) * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp1 : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
      calc (1 - x) ^ (n + 1)
          = (1 - x) ^ n * (1 - x) := pow_succ _ _
        _ ≤ (1 - x) ^ n * ((1 - (x + d)) + d) := mul_le_mul' le_rfl hstep
        _ = (1 - x) ^ n * (1 - (x + d)) + (1 - x) ^ n * d := mul_add _ _ _
        _ ≤ ((1 - (x + d)) ^ n + (n : ℝ≥0∞) * d) * (1 - (x + d)) + 1 * d :=
            add_le_add (mul_le_mul' ih le_rfl) (mul_le_mul' hp1 le_rfl)
        _ = (1 - (x + d)) ^ (n + 1) + (n : ℝ≥0∞) * d * (1 - (x + d)) + d := by
            rw [add_mul, ← pow_succ, one_mul]
        _ ≤ (1 - (x + d)) ^ (n + 1) + (n : ℝ≥0∞) * d * 1 + d :=
            add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl tsub_le_self)) le_rfl
        _ = (1 - (x + d)) ^ (n + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * d := by
            rw [mul_one]; push_cast; ring
  have hfin : (1 - x) ^ Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ (by simp) tsub_le_self)
  have h1a : (1 - (x + d)) ^ Q ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
  have h1b : (1 - x) ^ Q ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
  rw [hma]
  refine ENNReal.le_of_add_le_add_right hfin ?_
  calc a * (Q : ℝ≥0∞) + (1 - (1 - (x + d)) ^ Q) + (1 - x) ^ Q
      ≤ a * (Q : ℝ≥0∞) + (1 - (1 - (x + d)) ^ Q) + ((1 - (x + d)) ^ Q + (Q : ℝ≥0∞) * d) :=
        add_le_add le_rfl (hpow Q)
    _ = a * (Q : ℝ≥0∞) + ((1 - (1 - (x + d)) ^ Q) + (1 - (x + d)) ^ Q) + (Q : ℝ≥0∞) * d := by ring
    _ = a * (Q : ℝ≥0∞) + 1 + (Q : ℝ≥0∞) * d := by rw [tsub_add_cancel_of_le h1a]
    _ = (a + d) * (Q : ℝ≥0∞) + 1 := by ring
    _ = b * (Q : ℝ≥0∞) + ((1 - (1 - x) ^ Q) + (1 - x) ^ Q) := by
        rw [hba, tsub_add_cancel_of_le h1b]
    _ = b * (Q : ℝ≥0∞) + (1 - (1 - x) ^ Q) + (1 - x) ^ Q := by ring

/-- Pointwise comparison against J7 on every tape and every `Q`: J8 is always `≤` J7. -/
theorem j8_term_le_j7 (Y : ℝ≥0∞) (Q : ℕ) :
    PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - PkE.nS)) ^ Q) ≤
      fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - repFloor)) ^ Q) + (Q : ℝ≥0∞) * mRep := by
  have h := survival_floor_mono nS_le_repFloor (repFloor_le_cE.trans (le_max_left cE Y)) Q
  refine h.trans (le_of_eq ?_)
  unfold repFloor; ring

/-- Pointwise comparison against the additive bill on every tape and every `Q`. -/
theorem j8_term_le_additive (Y : ℝ≥0∞) (Q : ℕ) :
    PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - PkE.nS)) ^ Q) ≤ (Q : ℝ≥0∞) * max cE Y := by
  calc PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - PkE.nS)) ^ Q)
      ≤ PkE.nS * (Q : ℝ≥0∞) + (Q : ℝ≥0∞) * (max cE Y - PkE.nS) :=
        add_le_add le_rfl (one_sub_pow_le_mul _ Q)
    _ = (Q : ℝ≥0∞) * (PkE.nS + (max cE Y - PkE.nS)) := by ring
    _ = (Q : ℝ≥0∞) * max cE Y := by rw [add_tsub_cancel_of_le (nS_le_cE.trans (le_max_left _ _))]

/-- The entire RHS of `real_survival_bill_j8_cap` is `≤` the entire RHS of `J7.real_survival_bill_cap`. -/
theorem j8_rhs_le_j7_rhs (adv : Adversary Sizes69) (Q cap : ℕ) :
    (mean adv cap fun w raw z =>
        PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - hazardJ8 w raw z.base z.early) ^ Q)) +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap cap Q + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
        ofQ (1 / 2 ^ 366)) ≤
    (mean adv cap fun w raw z =>
        fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * mRep +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap cap Q + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
        ofQ (1 / 2 ^ 366)) := by
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← mean_add_const]
  unfold mean
  refine expectedValue_mono _ fun w => expectedValue_mono _ fun raw => expectedValue_mono _ fun z => ?_
  exact j8_term_le_j7 (Ycov (decPrm (dK w raw)) covL (z.base ++ z.early)) Q

end ShrincsGolfCandidate.J8
