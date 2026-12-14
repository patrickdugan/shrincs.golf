import ShrincsGolfCandidate.Match.J4Early
import ShrincsGolfCandidate.Match.J4RunY
import ShrincsGolfCandidate.Match.J3Obstruction

/-!
# Task J4, Item 3: The hypothesis-free survival bill (`J4Bill.lean`)

Combines Items 1 (`J4Early`) and 2 (`J4Guess`) with the joint priced projection (`J4RunY`):
1. `real_output_bill_closed`: direct closure of `J3.real_output_bill` by bounding its exact
   R2 (`residualMean_le_explicit`) and R3 (`guessOrRepeat_le_Q`) terms.
2. `real_survival_bill_penv` and `real_survival_bill`: the zero-double-counting hypothesis-free
   survival bill using `SpikeJ.lemmaS` with combined linear floor `repFloor = 1/2^256 + mRep ≤ cE`
   (splitting out the explicit doubled-leaf repeat cost `Q * mRep`) and survival hazard
   `survivalHazard = max cE Ycov - repFloor`.
3. `survival_term_le_additive`: formal pointwise proof that the new survival + repeat term is at
   most the linear term `Q * max cE Ycov` of the present additive bill on every tape and every `Q`.
-/

namespace ShrincsGolfCandidate.J4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr)
open PkJ (PEnv dK decPrm penv SF cb failLaw_penv isKey_penv failsOf)
open S2795.Security.Proj (TS)
open S2795.Budgets (extend tableDraw tableSampler)
open S2769.Security (cE covL covL_mono ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono halfCost halfCost_le numbers)
open KeyW.Security (alive_tail halfBad_le rootBad_le)
open J3 (Bound CheckEvent Draws tapes mean outputChecks outputHazard real_output_bill
  exists_player_domain tape_lengths eager_lazy player_eq_empty struck_split hq_hazard
  real_Ycov_lt_one EarlyException tagFlag Player CCore CState)
open scoped ENNReal

/-! ### 1. Direct closure of `J3.real_output_bill` -/

/-- Direct hypothesis-free closure of `J3.real_output_bill`: keeps J3's exact `outputHazard`
survival term and plugs in the proved explicit bounds for R2 (`residualMean_le_explicit`)
and R3 (`guessOrRepeat_le_Q`). Note: because `outputHazard` already charges `cE` and R3 adds
`Q / 2^256 + Q * mRep`, this direct form double-counts the guess/repeat room; `real_survival_bill`
below eliminates that double counting via `SpikeJ.lemmaS`. -/
theorem real_output_bill_closed (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2 ^ 127) :
    Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      (mean adv EARLY_CAPM fun w raw z => 1 - (1 - outputHazard w raw z.base z.early) ^ Q) +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (earlyStrong Q) + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) / 2 ^ 256 + (Q : ℝ≥0∞) * mRep) := by
  obtain ⟨D, _, hbill⟩ := real_output_bill adv Q EARLY_CAPM
  exact hbill.trans (add_le_add (add_le_add le_rfl (residualMean_le_explicit outputChecks adv Q hQ D))
    (guessOrRepeat_le_Q adv Q))

/-! ### 2. `HalfBad` surcharge bound -/

/-- The `HalfBad` guess surcharge on recorded checks is at most `Q * E[halfCost] + 2^-366`. -/
theorem halfBad_surcharge_le_penv {Q : ℕ} (hQ : Q ≤ 2 ^ 127) {adv : Adversary Sizes69} {D : Finset Query}
    (hD : ∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) :
    expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) ≤
      expectedValue (penv D adv) (fun e => (Q : ℝ≥0∞) * halfCost e.P) + ofQ (1 / 2 ^ 366) := by
  have h1 : expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) ≤
      (Q : ℝ≥0∞) * (cE * expectedValue (detExp Q adv) (fun x => surcharge x.2.2.sd)) := by
    rw [← ev_const_mul, ← ev_const_mul]
    unfold detExp
    simp only [expectedValue_bind, expectedValue_pure]
    refine expectedValue_mono _ fun w => expectedValue_mono _ fun pm => expectedValue_mono _ fun raw => ?_
    rw [PkJ.det_law w pm raw Q adv D (hD w pm raw), PkJ.det_law w pm raw Q adv D (hD w pm raw)]
    refine expectedValue_mono _ fun g => expectedValue_mono _ fun fib => expectedValue_mono _ fun T => expectedValue_mono _ fun tp => ?_
    obtain ⟨hlen, hsub⟩ := PkJ.Kept.run w pm raw (PkJ.mergeH (extend D ∅ g) fib T) tp (PkJ.prog adv w)
      0 0 Q S2795.LIFETIME ⟨[], [], []⟩ ⟨Nat.le_refl _, fun _ h => by cases h⟩
    generalize PkJ.runV w pm raw _ tp (PkJ.prog adv w) 0 Q S2795.LIFETIME ⟨[], [], []⟩ = st at hlen hsub ⊢
    have hsum := List.sum_le_card_nsmul (st.checks.map fun ch => halfBadCharge ch.1) (cE * surcharge st.sd) fun x hx => by
      obtain ⟨ch, hc, rfl⟩ := List.mem_map.1 hx
      exact (halfBadCharge_le_surcharge ch.1).trans (mul_le_mul' le_rfl (PkJ.surcharge_mono (hsub ch hc)))
    refine hsum.trans ?_
    rw [List.length_map, nsmul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [Nat.zero_add] at hlen; exact_mod_cast hlen
  have hproj := PkJ.proj hD (fun _ _ st => surcharge st.sd) (fun p => surcharge p.1.sd) (fun _ _ _ => rfl)
    fun _ _ _ _ _ _ _ j _ => PkJ.surcharge_mono j.sd
  refine (h1.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hproj))).trans ?_
  rw [← ev_const_mul, ← ev_const_mul, ← ev_const (penv D adv) (ofQ (1 / 2 ^ 366)), ← expectedValue_add]
  refine expectedValue_mono _ fun e => ?_
  have hG : expectedValue (detGameO e.P (e.A adv) Q S2795.LIFETIME) (fun p => surcharge p.1.sd) =
      expectedValue (Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q S2795.LIFETIME) (fun c => surcharge c.sd) := by
    rw [detGame_eq_detGameO]; simp only [expectedValue_bind, expectedValue_pure]
  rw [hG]
  exact PkJ.surcharge_total (isKey_penv e) (e.A adv) hQ

theorem halfCost_le_strong {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : S2769.Security.IsKey S P)
    (hS : KeyW.Sheet.Zm ≤ KeyW.wgt S) : halfCost P ≤ ofQ Match2769.half := by
  obtain ⟨-, -, -, n4, n5, -, -, n8⟩ := numbers
  rw [← n8, ofQ_mul n5, ofQ_add (by positivity) (by positivity)]
  unfold halfCost cE
  refine mul_le_mul' le_rfl (add_le_add ?_ (rootBad_le S P hP hS))
  have : ofQ (Match2769.hb / 2) = ofQ Match2769.hb / 2 := by
    unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [this]
  exact ENNReal.div_le_div_right (halfBad_le S P hP hS) 2

/-- Explicit rational upper bound on `E[Q * halfCost]` over `penv D adv`. -/
theorem halfCost_mean_le_explicit (adv : Adversary Sizes69) (Q : ℕ) (D : Finset Query) :
    expectedValue (penv D adv) (fun e => (Q : ℝ≥0∞) * halfCost e.P) ≤
      (Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) := by
  obtain ⟨hts, -⟩ := alive_tail (penv D adv) (fun e => failsOf (wordsOf e.w.sr e.raw)) (failLaw_penv D adv)
  rw [ev_const_mul]
  refine mul_le_mul' le_rfl ?_
  have hpt : ∀ e : PEnv, halfCost e.P ≤
      ofQ Match2769.half + ofQ (3 / 2 * Match2769.c) * ind (KeyW.wgt (KeyW.Security.alive (failsOf (wordsOf e.w.sr e.raw))) < KeyW.Sheet.Zm) := by
    intro e
    by_cases hM : KeyW.Sheet.Zm ≤ KeyW.wgt (KeyW.Security.alive (failsOf (wordsOf e.w.sr e.raw)))
    · exact (halfCost_le_strong (isKey_penv e) hM).trans le_self_add
    · rw [ind_of (Nat.lt_of_not_le hM), mul_one]
      exact (halfCost_le e.P).trans le_add_self
  refine (expectedValue_mono _ hpt).trans ?_
  rw [expectedValue_add, ev_const, ev_const_mul, ← probEvent_eq_ev_ind, mul_comm (ofQ (3 / 2 * Match2769.c))]
  exact add_le_add le_rfl (mul_le_mul' hts le_rfl)

/-! ### 3. Zero-double-counting survival bill (`real_survival_bill`) -/

/-- Excess hazard charged to survival after `repFloor = 1 / 2^256 + mRep` pays for linear
guesses and doubled-leaf repeat potentials: `repFloor + survivalHazard = max cE Ycov = outputHazard`. -/
noncomputable def survivalHazard : Bound := fun w raw b e => outputHazard w raw b e - repFloor

theorem cE_lt_one : cE < 1 := by
  have h : Match2769.c < 1 := by decide +kernel
  change ENNReal.ofReal ((Match2769.c : ℚ) : ℝ) < 1
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by exact_mod_cast h)

theorem outputHazard_lt_one (w : Plant) (raw : CtrTab) (b e : List GoodDigest) :
    outputHazard w raw b e < 1 :=
  max_lt cE_lt_one (real_Ycov_lt_one w raw (b ++ e))

theorem survivalHazard_lt_one (w : Plant) (raw : CtrTab) (b e : List GoodDigest) :
    survivalHazard w raw b e < 1 :=
  lt_of_le_of_lt tsub_le_self (outputHazard_lt_one w raw b e)

theorem survivalHazard_ne_top (w : Plant) (raw : CtrTab) (b e : List GoodDigest) :
    survivalHazard w raw b e ≠ ⊤ :=
  ne_top_of_lt ((survivalHazard_lt_one w raw b e).trans ENNReal.one_lt_top)

theorem repFloor_add_survivalHazard (w : Plant) (raw : CtrTab) (b e : List GoodDigest) :
    repFloor + survivalHazard w raw b e = outputHazard w raw b e :=
  add_tsub_cancel_of_le (repFloor_le_cE.trans (le_max_left _ _))

theorem mean_add_const (adv : Adversary Sizes69) (N : ℕ) (F : Plant → CtrTab → Draws → ℝ≥0∞) (c : ℝ≥0∞) :
    (mean adv N fun w raw z => F w raw z + c) = mean adv N F + c := by
  unfold mean
  simp only [expectedValue_add, ev_const]

/-- Priced `blind_average` for `detGameY`, swapping `tableDraw D` and `tapes`. -/
theorem blind_average_Y (B : CheckEvent) (pr : Plant → Query → ℝ≥0∞) (adv : Adversary Sizes69)
    (Q N : ℕ) (D : Finset Query) (F : CCore × Bool × ℝ≥0∞ → ℝ≥0∞) :
    (expectedValue (penv D adv) fun e =>
        expectedValue (detGameY e.P e.g (pricedPlayer B pr adv e.w e.raw e.fib e.tp) Q ShrincsGolf.LIFETIME) F) =
      mean adv N fun w raw z => expectedValue (tableDraw D) fun t =>
        expectedValue (runY (decPrm (dK w raw)) (extend D ∅ t) (pricedPlayer B pr adv w raw z.fib z.tp) Q ShrincsGolf.LIFETIME (initSt z.base z.early))
          (fun p => F (p.1.core, p.2)) := by
  unfold penv mean
  simp only [expectedValue_bind, expectedValue_pure, PEnv.P]
  congr 1; funext w; congr 1; funext raw
  have law (g : Hash) (A : Player) := ev_congr_S (detGameY_eq_blind (decPrm (dK w raw)) g A Q ShrincsGolf.LIFETIME N) F
  rw [ev_swap (tapes adv w raw N) (tableDraw D)]
  congr 1; funext t
  unfold tapes
  simp only [expectedValue_bind, expectedValue_pure, law]

/-- Rewrites a tape-only `mean adv N` back as a `penv D adv` expectation of `sampleList (LIFETIME + N)`. -/
theorem mean_tape_eq_penv (adv : Adversary Sizes69) (N : ℕ) (D : Finset Query)
    (F : Plant → CtrTab → List GoodDigest → ℝ≥0∞) :
    (mean adv N fun w raw z => F w raw (z.base ++ z.early)) =
      expectedValue (penv D adv) (fun e => expectedValue (sampleList e.P.dist (ShrincsGolf.LIFETIME + N)) (F e.w e.raw)) := by
  unfold mean penv tapes
  simp only [expectedValue_bind, expectedValue_pure, PEnv.P]
  congr 1; funext w; congr 1; funext raw
  have hcat : expectedValue (sampleList (decPrm (dK w raw)).dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList (decPrm (dK w raw)).dist N) (fun er => F w raw (b ++ er))) =
      expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + N)) (F w raw) :=
    ev_cat (decPrm (dK w raw)) ShrincsGolf.LIFETIME N (F w raw)
  simp only [hcat, ev_const]

/-- Core priced survival bill (general certificate form): bounds `Pr[B ∨ HWin] + E[Σ pr]`
by the `SpikeJ.lemmaS` survival term plus the `EarlyException` probability on `e.A adv`! -/
theorem priced_survival_core (B : CheckEvent) (empty : ∀ w raw, ¬ B w raw [])
    (pr : Plant → Query → ℝ≥0∞) (adv : Adversary Sizes69) (Q N : ℕ) (gs : ℝ≥0∞) (h : Bound)
    (hgs : gs ≠ ⊤)
    (hfin : ∀ w raw z, z ∈ support (tapes adv w raw N) → h w raw z.base z.early ≠ ⊤)
    (htab : ∀ w raw z, z ∈ support (tapes adv w raw N) →
      TablePriced w raw (B w raw) (pr w) gs (h w raw z.base z.early))
    (hhq : ∀ w raw z, z ∈ support (tapes adv w raw N) →
      Ycov (decPrm (dK w raw)) covL (z.base ++ z.early) ≤ gs + h w raw z.base z.early) :
    ∃ D : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) ∧
      expectedValue (detExp Q adv) (fun x =>
          ind (B x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
            (x.2.2.checks.map fun ch => pr x.1 ch.2.2.1).sum) ≤
        (mean adv N fun w raw z => gs * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) +
        expectedValue (penv D adv) (fun e =>
          expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
            expectedValue (sampleList e.P.dist N) (fun er =>
              Pr[fun s => EarlyException covL b er s.core | run e.P (e.A adv) Q ShrincsGolf.LIFETIME (initSt b er)]))) := by
  classical
  obtain ⟨D, hD, valid⟩ := exists_player_domain adv Q
  refine ⟨D, hD, (projection_Y B empty pr adv Q D hD).trans ?_⟩
  rw [blind_average_Y B pr adv Q N D]
  have hEarlyMean :
      expectedValue (penv D adv) (fun e =>
        expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
          expectedValue (sampleList e.P.dist N) (fun er =>
            Pr[fun s => EarlyException covL b er s.core | run e.P (e.A adv) Q ShrincsGolf.LIFETIME (initSt b er)]))) =
      mean adv N (fun w raw z => expectedValue (tableDraw D) fun t =>
        Pr[fun s => EarlyException covL z.base z.early s.core |
          run (decPrm (dK w raw)) (J3.toAdv (extend D ∅ t) (pricedPlayer B pr adv w raw z.fib z.tp))
            Q ShrincsGolf.LIFETIME (initSt z.base z.early)]) := by
    unfold penv mean
    simp only [expectedValue_bind, expectedValue_pure, PEnv.P, PkJ.PEnv.A]
    congr 1; funext w; congr 1; funext raw
    rw [ev_swap (tapes adv w raw N) (tableDraw D)]
    congr 1; funext t
    unfold tapes
    simp only [expectedValue_bind, expectedValue_pure]
    congr 1; funext fib; congr 1; funext tp
    rw [player_eq_empty w raw fib tp (J3.checkFlag w raw (B w raw)) (fun _ q => pr w q) (extend D ∅ t) (PkJ.prog adv w)]
  rw [hEarlyMean]
  unfold mean
  rw [← expectedValue_add]
  apply expectedValue_mono; intro w
  rw [← expectedValue_add]
  apply expectedValue_mono; intro raw
  rw [← expectedValue_add]
  apply expectedValue_mono_of_support; intro z hz
  let A := pricedPlayer B pr adv w raw z.fib z.tp
  let P := decPrm (dK w raw)
  let f : CState → CState → Bool := tagFlag covL (z.base ++ z.early)
  let s : CState := initSt z.base z.early
  let h0 := h w raw z.base z.early
  have cmp (t : D → BitVec 256) := blind_bill_Y (dK w raw) A (extend D ∅ t) Q ShrincsGolf.LIFETIME
    z.base z.early (tape_lengths hz).1.ge
  refine (expectedValue_mono (tableDraw D) cmp).trans ?_
  rw [expectedValue_add]
  apply add_le_add_left
  let := tableSampler D
  obtain ⟨hf, hi⟩ := valid w raw z.fib z.tp (J3.checkFlag w raw (B w raw)) (fun _ q => pr w q)
  change expectedValue ($ᵗ (D → BitVec 256)) (fun t => expectedValue (SpikeJ.play
    (J3.eagerTree P f (extend D ∅ t) A ShrincsGolf.LIFETIME s) Q) SpikeJ.J) ≤ gs * Q + (1 - (1 - h0) ^ Q)
  rw [eager_lazy P f D (extend D ∅) (SpikeJ.Real.extend_in D) (fun u v q hq => by simp [extend, hq])
    A ∅ hf hi]
  exact lazy_J_le P f gs h0 hgs (hfin w raw z hz)
    (fun r m st => (hq_hazard P covL (z.base ++ z.early) r m st).trans (hhq w raw z hz))
    A (playerY_priced w raw z.fib z.tp (B w raw) (pr w) gs h0 (htab w raw z hz) (PkJ.prog adv w) 0 _)
    ShrincsGolf.LIFETIME Q s

/-- **Item 3 (`penv` / `θ`-parameterized form)**: hypothesis-free survival bill matching every
residual term of `RedPkJBill.det_bill` + `detGame_badH_le_avg`, with the main linear term
`Q * max cE Ycov` sharpened to `(1/2^256) * Q + (1 - (1 - (max cE Ycov - repFloor))^Q) + Q * mRep`. -/
theorem real_survival_bill_penv (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    ∃ D : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) ∧
      Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        expectedValue (penv D adv) (fun e =>
          expectedValue (S2769.Security.tape e.P) (fun t =>
            fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - (max cE (Ycov e.P covL t) - repFloor)) ^ Q)) +
          (Q : ℝ≥0∞) * mRep +
          Pr[fun c => EARLY_CAPM < c.early.length | Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q ShrincsGolf.LIFETIME] +
          (θ * expectedValue (Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q ShrincsGolf.LIFETIME) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
            θ⁻¹ * expectedValue (S2769.Security.tape e.P) (fun t => cov e.P covL t ^ 2)) +
          (Q : ℝ≥0∞) * halfCost e.P) +
        ofQ (1 / 2 ^ 366) := by
  classical
  obtain ⟨D, hD, hcore⟩ := priced_survival_core outputChecks (by simp [outputChecks]) basePrice adv Q
    EARLY_CAPM repFloor survivalHazard repFloor_ne_top
    (fun w raw z _ => survivalHazard_ne_top w raw z.base z.early)
    (fun w raw z _ => real_tablePriced w raw (by rw [repFloor_add_survivalHazard]; exact le_max_left _ _))
    (fun w raw z _ => by rw [repFloor_add_survivalHazard]; exact le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  have hsplit : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      Pr[fun x => outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
      Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] := by
    refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_or_le _ _ _)
    rcases hx with hs | hh
    · exact ((struck_split _ _ _).1 hs).imp_left Or.inl
    · exact .inl (.inr hh)
  have hcomb : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x =>
        ind (outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
          (x.2.2.checks.map fun ch => basePrice x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    refine hsplit.trans ((add_le_add le_rfl (guessOrRepeat_le_split adv Q)).trans (le_of_eq ?_))
    rw [probEvent_eq_ev_ind, ← add_assoc, ← expectedValue_add]
  refine hcomb.trans ((add_le_add hcore (halfBad_surcharge_le_penv hQ hD)).trans ?_)
  have hsurv : (mean adv EARLY_CAPM fun w raw z =>
        repFloor * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) =
      expectedValue (penv D adv) (fun e =>
        expectedValue (S2769.Security.tape e.P) (fun t =>
          fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - (max cE (Ycov e.P covL t) - repFloor)) ^ Q)) +
        (Q : ℝ≥0∞) * mRep) := by
    refine (mean_tape_eq_penv adv EARLY_CAPM D fun w raw t =>
      repFloor * (Q : ℝ≥0∞) + (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - repFloor)) ^ Q)).trans ?_
    congr 1; funext e
    change expectedValue (S2769.Security.tape e.P) _ = _
    rw [← ev_const (S2769.Security.tape e.P) ((Q : ℝ≥0∞) * mRep), ← expectedValue_add]
    congr 1; funext t
    rw [show repFloor * (Q : ℝ≥0∞) = fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (Q : ℝ≥0∞) * mRep by unfold repFloor; ring]
    dsimp only [PEnv.P]; ring
  have hearly : expectedValue (penv D adv) (fun e =>
        expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
          expectedValue (sampleList e.P.dist EARLY_CAPM) (fun er =>
            Pr[fun s => EarlyException covL b er s.core | run e.P (e.A adv) Q ShrincsGolf.LIFETIME (initSt b er)]))) ≤
      expectedValue (penv D adv) (fun e =>
        Pr[fun c => EARLY_CAPM < c.early.length | Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q ShrincsGolf.LIFETIME] +
        (θ * expectedValue (Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q ShrincsGolf.LIFETIME) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (S2769.Security.tape e.P) (fun t => cov e.P covL t ^ 2))) :=
    expectedValue_mono _ fun e =>
      earlyException_run_le_avg e.P covL covL_mono (e.A adv) Q ShrincsGolf.LIFETIME EARLY_CAPM θ hθ0 hθt
  rw [hsurv]
  refine (add_le_add (add_le_add le_rfl hearly) le_rfl).trans (le_of_eq ?_)
  rw [← add_assoc, ← expectedValue_add, ← expectedValue_add]
  congr 1; congr 1; funext e; ring

/-- **Item 3 (main theorem `J4.real_survival_bill`)**: hypothesis-free survival bill with the
exact same LHS as `J3.real_output_bill`, the zero-double-counting survival term for the joint
output/tag/guess/repeat hazard, an explicit doubled-leaf repeat term `(Q : ℝ≥0∞) * mRep`,
and completely explicit rational bounds for the early-exception and `HalfBad`-surcharge residuals. -/
theorem real_survival_bill (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2 ^ 127) :
    Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      (mean adv EARLY_CAPM fun w raw z =>
        fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * mRep +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (earlyStrong Q) + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) + ofQ (1 / 2 ^ 366)) := by
  classical
  obtain ⟨D, hD, hcore⟩ := priced_survival_core outputChecks (by simp [outputChecks]) basePrice adv Q
    EARLY_CAPM repFloor survivalHazard repFloor_ne_top
    (fun w raw z _ => survivalHazard_ne_top w raw z.base z.early)
    (fun w raw z _ => real_tablePriced w raw (by rw [repFloor_add_survivalHazard]; exact le_max_left _ _))
    (fun w raw z _ => by rw [repFloor_add_survivalHazard]; exact le_max_right _ _)
  have hmean : (mean adv EARLY_CAPM fun w raw z =>
        repFloor * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) =
      (mean adv EARLY_CAPM fun w raw z =>
        fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * mRep := by
    rw [← mean_add_const]
    unfold mean; congr 1; funext w; congr 1; funext raw; congr 1; funext z
    unfold repFloor; ring
  rw [hmean] at hcore
  have hsplit : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x =>
        ind (outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
          (x.2.2.checks.map fun ch => basePrice x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    have h0 : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        Pr[fun x => outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
        Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] := by
      refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_or_le _ _ _)
      rcases hx with hs | hh
      · exact ((struck_split _ _ _).1 hs).imp_left Or.inl
      · exact .inl (.inr hh)
    refine h0.trans ((add_le_add le_rfl (guessOrRepeat_le_split adv Q)).trans (le_of_eq ?_))
    rw [probEvent_eq_ev_ind, ← add_assoc, ← expectedValue_add]
  exact hsplit.trans (add_le_add
    (hcore.trans (add_le_add le_rfl (earlyMean_le_explicit adv Q hQ D (fun e => e.A adv))))
    ((halfBad_surcharge_le_penv hQ hD).trans (add_le_add (halfCost_mean_le_explicit adv Q D) le_rfl)))

/-! ### 4. Formal comparison with the present additive bill -/

/-- Bernoulli's inequality in `ℝ≥0∞`: `1 - (1 - x)^Q ≤ Q * x`. -/
theorem one_sub_pow_le_mul (x : ℝ≥0∞) (Q : ℕ) : 1 - (1 - x) ^ Q ≤ (Q : ℝ≥0∞) * x := by
  have h1 : ∀ n : ℕ, 1 ≤ (1 - x) ^ n + (n : ℝ≥0∞) * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases le_total x 1 with hx | hx
      · have hstep : (1 - x) ^ n ≤ (1 - x) ^ (n + 1) + x := by
          have hp : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
          calc (1 - x) ^ n = (1 - x) ^ n * ((1 - x) + x) := by rw [tsub_add_cancel_of_le hx, mul_one]
            _ = (1 - x) ^ (n + 1) + (1 - x) ^ n * x := by rw [mul_add, pow_succ]
            _ ≤ (1 - x) ^ (n + 1) + x := add_le_add le_rfl (mul_le_of_le_one_left' hp)
        calc 1 ≤ (1 - x) ^ n + (n : ℝ≥0∞) * x := ih
          _ ≤ ((1 - x) ^ (n + 1) + x) + (n : ℝ≥0∞) * x := add_le_add hstep le_rfl
          _ = (1 - x) ^ (n + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * x := by push_cast; ring
      · have hnx : 1 ≤ ((n + 1 : ℕ) : ℝ≥0∞) * x := by
          calc 1 = 1 * 1 := (one_mul 1).symm
            _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * x := mul_le_mul' (by exact_mod_cast Nat.succ_pos n) hx
        exact hnx.trans le_add_self
  exact tsub_le_iff_left.2 (h1 Q)

/-- Pointwise comparison on every tape and every `Q`: the `J4.real_survival_bill` survival + repeat
term is always at most the additive term `Q * max cE Y` of `RedPkJBill.det_bill` + `detGame_badH_le_avg`. -/
theorem survival_term_le_additive (Y : ℝ≥0∞) (Q : ℕ) :
    fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - repFloor)) ^ Q) + (Q : ℝ≥0∞) * mRep ≤
      (Q : ℝ≥0∞) * max cE Y := by
  calc fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - repFloor)) ^ Q) + (Q : ℝ≥0∞) * mRep
      ≤ fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (Q : ℝ≥0∞) * (max cE Y - repFloor) + (Q : ℝ≥0∞) * mRep :=
        add_le_add (add_le_add le_rfl (one_sub_pow_le_mul _ Q)) le_rfl
    _ = (Q : ℝ≥0∞) * (repFloor + (max cE Y - repFloor)) := by unfold repFloor; ring
    _ = (Q : ℝ≥0∞) * max cE Y := by rw [add_tsub_cancel_of_le (repFloor_le_cE.trans (le_max_left _ _))]

/-- The entire RHS of `real_survival_bill_penv` (including the explicit `Q * mRep` repeat term)
is pointwise at most the `detGame_badH_le_avg` expansion of the present additive bill
`E[keyCost] + ofQ (1 / 2^366)`. -/
theorem survival_penv_rhs_le_additive (adv : Adversary Sizes69) (Q : ℕ) (D : Finset Query) (θ : ℝ≥0∞) :
    expectedValue (penv D adv) (fun e =>
      expectedValue (S2769.Security.tape e.P) (fun t =>
        fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - (max cE (Ycov e.P covL t) - repFloor)) ^ Q)) +
      (Q : ℝ≥0∞) * mRep +
      Pr[fun c => EARLY_CAPM < c.early.length | Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q ShrincsGolf.LIFETIME] +
      (θ * expectedValue (Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q ShrincsGolf.LIFETIME) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
        θ⁻¹ * expectedValue (S2769.Security.tape e.P) (fun t => cov e.P covL t ^ 2)) +
      (Q : ℝ≥0∞) * halfCost e.P) + ofQ (1 / 2 ^ 366) ≤
    expectedValue (penv D adv) (fun e =>
      (Q : ℝ≥0∞) * expectedValue (S2769.Security.tape e.P) (fun t => max cE (Ycov e.P covL t)) +
      Pr[fun c => EARLY_CAPM < c.early.length | Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q ShrincsGolf.LIFETIME] +
      (θ * expectedValue (Bgs4.Ext2899.R97.detGame e.P (e.A adv) Q ShrincsGolf.LIFETIME) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
        θ⁻¹ * expectedValue (S2769.Security.tape e.P) (fun t => cov e.P covL t ^ 2)) +
      (Q : ℝ≥0∞) * halfCost e.P) + ofQ (1 / 2 ^ 366) := by
  refine add_le_add (expectedValue_mono _ fun e =>
    add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl) le_rfl
  rw [← ev_const (S2769.Security.tape e.P) ((Q : ℝ≥0∞) * mRep), ← expectedValue_add, ← ev_const_mul]
  exact expectedValue_mono _ fun t => survival_term_le_additive (Ycov e.P covL t) Q

end ShrincsGolfCandidate.J4

/-!
# Task J4, Item 4: Vacuity of `J3.Rates` and a non-vacuous conditional survival certificate (`J4Cert.lean`)

1. **Double vacuity of `J3.Rates` and `J3.real_det_survival`**:
   - `fullFlag_rate_one` and `rates_allFlags_force_one`: `J3.Rates .allFlags B adv N h`
     forces `1 ≤ h` on every supported tape for **any** check event `B` (even `B = False`),
     independently of the fixed-key `Guess` obstruction, because `hqStep` exposes the
     hidden honest salt `s.core.mst m = .hidden r` in its state argument.
   - `rates_struck_force_one`: `J3.Rates mode struckChecks adv N h` forces `1 ≤ h` for
     **any** accounting mode `mode` (including `.tags`), by `J3.struck_rate_one`.
   - `real_det_survival_vacuous`: for every `Q ≥ 1`, any certificate accepted by
     `J3.real_det_survival` produces RHS identically equal to `1`.
2. **Non-vacuous conditional replacement (`PricedRates` + `conditional_survival_bill`)**:
   - `PricedRates` separates fixed-key `Output` (`TablePriced`) from key-averaged posterior
     `Guess + RepHit` (`pr` + `halfBadCharge`) and restricts the `hq` per-step hazard to
     covered tags (`Ycov`).
   - `conditional_survival_bill` proves the full survival bill for any `PricedRates`
     certificate.
   - `real_pricedRates` and `real_pricedRates_nontrivial` prove that the real scheme
     satisfies `PricedRates` with `gs = fr 1 (2^256)`, `rp = mRep`, `pr = basePrice`, and
     `h = survivalHazard = max cE Ycov - (fr 1 (2^256) + mRep)`, with strictly sub-unit per-step
     rate and strictly sub-unit one-query survival bound on every tape.
-/

namespace ShrincsGolfCandidate.J4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr)
open PkJ (PEnv dK decPrm penv isKey_penv)
open S2769.Security (cE covL ofQ)
open J3 (Bound CheckEvent Draws tapes mean outputChecks outputHazard struckChecks
  struck_rate_one real_Ycov_lt_one tape_lengths struck_split)
open scoped ENNReal

/-! ### 1. Double vacuity of `J3.Rates` and `J3.real_det_survival` -/

section FullFlagObstruction

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- Every state-uniform per-step hazard bound on `J3.fullFlag` is forced to `1`:
because `hqStep` quantifies over all states `s`, setting `s.core.mst m0 = .hidden r0`
and `s.core.early.length = k0` (the least index `< e.length` with `Xk cov b e k0`,
or `e.length` if none exists) makes `¬ EarlyException cov b e s.core`, while querying
`(r0, m0)` deterministically pops an early digest and forces `EarlyException` (hence
`fullFlag = true`) with probability `1`. -/
theorem fullFlag_rate_one (P : Prm G D) (cov : List D → D → Prop) (b e : List D)
    (r0 : G) (m0 : Msg) (g0 : D) :
    ∃ (r : G) (m : Msg) (s : St G Msg D),
      Pr[fun p => J3.fullFlag cov b e s p.2 = true | hqStep P r m s] = 1 := by
  classical
  have ⟨k0, hk0_le, hk0_prev, hk0_end⟩ :
      ∃ k0 ≤ e.length, (∀ k < k0, ¬ Xk cov b e k) ∧ (k0 = e.length ∨ Xk cov b e k0) := by
    by_cases h : ∃ k < e.length, Xk cov b e k
    · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun k hk hx => ?_, .inr (Nat.find_spec h).2⟩
      exact Nat.find_min h hk ⟨hk.trans (Nat.find_spec h).1, hx⟩
    · exact ⟨e.length, le_rfl, fun k hk hx => h ⟨k, hk, hx⟩, .inl rfl⟩
  let c : Core G Msg D :=
    { emptyCore with
      mst := Function.update emptyCore.mst m0 (.hidden r0)
      early := List.replicate k0 (r0, m0, g0) }
  let s : St G Msg D := ⟨c, b, e⟩
  refine ⟨r0, m0, s, ?_⟩
  have hmst : c.mst m0 = .hidden r0 := by simp [c]
  have hpre : hqPre P r0 m0 c = pure (.early r0 c) := by
    unfold hqPre touch
    rw [hmst]
    simp [hqLookup, hmst]
  have hstep : hqStep P r0 m0 s =
      popOr P.dist e >>= fun p => pure (some p.1, ⟨earlyUpd m0 r0 p.1 c, b, p.2⟩) := by
    unfold hqStep
    change hqPre P r0 m0 c >>= _ = _
    rw [hpre, pure_bind]
  have hnot : ¬ J3.EarlyException cov b e s.core := by
    rintro (hov | ⟨k, hk, hxk⟩)
    · have hlen : c.early.length = k0 := List.length_replicate
      change e.length < c.early.length at hov
      omega
    · have hlen : c.early.length = k0 := List.length_replicate
      change k < c.early.length at hk
      exact hk0_prev k (hlen ▸ hk) hxk
  rw [hstep, probEvent_eq_one_iff]
  refine ⟨?_, ?_⟩
  · cases e <;> simp [popOr]
  · intro p hp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp
    have hlen : (earlyUpd m0 r0 q.1 c).early.length = k0 + 1 := by
      simp [earlyUpd, c]
    have hex : J3.EarlyException cov b e (earlyUpd m0 r0 q.1 c) := by
      rcases hk0_end with rfl | hxk
      · exact .inl (by omega)
      · exact .inr ⟨k0, by omega, hxk⟩
    simp [J3.fullFlag, hnot, hex]

end FullFlagObstruction

/-- Independent of the fixed-key `Guess` obstruction, `J3.Rates .allFlags` forces `1 ≤ h`
on every supported tape for **any** check event `B` (even `B = fun _ _ _ => False`). -/
theorem rates_allFlags_force_one (B : CheckEvent) (adv : Adversary Sizes69) (N : ℕ) (h : Bound)
    (rate : J3.Rates .allFlags B adv N h) :
    ∀ w raw z, z ∈ support (tapes adv w raw N) → 1 ≤ h w raw z.base z.early := by
  intro w raw z hz
  have hlen : 0 < z.base.length := by
    rw [(tape_lengths hz).1]; decide
  cases hb : z.base with
  | nil => simp [hb] at hlen
  | cons g0 gs =>
    obtain ⟨r, m, s, h1⟩ :=
      fullFlag_rate_one (decPrm (dK w raw)) covL (g0 :: gs) z.early (0 : Salt) (0 : Message) g0
    have hhq := (rate w raw z hz).2 r m s
    rw [hb] at hhq
    exact h1.ge.trans hhq

/-- For **any** accounting mode (including `.tags`), `J3.Rates mode struckChecks` forces
`1 ≤ h` on every supported tape via the fixed-key `Guess` obstruction `J3.struck_rate_one`. -/
theorem rates_struck_force_one (mode : J3.Accounting) (adv : Adversary Sizes69) (N : ℕ) (h : Bound)
    (rate : J3.Rates mode struckChecks adv N h) :
    ∀ w raw z, z ∈ support (tapes adv w raw N) → 1 ≤ h w raw z.base z.early := by
  intro w raw z hz
  exact struck_rate_one w raw (rate w raw z hz).1

private theorem mean_survival_eq_one (adv : Adversary Sizes69) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (h : Bound) (hge : ∀ w raw z, z ∈ support (tapes adv w raw N) → 1 ≤ h w raw z.base z.early) :
    (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 := by
  have hpt : ∀ w raw z, z ∈ support (tapes adv w raw N) →
      1 - (1 - h w raw z.base z.early) ^ Q = (1 : ℝ≥0∞) := by
    intro w raw z hz
    have hsub : 1 - h w raw z.base z.early = 0 := tsub_eq_zero_of_le (hge w raw z hz)
    have hpow : (0 : ℝ≥0∞) ^ Q = 0 := zero_pow (by omega)
    rw [hsub, hpow, tsub_zero]
  have h1 : ∀ w raw, expectedValue (tapes adv w raw N)
      (fun z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 := fun w raw =>
    le_antisymm
      ((expectedValue_mono_of_support (h := fun _ => (1 : ℝ≥0∞))
          fun z hz => (hpt w raw z hz).le).trans (by rw [ev_const]))
      ((by rw [ev_const] : (1 : ℝ≥0∞) ≤ expectedValue (tapes adv w raw N) (fun _ => 1)).trans
        (expectedValue_mono_of_support fun z hz => (hpt w raw z hz).ge))
  unfold mean
  simp only [h1, ev_const]

/-- Any `J3.Rates .allFlags B` certificate (for any `B`) yields survival RHS identically `1`
for every `Q ≥ 1`. -/
theorem rates_allFlags_rhs_eq_one (B : CheckEvent) (adv : Adversary Sizes69) {Q : ℕ} (hQ : 1 ≤ Q)
    (N : ℕ) (h : Bound) (rate : J3.Rates .allFlags B adv N h) :
    (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 :=
  mean_survival_eq_one adv hQ N h (rates_allFlags_force_one B adv N h rate)

/-- Any `J3.Rates mode struckChecks` certificate (for any `mode`) yields survival RHS
identically `1` for every `Q ≥ 1`. -/
theorem rates_struck_rhs_eq_one (mode : J3.Accounting) (adv : Adversary Sizes69) {Q : ℕ}
    (hQ : 1 ≤ Q) (N : ℕ) (h : Bound) (rate : J3.Rates mode struckChecks adv N h) :
    (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 :=
  mean_survival_eq_one adv hQ N h (rates_struck_force_one mode adv N h rate)

/-- `J3.real_det_survival` is vacuous for every `Q ≥ 1`: its hypothesis forces the RHS
bound to equal `1` (by either `rates_allFlags_force_one` or `rates_struck_force_one`). -/
theorem real_det_survival_vacuous (adv : Adversary Sizes69) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (h : Bound) (rate : J3.Rates .allFlags struckChecks adv N h) :
    (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 :=
  rates_allFlags_rhs_eq_one struckChecks adv hQ N h rate

/-! ### 2. Non-vacuous conditional survival certificate (`PricedRates`) -/

/-- Non-vacuous replacement for `J3.Rates .allFlags struckChecks`.
Fixes both obstructions simultaneously:
- splits fixed-key `Output` (bounded per fresh table query via `TablePriced`) from
  key-averaged posterior `Guess + RepHit` (bounded in `rem` via `pr` + `halfBadCharge`);
- restricts the per-step `hq` hazard to covered `tag3` answers (`Ycov`), carrying
  `EarlyException` through the averaged early-tail bound instead of state-uniform `fullFlag`. -/
structure PricedRates (adv : Adversary Sizes69) (N : ℕ)
    (gs rp : ℝ≥0∞) (pr : Plant → Query → ℝ≥0∞) (h : Bound) : Prop where
  gs_ne_top : gs ≠ ⊤
  rp_ne_top : rp ≠ ⊤
  pr_seen : ∀ sd sw w0 w q, Seen sd sw w0 w → pr w q = pr w0 q
  pr_guess : ∀ sd sw w0 q, SkipOk sw → SignedConsistent sd sw →
    Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] + repCost q ≤ pr w0 q + halfBadCharge sd
  pr_ne_top : ∀ w q, pr w q ≠ ⊤
  h_ne_top : ∀ w raw z, z ∈ support (tapes adv w raw N) → h w raw z.base z.early ≠ ⊤
  table_priced : ∀ w raw z, z ∈ support (tapes adv w raw N) →
    TablePriced w raw (outputChecks w raw) (pr w) (gs + rp) (h w raw z.base z.early)
  hq_tag : ∀ w raw z, z ∈ support (tapes adv w raw N) →
    Ycov (decPrm (dK w raw)) covL (z.base ++ z.early) ≤ (gs + rp) + h w raw z.base z.early

/-- **Item 4 (non-vacuous conditional survival bill)**: for any rate certificate
`cert : PricedRates adv EARLY_CAPM gs rp pr h` and `Q ≤ 2^127`, the full union
`Struck ∨ HWin` satisfies the priced survival bill with the repeat allowance `(Q : ℝ≥0∞) * rp`
and explicit residual bounds. -/
theorem conditional_survival_bill (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    (gs rp : ℝ≥0∞) (pr : Plant → Query → ℝ≥0∞) (h : Bound)
    (cert : PricedRates adv EARLY_CAPM gs rp pr h) :
    Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      (mean adv EARLY_CAPM fun w raw z => gs * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * rp +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (earlyStrong Q) + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) + ofQ (1 / 2 ^ 366)) := by
  classical
  obtain ⟨D, hD, hcore⟩ := priced_survival_core outputChecks (by simp [outputChecks]) pr adv Q
    EARLY_CAPM (gs + rp) h (ENNReal.add_ne_top.2 ⟨cert.gs_ne_top, cert.rp_ne_top⟩)
    cert.h_ne_top cert.table_priced cert.hq_tag
  have hmean : (mean adv EARLY_CAPM fun w raw z =>
        (gs + rp) * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) =
      (mean adv EARLY_CAPM fun w raw z => gs * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * rp := by
    rw [← mean_add_const]
    unfold mean; congr 1; funext w; congr 1; funext raw; congr 1; funext z
    ring
  rw [hmean] at hcore
  have hguess : Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => pr x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    let sc : Plant → List GoodDigest → Query → ℝ≥0∞ := fun w sd q => pr w q + halfBadCharge sd
    have hb := guessOrRepeat_le_bill sc
      (fun sd sw w0 w _ q hs => by dsimp only [sc]; rw [cert.pr_seen sd sw w0 w q hs])
      (fun sd sw w0 q hk hc => cert.pr_guess sd sw w0 q hk hc)
      (fun w sd q => ENNReal.add_ne_top.2 ⟨cert.pr_ne_top w q, halfBadCharge_ne_top sd⟩)
      adv Q
    refine hb.trans (le_of_eq ?_)
    rw [← expectedValue_add]
    congr 1; funext x
    unfold gBill
    dsimp only [sc]
    induction x.2.2.checks with
    | nil => simp
    | cons ch l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsplit : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x =>
        ind (outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
          (x.2.2.checks.map fun ch => pr x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    have h0 : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        Pr[fun x => outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
        Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] := by
      refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_or_le _ _ _)
      rcases hx with hs | hh
      · exact ((struck_split _ _ _).1 hs).imp_left Or.inl
      · exact .inl (.inr hh)
    refine h0.trans ((add_le_add le_rfl hguess).trans (le_of_eq ?_))
    rw [probEvent_eq_ev_ind, ← add_assoc, ← expectedValue_add]
  exact hsplit.trans (add_le_add
    (hcore.trans (add_le_add le_rfl (earlyMean_le_explicit adv Q hQ D (fun e => e.A adv))))
    ((halfBad_surcharge_le_penv hQ hD).trans (add_le_add (halfCost_mean_le_explicit adv Q D) le_rfl)))

/-- The real game satisfies `PricedRates` with `gs = fr 1 (2^256)`, `rp = mRep`,
`pr = basePrice` (`baseGuess + repCost`), and `h = survivalHazard = max cE Ycov - (fr 1 (2^256) + mRep)`. -/
theorem real_pricedRates (adv : Adversary Sizes69) (N : ℕ) :
    PricedRates adv N (fr 1 (2 ^ 256)) mRep basePrice survivalHazard where
  gs_ne_top := fr256_ne_top
  rp_ne_top := mRep_ne_top
  pr_seen := fun _ _ _ _ q hs => basePrice_seen hs q
  pr_guess := fun _ _ _ q hk hc => guessProb_add_repCost_le hk hc q
  pr_ne_top := basePrice_ne_top
  h_ne_top := fun w raw z _ => survivalHazard_ne_top w raw z.base z.early
  table_priced := fun w raw z _ =>
    real_tablePriced w raw (by rw [repFloor_add_survivalHazard]; exact le_max_left _ _)
  hq_tag := fun w raw z _ => by change _ ≤ repFloor + _; rw [repFloor_add_survivalHazard]; exact le_max_right _ _

/-- Non-triviality witness for `real_pricedRates`: on every tape, both the total per-step
rate `(1/2^256 + mRep) + h` and the survival hazard `h` are strictly below `1`, and the 1-query
survival + repeat mean is strictly below `1` (in sharp contrast to `real_det_survival_vacuous`). -/
theorem real_pricedRates_nontrivial (adv : Adversary Sizes69) (N : ℕ) :
    (∀ w raw b e, (fr 1 (2 ^ 256) + mRep) + survivalHazard w raw b e < 1 ∧ survivalHazard w raw b e < 1) ∧
    (mean adv N fun w raw z =>
      fr 1 (2 ^ 256) * ((1 : ℕ) : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ 1)) +
      ((1 : ℕ) : ℝ≥0∞) * mRep < 1 := by
  refine ⟨fun w raw b e => ⟨?_, survivalHazard_lt_one w raw b e⟩, ?_⟩
  · change repFloor + _ < 1
    rw [repFloor_add_survivalHazard]; exact outputHazard_lt_one w raw b e
  · rw [← mean_add_const]
    have hbound : ∀ w raw b e,
        fr 1 (2 ^ 256) * ((1 : ℕ) : ℝ≥0∞) + (1 - (1 - survivalHazard w raw b e) ^ 1) +
            ((1 : ℕ) : ℝ≥0∞) * mRep ≤
          max cE (ofQ Match2769.acc) := by
      intro w raw b e
      rw [Nat.cast_one, mul_one, one_mul, pow_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top (survivalHazard_lt_one w raw b e).le]
      have hsum : fr 1 (2 ^ 256) + survivalHazard w raw b e + mRep = outputHazard w raw b e := by
        rw [add_right_comm]; exact repFloor_add_survivalHazard w raw b e
      rw [hsum]
      unfold outputHazard
      refine max_le_max le_rfl ?_
      let env : PEnv := ⟨w, raw, fun _ => 0, fun _ => 0, fun _ => 0⟩
      have hY := S2769.Cen.Ycov_le (isKey_penv env) (b ++ e)
      have hcov : cov env.P covL (b ++ e) ≤ 1 := SpikeJ.ev_le_const _ fun _ => ind_le_one _
      exact hY.trans (mul_le_of_le_one_right (by simp) hcov)
    have hlt : max cE (ofQ Match2769.acc) < 1 := by
      refine max_lt cE_lt_one ?_
      have hacc : Match2769.acc < 1 := by decide +kernel
      change ENNReal.ofReal ((Match2769.acc : ℚ) : ℝ) < 1
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by exact_mod_cast hacc)
    refine lt_of_le_of_lt ?_ hlt
    unfold mean
    exact SpikeJ.ev_le_const _ fun w => SpikeJ.ev_le_const _ fun raw =>
      SpikeJ.ev_le_const _ fun z => hbound w raw z.base z.early

end ShrincsGolfCandidate.J4
