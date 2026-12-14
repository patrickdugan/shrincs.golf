import ShrincsGolfCandidate.Match.J8Bill
import ShrincsGolfCandidate.Match.J6Sec
import ShrincsGolfCandidate.Match.J9Window

/-!
# Task J7, Deliverables 2 & 3: Window hypothesis `WinBillJ` and `ideal_secure_j7` (`J7Sec.lean`)

Glues together:
- `security_below_keygen` for `Q < Q_KEYGEN`,
- `J6.security_below_two_keygen` for `Q_KEYGEN ≤ Q < Q_MIN`,
- `Red.real_le_det` + `J8.j8_rhs_le_j7_rhs` + `WinBillJ capOf` for `Q_MIN ≤ Q ≤ 2 ^ 127`,
- the trivial `Pr ≤ 1 ≤ Q / 2 ^ 127` bound for `Q > 2 ^ 127`,
into `ideal_secure_j7 : IdealSecure (sizes := Sizes69) idealProgram`.
-/

namespace ShrincsGolfCandidate.J7

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr)
open PkJ (dK decPrm)
open S2769.Security (cE covL Q_KEYGEN Q_MIN ofQ)
open S2795.Red (BIAS)
open S2795.Transfer
open J3 (mean)
open J4 (repFloor survivalHazard)
open J6 (security_below_two_keygen)
open scoped ENNReal

/-- **Deliverable 2 (`WinBillJ`)**: numeric window hypothesis in the J4/J7 survival shape,
parameterized by a per-budget early-hit cap `capOf : ℕ → ℕ`. The adversary `adv` enters only
through the tape mean `J3.mean adv (capOf Q) ...`. -/
def WinBillJ (capOf : ℕ → ℕ) : Prop :=
  ∀ (adv : Adversary Sizes69) (Q : ℕ), Q_MIN ≤ Q → Q ≤ 2 ^ 127 →
    BIAS *
      (((mean adv (capOf Q) fun w raw z =>
          fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
        (Q : ℝ≥0∞) * mRep +
        ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap (capOf Q) Q + ofQ (1 / 2 ^ 160)) +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366))) +
        ofQ (33 / 10 / 2 ^ 130)) +
      ofQ (1 / 2 ^ 128) ≤ (Q : ℝ≥0∞) / 2 ^ 127

/-- Convenience bridge for window tables: because the tape mean in `WinBillJ` does not depend on
the adversary (`mean_survival_eq_tape`), proving the adversary-free tape expectation inequality
discharges `WinBillJ capOf`. -/
theorem winBillJ_of_tape (capOf : ℕ → ℕ)
    (h : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2 ^ 127 →
      BIAS *
        (((expectedValue ($ᵗ Plant) fun w =>
            expectedValue ($ᵗ CtrTab) fun raw =>
              expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + capOf Q)) fun t =>
                fr 1 (2 ^ 256) * (Q : ℝ≥0∞) +
                  (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - repFloor)) ^ Q)) +
          (Q : ℝ≥0∞) * mRep +
          ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap (capOf Q) Q + ofQ (1 / 2 ^ 160)) +
          ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
            ofQ (1 / 2 ^ 366))) +
          ofQ (33 / 10 / 2 ^ 130)) +
        ofQ (1 / 2 ^ 128) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    WinBillJ capOf := by
  intro adv Q hlo hhi
  rw [mean_survival_eq_tape adv Q (capOf Q)]
  exact h Q hlo hhi

/-- **Deliverable 3 (`ideal_secure_j7`)**: security of `idealProgram` under `WinBillJ capOf`,
splitting into:
* `Q < Q_KEYGEN`: `security_below_keygen` (probability `0`),
* `Q_KEYGEN ≤ Q < Q_MIN`: `J6.security_below_two_keygen` (no signing query possible),
* `Q_MIN ≤ Q ≤ 2 ^ 127`: `Red.real_le_det` + `J8.j8_rhs_le_j7_rhs` + `WinBillJ capOf`,
* `Q > 2 ^ 127`: trivial (`Pr ≤ 1 ≤ Q / 2 ^ 127`). -/
theorem ideal_secure_j7 (capOf : ℕ → ℕ) (hW : WinBillJ capOf) :
    IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_KEYGEN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q < Q_MIN
  · exact security_below_two_keygen adv Q (Nat.le_of_not_lt h1) h2
  by_cases h3 : Q ≤ 2 ^ 127
  · exact (real_le_det adv Q).trans
      ((add_le_add
        (mul_le_mul' le_rfl (add_le_add ((J8.real_survival_bill_j8_cap adv Q (capOf Q) h3).trans
          (J8.j8_rhs_le_j7_rhs adv Q (capOf Q))) le_rfl))
        le_rfl).trans
        (hW adv Q (Nat.le_of_not_lt h2) h3))
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h3).le

end ShrincsGolfCandidate.J7

/-!
# Task J8: Window hypothesis `WinBillJ8` and `ideal_secure_j8` (`J8Sec.lean`)

Glues together:
- `security_below_keygen` for `Q < Q_KEYGEN`,
- `J6.security_below_two_keygen` for `Q_KEYGEN ≤ Q < Q_MIN`,
- `Red.real_le_det` + `J8.real_survival_bill_j8_cap` + `WinBillJ8 capOf` for `Q_MIN ≤ Q ≤ 2 ^ 127`,
- the trivial `Pr ≤ 1 ≤ Q / 2 ^ 127` bound for `Q > 2 ^ 127`,

into `ideal_secure_j8 (capOf) (hW : WinBillJ8 capOf) : IdealSecure (sizes := Sizes69) idealProgram`.
Also provides the adversary-free bridge `winBillJ8_of_tape` and monotonicity `winBillJ8_of_winBillJ`.
-/

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769 S2769.Scheme S2769.Red
open PkJ (dK decPrm)
open S2769.Security (cE covL Q_KEYGEN Q_MIN ofQ)
open S2795.Red (BIAS)
open S2795.Transfer
open J3 (mean)
open J6 (security_below_two_keygen)
open J7 (earlyStrongCap WinBillJ)
open scoped ENNReal

/-- Numeric window hypothesis in the J8 survival shape (linear floor `PkE.nS = 1 / 2^128`,
survival hazard `hazardJ8 = max cE Ycov - PkE.nS`, NO `Q * mRep` term), parameterized by
a per-budget early-hit cap `capOf : ℕ → ℕ`. The adversary `adv` enters only through the
tape mean `J3.mean adv (capOf Q) ...`. -/
def WinBillJ8 (capOf : ℕ → ℕ) : Prop :=
  ∀ (adv : Adversary Sizes69) (Q : ℕ), Q_MIN ≤ Q → Q ≤ 2 ^ 127 →
    BIAS *
      (((mean adv (capOf Q) fun w raw z =>
          PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - hazardJ8 w raw z.base z.early) ^ Q)) +
        ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap (capOf Q) Q + ofQ (1 / 2 ^ 160)) +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366))) +
        ofQ (33 / 10 / 2 ^ 130)) +
      ofQ (1 / 2 ^ 128) ≤ (Q : ℝ≥0∞) / 2 ^ 127

/-- Adversary-free bridge for window tables: discharging the direct tape expectation bound
proves `WinBillJ8 capOf`. -/
theorem winBillJ8_of_tape (capOf : ℕ → ℕ)
    (h : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2 ^ 127 →
      BIAS *
        (((expectedValue ($ᵗ Plant) fun w =>
            expectedValue ($ᵗ CtrTab) fun raw =>
              expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + capOf Q)) fun t =>
                PkE.nS * (Q : ℝ≥0∞) +
                  (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - PkE.nS)) ^ Q)) +
          ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap (capOf Q) Q + ofQ (1 / 2 ^ 160)) +
          ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
            ofQ (1 / 2 ^ 366))) +
          ofQ (33 / 10 / 2 ^ 130)) +
        ofQ (1 / 2 ^ 128) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    WinBillJ8 capOf := by
  intro adv Q hlo hhi
  rw [mean_survival_j8_eq_tape adv Q (capOf Q)]
  exact h Q hlo hhi

/-- J8's window obligation is strictly easier than J7's (`WinBillJ capOf → WinBillJ8 capOf`). -/
theorem winBillJ8_of_winBillJ (capOf : ℕ → ℕ) (h : WinBillJ capOf) : WinBillJ8 capOf := by
  intro adv Q hlo hhi
  exact (add_le_add
    (mul_le_mul' le_rfl (add_le_add (j8_rhs_le_j7_rhs adv Q (capOf Q)) le_rfl))
    le_rfl).trans (h adv Q hlo hhi)

/-- **Headline J8 security theorem (`ideal_secure_j8`)**: security of `idealProgram` under
`WinBillJ8 capOf`, using the J6/J7 four-way budget split:
* `Q < Q_KEYGEN`: `security_below_keygen` (probability `0`),
* `Q_KEYGEN ≤ Q < Q_MIN`: `J6.security_below_two_keygen` (no signing query possible),
* `Q_MIN ≤ Q ≤ 2 ^ 127`: `Red.real_le_det` + `real_survival_bill_j8_cap` + `WinBillJ8 capOf`,
* `Q > 2 ^ 127`: trivial (`Pr ≤ 1 ≤ Q / 2 ^ 127`). -/
theorem ideal_secure_j8 (capOf : ℕ → ℕ) (hW : WinBillJ8 capOf) :
    IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_KEYGEN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q < Q_MIN
  · exact security_below_two_keygen adv Q (Nat.le_of_not_lt h1) h2
  by_cases h3 : Q ≤ 2 ^ 127
  · exact (real_le_det adv Q).trans
      ((add_le_add
        (mul_le_mul' le_rfl (add_le_add (real_survival_bill_j8_cap adv Q (capOf Q) h3) le_rfl))
        le_rfl).trans
        (hW adv Q (Nat.le_of_not_lt h2) h3))
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h3).le

end ShrincsGolfCandidate.J8

namespace ShrincsGolfCandidate.J9

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769 S2769.Scheme S2769.Red
open S2769.SaltCore (Salt)
open PkJ (dK decPrm)
open S2769.Security (cE covL Q_MIN ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono)
open scoped ENNReal

set_option exponentiation.threshold 512

structure Window.MaxFacts (w : Window) : Prop where
  strong : ∀ {S P}, S2769.Security.IsKey S P → KeyW.Sheet.Zm ≤ KeyW.wgt S →
    MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (Match2769.c + w.excess))
  weak : ∀ {S P}, S2769.Security.IsKey S P → KeyW.Sheet.Zw ≤ KeyW.wgt S →
    MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (3 * Match2769.c))

/-- The weak-key max-form estimate used by the full-cap bound also bounds the additive
envelope of J8. Window tables supply this estimate at their own tape length. -/
theorem weak_winJ8 {w : Window} {P : Prm Salt GoodDigest}
    (hMF : MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (3 * Match2769.c)))
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) (Q : ℕ) :
    tapeCost P w.cap Q ≤ 5 * ofQ (Q * w.tapeRate) := by
  refine (expectedValue_mono _ (fun t => J8.j8_term_le_additive (Ycov P covL t) Q)).trans ?_
  rw [ev_const_mul]
  have h := mul_le_mul' (le_refl (Q : ℝ≥0∞)) (hMF.trans (ofQ_mono hw))
  rw [ofQ_mul (by norm_num : (0 : ℚ) ≤ 5)] at h
  rw [ofQ_mul (Nat.cast_nonneg Q), ofQ_nat]
  simpa only [show ofQ 5 = 5 by norm_num [ofQ], mul_left_comm] using h

private theorem tapeCost_le_two (P : Prm Salt GoodDigest) (N Q : ℕ) (hQ : Q ≤ 2 ^ 127) :
    tapeCost P N Q ≤ 2 := by
  have hn : PkE.nS * (Q : ℝ≥0∞) ≤ 1 := by
    rw [J4.nS_eq_div, one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hQ.trans (by decide : 2 ^ 127 ≤ 2 ^ 128)
  refine (expectedValue_mono _ fun t => add_le_add hn
    (tsub_le_self (a := (1 : ℝ≥0∞)) (b := (1 - (max cE (Ycov P covL t) - PkE.nS)) ^ Q))).trans ?_
  rw [ev_const]; norm_num

theorem averageTape {w : Window} (v : w.Valid) (f : w.MaxFacts)
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) {Q : ℕ} (hlo : w.lo ≤ Q) (hhi : Q ≤ w.hi) :
    (expectedValue ($ᵗ Plant) fun a =>
      expectedValue ($ᵗ CtrTab) fun raw => tapeCost (decPrm (dK a raw)) w.cap Q) ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (Q * w.tapeRate) + 2 * ofQ (1 / 2 ^ 160) := by
  let σ : ProbComp (Plant × CtrTab) := do
    let a ← $ᵗ Plant
    let raw ← $ᵗ CtrTab
    pure (a, raw)
  let S := fun x : Plant × CtrTab => KeyW.Security.alive (PkJ.failsOf (wordsOf x.1.sr x.2))
  let P := fun x : Plant × CtrTab => decPrm (dK x.1 x.2)
  have hk (x) : S2769.Security.IsKey (S x) (P x) :=
    PkJ.isKey_penv ⟨x.1, x.2, fun _ => 0, fun _ => 0, fun _ => 0⟩
  obtain ⟨hs, hl⟩ := KeyW.Security.alive_tail σ _ PkJ.failLaw_raw
  have h := KeyW.Security.twoTier_avg σ (fun x => tapeCost (P x) w.cap Q)
    (fun x => KeyW.wgt (S x))
    (fun x h => tapeRate_le_window v (f.strong (hk x) h) hlo)
    (fun x h => weak_winJ8 (f.weak (hk x) h) hw Q)
    (fun x => tapeCost_le_two (P x) _ _ (hhi.trans v.hi_le)) hs hl
  simpa only [σ, expectedValue_bind, expectedValue_pure, P] using h

def tier : ℚ := 1 + 5 * (1 / 2 ^ 24)
def halfRate : ℚ := Match2769.half + 1 / 2 ^ 24 * (3 / 2 * Match2769.c)
def residual : ℚ := 3 * (1 / 2 ^ 160) + 1 / 2 ^ 366 + 33 / 10 / 2 ^ 130
def bias : ℚ := 1 + 1 / 2 ^ 80

def Window.slope (w : Window) : ℚ :=
  tier * (w.tapeRate + w.earlyRate (J7.m2Cap92 w.cap)) + halfRate

/-- Fixed charges are amortized at the lower endpoint of the same window. -/
def Window.Closes (w : Window) : Prop :=
  bias * (w.slope + residual / w.lo) + floorQ / w.lo ≤ 1 / 2 ^ 127

/-- All obligations for a row reduce to rational comparisons and natural endpoint checks. -/
structure Window.Numeric (w : Window) (B : ℚ) : Prop extends w.Valid where
  max_bound : B + CodeW.Sheet.fire ≤ Match2769.c + w.excess
  weak_bound : 3 * Match2769.c ≤ 5 * w.tapeRate
  closing : bias * (w.slope + residual / w.lo) + floorQ / w.lo ≤ 1 / 2 ^ 127

private theorem close_scalar {w : Window} (v : w.Valid) (hc : w.Closes) {Q : ℕ}
    (hlo : w.lo ≤ Q) :
    bias * (Q * w.slope + residual) + floorQ ≤ Q * (1 / 2 ^ 127) := by
  have h0 : (0 : ℚ) < w.lo := by exact_mod_cast v.lo_pos
  have hl : (w.lo : ℚ) ≤ Q := by exact_mod_cast hlo
  have amort (a : ℚ) (ha : 0 ≤ a) : a ≤ Q * (a / w.lo) := by
    rw [mul_div_assoc', le_div_iff₀ h0, mul_comm]; exact mul_le_mul_of_nonneg_right hl ha
  have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg Q)
  calc _ ≤ bias * (Q * w.slope + Q * (residual / w.lo)) + Q * (floorQ / w.lo) := by
              gcongr <;> first | exact amort _ (by norm_num [residual, floorQ]) | norm_num [bias]
       _ = Q * (bias * (w.slope + residual / w.lo) + floorQ / w.lo) := by ring
       _ ≤ _ := h

theorem close_window {w : Window} (v : w.Valid) (f : w.MaxFacts)
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) (hc : w.Closes)
    {Q : ℕ} (hlo : w.lo ≤ Q) (hhi : Q ≤ w.hi) :
    S2795.Red.BIAS *
      ((expectedValue ($ᵗ Plant) fun a => expectedValue ($ᵗ CtrTab) fun r =>
            tapeCost (decPrm (dK a r)) w.cap Q) +
        ((1 + 5 * ofQ (1 / 2 ^ 24)) * J7.earlyStrongCap w.cap Q + ofQ (1 / 2 ^ 160)) +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366)) + ofQ (33 / 10 / 2 ^ 130)) +
      ofQ floorQ ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  have hT := tapeRate_nonneg v
  have hE := earlyRate_nonneg v (J7.m2Cap92_nonneg w.cap)
  have hhalf : 0 ≤ Match2769.half := S2769.Security.numbers.2.1
  have hC : 0 ≤ Match2769.c := KeyW.Security.charges_c.1
  have hp : (0 : ℚ) ≤ 1 / 2 ^ 24 := by positivity
  have htier : 0 ≤ tier := by unfold tier; positivity
  have hh : 0 ≤ halfRate := by unfold halfRate; positivity
  have hs : 0 ≤ w.slope := by unfold Window.slope; positivity
  have hr : 0 ≤ residual := by unfold residual; positivity
  have hb : 0 ≤ bias := by unfold bias; positivity
  have hav := averageTape v f hw hlo hhi
  have hea := earlyCap_le_rate92 v hlo hhi (le_refl _)
  have h := ofQ_mono (close_scalar v hc hlo)
  rw [ofQ_add (by positivity) (by norm_num [floorQ]), ofQ_mul hb, ofQ_add (by positivity) hr,
    ofQ_mul (Nat.cast_nonneg Q), ofQ_nat, ofQ_mul (Nat.cast_nonneg Q), ofQ_nat,
    KeyW.Security.ofQ_pow_inv, ← div_eq_mul_inv] at h
  refine le_trans ?_ h
  have h1 : ofQ (1 : ℚ) = 1 := by simp [ofQ]
  have h2 : ofQ (3 : ℚ) = 3 := by norm_num [ofQ]
  have h5 : ofQ (5 : ℚ) = 5 := by norm_num [ofQ]
  have ht : ofQ tier = 1 + 5 * ofQ (1 / 2 ^ 24) := by
    rw [tier, ofQ_add (by norm_num) (by positivity), ofQ_mul (by norm_num), h1, h5]
  have hbi : S2795.Red.BIAS = ofQ bias := by
    rw [bias, ofQ_add (by norm_num) (by positivity), h1]; rfl
  rw [hbi]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  refine (add_le_add (add_le_add (add_le_add hav
    (add_le_add (mul_le_mul' le_rfl hea) le_rfl)) le_rfl) le_rfl).trans_eq ?_
  rw [Window.slope, ofQ_add (by positivity) hh, ofQ_mul htier, ofQ_add hT hE, ht,
    halfRate, ofQ_add hhalf (by positivity), ofQ_mul hp,
    residual, ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul (by norm_num : (0 : ℚ) ≤ 3), h2,
    ofQ_mul (Nat.cast_nonneg Q), ofQ_mul (Nat.cast_nonneg Q), ofQ_nat]
  ring

/-- The first interval containing the budget supplies the cap. -/
def capOf : List Window → ℕ → ℕ
  | [], _ => 0
  | w :: ws, Q => if w.lo ≤ Q ∧ Q ≤ w.hi then w.cap else capOf ws Q

theorem selected_window (ws : List Window) (Q : ℕ)
    (h : ∃ w ∈ ws, w.lo ≤ Q ∧ Q ≤ w.hi) :
    ∃ w ∈ ws, w.lo ≤ Q ∧ Q ≤ w.hi ∧ capOf ws Q = w.cap := by
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    by_cases hw : w.lo ≤ Q ∧ Q ≤ w.hi
    · exact ⟨w, List.mem_cons_self, hw.1, hw.2, if_pos hw⟩
    · obtain ⟨u, hu, hQ⟩ := h
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (hw hQ).elim
      obtain ⟨a, ha, hl, hh, he⟩ := ih ⟨u, hu, hQ⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, hl, hh, (if_neg hw).trans he⟩

theorem winBillJ8_of_window_facts (ws : List Window)
    (cover : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2 ^ 127 → ∃ w ∈ ws, w.lo ≤ Q ∧ Q ≤ w.hi)
    (rows : ∀ w ∈ ws, w.Valid ∧ w.MaxFacts ∧ 3 * Match2769.c ≤ 5 * w.tapeRate ∧ w.Closes) :
    J8.WinBillJ8 (capOf ws) := by
  apply J8.winBillJ8_of_tape
  intro Q hl hh
  obtain ⟨w, hw, h1, h2, hc⟩ := selected_window ws Q (cover Q hl hh)
  obtain ⟨v, f, weak, close⟩ := rows w hw
  rw [hc]
  exact close_window v f weak close h1 h2

end ShrincsGolfCandidate.J9
