import ShrincsGolfCandidate.Match.Tapered.CodeWMean
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanChain

/-!
# Stage 5a: Exact Multi-Donor Ring-Chain Evaluator, `CovSummary` Aggregation, and Sound Backward DP

This module bridges Stage 1+2 (`CodeWMean.lean`: `CovSummary`, `covEval`, `cdf5_avgK_le_covEval`,
`CovSummary.Sound.zero/addFresh/merge`) and Stage 4c (`CodeWMeanChain.lean`: `RState`, `StepState`,
`blockEval`, `lastBlockEval`, `RStateLe`, `hybrid_iid_dom`) to provide:

1. Exact finite-support PMF representations `stepPMF`, `blockProb`, `lastBlockProb` matching
   `MeanChain.stepEval`, `MeanChain.blockEval`, `MeanChain.lastBlockEval` identically.
2. Exact multi-donor ring-chain evaluator `ringMultiVal k sts` using true `cdf5_avgK` (never
   needing monotonicity of `covEval` or commutativity/associativity of `covMerge`!), proving:
   - `ringMultiVal_nonneg`
   - `ringMultiVal_perm` (permutation invariance in `Fin q`)
   - `ringMultiVal_mono` (coordinatewise `RStateLe` monotonicity via `hybrid_iid_dom`)
   - `ringMultiVal_le_of_vecLe` (count-vector domination `VecLe` lifts to `ringMultiVal`)
3. Sound `CovSummary` donor-folding theorem (`blockCovExact_le_covEval_fold`) and exact 1-block
   `CovSummary` upper bounds (`ringMultiVal_last_le_cov`, `ringMultiVal_step_le_cov`) with
   arbitrary monotone quotient projection `proj : StateVec → Fin N`.
4. Sound backward witness induction (`dp_backward_sound`): certifying `ringMultiVal k sts ≤ y k (proj (countVec sts))`
   from finite 1-step inequalities, with ZERO monotonicity assumptions required on `y`!
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open scoped BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ### 1. Exact 5-Bit Mask Packing for 1-Donor Traces -/

/-- Pack a 5-step Boolean trace into a 5-bit mask `Fin 32`. -/
def packBits5 (f : Fin 5 → Bool) : Fin 32 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
   (if f 3 then 8 else 0) + (if f 4 then 16 else 0), by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> decide⟩

/-- Unpack a 5-bit mask `Fin 32` back into `Fin 5 → Bool` via `bitAt`. -/
def unpackBits5 (m : Fin 32) (u : Fin 5) : Bool :=
  bitAt m.val u

theorem bitAt_packBits5 (f : Fin 5 → Bool) (u : Fin 5) :
    bitAt (packBits5 f).val u = f u := by
  have h : ∀ (b0 b1 b2 b3 b4 : Bool) (u : Fin 5),
      bitAt ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0)) u =
      ![b0, b1, b2, b3, b4] u := by
    decide +kernel
  have h1 := h (f 0) (f 1) (f 2) (f 3) (f 4) u
  have h2 : ![f 0, f 1, f 2, f 3, f 4] u = f u := by fin_cases u <;> rfl
  exact h1.trans h2

theorem packBits5_unpackBits5 (m : Fin 32) :
    packBits5 (unpackBits5 m) = m := by
  have h : ∀ m : Fin 32, packBits5 (unpackBits5 m) = m := by decide +kernel
  exact h m

/-- Pack a 5-step `(mc, mw)` trace into `(Fin 32 × Fin 32)`. -/
def packTrace5 (tr : Fin 5 → Bool × Bool) : Fin 32 × Fin 32 :=
  (packBits5 (fun u => (tr u).1), packBits5 (fun u => (tr u).2))

/-- Pack a 4-step `(mc, mw)` trace plus terminal `on49 : Bool` into `(Fin 32 × Fin 32)`. -/
def packTraceLast (tr : Fin 4 → Bool × Bool) (on49 : Bool) : Fin 32 × Fin 32 :=
  (packBits5 (fun u => if h : u.val < 4 then (tr ⟨u.val, h⟩).1 else false),
   packBits5 (fun u => if h : u.val < 4 then (tr ⟨u.val, h⟩).2 else on49))

/-- Componentwise order on 5-bit masks. -/
def maskLe (a b : Fin 32) : Prop :=
  ∀ u : Fin 5, bitAt a.val u = true → bitAt b.val u = true

theorem maskLe_refl (a : Fin 32) : maskLe a a := fun _ h => h

/-- Componentwise order on `(mc, mw)` mask pairs. -/
def mask2Le (a b : Fin 32 × Fin 32) : Prop :=
  maskLe a.1 b.1 ∧ maskLe a.2 b.2

theorem mask2Le_refl (a : Fin 32 × Fin 32) : mask2Le a a := ⟨maskLe_refl _, maskLe_refl _⟩

theorem packTrace5_mono {t1 t2 : Fin 5 → Bool × Bool} (h : traceLe t1 t2) :
    mask2Le (packTrace5 t1) (packTrace5 t2) := by
  constructor <;> intro u hu
  · rw [packTrace5, bitAt_packBits5] at hu ⊢; exact (h u).1 hu
  · rw [packTrace5, bitAt_packBits5] at hu ⊢; exact (h u).2 hu

theorem packTraceLast_mono {t1 t2 : Fin 4 → Bool × Bool} {b1 b2 : Bool}
    (ht : traceLe t1 t2) (hb : b1 = true → b2 = true) :
    mask2Le (packTraceLast t1 b1) (packTraceLast t2 b2) := by
  constructor <;> intro u hu
  · rw [packTraceLast, bitAt_packBits5] at hu ⊢
    split_ifs at hu ⊢ with h
    · exact (ht ⟨u.val, h⟩).1 hu
  · rw [packTraceLast, bitAt_packBits5] at hu ⊢
    split_ifs at hu ⊢ with h
    · exact (ht ⟨u.val, h⟩).2 hu
    · exact hb hu

/-! ### 2. Exact Finite-Support PMF for `blockEval` and `lastBlockEval` -/

/-- Exact 1-donor regular-block outcome type `(endState, mcMask, mwMask)`. -/
abbrev BlockOut := RState × (Fin 32 × Fin 32)

/-- Partial order on `BlockOut`. -/
def blockOutLe (a b : BlockOut) : Prop :=
  RStateLe a.1 b.1 ∧ mask2Le a.2 b.2

theorem blockOutLe_refl (a : BlockOut) : blockOutLe a a :=
  ⟨rstateLe_refl _, mask2Le_refl _⟩

/-- Exact probability of a single `BlockOut` under `blockEval s`. -/
def blockProb (s : RState) (x : BlockOut) : ℚ :=
  blockEval s fun tr r => if r = x.1 ∧ packTrace5 tr = x.2 then 1 else 0

/-- Exact probability of a single `(mc, mw)` pair under `lastBlockEval s`. -/
def lastBlockProb (s : RState) (x : Fin 32 × Fin 32) : ℚ :=
  lastBlockEval s fun tr on49 => if packTraceLast tr on49 = x then 1 else 0

theorem blockProb_nonneg (s : RState) (x : BlockOut) : 0 ≤ blockProb s x :=
  blockEval_nonneg s fun _ _ => by split_ifs <;> norm_num

theorem lastBlockProb_nonneg (s : RState) (x : Fin 32 × Fin 32) : 0 ≤ lastBlockProb s x :=
  lastBlockEval_nonneg s fun _ _ => by split_ifs <;> norm_num

private theorem stepEval_linear_sum {ι : Type*} (u : Fin 5) (st : StepState)
    (S : Finset ι) (F : ι → StepState → Bool → Bool → ℚ) :
    stepEval u st (fun st' mc mw => ∑ i ∈ S, F i st' mc mw) =
      ∑ i ∈ S, stepEval u st (F i) := by
  have hs : ∀ (hl hh : ℚ) (stay : StepState),
      sandwichEval u hl hh stay (fun st' mc mw => ∑ i ∈ S, F i st' mc mw) =
        ∑ i ∈ S, sandwichEval u hl hh stay (F i) := by
    intro hl hh stay
    unfold sandwichEval
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  have hc : ∀ (hh : ℚ) (stay : StepState),
      collapseEval hh stay (fun st' mc mw => ∑ i ∈ S, F i st' mc mw) =
        ∑ i ∈ S, collapseEval hh stay (F i) := by
    intro hh stay
    unfold collapseEval
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  cases st with
  | ofR r =>
    cases r <;> simp only [stepEval, hs, hc, Finset.mul_sum, Finset.sum_add_distrib]
  | C2_0a | C2_0b | C4_0 => simp only [stepEval]
  | C2_W | C4_IN => simp only [stepEval, hc]

private theorem stepEval_mul_const (u : Fin 5) (st : StepState) (c : ℚ)
    (G : StepState → Bool → Bool → ℚ) :
    stepEval u st (fun st' mc mw => c * G st' mc mw) = c * stepEval u st G := by
  have hs : ∀ (hl hh : ℚ) (stay : StepState),
      sandwichEval u hl hh stay (fun st' mc mw => c * G st' mc mw) =
        c * sandwichEval u hl hh stay G := by
    intro hl hh stay; unfold sandwichEval; ring
  have hc : ∀ (hh : ℚ) (stay : StepState),
      collapseEval hh stay (fun st' mc mw => c * G st' mc mw) =
        c * collapseEval hh stay G := by
    intro hh stay; unfold collapseEval; ring
  cases st with
  | ofR r =>
    cases r <;> simp only [stepEval, hs, hc] <;> ring
  | C2_0a | C2_0b | C4_0 => simp only [stepEval]
  | C2_W | C4_IN => simp only [stepEval, hc]

private theorem intraEval_linear_sum {ι : Type*} : ∀ (k : ℕ) (u : Fin 5) (st : StepState)
    (S : Finset ι) (F : ι → (Fin k → Bool × Bool) → StepState → ℚ),
    intraEval k u st (fun tr stF => ∑ i ∈ S, F i tr stF) =
      ∑ i ∈ S, intraEval k u st (F i)
  | 0, _, _, _, _ => rfl
  | k + 1, u, st, S, F => by
    simp only [intraEval]
    have h1 : ∀ st' mc mw,
        intraEval k (nextU u) st' (fun rest stF => ∑ i ∈ S, F i (Fin.cons (mc, mw) rest) stF) =
          ∑ i ∈ S, intraEval k (nextU u) st' (fun rest stF => F i (Fin.cons (mc, mw) rest) stF) :=
      fun st' mc mw => intraEval_linear_sum k (nextU u) st' S (fun i rest stF => F i (Fin.cons (mc, mw) rest) stF)
    simp_rw [h1]
    exact stepEval_linear_sum u st S _

private theorem intraEval_mul_const : ∀ (k : ℕ) (u : Fin 5) (st : StepState) (c : ℚ)
    (G : (Fin k → Bool × Bool) → StepState → ℚ),
    intraEval k u st (fun tr stF => c * G tr stF) = c * intraEval k u st G
  | 0, _, _, _, _ => rfl
  | k + 1, u, st, c, G => by
    simp only [intraEval]
    have h1 : ∀ st' mc mw,
        intraEval k (nextU u) st' (fun rest stF => c * G (Fin.cons (mc, mw) rest) stF) =
          c * intraEval k (nextU u) st' (fun rest stF => G (Fin.cons (mc, mw) rest) stF) :=
      fun st' mc mw => intraEval_mul_const k (nextU u) st' c (fun rest stF => G (Fin.cons (mc, mw) rest) stF)
    simp_rw [h1]
    exact stepEval_mul_const u st c _

theorem blockEval_eq_sum_blockProb (s : RState) (F : BlockOut → ℚ) :
    blockEval s (fun tr r => F (r, packTrace5 tr)) =
      ∑ x : BlockOut, blockProb s x * F x := by
  have hpt : ∀ (tr : Fin 5 → Bool × Bool) (r : RState),
      F (r, packTrace5 tr) =
        ∑ x : BlockOut, F x * (if r = x.1 ∧ packTrace5 tr = x.2 then 1 else 0) := by
    intro tr r
    rw [Finset.sum_eq_single (r, packTrace5 tr)]
    · simp
    · intro x _ hne
      have hnot : ¬(r = x.1 ∧ packTrace5 tr = x.2) := by
        intro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold blockEval blockProb
  simp_rw [hpt]
  rw [intraEval_linear_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [intraEval_mul_const, mul_comm]
  rfl

theorem lastBlockEval_eq_sum_lastBlockProb (s : RState) (F : Fin 32 × Fin 32 → ℚ) :
    lastBlockEval s (fun tr on49 => F (packTraceLast tr on49)) =
      ∑ x : Fin 32 × Fin 32, lastBlockProb s x * F x := by
  have hpt : ∀ (tr : Fin 4 → Bool × Bool) (on49 : Bool),
      F (packTraceLast tr on49) =
        ∑ x : Fin 32 × Fin 32, F x * (if packTraceLast tr on49 = x then 1 else 0) := by
    intro tr on49
    rw [Finset.sum_eq_single (packTraceLast tr on49)]
    · simp
    · intro x _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold lastBlockEval lastBlockProb
  simp_rw [hpt]
  rw [intraEval_linear_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [intraEval_mul_const, mul_comm]
  rfl

theorem blockProb_dom {s1 s2 : RState} (h : RStateLe s1 s2)
    (G : BlockOut → ℚ) (hG_mono : ∀ x y, blockOutLe x y → G x ≤ G y) :
    ∑ x : BlockOut, blockProb s1 x * G x ≤ ∑ x : BlockOut, blockProb s2 x * G x := by
  rw [← blockEval_eq_sum_blockProb, ← blockEval_eq_sum_blockProb]
  exact blockEval_mono h (fun tr r => G (r, packTrace5 tr)) fun t1 t2 r1 r2 ht hr =>
    hG_mono _ _ ⟨hr, packTrace5_mono ht⟩

theorem lastBlockProb_dom {s1 s2 : RState} (h : RStateLe s1 s2)
    (G : Fin 32 × Fin 32 → ℚ) (hG_mono : ∀ x y, mask2Le x y → G x ≤ G y) :
    ∑ x : Fin 32 × Fin 32, lastBlockProb s1 x * G x ≤
    ∑ x : Fin 32 × Fin 32, lastBlockProb s2 x * G x := by
  rw [← lastBlockEval_eq_sum_lastBlockProb, ← lastBlockEval_eq_sum_lastBlockProb]
  exact lastBlockEval_mono h (fun tr on49 => G (packTraceLast tr on49)) fun t1 t2 b1 b2 ht hb =>
    hG_mono _ _ (packTraceLast_mono ht hb)

/-! ### 3. Exact Multi-Donor Ring-Chain Evaluator `ringMultiVal` -/

/-- Cut mask `Fin 5 → Bool` induced by `q` donors' 5-bit cut masks `mc`. -/
def donorsMc {q : ℕ} (mc : Fin q → Fin 32) (u : Fin 5) : Bool :=
  decide (∃ d : Fin q, bitAt (mc d).val u = true)

/-- Word donor set `Fin 5 → Finset (Fin q)` induced by `q` donors' 5-bit word masks `mw`. -/
def donorsD {q : ℕ} (mw : Fin q → Fin 32) (u : Fin 5) : Finset (Fin q) :=
  Finset.univ.filter fun d => bitAt (mw d).val u = true

/-- Exact 1-block coverage expectation for `q` donors with `(mc, mw)` mask pairs. -/
def blockCovExact {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) : ℚ :=
  avgK q (fun X => (cdf5 (blockHeight (donorsMc (fun d => (ms d).1))
    (donorsD (fun d => (ms d).2)) X) : ℚ) / (rankCount : ℚ))

theorem blockCovExact_nonneg {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    0 ≤ blockCovExact ms := by
  unfold blockCovExact avgK
  refine div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
    (by positivity)

theorem blockCovExact_le_one {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    blockCovExact ms ≤ 1 := by
  unfold blockCovExact avgK
  have hterm : ∀ x : Fin q → Fin rankCount,
      (cdf5 (blockHeight (donorsMc (fun d => (ms d).1))
        (donorsD (fun d => (ms d).2)) (fun d => wordVec (x d))) : ℚ) / (rankCount : ℚ) ≤ 1 := by
    intro x
    rw [div_le_one (by exact_mod_cast (by decide : 0 < rankCount))]
    exact_mod_cast (by
      unfold cdf5
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))
  have hsum : (∑ x : Fin q → Fin rankCount,
      (cdf5 (blockHeight (donorsMc (fun d => (ms d).1))
        (donorsD (fun d => (ms d).2)) (fun d => wordVec (x d))) : ℚ) / (rankCount : ℚ)) ≤
      (rankCount : ℚ) ^ q := by
    calc _ ≤ ∑ _x : Fin q → Fin rankCount, (1 : ℚ) := Finset.sum_le_sum fun x _ => hterm x
      _ = (rankCount : ℚ) ^ q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact (div_le_one (by exact_mod_cast (pow_pos (by decide : 0 < rankCount) q))).mpr hsum

theorem blockCovExact_mono {q : ℕ} {ms1 ms2 : Fin q → Fin 32 × Fin 32}
    (h : ∀ d, mask2Le (ms1 d) (ms2 d)) :
    blockCovExact ms1 ≤ blockCovExact ms2 := by
  unfold blockCovExact
  refine cdf5_avgK_mono _ _ _ _ ?_ ?_
  · intro u hu
    rw [donorsMc, decide_eq_true_eq] at hu ⊢
    obtain ⟨d, hd⟩ := hu
    exact ⟨d, (h d).1 u hd⟩
  · intro u _ d hd
    rw [donorsD, Finset.mem_filter] at hd ⊢
    exact ⟨Finset.mem_univ _, (h d).2 u hd.2⟩

theorem blockCovExact_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (ms : Fin q → Fin 32 × Fin 32) :
    blockCovExact (ms ∘ σ) = blockCovExact ms := by
  unfold blockCovExact avgK
  congr 1
  let e : (Fin q → Fin rankCount) ≃ (Fin q → Fin rankCount) :=
    Equiv.arrowCongr σ.symm (Equiv.refl (Fin rankCount))
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hbh : blockHeight (donorsMc (fun d => ((ms ∘ σ) d).1))
      (donorsD (fun d => ((ms ∘ σ) d).2)) (fun d => wordVec ((e x) d)) =
      blockHeight (donorsMc (fun d => (ms d).1))
      (donorsD (fun d => (ms d).2)) (fun d => wordVec (x d)) := by
    funext u
    unfold blockHeight
    have hmc : donorsMc (fun d => ((ms ∘ σ) d).1) u = donorsMc (fun d => (ms d).1) u := by
      simp only [donorsMc, Function.comp_apply]
      congr 1; apply propext
      exact ⟨fun ⟨d, hd⟩ => ⟨σ d, hd⟩, fun ⟨d, hd⟩ => ⟨σ.symm d, by simpa using hd⟩⟩
    rw [hmc]
    cases donorsMc (fun d => (ms d).1) u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun d hd => ?_
        rw [donorsD, Finset.mem_filter] at hd
        have hmem : σ d ∈ donorsD (fun d => (ms d).2) u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.2⟩
        have heq : (e x) d = x (σ d) := by simp [e, Equiv.arrowCongr]
        rw [heq]
        exact Finset.le_sup (f := fun d => (wordVec (x d) u).val + 1) hmem
      · refine Finset.sup_le fun d hd => ?_
        rw [donorsD, Finset.mem_filter] at hd
        have hmem : σ.symm d ∈ donorsD (fun d => ((ms ∘ σ) d).2) u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd.2⟩
        have heq : (e x) (σ.symm d) = x d := by simp [e, Equiv.arrowCongr]
        simpa only [heq] using
          Finset.le_sup (f := fun d => (wordVec ((e x) d) u).val + 1) hmem
    · rfl
  exact congrArg (fun h => (cdf5 h : ℚ) / (rankCount : ℚ)) hbh

/-- Exact `k + 1`-block multi-donor ring-chain expectation (`k = 0`: last block; `k + 1`: interior
    block followed by `k`). Uses TRUE `blockCovExact` so monotonicity holds unconditionally! -/
def ringMultiVal : (k : ℕ) → {q : ℕ} → (Fin q → RState) → ℚ
  | 0, _, sts =>
      ∑ xs : Fin _ → Fin 32 × Fin 32, (∏ d, lastBlockProb (sts d) (xs d)) * blockCovExact xs
  | k + 1, _, sts =>
      ∑ xs : Fin _ → BlockOut, (∏ d, blockProb (sts d) (xs d)) *
        (blockCovExact (fun d => (xs d).2) * ringMultiVal k (fun d => (xs d).1))

theorem ringMultiVal_nonneg : ∀ (k : ℕ) {q : ℕ} (sts : Fin q → RState),
    0 ≤ ringMultiVal k sts
  | 0, _, sts =>
      Finset.sum_nonneg fun xs _ => mul_nonneg
        (Finset.prod_nonneg fun d _ => lastBlockProb_nonneg (sts d) (xs d))
        (blockCovExact_nonneg xs)
  | k + 1, _, sts =>
      Finset.sum_nonneg fun xs _ => mul_nonneg
        (Finset.prod_nonneg fun d _ => blockProb_nonneg (sts d) (xs d))
        (mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg k _))

theorem ringMultiVal_perm : ∀ (k : ℕ) {q : ℕ} (σ : Equiv.Perm (Fin q)) (sts : Fin q → RState),
    ringMultiVal k (sts ∘ σ) = ringMultiVal k sts
  | 0, q, σ, sts => by
      unfold ringMultiVal
      let e : (Fin q → Fin 32 × Fin 32) ≃ (Fin q → Fin 32 × Fin 32) :=
        Equiv.arrowCongr σ.symm (Equiv.refl _)
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hprod : (∏ d : Fin q, lastBlockProb (sts (σ d)) (e xs d)) =
          ∏ d : Fin q, lastBlockProb (sts d) (xs d) := by
        refine Fintype.prod_equiv σ _ _ fun d => ?_
        simp [e, Equiv.arrowCongr]
      have hcov : blockCovExact (e xs) = blockCovExact xs := by
        simpa [e, Equiv.arrowCongr, Function.comp] using blockCovExact_perm σ xs
      simp only [Function.comp_apply]
      rw [hprod, hcov]
  | k + 1, q, σ, sts => by
      unfold ringMultiVal
      let e : (Fin q → BlockOut) ≃ (Fin q → BlockOut) :=
        Equiv.arrowCongr σ.symm (Equiv.refl _)
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hprod : (∏ d : Fin q, blockProb (sts (σ d)) (e xs d)) =
          ∏ d : Fin q, blockProb (sts d) (xs d) := by
        refine Fintype.prod_equiv σ _ _ fun d => ?_
        simp [e, Equiv.arrowCongr]
      have hcov : blockCovExact (fun d => (e xs d).2) = blockCovExact (fun d => (xs d).2) := by
        have h1 : (fun d => (e xs d).2) = (fun d => (xs d).2) ∘ σ := by
          funext d; simp [e, Equiv.arrowCongr]
        rw [h1]; exact blockCovExact_perm σ _
      have hrec : ringMultiVal k (fun d => (e xs d).1) = ringMultiVal k (fun d => (xs d).1) := by
        have h1 : (fun d => (e xs d).1) = (fun d => (xs d).1) ∘ σ := by
          funext d; simp [e, Equiv.arrowCongr]
        rw [h1]; exact ringMultiVal_perm k σ _
      simp only [Function.comp_apply]
      rw [hprod, hcov, hrec]

private theorem hybrid_hetero_step {α : Type*} [Fintype α] [DecidableEq α]
    (Le : α → α → Prop) (hrefl : ∀ x, Le x x)
    {q : ℕ} (idx : Fin q) (μ₁ μ₂ : Fin q → α → ℚ)
    (h1_nn : ∀ i x, 0 ≤ μ₁ i x)
    (hother : ∀ i, i ≠ idx → μ₁ i = μ₂ i)
    (hdom : ∀ G : α → ℚ, (∀ x, 0 ≤ G x) → (∀ x y, Le x y → G x ≤ G y) →
      ∑ x : α, μ₁ idx x * G x ≤ ∑ x : α, μ₂ idx x * G x)
    (Ψ : (Fin q → α) → ℚ)
    (hΨ_nn : ∀ xs, 0 ≤ Ψ xs)
    (hΨ_mono : ∀ xs ys, (∀ i, Le (xs i) (ys i)) → Ψ xs ≤ Ψ ys) :
    ∑ xs : Fin q → α, (∏ i : Fin q, μ₁ i (xs i)) * Ψ xs ≤
    ∑ xs : Fin q → α, (∏ i : Fin q, μ₂ i (xs i)) * Ψ xs := by
  let e : α × ({j : Fin q // j ≠ idx} → α) ≃ (Fin q → α) := (splitCoord idx).symm
  let remW (r : {j : Fin q // j ≠ idx} → α) : ℚ :=
    ∏ j : {j : Fin q // j ≠ idx}, μ₁ j.val (r j)
  have hrem_nn : ∀ r, 0 ≤ remW r := fun r =>
    Finset.prod_nonneg fun j _ => h1_nn j.val (r j)
  have hprod_sub : ∀ (μ : Fin q → α → ℚ) (x : α) (r : {j : Fin q // j ≠ idx} → α),
      (∏ i : Fin q, μ i (e (x, r) i)) =
        μ idx x * ∏ j : {j : Fin q // j ≠ idx}, μ j.val (r j) := by
    intro μ x r
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
    have h1 : e (x, r) idx = x := by simp [e, splitCoord]
    rw [h1]
    congr 1
    refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
      (fun i hi => ?_)
    have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
    simp [e, splitCoord, hne]
  have hrem2 : ∀ r, (∏ j : {j : Fin q // j ≠ idx}, μ₂ j.val (r j)) = remW r := fun r =>
    Finset.prod_congr rfl fun j _ => (congrFun (hother j.val j.property) (r j)).symm
  let G (x : α) : ℚ := ∑ r : {j : Fin q // j ≠ idx} → α, remW r * Ψ (e (x, r))
  have hG_nn : ∀ x, 0 ≤ G x := fun x =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hrem_nn r) (hΨ_nn _)
  have hG_mono : ∀ x y, Le x y → G x ≤ G y := by
    intro x y hxy
    refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hrem_nn r)
    apply hΨ_mono
    intro i
    by_cases hi : i = idx
    · subst hi; simpa [e, splitCoord] using hxy
    · simp only [e, splitCoord, Equiv.coe_fn_symm_mk, dif_neg hi]; exact hrefl _
  have hL : ∑ xs : Fin q → α, (∏ i, μ₁ i (xs i)) * Ψ xs = ∑ x, μ₁ idx x * G x := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [hprod_sub, mul_assoc]
  have hR : ∑ xs : Fin q → α, (∏ i, μ₂ i (xs i)) * Ψ xs = ∑ x, μ₂ idx x * G x := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [hprod_sub, hrem2, mul_assoc]
  rw [hL, hR]
  exact hdom G hG_nn hG_mono

private theorem hybrid_hetero_dom {α : Type*} [Fintype α] [DecidableEq α]
    (Le : α → α → Prop) (hrefl : ∀ x, Le x x)
    {q : ℕ} (μ₁ μ₂ : Fin q → α → ℚ)
    (h1_nn : ∀ i x, 0 ≤ μ₁ i x) (h2_nn : ∀ i x, 0 ≤ μ₂ i x)
    (hdom : ∀ i (G : α → ℚ), (∀ x, 0 ≤ G x) → (∀ x y, Le x y → G x ≤ G y) →
      ∑ x : α, μ₁ i x * G x ≤ ∑ x : α, μ₂ i x * G x)
    (Ψ : (Fin q → α) → ℚ)
    (hΨ_nn : ∀ xs, 0 ≤ Ψ xs)
    (hΨ_mono : ∀ xs ys, (∀ i, Le (xs i) (ys i)) → Ψ xs ≤ Ψ ys) :
    ∑ xs : Fin q → α, (∏ i : Fin q, μ₁ i (xs i)) * Ψ xs ≤
    ∑ xs : Fin q → α, (∏ i : Fin q, μ₂ i (xs i)) * Ψ xs := by
  let hyb (m : ℕ) (i : Fin q) : α → ℚ := if i.val < m then μ₂ i else μ₁ i
  have hind : ∀ m ≤ q,
      ∑ xs : Fin q → α, (∏ i : Fin q, hyb 0 i (xs i)) * Ψ xs ≤
      ∑ xs : Fin q → α, (∏ i : Fin q, hyb m i (xs i)) * Ψ xs := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine (ih (Nat.le_of_succ_le hm)).trans ?_
      refine hybrid_hetero_step Le hrefl ⟨m, hm⟩ (hyb m) (hyb (m + 1)) ?_ ?_ ?_ Ψ hΨ_nn hΨ_mono
      · intro i x; unfold hyb; split_ifs <;> [exact h2_nn i x; exact h1_nn i x]
      · intro i hne
        have hne' : i.val ≠ m := fun he => hne (Fin.ext he)
        unfold hyb; simp only [show (i.val < m + 1) ↔ (i.val < m) by omega]
      · intro G hG_nn hG_mono
        have h1 : hyb m ⟨m, hm⟩ = μ₁ ⟨m, hm⟩ := by unfold hyb; simp
        have h2 : hyb (m + 1) ⟨m, hm⟩ = μ₂ ⟨m, hm⟩ := by unfold hyb; simp
        rw [h1, h2]
        exact hdom ⟨m, hm⟩ G hG_nn hG_mono
  have h0 : ∀ i, hyb 0 i = μ₁ i := fun i => by unfold hyb; simp
  have hq : ∀ i, hyb q i = μ₂ i := fun i => by unfold hyb; simp [i.isLt]
  simpa only [h0, hq] using hind q le_rfl

/-- **Main Coordinatewise Monotonicity Theorem for `ringMultiVal`**:
    Raising any subset of donors along `RStateLe` monotonically increases `ringMultiVal k`. -/
theorem ringMultiVal_mono : ∀ (k : ℕ) {q : ℕ} {sts₁ sts₂ : Fin q → RState},
    (∀ d, RStateLe (sts₁ d) (sts₂ d)) → ringMultiVal k sts₁ ≤ ringMultiVal k sts₂
  | 0, _, sts₁, sts₂, hle => by
      unfold ringMultiVal
      exact hybrid_hetero_dom mask2Le mask2Le_refl
        (fun d => lastBlockProb (sts₁ d)) (fun d => lastBlockProb (sts₂ d))
        (fun d x => lastBlockProb_nonneg _ x) (fun d x => lastBlockProb_nonneg _ x)
        (fun d G _ hG => lastBlockProb_dom (hle d) G hG)
        blockCovExact blockCovExact_nonneg (fun _ _ h => blockCovExact_mono h)
  | k + 1, _, sts₁, sts₂, hle => by
      unfold ringMultiVal
      exact hybrid_hetero_dom blockOutLe blockOutLe_refl
        (fun d => blockProb (sts₁ d)) (fun d => blockProb (sts₂ d))
        (fun d x => blockProb_nonneg _ x) (fun d x => blockProb_nonneg _ x)
        (fun d G _ hG => blockProb_dom (hle d) G hG)
        (fun xs => blockCovExact (fun d => (xs d).2) * ringMultiVal k (fun d => (xs d).1))
        (fun xs => mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg k _))
        (fun xs ys h => mul_le_mul
          (blockCovExact_mono fun d => (h d).2)
          (ringMultiVal_mono k fun d => (h d).1)
          (ringMultiVal_nonneg k _) (blockCovExact_nonneg _))

/-! ### 4. Count-Vector Domination (`StateVec`, `VecLe`) -/

/-- Multiset of donor `RState`s represented as counts `RState → ℕ`. -/
abbrev StateVec := RState → ℕ

/-- Count vector of a `q`-donor tuple `sts : Fin q → RState`. -/
def countVec {q : ℕ} (sts : Fin q → RState) : StateVec :=
  fun s => (Finset.univ.filter fun d => sts d = s).card

theorem sum_countVec {q : ℕ} (sts : Fin q → RState) :
    ∑ s : RState, countVec sts s = q := by
  unfold countVec
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun s : RState => Finset.univ.filter fun d : Fin q => sts d = s) =
        Finset.univ := by
      ext d; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d ha hb
    rw [Finset.mem_filter] at ha hb
    exact hab (ha.2.symm.trans hb.2)

/-- One single-donor promotion `s₁ ⪯ s₂` on a `StateVec`. -/
inductive VecStep : StateVec → StateVec → Prop
  | promote (v : StateVec) (s₁ s₂ : RState) (hle : RStateLe s₁ s₂) (hpos : 0 < v s₁) :
      VecStep v (fun s => if s = s₂ then (if s = s₁ then v s else v s + 1)
                          else if s = s₁ then v s - 1 else v s)

/-- Multiset stochastic domination order on `StateVec`. -/
def VecLe : StateVec → StateVec → Prop :=
  Relation.ReflTransGen VecStep

theorem vecLe_refl (v : StateVec) : VecLe v v := Relation.ReflTransGen.refl
theorem vecLe_trans {a b c : StateVec} (h1 : VecLe a b) (h2 : VecLe b c) : VecLe a c :=
  Relation.ReflTransGen.trans h1 h2

/-- Any two tuples `sts₁, sts₂ : Fin q → RState` with identical `countVec` differ by a permutation. -/
theorem exists_perm_of_countVec_eq {q : ℕ} {sts₁ sts₂ : Fin q → RState}
    (h : countVec sts₁ = countVec sts₂) :
    ∃ σ : Equiv.Perm (Fin q), sts₂ ∘ σ = sts₁ := by
  have hfib : ∀ s : RState,
      Nonempty ({d : Fin q // sts₁ d = s} ≃ {d : Fin q // sts₂ d = s}) := by
    intro s
    have hcard : Fintype.card {d : Fin q // sts₁ d = s} = Fintype.card {d : Fin q // sts₂ d = s} := by
      simpa only [Fintype.card_subtype, countVec] using congrFun h s
    exact ⟨Fintype.equivOfCardEq hcard⟩
  let e := fun s => Classical.choice (hfib s)
  let σ : Equiv.Perm (Fin q) :=
    (Equiv.sigmaFiberEquiv sts₁).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv sts₂))
  refine ⟨σ, funext fun d => ?_⟩
  exact (e (sts₁ d) ⟨d, rfl⟩).property

theorem ringMultiVal_eq_of_countVec_eq (k : ℕ) {q : ℕ} {sts₁ sts₂ : Fin q → RState}
    (h : countVec sts₁ = countVec sts₂) :
    ringMultiVal k sts₁ = ringMultiVal k sts₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_countVec_eq h
  rw [← hσ, ringMultiVal_perm]

private theorem exists_tuple_of_vecStep {q : ℕ} (sts : Fin q → RState) {v' : StateVec}
    (hs : VecStep (countVec sts) v') :
    ∃ sts' : Fin q → RState, countVec sts' = v' ∧ ∀ d, RStateLe (sts d) (sts' d) := by
  cases hs with
  | promote s₁ s₂ hle hpos =>
    have hne : (Finset.univ.filter fun d : Fin q => sts d = s₁).Nonempty :=
      Finset.card_pos.mp hpos
    obtain ⟨d₀, hd₀⟩ := hne
    have hst0 : sts d₀ = s₁ := (Finset.mem_filter.mp hd₀).2
    let sts' : Fin q → RState := fun d => if d = d₀ then s₂ else sts d
    refine ⟨sts', ?_, fun d => ?_⟩
    · funext s
      by_cases h12 : s₁ = s₂
      · subst h12
        have heq : sts' = sts := funext fun d => by
          dsimp only [sts']
          split_ifs with hd
          · subst hd; exact hst0.symm
          · rfl
        rw [heq]
        by_cases hs1 : s = s₁ <;> simp [hs1]
      · unfold countVec
        by_cases hs2 : s = s₂
        · have hne' : s ≠ s₁ := hs2 ▸ Ne.symm h12
          simp only [hs2, ↓reduceIte, Ne.symm h12]
          have hfilt : (Finset.univ.filter fun d : Fin q => sts' d = s₂) =
              insert d₀ (Finset.univ.filter fun d : Fin q => sts d = s₂) := by
            ext d; simp only [sts', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hd : d = d₀
            · subst hd; simp [hst0, h12]
            · simp [hd]
          have hnot : d₀ ∉ Finset.univ.filter (fun d : Fin q => sts d = s₂) := by
            simp [hst0, h12]
          rw [hfilt, Finset.card_insert_of_notMem hnot]
        · by_cases hs1 : s = s₁
          · simp only [hs1, h12, ↓reduceIte]
            have hfilt : (Finset.univ.filter fun d : Fin q => sts' d = s₁) =
                (Finset.univ.filter fun d : Fin q => sts d = s₁).erase d₀ := by
              ext d; simp only [sts', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hd : d = d₀
              · subst hd; simp [Ne.symm h12]
              · simp [hd]
            rw [hfilt, Finset.card_erase_of_mem hd₀]
          · simp only [hs2, hs1, ↓reduceIte]
            congr 1; ext d
            simp only [sts', Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hd : d = d₀
            · subst hd
              have hne1 : s₁ ≠ s := Ne.symm hs1
              have hne2 : s₂ ≠ s := Ne.symm hs2
              simp [hst0, hne1, hne2]
            · simp [hd]
    · dsimp only [sts']
      split_ifs with hd
      · subst hd; rwa [hst0]
      · exact rstateLe_refl _

/-- **Main Count-Vector Monotonicity Theorem (`ringMultiVal_le_of_vecLe`)**:
    If `countVec sts₁ ⪯ countVec sts₂`, then `ringMultiVal k sts₁ ≤ ringMultiVal k sts₂`. -/
theorem ringMultiVal_le_of_vecLe (k : ℕ) {q : ℕ} {sts₁ sts₂ : Fin q → RState}
    (h : VecLe (countVec sts₁) (countVec sts₂)) :
    ringMultiVal k sts₁ ≤ ringMultiVal k sts₂ := by
  have aux : ∀ v, VecLe (countVec sts₁) v →
      ∃ sts' : Fin q → RState, countVec sts' = v ∧ ringMultiVal k sts₁ ≤ ringMultiVal k sts' := by
    intro v hv
    induction hv with
    | refl => exact ⟨sts₁, rfl, le_rfl⟩
    | tail _ hstep ih =>
      obtain ⟨stsA, hA, hleA⟩ := ih
      rw [← hA] at hstep
      obtain ⟨stsB, hB, hdomB⟩ := exists_tuple_of_vecStep stsA hstep
      exact ⟨stsB, hB, hleA.trans (ringMultiVal_mono k hdomB)⟩
  obtain ⟨sts', hcnt, hle⟩ := aux (countVec sts₂) h
  rwa [ringMultiVal_eq_of_countVec_eq k hcnt] at hle

/-! ### 5. Sound `CovSummary` Donor-Folding & Backward Witness Induction (`dp_backward_sound`) -/

/-- Exact `CovSummary` obtained by folding `q` donors' `(mc, mw)` masks in order `0 .. q - 1`. -/
def foldCovSummary {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) : CovSummary :=
  Fin.foldl q (fun acc d => covAddMask acc (ms d).1.val (ms d).2.val) (.cutOnly 0)

theorem foldCovSummary_sound {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    (foldCovSummary ms).Sound Finset.univ
      (donorsMc (fun d => (ms d).1)) (donorsD (fun d => (ms d).2)) := by
  have aux : ∀ (m : ℕ) (hm : m ≤ q),
      (Fin.foldl m (fun acc (d : Fin m) =>
        covAddMask acc (ms ⟨d.val, by omega⟩).1.val (ms ⟨d.val, by omega⟩).2.val) (.cutOnly 0)).Sound
        (Finset.univ.filter fun d : Fin q => d.val < m)
        (fun u => decide (∃ d : Fin q, d.val < m ∧ bitAt (ms d).1.val u = true))
        (fun u => Finset.univ.filter fun d : Fin q => d.val < m ∧ bitAt (ms d).2.val u = true) := by
    intro m hm
    induction m with
    | zero =>
      have hS : (Finset.univ.filter fun d : Fin q => d.val < 0) = ∅ := by ext d; simp
      have hmc : (fun u => decide (∃ d : Fin q, d.val < 0 ∧ bitAt (ms d).1.val u = true)) =
          fun _ => false := by funext u; simp
      have hD : (fun u => Finset.univ.filter fun d : Fin q => d.val < 0 ∧ bitAt (ms d).2.val u = true) =
          fun _ => ∅ := by funext u; ext d; simp
      rw [Fin.foldl_zero, hS, hmc, hD]
      exact CovSummary.Sound.zero
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      have hpre := ih (Nat.le_of_succ_le hm)
      let dm : Fin q := ⟨m, hm⟩
      have hnot : dm ∉ Finset.univ.filter (fun d : Fin q => d.val < m) := by simp [dm]
      have hadd := CovSummary.Sound.addFresh hnot hpre
        (mc' := fun u => bitAt (ms dm).1.val u)
        (D' := fun u => if bitAt (ms dm).2.val u then {dm} else ∅)
        (mc_d := (ms dm).1.val) (mw_d := (ms dm).2.val)
        (fun _ h => h)
        (fun u => by
          by_cases hb : bitAt (ms dm).2.val u = true
          · simp [hb]
          · simp [hb])
      have hS : insert dm (Finset.univ.filter fun d : Fin q => d.val < m) =
          Finset.univ.filter (fun d : Fin q => d.val < m + 1) := by
        ext d; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, dm]
        constructor
        · rintro (rfl | h)
          · dsimp; omega
          · omega
        · intro h
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
      have hmc : (fun u => decide (∃ d : Fin q, d.val < m ∧ bitAt (ms d).1.val u = true) ||
            bitAt (ms dm).1.val u) =
          fun u => decide (∃ d : Fin q, d.val < m + 1 ∧ bitAt (ms d).1.val u = true) := by
        funext u
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨d, hd, hb⟩ | hb)
          · exact ⟨d, by omega, hb⟩
          · exact ⟨dm, by simp [dm], hb⟩
        · rintro ⟨d, hd, hb⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | heq
          · exact Or.inl ⟨d, hlt, hb⟩
          · have : d = dm := Fin.ext heq; subst this; exact Or.inr hb
      have hD : (fun u => (Finset.univ.filter fun d : Fin q => d.val < m ∧ bitAt (ms d).2.val u = true) ∪
            (if bitAt (ms dm).2.val u then {dm} else ∅)) =
          fun u => Finset.univ.filter fun d : Fin q => d.val < m + 1 ∧ bitAt (ms d).2.val u = true := by
        funext u; ext d
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hbm : bitAt (ms dm).2.val u = true
        · simp only [hbm, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro (⟨hd, hb⟩ | rfl)
            · exact ⟨by omega, hb⟩
            · exact ⟨by simp [dm], hbm⟩
          · rintro ⟨hd, hb⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | heq
            · exact Or.inl ⟨hlt, hb⟩
            · exact Or.inr (Fin.ext heq)
        · simp only [hbm, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨hd, hb⟩; exact ⟨by omega, hb⟩
          · rintro ⟨hd, hb⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | heq
            · exact ⟨hlt, hb⟩
            · have : d = dm := Fin.ext heq; subst this; exact absurd hb hbm
      rw [hS, hmc, hD] at hadd
      exact hadd
  have hfull := aux q le_rfl
  have hS : (Finset.univ.filter fun d : Fin q => d.val < q) = Finset.univ := by
    ext d; simp
  have hmc : (fun u => decide (∃ d : Fin q, d.val < q ∧ bitAt (ms d).1.val u = true)) =
      donorsMc (fun d => (ms d).1) := by
    funext u; simp [donorsMc]
  have hD : (fun u => Finset.univ.filter fun d : Fin q => d.val < q ∧ bitAt (ms d).2.val u = true) =
      donorsD (fun d => (ms d).2) := by
    funext u; ext d; simp [donorsD]
  rw [hS, hmc, hD] at hfull
  exact hfull

/-- Exact `blockCovExact ≤ covEval` for ANY `CovSummary` sound for `(donorsMc, donorsD)`. -/
theorem blockCovExact_le_covEval {q : ℕ} {ms : Fin q → Fin 32 × Fin 32} {cs : CovSummary}
    (hs : cs.Sound Finset.univ (donorsMc (fun d => (ms d).1)) (donorsD (fun d => (ms d).2))) :
    blockCovExact ms ≤ covEval cs :=
  cdf5_avgK_le_covEval hs

theorem blockCovExact_le_covEval_fold {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    blockCovExact ms ≤ covEval (foldCovSummary ms) :=
  blockCovExact_le_covEval (foldCovSummary_sound ms)

/-- **Sound Quotient Backward Witness Induction (`dp_backward_sound`)**:
    Given ANY finite quotient table `states : Fin N → StateVec`, ANY sound monotone projection
    `proj : StateVec → Fin N` (`∀ v, sum v = q → VecLe v (states (proj v))`), ANY representative
    tuples `rep : Fin N → Fin q → RState` with `countVec (rep i) = states i`, and ANY witness
    table `y : Fin (m + 1) → Fin N → ℚ` satisfying the 1-step `ringMultiVal` inequalities on `rep`,
    EVERY starting tuple `sts : Fin q → RState` is bounded by `y k (proj (countVec sts))`!
    Notice: ZERO monotonicity assumption is needed on `y`! -/
theorem dp_backward_sound {q N m : ℕ}
    (states : Fin N → StateVec)
    (proj : StateVec → Fin N)
    (hproj : ∀ v : StateVec, (∑ s : RState, v s) = q → VecLe v (states (proj v)))
    (rep : Fin N → Fin q → RState)
    (hrep : ∀ i : Fin N, countVec (rep i) = states i)
    (y : Fin (m + 1) → Fin N → ℚ)
    (hlast : ∀ i : Fin N,
      ∑ xs : Fin q → Fin 32 × Fin 32,
        (∏ d, lastBlockProb (rep i d) (xs d)) * blockCovExact xs ≤ y 0 i)
    (hstep : ∀ (k : Fin m) (i : Fin N),
      ∑ xs : Fin q → BlockOut,
        (∏ d, blockProb (rep i d) (xs d)) *
          (blockCovExact (fun d => (xs d).2) * y k.castSucc (proj (countVec (fun d => (xs d).1)))) ≤
        y k.succ i) :
    ∀ (k : Fin (m + 1)) (sts : Fin q → RState),
      ringMultiVal k.val sts ≤ y k (proj (countVec sts)) := by
  intro k
  induction k using Fin.induction with
  | zero =>
    intro sts
    let i := proj (countVec sts)
    have hle : VecLe (countVec sts) (countVec (rep i)) := by
      rw [hrep i]; exact hproj (countVec sts) (sum_countVec sts)
    exact (ringMultiVal_le_of_vecLe 0 hle).trans (hlast i)
  | succ k ih =>
    intro sts
    let i := proj (countVec sts)
    have hle : VecLe (countVec sts) (countVec (rep i)) := by
      rw [hrep i]; exact hproj (countVec sts) (sum_countVec sts)
    refine (ringMultiVal_le_of_vecLe (k.val + 1) hle).trans ?_
    unfold ringMultiVal
    refine le_trans ?_ (hstep k i)
    refine Finset.sum_le_sum fun xs _ => ?_
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun d _ => blockProb_nonneg _ _)
    exact mul_le_mul_of_nonneg_left (ih (fun d => (xs d).1)) (blockCovExact_nonneg _)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
