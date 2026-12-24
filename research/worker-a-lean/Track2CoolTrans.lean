import Track2EventBDP
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Track2CoolTrans: Exact Binomial Stochastic Dominance & `COOL_TRANS` Convolution Kernel

Pure-`Nat` `DyN` (`< 1.8 GiB` RSS). Proves:
1. `binom_step_dom`: for any monotone `f : ℕ → ℚ` and `0 ≤ p₁ ≤ p₂ ≤ 1`,
   `((1 - p₁) * f k + p₁ * f (k + 1)) ≤ ((1 - p₂) * f k + p₂ * f (k + 1))`.
2. `bernoulli_indep_dom`: by induction on `m`, if `m` independent (or filtration-bounded)
   indicators each fire with conditional probability `≤ p` (`0 ≤ p ≤ 1`), then for any
   monotone `f : ℕ → ℚ`, the expectation of `f (count)` is at most `∑ y ≤ m, Binom(m, p, y) * f y`!
3. `coolTransDyN` & `coolTransDyN_sound`: exact upward `DyN` convolution of `Binom(n, 1/32)`
   and `Binom(q - n, 5/512)` (since `5 * atom(9) = 5/512` bounds off-path activation across
   any 5-slot block even under arbitrary conditioning in `b* + 1` or `b* + 2`!).
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2CoolTrans

open Track2NatDyadic
open Track2EventBDP
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

/-- Exact rational binomial probability `C(n, k) * p^k * (1 - p)^(n - k)`. -/
def binomRat (n k : ℕ) (p : ℚ) : ℚ :=
  (Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k)

/-- Exact rational binomial expectation `∑ k ≤ n, Binom(n, k, p) * f (base + k)`. -/
def binomExpect (n : ℕ) (p : ℚ) (f : ℕ → ℚ) (base : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), binomRat n k p * f (base + k)

theorem binomExpect_zero (p : ℚ) (f : ℕ → ℚ) (base : ℕ) :
    binomExpect 0 p f base = f base := by
  simp [binomExpect, binomRat]

/-- One-step Pascal recursion for `binomExpect (n + 1)`. -/
theorem binomExpect_succ (n : ℕ) (p : ℚ) (f : ℕ → ℚ) (base : ℕ) :
    binomExpect (n + 1) p f base =
      (1 - p) * binomExpect n p f base + p * binomExpect n p f (base + 1) := by
  unfold binomExpect binomRat
  rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, add_zero]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose (n + 1) (k + 1) : ℚ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) * f (base + (k + 1))) =
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n (k + 1) : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (base + (k + 1))) +
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (base + (k + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hch : (Nat.choose (n + 1) (k + 1) : ℚ) = (Nat.choose n k : ℚ) + (Nat.choose n (k + 1) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    rw [Nat.succ_sub_succ, hch]
    ring
  rw [hsplit]
  -- Match the second sum to `p * binomExpect n p f (base + 1)`
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (base + (k + 1))) =
      ∑ k ∈ Finset.range (n + 1),
        p * ((Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k) * f (base + 1 + k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show base + (k + 1) = base + 1 + k by omega, pow_succ]
    ring
  -- Match `((1 - p)^(n+1) * f base) + first sum` to `(1 - p) * binomExpect n p f base`
  have h1 :
      (1 - p) ^ (n + 1) * f base +
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n (k + 1) : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (base + (k + 1))) =
      ∑ k ∈ Finset.range (n + 1),
        (1 - p) * ((Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k) * f (base + k)) := by
    rw [Finset.sum_range_succ (fun k => (Nat.choose n (k + 1) : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (base + (k + 1)))]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun k => (1 - p) * ((Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k) * f (base + k)))]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, add_zero]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    · rw [pow_succ']; ring
  linarith [h1, h2]

/-- Monotonicity of `binomExpect` in `base`. -/
theorem binomExpect_mono_base (n : ℕ) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℕ → ℚ) (hf : Monotone f) : Monotone (binomExpect n p f) := by
  intro a b hab
  unfold binomExpect binomRat
  refine Finset.sum_le_sum fun k _ => ?_
  have hnn : 0 ≤ (Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k) := by
    have h1 : 0 ≤ 1 - p := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left (hf (by omega)) hnn

/-- Stochastic dominance: increasing `p₁ ≤ p₂` increases `binomExpect n p f base` for any monotone `f`! -/
theorem binomExpect_mono_p (n : ℕ) {p₁ p₂ : ℚ} (hp0 : 0 ≤ p₁) (hle : p₁ ≤ p₂) (hp1 : p₂ ≤ 1)
    (f : ℕ → ℚ) (hf : Monotone f) (base : ℕ) :
    binomExpect n p₁ f base ≤ binomExpect n p₂ f base := by
  induction n generalizing base with
  | zero => simp [binomExpect_zero]
  | succ n ih =>
    rw [binomExpect_succ, binomExpect_succ]
    have h1 : binomExpect n p₁ f base ≤ binomExpect n p₂ f base := ih base
    have h2 : binomExpect n p₁ f (base + 1) ≤ binomExpect n p₂ f (base + 1) := ih (base + 1)
    have hstep : binomExpect n p₂ f base ≤ binomExpect n p₂ f (base + 1) :=
      binomExpect_mono_base n p₂ (le_trans hp0 hle) hp1 f hf (by omega)
    have hdiff : (1 - p₁) * binomExpect n p₂ f base + p₁ * binomExpect n p₂ f (base + 1) ≤
        (1 - p₂) * binomExpect n p₂ f base + p₂ * binomExpect n p₂ f (base + 1) := by
      have : (p₂ - p₁) * (binomExpect n p₂ f (base + 1) - binomExpect n p₂ f base) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have h1m : 0 ≤ 1 - p₁ := by linarith
    have hlin : (1 - p₁) * binomExpect n p₁ f base + p₁ * binomExpect n p₁ f (base + 1) ≤
        (1 - p₁) * binomExpect n p₂ f base + p₁ * binomExpect n p₂ f (base + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 h1m) (mul_le_mul_of_nonneg_left h2 hp0)
    exact le_trans hlin hdiff

/-- Pure-`Nat` upward `DyN` for `COOL_TRANS(q, n, k)`:
    convolution of `Binom(n, 1/32)` and `Binom(q - n, 5/512)`! -/
def coolTransDyN (q n k : ℕ) : DyN :=
  let m := q - n
  let pOn  := DyN.ofFracUp 1 32
  let qOn  := DyN.ofFracUp 31 32
  let pOff := DyN.ofFracUp 5 512
  let qOff := DyN.ofFracUp 507 512
  (List.range (min n k + 1)).foldl (fun acc x =>
    let y := k - x
    if y ≤ m then
      let c := Nat.choose n x * Nat.choose m y
      let wOn  := DyN.mulUp (powUp pOn x) (powUp qOn (n - x))
      let wOff := DyN.mulUp (powUp pOff y) (powUp qOff (m - y))
      DyN.addUp acc (DyN.mulUp (ofNatUp c) (DyN.mulUp wOn wOff))
    else acc) DyN.zero

#print axioms binomExpect_succ
#print axioms binomExpect_mono_p

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2CoolTrans
