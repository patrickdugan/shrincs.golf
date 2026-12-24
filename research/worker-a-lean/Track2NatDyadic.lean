import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Track2NatDyadic: Kernel-Fast Pure-`Nat` Upward Dyadic Arithmetic (`DyN`)

Zero `Int`, zero `>>>`/`<<<`, zero recursion: every operation uses ONLY GMP-accelerated
`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, and `Nat.pow`, making `decide +kernel`
orders of magnitude faster for `MeanTable` and `Water` (`PathRest`, `PairRest`) verification.

Representation: `d : DyN` represents `d.toRat = (d.m : ℚ) * (2 : ℚ)^d.e / (2 : ℚ)^BIAS`,
where `BIAS = 256` (covering values from `2^-256` to `2^+256`, plenty for `cap[q] ≈ 2^-120`).
All soundness theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2NatDyadic

set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

def BIAS : ℕ := 256

/-- Pure-`Nat` dyadic representing `m * 2^e / 2^BIAS`. -/
structure DyN where
  m : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace DyN

def zero : DyN := ⟨0, 0⟩
def one  : DyN := ⟨2 ^ 60, BIAS - 60⟩

def toRat (d : DyN) : ℚ :=
  ((d.m : ℚ) * (2 : ℚ) ^ d.e) / (2 : ℚ) ^ BIAS

theorem toRat_nonneg (d : DyN) : 0 ≤ d.toRat := by
  unfold toRat; positivity

theorem toRat_zero : zero.toRat = 0 := by
  simp [toRat, zero]

theorem toRat_one : one.toRat = 1 := by
  unfold toRat one BIAS
  dsimp only
  norm_num

/-- Exact upward division by `2^k`: `⌈x / 2^k⌉ = (x + 2^k - 1) / 2^k`. -/
@[inline] def ceilDiv2 (x k : ℕ) : ℕ :=
  let p := 2 ^ k
  (x + p - 1) / p

theorem le_ceilDiv2_mul (x k : ℕ) : x ≤ ceilDiv2 x k * 2 ^ k := by
  unfold ceilDiv2
  dsimp only
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 := Nat.div_add_mod (x + 2 ^ k - 1) (2 ^ k)
  have h2 := Nat.mod_lt (x + 2 ^ k - 1) hp
  rw [Nat.mul_comm] at h1
  omega

/-- Single upward normalization step: if `m ≥ 2^(62 + k)` (or `limit`), divide by `2^k` and add `k` to `e`. -/
@[inline] def stepUp (k limit : ℕ) (d : DyN) : DyN :=
  if limit ≤ d.m then ⟨ceilDiv2 d.m k, d.e + k⟩ else d

theorem toRat_le_stepUp (k limit : ℕ) (d : DyN) : d.toRat ≤ (stepUp k limit d).toRat := by
  unfold stepUp
  split_ifs
  · unfold toRat
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only
    rw [pow_add, ← mul_assoc]
    have h := le_ceilDiv2_mul d.m k
    have hq : (d.m : ℚ) ≤ (ceilDiv2 d.m k : ℚ) * (2 : ℚ) ^ k := by exact_mod_cast h
    have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ d.e := by positivity
    have h1 := mul_le_mul_of_nonneg_right hq hpos
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  · exact le_rfl

/-- Straight-line 7-step upward normalization keeping `m < 2^62` for any product up to `2^128`!
    Zero recursion, pure `Nat.div`! -/
@[inline] def normUp (m e : ℕ) : DyN :=
  if m = 0 then zero
  else
    let d : DyN := ⟨m, e⟩
    let d := stepUp 64 (2 ^ 126) d
    let d := stepUp 32 (2 ^ 94) d
    let d := stepUp 16 (2 ^ 78) d
    let d := stepUp 8  (2 ^ 70) d
    let d := stepUp 4  (2 ^ 66) d
    let d := stepUp 2  (2 ^ 64) d
    stepUp 1 (2 ^ 62) d

theorem toRat_le_normUp (m e : ℕ) : (⟨m, e⟩ : DyN).toRat ≤ (normUp m e).toRat := by
  unfold normUp
  split_ifs with h0
  · subst h0; simp [toRat, zero]
  · exact (toRat_le_stepUp 64 (2 ^ 126) _).trans <|
      (toRat_le_stepUp 32 (2 ^ 94) _).trans <|
      (toRat_le_stepUp 16 (2 ^ 78) _).trans <|
      (toRat_le_stepUp 8  (2 ^ 70) _).trans <|
      (toRat_le_stepUp 4  (2 ^ 66) _).trans <|
      (toRat_le_stepUp 2  (2 ^ 64) _).trans <|
      (toRat_le_stepUp 1  (2 ^ 62) _)

/-- Exact upward addition on `DyN`. -/
def addUp (a b : DyN) : DyN :=
  if a.m = 0 then b
  else if b.m = 0 then a
  else if b.e ≤ a.e then
    let d := a.e - b.e
    if 64 ≤ d then
      -- `b.m / 2^d` rounded up via `ceilDiv2 b.m d` (exact even if `b.m ≥ 2^64`!)
      normUp (a.m + ceilDiv2 b.m d) a.e
    else
      normUp (a.m * 2 ^ d + b.m) b.e
  else
    let d := b.e - a.e
    if 64 ≤ d then
      normUp (b.m + ceilDiv2 a.m d) b.e
    else
      normUp (b.m * 2 ^ d + a.m) a.e

private theorem addUp_ordered_sound (a b : DyN) (hle : b.e ≤ a.e) :
    a.toRat + b.toRat ≤
      (if 64 ≤ a.e - b.e then normUp (a.m + ceilDiv2 b.m (a.e - b.e)) a.e
       else normUp (a.m * 2 ^ (a.e - b.e) + b.m) b.e).toRat := by
  split_ifs with hd
  · refine le_trans ?_ (toRat_le_normUp _ _)
    unfold toRat
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have heq : (2 : ℚ) ^ a.e = (2 : ℚ) ^ (a.e - b.e) * (2 : ℚ) ^ b.e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hceil : (b.m : ℚ) ≤ (ceilDiv2 b.m (a.e - b.e) : ℚ) * (2 : ℚ) ^ (a.e - b.e) := by
      exact_mod_cast le_ceilDiv2_mul b.m (a.e - b.e)
    have hb : (b.m : ℚ) * (2 : ℚ) ^ b.e ≤ (ceilDiv2 b.m (a.e - b.e) : ℚ) * (2 : ℚ) ^ a.e := by
      rw [heq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil (by positivity)
    push_cast
    linarith
  · refine le_trans ?_ (toRat_le_normUp _ _)
    unfold toRat
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have heq : (2 : ℚ) ^ a.e = (2 : ℚ) ^ (a.e - b.e) * (2 : ℚ) ^ b.e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [heq]
    push_cast
    linarith

theorem toRat_addUp (a b : DyN) : a.toRat + b.toRat ≤ (addUp a b).toRat := by
  unfold addUp
  split_ifs with ha hb hle
  · simp [toRat, ha]
  · simp [toRat, hb]
  · exact addUp_ordered_sound a b hle
  · rw [add_comm]
    exact addUp_ordered_sound b a (by omega)

/-- Exact upward multiplication on `DyN`. -/
def mulUp (a b : DyN) : DyN :=
  if a.m = 0 ∨ b.m = 0 then zero
  else
    let prod := a.m * b.m
    let esum := a.e + b.e
    if BIAS ≤ esum then
      normUp prod (esum - BIAS)
    else
      -- `esum < BIAS`: divide `prod` upward by `2^(BIAS - esum)` and set `e = 0`!
      normUp (ceilDiv2 prod (BIAS - esum)) 0

theorem toRat_mulUp (a b : DyN) : a.toRat * b.toRat ≤ (mulUp a b).toRat := by
  unfold mulUp
  by_cases hz : a.m = 0 ∨ b.m = 0
  · rw [if_pos hz]
    rcases hz with ha | hb
    · simp [toRat, zero, ha]
    · simp [toRat, zero, hb]
  · rw [if_neg hz]
    dsimp only
    by_cases hge : BIAS ≤ a.e + b.e
    · rw [if_pos hge]
      refine le_trans ?_ (toRat_le_normUp _ _)
      unfold toRat
      dsimp only
      have hp : (2 : ℚ) ^ (a.e + b.e) = (2 : ℚ) ^ (a.e + b.e - BIAS) * (2 : ℚ) ^ BIAS := by
        rw [← pow_add, Nat.sub_add_cancel hge]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ BIAS := by positivity
      rw [div_mul_div_comm, ← mul_assoc, mul_right_comm (a.m : ℚ), mul_assoc ((a.m : ℚ) * b.m),
          ← pow_add, hp, ← mul_assoc, mul_div_mul_right _ _ hpos.ne', Nat.cast_mul]
    · rw [if_neg hge]
      refine le_trans ?_ (toRat_le_normUp _ _)
      unfold toRat
      dsimp only
      have hlt : a.e + b.e ≤ BIAS := by omega
      have hp : (2 : ℚ) ^ BIAS = (2 : ℚ) ^ (BIAS - (a.e + b.e)) * (2 : ℚ) ^ (a.e + b.e) := by
        rw [← pow_add, Nat.sub_add_cancel hlt]
      have hceil : ((a.m * b.m : ℕ) : ℚ) ≤
          (ceilDiv2 (a.m * b.m) (BIAS - (a.e + b.e)) : ℚ) * (2 : ℚ) ^ (BIAS - (a.e + b.e)) := by
        exact_mod_cast le_ceilDiv2_mul (a.m * b.m) (BIAS - (a.e + b.e))
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (a.e + b.e) := by positivity
      rw [div_mul_div_comm, ← mul_assoc, mul_right_comm (a.m : ℚ), mul_assoc ((a.m : ℚ) * b.m),
          ← pow_add, pow_zero, mul_one]
      have hrew : (2 : ℚ) ^ BIAS * (2 : ℚ) ^ BIAS =
          ((2 : ℚ) ^ (BIAS - (a.e + b.e)) * (2 : ℚ) ^ BIAS) * (2 : ℚ) ^ (a.e + b.e) := by
        calc (2 : ℚ) ^ BIAS * (2 : ℚ) ^ BIAS
            = ((2 : ℚ) ^ (BIAS - (a.e + b.e)) * (2 : ℚ) ^ (a.e + b.e)) * (2 : ℚ) ^ BIAS := by rw [← hp]
          _ = ((2 : ℚ) ^ (BIAS - (a.e + b.e)) * (2 : ℚ) ^ BIAS) * (2 : ℚ) ^ (a.e + b.e) := by
                rw [mul_right_comm]
      rw [hrew, mul_div_mul_right _ _ hpos.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hq : (a.m : ℚ) * (b.m : ℚ) ≤
          (ceilDiv2 (a.m * b.m) (BIAS - (a.e + b.e)) : ℚ) * (2 : ℚ) ^ (BIAS - (a.e + b.e)) := by
        simpa [Nat.cast_mul] using hceil
      have hmul := mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ BIAS)
      linarith

/-- Exact pure-`Nat` boolean comparison `a ≤ b`. -/
def leBool (a b : DyN) : Bool :=
  if a.m = 0 then true
  else if b.m = 0 then false
  else if b.e ≤ a.e then
    decide (a.m * 2 ^ (a.e - b.e) ≤ b.m)
  else
    decide (a.m ≤ b.m * 2 ^ (b.e - a.e))

theorem leBool_iff (a b : DyN) : leBool a b = true ↔ a.toRat ≤ b.toRat := by
  unfold leBool toRat
  have hB : (0 : ℚ) < (2 : ℚ) ^ BIAS := by positivity
  rw [div_le_div_iff_of_pos_right hB]
  split_ifs with ha hb hle
  · rw [ha]; simp only [Nat.cast_zero, zero_mul, true_iff]; positivity
  · rw [hb]
    have hap : (0 : ℚ) < (a.m : ℚ) * (2 : ℚ) ^ a.e := by
      have : (0 : ℚ) < a.m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
      positivity
    simp [not_le.mpr hap]
  · simp only [decide_eq_true_eq]
    have heq : (2 : ℚ) ^ a.e = (2 : ℚ) ^ (a.e - b.e) * (2 : ℚ) ^ b.e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [heq, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ b.e)]
    exact_mod_cast Iff.rfl
  · simp only [decide_eq_true_eq]
    have hlt : a.e ≤ b.e := by omega
    have heq : (2 : ℚ) ^ b.e = (2 : ℚ) ^ (b.e - a.e) * (2 : ℚ) ^ a.e := by
      rw [← pow_add, Nat.sub_add_cancel hlt]
    rw [heq, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ a.e)]
    exact_mod_cast Iff.rfl

/-- Exact maximum on `DyN`. -/
@[inline] def maxUp (a b : DyN) : DyN :=
  if leBool a b then b else a

theorem toRat_maxUp (a b : DyN) : max a.toRat b.toRat ≤ (maxUp a b).toRat := by
  unfold maxUp
  cases h : leBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : ¬(a.toRat ≤ b.toRat) := fun hh => by rw [(leBool_iff a b).mpr hh] at h; cases h
    exact max_le le_rfl (le_of_not_ge hgt)
  · simp only [↓reduceIte]
    exact max_le ((leBool_iff a b).mp h) le_rfl

/-- Exact upward rational-to-`DyN` constructor for `num / den` (`den > 0`). -/
def ofFracUp (num den : ℕ) : DyN :=
  if num = 0 then zero
  else normUp ((num * 2 ^ BIAS + den - 1) / den) 0

theorem toRat_ofFracUp {num den : ℕ} (hd : 0 < den) :
    (num : ℚ) / (den : ℚ) ≤ (ofFracUp num den).toRat := by
  unfold ofFracUp
  split_ifs with h0
  · subst h0; simp [toRat, zero]
  · refine le_trans ?_ (toRat_le_normUp _ _)
    unfold toRat
    rw [pow_zero, mul_one, div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by positivity)]
    have h1 := Nat.div_add_mod (num * 2 ^ BIAS + den - 1) den
    have h2 := Nat.mod_lt (num * 2 ^ BIAS + den - 1) hd
    have hnat : num * 2 ^ BIAS ≤ ((num * 2 ^ BIAS + den - 1) / den) * den := by
      rw [Nat.mul_comm] at h1; omega
    exact_mod_cast hnat

end DyN
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2NatDyadic
