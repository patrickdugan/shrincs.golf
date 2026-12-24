import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Track 2 Module 1: Exact Upward/Downward Dyadic Arithmetic (`Dy`)

Provides verified kernel-evaluable (`decide +kernel`) exact upward/downward dyadic arithmetic:
- `ceilShift` / `floorShift` with exact `Nat` and `ℚ` inequalities.
- `Dy` (62-bit normalized dyadic `x * 2^e`), supporting `addUp`, `addDn`, `mulUp`, `mulDn`, `subUp`, `maxUp`, `leBool`.
All soundness theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Dyadic

set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

/-! ### 1. Exact `ceilShift` and `floorShift` on `Nat` -/

/-- Exact upward right shift: `⌈x / 2^n⌉`. -/
def ceilShift (x n : Nat) : Nat :=
  if n = 0 then x
  else
    let q := x >>> n
    if q <<< n = x then q else q + 1

/-- Exact downward right shift: `⌊x / 2^n⌋`. -/
def floorShift (x n : Nat) : Nat :=
  x >>> n

theorem shiftRight_mul_le (x n : Nat) : (x >>> n) * 2 ^ n ≤ x := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_mul_le_self x (2 ^ n)

theorem lt_succ_shiftRight_mul (x n : Nat) : x < ((x >>> n) + 1) * 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul, Nat.one_mul]
  have h := Nat.div_add_mod x (2 ^ n)
  have hm := Nat.mod_lt x (Nat.two_pow_pos n)
  rw [Nat.mul_comm] at h
  omega

theorem le_ceilShift_mul (x n : Nat) : x ≤ ceilShift x n * 2 ^ n := by
  unfold ceilShift
  by_cases h0 : n = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (x >>> n) <<< n = x
    · simp only [h1, ↓reduceIte]
      rw [Nat.shiftLeft_eq] at h1; omega
    · simp only [h1, ↓reduceIte]
      exact Nat.le_of_lt (lt_succ_shiftRight_mul x n)

theorem floorShift_mul_le (x n : Nat) : floorShift x n * 2 ^ n ≤ x :=
  shiftRight_mul_le x n

theorem ceilShift_rat_ge (x n : Nat) : (x : ℚ) / (2 : ℚ) ^ n ≤ (ceilShift x n : ℚ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast le_ceilShift_mul x n

theorem floorShift_rat_le (x n : Nat) : (floorShift x n : ℚ) ≤ (x : ℚ) / (2 : ℚ) ^ n := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast floorShift_mul_le x n

/-! ### 2. Exact 62-Bit Normalized Dyadic Numbers (`Dy`) -/

/-- Dyadic rational representing `(x : ℚ) * (2 : ℚ) ^ e`. -/
structure Dy where
  x : Nat
  e : Int
  deriving DecidableEq, Repr

namespace Dy

/-- Exact rational value of a `Dy`. -/
def toRat (d : Dy) : ℚ :=
  (d.x : ℚ) * (2 : ℚ) ^ d.e

def zero : Dy := ⟨0, 0⟩
def one  : Dy := ⟨1 <<< 61, -61⟩

theorem two_zpow_pos (e : Int) : (0 : ℚ) < (2 : ℚ) ^ e :=
  zpow_pos (by norm_num : (0 : ℚ) < 2) e

theorem two_zpow_nonneg (e : Int) : (0 : ℚ) ≤ (2 : ℚ) ^ e :=
  le_of_lt (two_zpow_pos e)

theorem toRat_nonneg (d : Dy) : 0 ≤ d.toRat :=
  mul_nonneg (Nat.cast_nonneg d.x) (two_zpow_nonneg d.e)

theorem toRat_zero : zero.toRat = 0 := by
  simp [zero, toRat]

theorem toRat_one : one.toRat = 1 := by
  have h : (1 <<< 61 : Nat) = 2 ^ 61 := by decide
  rw [toRat, one, h]; norm_num

/-- Compute bit length of a `Nat` (kernel-friendly, `O(log x)` via `Nat.log2`). -/
def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n + 1

/-- Normalize `(v, exp)` upward to at most 62 bits (`x < 2^62`). -/
def normUp (v : Nat) (exp : Int) : Dy :=
  if v = 0 then zero
  else
    let bl := bitLen v
    if bl ≤ 62 then
      let sh := 62 - bl
      ⟨v <<< sh, exp - (sh : Int)⟩
    else
      let sh := bl - 62
      let nx := ceilShift v sh
      if nx ≥ (1 <<< 62) then
        ⟨ceilShift nx 1, exp + (sh : Int) + 1⟩
      else
        ⟨nx, exp + (sh : Int)⟩

/-- Normalize `(v, exp)` downward to at most 62 bits. -/
def normDn (v : Nat) (exp : Int) : Dy :=
  if v = 0 then zero
  else
    let bl := bitLen v
    if bl ≤ 62 then
      let sh := 62 - bl
      ⟨v <<< sh, exp - (sh : Int)⟩
    else
      let sh := bl - 62
      ⟨floorShift v sh, exp + (sh : Int)⟩

theorem zpow_two_sub_nat (e : Int) (k : Nat) :
    (2 : ℚ) ^ (e - (k : Int)) = (2 : ℚ) ^ e / (2 : ℚ) ^ k := by
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

theorem zpow_two_add_nat (e : Int) (k : Nat) :
    (2 : ℚ) ^ (e + (k : Int)) = (2 : ℚ) ^ e * (2 : ℚ) ^ k := by
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

theorem normUp_ge (v : Nat) (exp : Int) :
    (v : ℚ) * (2 : ℚ) ^ exp ≤ (normUp v exp).toRat := by
  unfold normUp
  by_cases hv : v = 0
  · subst hv; simp [toRat_zero]
  · simp only [hv, ↓reduceIte]
    by_cases hbl : bitLen v ≤ 62
    · simp only [hbl, ↓reduceIte, toRat, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [zpow_two_sub_nat, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    · simp only [hbl, ↓reduceIte]
      set sh := bitLen v - 62
      set nx := ceilShift v sh
      have h1 : (v : ℚ) ≤ (nx : ℚ) * (2 : ℚ) ^ sh := by
        exact_mod_cast le_ceilShift_mul v sh
      have hexp : (0 : ℚ) ≤ (2 : ℚ) ^ exp := two_zpow_nonneg exp
      have h2n : (0 : ℚ) ≤ (2 : ℚ) ^ sh := by positivity
      by_cases hge : nx ≥ (1 <<< 62)
      · simp only [hge, ↓reduceIte, toRat]
        have h2 : (nx : ℚ) ≤ (ceilShift nx 1 : ℚ) * (2 : ℚ) ^ (1 : Nat) := by
          exact_mod_cast le_ceilShift_mul nx 1
        have hpow : (2 : ℚ) ^ (exp + (sh : Int) + 1) =
            (2 : ℚ) ^ (1 : Nat) * (2 : ℚ) ^ sh * (2 : ℚ) ^ exp := by
          rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_two_add_nat, zpow_one]; ring
        have h12 : (v : ℚ) ≤ (ceilShift nx 1 : ℚ) * (2 : ℚ) ^ (1 : Nat) * (2 : ℚ) ^ sh := by
          have h2' : (nx : ℚ) * (2 : ℚ) ^ sh ≤ (ceilShift nx 1 : ℚ) * (2 : ℚ) ^ (1 : Nat) * (2 : ℚ) ^ sh :=
            mul_le_mul_of_nonneg_right h2 h2n
          exact h1.trans h2'
        have h3 := mul_le_mul_of_nonneg_right h12 hexp
        rw [hpow]; linarith
      · simp only [hge, ↓reduceIte, toRat]
        rw [zpow_two_add_nat]
        nlinarith

theorem normDn_le (v : Nat) (exp : Int) :
    (normDn v exp).toRat ≤ (v : ℚ) * (2 : ℚ) ^ exp := by
  unfold normDn
  by_cases hv : v = 0
  · subst hv; simp [toRat_zero]
  · simp only [hv, ↓reduceIte]
    by_cases hbl : bitLen v ≤ 62
    · simp only [hbl, ↓reduceIte, toRat, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [zpow_two_sub_nat, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    · simp only [hbl, ↓reduceIte, toRat]
      set sh := bitLen v - 62
      have h1 : (floorShift v sh : ℚ) * (2 : ℚ) ^ sh ≤ (v : ℚ) := by
        exact_mod_cast floorShift_mul_le v sh
      have hexp : (0 : ℚ) ≤ (2 : ℚ) ^ exp := two_zpow_nonneg exp
      rw [zpow_two_add_nat]
      nlinarith

/-- Exact upward dyadic multiplication. -/
def mulUp (a b : Dy) : Dy :=
  if a.x = 0 || b.x = 0 then zero
  else normUp (a.x * b.x) (a.e + b.e)

/-- Exact downward dyadic multiplication. -/
def mulDn (a b : Dy) : Dy :=
  if a.x = 0 || b.x = 0 then zero
  else normDn (a.x * b.x) (a.e + b.e)

theorem toRat_mulUp (a b : Dy) : a.toRat * b.toRat ≤ (mulUp a b).toRat := by
  unfold mulUp
  by_cases h0 : (a.x = 0 || b.x = 0) = true
  · rw [if_pos h0, toRat_zero]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h0
    rcases h0 with ha | hb
    · simp [toRat, ha]
    · simp [toRat, hb]
  · rw [if_neg h0]
    have hm : a.toRat * b.toRat = ((a.x * b.x : Nat) : ℚ) * (2 : ℚ) ^ (a.e + b.e) := by
      simp only [toRat, Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
    rw [hm]
    exact normUp_ge (a.x * b.x) (a.e + b.e)

theorem toRat_mulDn (a b : Dy) : (mulDn a b).toRat ≤ a.toRat * b.toRat := by
  unfold mulDn
  by_cases h0 : (a.x = 0 || b.x = 0) = true
  · rw [if_pos h0, toRat_zero]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h0
    rcases h0 with ha | hb
    · simp [toRat, ha]
    · simp [toRat, hb]
  · rw [if_neg h0]
    have hm : a.toRat * b.toRat = ((a.x * b.x : Nat) : ℚ) * (2 : ℚ) ^ (a.e + b.e) := by
      simp only [toRat, Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
    rw [hm]
    exact normDn_le (a.x * b.x) (a.e + b.e)

/-- Exact upward dyadic addition. -/
def addUp (a b : Dy) : Dy :=
  if a.x = 0 then b
  else if b.x = 0 then a
  else if b.e ≤ a.e then
    let d := (a.e - b.e).toNat
    normUp (a.x + ceilShift b.x d) a.e
  else
    let d := (b.e - a.e).toNat
    normUp (b.x + ceilShift a.x d) b.e

/-- Exact downward dyadic addition. -/
def addDn (a b : Dy) : Dy :=
  if a.x = 0 then b
  else if b.x = 0 then a
  else if b.e ≤ a.e then
    let d := (a.e - b.e).toNat
    normDn (a.x + floorShift b.x d) a.e
  else
    let d := (b.e - a.e).toNat
    normDn (b.x + floorShift a.x d) b.e

private theorem addUp_ordered {a b : Dy} (hle : b.e ≤ a.e) :
    a.toRat + b.toRat ≤ (normUp (a.x + ceilShift b.x (a.e - b.e).toNat) a.e).toRat := by
  set d := (a.e - b.e).toNat
  have hd : a.e = b.e + (d : Int) := by omega
  have hb : b.toRat ≤ (ceilShift b.x d : ℚ) * (2 : ℚ) ^ a.e := by
    unfold toRat
    rw [hd, zpow_two_add_nat]
    have h1 : (b.x : ℚ) ≤ (ceilShift b.x d : ℚ) * (2 : ℚ) ^ d := by
      exact_mod_cast le_ceilShift_mul b.x d
    have hbe : (0 : ℚ) ≤ (2 : ℚ) ^ b.e := two_zpow_nonneg b.e
    nlinarith
  have hsum : a.toRat + b.toRat ≤
      ((a.x + ceilShift b.x d : Nat) : ℚ) * (2 : ℚ) ^ a.e := by
    simp only [Nat.cast_add, add_mul]
    have ha' : a.toRat = (a.x : ℚ) * (2 : ℚ) ^ a.e := rfl
    linarith
  exact hsum.trans (normUp_ge _ _)

theorem toRat_addUp (a b : Dy) : a.toRat + b.toRat ≤ (addUp a b).toRat := by
  unfold addUp
  by_cases ha : a.x = 0
  · simp [ha, toRat]
  · simp only [ha, ↓reduceIte]
    by_cases hb : b.x = 0
    · simp [hb, toRat]
    · simp only [hb, ↓reduceIte]
      by_cases hle : b.e ≤ a.e
      · simp only [hle, ↓reduceIte]; exact addUp_ordered hle
      · simp only [hle, ↓reduceIte]; rw [add_comm]; exact addUp_ordered (a := b) (b := a) (by omega)

private theorem addDn_ordered {a b : Dy} (hle : b.e ≤ a.e) :
    (normDn (a.x + floorShift b.x (a.e - b.e).toNat) a.e).toRat ≤ a.toRat + b.toRat := by
  set d := (a.e - b.e).toNat
  have hd : a.e = b.e + (d : Int) := by omega
  have hb : (floorShift b.x d : ℚ) * (2 : ℚ) ^ a.e ≤ b.toRat := by
    unfold toRat
    rw [hd, zpow_two_add_nat]
    have h1 : (floorShift b.x d : ℚ) * (2 : ℚ) ^ d ≤ (b.x : ℚ) := by
      exact_mod_cast floorShift_mul_le b.x d
    have hbe : (0 : ℚ) ≤ (2 : ℚ) ^ b.e := two_zpow_nonneg b.e
    nlinarith
  have hsum : ((a.x + floorShift b.x d : Nat) : ℚ) * (2 : ℚ) ^ a.e ≤
      a.toRat + b.toRat := by
    simp only [Nat.cast_add, add_mul]
    have ha' : a.toRat = (a.x : ℚ) * (2 : ℚ) ^ a.e := rfl
    linarith
  exact (normDn_le _ _).trans hsum

theorem toRat_addDn (a b : Dy) : (addDn a b).toRat ≤ a.toRat + b.toRat := by
  unfold addDn
  by_cases ha : a.x = 0
  · simp [ha, toRat]
  · simp only [ha, ↓reduceIte]
    by_cases hb : b.x = 0
    · simp [hb, toRat]
    · simp only [hb, ↓reduceIte]
      by_cases hle : b.e ≤ a.e
      · simp only [hle, ↓reduceIte]; exact addDn_ordered hle
      · simp only [hle, ↓reduceIte]
        have h := addDn_ordered (a := b) (b := a) (by omega)
        linarith

/-- Exact comparison `a ≤ b` (sound for any two `Dy`s without requiring normalization). -/
def leBool (a b : Dy) : Bool :=
  if a.x = 0 then true
  else if b.x = 0 then false
  else if b.e ≤ a.e then
    let d := (a.e - b.e).toNat
    decide (a.x <<< d ≤ b.x)
  else
    let d := (b.e - a.e).toNat
    decide (a.x ≤ b.x <<< d)

theorem leBool_iff (a b : Dy) : leBool a b = true ↔ a.toRat ≤ b.toRat := by
  unfold leBool
  by_cases ha : a.x = 0
  · simp only [ha, ↓reduceIte, true_iff, toRat, Nat.cast_zero, zero_mul]
    exact toRat_nonneg b
  · simp only [ha, ↓reduceIte]
    by_cases hb : b.x = 0
    · simp only [hb, ↓reduceIte, Bool.false_eq_true, false_iff, not_le, toRat, Nat.cast_zero, zero_mul]
      exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) (two_zpow_pos a.e)
    · simp only [hb, ↓reduceIte]
      by_cases hle : b.e ≤ a.e
      · simp only [hle, ↓reduceIte, decide_eq_true_eq, toRat, Nat.shiftLeft_eq]
        set d := (a.e - b.e).toNat
        have hd : a.e = b.e + (d : Int) := by omega
        rw [hd, zpow_two_add_nat]
        have hbe : (0 : ℚ) < (2 : ℚ) ^ b.e := two_zpow_pos b.e
        constructor <;> intro h
        · have hq : (a.x : ℚ) * (2 : ℚ) ^ d ≤ (b.x : ℚ) := by exact_mod_cast h
          nlinarith
        · have hq : (a.x : ℚ) * (2 : ℚ) ^ d ≤ (b.x : ℚ) := by nlinarith
          exact_mod_cast hq
      · simp only [hle, ↓reduceIte, decide_eq_true_eq, toRat, Nat.shiftLeft_eq]
        set d := (b.e - a.e).toNat
        have hd : b.e = a.e + (d : Int) := by omega
        rw [hd, zpow_two_add_nat]
        have hae : (0 : ℚ) < (2 : ℚ) ^ a.e := two_zpow_pos a.e
        constructor <;> intro h
        · have hq : (a.x : ℚ) ≤ (b.x : ℚ) * (2 : ℚ) ^ d := by exact_mod_cast h
          nlinarith
        · have hq : (a.x : ℚ) ≤ (b.x : ℚ) * (2 : ℚ) ^ d := by nlinarith
          exact_mod_cast hq

def maxUp (a b : Dy) : Dy :=
  if leBool a b then b else a

theorem toRat_maxUp (a b : Dy) : max a.toRat b.toRat ≤ (maxUp a b).toRat := by
  unfold maxUp
  by_cases h : leBool a b = true
  · rw [if_pos h]
    exact max_le ((leBool_iff a b).mp h) le_rfl
  · rw [if_neg h]
    have hlt : b.toRat < a.toRat := lt_of_not_ge (fun hle => h ((leBool_iff a b).mpr hle))
    exact max_le le_rfl (le_of_lt hlt)

/-- Exact upward nonnegative subtraction `max(0, a - b)`. -/
def subUp (a b : Dy) : Dy :=
  if leBool a b then zero
  else if b.x = 0 then a
  else if b.e ≤ a.e then
    let d := (a.e - b.e).toNat
    normUp (a.x - floorShift b.x d) a.e
  else
    let d := (b.e - a.e).toNat
    normUp (a.x - (b.x <<< d)) a.e

theorem toRat_subUp (a b : Dy) : a.toRat - b.toRat ≤ (subUp a b).toRat := by
  unfold subUp
  by_cases hle : leBool a b = true
  · rw [if_pos hle, toRat_zero]
    have h1 := (leBool_iff a b).mp hle; linarith
  · rw [if_neg hle]
    have hlt : b.toRat < a.toRat := lt_of_not_ge (fun h => hle ((leBool_iff a b).mpr h))
    by_cases hb : b.x = 0
    · simp [hb, toRat]
    · simp only [hb, ↓reduceIte]
      by_cases he : b.e ≤ a.e
      · simp only [he, ↓reduceIte]
        set d := (a.e - b.e).toNat
        have hd : a.e = b.e + (d : Int) := by omega
        have hb1 : (floorShift b.x d : ℚ) * (2 : ℚ) ^ a.e ≤ b.toRat := by
          unfold toRat; rw [hd, zpow_two_add_nat]
          have h1 : (floorShift b.x d : ℚ) * (2 : ℚ) ^ d ≤ (b.x : ℚ) := by
            exact_mod_cast floorShift_mul_le b.x d
          have hbe : (0 : ℚ) ≤ (2 : ℚ) ^ b.e := two_zpow_nonneg b.e
          nlinarith
        have hax : floorShift b.x d ≤ a.x := by
          have hae : (0 : ℚ) < (2 : ℚ) ^ a.e := two_zpow_pos a.e
          have hq : (floorShift b.x d : ℚ) ≤ (a.x : ℚ) := by
            have hlt' : (floorShift b.x d : ℚ) * (2 : ℚ) ^ a.e < (a.x : ℚ) * (2 : ℚ) ^ a.e :=
              lt_of_le_of_lt hb1 hlt
            nlinarith
          exact_mod_cast hq
        have hdiff : a.toRat - b.toRat ≤
            ((a.x - floorShift b.x d : Nat) : ℚ) * (2 : ℚ) ^ a.e := by
          rw [Nat.cast_sub hax, sub_mul]
          have ha' : a.toRat = (a.x : ℚ) * (2 : ℚ) ^ a.e := rfl
          linarith
        exact hdiff.trans (normUp_ge _ _)
      · simp only [he, ↓reduceIte]
        set d := (b.e - a.e).toNat
        have hd : b.e = a.e + (d : Int) := by omega
        have hb_eq : b.toRat = ((b.x <<< d : Nat) : ℚ) * (2 : ℚ) ^ a.e := by
          unfold toRat
          rw [hd, zpow_two_add_nat, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
        have hax : b.x <<< d ≤ a.x := by
          have hae : (0 : ℚ) < (2 : ℚ) ^ a.e := two_zpow_pos a.e
          have hq : ((b.x <<< d : Nat) : ℚ) ≤ (a.x : ℚ) := by
            have hlt' : ((b.x <<< d : Nat) : ℚ) * (2 : ℚ) ^ a.e < (a.x : ℚ) * (2 : ℚ) ^ a.e := by
              rw [← hb_eq]; exact hlt
            nlinarith
          exact_mod_cast hq
        have hdiff : a.toRat - b.toRat ≤
            ((a.x - (b.x <<< d) : Nat) : ℚ) * (2 : ℚ) ^ a.e := by
          rw [Nat.cast_sub hax, sub_mul, hb_eq]; unfold toRat; linarith
        exact hdiff.trans (normUp_ge _ _)

end Dy

#print axioms Dy.toRat_addUp
#print axioms Dy.toRat_addDn
#print axioms Dy.toRat_mulUp
#print axioms Dy.toRat_mulDn
#print axioms Dy.toRat_subUp
#print axioms Dy.toRat_maxUp
#print axioms Dy.leBool_iff

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Dyadic
