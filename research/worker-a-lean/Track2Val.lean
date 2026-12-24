import Track2Dyadic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Track 2 Module 1b: Exact 24-Bit Upward-Rounded Periodic Vectors (`Val P`)

Formalizes the exact 24-bit upward-rounded periodic vector type used by Water (`P = 96` / `P = 192`)
and proves rational soundness of:
- `Val.toRat v i` (`(v.get i : ℚ) * (2 : ℚ) ^ v.e`)
- `Val.add` (`v.toRat i + w.toRat i ≤ (v.add w).toRat i`)
- `Val.max` (`max (v.toRat i) (w.toRat i) ≤ (v.max w).toRat i`)
- `Val.scaleDy` (`s.toRat * v.toRat i ≤ (v.scaleDy s).toRat i`)
- `Val.conv` (`∑ j : Fin P, kern.toRat j * suf.toRat ((i + j) % P) ≤ (Val.conv kern suf).toRat i`)
All proofs depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Val
open Track2Dyadic Track2Dyadic.Dy
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-- 24-bit upward-rounded vector of length `P` (stored as an `Array Nat` + shared exponent `e`). -/
structure Val (P : Nat) where
  e : Int
  a : Array Nat
  ha : a.size = P

namespace Val

def zero (P : Nat) : Val P := ⟨0, Array.replicate P 0, Array.size_replicate⟩

def get {P : Nat} (v : Val P) (i : Fin P) : Nat :=
  v.a[i.val]'(v.ha.symm ▸ i.isLt)

def toRat {P : Nat} (v : Val P) (i : Fin P) : ℚ :=
  (v.get i : ℚ) * (2 : ℚ) ^ v.e

theorem toRat_nonneg {P : Nat} (v : Val P) (i : Fin P) : 0 ≤ v.toRat i :=
  mul_nonneg (Nat.cast_nonneg _) (two_zpow_nonneg v.e)

theorem toRat_zero {P : Nat} (i : Fin P) : (zero P).toRat i = 0 := by
  simp [zero, toRat, get]

/-- Maximum element of an array of `Nat`s. -/
def arrMax (a : Array Nat) : Nat :=
  a.foldl Nat.max 0

theorem foldl_max_ge_init (l : List Nat) (init : Nat) : init ≤ l.foldl Nat.max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (Nat.le_max_left init x).trans (ih (Nat.max init x))

theorem foldl_max_ge_mem (l : List Nat) (init x : Nat) (hx : x ∈ l) : x ≤ l.foldl Nat.max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (Nat.le_max_right init x).trans (foldl_max_ge_init ys (Nat.max init x))
    · exact ih (Nat.max init y) hmem

/-- Normalize an array `raw` of length `P` at exponent `exp` upward to 24-bit mantissas (`≤ 2^24`). -/
def normUp24 {P : Nat} (raw : Array Nat) (hsz : raw.size = P) (exp : Int) : Val P :=
  let m := arrMax raw
  if m = 0 then zero P
  else
    let bl := bitLen m
    if bl ≤ 24 then
      ⟨exp, raw, hsz⟩
    else
      let sh := bl - 24
      let a' := raw.map (fun x => ceilShift x sh)
      ⟨exp + (sh : Int), a', by rw [Array.size_map, hsz]⟩

theorem normUp24_ge {P : Nat} (raw : Array Nat) (hsz : raw.size = P) (exp : Int) (i : Fin P) :
    ((raw[i.val]'(hsz.symm ▸ i.isLt) : Nat) : ℚ) * (2 : ℚ) ^ exp ≤
      (normUp24 raw hsz exp).toRat i := by
  unfold normUp24
  by_cases hm : arrMax raw = 0
  · simp only [hm, ↓reduceIte, toRat_zero]
    have hmem : raw[i.val]'(hsz.symm ▸ i.isLt) ∈ raw.toList := by
      have hi : i.val < raw.toList.length := by simp [hsz]
      have heq : raw.toList[i.val]'hi = raw[i.val]'(hsz.symm ▸ i.isLt) := rfl
      rw [← heq]
      exact List.getElem_mem hi
    have hle : raw[i.val]'(hsz.symm ▸ i.isLt) ≤ arrMax raw := by
      unfold arrMax
      rw [← Array.foldl_toList]
      exact foldl_max_ge_mem raw.toList 0 _ hmem
    have hz : raw[i.val]'(hsz.symm ▸ i.isLt) = 0 := by omega
    simp [hz]
  · simp only [hm, ↓reduceIte]
    by_cases hbl : bitLen (arrMax raw) ≤ 24
    · simp only [hbl, ↓reduceIte, toRat, get]; exact le_rfl
    · simp only [hbl, ↓reduceIte, toRat, get, Array.getElem_map]
      set sh := bitLen (arrMax raw) - 24
      rw [zpow_two_add_nat]
      have h1 : ((raw[i.val]'(hsz.symm ▸ i.isLt) : Nat) : ℚ) ≤
          (ceilShift (raw[i.val]'(hsz.symm ▸ i.isLt)) sh : ℚ) * (2 : ℚ) ^ sh := by
        exact_mod_cast le_ceilShift_mul _ sh
      have hexp : (0 : ℚ) ≤ (2 : ℚ) ^ exp := two_zpow_nonneg exp
      nlinarith

/-- Componentwise upward addition of two `Val P` vectors. -/
def add {P : Nat} (u v : Val P) : Val P :=
  let z := max u.e v.e
  let du := (z - u.e).toNat
  let dv := (z - v.e).toNat
  let raw := Array.ofFn (fun i : Fin P => ceilShift (u.get i) du + ceilShift (v.get i) dv)
  normUp24 raw (Array.size_ofFn) z

theorem toRat_add {P : Nat} (u v : Val P) (i : Fin P) :
    u.toRat i + v.toRat i ≤ (add u v).toRat i := by
  unfold add
  set z := max u.e v.e
  set du := (z - u.e).toNat
  set dv := (z - v.e).toNat
  have hdu : z = u.e + (du : Int) := by have := le_max_left u.e v.e; omega
  have hdv : z = v.e + (dv : Int) := by have := le_max_right u.e v.e; omega
  have hu : u.toRat i ≤ (ceilShift (u.get i) du : ℚ) * (2 : ℚ) ^ z := by
    unfold toRat; rw [hdu, zpow_two_add_nat]
    have h1 : (u.get i : ℚ) ≤ (ceilShift (u.get i) du : ℚ) * (2 : ℚ) ^ du := by
      exact_mod_cast le_ceilShift_mul _ du
    have he : (0 : ℚ) ≤ (2 : ℚ) ^ u.e := two_zpow_nonneg u.e
    nlinarith
  have hv : v.toRat i ≤ (ceilShift (v.get i) dv : ℚ) * (2 : ℚ) ^ z := by
    unfold toRat; rw [hdv, zpow_two_add_nat]
    have h1 : (v.get i : ℚ) ≤ (ceilShift (v.get i) dv : ℚ) * (2 : ℚ) ^ dv := by
      exact_mod_cast le_ceilShift_mul _ dv
    have he : (0 : ℚ) ≤ (2 : ℚ) ^ v.e := two_zpow_nonneg v.e
    nlinarith
  have hsum : u.toRat i + v.toRat i ≤
      (((Array.ofFn (fun j : Fin P => ceilShift (u.get j) du + ceilShift (v.get j) dv))[i.val]'(by rw [Array.size_ofFn]; exact i.isLt) : Nat) : ℚ) * (2 : ℚ) ^ z := by
    simp only [Array.getElem_ofFn, Nat.cast_add, add_mul]
    linarith
  exact hsum.trans (normUp24_ge _ _ _ i)

/-- Componentwise upward maximum of two `Val P` vectors. -/
def maxVal {P : Nat} (u v : Val P) : Val P :=
  let z := max u.e v.e
  let du := (z - u.e).toNat
  let dv := (z - v.e).toNat
  let raw := Array.ofFn (fun i : Fin P => Nat.max (ceilShift (u.get i) du) (ceilShift (v.get i) dv))
  normUp24 raw (Array.size_ofFn) z

theorem toRat_maxVal {P : Nat} (u v : Val P) (i : Fin P) :
    max (u.toRat i) (v.toRat i) ≤ (maxVal u v).toRat i := by
  unfold maxVal
  set z := max u.e v.e
  set du := (z - u.e).toNat
  set dv := (z - v.e).toNat
  have hdu : z = u.e + (du : Int) := by have := le_max_left u.e v.e; omega
  have hdv : z = v.e + (dv : Int) := by have := le_max_right u.e v.e; omega
  have hz : (0 : ℚ) ≤ (2 : ℚ) ^ z := two_zpow_nonneg z
  have hu : u.toRat i ≤ (ceilShift (u.get i) du : ℚ) * (2 : ℚ) ^ z := by
    unfold toRat; rw [hdu, zpow_two_add_nat]
    have h1 : (u.get i : ℚ) ≤ (ceilShift (u.get i) du : ℚ) * (2 : ℚ) ^ du := by
      exact_mod_cast le_ceilShift_mul _ du
    have he : (0 : ℚ) ≤ (2 : ℚ) ^ u.e := two_zpow_nonneg u.e
    nlinarith
  have hv : v.toRat i ≤ (ceilShift (v.get i) dv : ℚ) * (2 : ℚ) ^ z := by
    unfold toRat; rw [hdv, zpow_two_add_nat]
    have h1 : (v.get i : ℚ) ≤ (ceilShift (v.get i) dv : ℚ) * (2 : ℚ) ^ dv := by
      exact_mod_cast le_ceilShift_mul _ dv
    have he : (0 : ℚ) ≤ (2 : ℚ) ^ v.e := two_zpow_nonneg v.e
    nlinarith
  have hmax : max (u.toRat i) (v.toRat i) ≤
      (((Array.ofFn (fun j : Fin P => Nat.max (ceilShift (u.get j) du) (ceilShift (v.get j) dv)))[i.val]'(by rw [Array.size_ofFn]; exact i.isLt) : Nat) : ℚ) * (2 : ℚ) ^ z := by
    simp only [Array.getElem_ofFn]
    apply max_le
    · exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_max_left _ _) hz)
    · exact hv.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_max_right _ _) hz)
  exact hmax.trans (normUp24_ge _ _ _ i)

/-- Exact upward scaling of a `Val P` by a `Dy` scalar. -/
def scaleDy {P : Nat} (s : Dy) (v : Val P) : Val P :=
  if s.x = 0 then zero P
  else
    let raw := Array.ofFn (fun i : Fin P => s.x * v.get i)
    normUp24 raw (Array.size_ofFn) (s.e + v.e)

theorem toRat_scaleDy {P : Nat} (s : Dy) (v : Val P) (i : Fin P) :
    s.toRat * v.toRat i ≤ (scaleDy s v).toRat i := by
  unfold scaleDy
  by_cases hs : s.x = 0
  · simp [hs, Dy.toRat, toRat_zero]
  · simp only [hs, ↓reduceIte]
    have hm : s.toRat * v.toRat i =
        (((Array.ofFn (fun j : Fin P => s.x * v.get j))[i.val]'(by rw [Array.size_ofFn]; exact i.isLt) : Nat) : ℚ) * (2 : ℚ) ^ (s.e + v.e) := by
      simp only [Array.getElem_ofFn, Dy.toRat, toRat, Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
    rw [hm]
    exact normUp24_ge _ _ _ i

/-- Exact upward cyclic correlation `(kern ⋆ suf)[i] = ∑_j kern[j] * suf[(i + j) % P]`. -/
def conv {P : Nat} (hP : 0 < P) (kern suf : Val P) : Val P :=
  let raw := Array.ofFn (fun i : Fin P =>
    ∑ j : Fin P, kern.get j * suf.get ⟨(i.val + j.val) % P, Nat.mod_lt _ hP⟩)
  normUp24 raw (Array.size_ofFn) (kern.e + suf.e)

theorem toRat_conv {P : Nat} (hP : 0 < P) (kern suf : Val P) (i : Fin P) :
    (∑ j : Fin P, kern.toRat j * suf.toRat ⟨(i.val + j.val) % P, Nat.mod_lt _ hP⟩) ≤
      (conv hP kern suf).toRat i := by
  unfold conv
  have hm : (∑ j : Fin P, kern.toRat j * suf.toRat ⟨(i.val + j.val) % P, Nat.mod_lt _ hP⟩) =
      (((Array.ofFn (fun i' : Fin P =>
        ∑ j : Fin P, kern.get j * suf.get ⟨(i'.val + j.val) % P, Nat.mod_lt _ hP⟩))[i.val]'(by rw [Array.size_ofFn]; exact i.isLt) : Nat) : ℚ) *
      (2 : ℚ) ^ (kern.e + suf.e) := by
    simp only [Array.getElem_ofFn, toRat, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
  rw [hm]
  exact normUp24_ge _ _ _ i

end Val

#print axioms Val.toRat_add
#print axioms Val.toRat_maxVal
#print axioms Val.toRat_scaleDy
#print axioms Val.toRat_conv

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Val
