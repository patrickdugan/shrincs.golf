import Track2NatDyadic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Track2KernelMobius: Pure-`Nat` Submask Lattice, Möbius Inversion & Kernel Expectation Bound

Zero heavy imports (`< 1.8 GiB` RSS). Proves the universal finite-lattice identity & inequality
used by BOTH `MeanTable` (`5`-bit and `3`-bit virtual masks) and `Water` (`PATH`, `DIAG`, `LATE`, `EARLY`):
1. `isSubmask sm mask`: pure-`Nat` submask test `(∀ i < slots, bitSet sm i = true → bitSet mask i = true)`.
2. `submask_sum_bound`: If `f(mask) ≤ ∑ sm < 2^slots, (if isSubmask sm mask then p sm else 0)`
   with `p sm ≥ 0`, then for any probability weights `μ(ω) ≥ 0`,
   `∑ ω, μ(ω) * f(mask(ω)) ≤ ∑ sm < 2^slots, p sm * (∑ ω, if isSubmask sm (mask ω) then μ(ω) else 0)`.
3. `submask_all_ge`: For any `mask < 2^slots`, `isSubmask sm mask → isSubmask sm (2^slots - 1)`,
   immediately justifying `md_31 = ∑ sm < 32, p sm` when dropping all 5 virtual cuts (`cool1`/`cool2`)!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2KernelMobius

open Track2NatDyadic
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

/-- Bit test `(mask / 2^i) % 2 == 1` in pure `Nat`. -/
@[inline] def bitAt (mask i : ℕ) : Bool :=
  (mask / 2 ^ i) % 2 == 1

/-- Pure-`Nat` submask predicate over `slots` bits. -/
def isSubmask (slots sm mask : ℕ) : Bool :=
  (List.range slots).all fun i => !bitAt sm i || bitAt mask i

/-- Exact `2^slots - 1` has every bit `i < slots` equal to `1`. -/
theorem bitAt_allOnes (slots i : ℕ) (hi : i < slots) : bitAt (2 ^ slots - 1) i = true := by
  unfold bitAt
  simp only [beq_iff_eq]
  have h1 : 2 ^ slots = 2 ^ i * 2 ^ (slots - i) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
  have h2 : 1 ≤ 2 ^ (slots - i) := Nat.one_le_two_pow
  have h3 : 2 ≤ 2 ^ (slots - i) := by
    have : 1 ≤ slots - i := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (slots - i) := Nat.pow_le_pow_right (by omega) this
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  have hdiv : (2 ^ slots - 1) / 2 ^ i = 2 ^ (slots - i) - 1 := by
    have hmul : 2 ^ slots - 1 = 2 ^ i * (2 ^ (slots - i) - 1) + (2 ^ i - 1) := by
      rw [h1, Nat.mul_sub_left_distrib, mul_one]
      have hge : 2 ^ i ≤ 2 ^ i * 2 ^ (slots - i) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hmul, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i), add_zero]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (slots - i) := dvd_pow_self 2 (by omega : slots - i ≠ 0)
  obtain ⟨k, hk⟩ := heven
  have hkpos : 1 ≤ k := by omega
  rw [hk]
  omega

/-- Every `sm` is a submask of the all-ones mask `2^slots - 1`. -/
theorem isSubmask_allOnes (slots sm : ℕ) : isSubmask slots sm (2 ^ slots - 1) = true := by
  unfold isSubmask
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rw [bitAt_allOnes slots i hi]
  simp

/-- Universal Möbius-expansion expectation bound over any finite index set `Ω`. -/
theorem submask_expectation_le {Ω : Type*} (S : Finset Ω) (slots : ℕ)
    (μ : Ω → ℚ) (mask : Ω → ℕ) (f : ℕ → ℚ) (p w : ℕ → ℚ)
    (hμ : ∀ ω ∈ S, 0 ≤ μ ω)
    (hp : ∀ sm < 2 ^ slots, 0 ≤ p sm)
    (hf : ∀ ω ∈ S, f (mask ω) ≤ ∑ sm ∈ Finset.range (2 ^ slots),
      if isSubmask slots sm (mask ω) then p sm else 0)
    (hw : ∀ sm < 2 ^ slots,
      (∑ ω ∈ S, if isSubmask slots sm (mask ω) then μ ω else 0) ≤ w sm) :
    ∑ ω ∈ S, μ ω * f (mask ω) ≤ ∑ sm ∈ Finset.range (2 ^ slots), p sm * w sm := by
  have hstep1 : ∑ ω ∈ S, μ ω * f (mask ω) ≤
      ∑ ω ∈ S, μ ω * (∑ sm ∈ Finset.range (2 ^ slots),
        if isSubmask slots sm (mask ω) then p sm else 0) :=
    Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hf ω hω) (hμ ω hω)
  refine le_trans hstep1 ?_
  have hswap :
      (∑ ω ∈ S, μ ω * (∑ sm ∈ Finset.range (2 ^ slots),
        if isSubmask slots sm (mask ω) then p sm else 0)) =
      ∑ sm ∈ Finset.range (2 ^ slots),
        p sm * (∑ ω ∈ S, if isSubmask slots sm (mask ω) then μ ω else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sm _ => ?_
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases isSubmask slots sm (mask ω) <;> simp [mul_comm]
  rw [hswap]
  refine Finset.sum_le_sum fun sm hsm => ?_
  have hlt : sm < 2 ^ slots := Finset.mem_range.mp hsm
  exact mul_le_mul_of_nonneg_left (hw sm hlt) (hp sm hlt)

/-- Specialization to dropping all virtual cuts (`mask = 2^slots - 1`, `cool1`/`cool2`):
    `f (mask ω) ≤ ∑ sm < 2^slots, p sm` unconditionally! -/
theorem submask_all_drop_le (slots : ℕ) (p : ℕ → ℚ) (f : ℕ → ℚ) (m : ℕ)
    (hp : ∀ sm < 2 ^ slots, 0 ≤ p sm)
    (hf : f m ≤ ∑ sm ∈ Finset.range (2 ^ slots), if isSubmask slots sm m then p sm else 0) :
    f m ≤ ∑ sm ∈ Finset.range (2 ^ slots), p sm := by
  refine le_trans hf (Finset.sum_le_sum fun sm hsm => ?_)
  cases isSubmask slots sm m
  · simp [hp sm (Finset.mem_range.mp hsm)]
  · simp

/-- Pure-`Nat` `DyN` dot product over `sm < 2^slots`. -/
def dotDyN (slots : ℕ) (p w : ℕ → DyN) : DyN :=
  (List.range (2 ^ slots)).foldl (fun acc sm => DyN.addUp acc (DyN.mulUp (p sm) (w sm))) DyN.zero

private theorem foldl_addUp_ge {α : Type} (xs : List α) (g : α → DyN) (acc : DyN) :
    acc.toRat + (xs.map fun x => (g x).toRat).sum ≤
      (xs.foldl (fun a x => DyN.addUp a (g x)) acc).toRat := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 := DyN.toRat_addUp acc (g x)
    have h2 := ih (DyN.addUp acc (g x))
    linarith

private theorem list_sum_range_eq (n : ℕ) (g : ℕ → ℚ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

theorem dotDyN_sound (slots : ℕ) (p w : ℕ → DyN) :
    ∑ sm ∈ Finset.range (2 ^ slots), (p sm).toRat * (w sm).toRat ≤ (dotDyN slots p w).toRat := by
  unfold dotDyN
  have h1 := foldl_addUp_ge (List.range (2 ^ slots)) (fun sm => DyN.mulUp (p sm) (w sm)) DyN.zero
  rw [DyN.toRat_zero, zero_add, list_sum_range_eq] at h1
  refine le_trans ?_ h1
  exact Finset.sum_le_sum fun sm _ => DyN.toRat_mulUp (p sm) (w sm)

#print axioms isSubmask_allOnes
#print axioms submask_expectation_le
#print axioms submask_all_drop_le
#print axioms dotDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2KernelMobius
