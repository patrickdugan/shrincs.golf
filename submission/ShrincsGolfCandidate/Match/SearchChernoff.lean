import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Matched pairs between two lists of uniform residues: exponential-moment bound without Poisson loss. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

/-- Truncated exponential series. -/
noncomputable def ex (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n + 1), x ^ k / k.factorial

lemma ex_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ex n x :=
  sum_nonneg fun _ _ => by positivity

lemma ex_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : ex n x ≤ ex n y :=
  sum_le_sum fun k _ => by gcongr

lemma ex_zero (n : ℕ) : ex n 0 = 1 := by
  unfold ex; rw [sum_range_succ']; simp

lemma ex_add_le (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ex n (x + y) ≤ ex n x * ex n y := by
  unfold ex
  have h1 : ∀ k ∈ range (n + 1), (x + y) ^ k / (k.factorial : ℝ)
      = ∑ p ∈ antidiagonal k, (x ^ p.1 / p.1.factorial) * (y ^ p.2 / p.2.factorial) := by
    intro k _
    rw [add_pow, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun i j => x ^ i * y ^ j * (k.choose i : ℝ)) k, sum_div]
    refine sum_congr rfl fun p hp => ?_
    have hp' := HasAntidiagonal.mem_antidiagonal.1 hp
    have : (k.choose p.1 : ℝ) = k.factorial / (p.1.factorial * p.2.factorial) := by
      rw [← hp', Nat.cast_add_choose]
    rw [this]; field_simp
  rw [sum_congr rfl h1, sum_mul_sum, ← sum_product', ← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    simp only [mem_biUnion, mem_range, HasAntidiagonal.mem_antidiagonal, mem_product] at hp ⊢
    obtain ⟨a, ha, hb⟩ := hp
    omega
  · intro i _ j _ hij
    refine disjoint_left.2 fun p hp hq => hij ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp hq
    omega

lemma ex_sum_le (n : ℕ) {R : Type*} (s : Finset R) (y : R → ℝ) (hy : ∀ r, 0 ≤ y r) :
    ex n (∑ r ∈ s, y r) ≤ ∏ r ∈ s, ex n (y r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (ex_add_le n (hy a) (sum_nonneg fun _ _ => hy _)).trans
      (mul_le_mul_of_nonneg_left ih (ex_nonneg n (hy a)))

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Factor `z` for every equal pair. -/
def wt (z : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) : ℝ :=
  ∏ i, ∏ j, if f i = g j then z else 1

/-- Sum of the weights over all pairs of lists. -/
noncomputable def Zs (R : Type*) [Fintype R] [DecidableEq R] (z : ℝ) (n m : ℕ) : ℝ :=
  ∑ g : Fin m → R, ∑ f : Fin n → R, wt z f g

lemma Zs_eq (z : ℝ) (n m : ℕ) :
    Zs R z n m = ∑ g : Fin m → R, (∑ r, ∏ j, if r = g j then z else 1) ^ n := by
  unfold Zs wt
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_pow (fun r => ∏ j, if r = g j then z else 1) n]

/-- Generating function of one residue. -/
noncomputable def phi (z μ : ℝ) (n m : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), μ ^ k / k.factorial * ex m (μ * z ^ k)

theorem gen_le (z μ : ℝ) (hz : 0 ≤ z) (hμ : 0 ≤ μ) (n m : ℕ) :
    ∑ m' ∈ range (m + 1), ∑ n' ∈ range (n + 1),
      μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
      ≤ phi z μ n m ^ Fintype.card R := by
  have hy : ∀ (m' : ℕ) (g : Fin m' → R) (r : R), 0 ≤ ∏ j, (if r = g j then z else 1) :=
    fun m' g r => prod_nonneg fun j _ => by split_ifs <;> positivity
  have h1 : ∀ m' ∈ range (m + 1), ∑ n' ∈ range (n + 1),
      μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
      ≤ μ ^ m' / m'.factorial * ∑ k ∈ Fintype.piFinset fun _ : R => range (n + 1),
        (∏ r, μ ^ k r / (k r).factorial) * (∑ r, z ^ k r) ^ m' := by
    intro m' _
    have e1 : ∑ n' ∈ range (n + 1), μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
        = μ ^ m' / m'.factorial * ∑ g : Fin m' → R,
          ex n (∑ r, μ * ∏ j, if r = g j then z else 1) := by
      unfold ex
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun n' _ => ?_
      rw [Zs_eq, mul_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum, mul_pow]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e2 : ∀ k : R → ℕ, (∑ r, z ^ k r) ^ m' = ∑ g : Fin m' → R, ∏ j, z ^ k (g j) :=
      fun k => Fintype.sum_pow (fun r => z ^ k r) m'
    simp_rw [e2, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun g _ => ?_
    refine (ex_sum_le n univ _ fun r => mul_nonneg hμ (hy m' g r)).trans (le_of_eq ?_)
    unfold ex
    rw [prod_univ_sum]
    refine sum_congr rfl fun k _ => ?_
    have : ∏ j, z ^ k (g j) = ∏ r, (∏ j, if r = g j then z else 1) ^ k r := by
      simp_rw [← prod_pow]
      rw [prod_comm]
      refine prod_congr rfl fun j _ => ?_
      rw [prod_eq_single (g j)]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    rw [this, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    rw [mul_pow]; ring
  refine (sum_le_sum h1).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  have : phi z μ n m ^ Fintype.card R = ∑ k ∈ Fintype.piFinset fun _ : R => range (n + 1),
      ∏ r, (μ ^ k r / (k r).factorial * ex m (μ * z ^ k r)) := by
    rw [← prod_univ_sum (fun _ : R => range (n + 1))
      (fun _ k => μ ^ k / (k.factorial : ℝ) * ex m (μ * z ^ k)), prod_const, card_univ]; rfl
  rw [this]
  refine sum_le_sum fun k _ => ?_
  rw [prod_mul_distrib]
  have e3 : ∑ m' ∈ range (m + 1), μ ^ m' / (m'.factorial : ℝ) *
      ((∏ r, μ ^ k r / ((k r).factorial : ℝ)) * (∑ r, z ^ k r) ^ m')
      = (∏ r, μ ^ k r / ((k r).factorial : ℝ)) * ex m (∑ r, μ * z ^ k r) := by
    unfold ex
    rw [mul_sum]
    refine sum_congr rfl fun m' _ => ?_
    rw [← mul_sum, mul_pow]; ring
  rw [e3]
  exact mul_le_mul_of_nonneg_left (ex_sum_le m univ _ fun r => by positivity)
    (prod_nonneg fun r _ => by positivity)

/-- Longer lists only lower the mean weight. -/
lemma Zs_anti (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) {n n' m m' : ℕ} (hn : n' ≤ n) (hm : m' ≤ m) :
    Zs R z n m ≤ (Fintype.card R : ℝ) ^ (n - n') * (Fintype.card R : ℝ) ^ (m - m') * Zs R z n' m' := by
  have w0 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then z else 1 := fun P _ => by
    split_ifs <;> positivity
  have w1 : ∀ (P : Prop) [Decidable P], (if P then z else 1) ≤ (1 : ℝ) := fun P _ => by
    split_ifs <;> simp [hz1]
  have stepn : ∀ a b, Zs R z (a + 1) b ≤ Fintype.card R * Zs R z a b := by
    intro a b
    rw [Zs_eq, Zs_eq, mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [pow_succ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (sum_nonneg fun r _ => prod_nonneg fun j _ => w0 _) _)
    calc _ ≤ ∑ _r : R, (1 : ℝ) := sum_le_sum fun r _ => prod_le_one (fun j _ => w0 _) fun j _ => w1 _
      _ = _ := by simp
  have symm : ∀ a b, Zs R z a b = Zs R z b a := by
    intro a b
    unfold Zs wt
    rw [sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    rw [prod_comm]
    simp_rw [eq_comm]
  have iter : ∀ d a b, Zs R z (a + d) b ≤ (Fintype.card R : ℝ) ^ d * Zs R z a b := by
    intro d a b
    induction d with
    | zero => simp
    | succ d ih =>
      refine (stepn (a + d) b).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, mul_assoc]
  refine (iter d n' _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [symm, symm n' m']
  exact iter e m' n'

/-- Mean weight at fixed list lengths, no loss for the fixed lengths except `ex`. -/
theorem Zs_le (z μ : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hμ : 0 ≤ μ) (n m : ℕ) [Nonempty R] :
    Zs R z n m / (Fintype.card R : ℝ) ^ (n + m)
      * (ex n (Fintype.card R * μ) * ex m (Fintype.card R * μ)) ≤ phi z μ n m ^ Fintype.card R := by
  refine le_trans ?_ (gen_le z μ hz hμ n m)
  have hc : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [mul_comm (ex n _)]
  unfold ex
  rw [sum_mul_sum, mul_sum]
  refine sum_le_sum fun m' hm => ?_
  rw [mul_sum]
  refine sum_le_sum fun n' hn => ?_
  rw [mem_range] at hm hn
  have h := Zs_anti (R := R) z hz hz1 (Nat.lt_succ_iff.1 hn) (Nat.lt_succ_iff.1 hm)
  set c : ℝ := (Fintype.card R : ℝ)
  have hp : c ^ (n + m) = c ^ (n - n') * c ^ (m - m') * (c ^ n' * c ^ m') := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have h2 : Zs R z n m / c ^ (n + m) * (c ^ n' * c ^ m') ≤ Zs R z n' m' := by
    rw [hp, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ (c ^ (n - n') * c ^ (m - m') * Zs R z n' m') * (c ^ n' * c ^ m') := by gcongr
      _ = _ := by ring
  calc _ = μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) *
        (Zs R z n m / c ^ (n + m) * (c ^ n' * c ^ m')) := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end ShrincsGolfCandidate.Match
