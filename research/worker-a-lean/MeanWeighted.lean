import ShrincsGolfCandidate.Match.Tapered.CodeWMeanComb

/-! Exact accounting for the three terms of the numerical search.
The bounds still have to be proved for the actual paths. This file does not
assume that a floating-point computation is valid, or bound any tail by 0. -/
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanWeighted
open ShrincsGolf
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb
open GateC.Renewal (activeCaps)
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 400000

/-- A non-normalized measure suffices when the continuation is nonnegative.
A real hit resets the cooldown. The upper mass for the stay uses the lower
hazards. Do not renormalize these five coefficients. -/
theorem hit_stay_le {S : Type*} (G : S → Bool → Bool → ℚ)
    (hn : ∀ s c w, 0 ≤ G s c w) (stay on c2 c4 : S)
    {lo hi a b : ℚ} (ha : lo ≤ a) (ha' : a ≤ hi) (hb : lo ≤ b) (hb' : b ≤ hi) :
    a / 2 * G on false false + a / 2 * G c2 false false +
    b / 2 * G c2 true false + b / 2 * G c4 false true +
    (1 - a - b) * G stay false false ≤
    hi / 2 * G on false false + hi / 2 * G c2 false false +
    hi / 2 * G c2 true false + hi / 2 * G c4 false true +
    (1 - 2 * lo) * G stay false false := by
  have a2 : a / 2 ≤ hi / 2 := by linarith
  have b2 : b / 2 ≤ hi / 2 := by linarith
  have st : 1 - a - b ≤ 1 - 2 * lo := by linarith
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right a2 (hn _ _ _))
    (mul_le_mul_of_nonneg_right a2 (hn _ _ _)))
    (mul_le_mul_of_nonneg_right b2 (hn _ _ _)))
    (mul_le_mul_of_nonneg_right b2 (hn _ _ _)))
    (mul_le_mul_of_nonneg_right st (hn _ _ _))

/-- Through the first k blocks take the direct payoff, then use the full payoff. -/
noncomputable def mixed {q : ℕ} (p : Pos) (x : PathID) (k : ℕ) (ps : Fin q → PathID) : ℚ :=
  ∏ j : Fin 10, if j.val < k then blockPayoffDirect p x ps j else blockPayoff p x ps j

noncomputable def charge {q : ℕ} (p : Pos) (x : PathID) (k : ℕ) (ps : Fin q → PathID) : ℚ :=
  mixed p x k ps - mixed p x (k+1) ps

theorem charge_eq {q : ℕ} (p : Pos) (x : PathID) (i : Fin 10) (ps : Fin q → PathID) :
    charge p x i.val ps = (blockPayoff p x ps i - blockPayoffDirect p x ps i) *
      ∏ j ∈ Finset.univ.erase i, if j.val < i.val then blockPayoffDirect p x ps j
          else blockPayoff p x ps j := by
  unfold charge mixed
  let g := fun (k : ℕ) (j : Fin 10) =>
    if j.val < k then blockPayoffDirect p x ps j else blockPayoff p x ps j
  have same : ∏ j ∈ Finset.univ.erase i, g (i.val + 1) j =
      ∏ j ∈ Finset.univ.erase i, g i.val j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have ne : j.val ≠ i.val := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
    unfold g
    simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]
  change (∏ j, g i.val j) - (∏ j, g (i.val+1) j) = _
  rw [← Finset.mul_prod_erase _ (g i.val) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (g (i.val+1)) (Finset.mem_univ i), same, ← sub_mul]
  simp [g]

theorem charge_nonneg {q : ℕ} (p : Pos) (x : PathID) (i : Fin 10) (ps : Fin q → PathID) :
    0 ≤ charge p x i.val ps := by
  rw [charge_eq]
  refine mul_nonneg (sub_nonneg.mpr (blockPayoffDirect_le_blockPayoff _ _ _ _))
    (Finset.prod_nonneg fun j _ => ?_)
  split_ifs
  · exact blockPayoffDirect_nonneg _ _ _ _
  · exact blockPayoff_nonneg _ _ _ _

/-- The prefix price is the sum of terms 0 and 1. The ring price is the
sum of terms 2 through 9. Each term retains all nine other block factors
even for deep trees and simultaneous cuts. -/
theorem rowMean_of_charges (p : Pos) (q : ℕ) (hq : 1 ≤ q)
    (D : ℚ) (extra : ℕ → ℚ)
    (hd : ∀ x, avgPaths q (fun ps => ∏ j : Fin 10, blockPayoffDirect p x ps j) ≤ D)
    (he : ∀ x k, k < 10 → avgPaths q (charge p x k) ≤ extra k)
    (ht : D + ∑ k ∈ Finset.range 10, extra k ≤
      (activeCaps.getD (q - 1) 0 : ℚ) / 10 ^ 42) : RowMean p (q-1) := by
  apply rowMean_of_avgPaths_le p q hq
  intro x
  change avgPaths q (fun ps => ∏ j : Fin 10, blockPayoff p x ps j) ≤ _
  have split (ps : Fin q → PathID) :
      (∏ j : Fin 10, blockPayoff p x ps j) =
        (∏ j : Fin 10, blockPayoffDirect p x ps j) +
          ∑ k ∈ Finset.range 10, charge p x k ps := by
    have hs : ∀ n, ∑ k ∈ Finset.range n, charge p x k ps =
        mixed p x 0 ps - mixed p x n ps := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, charge]
        exact sub_add_sub_cancel _ _ _
    rw [hs, mixed, mixed]
    simp
  simp_rw [split]
  rw [avgPaths_add, avgPaths_sum q _ (fun k => charge p x k)]
  exact le_trans (add_le_add (hd x) (Finset.sum_le_sum fun k hk =>
    he x k (Finset.mem_range.mp hk))) ht


/-- There is no ring charge and no prefix charge on a path with no combiner. -/
theorem charge_zero {q : ℕ} (p : Pos) (x : PathID) (i : Fin 10) (ps : Fin q → PathID)
    (h : ¬ hasComb p x ps) : charge p x i.val ps = 0 := by
  rw [charge_eq, blockPayoff_eq_direct_of_not_hasComb p x ps h i, sub_self, zero_mul]

/-- The three pieces use the same donor paths. A path with both a prefix
and a ring combiner contributes a prefix increment with a full ring suffix. -/
theorem rowMean_of_three (p : Pos) (q : ℕ) (hq : 1 ≤ q) (D R P : ℚ)
    (hd : ∀ x, avgPaths q (mixed p x 10) ≤ D)
    (hr : ∀ x, avgPaths q (fun ps => mixed p x 2 ps - mixed p x 10 ps) ≤ R)
    (hp : ∀ x, avgPaths q (fun ps => mixed p x 0 ps - mixed p x 2 ps) ≤ P)
    (ht : D + R + P ≤ (activeCaps.getD (q - 1) 0 : ℚ) / 10 ^ 42) :
    RowMean p (q-1) := by
  refine rowMean_of_avgPaths_le p q hq fun x => ?_
  change avgPaths q (fun ps => ∏ j : Fin 10, blockPayoff p x ps j) ≤ _
  have split (ps : Fin q → PathID) : (∏ j : Fin 10, blockPayoff p x ps j) =
      mixed p x 10 ps + (mixed p x 2 ps - mixed p x 10 ps) +
      (mixed p x 0 ps - mixed p x 2 ps) := by
    have hzero : mixed p x 0 ps = ∏ j : Fin 10, blockPayoff p x ps j := by simp [mixed]
    rw [hzero]
    ring
  simp_rw [split]
  rw [avgPaths_add, avgPaths_add]
  exact (add_le_add (add_le_add (hd x) (hr x)) (hp x)).trans ht

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

/-- Keep the common target path inside the expectation. In particular one
may average a target bit only after accounting for every other use of it. -/
theorem rowMean_of_target_average (p : Pos) (q : ℕ) (hq : 1 ≤ q)
    (h : avgPaths1 (fun x => avgPaths q (fun ps =>
          ∏ j : Fin 10, blockPayoff p x ps j)) ≤
      (activeCaps.getD (q-1) 0 : ℚ) / 10^42) : RowMean p (q-1) := by
  unfold RowMean
  rw [Nat.sub_add_cancel hq]
  have hpoint (a : Donors q) :
      point p (sampleSet p a) =
        ((∑ x : PathID, samplePathMass p a x : ℕ) : ENNReal) / (routes : ENNReal) := by
    rw [point_sampleSet_eq_sum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [div_eq_mul_inv]
  simp_rw [hpoint]
  rw [expectedValue_draws_div, Finset.sum_comm]
  have hden : 0 < routes ^ q * routes := by
    have : 0 < routes := by decide
    positivity
  have hid : routes ^ q * routes = (routes ^ q * rankCount ^ 10) * 2^50 := by
    calc
      routes ^ q * routes = routes ^ q * (2^50 * rankCount^10) := rfl
      _ = _ := by ring
  have he (x : PathID) :
      avgPaths q (fun ps => ∏ j : Fin 10, blockPayoff p x ps j) =
      ((∑ a : Donors q, samplePathMass p a x : ℕ) : ℚ) /
        ((routes ^ q * rankCount ^ 10 : ℕ) : ℚ) :=
    (sum_samplePathMass_div_eq_avgPaths p x).symm
  unfold avgPaths1 at h
  simp_rw [he] at h
  rw [← Finset.sum_div, div_div] at h
  have ha :
      ((∑ x : PathID, ∑ a : Donors q, samplePathMass p a x : ℕ) : ℚ) /
        ((routes ^ q * routes : ℕ) : ℚ) ≤
      (activeCaps.getD (q-1) 0 : ℚ) / ((10^42 : ℕ) : ℚ) := by
    rw [hid]
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using h
  have hb := (div_le_div_iff₀ (Nat.cast_pos.mpr hden)
    (Nat.cast_pos.mpr (by positivity : 0 < (10^42 : ℕ)))).mp ha
  apply frac_order hden (by positivity)
  exact_mod_cast hb

#print axioms rowMean_of_target_average

/-- Shared-target version of the numerical interface. Every occurrence of
the target in one summand uses the very same x. -/
theorem rowMean_of_three_average (p : Pos) (q : ℕ) (hq : 1 ≤ q) (D R P : ℚ)
    (hd : avgPaths1 (fun x => avgPaths q (mixed p x 10)) ≤ D)
    (hr : avgPaths1 (fun x => avgPaths q (fun ps => mixed p x 2 ps - mixed p x 10 ps)) ≤ R)
    (hp : avgPaths1 (fun x => avgPaths q (fun ps => mixed p x 0 ps - mixed p x 2 ps)) ≤ P)
    (ht : D + R + P ≤ (activeCaps.getD (q - 1) 0 : ℚ) / 10 ^ 42) :
    RowMean p (q-1) := by
  apply rowMean_of_target_average p q hq
  have split (x : PathID) (ps : Fin q → PathID) : (∏ j : Fin 10, blockPayoff p x ps j) =
      mixed p x 10 ps + (mixed p x 2 ps - mixed p x 10 ps) +
      (mixed p x 0 ps - mixed p x 2 ps) := by
    have hzero : mixed p x 0 ps = ∏ j : Fin 10, blockPayoff p x ps j := by simp [mixed]
    rw [hzero]
    ring
  have add1 (f g : PathID → ℚ) :
      avgPaths1 (fun x => f x + g x) = avgPaths1 f + avgPaths1 g := by
    unfold avgPaths1
    rw [Finset.sum_add_distrib, add_div]
  simp_rw [split, avgPaths_add]
  rw [add1,add1]
  exact (add_le_add (add_le_add hd hr) hp).trans ht

#print axioms rowMean_of_three_average

#print axioms charge_zero
#print axioms rowMean_of_three

#print axioms hit_stay_le
#print axioms charge_eq
#print axioms charge_nonneg
#print axioms rowMean_of_charges
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanWeighted
