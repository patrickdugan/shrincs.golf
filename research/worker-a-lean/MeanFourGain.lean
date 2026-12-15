import MeanScreens

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open MeanChain MeanDP MeanSingle GateC.Renewal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
variable {q : ℕ} (p : Pos) (x : PathID)


open Classical

def fourCost (q : ℕ) := screenCost q [49,38,27,16]

theorem fourCost_nonneg (q : ℕ) : 0 ≤ fourCost q := by
  simp only [fourCost,screenCost]
  positivity

theorem gain_four (ps : Fin q → PathID) (k j : ℕ) (hk : k ≤ 11) :
    avgPaths1 (fun y => value p y ps k - value p y ps j) ≤ fourCost q := by
  have hr : ∀ i ∈ [49,38,27,16], 11 ≤ i ∧ i ≤ 49 := by decide
  refine le_trans ?_ (screen_many p ps _ hr (by decide))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum (fun y _ => ?_)
  exact (sub_le_self _ (Finset.prod_nonneg fun b _ => pay_nonneg p y ps j b)).trans
    (value_le_screen p y ps k hk _ hr)

theorem avg1_conditional_four (a : Family) (m k j : ℕ) (hk : k ≤ 11) (q : ℕ) :
    avgPaths1 (fun y => conditionalQuota p a m
      (fun ps : Fin q → PathID => value p y ps k - value p y ps j)) ≤
        fourCost q := by
  let G (y : PathID) (ps : Fin q → PathID) := value p y ps k - value p y ps j
  let P := onQuota p a m (q:=q) (fun _ => 1)
  have hn : 0 ≤ P := avgPaths_nonneg q (fun _ => by split <;> norm_num)
  have hp : 0 ≤ fourCost q := fourCost_nonneg q
  have he : avgPaths1 (fun y => conditionalQuota p a m (G y)) =
      avgPaths1 (fun y => onQuota p a m (G y)) / P := by
    unfold conditionalQuota avgPaths1
    rw [← Finset.sum_div,div_right_comm]
  change avgPaths1 (fun y => conditionalQuota p a m (G y)) ≤ _
  rw [he,avg1_onQuota]
  rcases hn.eq_or_lt with hz|hl
  · rw [← hz,div_zero]; exact hp
  rw [div_le_iff₀ hl]
  unfold P onQuota avgPaths
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ps _ => ?_) (by positivity)
  split
  · rw [mul_one]
    exact gain_four p ps k j hk
  · rw [mul_zero]

theorem deep_gain_four :
    avgPaths1 (fun y => deepProfile p y 11) ≤ deepMassCeiling * fourCost 11 := by
  let H (a : Family) (y : PathID) := conditionalQuota p a 11
    (fun ps : Fin 11 → PathID => value p y ps (firstLive 11) - value p y ps a.l)
  have eq (y : PathID) :
      deepProfile p y 11 = ∑ a ∈ deepCases 0, sizeMass a 11 11 * H a y := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [profile,(deep_shape _ ha).2.2.1,Finset.Icc_self,Finset.sum_singleton]
  simp_rw [eq]
  have he : avgPaths1 (fun y => ∑ a ∈ deepCases 0, sizeMass a 11 11 * H a y) =
      ∑ a ∈ deepCases 0, sizeMass a 11 11 * avgPaths1 (H a) := by
    unfold avgPaths1
    rw [Finset.sum_comm,Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum,mul_div_assoc]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right deep_mass_eleven
    (fourCost_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (mass_nn _ _ _)
  have hm := avg1_conditional_four p a 11 (firstLive 11) a.l
    ((firstLive_le _).trans (by decide : 9 ≤ 11)) 11
  exact hm


theorem deep_gain_four_numeric :
    avgPaths1 (fun y => deepProfile p y 11) < 71 / 10^27 := by
  refine lt_of_le_of_lt (deep_gain_four p) ?_
  norm_num [deepMassCeiling,fourCost,screenCost]

/-- Even checking every possible layer cannot remove a target which
is one of the donors. This lower bound applies to the screen, not to gain. -/
theorem screen_floor (ps : Fin q → PathID) (d : Fin q) (is : List ℕ) :
    1 / (2 : ℚ)^50 ≤ avgPaths1 (screen p ps is) := by
  have hh (i : ℕ) (_ : i ∈ is) : (pathOf p (ps d)).index i ∈ candidates p ps i :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩))
  have he : screen p ps is (ps d) = 1 := if_pos hh
  unfold avgPaths1
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact he ▸ Finset.single_le_sum (fun y _ => screen_nonneg p ps is y) (Finset.mem_univ (ps d))

theorem screen_exceeds_deep_allocation (ps : Fin 11 → PathID) (is : List ℕ) :
    deepRoom < deepMassCeiling * avgPaths1 (screen p ps is) := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (screen_floor p ps 0 is)
    (by norm_num [deepMassCeiling]))
  norm_num [deepRoom,deepMassCeiling]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
