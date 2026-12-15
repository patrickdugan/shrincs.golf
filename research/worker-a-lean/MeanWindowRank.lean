import MeanRemoval
import MeanWindowScreen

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

def windowCost := windowTestCost [49,38,27,16]

theorem windowCost_nonneg : 0 ≤ windowCost := by
  simp only [windowCost,windowTestCost]
  positivity

theorem gain_window (ps : Fin 11 → PathID) (k j : ℕ) (hk : k ≤ 11) :
    avgPaths1 (fun y => value p y ps k - value p y ps j) ≤ windowCost := by
  have hr : ∀ i ∈ [49,38,27,16], 11 ≤ i ∧ i ≤ 49 := by decide
  refine le_trans ?_ (windowTest_many p ps _ (fun _ h => h) hr (by decide))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum (fun y _ => ?_)
  exact (sub_le_self _ (Finset.prod_nonneg fun b _ => pay_nonneg p y ps j b)).trans
    (value_le_windowTest p y ps k hk _ hr)

noncomputable def windowResidual (ps : Fin 11 → PathID) (k j : ℕ) : ℚ :=
  if 1 / 10000000000 < rankProduct p x ps k then value p x ps k - value p x ps j else 0

theorem windowResidual_avg (ps : Fin 11 → PathID) (k j : ℕ) (hk : k ≤ 11) :
    avgPaths1 (fun y => value p y ps k - value p y ps j - windowResidual p y ps k j) ≤
      1 / 10000000000 * windowCost := by
  have hr : ∀ i ∈ [49,38,27,16], 11 ≤ i ∧ i ≤ 49 := by decide
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (windowTest_many p ps _ (fun _ h => h) hr (by decide))
    (by norm_num : 0 ≤ (1/10000000000 : ℚ)))
  unfold avgPaths1
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
  unfold windowResidual
  split
  · rw [sub_self]
    exact mul_nonneg (by norm_num) (windowTest_nonneg ..)
  · rename_i h
    rw [sub_zero]
    refine (sub_le_self _ (Finset.prod_nonneg fun b _ => pay_nonneg p y ps j b)).trans ?_
    have hv := value_le_windowTest p y ps k hk [49,38,27,16] hr
    have he : windowTest p ps [49,38,27,16] y = 1 ∨ windowTest p ps [49,38,27,16] y = 0 := by
      unfold windowTest; split <;> simp
    rcases he with he|he
    · rw [he,mul_one]
      exact (value_le_rank p y ps k).trans (le_of_not_gt h)
    · rw [he,mul_zero]
      exact hv.trans_eq he


end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
