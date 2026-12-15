import MeanWindowGain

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


namespace Window

theorem paidDelta_family (a : Family) :
    avgPaths1 (fun y => avgPaths 11 (paidDelta p y a)) ≤
      avgPaths 11 (fun ps => if hasCert p ps a then 1 else 0) * admission +
      eventMass (fun ps => hasCert p ps a = true ∧ jointCrowd p a ps) * windowCost := by
  rw [avg_swap (fun y => paidDelta p y a)]
  unfold eventMass avgPaths
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun ps _ => ?_
  refine (paidDelta_avg p a ps).trans_eq ?_
  split_ifs <;> rfl

theorem pay_diff (a : Family) (ha : a ∈ deepCases 0) :
    deepQuota p x 11 a - avgPaths 11 (unpaidDeep p x a) = avgPaths 11 (paidDelta p x a) := by
  have hl := (deep_shape _ ha).2.2.1
  have he : quota a 11 = a := by rw [← hl]; cases a; rfl
  have ep (ps : Fin 11 → PathID) : firstPaths 11 ps = ps := by rw [firstPaths_eq le_rfl]; rfl
  rw [deepQuota,hl,Finset.Icc_self,Finset.sum_singleton,Nat.choose_self,
    Nat.cast_one,one_mul,he]
  simp_rw [ep]
  unfold avgPaths
  rw [← sub_div,← Finset.sum_sub_distrib]
  rfl

theorem quota_remainder_bound :
    avgPaths1 (fun y => ∑ a ∈ deepCases 0, deepQuota p y 11 a) -
        avgPaths1 (fun y => quotaRemainder p y) ≤
      deepMassCeiling * admission + deepMassCeiling * (crowdRate + doubleRate) * windowCost := by
  have he (y : PathID) : (∑ a ∈ deepCases 0, deepQuota p y 11 a) - quotaRemainder p y =
      ∑ a ∈ deepCases 0, avgPaths 11 (paidDelta p y a) := by
    rw [quotaRemainder,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a ha => pay_diff p y a ha
  unfold avgPaths1
  rw [← sub_div,← Finset.sum_sub_distrib]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.sum_div]
  refine le_trans (Finset.sum_le_sum (s:=deepCases 0) fun a _ => paidDelta_family p a) ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (deep_hit_eleven p) admission_nn)
    (mul_le_mul_of_nonneg_right (joint_sum p) (windowCost_nonneg))


end Window

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
