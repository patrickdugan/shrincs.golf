import MeanWindowRank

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

def jointCrowd (a : Family) (ps : Fin 11 → PathID) := crowded p a ps ∨ doubleCrowd p a ps

theorem joint_sum : (∑ a ∈ deepCases 0,
    eventMass (fun ps => hasCert p ps a = true ∧ jointCrowd p a ps)) ≤
    deepMassCeiling * (crowdRate + doubleRate) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (crowd_sum p) (double_sum p))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold eventMass avgPaths
  rw [← add_div,← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ps _ => ?_) (by positivity)
  unfold jointCrowd
  by_cases ha : hasCert p ps a = true <;> by_cases hb : crowded p a ps <;>
    by_cases hc : doubleCrowd p a ps <;> norm_num [ha,hb,hc]

end Window

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
