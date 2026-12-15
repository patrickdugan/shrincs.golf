import MeanWindowJoint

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

noncomputable def unpaidDeep (a : Family) (ps : Fin 11 → PathID) : ℚ :=
  if hasCert p ps a ∧ ¬ jointCrowd p a ps then windowResidual p x ps (firstLive 11) a.l else 0

noncomputable def quotaRemainder : ℚ :=
  ∑ a ∈ deepCases 0, avgPaths 11 (unpaidDeep p x a)

def admission : ℚ := 1/10000000000 * windowCost

theorem admission_nn : 0 ≤ admission := mul_nonneg (by norm_num) (windowCost_nonneg)

noncomputable def paidDelta (a : Family) (ps : Fin 11 → PathID) : ℚ :=
  (if hasCert p ps a then value p x ps (firstLive 11) - value p x ps a.l else 0)
    - unpaidDeep p x a ps

theorem paidDelta_avg (a : Family) (ps : Fin 11 → PathID) :
    avgPaths1 (fun y => paidDelta p y a ps) ≤
      (if hasCert p ps a then (1:ℚ) else 0) * admission +
      (if hasCert p ps a ∧ jointCrowd p a ps then (1:ℚ) else 0) * windowCost := by
  have hk := (firstLive_le 11).trans (by decide : 9 ≤ 11)
  by_cases he : hasCert p ps a = true
  · by_cases hc : jointCrowd p a ps
    · simp only [paidDelta,unpaidDeep,he,hc,not_true_eq_false,and_false,if_false,sub_zero,
        and_self,if_true,one_mul]
      exact (gain_window p ps _ _ hk).trans (le_add_of_nonneg_left admission_nn)
    · simp only [paidDelta,unpaidDeep,he,if_true,hc,not_false_eq_true,and_self,and_false,
        if_false,one_mul,zero_mul,add_zero]
      exact windowResidual_avg p ps _ _ hk
  · simp [paidDelta,unpaidDeep,he,avgPaths1]


end Window

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
