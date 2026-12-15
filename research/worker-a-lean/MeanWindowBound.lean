import MeanWindowDelta
import MeanWindowNum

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


theorem paid_bound :
    avgPaths1 (fun y => ∑ a ∈ deepCases 0, deepQuota p y 11 a) -
      avgPaths1 (fun y => quotaRemainder p y) < deepRoom - 141 / 10^39 := by
  exact lt_of_le_of_lt (quota_remainder_bound p) numeric

end Window

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
