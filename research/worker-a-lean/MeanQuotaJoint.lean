import MeanQuotaBound
import MeanQuotaRooms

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
theorem avgPaths1_distrib (g h : PathID → ℚ) :
    avgPaths1 (fun y => g y + h y) = avgPaths1 g + avgPaths1 h := by
  unfold avgPaths1
  rw [Finset.sum_add_distrib,add_div]

theorem eleven_aggregate
    (hd : seamDirectExact 11 + ringCombBothDirectExact 11 ≤ directRoom)
    (hl : avgPaths1 (fun y => localProfile origin y 11) ≤ localRoom)
    (ht : avgPaths1 (fun y => deepProfile origin y 11) ≤ deepRoom) :
    rowPrice origin 11 ≤ 73377005 / 10^42 := by
  have hs := (avgPaths1_distrib (fun y => localProfile origin y 11)
    (fun y => deepProfile origin y 11)).trans_le (add_le_add hl ht)
  exact (rowPrice_le_profileBound origin 11).trans ((add_le_add hd hs).trans room_check)

theorem eleven_of_aggregate
    (hd : seamDirectExact 11 + ringCombBothDirectExact 11 ≤ directRoom)
    (hl : avgPaths1 (fun y => localProfile origin y 11) ≤ localRoom)
    (ht : avgPaths1 (fun y => deepProfile origin y 11) ≤ deepRoom) :
    RowMean origin 10 := by
  apply eleven_of_split
  rw [← live_eleven]
  exact eleven_aggregate hd hl ht
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
