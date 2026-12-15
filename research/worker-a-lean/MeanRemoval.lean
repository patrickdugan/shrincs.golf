import MeanDoubleCrowd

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

noncomputable def afterRemoving (E : Family → (Fin 11 → PathID) → Prop) : ℚ :=
  ∑ a ∈ deepCases 0, avgPaths 11 (fun ps => if E a ps then 0 else unpaidDeep p x a ps)

theorem residual_avg_four {a : Family} (ha : a ∈ deepCases 0) (ps : Fin 11 → PathID) :
    avgPaths1 (fun y => unpaidDeep p y a ps) ≤ fourCost 11 := by
  refine le_trans ?_ (gain_four p ps (firstLive 11) a.l
    ((firstLive_le _).trans (by decide : 9 ≤ 11)))
  have hn (y : PathID) : 0 ≤ value p y ps (firstLive 11) - value p y ps a.l ∨
      a.l < firstLive 11 := by
    by_cases h : firstLive 11 ≤ a.l
    · rw [← telescope p y ps _ _ h]
      exact Or.inl (Finset.sum_nonneg fun i _ => gain_nonneg p y ps i)
    exact Or.inr (lt_of_not_ge h)
  unfold avgPaths1
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
  have hl := (deep_shape _ ha).2.2.2.1
  have hu := firstLive_le 11
  have h := (hn y).resolve_right (by omega)
  unfold unpaidDeep residual
  split_ifs <;> first | exact h | exact le_rfl

theorem remove_one (E : Family → (Fin 11 → PathID) → Prop) {a : Family}
    (ha : a ∈ deepCases 0) :
    avgPaths1 (fun y => avgPaths 11 (unpaidDeep p y a)) -
      avgPaths1 (fun y => avgPaths 11 (fun ps => if E a ps then 0 else unpaidDeep p y a ps)) ≤
      eventMass (fun ps => hasCert p ps a = true ∧ E a ps) * fourCost 11 := by
  rw [avg_swap (fun y => unpaidDeep p y a),
    avg_swap (fun y ps => if E a ps then 0 else unpaidDeep p y a ps)]
  unfold eventMass avgPaths
  rw [← sub_div,← Finset.sum_sub_distrib,div_mul_eq_mul_div,Finset.sum_mul]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ps _ => ?_) (by positivity)
  by_cases h : E a ps
  · by_cases he : hasCert p ps a = true
    · simp only [h,he,and_self,if_true,one_mul]
      have hz : avgPaths1 (fun _ => 0) = 0 := by simp [avgPaths1]
      rw [hz,sub_zero]
      exact residual_avg_four p ha ps
    · simp [unpaidDeep,he,h,avgPaths1]
  · simp [h]

theorem removal_cost (E : Family → (Fin 11 → PathID) → Prop) :
    avgPaths1 (fun y => quotaRemainder p y) - avgPaths1 (fun y => afterRemoving p y E) ≤
      (∑ a ∈ deepCases 0, eventMass (fun ps => hasCert p ps a = true ∧ E a ps)) * fourCost 11 := by
  unfold quotaRemainder afterRemoving avgPaths1
  rw [Finset.sum_comm (s:=Finset.univ) (t:=deepCases 0),
    Finset.sum_comm (s:=Finset.univ) (t:=deepCases 0),
    Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_le_sum fun _ ha => remove_one p E ha

theorem two_crowds_bound :
    avgPaths1 (fun y => ∑ a ∈ deepCases 0, deepQuota p y 11 a) -
      avgPaths1 (fun y => afterRemoving p y (doubleCrowd p)) < deepRoom - 31 / 10^39 := by
  have hn := mul_le_mul_of_nonneg_right (double_sum p) (fourCost_nonneg 11)
  have h := add_le_add (quota_remainder_bound p) ((removal_cost p (doubleCrowd p)).trans hn)
  rw [sub_add_sub_cancel] at h
  refine lt_of_le_of_lt h ?_
  norm_num [deepRoom,deepMassCeiling,admission,crowdRate,doubleRate,fourCost,screenCost]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
