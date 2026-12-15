import MeanCrowd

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

noncomputable def unpaidDeep (a : Family) (ps : Fin 11 → PathID) : ℚ :=
  if hasCert p ps a ∧ ¬ crowded p a ps then residual p x ps (firstLive 11) a.l else 0

noncomputable def quotaRemainder : ℚ :=
  ∑ a ∈ deepCases 0, avgPaths 11 (unpaidDeep p x a)

def admission : ℚ := 1/200000000000 * fourCost 11

theorem admission_nn : 0 ≤ admission := mul_nonneg (by norm_num) (fourCost_nonneg _)

noncomputable def paidDelta (a : Family) (ps : Fin 11 → PathID) : ℚ :=
  (if hasCert p ps a then value p x ps (firstLive 11) - value p x ps a.l else 0)
    - unpaidDeep p x a ps

theorem paidDelta_avg (a : Family) (ps : Fin 11 → PathID) :
    avgPaths1 (fun y => paidDelta p y a ps) ≤
      (if hasCert p ps a then (1:ℚ) else 0) * admission +
      (if hasCert p ps a ∧ crowded p a ps then (1:ℚ) else 0) * fourCost 11 := by
  have hk := (firstLive_le 11).trans (by decide : 9 ≤ 11)
  by_cases he : hasCert p ps a = true
  · by_cases hc : crowded p a ps
    · simp only [paidDelta,unpaidDeep,he,hc,not_true_eq_false,and_false,if_false,sub_zero,
        and_self,if_true,one_mul]
      exact (gain_four p ps _ _ hk).trans (le_add_of_nonneg_left admission_nn)
    · simp only [paidDelta,unpaidDeep,he,if_true,hc,not_false_eq_true,and_self,and_false,
        if_false,one_mul,zero_mul,add_zero]
      exact residual_avg p ps _ _ hk
  · simp [paidDelta,unpaidDeep,he,avgPaths1]

theorem avg_swap (F : PathID → (Fin q → PathID) → ℚ) :
    avgPaths1 (fun y => avgPaths q (F y)) =
      avgPaths q (fun ps => avgPaths1 (fun y => F y ps)) := by
  unfold avgPaths avgPaths1
  rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_comm,div_right_comm]

theorem paidDelta_family (a : Family) :
    avgPaths1 (fun y => avgPaths 11 (paidDelta p y a)) ≤
      avgPaths 11 (fun ps => if hasCert p ps a then 1 else 0) * admission +
      eventMass (fun ps => hasCert p ps a = true ∧ crowded p a ps) * fourCost 11 := by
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
      deepMassCeiling * admission + deepMassCeiling * crowdRate * fourCost 11 := by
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
    (mul_le_mul_of_nonneg_right (crowd_sum p) (fourCost_nonneg _))

theorem quota_remainder_numeric :
    avgPaths1 (fun y => ∑ a ∈ deepCases 0, deepQuota p y 11 a) -
        avgPaths1 (fun y => quotaRemainder p y) < deepRoom - 60 / 10^39 := by
  refine lt_of_le_of_lt (quota_remainder_bound p) ?_
  norm_num [deepRoom,deepMassCeiling,admission,crowdRate,fourCost,screenCost]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
