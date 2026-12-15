import MeanDeepMass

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

theorem miss_final_zero (ps : Fin q → PathID) (k : ℕ) (hk : k ≤ 49)
    (h : ∀ j, (pathOf p x).index 49 ≠ (pathOf p (ps j)).index 49) :
    value p x ps k = 0 := by
  have hd : dOf p x ps 9 4 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    rw [if_pos (by decide)] at he
    exact h j he.symm
  have hm : mask p x ps k 9 4 = false := by
    rw [mask,if_neg (show ¬5*(9:Fin 10).val+(4:Fin 5).val < k from not_lt.mpr hk)]
    unfold mcOf
    apply decide_eq_false
    intro hu
    exact (Nat.lt_irrefl 49) hu.1
  have hz : pay p x ps k 9 = 0 :=
    Mean.cdf5_avgK_eq_E0_zero q _ _ ⟨4,hm,hd⟩
  exact Finset.prod_eq_zero (Finset.mem_univ 9) hz

theorem value_avg_final (ps : Fin q → PathID) (k : ℕ) (hk : k ≤ 49) :
    avgPaths1 (fun y => value p y ps k) ≤ (q : ℚ) * marginal 39 := by
  let W (y : PathID) (d : Fin q) : ℚ :=
    if (pathOf p y).index 49 = (pathOf p (ps d)).index 49 then 1 else 0
  have hu (y : PathID) : value p y ps k ≤ ∑ d, W y d := by
    have hn (d : Fin q) : 0 ≤ W y d := by unfold W; split <;> norm_num
    by_cases h : ∃ j, (pathOf p y).index 49 = (pathOf p (ps j)).index 49
    · obtain ⟨j,hj⟩ := h
      have hb : value p y ps k ≤ 1 := Finset.prod_le_one
        (fun b _ => pay_nonneg p y ps k b) (fun b _ => pay_le_one p y ps k b)
      have he : W y j = 1 := if_pos hj
      exact hb.trans (he ▸ Finset.single_le_sum (fun d _ => hn d) (Finset.mem_univ j))
    · rw [miss_final_zero p y ps k hk (not_exists.mp h)]
      exact Finset.sum_nonneg fun d _ => hn d
  have hsum : avgPaths1 (fun y => ∑ d, W y d) =
      ∑ d, avgPaths1 (fun y => W y d) := by
    unfold avgPaths1
    rw [Finset.sum_comm,Finset.sum_div]
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hu y)
    (by positivity)) ?_
  change avgPaths1 (fun y => ∑ d, W y d) ≤ _
  rw [hsum]
  refine le_trans (Finset.sum_le_sum fun d _ =>
    avgPaths1_index_le p 39 ((pathOf p (ps d)).index 49) le_rfl) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem gain_avg_final (ps : Fin q → PathID) (k j : ℕ) (hk : k ≤ 49) :
    avgPaths1 (fun y => value p y ps k - value p y ps j) ≤ (q : ℚ) * marginal 39 := by
  refine le_trans ?_ (value_avg_final p ps k hk)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun y _ => sub_le_self _
    (Finset.prod_nonneg fun b _ => pay_nonneg p y ps j b)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
