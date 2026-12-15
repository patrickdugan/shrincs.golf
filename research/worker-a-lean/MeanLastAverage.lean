import MeanLastGain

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

theorem avg1_onQuota (a : Family) (m : ℕ) (G : PathID → (Fin q → PathID) → ℚ) :
    avgPaths1 (fun y => onQuota p a m (G y)) =
      onQuota p a m (fun ps => avgPaths1 (fun y => G y ps)) := by
  unfold onQuota avgPaths avgPaths1
  rw [← Finset.sum_div,Finset.sum_comm,div_right_comm]
  apply congrArg (· / ((2^50:ℚ)^q))
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ps _ => ?_
  split
  · rename_i h
    simp only [if_pos h]
  · rename_i h
    simp [h]

theorem avg1_conditional_final (a : Family) (m k j : ℕ) (hk : k ≤ 49) (q : ℕ) :
    avgPaths1 (fun y => conditionalQuota p a m
      (fun ps : Fin q → PathID => value p y ps k - value p y ps j)) ≤
        (q : ℚ) * marginal 39 := by
  let G (y : PathID) (ps : Fin q → PathID) := value p y ps k - value p y ps j
  let P := onQuota p a m (q:=q) (fun _ => 1)
  have hn : 0 ≤ P := avgPaths_nonneg q (fun _ => by split <;> norm_num)
  have hp : 0 ≤ (q : ℚ) * marginal 39 := mul_nonneg (Nat.cast_nonneg _) (marginal_nn _)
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
    exact gain_avg_final p ps k j hk
  · rw [mul_zero]

theorem mass_nn (a : Family) (q m : ℕ) : 0 ≤ sizeMass a q m := by
  unfold sizeMass
  positivity

theorem deep_gain_eleven :
    avgPaths1 (fun y => deepProfile p y 11) ≤ deepMassCeiling * (11 * marginal 39) := by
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
    (mul_nonneg (by norm_num) (marginal_nn _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (mass_nn _ _ _)
  have hm := avg1_conditional_final p a 11 (firstLive 11) a.l
    ((firstLive_le _).trans (by decide : 9 ≤ 49)) 11
  norm_num only [Nat.cast_ofNat] at hm
  exact hm

theorem deep_gain_numeric :
    avgPaths1 (fun y => deepProfile p y 11) < 49 / 10^24 := by
  refine lt_of_le_of_lt (deep_gain_eleven p) ?_
  have he := (marginal_step_rat (Nat.zero_le 39) le_rfl).trans_eq marginal_zero
  have hn : 0 ≤ deepMassCeiling := by norm_num [deepMassCeiling]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0 : ℚ) ≤ 11)) hn) (by norm_num [deepMassCeiling])
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
