import MeanPartialBlock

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

/-- Histories for which neither the exact one- or two-word projections
nor the five-coordinate rank bound gives the required attenuation. -/
noncomputable def residual (ps : Fin q → PathID) (k j : ℕ) : ℚ :=
  if 1 / 200000000000 < rankProduct p x ps k then value p x ps k - value p x ps j else 0

theorem residual_support (ps : Fin q → PathID) {k j : ℕ}
    (h : residual p x ps k j ≠ 0) :
    (∑ b, credit p x ps k b) < 8 ∧ (wordBlocks p x ps k).card < 4 := by
  unfold residual at h
  split at h
  · rename_i he
    constructor
    · exact lt_of_not_ge fun hn => he.not_ge (eight_credits p x ps k hn)
    · refine lt_of_not_ge fun hn => he.not_ge ((rank_le_words p x ps k).trans ?_)
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num)
  · contradiction

theorem residual_avg (ps : Fin q → PathID) (k j : ℕ) (hk : k ≤ 11) :
    avgPaths1 (fun y => value p y ps k - value p y ps j - residual p y ps k j) ≤
      1 / 200000000000 * fourCost q := by
  have hr : ∀ i ∈ [49,38,27,16], 11 ≤ i ∧ i ≤ 49 := by decide
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (screen_many p ps _ hr (by decide))
    (by norm_num : 0 ≤ (1/200000000000 : ℚ)))
  unfold avgPaths1
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
  unfold residual
  split
  · rw [sub_self]
    exact mul_nonneg (by norm_num) (screen_nonneg ..)
  · rename_i h
    rw [sub_zero]
    refine (sub_le_self _ (Finset.prod_nonneg fun b _ => pay_nonneg p y ps j b)).trans ?_
    have hv := value_le_screen p y ps k hk [49,38,27,16] hr
    have he : screen p ps [49,38,27,16] y = 1 ∨ screen p ps [49,38,27,16] y = 0 := by
      unfold screen; split <;> simp
    rcases he with he|he
    · rw [he,mul_one]
      exact (value_le_rank p y ps k).trans (le_of_not_gt h)
    · rw [he,mul_zero]
      exact hv.trans_eq he

theorem conditional_avg_le (a : Family) (m : ℕ)
    (G : PathID → (Fin q → PathID) → ℚ) (B : ℚ) (hb : 0 ≤ B)
    (hg : ∀ ps, avgPaths1 (fun y => G y ps) ≤ B) :
    avgPaths1 (fun y => conditionalQuota p a m (G y)) ≤ B := by
  let P := onQuota p a m (q:=q) (fun _ => 1)
  have hn : 0 ≤ P := avgPaths_nonneg q (fun _ => by split <;> norm_num)
  have he : avgPaths1 (fun y => conditionalQuota p a m (G y)) =
      avgPaths1 (fun y => onQuota p a m (G y)) / P := by
    unfold conditionalQuota avgPaths1
    rw [← Finset.sum_div,div_right_comm]
  rw [he,avg1_onQuota]
  rcases hn.eq_or_lt with hz|hl
  · rw [← hz,div_zero]; exact hb
  rw [div_le_iff₀ hl]
  unfold P onQuota avgPaths
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ps _ => ?_) (by positivity)
  split
  · rw [mul_one]; exact hg ps
  · rw [mul_zero]

noncomputable def deepResidual (q : ℕ) : ℚ :=
  ∑ a ∈ deepCases 0, profile p a (fun ps : Fin q → PathID =>
    residual p x ps (firstLive q) a.l)

theorem deep_residual_le :
    avgPaths1 (fun y => deepProfile p y 11) - avgPaths1 (fun y => deepResidual p y 11) ≤
      deepMassCeiling * (1 / 200000000000 * fourCost 11) := by
  let G (a : Family) (y : PathID) (ps : Fin 11 → PathID) :=
    value p y ps (firstLive 11) - value p y ps a.l - residual p y ps (firstLive 11) a.l
  have he (y : PathID) :
      deepProfile p y 11 - deepResidual p y 11 =
        ∑ a ∈ deepCases 0, sizeMass a 11 11 * conditionalQuota p a 11 (G a y) := by
    unfold deepProfile deepResidual
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [profile,(deep_shape _ ha).2.2.1,Finset.Icc_self,Finset.sum_singleton,← mul_sub]
    apply congrArg (sizeMass a 11 11 * ·)
    let A (ps : Fin 11 → PathID) := value p y ps (firstLive 11) - value p y ps a.l
    let C (ps : Fin 11 → PathID) := residual p y ps (firstLive 11) a.l
    have hG : (fun ps => G a y ps + C ps) = A := by
      funext ps
      exact sub_add_cancel _ _
    rw [sub_eq_iff_eq_add,← conditional_add,hG]
  have hn : 0 ≤ 1 / 200000000000 * fourCost 11 :=
    mul_nonneg (by norm_num) (fourCost_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right deep_mass_eleven hn)
  unfold avgPaths1
  rw [← sub_div,← Finset.sum_sub_distrib]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (conditional_avg_le p a 11 (G a) _ hn
    (fun ps => residual_avg p ps _ _ ((firstLive_le _).trans (by decide : 9 ≤ 11))))
    (mass_nn _ _ _)

theorem deep_partial_numeric :
    avgPaths1 (fun y => deepProfile p y 11) - avgPaths1 (fun y => deepResidual p y 11) <
      deepRoom - 99/10^39 := by
  refine lt_of_le_of_lt (deep_residual_le p) ?_
  norm_num [deepRoom,deepMassCeiling,fourCost,screenCost]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
