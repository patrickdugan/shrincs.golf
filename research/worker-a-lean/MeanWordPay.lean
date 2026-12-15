import MeanOneWord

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

/-- Restrict an endpoint difference to histories with at least four
blocks paid entirely from a single word. The donor may vary by block. -/
noncomputable def manyWords (ps : Fin q → PathID) (k j : ℕ) : ℚ :=
  if 4 ≤ (wordBlocks p x ps k).card then value p x ps k - value p x ps j else 0

noncomputable def fewWords (ps : Fin q → PathID) (k j : ℕ) : ℚ :=
  if (wordBlocks p x ps k).card < 4 then value p x ps k - value p x ps j else 0

theorem many_screen (ps : Fin q → PathID) (k j : ℕ) (hk : k ≤ 11) :
    manyWords p x ps k j ≤ (1/1190 : ℚ)^4 * screen p ps [49,38,27,16] x := by
  have hs := screen_nonneg p ps [49,38,27,16] x
  have hn : 0 ≤ (1/1190 : ℚ)^4 * screen p ps [49,38,27,16] x := mul_nonneg (by norm_num) hs
  unfold manyWords
  split
  · rename_i h
    refine (sub_le_self _ (Finset.prod_nonneg fun b _ => pay_nonneg p x ps j b)).trans ?_
    have hv := value_le_screen p x ps k hk [49,38,27,16] (by decide)
    have he : screen p ps [49,38,27,16] x = 1 ∨ screen p ps [49,38,27,16] x = 0 := by
      unfold screen; split <;> simp
    rcases he with he|he
    · rw [he,mul_one]
      exact (value_le_words p x ps k).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    · rw [he,mul_zero]
      exact hv.trans_eq he
  · exact hn

def manyPrice (q : ℕ) : ℚ := (1/1190 : ℚ)^4 * fourCost q

theorem manyPrice_nn (q : ℕ) : 0 ≤ manyPrice q := mul_nonneg (by norm_num) (fourCost_nonneg q)

theorem gain_many (ps : Fin q → PathID) (k j : ℕ) (hk : k ≤ 11) :
    avgPaths1 (fun y => manyWords p y ps k j) ≤ manyPrice q := by
  have hr : ∀ i ∈ [49,38,27,16], 11 ≤ i ∧ i ≤ 49 := by decide
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (screen_many p ps _ hr (by decide))
    (by norm_num : 0 ≤ (1/1190 : ℚ)^4))
  unfold avgPaths1
  rw [← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => many_screen p y ps k j hk)
    (by positivity)

noncomputable def deepWordPart (q : ℕ) : ℚ :=
  ∑ a ∈ deepCases 0, profile p a (fun ps : Fin q → PathID =>
    manyWords p x ps (firstLive q) a.l)

noncomputable def deepFewPart (q : ℕ) : ℚ :=
  ∑ a ∈ deepCases 0, profile p a (fun ps : Fin q → PathID =>
    fewWords p x ps (firstLive q) a.l)

theorem avg1_conditional_many (a : Family) (m k j : ℕ) (hk : k ≤ 11) (q : ℕ) :
    avgPaths1 (fun y => conditionalQuota p a m
      (fun ps : Fin q → PathID => manyWords p y ps k j)) ≤
        manyPrice q := by
  let G (y : PathID) (ps : Fin q → PathID) := manyWords p y ps k j
  let P := onQuota p a m (q:=q) (fun _ => 1)
  have hn : 0 ≤ P := avgPaths_nonneg q (fun _ => by split <;> norm_num)
  have hp : 0 ≤ manyPrice q := manyPrice_nn q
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
    exact gain_many p ps k j hk
  · rw [mul_zero]

theorem deep_gain_many :
    avgPaths1 (fun y => deepWordPart p y 11) ≤ deepMassCeiling * manyPrice 11 := by
  let H (a : Family) (y : PathID) := conditionalQuota p a 11
    (fun ps : Fin 11 → PathID => manyWords p y ps (firstLive 11) a.l)
  have eq (y : PathID) :
      deepWordPart p y 11 = ∑ a ∈ deepCases 0, sizeMass a 11 11 * H a y := by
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
    (manyPrice_nn _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (mass_nn _ _ _)
  have hm := avg1_conditional_many p a 11 (firstLive 11) a.l
    ((firstLive_le _).trans (by decide : 9 ≤ 11)) 11
  exact hm



theorem deep_many_numeric :
    avgPaths1 (fun y => deepWordPart p y 11) < 36 / 10^39 := by
  refine lt_of_le_of_lt (deep_gain_many p) ?_
  norm_num [deepMassCeiling,manyPrice,fourCost,screenCost]

theorem deep_many_under_room :
    avgPaths1 (fun y => deepWordPart p y 11) < deepRoom / 12 := by
  refine lt_trans (deep_many_numeric p) ?_
  norm_num [deepRoom]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
