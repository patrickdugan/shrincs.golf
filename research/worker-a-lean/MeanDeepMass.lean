import MeanShapeBound
import MeanDeepScale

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

theorem deep_case_count : (deepCases 0).card ≤ 66090 := by
  apply Finset.card_image_le.trans
  apply (Finset.card_filter_le ..).trans
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact le_rfl

theorem deep_mass_single {a : Family} (ha : a ∈ deepCases 0) :
    sizeMass a 11 11 ≤ 9136 * 39916800 * (1/2048)^11 := by
  have hn : (((quota a 11).certs 11).card : ℚ) ≤ 9136 := by
    exact_mod_cast deep_card_eleven ha
  rw [sizeMass,show Nat.descFactorial 11 11 = 39916800 by decide]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem deep_mass_eleven :
    (∑ a ∈ deepCases 0, sizeMass a 11 11) ≤ deepMassCeiling := by
  refine (Finset.sum_le_sum (fun _ ha => deep_mass_single ha)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← deep_scale]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast deep_case_count) (by positivity)

theorem deep_hit_eleven :
    (∑ a ∈ deepCases 0, avgPaths 11 (fun ps =>
      if hasCert p ps a then 1 else 0)) ≤ deepMassCeiling := by
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) deep_mass_eleven
  obtain ⟨_,hv,hl,hlo,hhi⟩ := deep_shape _ ha
  have h := hasCert_mass p (q:=11) (m:=11) le_rfl hv
    (show a.l + a.k ≤ 49 by have := hv.2.1; omega)
  have he : quota a 11 = a := by rw [← hl]; cases a; rfl
  rw [Nat.choose_self,Nat.cast_one,one_mul,he] at h
  have ep (ps : Fin 11 → PathID) : firstPaths 11 ps = ps := by
    rw [firstPaths_eq le_rfl]
    rfl
  simp_rw [ep] at h
  exact h

theorem conditional_le_one (a : Family) (m : ℕ) (G : (Fin q → PathID) → ℚ)
    (hg : ∀ ps, G ps ≤ 1) : conditionalQuota p a m G ≤ 1 := by
  have hn : 0 ≤ onQuota p a m (q:=q) (fun _ => 1) :=
    avgPaths_nonneg q (fun _ => by split <;> norm_num)
  unfold conditionalQuota
  rcases hn.eq_or_lt with he|hp
  · rw [← he,div_zero]
    exact zero_le_one
  rw [div_le_iff₀ hp,one_mul]
  unfold onQuota avgPaths
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ps _ => ?_) (by positivity)
  split
  · exact hg ps
  · exact le_rfl

theorem deep_profile_eleven : deepProfile p x 11 ≤ deepMassCeiling := by
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) deep_mass_eleven
  have hl := (deep_shape _ ha).2.2.1
  rw [profile,hl,Finset.Icc_self,Finset.sum_singleton]
  refine mul_le_of_le_one_right (by unfold sizeMass; positivity) ?_
  apply conditional_le_one
  intro ps
  exact (sub_le_self _ (Finset.prod_nonneg fun b _ => pay_nonneg p x ps _ b)).trans
    (Finset.prod_le_one (fun b _ => pay_nonneg p x ps _ b)
      (fun b _ => pay_le_one p x ps _ b))

theorem deep_profile_avg_eleven :
    avgPaths1 (fun y => deepProfile p y 11) < 906605 / 10^26 := by
  refine lt_of_le_of_lt ?_ deep_scale_decimal
  unfold avgPaths1
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ =>
    deep_profile_eleven p y)) (by positivity)) ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  norm_num [div_le_iff₀]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
