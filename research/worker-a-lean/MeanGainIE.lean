import MeanMarginal
import CodeWMeanExactCov

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb
open GateC.Renewal (activeCaps)
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
variable {q : ℕ} (p : Pos) (x : PathID) (ps : Fin q → PathID)

/-- The signed coefficient is positive for odd sets because this is a loss
when removing one cut. Every donor has to miss all requested coordinates. -/
def singleIE (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) : ℚ :=
  (∑ w : Fin rankCount,
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => u ∈ S),
    if ∀ j ∈ S, m j = false then
      -((-1 : ℚ) ^ S.card *
        ∏ d : Fin q, (Mean.ltMaskCnt w (S.filter fun j => d ∈ D j) : ℚ) / (rankCount : ℚ))
    else 0) / rankCount

theorem sixteen (u : Fin 5) :
    ((Finset.univ : Finset (Finset (Fin 5))).filter fun S => u ∈ S).card = 16 := by
  fin_cases u <;> decide +kernel

theorem diff_ie (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) :
    (Mean.avgK q fun X => (cdf5 (Mean.blockHeight (fun j => m j || decide (j = u)) D X) : ℚ) / rankCount)
    - (Mean.avgK q fun X => (cdf5 (Mean.blockHeight m D X) : ℚ) / rankCount) =
      singleIE u m D := by
  rw [Mean.avgK_cdf5_eq_ie,Mean.avgK_cdf5_eq_ie,singleIE,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_filter,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hu : u ∈ S
  · have hno : ¬ ∀ j ∈ S, (m j || decide (j = u)) = false := by
      intro h
      simpa using h u hu
    rw [if_neg hno,if_pos hu,zero_sub]
    split <;> simp
  · have he : (∀ j ∈ S, (m j || decide (j = u)) = false) ↔ ∀ j ∈ S, m j = false := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have ne : j ≠ u := by intro h;subst j;contradiction
      simp [ne]
    rw [if_neg hu,if_congr he rfl rfl,sub_self]

theorem needed_masks (b : Fin 10) (u : Fin 5) (h : needed p x ps (5*b.val+u.val))
    (hi : 5*b.val+u.val < 47) :
    mask p x ps (5*b.val+u.val) b =
      fun j => mask p x ps (5*b.val+u.val+1) b j || decide (j = u) := by
  classical
  funext j
  by_cases he : j = u
  · subst j
    have hc : mcOf p x ps b u = true := by
      rw [mcOf,decide_eq_true_eq]
      exact ⟨by omega,h.1.1⟩
    simp [mask,hc]
  · have ne : j.val ≠ u.val := fun e => he (Fin.ext e)
    rw [decide_eq_false he,Bool.or_false]
    unfold mask
    exact if_congr (by omega) rfl rfl

open Classical in
theorem gain_ie (b : Fin 10) (u : Fin 5) (hi : 5*b.val+u.val < 47) :
    gain p x ps (5*b.val+u.val) =
      if needed p x ps (5*b.val+u.val) then
        singleIE u (mask p x ps (5*b.val+u.val+1) b) (dOf p x ps b) *
          ∏ j ∈ Finset.univ.erase b, pay p x ps (5*b.val+u.val) j
      else 0 := by
  split
  · rename_i hn
    rw [gain_eq p x ps _ b (by omega),← diff_ie]
    congr 1
    unfold pay
    rw [needed_masks p x ps b u hn hi]
    rfl
  · rename_i hn
    exact gain_zero p x ps _ (fun h => hn h.2)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
