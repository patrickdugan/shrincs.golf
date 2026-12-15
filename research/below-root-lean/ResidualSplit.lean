import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring

set_option Elab.async false

/-- Apply the split theorem after removing the paid isolated fee
pointwise. The residual is truncated before averaging. The proof needs
no cancellation, no finiteness premise and no independence of events. -/
theorem residual_split {A D R : Type*} [Preorder R] [Add R] [Sub R]
    (covers : A → D → Prop) (full : D → Prop)
    (cost : A → ℕ → D → R → ENNReal) (outstanding allowance isolatedFee : R)
    (goal : Prop)
    (split : (∀ (a : A) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
      ∃ d, covers a d ∧ full d ∧
        cost a q d outstanding + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
          cost a q d allowance + ENNReal.ofReal ((q : ℝ) / (20000 * 2^127))) → goal)
    (paid : ∀ (a : A) (q : ℕ) (d : D), covers a d → 381547 ≤ q → q ≤ 2^127 →
      cost a q d isolatedFee + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
        ENNReal.ofReal ((q : ℝ) / (60000 * 2^127)))
    (mono : ∀ (a : A) (q : ℕ) (d : D), Monotone (cost a q d))
    (add : ∀ (a : A) (q : ℕ) (d : D) (r s : R),
      cost a q d (r+s) = cost a q d r + cost a q d s)
    (pointwise : outstanding ≤ outstanding - isolatedFee + isolatedFee)
    (residual : ∀ (a : A) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
      ∃ d, covers a d ∧ full d ∧
        cost a q d (outstanding - isolatedFee) ≤
          cost a q d allowance + ENNReal.ofReal ((q : ℝ) / (30000 * 2^127))) : goal := by
  apply split
  intro a q hlo hhi
  obtain ⟨d,hc,hf,hr⟩ := residual a q hlo hhi
  refine ⟨d,hc,hf,?_⟩
  refine (add_le_add (mono a q d pointwise) le_rfl).trans ?_
  rw [add,add_assoc]
  refine (add_le_add hr (paid a q d hc hlo hhi)).trans ?_
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show (q : ℝ) / (30000 * 2^127) + q / (60000 * 2^127) =
      q / (20000 * 2^127) by ring]

#print axioms residual_split
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
