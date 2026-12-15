import WaterClearCount
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical ClearNum
noncomputable section
def ones : Scores := fun _ _ => 1

theorem ones_value : total ones = weighted (fun n => routes^n) := by
  apply fold_total
  intro n
  simp [ones,Donors]

theorem clear_min (n : ℕ) :
    minimum n ≤ ∑ a, retain Clear ones n a := by
  rw [← (eDonors n).symm.sum_comp,Fintype.sum_prod_type]
  simp only [retain,Equiv.apply_symm_apply,ones,Finset.sum_const,Finset.card_univ,
    tapes,smul_eq_mul,← Finset.mul_sum,← Finset.card_filter]
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (clean_count n)

theorem covered :
    44081 * total ones ≤ 1000000 * total (retain Clear ones) := by
  have h : weighted minimum ≤ total (retain Clear ones) :=
    Finset.sum_le_sum fun n _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (clear_min n))
  refine le_trans ?_ (Nat.mul_le_mul_left _ h)
  rw [ones_value,weighted_eq,weighted_eq]
  exact coverage

theorem covered_both : 44081 * total ones ≤
    1000000 * total (excluded (fun ps => pathRisk ps ∨ pairRisk ps) ones) := by
  refine covered.trans (Nat.mul_le_mul_left _ (total_mono ?_))
  intro n hn a
  rw [retain,excluded]
  split
  · rename_i hc
    have he := clear_excluded hc (Nat.le_of_lt_succ (Finset.mem_Ico.mp hn).2)
    rw [if_neg (not_or.mpr he)]
  · exact Nat.zero_le _

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
