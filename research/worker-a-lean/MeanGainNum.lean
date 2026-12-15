import MeanSupport
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000
variable {q r : ℕ}

/-- Signed sum over exactly the subsets that survive the single cut.
Keep the numerator exact until the subtraction has been accounted for. -/
def singleNum (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) : ℤ :=
  ∑ w : Fin rankCount,
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => u ∈ S),
    if ∀ j ∈ S, m j = false then
      -((-1 : ℤ) ^ S.card * ∏ d : Fin q, (Mean.ltMaskCnt w (S.filter fun j => d ∈ D j) : ℤ))
    else 0

theorem singleIE_num (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) :
    singleIE u m D = (singleNum u m D : ℚ) / (rankCount : ℚ)^(q+1) := by
  unfold singleIE singleNum
  rw [pow_succ, ← div_div]
  congr 1
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  split
  · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [← mul_div_assoc, neg_div]
  · simp

theorem singleNum_nonneg (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) :
    0 ≤ singleNum u m D := by
  have hs : 0 ≤ singleIE u m D := by
    rw [← diff_ie]
    exact sub_nonneg.mpr (Mean.cdf5_avgK_mono _ _ _ _ (fun j hj => by simp [hj])
      (fun _ _ _ hd => hd))
  rw [singleIE_num] at hs
  have hn : (0 : ℚ) < (rankCount : ℚ)^(q+1) := pow_pos (by decide) _
  have hx : (0 : ℚ) ≤ (singleNum u m D : ℚ) := by
    simpa using (le_div_iff₀ hn).mp hs
  exact_mod_cast hx

theorem singleIE_three (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q))
    (f : Fin 3 ↪ Fin q) (h : Supports m D f) :
    singleIE u m D = ((singleNum u m (restrictDonors f D)).toNat : ℚ) / 2005339210000 := by
  rw [singleIE_restrict u m D f h, singleIE_num,
    show (rankCount : ℚ) ^ (3+1) = 2005339210000 by decide +kernel,
    ← Int.cast_natCast, Int.toNat_of_nonneg (singleNum_nonneg _ _ _)]

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
