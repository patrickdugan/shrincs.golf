import MeanGainIE
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000
variable {q r : ℕ}

def restrictDonors (f : Fin r ↪ Fin q) (D : Fin 5 → Finset (Fin q)) (j : Fin 5) :
    Finset (Fin r) := Finset.univ.filter (fun d => f d ∈ D j)

def Supports (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) (f : Fin r ↪ Fin q) : Prop :=
  ∀ j, m j = false → ∀ d ∈ D j, d ∈ Finset.univ.image f

theorem prod_restrict (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) (f : Fin r ↪ Fin q)
    (h : Supports m D f) (w : Fin rankCount) (S : Finset (Fin 5)) (hs : ∀ j ∈ S, m j = false) :
    (∏ d : Fin q, (Mean.ltMaskCnt w (S.filter fun j => d ∈ D j) : ℚ) / rankCount) =
    ∏ d : Fin r, (Mean.ltMaskCnt w (S.filter fun j => d ∈ restrictDonors f D j) : ℚ) / rankCount := by
  let F := fun d : Fin q => (Mean.ltMaskCnt w (S.filter fun j => d ∈ D j) : ℚ) / rankCount
  have hh : ∏ d ∈ Finset.univ.image f, F d = ∏ d, F d := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro d _ hn
    have he : (S.filter fun j => d ∈ D j) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      exact fun j hj hd => hn (h j (hs j hj) d hd)
    unfold F
    rw [he]
    have hr : (rankCount : ℚ) ≠ 0 := by decide
    simp [Mean.ltMaskCnt, hr]
  rw [Finset.prod_image f.injective.injOn] at hh
  change (∏ d, F d) = _
  rw [← hh]
  simp [F,restrictDonors]

theorem singleIE_restrict (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q))
    (f : Fin r ↪ Fin q) (h : Supports m D f) :
    singleIE u m D = singleIE u m (restrictDonors f D) := by
  unfold singleIE
  congr 1
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun S _ => ?_
  split
  · rename_i hs
    rw [prod_restrict m D f h w S hs]
  · rfl

def covered (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) : ℚ :=
  Mean.avgK q (fun X => (cdf5 (Mean.blockHeight m D X) : ℚ) / rankCount)

theorem covered_restrict (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q))
    (f : Fin r ↪ Fin q) (h : Supports m D f) :
    covered m D = covered m (restrictDonors f D) := by
  unfold covered
  rw [Mean.avgK_cdf5_eq_ie, Mean.avgK_cdf5_eq_ie]
  congr 1
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun S _ => ?_
  split
  · rename_i hs
    rw [prod_restrict m D f h w S hs]
  · rfl

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
