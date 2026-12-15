import WaterPairAt
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical
noncomputable section

def restricted (p : TestPaths) (f : ∀ n, Paths n → ℕ) (n : ℕ) : ℕ :=
  ∑ ps ∈ Finset.univ.filter (@p n), f n ps

theorem restricted_eq (p : TestPaths) (s : Scores) (f : ∀ n, Paths n → ℕ)
    (he : ∀ n (ps : Paths n), f n ps = ∑ z : Tape n, s n (unpack ps z)) :
    total (retain p s) = weighted (restricted p f) := by
  apply fold_total
  intro n
  rw [← (eDonors n).symm.sum_comp,Fintype.sum_prod_type,restricted,Finset.sum_filter]
  refine Finset.sum_congr rfl fun ps _ => ?_
  simp only [retain,Equiv.apply_symm_apply,he,unpack]
  split <;> simp

attribute [local irreducible] total weighted pathDP sharedDP pathScore pairScore
  restricted retain pathAt pairAt pathRoom pairRoom denom pathD pairD

theorem path_reduced : total (retain pathRisk pathScore) =
    weighted (restricted @pathRisk @pathAt) :=
  restricted_eq @pathRisk pathScore @pathAt @pathAt_eq

theorem pair_reduced : total (retain pairRisk pairScore) =
    weighted (restricted @pairRisk @pairAt) :=
  restricted_eq @pairRisk pairScore @pairAt @pairAt_eq

theorem path_difference :
    200000000 * (weighted pathDP * pathD) ≤
    pathFund + 200000000 * (weighted (restricted @pathRisk @pathAt) * pathD) := by
  rw [pathDP_eq,← fold_total pathScore _ path_count,partition_paths @pathRisk,add_mul,mul_add,
    ← path_reduced]
  exact Nat.add_le_add_right path_omit _

theorem pair_difference :
    3000000 * (weighted sharedDP * (pairD * 10^59)) ≤
    7 * pairFund + 3000000 * (weighted (restricted @pairRisk @pairAt) * (pairD * 10^59)) := by
  rw [shared_eq,pairDP_eq,← fold_total pairScore _ pair_count,partition_paths @pairRisk,
    add_mul,mul_add,← pair_reduced]
  exact Nat.add_le_add_right pair_omit _

theorem path_of_remaining
    (h : 200000000 * (weighted (restricted @pathRisk @pathAt) * pathD) ≤ 199999999 * pathFund) :
    weighted pathDP * pathD ≤ pathRoom * denom routes := by
  apply path_dp_iff.mp
  apply path_iff.mpr
  rw [partition_paths @pathRisk,add_mul]
  rw [← path_reduced] at h
  have arith (x y b : ℕ) (hx : 200000000*x ≤ b) (hy : 200000000*y ≤ 199999999*b) :
      x+y ≤ b := by clear h; omega
  exact arith _ _ _ path_omit h

theorem pair_of_remaining
    (h : 3000000 * (weighted (restricted @pairRisk @pairAt) * (pairD * 10^59)) ≤ 2999993 * pairFund) :
    weighted sharedDP * (pairD * 10^59) ≤ pairRoom * denom (routes^2) := by
  apply shared_iff.mp
  apply pair_iff.mpr
  rw [partition_paths @pairRisk,add_mul]
  rw [← pair_reduced] at h
  exact add_pair_rest _ _ pairFund pair_omit h

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
