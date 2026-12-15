import WaterBudget
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanFactor

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 6000

noncomputable section
abbrev Scores := ∀ q : ℕ, Donors q → ℕ

def pathScore : Scores := fun _ a =>
  binSum (localTape origin (List.ofFn a)) origin (heavy 1 waterCut)

def pairScore : Scores := fun _ a =>
  let sd := localTape origin (List.ofFn a)
  binSum sd origin (diag 1 waterCut) + clippedBins sd origin 1 waterCut +
    earlyPair (clipped sd origin 1 waterCut)

def total (s : Scores) : ℕ :=
  ∑ q ∈ Finset.Ico 2 33, (mass q * ∑ a : Donors q, s q a) * routes^(32-q)

def denom (d : ℕ) := base * (routes^32 * d)

theorem scale (q d v : ℕ) (hq : q ≤ 32) (hd : 0 < d) :
    tierFrac v (base * (routes^q * d)) =
      tierFrac (v * routes^(32-q)) (denom d) := by
  have hr : 0 < routes := by decide
  have hb : 0 < base := by decide
  unfold denom
  refine frac_eq (by positivity) (by positivity) ?_
  conv_lhs => rw [← Nat.add_sub_of_le hq, pow_add]
  ac_rfl

theorem price (s : Scores) (g : LocalValue) (d : ℕ) (hd : 0 < d)
    (hg : ∀ (q : ℕ), q ≤ 32 → ∀ a : Donors q, g origin (List.ofFn a) = tierFrac (s q a) d) :
    (∑ q ∈ Finset.Ico 2 33, maxLoad q * rowAvg origin q g) = tierFrac (total s) (denom d) := by
  have hr (q : ℕ) (hq : q ∈ Finset.Ico 2 33) :
      maxLoad q * rowAvg origin q g =
        tierFrac ((mass q * ∑ a : Donors q, s q a) * routes^(32-q)) (denom d) := by
    rw [Finset.mem_Ico] at hq
    have he : rowAvg origin q g = tierFrac (∑ a : Donors q, s q a) (routes^q * d) := by
      simp only [rowAvg,hg q (by omega)]
      exact MeanFactor.expectedValue_draws_div (s q) d
    rw [he,load_eq q (by omega),frac_mult,scale q d _ (by omega) hd]
  rw [Finset.sum_congr rfl hr]
  simp only [total,tierFrac,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]

theorem frac_iff {a b d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    tierFrac a d ≤ tierFrac b e ↔ a*e ≤ b*d := by
  have h₁ : (d : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h₂ : (e : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  rw [tierFrac,tierFrac,ENNReal.div_le_iff h₁ (ENNReal.natCast_ne_top _),
    div_eq_mul_inv, mul_right_comm,← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl h₂) (Or.inl (ENNReal.natCast_ne_top _))]
  norm_cast

theorem path_iff : PathRest 1 waterCut ↔
    total pathScore * pathD ≤ pathRoom * denom routes := by
  rw [path_residual,price pathScore _ routes (by decide) ?_,frac_iff (by decide) (by decide)]
  intro q hq a
  simp only [pathScore,pathUpper,List.length_ofFn,if_pos hq,one_mul]

theorem pair_iff : PairRest 1 waterCut ↔
    total pairScore * (pairD * 10^59) ≤ pairRoom * denom (routes^2) := by
  rw [pair_residual,price pairScore _ (routes^2) (by decide) ?_,frac_iff (by decide) (by decide)]
  intro q hq a
  simp only [pairScore,pairUpper,List.length_ofFn,if_pos hq,one_mul]

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
