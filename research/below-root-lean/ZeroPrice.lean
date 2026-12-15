import ZeroLoad

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Classical
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.ofRank Route.index Route.sibling known

namespace ZeroMerge
variable {S : Set Route}

open GateC.Renewal
set_option exponentiation.threshold 4096

/-- Denominator 1000 * 2^260. The index q is the number of local
donors, not the global query bound. -/
noncomputable def peakPrice (p : Pos) (weak : Bool) (q : ℕ) :=
  (1001 * (massTable weak).getD (q-1) 0 * 2^80 : ℕ) *
    ((Finset.univ.filter (peak p (q:=q))).card : ℚ) / (Fintype.card (Donors q) : ℚ)

def peakUp (weak : Bool) (q : ℕ) :=
  if 50 ≤ q then 1001 * (massTable weak).getD (q-1) 0 * 2 * 2^(80-q) else 0

theorem price_le (p : Pos) (weak : Bool) (q : ℕ) (hq : q ≤ 80) :
    peakPrice p weak q ≤ (peakUp weak q : ℚ) := by
  have hr : 0 < Fintype.card (Donors q) := Fintype.card_pos
  rw [peakPrice,div_le_iff₀ (by exact_mod_cast hr : (0:ℚ)<Fintype.card (Donors q))]
  norm_cast
  have hk := peak_scaled p q
  unfold peakUp
  split
  · rename_i h
    rw [if_pos h] at hk
    rw [show 2^80=(2:ℕ)^(80-q)*2^q by rw [← pow_add,Nat.sub_add_cancel hq]]
    apply le_trans _ (le_of_eq (show
      (1001*(massTable weak).getD (q-1) 0*2^(80-q))*(2*Fintype.card (Donors q)) =
       _ by ring))
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ hk)
  · rename_i h
    rw [if_neg h] at hk
    have hz := Nat.eq_zero_of_le_zero hk
    have he := (Nat.mul_eq_zero.mp hz).resolve_right (by positivity)
    rw [he,mul_zero,zero_mul]

theorem peak_limit (b : Bool) :
    (∑ q ∈ Finset.range 81, peakUp b q) * 10^35 ≤
      (if b then 146 else 90) * (1000 * 2^260) := by
  cases b <;> decide +kernel

theorem price_total (p : Pos) (b : Bool) :
    (∑ q ∈ Finset.range 81, peakPrice p b q) / (1000 * 2^260 : ℚ) ≤
      (if b then 146 else 90) / (10:ℚ)^35 := by
  have hs : (∑ q ∈ Finset.range 81, peakPrice p b q) ≤
      ((∑ q ∈ Finset.range 81, peakUp b q : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun q hq => price_le p b q ?_
    have := Finset.mem_range.mp hq
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  cases b <;> exact_mod_cast peak_limit _

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
