import ZeroHit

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


open GateC.Renewal Bgs4.Ext2899.R97
open S2795.Cen (ev_const ev_mul ev_sum)
variable {A : Finset Pos}
set_option exponentiation.threshold 8192

theorem single_cost (ha : A.Nonempty) (hc : lamW_den ≤ A.card) (p : Pos) (b : Bool) :
    Pr[many (hit p b) 69 | sampleList (liveDraw ha) lamM_num] ≤ tierFrac 16 (10^50) := by
  refine (many_le ..).trans ((mul_le_mul' le_rfl
    (pow_le_pow_left₀ zero_le (hit_le ha hc p b) 69)).trans ?_)
  have hp : 0 < lamW_den := by decide
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← frac_real _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (Nat.choose_le_pow_div 69 lamM_num) (by positivity)).trans ?_)
  rw [div_pow,one_pow,div_mul_div_comm,mul_one,div_le_div_iff₀
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)) (by positivity)]
  have h : lamM_num^69 * 10^50 ≤ 16 * (Nat.factorial 69 * (2 * lamW_den)^69) := by decide +kernel
  exact_mod_cast h


end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
