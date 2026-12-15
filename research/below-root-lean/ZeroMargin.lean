import ZeroTotal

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

variable (h : Hash) (t : Contest.Top) (adv : Adversary sizes) (seed : Seed)
  (n : ℕ) (D : Finset Query)

theorem dense_margin (hd : Covers adv D) (hl : 381547 ≤ n) (hq : n ≤ 2^127) :
    total adv n D denseFee + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
      ENNReal.ofReal ((n : ℝ) / (60000 * 2^127)) := by
  refine le_trans (add_le_add (total_dense adv n D hd hq) le_rfl) ?_
  unfold tapeBill
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal Bgs4.Ext2899.EarlyTail.exp_neg255_le)) le_rfl) le_rfl) ?_
  rw [← frac_real _ (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hl) (by positivity)))
  norm_num

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
