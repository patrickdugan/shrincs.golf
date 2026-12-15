import ZeroBill
import ZeroMargin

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

/-- Across the actual key, strategy, salt, fiber and digest tables, a
successful transcript with an isolated zero merge costs at most a
third of the additive allowance, including the external pool debit. -/
theorem isolated_paid (hd : Covers adv D) (hl : 381547 ≤ n) (hq : n ≤ 2^127) :
    total adv n D isolatedFee + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
      ENNReal.ofReal ((n : ℝ) / (60000 * 2^127)) :=
  (add_le_add (isolated_le adv n D) le_rfl).trans (dense_margin adv n D hd hl hq)

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
