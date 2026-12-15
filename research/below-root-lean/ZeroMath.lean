import ShrincsGolfCandidate.Match.Tapered.CodeWCovFrontier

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

theorem two_sides (k : ℕ) (hk : k*2*16*10^39 ≤ 35*(1*10^50)) :
    (Fintype.card (Fin k × Bool) : ENNReal) * tierFrac 16 (10^50) ≤ tierFrac 35 (10^39) := by
  have e (n : ℕ) : (n : ENNReal) = tierFrac n 1 := by simp [tierFrac]
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,e,frac_mult]
  exact frac_order (by decide) (by decide) hk

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
