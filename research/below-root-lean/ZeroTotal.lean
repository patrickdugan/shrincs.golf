import ZeroDetached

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

noncomputable def denseFee : RateFn := fun h t seed P n f p a v =>
  unitCost (dense (runTable h t a f v seed P p n LIFETIME emptyCore).1.sd)

theorem live_dense (hq : n ≤ 2^127) :
    live h adv seed n denseFee ≤ tapeBill + tooSmall h seed := by
  cases ht : evalWithAnswerFn h (makeTopM seed) with
  | none =>
    rw [live,ht,Option.elim_none]
    exact zero_le
  | some u =>
    by_cases hp : (pool h seed u).Nonempty
    · rw [live_eq h u adv seed n ht hp]
      by_cases hc : lamW_den ≤ (pool h seed u).card
      · refine le_trans ?_ le_self_add
        unfold average
        refine expectedValue_le_of_le _ fun f => expectedValue_le_of_le _ fun p => ?_
        exact dense_law (translate h u f seed p) n hp (topTarget u) (pure false) hc hq
      · refine le_trans ?_ le_add_self
        rw [tooSmall,actual_pool h seed u ht,unitCost,if_pos
          (show (pool h seed u).card < poolSize true from lt_of_not_ge hc)]
        unfold average
        refine expectedValue_le_of_le _ fun f => expectedValue_le_of_le _ fun p =>
          expectedValue_le_of_le _ fun a => expectedValue_le_of_le _ fun v => ?_
        unfold denseFee unitCost
        split <;> simp
    · rw [live,ht,Option.elim_some,dif_neg hp]
      exact zero_le

theorem total_dense (hd : Covers adv D) (hq : n ≤ 2^127) :
    total adv n D denseFee ≤ tapeBill + ENNReal.ofReal (1 / (2 : ℝ)^160) := by
  refine le_trans (onKeys_mono D (j:=fun h i => tapeBill + tooSmall h i)
    (fun h i => live_dense h adv i n hq)) ?_
  rw [onKeys_add D (fun _ _ => tapeBill) tooSmall]
  exact add_le_add (by rw [onKeys,S2795.Cen.ev_const]) (small_keys adv D hd)

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
