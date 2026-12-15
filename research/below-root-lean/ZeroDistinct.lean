import ZeroSynced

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

/-- Membership suffices even when the same request is recorded repeatedly. -/
def dense (xs : List Digest) := heavy xs.dedup

theorem dense_seen {xs ys : List Digest} (h : ∀ g ∈ xs, g ∈ ys) (he : dense xs) :
    dense ys := by
  obtain ⟨z,hz⟩ := he
  refine ⟨z,?_⟩
  let f := fun g => decide (hit z.1 z.2 g)
  have hi : (xs.dedup.filter f).toFinset ⊆ (ys.dedup.filter f).toFinset := by
    intro g hg
    obtain ⟨hm,hh⟩ := List.mem_filter.mp (List.mem_toFinset.mp hg)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_dedup.mpr (h g (List.mem_dedup.mp hm)),hh⟩)
  have hc := Finset.card_le_card hi
  rw [List.toFinset_card_of_nodup ((List.nodup_dedup xs).filter f),
    List.toFinset_card_of_nodup ((List.nodup_dedup ys).filter f)] at hc
  exact hz.trans hc

theorem dense_cost (ha : A.Nonempty) (hc : lamW_den ≤ A.card) :
    Pr[fun ys => ∃ xs : List Digest, (∀ g ∈ xs, g ∈ ys) ∧ dense xs |
      sampleList (liveDraw ha) lamM_num] ≤ tierFrac 35 (10^39) := by
  refine le_trans (probEvent_mono ?_) (heavy_cost ha hc)
  rintro ys _ ⟨xs,hsub,hh⟩
  exact heavy_sublist (List.dedup_sublist ys) (dense_seen hsub hh)

theorem select_dense (sd : List Digest) (d : Digest)
    (hm : ∃ i < 50, ¬available (histAt sd d.1) d.route i (d.route.depth i)) :
    dense sd ∨ ∃ i < 50, ¬available (histAt sd d.1) d.route i (d.route.depth i) ∧
      ¬(i=0 ∧ (d.route.depth i).val=0) := by
  have hh : histAt sd.dedup d.1 = histAt sd d.1 := by
    ext r
    simp [histAt]
  have h := select_heavy sd.dedup d (by rwa [hh])
  rwa [hh] at h

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
