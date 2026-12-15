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
attribute [local irreducible] Route.index Route.sibling known

namespace ZeroMerge
variable {S : Set Route}


open GateC.Renewal Bgs4.Ext2899.R97
open S2795.Cen (ev_const ev_mul ev_sum)
variable {A : Finset Pos}
set_option exponentiation.threshold 8192

variable (h : Hash) (t : Contest.Top) (adv : Adversary sizes) (seed : Seed)
  (n : ℕ) (D : Finset Query)

noncomputable local instance : DecidableEq Route := Classical.typeDecidableEq Route

def isolated (sd : List Digest) : Prop :=
  ∃ d : Digest, ¬available (histAt sd d.1) d.route 0 0 ∧
    ∀ i, 1 ≤ i → i < 50 → available (histAt sd d.1) d.route i (d.route.depth i)

theorem isolated_dense {sd : List Digest} (he : isolated sd) : dense sd := by
  obtain ⟨d,hm,ha⟩ := he
  have hh : histAt sd.dedup d.1 = histAt sd d.1 := by
    ext r
    simp [histAt]
  have hr := sixty_nine (routeSet sd.dedup d.1) (included sd.dedup d.1)
    d.route (by rwa [hh]) (by rwa [hh])
  let f := fun g : Digest => decide (hit d.1 (!d.route.root) g)
  have hs : routeSet sd.dedup d.1 ⊆
      ((sd.dedup.filter f).map (fun d => d.route)).toFinset := by
    intro r h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨hg,hp⟩ := List.mem_filter.mp hg
    have hp' : g.1 = d.1 := of_decide_eq_true hp
    have hn : g.route.root ≠ d.route.root := by
      intro he
      apply parent_absent _ hm
      refine ⟨g.route,?_,by rw [Route.index,Route.index,he]⟩
      exact ⟨g.2,by rw [← hp'];exact List.mem_dedup.mp hg,by rw [← hp'];rfl⟩
    have he : g.route.root = !d.route.root := by
      revert hn
      cases g.route.root <;> cases d.route.root <;> decide
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨g,List.mem_filter.mpr ⟨hg,decide_eq_true ⟨hp',he⟩⟩,rfl⟩)
  refine ⟨(d.1,!d.route.root),?_⟩
  have h := (hr.trans (Finset.card_le_card hs)).trans (List.toFinset_card_le _)
  rw [List.length_map] at h
  exact h

noncomputable def isolatedFee : RateFn := fun h t i P n f p a v =>
  let z := shadow h t a f v i P p [] 0
  unitCost (Succeeds n z ∧ isolated (digests a v P z.log))

theorem isolated_le : total adv n D isolatedFee ≤ total adv n D denseFee := by
  apply total_mono
  intro h t seed P f p a v _ _ _
  let z := shadow h t a f v seed P p [] 0
  unfold isolatedFee denseFee unitCost
  dsimp only
  split
  · rename_i hs
    have hy := synced_run h t a f v seed P p n LIFETIME emptyCore [] 0 (synced_empty a v P)
      (by simpa only [Nat.zero_add] using hs.1.2)
      (by simpa only [List.length_nil,Nat.zero_add] using success_life n z hs.1)
    rw [if_pos (dense_seen hy.seen (isolated_dense hs.2))]
  · exact zero_le

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
