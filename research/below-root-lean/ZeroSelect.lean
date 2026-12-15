import ZeroGeometry

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Classical
set_option Elab.async false
set_option maxHeartbeats 95000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.ofRank Route.index Route.sibling known

namespace ZeroMerge
variable {S : Set Route}
noncomputable section
local instance : DecidableEq Route := Classical.typeDecidableEq Route

def traffic (sd : List Digest) (p : Pos) := sd.filter (fun d => decide (d.1 = p))

noncomputable def routeSet (sd : List Digest) (p : Pos) :=
  ((traffic sd p).map (fun d => d.route)).toFinset

theorem included (sd : List Digest) (p : Pos) (g : Route) (hg : g ∈ histAt sd p) :
    g ∈ routeSet sd p := by
  obtain ⟨c,hc,rfl⟩ := hg
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(p,c),List.mem_filter.mpr ⟨hc,decide_eq_true rfl⟩,rfl⟩)

def saturated (sd : List Digest) (d : Digest) :=
  50 ≤ (routeSet sd d.1).card ∧ 50 ≤ (traffic sd d.1).length ∧
    ∀ g ∈ traffic sd d.1, g.route.root ≠ d.route.root

theorem select_missing (sd : List Digest) (d : Digest)
    (hm : ∃ i < 50, ¬available (histAt sd d.1) d.route i (d.route.depth i)) :
    saturated sd d ∨ ∃ i < 50, ¬available (histAt sd d.1) d.route i (d.route.depth i) ∧
      ¬(i=0 ∧ (d.route.depth i).val=0) := by
  by_cases he : ∃ i < 50, ¬available (histAt sd d.1) d.route i (d.route.depth i) ∧
      ¬(i=0 ∧ (d.route.depth i).val=0)
  · exact Or.inr he
  have ha : ∀ i, 1 ≤ i → i < 50 → available (histAt sd d.1) d.route i (d.route.depth i) := by
    intro i hi hu
    exact of_not_not fun h => he ⟨i,hu,h,by omega⟩
  obtain ⟨i,hi,hn⟩ := hm
  obtain ⟨rfl,hz⟩ := of_not_not (fun h => he ⟨i,hi,hn,h⟩)
  rw [show d.route.depth 0 = 0 by omega] at hn
  have h50 := fifty (routeSet sd d.1) (included sd d.1) _ hn ha
  refine Or.inl ⟨h50,h50.trans ?_,?_⟩
  · unfold routeSet
    exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  · intro g hg hr
    obtain ⟨hg,hp⟩ := List.mem_filter.mp hg
    have heq : g.1 = d.1 := of_decide_eq_true hp
    apply parent_absent _ hn
    refine ⟨g.route,?_,by rw [Route.index,Route.index,hr]⟩
    exact ⟨g.2,by rw [← heq];exact hg,by rw [← heq];rfl⟩

end

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
