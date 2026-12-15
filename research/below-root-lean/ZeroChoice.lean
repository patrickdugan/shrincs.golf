import ZeroUnion
import ZeroWindow
import ZeroMath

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
theorem heavy_cost (ha : A.Nonempty) (hc : lamW_den ≤ A.card) :
    Pr[heavy | sampleList (liveDraw ha) lamM_num] ≤ tierFrac 35 (10^39) := by
  exact (union_le (sampleList (liveDraw ha) lamM_num) (fun z : Pos × Bool => many (hit z.1 z.2) 69)
    (tierFrac 16 (10^50)) (fun z => single_cost ha hc z.1 z.2)).trans (two_sides positions (by decide +kernel))

noncomputable section
local instance : DecidableEq Route := Classical.typeDecidableEq Route
theorem select_heavy (sd : List Digest) (d : Digest)
    (hm : ∃ i < 50, ¬available (histAt sd d.1) d.route i (d.route.depth i)) :
    heavy sd ∨ ∃ i < 50, ¬available (histAt sd d.1) d.route i (d.route.depth i) ∧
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
  have h69 := sixty_nine (routeSet sd d.1) (included sd d.1) _ hn ha
  have ht : 69 ≤ (traffic sd d.1).length := by
    refine h69.trans ?_
    unfold routeSet
    exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  have ho : ∀ g ∈ traffic sd d.1, g.route.root ≠ d.route.root := by
    intro g hg hr
    obtain ⟨hg,hp⟩ := List.mem_filter.mp hg
    have heq : g.1 = d.1 := of_decide_eq_true hp
    apply parent_absent _ hn
    refine ⟨g.route,?_,by rw [Route.index,Route.index,hr]⟩
    exact ⟨g.2,by rw [← heq];exact hg,by rw [← heq];rfl⟩

  left
  refine ⟨(d.1,!d.route.root),?_⟩
  let f := fun g : Digest => decide (hit d.1 (!d.route.root) g)
  have he : (traffic sd d.1).filter f = traffic sd d.1 := by
    apply List.filter_eq_self.mpr
    intro g hg
    have hh := ho _ hg
    have hr : g.route.root = !d.route.root := by
      revert hh
      cases g.route.root <;> cases d.route.root <;> decide
    exact decide_eq_true ⟨of_decide_eq_true (List.mem_filter.mp hg).2,hr⟩
  have hsub : (traffic sd d.1).Sublist sd := List.filter_sublist
  have hlen := (List.Sublist.filter f hsub).length_le
  rw [he] at hlen
  exact ht.trans hlen

end

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
