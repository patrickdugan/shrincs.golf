import ZeroGeometry
import RingWindows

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


variable (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)

include hs in
theorem twelve_cap (hb : B.card ≤ 68) : (Spread.sites S 12).card ≤ 1818 := by
  have ht := Spread.terminal B hs
  have h45 : (Spread.sites S 45).card ≤ 340 := by
    have h45 := Spread.back B hs (by decide : 10 ≤ 45) (by decide)
    have h46 := Spread.back B hs (by decide : 10 ≤ 46) (by decide)
    have h47 := Spread.back B hs (by decide : 10 ≤ 47) (by decide)
    have h48 := Spread.back B hs (by decide : 10 ≤ 48) (by decide)
    norm_num at h45 h46 h47 h48
    omega
  have h34 : (Spread.sites S 34).card ≤ 833 :=
    Spread.step B hs (d:=9) (j:=2) (by decide) (by decide) rfl hb h45 (by decide)
  have h23 : (Spread.sites S 23).card ≤ 1214 :=
    Spread.step B hs (d:=10) (j:=1) (by decide) (by decide) rfl hb h34 (by decide)
  exact Spread.step B hs (d:=10) (j:=1) (by decide) (by decide) rfl hb h23 (by decide)

include hs in
theorem image_sites {a : ℕ} (hall : ∀ j < 512, known S 10 (a*512+j)) :
    Finset.univ.image (descend a) ⊆ (Spread.sites S 12 ∪ (B.image fun g => g.sibling 11) ∪
      ((B ×ˢ (Finset.univ : Finset Bool)).image fun x => child 11 (x.1.sibling 10) x.2)) := by
  intro y hy
  obtain ⟨⟨j,b,c⟩,_,rfl⟩ := Finset.mem_image.mp hy
  simp only [descend,Finset.mem_union]
  rcases known_edge (by decide : 10 < 49) (hall j.val j.isLt) b with h|⟨g,hg,he,_⟩
  · left
    rcases known_edge (by decide : 11 < 49) h c with h'|⟨g,hg,he,_⟩
    · exact Or.inl (Spread.mem_sites.mpr h')
    · exact Or.inr (Finset.mem_image.mpr ⟨g,hs _ hg,he⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨(g,c),Finset.mem_product.mpr
      ⟨hs _ hg,Finset.mem_univ _⟩,congrArg (fun a => child 11 a c) he⟩)

include hs in
theorem sixty_nine (r : Route) (hn : ¬available S r 0 0)
    (ha : ∀ i, 1 ≤ i → i < 50 → available S r i (r.depth i)) :
    69 ≤ B.card := by
  have h₁ := suffix_known r ha 1 (by decide) le_rfl
  have h₂ : ¬onPath S 1 (r.index 1) := by
    rw [show 1 = 0+1 from rfl,Route.index]
    exact next_absent (by decide) (parent_absent r hn) _
  have hr := expand (by decide : 1 ≤ 10) ⟨h₁,h₂⟩
  by_contra! hb
  have he := (Finset.card_le_card (image_sites B hs (a:=r.index 1) hr)).trans
    ((Finset.card_union_le ..).trans
    (Nat.add_le_add ((Finset.card_union_le ..).trans
       (Nat.add_le_add (twelve_cap B hs (by omega)) Finset.card_image_le)) Finset.card_image_le))
  rw [Finset.card_image_of_injective _ (descend_inj _),Finset.card_univ,Finset.card_product,
    Finset.card_univ,Fintype.card_bool] at he
  rw [show Fintype.card Leaf = 2048 by simp [Leaf]] at he
  omega

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
