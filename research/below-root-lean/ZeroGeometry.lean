import CodeWLowerSplit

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

theorem suffix_known (r : Route)
    (ha : ∀ i, 1 ≤ i → i < 50 → available S r i (r.depth i)) :
    ∀ i ≤ 49, 1 ≤ i → known S i (r.index i) := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro _
    have e := ha 49 (by decide) (by decide)
    rw [available,if_pos rfl] at e
    obtain ⟨g,hg,he,_⟩ := e
    rw [known, Nat.sub_self, knownRev]
    exact show onPath S 49 (r.index 49) from ⟨g,hg,he⟩
  | of_succ i hi ih =>
    intro hlo
    apply (known_step hi).mpr
    refine Or.inr ⟨r.index_lt i,fun b => ?_⟩
    by_cases hb : b = r.branch i
    · subst b
      have hh := ih (by omega)
      rw [Route.index] at hh
      exact Or.inl hh
    · have hn : b = !r.branch i := by cases b <;> cases he : r.branch i <;> simp [he] at hb ⊢
      have e := ha i hlo (by omega)
      rw [available,if_neg hi.ne] at e
      rw [hn, ← Route.sibling]
      rcases e with h|⟨g,hg,he,_⟩
      · exact Or.inl h
      · exact Or.inr ⟨g,hg,he,Fin.zero_le _⟩

theorem parent_absent (r : Route)
    (hn : ¬available S r 0 0) : ¬onPath S 0 (r.index 0) := by
  rintro ⟨g,hg,he⟩
  apply hn
  rw [available,if_neg (by decide)]
  by_cases hb : g.branch 0 = r.branch 0
  · exact Or.inr ⟨g,hg,by rw [Route.sibling,Route.sibling,he,hb],Fin.zero_le _⟩
  · have he' : g.branch 0 = !r.branch 0 := by
      revert hb
      cases g.branch 0 <;> cases r.branch 0 <;> decide
    left
    rw [known_step (by decide : 0+1 < 49)]
    exact Or.inl ⟨g,hg,by rw [Route.index,he,he',Route.sibling]⟩

theorem next_absent {i v : ℕ} (hi : i < 10) (hn : ¬onPath S i v) (b : Bool) :
    ¬onPath S (i+1) (child i v b) := by
  rintro ⟨g,hg,he⟩
  rw [Route.index] at he
  have h := prefix_parent hi g (g.branch i)
  rw [he,child,if_pos hi] at h
  exact hn ⟨g,hg,by cases b <;> simp at h <;> omega⟩

theorem virtual_step {i v : ℕ} (hi : i < 10)
    (h : known S i v ∧ ¬onPath S i v) (b : Bool) :
    known S (i+1) (child i v b) ∧ ¬onPath S (i+1) (child i v b) := by
  refine ⟨?_,next_absent hi h.2 b⟩
  rcases (((known_step (by omega)).mp h.1).resolve_left h.2).2 b with hk|⟨g,hg,he,_⟩
  · exact hk
  · have hh := prefix_parent hi g (!g.branch i)
    unfold Route.sibling at he
    rw [he,child,if_pos hi] at hh
    exact False.elim (h.2 ⟨g,hg,by cases b <;> simp at hh <;> omega⟩)

theorem expand {i v : ℕ} (hi : i ≤ 10) (h : known S i v ∧ ¬onPath S i v) :
    ∀ j < 2^(10-i), known S 10 (v*2^(10-i)+j) := by
  induction hi using Nat.decreasingInduction generalizing v with
  | self =>
    intro j hj
    simp only [Nat.sub_self,pow_zero] at hj ⊢
    simpa [show j=0 by omega] using h.1
  | of_succ i hi ih =>
    intro j hj
    rw [show 10-i=10-(i+1)+1 by omega,pow_succ] at hj ⊢
    by_cases hc : j < 2^(10-(i+1))
    · have e := ih (virtual_step hi h false) j hc
      rw [child,if_pos hi,Bool.toNat_false,Nat.add_zero] at e
      convert e using 1
      ring
    · have e := ih (virtual_step hi h true) (j-2^(10-(i+1))) (by omega)
      rw [child,if_pos hi,Bool.toNat_true,add_mul,one_mul] at e
      rw [show 2*v*2^(10-(i+1))=v*(2^(10-(i+1))*2) by ring] at e
      rwa [add_assoc,Nat.add_sub_of_le (by omega)] at e

theorem known_edge {i v : ℕ} (hi : i < 49) (h : known S i v) (b : Bool) :
    known S (i+1) (child i v b) ∨ cut S i (child i v b) 0 := by
  rcases (known_step hi).mp h with ⟨g,hg,rfl⟩|h
  · by_cases hb : b = g.branch i
    · rw [hb,← Route.index]
      left
      by_cases he : i+1=49
      · rw [he,known,Nat.sub_self,knownRev]
        exact ⟨g,hg,congrArg g.index he.symm⟩
      · exact (known_step (by omega)).mpr (.inl ⟨g,hg,rfl⟩)
    · have hn : b = !g.branch i := by cases b <;> cases he : g.branch i <;> simp [he] at hb ⊢
      exact Or.inr ⟨g,hg,by rw [hn,Route.sibling],Fin.zero_le _⟩
  · exact h.2 b

variable (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)

noncomputable def endpoints (i : ℕ) : Finset ℕ :=
  (B.image fun r => r.index 49) ∪
    ((Finset.Ico i 49 ×ˢ B).image fun x => x.2.sibling x.1)

theorem endpoints_size : (endpoints B 12).card ≤ 38*B.card := by
  unfold endpoints
  refine (Finset.card_union_le ..).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  rw [Finset.card_product,Nat.card_Ico]
  omega

include hs in
theorem reach {i v : ℕ} (hl : 10 ≤ i) (hu : i ≤ 49) (h : known S i v) :
    v ∈ endpoints B i := by
  induction hu using Nat.decreasingInduction with
  | self =>
    rw [known,Nat.sub_self,knownRev] at h
    obtain ⟨g,hg,rfl⟩ := h
    exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨g,hs _ hg,rfl⟩))
  | of_succ i hi ih =>
    have he := known_edge hi h false
    rw [(child_ring hl (known_lt h)).1] at he
    rcases he with he|⟨g,hg,hv,_⟩
    · rcases Finset.mem_union.mp (ih (by omega) he) with h'|h'
      · exact Finset.mem_union.mpr (.inl h')
      obtain ⟨⟨j,g⟩,hm,he⟩ := Finset.mem_image.mp h'
      obtain ⟨hj,hg⟩ := Finset.mem_product.mp hm
      obtain ⟨hj,hu⟩ := Finset.mem_Ico.mp hj
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨(j,g),Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hu⟩,hg⟩,he⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨(i,g),Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hi⟩,hs _ hg⟩,hv⟩))

abbrev Leaf := Fin 512 × Bool × Bool

def descend (a : ℕ) (x : Leaf) :=
  child 11 (child 10 (a*512+x.1.val) x.2.1) x.2.2

theorem index_form (v : ℕ) (x y : Bool) :
    child 11 (child 10 v x) y = (v+x.toNat*1102+y.toNat*551)%2203 := by
  rw [child,child,if_neg (by decide),if_neg (by decide)]
  rw [show X 10 = 1102 by decide,show X 11 = 551 by decide]
  exact Nat.mod_add_mod _ _ _

theorem descend_inj (a : ℕ) : Function.Injective (descend a) := by
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩ h
  simp only [descend,index_form] at h
  have hval : i.val=j.val ∧ x.toNat=u.toNat ∧ y.toNat=v.toNat := by
    have hx : x.toNat ≤ 1 := by cases x <;> decide
    have hy : y.toNat ≤ 1 := by cases y <;> decide
    have hu : u.toNat ≤ 1 := by cases u <;> decide
    have hv : v.toNat ≤ 1 := by cases v <;> decide
    have aux : i.val + x.toNat*1102 + y.toNat*551 =
        j.val + u.toNat*1102 + v.toNat*551 := by omega
    omega
  obtain ⟨h₁,h₂,h₃⟩ := hval
  have hx : x=u := by cases x <;> cases u <;> simp_all only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have hy : y=v := by cases y <;> cases v <;> simp_all only [Bool.toNat_false,Bool.toNat_true] <;> omega
  rw [Fin.ext h₁,hx,hy]

noncomputable def sources :=
  endpoints B 12 ∪ (B.image fun g => g.sibling 11) ∪
    ((B ×ˢ (Finset.univ : Finset Bool)).image fun x => child 11 (x.1.sibling 10) x.2)

theorem sources_size : (sources B).card ≤ 41*B.card := by
  unfold sources
  refine (Finset.card_union_le ..).trans
    ((Nat.add_le_add ((Finset.card_union_le ..).trans
       (Nat.add_le_add (endpoints_size B) Finset.card_image_le)) Finset.card_image_le).trans ?_)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
  omega

include hs in
theorem image_in {a : ℕ} (hall : ∀ j < 512, known S 10 (a*512+j)) :
    Finset.univ.image (descend a) ⊆ sources B := by
  intro y hy
  obtain ⟨⟨j,b,c⟩,_,rfl⟩ := Finset.mem_image.mp hy
  simp only [descend,sources,Finset.mem_union]
  rcases known_edge (by decide : 10 < 49) (hall j.val j.isLt) b with h|⟨g,hg,he,_⟩
  · left
    rcases known_edge (by decide : 11 < 49) h c with h'|⟨g,hg,he,_⟩
    · exact Or.inl (reach B hs (by decide) (by decide) h')
    · exact Or.inr (Finset.mem_image.mpr ⟨g,hs _ hg,he⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨(g,c),Finset.mem_product.mpr
      ⟨hs _ hg,Finset.mem_univ _⟩,congrArg (fun a => child 11 a c) he⟩)

include hs in
theorem fifty (r : Route) (hn : ¬available S r 0 0)
    (ha : ∀ i, 1 ≤ i → i < 50 → available S r i (r.depth i)) :
    50 ≤ B.card := by
  have h₁ := suffix_known r ha 1 (by decide) le_rfl
  have h₂ : ¬onPath S 1 (r.index 1) := by
    rw [show 1 = 0+1 from rfl,Route.index]
    exact next_absent (by decide) (parent_absent r hn) _
  have hr := expand (by decide : 1 ≤ 10) ⟨h₁,h₂⟩
  have he := (Finset.card_le_card (image_in B hs (a:=r.index 1) hr)).trans (sources_size B)
  rw [Finset.card_image_of_injective _ (descend_inj _),Finset.card_univ] at he
  rw [show Fintype.card Leaf = 2048 by simp [Leaf]] at he
  omega


end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
