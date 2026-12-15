import ReadSeparate

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
attribute [local irreducible] ftsSignM wire

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u : Run call) (seed : Seed) (q : Query)

/-- All choices of source for this query can be redrawn together,
as can the consuming address. Earlier stages stay unchanged. -/
def changeSources (v : Run call) : Prop :=
  ∀ w, asQuery w ≠ q →
    (∀ r i x, i < 50 → Consumes r i x q → w ≠ producerWire u r seed i) →
      u.out (call w) = v.out (call w)

theorem vector_wire (v : Run call) (away : changeSources u seed q v)
    {r : Route} {i : Nat} {x : Node} (hi : i < 50)
    (hc : Consumes r i x q) : producerWire u r seed i = producerWire v r seed i := by
  apply wire_agree u v r seed i hi
  intro s hs hl a b
  apply away
  · intro e
    obtain ⟨c,d,hq,_⟩ := read_wire hc
    have hm := (producer_info r i hi).2
    rw [(wire_injective hs (consumer_info r i hi).1 (e.trans hq)).1] at hl
    omega
  · intro t j x hj hx e
    rw [(wire_inj hs (producer_info t j hj).1 e).1,same_stage hj hi hx hc] at hl
    omega

theorem vector_hit (v : Run call) (away : changeSources u seed q v)
    {r : Route} {i : Nat} (hi : i < 50)
    (hc : Consumes r i (fieldValue (packFts (v.out (ftsSignM call r seed))) i) q) :
    let w := producerWire u r seed i
    asQuery w ≠ q ∧ cylinder u seed q (rightInput r i) (w,v.out (call w)) := by
  have he := vector_wire u seed q v away hi hc
  refine ⟨source_ne_read hi hc _ _,r,i,hi,rfl,rfl,?_⟩
  rw [packed_eq v r seed i hi,← he] at hc
  exact hc

/-- Uniform marginal cap for each relevant source. There is no
independence hypothesis between different coordinates. -/
theorem vector_rate {Ω : Type} (runs : Ω → Run call) (wins : Finset Ω) (m : Nat)
    (cap : ∀ b y, asQuery b ≠ q →
      (∃ side, cylinder u seed q side (b,y)) →
      (wins.filter fun z => (runs z).out (call b) = y).card ≤ m)
    (win : ∀ z ∈ wins, changeSources u seed q (runs z) ∧
      ∃ r i, i < 50 ∧ Consumes r i
        (fieldValue (packFts ((runs z).out (ftsSignM call r seed))) i) q) :
    wins.card * (135*2^179) ≤ m * ((2^59+135)*2^256) := by
  classical
  letI : DecidableEq Ω := Classical.typeDecidableEq Ω
  have cover (z) (hz : z ∈ wins) :
      ∃ b, asQuery b ≠ q ∧ ∃ side, cylinder u seed q side (b,(runs z).out (call b)) := by
    obtain ⟨ha,r,i,hi,hc⟩ := win z hz
    obtain ⟨hne,hh⟩ := vector_hit u seed q (runs z) ha hi hc
    exact ⟨_,hne,_,hh⟩
  choose! source he using cover
  let sel := fun z => (source z,(runs z).out (call (source z)))
  let s := wins.image sel
  have valid (p : Block × Answer) (hp : p ∈ s) :
      asQuery p.1 ≠ q ∧ ∃ side, cylinder u seed q side p := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact he z hz
  have cost := separate_rate u seed q s (fun p hp => (valid p hp).2)
  have bound (t : Finset (Block × Answer)) (ht : t ⊆ s) :
      (wins.filter fun z => sel z ∈ t).card ≤ m*t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t h ih =>
      have v := valid p (ht (Finset.mem_insert_self _ _))
      have sub : (wins.filter fun z => sel z ∈ insert p t) ⊆
          (wins.filter fun z => (runs z).out (call p.1) = p.2) ∪
          (wins.filter fun z => sel z ∈ t) := by
        intro z hz
        obtain ⟨hw,hm⟩ := Finset.mem_filter.mp hz
        rcases Finset.mem_insert.mp hm with rfl|hh
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hh⟩)
      rw [Finset.card_insert_of_notMem h,Nat.mul_add,Nat.mul_one,Nat.add_comm]
      exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (cap _ _ v.1 v.2) (ih ((Finset.subset_insert _ _).trans ht))))
  have h := bound s (Finset.Subset.refl _)
  rw [Finset.filter_true_of_mem (fun z hz => Finset.mem_image_of_mem sel hz)] at h
  exact (Nat.mul_le_mul_right _ h).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ cost)

#print axioms vector_wire
#print axioms vector_hit
#print axioms vector_rate
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
