import ReadRate

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u : Run call) (seed : Seed) (q : Query)

/-- A route may be picked after both answers have changed. Only the
value at its reference producer is prescribed. The consuming answer
can be chosen arbitrarily and can even depend on the fresh input. -/
def possibleInput (y : Answer) : Prop :=
  ∃ (v : Run call) (r : Route) (i : Nat), i < 50 ∧
    (∀ w, w ≠ producerWire u r seed i → asQuery w ≠ q →
      u.out (call w) = v.out (call w)) ∧
    v.out (call (producerWire u r seed i)) = y ∧
    Consumes r i (fieldValue (packFts (v.out (ftsSignM call r seed))) i) q

theorem possible_consumes (y : Answer) (hy : possibleInput u seed q y) :
    ∃ r i, i < 50 ∧ Consumes r i (projection r i y) q := by
  obtain ⟨v,r,i,hi,away,he,hc⟩ := hy
  rw [pair_field u v r seed hi hc away,he] at hc
  exact ⟨r,i,hi,hc⟩

/-- There is no factor for the number of routes, producer addresses
or choices of the other answer. This counts a single shared input
draw, not separate independent draws for different producer sites. -/
theorem all_routes_rate (s : Finset Answer)
    (hit : ∀ y ∈ s, possibleInput u seed q y) :
    s.card * (135*2^179) ≤ (2^59+135)*2^256 := by
  by_cases ne : s.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨r,i,hi,hc⟩ := possible_consumes u seed q x (hit x hx)
    obtain ⟨a,b,ha,_⟩ := read_wire hc
    apply input_rate r i a b
    intro y hy
    obtain ⟨t,j,hj,ht⟩ := possible_consumes u seed q y (hit y hy)
    obtain ⟨c,d,he,hz⟩ := read_wire ht
    obtain ⟨hij,hd,_,_⟩ := same_read hi hj hc ht
    obtain ⟨_,rfl,rfl⟩ := wire_injective (consumer_info r i hi).1
      (consumer_info t j hj).1 (ha.symm.trans he)
    rw [inputTest,projection_fixed hi hj hc ht,hz]
    by_cases h : (t.depth j).val = 0 ∧ j < 49
    · rw [hd,hij]
      cases e : rightInput t j <;> simp [h.1,h.2]
    · exact Or.inl (by rw [rightInput,if_neg h]; rfl)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.zero_mul]
    exact Nat.zero_le _

#print axioms possible_consumes
#print axioms all_routes_rate
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
