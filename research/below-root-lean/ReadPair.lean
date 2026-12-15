import ReadTest

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u v : Run call) (r : Route) (seed : Seed)
  {i : Nat} {x : Node} {q : Query}

/-- The consuming answer may change at the same time as the producing
answer. Choose the source address before either draw. -/
theorem pair_wire (hi : i < 50) (hc : Consumes r i x q)
    (away : ∀ w, w ≠ producerWire u r seed i → asQuery w ≠ q →
      u.out (call w) = v.out (call w)) :
    asQuery (producerWire u r seed i) ≠ q ∧
    producerWire u r seed i = producerWire v r seed i := by
  refine ⟨source_ne_read hi hc _ _,wire_agree u v r seed i hi ?_⟩
  intro s hs hl a b
  apply away
  · intro h
    rw [(wire_inj hs (producer_info r i hi).1 h).1] at hl
    omega
  · intro h
    obtain ⟨c,d,he,_⟩ := read_wire hc
    have hp := (producer_info r i hi).2
    rw [(wire_injective hs (consumer_info r i hi).1 (h.trans he)).1] at hl
    omega

theorem pair_field (hi : i < 50) (hc : Consumes r i x q)
    (away : ∀ w, w ≠ producerWire u r seed i → asQuery w ≠ q →
      u.out (call w) = v.out (call w)) :
    fieldValue (packFts (v.out (ftsSignM call r seed))) i =
      projection r i (v.out (call (producerWire u r seed i))) := by
  rw [packed_eq v r seed i hi,← (pair_wire u v r seed hi hc away).2]

/-- Specializing to the consuming redraw transports the field equation
back to the original signer, including the two merge orientations. -/
theorem consumer_field (hi : i < 50) (hc : Consumes r i x q)
    (away : ∀ w, asQuery w ≠ q → u.out (call w) = v.out (call w)) :
    fieldValue (packFts (v.out (ftsSignM call r seed))) i =
      fieldValue (packFts (u.out (ftsSignM call r seed))) i := by
  have he := fun w (_ : w ≠ producerWire u r seed i) => away w
  rw [pair_field u v r seed hi hc he,packed_eq u r seed i hi,
    away _ (pair_wire u v r seed hi hc he).1]

theorem consumer_back (hi : i < 50)
    (hc : Consumes r i (fieldValue (packFts (v.out (ftsSignM call r seed))) i) q)
    (away : ∀ w, asQuery w ≠ q → u.out (call w) = v.out (call w)) :
    Consumes r i (fieldValue (packFts (u.out (ftsSignM call r seed))) i) q := by
  rw [← consumer_field u v r seed hi hc away]
  exact hc

#print axioms pair_wire
#print axioms pair_field
#print axioms consumer_field
#print axioms consumer_back
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
