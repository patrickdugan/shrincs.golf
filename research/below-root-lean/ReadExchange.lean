import ReadVector

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
attribute [local irreducible] ftsSignM wire
noncomputable section
open scoped Classical

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  {D : Finset Query} (atTable : (D → Answer) → Run call)
  (seed : Seed) (q : Query)

/-- The address set is selected from the first table only. -/
def redrawAt (f : D → Answer) (a : Query) : Prop :=
  a = q ∨ ∃ r i x, i < 50 ∧ Consumes r i x q ∧
    asQuery (producerWire (atTable f) r seed i) = a

open Classical in
def exchange (p : (D → Answer) × (D → Answer)) : (D → Answer) × (D → Answer) :=
  (fun a => if redrawAt atTable seed q p.1 a.val then p.2 a else p.1 a,
   fun a => if redrawAt atTable seed q p.1 a.val then p.1 a else p.2 a)

variable (locality : ∀ f g b, (∀ a : D, a.val = asQuery b → f a = g a) →
    (atTable f).out (call b) = (atTable g).out (call b))

include locality in
theorem exchange_away (f g : D → Answer) :
    changeSources (atTable f) seed q (atTable (exchange atTable seed q (f,g)).1) := by
  classical
  intro b hq hw
  apply locality
  intro a ha
  have hn : ¬ redrawAt atTable seed q f a.val := by
    rw [ha]
    rintro (h|⟨r,i,x,hi,hc,e⟩)
    · exact hq h
    · apply hw r i x hi hc
      unfold asQuery at e
      cases e
      rfl
  simp only [exchange,if_neg hn]

include locality in
theorem exchange_same (f g : D → Answer) :
    redrawAt atTable seed q (exchange atTable seed q (f,g)).1 =
      redrawAt atTable seed q f := by
  have ha := exchange_away atTable seed q locality f g
  funext a
  apply propext
  constructor
  · rintro (h|⟨r,i,x,hi,hc,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r,i,x,hi,hc,by rw [vector_wire _ _ _ _ ha hi hc,e]⟩
  · rintro (h|⟨r,i,x,hi,hc,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r,i,x,hi,hc,by rw [← vector_wire _ _ _ _ ha hi hc,e]⟩

/- Counting pairs before the exchange gives exactly the same number
as counting after it, even with table-dependent address selection. -/
include locality in
theorem exchange_twice : Function.Involutive (exchange atTable seed q) := by
  classical
  rintro ⟨f,g⟩
  have he := exchange_same atTable seed q locality f g
  apply Prod.ext <;> funext a <;> rw [exchange] <;>
    simp only [he] <;> simp only [exchange] <;> split <;> rfl

include locality in
theorem exchange_card (s : Finset ((D → Answer) × (D → Answer))) :
    (s.image (exchange atTable seed q)).card = s.card :=
  Finset.card_image_of_injective _ (exchange_twice atTable seed q locality).injective

#print axioms exchange_away
#print axioms exchange_same
#print axioms exchange_twice
#print axioms exchange_card
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
