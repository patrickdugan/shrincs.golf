import ReadRedraw

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
attribute [local irreducible] Route.index Route.sibling wire ftsSignM

/-- An adaptive change of route does not change the answer map for
this query. For the private terminal half the index is encoded too. -/
theorem projection_fixed {r t : Route} {i j : Nat} {x z : Node} {q : Query}
    (hi : i < 50) (hj : j < 50) (hx : Consumes r i x q) (hz : Consumes t j z q) :
    projection r i = projection t j := by
  obtain ⟨rfl,hd,he,_⟩ := same_read hi hj hx hz
  funext y
  by_cases ht : i = 49
  · subst i
    have hidx : r.index 49 = t.index 49 := by
      have h := congrArg Site.idx he
      simp [consumer,hd,chainSite,bottom,terminal] at h
      split at h <;> exact h
    simp only [projection,hd,hidx,chainSite,if_true,terminal]
  · simp only [projection,hd,if_neg ht,chainSite,incoming]

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u v : Run call) (seed : Seed)

/-- A fixed representative of the consuming query gives a test
independent of which route the script chooses after the redraw.
For a depth-zero merge both possible field positions are retained. -/
def inputTest (r : Route) (i : Nat) (a b : Node) (y : Answer) : Prop :=
  projection r i y = a ∨
    ((r.depth i).val = 0 ∧ i < 49 ∧ projection r i y = b)

theorem redraw_test {r t : Route} {i j : Nat} {x : Node} {q : Query}
    (hi : i < 50) (hj : j < 50) (hx : Consumes r i x q)
    (a b : Node) (encoded : q = asQuery (wire (consumer r i) a b))
    (y : Answer)
    (away : ∀ w, w ≠ producerWire u t seed j → u.out (call w) = v.out (call w))
    (atWire : v.out (call (producerWire u t seed j)) = y)
    (hc : Consumes t j (fieldValue (packFts (v.out (ftsSignM call t seed))) j) q) :
    inputTest r i a b y := by
  rw [packed_redraw u v t seed j hj y away atWire] at hc
  obtain ⟨c,d,he,hz⟩ := read_wire hc
  obtain ⟨hij,hd,_,_⟩ := same_read hi hj hx hc
  obtain ⟨_,rfl,rfl⟩ := wire_injective (consumer_info r i hi).1
    (consumer_info t j hj).1 (encoded.symm.trans he)
  rw [inputTest,projection_fixed hi hj hx hc,hz]
  by_cases h : (t.depth j).val = 0 ∧ j < 49
  · rw [hd,hij]
    cases e : rightInput t j <;> simp [h.1,h.2]
  · exact Or.inl (by rw [rightInput,if_neg h]; rfl)

theorem single_test (r : Route) (i : Nat) (a b : Node)
    (h : 0 < (r.depth i).val ∨ i = 49) :
    inputTest r i a b = fun y => projection r i y = a := by
  funext y
  apply propext
  exact ⟨fun e => e.resolve_right (fun z => by omega),Or.inl⟩

#print axioms projection_fixed
#print axioms redraw_test
#print axioms single_test
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
