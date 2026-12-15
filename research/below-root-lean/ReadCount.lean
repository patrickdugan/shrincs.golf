import ReadCharge
import ReadPair

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  {H : Type} (runAt : H → Run call) (seed : Seed)
  (redraw : H → Query → Answer → H) (free : H → Block → Prop)
  (reads : H → Route → List Query) (plain : Query → Prop)

/-- Count the actual observation cells (a subtype of queries). Each
redraw may have a different route and field. The recovered consuming
equations and the reserve are both on the original table. -/
theorem packed_count {D : Finset Query}
    (away : ∀ h q y w, asQuery w ≠ q →
      (runAt h).out (call w) = (runAt (redraw h q y)).out (call w))
    (forward : ∀ h b y, free h b → free (redraw h (asQuery b) y) b)
    (unused : ∀ h b, free h b → ∀ r, asQuery b ∉ reads h r)
    (verifier : ∀ h r q, q ∈ reads h r → plain q)
    (h : H) (xs : List Query) (s : Finset D) (reserved : Finset Block)
    (probes roots : Nat)
    (count : ∀ t : Finset Block, (∀ b ∈ t, plain (asQuery b) ∧ asQuery b ∈ xs) →
      probes + t.card + roots ≤ xs.length)
    (offer : ∀ b ∈ reserved, free h b ∧ plain (asQuery b) ∧ asQuery b ∈ xs)
    (visit : ∀ u ∈ s, u.val ∈ xs)
    (hit : ∀ u ∈ s, ∃ y r i, i < 50 ∧ u.val ∈ reads (redraw h u.val y) r ∧
      Consumes r i (fieldValue (packFts ((runAt (redraw h u.val y)).out
        (ftsSignM call r seed))) i) u.val) :
    s.card ≤ xs.length - probes - roots - reserved.card ∧
    ∀ u ∈ s, ∃ r i, i < 50 ∧
      Consumes r i (fieldValue (packFts ((runAt h).out (ftsSignM call r seed))) i) u.val ∧
      asQuery (producerWire (runAt h) r seed i) ≠ u.val := by
  classical
  constructor
  · rw [← Finset.card_image_of_injective s (f := fun u : D => u.val) Subtype.val_injective]
    apply genuine_count asQuery redraw free reads plain forward unused verifier
      h xs _ reserved probes roots count offer
    · intro q hq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
      exact visit u hu
    · intro q hq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨y,r,i,_,hr,hc⟩ := hit u hu
      obtain ⟨a,b,he,_⟩ := read_wire hc
      exact ⟨_,y,r,he.symm,hr⟩
  · intro u hu
    obtain ⟨y,r,i,hi,_,hc⟩ := hit u hu
    have orig := consumer_back (runAt h) (runAt (redraw h u.val y)) r seed hi hc
      (away h u.val y)
    exact ⟨r,i,hi,orig,source_ne_read hi orig _ _⟩

#print axioms packed_count
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
