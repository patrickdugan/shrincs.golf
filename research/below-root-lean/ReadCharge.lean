import Mathlib.Data.Finset.Card

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
set_option autoImplicit false

variable {Q B H A R : Type}

/-- A genuine verifier read in a table redrawn at the consuming block
cannot use a reserved offer in the original table. The direction of
free_forward matters here. This does not apply to a redraw at a
different source address. -/
theorem genuine_unreserved (encode : B → Q) (redraw : H → Q → A → H)
    (free : H → B → Prop) (reads : H → R → List Q)
    (forward : ∀ h b y, free h b → free (redraw h (encode b) y) b)
    (unused : ∀ h b, free h b → ∀ r, encode b ∉ reads h r)
    (h : H) (b : B) (y : A) (r : R)
    (hit : encode b ∈ reads (redraw h (encode b) y) r) :
    ¬ free h b :=
  fun hf => unused _ b (forward h b y hf) r hit

/-- Count distinct consuming addresses across all routes and all
successful redraws together. The reserved set, probes and roots are
computed on the original external list. -/
theorem genuine_count (encode : B → Q) (redraw : H → Q → A → H)
    (free : H → B → Prop) (reads : H → R → List Q) (plain : Q → Prop)
    (forward : ∀ h b y, free h b → free (redraw h (encode b) y) b)
    (unused : ∀ h b, free h b → ∀ r, encode b ∉ reads h r)
    (verifier : ∀ h r q, q ∈ reads h r → plain q)
    (h : H) (xs : List Q) (s : Finset Q) (reserved : Finset B)
    (probes roots : Nat)
    (count : ∀ t : Finset B, (∀ b ∈ t, plain (encode b) ∧ encode b ∈ xs) →
      probes + t.card + roots ≤ xs.length)
    (offer : ∀ b ∈ reserved, free h b ∧ plain (encode b) ∧ encode b ∈ xs)
    (visit : ∀ u ∈ s, u ∈ xs)
    (hit : ∀ u ∈ s, ∃ b y r, encode b = u ∧ u ∈ reads (redraw h u y) r) :
    s.card ≤ xs.length - probes - roots - reserved.card := by
  classical
  -- The empty case also works with empty block and route types.
  by_cases ne : s.Nonempty
  · obtain ⟨u,hu⟩ := ne
    obtain ⟨b,y,r,_⟩ := hit u hu
    let : Nonempty B := ⟨b⟩
    let : Nonempty A := ⟨y⟩
    let : Nonempty R := ⟨r⟩
    choose! block ans route spec using hit
    have inj : Set.InjOn block (s : Set Q) := by
      intro x hx z hz he
      exact (spec x hx).1.symm.trans ((congrArg encode he).trans (spec z hz).1)
    have dis : Disjoint (s.image block) reserved := by
      apply Finset.disjoint_left.mpr
      intro c hc ho
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
      apply genuine_unreserved encode redraw free reads forward unused h (block x)
        (ans x) (route x) _ (offer _ ho).1
      rw [(spec x hx).1]
      exact (spec x hx).2
    have hc := count (s.image block ∪ reserved) (by
      intro c hc
      rcases Finset.mem_union.mp hc with hm|hm
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
        rw [(spec x hx).1]
        exact ⟨verifier _ _ _ (spec x hx).2,visit x hx⟩
      · exact (offer _ hm).2)
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_iff.mpr inj] at hc
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    exact Nat.zero_le _

#print axioms genuine_unreserved
#print axioms genuine_count
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
