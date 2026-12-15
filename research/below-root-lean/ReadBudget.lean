import ReadUnion

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u : Run call) (seed : Seed) {D : Finset Query}

/-- Count (external address, fresh answer) pairs. The sets of successful
answers may differ by address. Repeated visits and multiple route
witnesses for one pair are charged once. -/
theorem pair_count (cells : Finset D) (wins : Finset (D × Answer))
    (member : ∀ z ∈ wins, z.1 ∈ cells)
    (win : ∀ z ∈ wins, possibleInput u seed z.1.val z.2) :
    wins.card * (135*2^179) ≤ cells.card * ((2^59+135)*2^256) := by
  classical
  induction cells using Finset.induction_on generalizing wins with
  | empty =>
    have h : wins = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      Finset.notMem_empty _ (member z hz)
    simp [h]
  | @insert a cells ha ih =>
    let same := wins.filter (fun z => z.1 = a)
    let rest := wins.filter (fun z => ¬z.1 = a)
    have parts : same.card + rest.card = wins.card :=
      Finset.card_filter_add_card_filter_not (fun z : D × Answer => z.1 = a)
    have hinj : Set.InjOn Prod.snd (same : Set (D × Answer)) := by
      intro x hx y hy eq
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) eq
    have hrate := all_routes_rate u seed a.val (same.image Prod.snd) (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hw,he⟩ := Finset.mem_filter.mp hz
      rw [← he]
      exact win z hw)
    rw [Finset.card_image_iff.mpr hinj] at hrate
    have hrest := ih rest (by
      intro z hz
      obtain ⟨hw,hne⟩ := Finset.mem_filter.mp hz
      exact (Finset.mem_insert.mp (member z hw)).resolve_left hne)
      (fun z hz => win z (Finset.mem_filter.mp hz).1)
    rw [← parts,Nat.add_mul,Finset.card_insert_of_notMem ha,Nat.add_mul,Nat.one_mul,
      Nat.add_comm (cells.card * _)]
    exact Nat.add_le_add hrate hrest

variable {H : Type} (runAt : H → Run call)
  (redraw : H → Query → Answer → H) (free : H → Block → Prop)
  (reads : H → Route → List Query) (plain : Query → Prop)

/-- Fresh input slice on observed consuming cells. The hypothesis seen
concerns a consuming redraw alone. A winning pair may use a simultaneous
source redraw. No assertion about invisible cells or upper binding. -/
theorem packed_budget
    (forward : ∀ h b y, free h b → free (redraw h (asQuery b) y) b)
    (unused : ∀ h b, free h b → ∀ r, asQuery b ∉ reads h r)
    (verifier : ∀ h r q, q ∈ reads h r → plain q)
    (h : H) (xs : List Query) (reserved : Finset Block) (probes roots : Nat)
    (count : ∀ t : Finset Block, (∀ b ∈ t, plain (asQuery b) ∧ asQuery b ∈ xs) →
      probes + t.card + roots ≤ xs.length)
    (offer : ∀ b ∈ reserved, free h b ∧ plain (asQuery b) ∧ asQuery b ∈ xs)
    (wins : Finset (D × Answer))
    (seen : ∀ z ∈ wins, z.1.val ∈ xs ∧ ∃ y r, z.1.val ∈ reads (redraw h z.1.val y) r)
    (win : ∀ z ∈ wins, possibleInput (runAt h) seed z.1.val z.2) :
    wins.card * (135*2^179) ≤
      (xs.length - probes - roots - reserved.card) * ((2^59+135)*2^256) := by
  classical
  let cells := wins.image Prod.fst
  refine (pair_count (runAt h) seed cells wins (fun z hz => Finset.mem_image_of_mem _ hz)
    win).trans (Nat.mul_le_mul_right _ ?_)
  rw [← Finset.card_image_of_injective cells (f := fun z : D => z.val) Subtype.val_injective]
  apply genuine_count asQuery redraw free reads plain forward unused verifier h xs _
    reserved probes roots count offer
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact (seen z hz).1
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,r,hr⟩ := (seen z hz).2
    obtain ⟨t,i,_,hc⟩ := possible_consumes (runAt h) seed _ _ (win z hz)
    obtain ⟨_,_,he,_⟩ := read_wire hc
    exact ⟨_,y,r,he.symm,hr⟩

#print axioms pair_count
#print axioms packed_budget
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
