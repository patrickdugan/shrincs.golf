import AdaptiveDebit

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge UpperTree
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 600000
noncomputable section

/-- Use the signature of Ring.plain_count. A table cell may have many
witnesses. Pick one block per cell, and count the disjoint union with
the reserved offers. No surjectivity onto the list is needed. -/
theorem external_count {D : Finset Query}
    (xs : List Query) (s : Finset D) (reserved : Finset Block)
    (plain : Query → Prop) (probes roots : ℕ)
    (count : ∀ t : Finset Block, (∀ z ∈ t, plain (asQuery z) ∧ asQuery z ∈ xs) →
      probes + t.card + roots ≤ xs.length)
    (saved : ∀ z ∈ reserved, plain (asQuery z) ∧ asQuery z ∈ xs)
    (visit : ∀ u ∈ s, u.val ∈ xs)
    (eligible : ∀ u ∈ s, ∃ z : Block, asQuery z = u.val ∧ plain u.val ∧ z ∉ reserved) :
    s.card ≤ xs.length - probes - roots - reserved.card := by
  classical
  choose! block hb using eligible
  have inj : Set.InjOn block (s : Set D) := by
    intro u hu v hv he
    apply Subtype.ext
    exact (hb u hu).1.symm.trans ((congrArg asQuery he).trans (hb v hv).1)
  have dis : Disjoint (s.image block) reserved := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact (hb u hu).2.2 h
  have h := count (s.image block ∪ reserved) (by
    intro z hz
    rcases Finset.mem_union.mp hz with hm|hm
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
      rw [(hb u hu).1]
      exact ⟨(hb u hu).2.1,visit u hu⟩
    · exact saved z hm)
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_iff.mpr inj] at h
  omega

variable (D : Finset Query) (sk : SecretKey) (strategy : Option Top → Script)
  (rem sr : ℕ) (env : Point → Answer)
  (test : D → Tab D → Answer → Prop) (site : D → CounterSite D)

local notation "L" => fun f => queries D (signIdeal sk) (scriptAt D sk strategy f) rem sr env f
local notation "A" => payable D sk strategy rem sr env test site
local notation "V" => observed D sk strategy rem sr env

theorem observed_count (funded : Tab D → Finset D) (f : Tab D)
    (reserved : Finset Block) (plain : Query → Prop) (probes roots : ℕ)
    (count : ∀ t : Finset Block, (∀ z ∈ t, plain (asQuery z) ∧ asQuery z ∈ (L) f) →
      probes + t.card + roots ≤ ((L) f).length)
    (saved : ∀ z ∈ reserved, plain (asQuery z) ∧ asQuery z ∈ (L) f)
    (eligible : ∀ u ∈ (A f \ funded f) ∩ V f,
      ∃ z : Block, asQuery z = u.val ∧ plain u.val ∧ z ∉ reserved) :
    ((A f \ funded f) ∩ V f).card ≤ ((L) f).length - probes - roots - reserved.card := by
  apply external_count _ _ _ plain _ _ count saved _ eligible
  intro u hu
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2

#print axioms external_count
#print axioms observed_count
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
