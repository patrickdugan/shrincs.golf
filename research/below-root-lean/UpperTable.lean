import TableCharge
import UpperCounterM

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets
open Contest (counterM asQuery)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 450000
noncomputable section

variable (D : Finset Query) (p : Pos) (r t : Node × Node) (sib : Node)
    (s : HTFields) (ctr : Nat)

def history (f : TableCharge.Tab D) :=
  observeCounter (S2795.Budgets.extend D ∅ f) (counterM p sib t)

private theorem elsewhere (q : D) (f : TableCharge.Tab D) (a : Answer)
    (x : Query) (hx : x ≠ q.val) :
    S2795.Budgets.extend D ∅ f x = S2795.Budgets.extend D ∅ (Function.update f q a) x := by
  by_cases h : x ∈ D
  · have e : (⟨x,h⟩ : D) ≠ q := fun he => hx (congrArg Subtype.val he)
    simp [S2795.Budgets.extend,h,Function.update_of_ne e]
  · simp [S2795.Budgets.extend,h]

/-- The reference counter history used to price a hit is the one on the
original random table. Only successful resamplings must preserve it.
The test can inspect the whole ordered trace and its final outcome. -/
theorem counter_bill (hc : ctr < CR 0)
    (q : D) (hq : q.val = asQuery (HT.wordBlock p 0 ctr r))
    (test : List Query × Outcome → Answer → Prop) :
    Pr[fun f => test (history D p t sib f) (f q) ∧
        (r ≠ t ∨ ∃ xs c, HT.decodeWord 0 (f q) = some (xs,c) ∧
          HT.joinLeaf s 0 c = some sib ∧ (history D p t sib f).2 ≠ some (ctr,xs))
        | tableDraw D] ≤
      expectedValue (tableDraw D) fun f =>
        Pr[test (history D p t sib f) | ($ᵗ Answer : ProbComp _)] := by
  classical
  rw [TableCharge.one D q]
  apply expectedValue_mono_of_support
  intro f _
  apply probEvent_mono
  intro a _
  rw [Function.update_self]
  rintro ⟨ht,h⟩
  let g := S2795.Budgets.extend D ∅ (Function.update f q a)
  have alt : ∀ x, x ≠ asQuery (HT.wordBlock p 0 ctr r) → S2795.Budgets.extend D ∅ f x = g x := by
    rw [← hq]
    exact elsewhere D q f a
  have inv : history D p t sib f = history D p t sib (Function.update f q a) := by
    by_cases hne : r ≠ t
    · exact changed_counter_trace g _ p r t sib ctr hc hne alt
    obtain ⟨xs,c,hw,hj,hn⟩ := h.resolve_left hne
    have atq : g (asQuery (HT.wordBlock p 0 ctr r)) = a := by
      rw [← hq]
      simp [g,S2795.Budgets.extend,q.property]
    have e : t = r := (not_not.mp hne).symm
    subst t
    exact fresh_counter_trace g _ p r sib s ctr c xs hc (atq.symm ▸ hw) hj hn alt
  rw [inv]
  exact ht

#print axioms counter_bill
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
