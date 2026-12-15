import AdaptiveCounter

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge UpperTree
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 600000
noncomputable section

variable (D : Finset Query) (sk : SecretKey) (strategy : Option Top → Script)
  (rem sr : ℕ) (env : Point → Answer)
  (test : D → Tab D → Answer → Prop) (site : D → CounterSite D)

def eitherHit (u : D) (f : Tab D) :=
  success D sk strategy rem sr env test u f ∨ trial D sk strategy rem sr env site u f

def eitherTest (u : D) (f : Tab D) (y : Answer) :=
  test u (Function.update f u 0) y ∨
    ((site u).q = u ∧ (site u).test
      (history D (site u).p (site u).t (site u).sib f) y)

/-- Charge the union on a common fresh answer. This allows overlap
between a history test and an erased-table test at the same address. -/
theorem either_move (u : D) (f : Tab D) (y : Answer)
    (hit : eitherHit D sk strategy rem sr env test site u (Function.update f u y)) :
    (u ∈ observed D sk strategy rem sr env f ∨
      (changes D sk strategy rem sr env u f ∧ internal D sk strategy rem sr env u f)) ∧
    eitherTest D test site u f y := by
  have hv : address u.val = none ∧
      u ∈ observed D sk strategy rem sr env (Function.update f u y) := by
    rcases hit with h|h <;> exact ⟨h.1,h.2.1⟩
  refine ⟨?_,?_⟩
  · exact (move_or_change D sk strategy rem sr env u f y hv.1 hv.2).imp_right
      fun h => ⟨h,changed_read D sk strategy rem sr env u f h⟩
  rcases hit with h|h
  · left
    simpa only [Function.update_self,Function.update_idem] using h.2.2
  · exact Or.inr ⟨h.2.2.1,(counter_redraw D (site u) f y (by
      rw [h.2.2.1]; exact h.2.2.2)).2⟩

def payable (f : Tab D) : Finset D := by
  classical
  exact Finset.univ.filter fun u => ∃ y,
    eitherHit D sk strategy rem sr env test site u (Function.update f u y)

def jointFee (u : D) (f : Tab D) :=
  Pr[eitherTest D test site u f | ($ᵗ Answer : ProbComp _)]

theorem payable_internal (f : Tab D) (u : D)
    (hu : u ∈ payable D sk strategy rem sr env test site f)
    (hn : u ∉ observed D sk strategy rem sr env f) :
    changes D sk strategy rem sr env u f ∧ internal D sk strategy rem sr env u f := by
  classical
  obtain ⟨y,h⟩ := (Finset.mem_filter.mp hu).2
  exact (either_move D sk strategy rem sr env test site u f y h).1.resolve_left hn

theorem union_budget :
    Pr[fun f => ∃ u, eitherHit D sk strategy rem sr env test site u f | tableDraw D] ≤
      expectedValue (tableDraw D) fun f =>
        ∑ u ∈ payable D sk strategy rem sr env test site f, jointFee D test site u f := by
  classical
  apply joint D _ (eitherHit D sk strategy rem sr env test site) _ (fun _ h => h)
  intro f
  let s := payable D sk strategy rem sr env test site f
  let w := fun (u : D) (y : Answer) =>
    eitherHit D sk strategy rem sr env test site u (Function.update f u y)
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (f := fun u => Pr[w u | ($ᵗ Answer : ProbComp _)]) (by
      intro u _ hn
      have h : w u = fun _ => False := by
        funext y
        exact propext ⟨fun e => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,e⟩),False.elim⟩
      rw [h]
      simp)]
  apply Finset.sum_le_sum
  intro u _
  apply probEvent_mono
  exact fun y _ h => (either_move D sk strategy rem sr env test site u f y h).2

#print axioms either_move
#print axioms payable_internal
#print axioms union_budget
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
