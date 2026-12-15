import AdaptiveSensitivity

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section

variable (D : Finset Query) (sk : SecretKey) (strategy : Option Top → Script)
  (rem sr : ℕ) (env : Point → Answer) (test : D → Tab D → Answer → Prop)

/-- Cells with observable prefix dependence which have no external
debit on this run. Count a cell only if some fresh answer wins. -/
def extra (f : Tab D) : Finset D := by
  classical
  exact Finset.univ.filter fun u =>
    u ∉ observed D sk strategy rem sr env f ∧
    changes D sk strategy rem sr env u f ∧
    ∃ y, success D sk strategy rem sr env test u (Function.update f u y)

theorem extra_internal (f : Tab D) (u : D)
    (hu : u ∈ extra D sk strategy rem sr env test f) :
    internal D sk strategy rem sr env u f := by
  classical
  exact changed_read D sk strategy rem sr env _ _ (Finset.mem_filter.mp hu).2.2.1

/-- The extra term is now a fresh test price on reference traces.
It does not include a second charge for any externally queried cell. -/
theorem changed_budget (rate : ℝ≥0∞)
    (fresh : ∀ u f, Pr[test u f | ($ᵗ Answer : ProbComp _)] ≤ rate) :
    Pr[fun f => ∃ u, success D sk strategy rem sr env test u f | tableDraw D] ≤
    expectedValue (tableDraw D) fun f =>
      rate * (observed D sk strategy rem sr env f).card +
      ∑ u ∈ extra D sk strategy rem sr env test f,
        Pr[fun y => success D sk strategy rem sr env test u (Function.update f u y)
          | ($ᵗ Answer : ProbComp _)] := by
  classical
  apply joint D _ (success D sk strategy rem sr env test) _ (fun _ h => h)
  intro f
  let A := observed D sk strategy rem sr env f
  let B := extra D sk strategy rem sr env test f
  let price := fun u => Pr[fun y => success D sk strategy rem sr env test u
    (Function.update f u y) | ($ᵗ Answer : ProbComp _)]
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_filter.mp hv).2.1 hu
  have zero (u : D) (hu : u ∉ A ∪ B) : price u = 0 := by
    have no : (fun y => success D sk strategy rem sr env test u (Function.update f u y))
        = (fun _ => False) := by
      funext y
      apply propext
      refine ⟨fun h => hu ?_,False.elim⟩
      apply Finset.mem_union.mpr
      rcases move_or_change D sk strategy rem sr env u f y h.1 h.2.1 with ha|hc
      · exact Or.inl ha
      by_cases hm : u ∈ A
      · exact Or.inl hm
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,hc,y,h⟩)
    unfold price
    rw [no]
    simp
  change (∑ u : D, price u) ≤ rate * A.card + ∑ u ∈ B, price u
  rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B)) (f := price)
    (fun u _ hu => zero u hu),Finset.sum_union dis]
  apply add_le_add_left
  calc
    _ ≤ ∑ _u ∈ A, rate := by
      apply Finset.sum_le_sum
      intro u _
      apply le_trans _ (fresh u (Function.update f u 0))
      apply probEvent_mono
      intro y _ h
      simpa only [Function.update_idem,Function.update_self] using h.2.2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

#print axioms extra_internal
#print axioms changed_budget
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
