import AdaptiveVisible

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

/-- The benchmark for the fresh trial can inspect all other cells.
Erase the tested cell before choosing the benchmark. -/
def success (u : D) (f : Tab D) :=
  address u.val = none ∧ u ∈ observed D sk strategy rem sr env f ∧
    test u (Function.update f u 0) (f u)

def affected (f : Tab D) :=
  ∃ u, success D sk strategy rem sr env test u f ∧ changes D sk strategy rem sr env u f

/-- No conditions on the reads made by the signer or by key generation.
Only trials with an observable dependency before the visit need an
additional probability estimate. -/
theorem residual_cap (rate : ℝ≥0∞)
    (fresh : ∀ u f, Pr[test u f | ($ᵗ Answer : ProbComp _)] ≤ rate) :
    Pr[fun f => ∃ u, success D sk strategy rem sr env test u f | tableDraw D] ≤
      rate * rem + Pr[affected D sk strategy rem sr env test | tableDraw D] := by
  classical
  let W := fun u f => success D sk strategy rem sr env test u f ∧
    ¬ changes D sk strategy rem sr env u f
  let E := fun f => ∃ u, W u f
  have bound : Pr[E | tableDraw D] ≤ rate * rem := by
    refine le_self_add.trans (capped D E W (observed D sk strategy rem sr env)
      (fun u f => test u (Function.update f u 0)) rate rem (fun _ => 0)
      (fun _ h => h) ?_ (fun u f _ => fresh _ _) ?_)
    · intro u f y h
      refine ⟨observed_move D sk strategy rem sr env u f y h.1.1 h.1.2.1 h.2,?_⟩
      simpa only [Function.update_idem,Function.update_self] using h.1.2.2
    · intro f
      rw [add_zero]
      exact mul_le_mul_right (Nat.cast_le.mpr
        (visit_cap D (signIdeal sk) (scriptAt D sk strategy f) rem sr env f)) _
  refine le_trans ?_ (add_le_add bound le_rfl)
  refine le_trans (probEvent_mono ?_) (probEvent_or_le _ _ _)
  rintro f _ ⟨u,hu⟩
  by_cases h : changes D sk strategy rem sr env u f
  · exact Or.inr ⟨u,hu,h⟩
  · exact Or.inl ⟨u,hu,h⟩

#print axioms residual_cap
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
