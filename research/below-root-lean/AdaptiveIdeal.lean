import AdaptiveTable

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge S2795.Red
open S2795 (skSeedOf)
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section

variable (D : Finset Query) (sk : SecretKey) (strategy : Option Top → Script)
  (rem sr : ℕ) (env : Point → Answer)

def scriptAt (f : Tab D) :=
  strategy (evalWithAnswerFn (oracle D f) (makeTopM (skSeedOf sk)))

def exposed (u : D) (f : Tab D) :=
  u.val ∉ asked (oracle D f) (makeTopM (skSeedOf sk)) ∧
  reached D (signIdeal sk) (scriptAt D sk strategy f) rem sr env u f

theorem exposed_move (u : D) (f : Tab D) (y : Answer)
    (h : exposed D sk strategy rem sr env u (Function.update f u y)) :
    exposed D sk strategy rem sr env u f := by
  have eq := unchanged (oracle D (Function.update f u y)) (oracle D f)
    (makeTopM (skSeedOf sk)) (by
      intro x hx
      by_cases e : x ∈ D
      · have ne : (⟨x,e⟩ : D) ≠ u := by
          intro he
          exact h.1 ((congrArg Subtype.val he : x = u.val) ▸ hx)
        simp [oracle,S2795.Budgets.extend,e,Function.update_of_ne ne]
      · simp [oracle,S2795.Budgets.extend,e])
  refine ⟨by rw [eq.1]; exact h.1,?_⟩
  unfold scriptAt
  rw [eq.2]
  exact stable _ _ _ _ _ _ _ _ _ h.2

def eligible (f : Tab D) : Finset D := by
  classical
  exact Finset.univ.filter fun u => exposed D sk strategy rem sr env u f

theorem eligible_cap (f : Tab D) :
    (eligible D sk strategy rem sr env f).card ≤ rem := by
  classical
  apply le_trans _ (visit_cap D (signIdeal sk) (scriptAt D sk strategy f) rem sr env f)
  apply Finset.card_le_card
  intro u hu
  have he := (Finset.mem_filter.mp hu).2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,first_mem _ _ _ _ _ _ _ he.1 he.2⟩

/-- The test can depend on the whole table with the trial answer
installed. The remaining charge is measured on the reference table. -/
theorem ideal_joint (test : D → Tab D → Prop) (rate : ℝ≥0∞)
    (reserved : Tab D → ℝ≥0∞)
    (fresh : ∀ u f, exposed D sk strategy rem sr env u f →
      Pr[fun y => test u (Function.update f u y) | ($ᵗ Answer : ProbComp _)] ≤ rate)
    (room : ∀ f, rate * (eligible D sk strategy rem sr env f).card + reserved f ≤ rate * rem) :
    Pr[fun f => ∃ u, exposed D sk strategy rem sr env u f ∧ test u f | tableDraw D] +
      expectedValue (tableDraw D) reserved ≤ rate * rem := by
  classical
  exact capped D _ (fun u f => exposed D sk strategy rem sr env u f ∧ test u f)
    (eligible D sk strategy rem sr env) (fun u f y => test u (Function.update f u y))
    rate rem reserved (fun _ h => h)
    (fun u f y h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      exposed_move D sk strategy rem sr env u f y h.1⟩,h.2⟩)
    (fun u f h => fresh u f (Finset.mem_filter.mp h).2) room

#print axioms exposed_move
#print axioms eligible_cap
#print axioms ideal_joint
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
