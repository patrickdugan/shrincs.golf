import TableCharge

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.TableCharge
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 400000

variable (D : Finset Query)

/-- A hit on a resampled table must be chargeable on the reference run.
The visit set can depend on that run. Repeated visits to one query pay
once. The unused portion can pay for other stopped transcript charges. -/
theorem capped (event : Tab D → Prop) (witness : D → Tab D → Prop)
    (visits : Tab D → Finset D) (test : D → Tab D → BitVec 256 → Prop)
    (rate : ℝ≥0∞) (rem : ℕ) (reserved : Tab D → ℝ≥0∞)
    (cover : ∀ f, event f → ∃ q, witness q f)
    (move : ∀ q f a, witness q (Function.update f q a) → q ∈ visits f ∧ test q f a)
    (fresh : ∀ q f, q ∈ visits f →
      Pr[test q f | ($ᵗ BitVec 256 : ProbComp _)] ≤ rate)
    (room : ∀ f, rate * (visits f).card + reserved f ≤ rate * rem) :
    Pr[event | tableDraw D] + expectedValue (tableDraw D) reserved ≤ rate * rem := by
  classical
  let charge := fun (f : Tab D) (q : D) =>
    Pr[fun a => witness q (Function.update f q a) | ($ᵗ BitVec 256 : ProbComp _)]
  have cap (f : Tab D) : (∑ q : D, charge f q) ≤ rate * (visits f).card := by
    rw [← Finset.sum_subset (Finset.subset_univ (visits f))
      (f := charge f) (by
        intro q _ hq
        have h : (fun a => witness q (Function.update f q a)) = (fun _ => False) := by
          funext a
          exact propext ⟨fun h => hq (move q f a h).1,False.elim⟩
        unfold charge
        rw [h]
        simp)]
    calc
      _ ≤ ∑ _q ∈ visits f, rate := by
        refine Finset.sum_le_sum fun q hq => le_trans ?_ (fresh q f hq)
        exact probEvent_mono fun a _ ha => (move q f a ha).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  refine (add_le_add (joint D event witness _ cover cap) le_rfl).trans ?_
  rw [← expectedValue_add]
  have h : Pr[⊥ | tableDraw D] = 0 := by simp [tableDraw]
  exact (expectedValue_mono_of_support (mx := tableDraw D) (fun f _ => room f)).trans
    (expectedValue_const h _).le

#print axioms capped
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.TableCharge
