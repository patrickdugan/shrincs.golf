import ShrincsGolfCandidate.S2795.Infra
import VCVio.EvalDist.Expectation

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.TableCharge
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 450000
noncomputable section

variable (D : Finset Query)
abbrev Tab := ↥D → BitVec 256

private theorem swap {A B : Type} (p : ProbComp A) (q : ProbComp B) (f : A → B → ℝ≥0∞) :
    expectedValue p (fun a => expectedValue q (f a)) =
      expectedValue q fun b => expectedValue p fun a => f a b := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun w => tsum_congr fun y => mul_left_comm _ _ _

private theorem linear {A I : Type} (p : ProbComp A) (s : Finset I) (f : I → A → ℝ≥0∞) :
    expectedValue p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expectedValue p (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact expectedValue_const (by simp) 0
  | cons i s hi ih => simp only [Finset.sum_cons]; rw [expectedValue_add, ih]

/-- Move one table entry inside the expectation. The original event may
depend on the entire table, including the answer that chose the query. -/
theorem one (q : D) (E : Tab D → Prop) :
    Pr[E | tableDraw D] = expectedValue (tableDraw D) fun f =>
      Pr[fun a => E (Function.update f q a) | ($ᵗ BitVec 256 : ProbComp _)] := by
  classical
  let _ : SampleableType (Tab D) := tableSampler D
  have h := absorb q (fun g => (pure g : ProbComp (Tab D)))
  simp only [bind_pure] at h
  unfold tableDraw
  rw [← probEvent_evalSPMF, ← h, probEvent_evalSPMF, probEvent_bind_eq_expectedValue]
  simp only [probEvent_bind_eq_expectedValue, probEvent_pure]
  rw [swap]
  simp only [expectedValue_ite_one]

/-- Sum the fresh-answer charges on a single reference table. Disjointness
of successful visits is unnecessary. The budget may depend on that table. -/
theorem joint (event : Tab D → Prop) (witness : D → Tab D → Prop)
    (bill : Tab D → ℝ≥0∞)
    (cover : ∀ f, event f → ∃ q, witness q f)
    (pay : ∀ f : Tab D, (∑ q : D,
      Pr[fun a => witness q (Function.update f q a) | ($ᵗ BitVec 256 : ProbComp _)]) ≤ bill f) :
    Pr[event | tableDraw D] ≤ expectedValue (tableDraw D) bill := by
  classical
  let cost := fun q f => if witness q f then (1 : ℝ≥0∞) else 0
  have union : Pr[event | tableDraw D] ≤
      expectedValue (tableDraw D) fun f => ∑ q : D, cost q f := by
    rw [← expectedValue_ite_one]
    apply expectedValue_mono_of_support
    intro f _
    split
    · rename_i e
      obtain ⟨q,hq⟩ := cover f e
      exact (show 1 ≤ cost q f from by simp [cost,hq]).trans
        (Finset.single_le_sum (f := fun i => cost i f) (fun _ _ => zero_le) (Finset.mem_univ q))
    · exact zero_le
  apply union.trans
  rw [linear _ _ cost]
  simp only [cost,expectedValue_ite_one]
  let charge := fun (q : D) (f : Tab D) => Pr[fun a => witness q (Function.update f q a) | ($ᵗ BitVec 256 : ProbComp _)]
  refine le_trans (b := expectedValue (tableDraw D) (fun f => ∑ q : D, charge q f)) ?_ ?_
  · rw [linear _ _ charge]
    exact le_of_eq (Finset.sum_congr rfl fun q _ => one D q (witness q))
  exact expectedValue_mono_of_support (fun f _ => pay f)

#print axioms one
#print axioms joint
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.TableCharge
