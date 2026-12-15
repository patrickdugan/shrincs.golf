import UpperTable

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets
open Contest (asQuery)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section

variable (D : Finset Query)

/-- The test may pick whether to charge this site from its actual
counter trace. Its only other input is the answer under test. -/
structure CounterSite where
  p : Pos
  r : Node × Node
  t : Node × Node
  sib : Node
  s : HTFields
  ctr : Nat
  hc : ctr < CR 0
  q : D
  hq : q.val = asQuery (HT.wordBlock p 0 ctr r)
  test : List Query × Outcome → Answer → Prop

variable {D}

def CounterSite.hit (u : CounterSite D) (f : TableCharge.Tab D) :=
  u.test (history D u.p u.t u.sib f) (f u.q) ∧
    (u.r ≠ u.t ∨ ∃ xs c, HT.decodeWord 0 (f u.q) = some (xs,c) ∧
      HT.joinLeaf u.s 0 c = some u.sib ∧
      (history D u.p u.t u.sib f).2 ≠ some (u.ctr,xs))

def CounterSite.fee (u : CounterSite D) (f : TableCharge.Tab D) :=
  Pr[u.test (history D u.p u.t u.sib f) | ($ᵗ Answer : ProbComp _)]

/-- No independence between the sites or their histories is required.
The sum on the right evaluates all reference counters on one table. -/
theorem counter_list (xs : List (CounterSite D)) :
    Pr[fun f => ∃ u ∈ xs, u.hit f | tableDraw D] ≤
    expectedValue (tableDraw D) (fun f => (xs.map (fun u => u.fee f)).sum) := by
  classical
  induction xs with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false,List.map_nil,List.sum_nil]
    simp
  | cons u xs ih =>
    have h := counter_bill D u.p u.r u.t u.sib u.s u.ctr u.hc u.q u.hq u.test
    change Pr[u.hit | tableDraw D] ≤ expectedValue (tableDraw D) u.fee at h
    simp only [List.map_cons,List.sum_cons]
    rw [expectedValue_add]
    refine le_trans ?_ (add_le_add h ih)
    rw [← expectedValue_ite_one,← expectedValue_ite_one,← expectedValue_ite_one,
      ← expectedValue_add]
    apply expectedValue_mono_of_support
    intro f _
    split
    · rename_i hx
      obtain ⟨v,hv,he⟩ := hx
      rcases List.mem_cons.mp hv with rfl|hv
      · rw [if_pos he]
        exact le_self_add
      · rw [if_pos (show ∃ w ∈ xs, w.hit f from ⟨v,hv,he⟩)]
        exact le_add_self
    · exact zero_le

theorem counter_room (xs : List (CounterSite D)) (reserved : TableCharge.Tab D → ℝ≥0∞)
    (rate : ℝ≥0∞) (rem : ℕ)
    (room : ∀ f, (xs.map (fun u => u.fee f)).sum + reserved f ≤ rate * rem) :
    Pr[fun f => ∃ u ∈ xs, u.hit f | tableDraw D] +
      expectedValue (tableDraw D) reserved ≤ rate * rem := by
  refine (add_le_add (counter_list xs) le_rfl).trans ?_
  rw [← expectedValue_add]
  exact (expectedValue_mono_of_support (mx := tableDraw D) (fun f _ => room f)).trans
    (expectedValue_const (by simp [tableDraw]) _).le

#print axioms counter_list
#print axioms counter_room
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
