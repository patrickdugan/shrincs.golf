import AdaptiveUnion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge UpperTree
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 600000
noncomputable section

/-- The exact query price buys one extra full fee per 28445 units of
budget after paying the isolated-merge slice. -/
theorem extra_room (rate : ℝ≥0∞)
    (hr : rate = ENNReal.ofReal ((2^59+135) / (135*2^179))) (n q : ℕ)
    (hn : 28445 * n ≤ q) :
    rate * n ≤ ENNReal.ofReal ((q : ℝ) / (30000 * 2^127)) := by
  rw [hr,← ENNReal.ofReal_natCast n,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : 28445 * (n : ℝ) ≤ q := by exact_mod_cast hn
  calc
    _ ≤ (28445 / (30000 * (2:ℝ)^127)) * n :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (28445 * n : ℝ) / (30000 * 2^127) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

/-- On the same reference table, remove cells paid by savings before
counting full-price visits. The residual count can use unused external
debits as well as the exact extra-room budget. -/
theorem charge_split {I : Type} [DecidableEq I]
    (s funded : Finset I) (fee : I → ℝ≥0∞) (rate saving : ℝ≥0∞)
    (hr : rate = ENNReal.ofReal ((2^59+135) / (135*2^179))) (free q : ℕ)
    (full : ∀ i ∈ s \ funded, fee i ≤ rate)
    (paid : ∑ i ∈ s ∩ funded, fee i ≤ saving)
    (room : 28445 * ((s \ funded).card - free) ≤ q) :
    ∑ i ∈ s, fee i ≤ rate * free + saving +
      ENNReal.ofReal ((q : ℝ) / (30000 * 2^127)) := by
  have price : ∑ i ∈ s \ funded, fee i ≤ rate * (s \ funded).card := by
    refine (Finset.sum_le_sum full).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have dis : Disjoint (s \ funded) (s ∩ funded) := by
    apply Finset.disjoint_left.mpr
    exact fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).2
  have eq : (s \ funded) ∪ (s ∩ funded) = s := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hsum := Finset.sum_union (f := fee) dis
  rw [eq] at hsum
  rw [hsum,add_right_comm (rate * (free : ℝ≥0∞)) saving]
  refine add_le_add (price.trans ?_) paid
  refine le_trans ?_ (add_le_add le_rfl (extra_room rate hr _ q room))
  rw [← mul_add,← Nat.cast_add]
  apply mul_le_mul_right
  exact_mod_cast (show (s \ funded).card ≤ free + ((s \ funded).card - free) by omega)

#print axioms extra_room
#print axioms charge_split
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
