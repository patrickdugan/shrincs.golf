import MeanBridgeBudget
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanBridgeBudget
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanSingleDom MeanRingComb MeanPrefixComb MeanBridge
set_option Elab.async false
set_option maxHeartbeats 160000
set_option maxRecDepth 10000

/-- Even deleting just one of the two cascade charges leaves the other
above the cap. The deep price creates an independent obstruction. -/
theorem first_price (q : ℕ) :
    regularCascadePrice q 1 ≤ ringCombCascadeExact q := by
  let f : Fin 37 → ℚ := fun t => regularCascadePrice q (t.val + 1)
  have hx : ∀ t ∈ (Finset.univ : Finset (Fin 37)), 0 ≤ f t :=
    fun t _ => regularCascadePrice_nn q (t.val + 1)
  have hl : f 0 = regularCascadePrice q 1 := congrArg (regularCascadePrice q)
    (by decide : (0 : Fin 37).val + 1 = 1)
  rw [← hl]
  exact Finset.single_le_sum (f := f) hx (Finset.mem_univ (0 : Fin 37))

theorem separate_floors (q : ℕ) (h : q ∈ meanLoads) :
    10^15 * budget q < regularCascadePrice q 0 ∧
    10^15 * budget q < ringCombCascadeExact q ∧
    (11 ≤ q → 10^14 * budget q < deepTightBound q) := by
  have check : ∀ i : Fin 30, let n := meanLoads.getD i.val 0
      10^15 * budget n < regularCascadePrice n 0 ∧
      10^15 * budget n < regularCascadePrice n 1 ∧
      (11 ≤ n → 10^14 * budget n < deepTightBound n) := by decide +kernel
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
  have hlen : meanLoads.length = 30 := by decide +kernel
  have hi' : i.val < 30 := hlen ▸ i.isLt
  have hc : 10^15 * budget q < regularCascadePrice q 0 ∧
      10^15 * budget q < regularCascadePrice q 1 ∧
      (11 ≤ q → 10^14 * budget q < deepTightBound q) := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
      ← List.get_eq_getElem, hi] using check ⟨i.val,hi'⟩
  exact ⟨hc.1, lt_of_lt_of_le hc.2.1 (first_price q), hc.2.2⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanBridgeBudget
