import ShrincsGolfCandidate.Match.Tapered.CodeWMeanBridge

/-! Exact obstruction to using rowMean_of_bounds at 1ac9424b.
Only the numerical premises are ruled out. This does not refute RowMean. -/
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanBridgeBudget

open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanSingleDom MeanRingComb MeanPrefixComb MeanBridge
open GateC.Renewal (activeCaps)
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

def budget (q : ℕ) : ℚ := (activeCaps.getD (q - 1) 0 : ℚ) / 10 ^ 42

private theorem prices (q : ℕ) (h : q ∈ meanLoads) :
    1 ≤ q ∧ q ≤ 80 ∧ budget q < regularCascadePrice q 0 ∧
    (11 ≤ q → budget q < deepTightBound q) := by
  have check : ∀ i : Fin 30, let n := meanLoads.getD i.val 0
      1 ≤ n ∧ n ≤ 80 ∧ budget n < regularCascadePrice n 0 ∧
      (11 ≤ n → budget n < deepTightBound n) := by decide +kernel
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
  have hlen : meanLoads.length = 30 := by decide +kernel
  have hi' : i.val < 30 := hlen ▸ i.isLt
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
    ← List.get_eq_getElem, hi] using check ⟨i.val,hi'⟩

theorem deep_exceeds (q : ℕ) (h : q ∈ meanLoads) (h11 : 11 ≤ q) :
    budget q < deepTightBound q := (prices q h).2.2.2 h11

theorem ring_exceeds (q : ℕ) (h : q ∈ meanLoads) :
    budget q < ringCombExact q := by
  let pid : PathID := ⟨0, Nat.two_pow_pos 50⟩
  have hbd : 0 ≤ ringCombBothDirectExact q := by
    refine le_trans ?_ (avgPaths_ringBDOnly_excess_le origin pid)
    refine avgPaths_nonneg _ fun ps => sub_nonneg.mpr ?_
    exact Finset.prod_le_prod (fun b _ => blockPayoffDirect_nonneg origin pid ps b)
      (fun b _ => blockPayoffDirect_le_bdOnly origin pid ps b)
  have h10 : 0 ≤ ringCombL10AndBDExact q := by
    refine le_trans ?_ (avgPaths_l10_bd_and_ringBD_le origin pid)
    refine avgPaths_nonneg _ fun ps => ?_
    split_ifs <;> [exact prod_blockPayoff_nonneg origin pid ps; exact le_rfl]
  have htail : 0 ≤ ringCombCascadeExact q :=
    Finset.sum_nonneg fun _ _ => regularCascadePrice_nn _ _
  have hn : regularCascadePrice q 0 ≤ ringCombNonBD10PrefExact q := by
    have hquad := regularQuadPrice_nn q 0
    have hd := desc10TailPrice_nonneg q
    have hp := regularPairPrice_nn q 0
    unfold ringCombNonBD10PrefExact
    exact le_trans (le_add_of_nonneg_right hp) (le_add_of_nonneg_right (by positivity))
  unfold ringCombExact
  exact lt_of_lt_of_le (prices q h).2.2.1
    (hn.trans ((le_add_of_nonneg_left (add_nonneg hbd h10)).trans
      (le_add_of_nonneg_right htail)))

theorem bridge_infeasible (q : ℕ) (h : q ∈ meanLoads)
    {B_dir B_pref B_ring B_deep : ℚ}
    (hdir : seamDirectExact q ≤ B_dir)
    (hpref : prefixCombWeightedBound q ≤ B_pref)
    (hring : ringCombExact q ≤ B_ring)
    (hdeep : deepTightBound q ≤ B_deep)
    (htot : B_dir + B_pref + B_ring + B_deep ≤ budget q) : False := by
  let pid : PathID := ⟨0, Nat.two_pow_pos 50⟩
  obtain ⟨hq,hQ,_⟩ := prices q h
  have hd : 0 ≤ B_dir := by
    refine le_trans ?_ ((direct_avgPaths_le_seam origin pid q).trans hdir)
    exact avgPaths_nonneg _ fun ps =>
      Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg origin pid ps b
  have hp : 0 ≤ B_pref := by
    refine le_trans ?_ ((avgPaths_hasPrefixComb_weighted_le origin pid hq hQ).trans hpref)
    refine avgPaths_nonneg _ fun ps => ?_
    split_ifs <;> [exact prod_blockPayoff_nonneg origin pid ps; exact le_rfl]
  have he : 0 ≤ B_deep :=
    le_trans (mul_nonneg (by decide +kernel : (0 : ℚ) ≤ 66090) (desc11TailPrice_nonneg q)) hdeep
  have hi := (ring_exceeds q h).trans_le hring
  exact hi.not_ge (((le_add_of_nonneg_left (add_nonneg hd hp)).trans
    (le_add_of_nonneg_right he)).trans htot)

theorem eleven : budget 11 = 73377005 / 10^42 ∧
    regularCascadePrice 11 0 = 6930 / 17179869184 ∧
    10^27 * budget 11 < regularCascadePrice 11 0 := by decide +kernel

#print axioms eleven
#print axioms deep_exceeds
#print axioms ring_exceeds
#print axioms bridge_infeasible
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanBridgeBudget
