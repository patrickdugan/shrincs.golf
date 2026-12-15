import WaterTailBound
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical
noncomputable section
attribute [local irreducible] known Route.blocks Route.ofRank

attribute [local irreducible] counts bump states terminal pathPrice pairPrice

theorem stop_path {ps : Paths q} (h : TailClear ps) : pathPrice q (counts ps) = 0 := by
  rw [pathPrice,terminal_eq path_invariant,pathValue,if_neg (tail_excluded h)]

theorem stop_pair {ps : Paths q} (h : Clear ps) (hq : q ≤ 32) :
    pairPrice q (counts ps) = 0 := by
  rw [pairPrice,terminal_eq pair_invariant,pairValue,if_neg (clear_excluded h hq).2]

theorem stop_count (s : Finset PathID) (k : ℕ) (hk : 2^50-k ≤ s.card)
    (f : PathID → ℕ) (hz : ∀ x ∈ s, f x = 0) :
    (Finset.univ.filter fun x => 0 < f x).card ≤ k := by
  have hs : Finset.univ.filter (fun x => 0 < f x) ⊆ Finset.univ \ s := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hn => ?_⟩
    exact (Finset.mem_filter.mp hx).2.ne' (hz x hn)
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  omega

theorem tail_next {ps : Paths q} (h : TailClear ps) :
    (Finset.univ.filter fun x => 0 < pathPrice (q+1) (bump (counts ps) x)).card ≤
      q * (70 * 2^39) := by
  refine stop_count _ _ (tail_safe_size ps) _ fun x hx => ?_
  rw [← counts_cons]
  exact stop_path (tail_clear_cons ps h hx)

theorem pair_next {ps : Paths q} (h : Clear ps) (hq : q < 32) :
    (Finset.univ.filter fun x => 0 < pairPrice (q+1) (bump (counts ps) x)).card ≤
      q * (195 * 2^39) := by
  refine stop_count _ _ (safe_size ps) _ fun x hx => ?_
  rw [← counts_cons]
  exact stop_pair (clear_cons ps h hx) hq

theorem path_of_majorant {v : Prices} (h : Majorizes v pathPrice)
    (hv : 200000000 * (v 0 0 * pathD) ≤ 199999999 * pathFund) :
    weighted pathDP * pathD ≤ pathRoom * denom routes := by
  have arith (x y b : ℕ) (hp : 200000000*x ≤ b+200000000*y)
      (hy : 200000000*y ≤ 199999999*b) : x ≤ b := by clear h hv; omega
  exact arith _ _ pathFund (path_transfer h) hv

theorem pair_of_majorant {v : Prices} (h : Majorizes v pairPrice)
    (hv : 3000000 * (v 0 0 * (pairD * 10^59)) ≤ 2999993 * pairFund) :
    weighted sharedDP * (pairD * 10^59) ≤ pairRoom * denom (routes^2) := by
  have arith (x y b : ℕ) (hp : 3000000*x ≤ 7*b+3000000*y)
      (hy : 3000000*y ≤ 2999993*b) : x ≤ b := by clear h hv; omega
  exact arith _ _ pairFund (pair_transfer h) hv

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
