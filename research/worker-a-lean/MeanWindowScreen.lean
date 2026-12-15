import MeanWindowSize

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open MeanChain MeanDP MeanSingle GateC.Renewal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
variable {q : ℕ} (p : Pos) (x : PathID)


open Classical

noncomputable def windowTest (ps : Fin 11 → PathID) (is : List ℕ) (y : PathID) : ℚ :=
  if ∀ i ∈ is, (pathOf p y).index i ∈ Spread.sites (pathSet p ps) i then 1 else 0

theorem windowTest_nonneg (ps : Fin 11 → PathID) (is : List ℕ) (y : PathID) :
    0 ≤ windowTest p ps is y := by unfold windowTest; split <;> norm_num

theorem windowTest_cons (ps : Fin 11 → PathID) (i : ℕ) (is : List ℕ) (y : PathID) :
    windowTest p ps (i::is) y =
       ∑ v ∈ Spread.sites (pathSet p ps) i, if (pathOf p y).index i = v then windowTest p ps is y else 0 := by
  by_cases h : (pathOf p y).index i ∈ Spread.sites (pathSet p ps) i
  · rw [Finset.sum_eq_single_of_mem _ h (fun b _ hb => if_neg (Ne.symm hb))]
    simp [windowTest,h]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun he : (pathOf p y).index i = b => h (he.symm ▸ hb)))]
    simp [windowTest,h]

theorem windowTest_prefix (ps : Fin 11 → PathID) (is : List ℕ) (L : ℕ) (hL : L ≤ 50)
    (hh : ∀ i ∈ is, i < L) (a b : PathID)
    (he : (splitPath L hL a).1 = (splitPath L hL b).1) :
    windowTest p ps is a = windowTest p ps is b := by
  unfold windowTest
  exact if_congr (forall_congr' fun i => forall_congr' fun h =>
    by rw [pathOf_index_depends_prefix p L hL he (hh i h)]) rfl rfl

theorem windowTest_step (ps : Fin 11 → PathID) (i : ℕ) (is : List ℕ)
    (hi : i ∈ [49,38,27,16]) (hl : 11 ≤ i) (hu : i ≤ 49) (hh : ∀ j ∈ is, j + 11 ≤ i) :
    avgPaths1 (windowTest p ps (i::is)) ≤
      (windowSize i : ℚ) * (1/2048) * avgPaths1 (windowTest p ps is) := by
  let W (v : ℕ) (y : PathID) : ℚ :=
    if (pathOf p y).index i = v then windowTest p ps is y else 0
  have hb (v : ℕ) (hv : v ∈ Spread.sites (pathSet p ps) i) :
      avgPaths1 (W v) ≤ 1/2048 * avgPaths1 (windowTest p ps is) :=
    avgPaths1_before_index_le (L:=i-11) (M:=i) p (by omega) (by omega) hu
      (known_lt (Spread.mem_sites.mp hv)) _ (windowTest_nonneg p ps is)
      (windowTest_prefix p ps is _ _ fun j hj => by have := hh j hj; omega)
  have he : avgPaths1 (windowTest p ps (i::is)) =
      ∑ v ∈ Spread.sites (pathSet p ps) i, avgPaths1 (W v) := by
    unfold avgPaths1
    simp_rw [windowTest_cons]
    rw [Finset.sum_comm,Finset.sum_div]
  rw [he]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  have hn : 0 ≤ avgPaths1 (windowTest p ps is) :=
    div_nonneg (Finset.sum_nonneg fun y _ => windowTest_nonneg p ps is y) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast window_size p ps i hi)
    (mul_nonneg (by norm_num) hn)

def windowTestCost : List ℕ → ℚ
  | [] => 1
  | i::is => (windowSize i : ℚ) * (1/2048) * windowTestCost is

theorem windowTest_many (ps : Fin 11 → PathID) (is : List ℕ)
    (hs : ∀ i ∈ is, i ∈ [49,38,27,16])
    (hr : ∀ i ∈ is, 11 ≤ i ∧ i ≤ 49) (hh : is.Pairwise (fun i j => j + 11 ≤ i)) :
    avgPaths1 (windowTest p ps is) ≤ windowTestCost is := by
  induction is with
  | nil =>
    rw [windowTestCost]
    norm_num [avgPaths1,windowTest,PathID]
  | cons i is ih =>
    obtain ⟨hl,hu⟩ := hr i List.mem_cons_self
    obtain ⟨hg,hp⟩ := List.pairwise_cons.mp hh
    rw [windowTestCost]
    exact (windowTest_step p ps i is (hs i List.mem_cons_self) hl hu hg).trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj => hs j (List.mem_cons_of_mem i hj)) (fun j hj => hr j (List.mem_cons_of_mem i hj)) hp) (by positivity))

theorem value_le_windowTest (ps : Fin 11 → PathID) (k : ℕ) (hk : k ≤ 11)
    (is : List ℕ) (hr : ∀ i ∈ is, 11 ≤ i ∧ i ≤ 49) :
    value p x ps k ≤ windowTest p ps is x := by
  by_cases h : value p x ps k = 0
  · rw [h]; exact windowTest_nonneg ..
  have hv (i : ℕ) (hi : i ∈ is) : (pathOf p x).index i ∈ Spread.sites (pathSet p ps) i := by
    obtain ⟨hl,hu⟩ := hr i hi
    exact Spread.mem_sites.mpr (nonzero_known p x ps h i hu (by omega))
  rw [windowTest,if_pos hv]
  exact Finset.prod_le_one (fun b _ => pay_nonneg p x ps k b) (fun b _ => pay_le_one p x ps k b)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
