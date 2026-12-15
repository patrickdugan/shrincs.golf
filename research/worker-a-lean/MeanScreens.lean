import MeanKnownIndices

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

def screen (ps : Fin q → PathID) (is : List ℕ) (y : PathID) : ℚ :=
  if ∀ i ∈ is, (pathOf p y).index i ∈ candidates p ps i then 1 else 0

theorem screen_nonneg (ps : Fin q → PathID) (is : List ℕ) (y : PathID) :
    0 ≤ screen p ps is y := by unfold screen; split <;> norm_num

theorem screen_cons (ps : Fin q → PathID) (i : ℕ) (is : List ℕ) (y : PathID) :
    screen p ps (i::is) y =
       ∑ v ∈ candidates p ps i, if (pathOf p y).index i = v then screen p ps is y else 0 := by
  by_cases h : (pathOf p y).index i ∈ candidates p ps i
  · rw [Finset.sum_eq_single_of_mem _ h (fun b _ hb => if_neg (Ne.symm hb))]
    simp [screen,h]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun he : (pathOf p y).index i = b => h (he.symm ▸ hb)))]
    simp [screen,h]

theorem screen_prefix (ps : Fin q → PathID) (is : List ℕ) (L : ℕ) (hL : L ≤ 50)
    (hh : ∀ i ∈ is, i < L) (a b : PathID)
    (he : (splitPath L hL a).1 = (splitPath L hL b).1) :
    screen p ps is a = screen p ps is b := by
  unfold screen
  exact if_congr (forall_congr' fun i => forall_congr' fun h =>
    by rw [pathOf_index_depends_prefix p L hL he (hh i h)]) rfl rfl

theorem screen_step (ps : Fin q → PathID) (i : ℕ) (is : List ℕ)
    (hl : 11 ≤ i) (hu : i ≤ 49) (hh : ∀ j ∈ is, j + 11 ≤ i) :
    avgPaths1 (screen p ps (i::is)) ≤
      ((q*(50-i) : ℕ) : ℚ) * (1/2048) * avgPaths1 (screen p ps is) := by
  let W (v : ℕ) (y : PathID) : ℚ :=
    if (pathOf p y).index i = v then screen p ps is y else 0
  have hb (v : ℕ) (hv : v ∈ candidates p ps i) :
      avgPaths1 (W v) ≤ 1/2048 * avgPaths1 (screen p ps is) :=
    avgPaths1_before_index_le (L:=i-11) (M:=i) p (by omega) (by omega) hu
      (candidate_lt p ps i hv) _ (screen_nonneg p ps is)
      (screen_prefix p ps is _ _ fun j hj => by have := hh j hj; omega)
  have he : avgPaths1 (screen p ps (i::is)) =
      ∑ v ∈ candidates p ps i, avgPaths1 (W v) := by
    unfold avgPaths1
    simp_rw [screen_cons]
    rw [Finset.sum_comm,Finset.sum_div]
  rw [he]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  have hn : 0 ≤ avgPaths1 (screen p ps is) :=
    div_nonneg (Finset.sum_nonneg fun y _ => screen_nonneg p ps is y) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast candidate_count p ps i hu)
    (mul_nonneg (by norm_num) hn)

def screenCost (q : ℕ) : List ℕ → ℚ
  | [] => 1
  | i::is => ((q*(50-i) : ℕ) : ℚ) * (1/2048) * screenCost q is

theorem screen_many (ps : Fin q → PathID) (is : List ℕ)
    (hr : ∀ i ∈ is, 11 ≤ i ∧ i ≤ 49) (hh : is.Pairwise (fun i j => j + 11 ≤ i)) :
    avgPaths1 (screen p ps is) ≤ screenCost q is := by
  induction is with
  | nil =>
    rw [screenCost]
    norm_num [avgPaths1,screen,PathID]
  | cons i is ih =>
    obtain ⟨hl,hu⟩ := hr i List.mem_cons_self
    obtain ⟨hg,hp⟩ := List.pairwise_cons.mp hh
    rw [screenCost]
    exact (screen_step p ps i is hl hu hg).trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj => hr j (List.mem_cons_of_mem i hj)) hp) (by positivity))

theorem value_le_screen (ps : Fin q → PathID) (k : ℕ) (hk : k ≤ 11)
    (is : List ℕ) (hr : ∀ i ∈ is, 11 ≤ i ∧ i ≤ 49) :
    value p x ps k ≤ screen p ps is x := by
  by_cases h : value p x ps k = 0
  · rw [h]; exact screen_nonneg ..
  have hv (i : ℕ) (hi : i ∈ is) : (pathOf p x).index i ∈ candidates p ps i := by
    obtain ⟨hl,hu⟩ := hr i hi
    exact known_mem_candidates p ps hu (by omega) (nonzero_known p x ps h i hu (by omega))
  rw [screen,if_pos hv]
  exact Finset.prod_le_one (fun b _ => pay_nonneg p x ps k b) (fun b _ => pay_le_one p x ps k b)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
