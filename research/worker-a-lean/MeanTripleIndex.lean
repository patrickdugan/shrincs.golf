import MeanCrowdGain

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

def gap11 (i j : ℕ) := i+11 ≤ j ∨ j+11 ≤ i

theorem triple_index (i j k v w z : ℕ) (hl : 10 ≤ i) (hu : k ≤ 49)
    (hij : i+11 ≤ j) (hjk : j+11 ≤ k) (hw : w < RING_M) (hz : z < RING_M) :
    avgPaths1 (fun y => if (pathOf p y).index i = v ∧ (pathOf p y).index j = w ∧
      (pathOf p y).index k = z then 1 else 0) ≤ (1/2048 : ℚ) * (1/2048) * (1/2048) := by
  have h := avgPaths1_before_index_le (L:=j) (M:=k) p hjk (by omega) hu hz
    (fun y => if (pathOf p y).index i = v ∧ (pathOf p y).index j = w then 1 else 0)
    (fun y => by split <;> norm_num)
    (fun a b he => by rw [pathOf_index_depends_prefix p _ _ he (lt_add_one j),
      pathOf_index_depends_prefix p _ _ he (l:=i) (by omega)])
  rw [mul_assoc]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (index_pair p i j v w hl
    (by omega) hij hw) (by norm_num)))
  apply le_of_eq
  apply congrArg avgPaths1
  funext y
  split_ifs <;> tauto

theorem triple_payment (l i j u v w : ℕ) (hl : 10 ≤ l ∧ l ≤ 49)
    (hi : 10 ≤ i) (hj : j ≤ 49) (hg : i+11 ≤ j) (h₁ : gap11 l i)
    (h₂ : gap11 l j) (hu : u < RING_M) (hv : v < RING_M) (hw : w < RING_M) :
    avgPaths1 (fun y => if (pathOf p y).index l = u ∧ (pathOf p y).index i = v ∧
      (pathOf p y).index j = w then 1 else 0) ≤ (1/2048 : ℚ) * (1/2048) * (1/2048) := by
  rcases h₁ with h|h
  · exact triple_index p l i j u v w hl.1 hj h hg hv hw
  rcases h₂ with he|he
  · refine le_trans (le_of_eq ?_) (triple_index p i l j v u w hi hj h he hu hw)
    apply congrArg avgPaths1
    funext y
    split_ifs <;> tauto
  · refine le_trans (le_of_eq ?_) (triple_index p i j l v w u hi hl.2 hg he hw hu)
    apply congrArg avgPaths1
    funext y
    split_ifs <;> tauto

theorem divided_mass (L V : Fin q → ℕ) (hl : ∀ d, 10 ≤ L d ∧ L d ≤ 49)
    (hv : ∀ d, V d < RING_M) (i j v w : ℕ) (hi : 10 ≤ i) (hj : j ≤ 49)
    (hg : i+11 ≤ j) (hv' : v < RING_M) (hw : w < RING_M)
    (h₁ : ∀ d, gap11 (L d) i) (h₂ : ∀ d, gap11 (L d) j)
    (T U : Finset (Fin q)) :
    avgPaths q (fun ps => if ∀ d, (pathOf p (ps d)).index (L d) = V d ∧
      (d ∈ T → (pathOf p (ps d)).index i = v) ∧
      (d ∈ U → (pathOf p (ps d)).index j = w) then 1 else 0) ≤
        (1/2048 : ℚ)^q * (1/2048)^T.card * (1/2048)^U.card := by
  let P (d : Fin q) (y : PathID) := (pathOf p y).index (L d) = V d ∧
    (d ∈ T → (pathOf p y).index i = v) ∧ (d ∈ U → (pathOf p y).index j = w)
  refine (product_mass P).trans_le ?_
  have he (d : Fin q) : avgPaths1 (fun y => if P d y then 1 else 0) ≤
      (1/2048 : ℚ) * (if d ∈ T then 1/2048 else 1) * (if d ∈ U then 1/2048 else 1) := by
    by_cases ht : d ∈ T <;> by_cases hu : d ∈ U
    · simpa [P,ht,hu] using triple_payment p (L d) i j (V d) v w (hl d) hi hj hg
        (h₁ d) (h₂ d) (hv d) hv' hw
    · simpa [P,ht,hu] using double_payment p (L d) i (V d) v (hl d) ⟨hi,by omega⟩
        (h₁ d) (hv d) hv'
    · simpa [P,ht,hu] using double_payment p (L d) j (V d) w (hl d) ⟨by omega,hj⟩
        (h₂ d) (hv d) hw
    · simpa [P,ht,hu] using index_bound p (L d) (V d) (hl d).1 (hl d).2
  have hn (d : Fin q) : 0 ≤ avgPaths1 (fun y => if P d y then 1 else 0) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  refine le_trans (Finset.prod_le_prod (s:=Finset.univ) (fun d _ => hn d) (fun d _ => he d)) ?_
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,← Finset.prod_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.prod_const,← Finset.prod_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.prod_const]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
