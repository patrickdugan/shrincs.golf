import MeanPartialRank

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

theorem index_bound (i v : ℕ) (hl : 10 ≤ i) (hu : i ≤ 49) :
    avgPaths1 (fun y => if (pathOf p y).index i = v then 1 else 0) ≤ 1/2048 := by
  have h := avgPaths1_index_le p (i-10) v (by omega)
  rw [show 10 + (i-10) = i by omega] at h
  exact h.trans ((marginal_step_rat (Nat.zero_le _) (by omega)).trans_eq marginal_zero)

theorem index_pair (i j v w : ℕ) (hl : 10 ≤ i) (hu : j ≤ 49)
    (hg : i+11 ≤ j) (hw : w < RING_M) :
    avgPaths1 (fun y => if (pathOf p y).index i = v ∧ (pathOf p y).index j = w then 1 else 0)
      ≤ (1/2048 : ℚ) * (1/2048) := by
  have h := avgPaths1_before_index_le (L:=i) (M:=j) p hg (by omega) hu hw
    (fun y => if (pathOf p y).index i = v then 1 else 0)
    (fun y => by split <;> norm_num)
    (fun a b he => by rw [pathOf_index_depends_prefix p _ _ he (lt_add_one i)])
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (index_bound p i v hl
    (by omega)) (by norm_num)))
  apply le_of_eq
  apply congrArg avgPaths1
  funext y
  split_ifs <;> tauto

def distant (a : Family) (i : ℕ) : Prop := i+11 ≤ a.l ∨ a.l+20 ≤ i

theorem double_payment (i j v w : ℕ) (hi : 10 ≤ i ∧ i ≤ 49) (hj : 10 ≤ j ∧ j ≤ 49)
    (hg : i+11 ≤ j ∨ j+11 ≤ i) (hv : v < RING_M) (hw : w < RING_M) :
    avgPaths1 (fun y => if (pathOf p y).index i = v ∧ (pathOf p y).index j = w then 1 else 0)
      ≤ (1/2048 : ℚ) * (1/2048) := by
  rcases hg with h|h
  · exact index_pair p i j v w hi.1 hj.2 h hw
  simp_rw [and_comm (a:=(pathOf p _).index i = v)]
  exact index_pair p j i w v hj.1 hi.2 h hv

theorem product_mass (P : Fin q → PathID → Prop) [∀ j, DecidablePred (P j)] :
    avgPaths q (fun ps => if ∀ d, P d (ps d) then 1 else 0) =
      ∏ d, avgPaths1 (fun y => if P d y then 1 else 0) := by
  have ha : Fintype.piFinset (allowed P) = Finset.univ.filter (fun ps => ∀ d, P d (ps d)) := by
    ext ps
    simp [Fintype.mem_piFinset,allowed]
  unfold avgPaths avgPaths1
  simp_rw [Finset.sum_boole]
  rw [← ha,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Fintype.card_piFinset,Nat.cast_prod]
  apply congrArg (· / ((2^50:ℚ)^q))
  refine Finset.prod_congr rfl fun d _ => ?_
  have hd : allowed P d = Finset.univ.filter (P d) := by ext y; simp [allowed]
  rw [hd]

theorem six_mass (L V : Fin q → ℕ) (hl : ∀ d, 10 ≤ L d ∧ L d ≤ 49)
    (hv : ∀ d, V d < RING_M) (i v : ℕ) (hi : 10 ≤ i ∧ i ≤ 49)
    (hu : v < RING_M) (hg : ∀ d, i+11 ≤ L d ∨ L d+11 ≤ i)
    (T : Finset (Fin q)) :
    avgPaths q (fun ps => if ∀ d, (pathOf p (ps d)).index (L d) = V d ∧
      (d ∈ T → (pathOf p (ps d)).index i = v) then 1 else 0) ≤
        (1/2048 : ℚ)^q * (1/2048)^T.card := by
  let P (d : Fin q) (y : PathID) := (pathOf p y).index (L d) = V d ∧
    (d ∈ T → (pathOf p y).index i = v)
  refine (product_mass P).trans_le ?_
  have he (d : Fin q) : avgPaths1 (fun y => if P d y then 1 else 0) ≤
      (1/2048 : ℚ) * (if d ∈ T then 1/2048 else 1) := by
    by_cases hd : d ∈ T
    · simpa [P,hd] using double_payment p (L d) i (V d) v (hl d) hi (Or.symm (hg d)) (hv d) hu
    · simpa [P,hd] using index_bound p (L d) (V d) (hl d).1 (hl d).2
  have hn (d : Fin q) : 0 ≤ avgPaths1 (fun y => if P d y then 1 else 0) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  refine le_trans (Finset.prod_le_prod (s:=Finset.univ) (fun d _ => hn d) (fun d _ => he d)) ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
