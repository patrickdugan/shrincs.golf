import WaterTotals

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

def oneCount (c : Channel q) : Heights → ℕ :=
  exact5 (fun v => bothCDF c c v v)

open Classical in
theorem oneCount_eq (c : Channel q) (v : Heights) :
    oneCount c v = (Finset.univ.filter fun z => c.level z = v).card := by
  have he (w : Heights) :
      bothCDF c c w w = (Finset.univ.filter fun z => c.level z ≤ w).card := by
    rw [bothCDF_eq]
    congr 1
    ext z
    simp only [Finset.mem_filter,and_self]
  rw [oneCount,show (fun w => bothCDF c c w w) = _ from funext he,exact_count]

def advance (c : Channel q) (f : ℕ → ℕ) (k : ℕ) :=
  ∑ h : Heights, oneCount c h *
    (if 0 < count5 h then f (k + bin32 (count5 h)) else 0)

theorem advance_eq (c : Channel q) (f : ℕ → ℕ) (k : ℕ) :
    advance c f k = ∑ z : Words q,
      if 0 < count5 (c.level z) then f (k + bin32 (count5 (c.level z))) else 0 := by
  rw [fiber_sum c.level (fun h => if 0 < count5 h then f (k + bin32 (count5 h)) else 0)]
  unfold advance
  exact Finset.sum_congr rfl fun h _ => congrArg (· * _) (oneCount_eq c h)

def chain : (n : ℕ) → (Fin n → Channel q) → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, f => f
  | n+1, c, f => advance (c 0) (chain n (fun i => c i.succ) f)

theorem chain_eq (n : ℕ) (c : Fin n → Channel q) (f : ℕ → ℕ) (k : ℕ) :
    chain n c f k = ∑ z : Fin n → Words q,
      if 0 < ∏ i, count5 ((c i).level (z i))
      then f (k + ∑ i, bin32 (count5 ((c i).level (z i)))) else 0 := by
  induction n generalizing k with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,advance_eq,← (Fin.consEquiv (n:=n) (fun _ => Words q)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : 0 < count5 ((c 0).level z)
    · rw [if_pos hz, ih]
      refine Finset.sum_congr rfl fun zs _ => ?_
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,
        Nat.mul_pos_iff_of_pos_left hz,add_assoc]
    · rw [if_neg hz]
      symm
      apply Finset.sum_eq_zero
      intro zs _
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Nat.eq_zero_of_not_pos hz,
        zero_mul,lt_self_iff_false,if_false]

noncomputable section

def binned (q : ℕ) (f : ℕ → ℕ) :=
  ∑ ps : Fin q → PathID, ∑ x : PathID,
    chain 10 (instrument ps x) (fun k => f (pathFast k)) 0

theorem binned_eq (q : ℕ) (f : ℕ → ℕ) :
    binned q f = ∑ x : PathID, tally q x x (single f) := by
  rw [binned,Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold tally
  refine Finset.sum_congr rfl fun ps _ => ?_
  rw [← joint_sum,chain_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Nat.zero_add]
  rfl

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
