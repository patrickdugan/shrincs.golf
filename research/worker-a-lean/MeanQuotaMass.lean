import MeanQuota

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

theorem avgPaths_one (n : ℕ) : avgPaths n (fun _ => 1) = 1 := by
  simp [avgPaths,PathID]
  norm_num

theorem avgPaths_first {m : ℕ} (h : m ≤ q) (F : (Fin m → PathID) → ℚ) :
    avgPaths q (fun ps => F (firstPaths m ps)) = avgPaths m F := by
  let e := Fin.castLEEmb h
  have he (a : Fin m → PathID) (ys : Fin (q-m) → PathID) :
      firstPaths m ((splitByEmb e).symm (a,ys)) = a := by
    rw [firstPaths_eq h]
    exact congrArg Prod.fst ((splitByEmb e).apply_symm_apply (a,ys))
  have hpow : (2^50 : ℚ)^q = (2^50 : ℚ)^m * (2^50 : ℚ)^(q-m) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  unfold avgPaths
  rw [← Equiv.sum_comp (splitByEmb e).symm (fun ps => F (firstPaths m ps)),
      Fintype.sum_prod_type,hpow]
  simp_rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  simp only [PathID,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem occurs_envelope {a : Family} (ha : a.valid) (hu : a.l + a.k ≤ 49)
    {c : Cert} (hc : c ∈ (quota a q).certs q) :
    avgPaths q (fun ps => if occurs (pathSet p ps) a.l a.v c then 1 else 0) ≤
      (q.factorial : ℚ) * (1/2048)^q := by
  obtain ⟨ht,⟨hl,_⟩,hq⟩ := Finset.mem_filter.mp hc
  have he : c.length = q := le_antisymm hq hl
  have ha1 := ha.1
  have hb := avgPaths_occurs_weighted_le (q:=q) (k:=a.k) (t:=a.l-10)
    (v:=a.v) (xs:=a.xs) p (by omega) ha.2.1 ha.2.2 (List.mem_toFinset.mp ht)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl)
  rw [show 10 + (a.l-10) = a.l by omega,he,Nat.descFactorial_self,
    avgPaths_one,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (marginal_nn _)
      ((marginal_step_rat (Nat.zero_le _) (by omega)).trans_eq marginal_zero) q)
    (Nat.cast_nonneg _))

def sizeMass (a : Family) (q m : ℕ) : ℚ :=
  (((quota a m).certs m).card : ℚ) * (q.descFactorial m : ℚ) * (1/2048)^m

theorem hasCert_mass {m : ℕ} (h : m ≤ q) {a : Family} (ha : a.valid) (hu : a.l + a.k ≤ 49) :
    (q.choose m : ℚ) * avgPaths q (fun ps =>
      if hasCert p (firstPaths m ps) (quota a m) then 1 else 0) ≤ sizeMass a q m := by
  rw [avgPaths_first h (fun ys => if hasCert p ys (quota a m) then 1 else 0)]
  simp_rw [← sum_occurs p (a:=quota a m) (q:=m) ha le_rfl, avgPaths_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ hc =>
    occurs_envelope p ha hu hc) (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,sizeMass,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  ring

noncomputable def onQuota (a : Family) (m : ℕ) (G : (Fin q → PathID) → ℚ) : ℚ :=
  avgPaths q (fun ps => if hasCert p (firstPaths m ps) (quota a m) then G ps else 0)

noncomputable def conditionalQuota (a : Family) (m : ℕ) (G : (Fin q → PathID) → ℚ) : ℚ :=
  onQuota p a m G / onQuota p a m (q:=q) (fun _ => 1)

theorem onQuota_eq (a : Family) (m : ℕ) (G : (Fin q → PathID) → ℚ) :
    onQuota p a m G = onQuota p a m (q:=q) (fun _ => 1) * conditionalQuota p a m G := by
  unfold conditionalQuota
  by_cases hz : onQuota p a m (q:=q) (fun _ => 1) = 0
  · rw [hz,zero_mul]
    unfold onQuota avgPaths at *
    have hn : (2^50 : ℚ)^q ≠ 0 := by positivity
    have hs := (div_eq_zero_iff.mp hz).resolve_right hn
    have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by
      split <;> norm_num)).mp hs
    refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun ps hps => ?_))
    have he := hu ps hps
    split
    · rename_i h
      simp [h] at he
    · rfl
  exact (mul_div_cancel₀ _ hz).symm

theorem weighted_size_le {m : ℕ} (h : m ≤ q) {a : Family} (ha : a.valid)
    (hu : a.l + a.k ≤ 49) (G : (Fin q → PathID) → ℚ) {B : ℚ} (hb : 0 ≤ B)
    (hw : conditionalQuota p a m G ≤ B) :
    (q.choose m : ℚ) * onQuota p a m G ≤ sizeMass a q m * B := by
  have hn : 0 ≤ onQuota p a m (q:=q) (fun _ => 1) :=
    avgPaths_nonneg q (fun _ => by split <;> norm_num)
  rw [onQuota_eq p a m G,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg _) hn)).trans
    (mul_le_mul_of_nonneg_right (hasCert_mass p h ha hu) hb)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
