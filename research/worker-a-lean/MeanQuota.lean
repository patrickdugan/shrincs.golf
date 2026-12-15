import MeanBySize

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


theorem nine_live (q : ℕ) : ∃ i, ¬ blocked q i :=
  ⟨9,fun h => (Nat.lt_irrefl _) h.1⟩

noncomputable def firstLive (q : ℕ) : ℕ := Nat.find (nine_live q)

theorem firstLive_le (q : ℕ) : firstLive q ≤ 9 :=
  Nat.find_min' (nine_live q) (fun h => (Nat.lt_irrefl _) h.1)

theorem blocked_pred {i : ℕ} (h : blocked q (i+1)) : blocked q i := by
  obtain ⟨hi,h⟩ := h
  have he : 39 - (i+2) = (39-(i+1+2))+1 := by omega
  have hh : q ≤ 2^(i+2)*q := Nat.le_mul_of_pos_left _ (by positivity)
  rw [show i+1+2 = (i+2)+1 by omega,pow_succ,mul_right_comm _ 2 q] at h
  refine ⟨by omega,?_⟩
  rw [he,Nat.add_mul,one_mul,show i+1+2 = (i+2)+1 by omega]
  omega

theorem blocked_iff_lt (q i : ℕ) : blocked q i ↔ i < firstLive q := by
  constructor
  · intro h
    by_contra! hle
    have down (j : ℕ) (hj : j ≤ i) : blocked q j := by
      induction hj using Nat.decreasingInduction with
      | self => exact h
      | of_succ _ _ ih => exact blocked_pred ih
    exact Nat.find_spec (nine_live q) (down _ hle)
  · intro h
    exact Classical.byContradiction fun hn => (not_le.mpr h) (Nat.find_min' (nine_live q) hn)

theorem live_interval (q : ℕ) : live q = Finset.Ico (firstLive q) 47 := by
  ext i
  simp only [live,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,blocked_iff_lt,not_lt,and_comm]

theorem local_valid (i v : ℕ) {a : Family} (ha : a ∈ localCases i v) : a.valid := by
  unfold localCases at ha
  dsimp only at ha
  split at ha
  · rcases Finset.mem_insert.mp ha with rfl|h
    · norm_num [quad,Family.valid]
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    norm_num [late,Family.valid]
  · split at ha
    · rw [Finset.mem_singleton.mp ha]
      norm_num [pair,Family.valid]
    · rename_i h₁ h₂
      rw [Finset.mem_singleton.mp ha]
      simp only [ordinary,Family.valid,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
      exact ⟨by omega,by omega,(Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : min (39-(i-9)) 9 - 1 ≤ 9)).trans (by decide : 2^9 ≤ (512:ℕ))⟩

noncomputable def localQuota (q i : ℕ) : ℚ :=
  ∑ a ∈ localCases i ((pathOf p x).sibling i), quotaPrice p x q i a

theorem localSum_le (q i : ℕ) : localSum p x q i ≤ localQuota p x q i :=
  Finset.sum_le_sum fun _ h => split_le_quotaPrice p x q i (local_valid _ _ h)

noncomputable def deepQuota (q : ℕ) (a : Family) : ℚ :=
  ∑ m ∈ Finset.Icc a.lo q, (q.choose m : ℚ) * avgPaths q (fun ps =>
      if hasCert p (firstPaths m ps) (quota a m) then
        value p x ps (firstLive q) - value p x ps a.l else 0)

theorem quota_levels (q : ℕ) {a : Family} (ha : a ∈ deepCases 0) :
    (∑ i ∈ live q, if i < a.l then quotaPrice p x q i a else 0) =
      deepQuota p x q a := by
  obtain ⟨_,_,_,hlo,hhi⟩ := deep_shape _ ha
  have hl := firstLive_le q
  have he : (live q).filter (fun i => i < a.l) = Finset.Ico (firstLive q) a.l := by
    ext i
    simp only [live_interval,Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter,he]
  unfold quotaPrice deepQuota
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.mul_sum,← avgPaths_sum]
  apply congrArg ((q.choose m : ℚ) * ·)
  apply congrArg (avgPaths q)
  funext ps
  by_cases h : hasCert p (firstPaths m ps) (quota a m) = true
  · simp only [if_pos h]
    exact telescope p x ps (firstLive q) a.l (by omega)
  · simp [h]

noncomputable def quotaSum (q : ℕ) : ℚ :=
  (∑ i ∈ live q, localQuota p x q i) + ∑ a ∈ deepCases 0, deepQuota p x q a

theorem sum_le_quota (q : ℕ) :
    (∑ i ∈ live q, ∑ a ∈ casesAt i ((pathOf p x).sibling i), splitTotal p x q i a)
      ≤ quotaSum p x q := by
  simp_rw [split_deep]
  rw [quotaSum,Finset.sum_add_distrib,Finset.sum_comm (s:=live q) (t:=deepCases 0)]
  refine add_le_add (Finset.sum_le_sum fun i _ => localSum_le p x q i) ?_
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← quota_levels p x q ha]
  refine Finset.sum_le_sum (fun i _ => ?_)
  split
  · exact split_le_quotaPrice p x q i (deep_shape _ ha).2.1
  · exact le_rfl

noncomputable def quotaBound (q : ℕ) : ℚ :=
  seamDirectExact q + ringCombBothDirectExact q + avgPaths1 (fun y => quotaSum p y q)

theorem rowPrice_le_quotaBound (q : ℕ) : rowPrice p q ≤ quotaBound p q := by
  unfold rowPrice quotaBound
  refine add_le_add le_rfl ?_
  unfold splitPrice avgPaths1
  rw [← Finset.sum_div,Finset.sum_comm]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ =>
    sum_le_quota p y q) (by positivity)

theorem table_of_quota
    (h : ∀ q ∈ meanLoads, quotaBound origin q ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42) :
    MeanTable :=
  table_of_split fun q hq => (rowPrice_le_quotaBound origin q).trans (h q hq)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
