import MeanQuotaMass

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

theorem local_height {i v : ℕ} (hi : i < 47) {a : Family} (ha : a ∈ localCases i v) :
    a.l + a.k ≤ 49 := by
  unfold localCases at ha
  dsimp only at ha
  split at ha
  · rcases Finset.mem_insert.mp ha with rfl|h
    · exact (by decide : 10+8 ≤ 49)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact (by decide : 10+9 ≤ 49)
  · split at ha
    · rw [Finset.mem_singleton.mp ha]
      exact (by decide : 10+9 ≤ 49)
    · rw [Finset.mem_singleton.mp ha]
      simp only [ordinary]
      omega

noncomputable def profile (a : Family) (G : (Fin q → PathID) → ℚ) : ℚ :=
  ∑ m ∈ Finset.Icc a.lo q, sizeMass a q m * conditionalQuota p a m G

theorem profile_le_of_bounds {a : Family} (G : (Fin q → PathID) → ℚ)
    (B : ℕ → ℚ) (hb : ∀ m ∈ Finset.Icc a.lo q, conditionalQuota p a m G ≤ B m) :
    profile p a G ≤ ∑ m ∈ Finset.Icc a.lo q, sizeMass a q m * B m := by
  refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hb m hm) ?_
  unfold sizeMass
  positivity

theorem weighted_le_profile {a : Family} (ha : a.valid)
    (hu : a.l + a.k ≤ 49) (G : (Fin q → PathID) → ℚ) (hn : ∀ ps, 0 ≤ G ps) :
    (∑ m ∈ Finset.Icc a.lo q, (q.choose m : ℚ) * onQuota p a m G) ≤ profile p a G := by
  refine Finset.sum_le_sum fun m hm => weighted_size_le p (Finset.mem_Icc.mp hm).2 ha hu G ?_ le_rfl
  exact div_nonneg (avgPaths_nonneg q (fun ps => by split; exact hn ps; exact le_rfl))
    (avgPaths_nonneg q (fun _ => by split <;> norm_num))

noncomputable def localProfile (q : ℕ) : ℚ :=
  ∑ i ∈ live q, ∑ a ∈ localCases i ((pathOf p x).sibling i),
    profile p a (fun ps : Fin q → PathID => gain p x ps i)

noncomputable def deepProfile (q : ℕ) : ℚ :=
  ∑ a ∈ deepCases 0, profile p a (fun ps : Fin q → PathID =>
    value p x ps (firstLive q) - value p x ps a.l)

theorem quotaSum_le_profile (q : ℕ) :
    quotaSum p x q ≤ localProfile p x q + deepProfile p x q := by
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun a ha => ?_
    have h := (Finset.mem_Ico.mp (live_interval q ▸ hi : i ∈ Finset.Ico (firstLive q) 47)).2
    exact weighted_le_profile p (local_valid _ _ ha) (local_height h ha)
      (fun ps : Fin q → PathID => gain p x ps i) (fun ps => gain_nonneg p x ps i)
  · refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨hk,hv,_,hl,hu⟩ := deep_shape _ ha
    apply weighted_le_profile p (q:=q) hv (by omega)
      (fun ps => value p x ps (firstLive q) - value p x ps a.l)
    intro ps
    have := firstLive_le q
    rw [← telescope p x ps _ _ (by omega)]
    exact Finset.sum_nonneg fun i _ => gain_nonneg p x ps i

noncomputable def profileBound (q : ℕ) : ℚ :=
  seamDirectExact q + ringCombBothDirectExact q +
    avgPaths1 (fun y => localProfile p y q + deepProfile p y q)

theorem rowPrice_le_profileBound (q : ℕ) : rowPrice p q ≤ profileBound p q := by
  refine (rowPrice_le_quotaBound p q).trans ?_
  unfold quotaBound profileBound avgPaths1
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun y _ => quotaSum_le_profile p y q) (by positivity))

theorem table_of_profile
    (h : ∀ q ∈ meanLoads, profileBound origin q ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42) :
    MeanTable :=
  table_of_split fun q hq => (rowPrice_le_profileBound origin q).trans (h q hq)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
