import MeanSaturated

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

theorem local_depth (i v : ℕ) {a : Family} (ha : a ∈ localCases i v) : a.k ≤ 9 := by
  unfold localCases at ha
  dsimp only at ha
  split at ha
  · rcases Finset.mem_insert.mp ha with rfl|h
    · exact (by decide : 8 ≤ 9)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact le_rfl
  · split at ha
    · rw [Finset.mem_singleton.mp ha]; exact le_rfl
    · rw [Finset.mem_singleton.mp ha]; exact min_le_right _ _

theorem deep_shape (t : ℕ) {a : Family} (ha : a ∈ deepCases t) :
    a.k = 10 ∧ a.valid ∧ a.lo = 11 ∧ 10 ≤ a.l ∧ a.l ≤ 39 := by
  obtain ⟨⟨u,y⟩,_,rfl⟩ := Finset.mem_image.mp ha
  simp only [Family.valid,List.length_cons,List.length_nil]
  norm_num
  omega

theorem deep_filter (i : ℕ) :
    deepCases (i-9) = (deepCases 0).filter (fun a => i < a.l) := by
  ext a
  rw [Finset.mem_filter]
  constructor
  · rintro h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    have := (Finset.mem_filter.mp hr).2
    refine ⟨Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _⟩,rfl⟩,?_⟩
    dsimp only
    omega
  · rintro ⟨h,hi⟩
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    dsimp only at hi
    omega

noncomputable def localSum (q i : ℕ) : ℚ :=
  ∑ a ∈ localCases i ((pathOf p x).sibling i), splitTotal p x q i a

theorem split_deep (q i : ℕ) :
    (∑ a ∈ casesAt i ((pathOf p x).sibling i), splitTotal p x q i a) =
      localSum p x q i +
        ∑ a ∈ deepCases 0, if i < a.l then splitTotal p x q i a else 0 := by
  have hd (v : ℕ) : Disjoint (localCases i v) (deepCases (i-9)) := by
    refine Finset.disjoint_left.mpr fun a h h' => ?_
    have := local_depth i v h
    have := (deep_shape _ h').1
    omega
  rw [casesAt,Finset.sum_union (hd _),deep_filter,Finset.sum_filter]
  rfl

theorem telescope (ps : Fin q → PathID) (m n : ℕ) (hm : m ≤ n) :
    (∑ i ∈ Finset.Ico m n, gain p x ps i) = value p x ps m - value p x ps n := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hm ih => rw [Finset.sum_Ico_succ_top hm,ih,gain]; ring

noncomputable def deepDelta (q m : ℕ) (a : Family) : ℚ :=
  avgPaths q fun ps => if Family.hit (pathSet p ps) a then
      value p x ps m - value p x ps a.l else 0

theorem collapse_levels (q m : ℕ) (hq : q ≤ 11) (hm : m ≤ 10)
    {a : Family} (ha : a ∈ deepCases 0) :
    (∑ i ∈ Finset.Ico m 47, if i < a.l then splitTotal p x q i a else 0) =
      deepDelta p x q m a := by
  obtain ⟨_,hv,hl,hlo,hhi⟩ := deep_shape _ ha
  have he : (Finset.Ico m 47).filter (fun i => i < a.l) = Finset.Ico m a.l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter,he,deepDelta]
  simp_rw [saturated p x hv (show q ≤ a.lo by omega)]
  rw [← avgPaths_sum]
  apply congrArg (avgPaths q)
  funext ps
  by_cases h : Family.hit (pathSet p ps) a
  · simp only [if_pos h]
    exact telescope p x ps m a.l (by omega)
  · simp [h]

noncomputable def reduced (q m : ℕ) : ℚ :=
  (∑ i ∈ Finset.Ico m 47, localSum p x q i) + ∑ a ∈ deepCases 0, deepDelta p x q m a

theorem split_interval (q m : ℕ) (hq : q ≤ 11) (hm : m ≤ 10) :
    (∑ i ∈ Finset.Ico m 47, splitPrice p q i) =
      avgPaths1 (fun y => reduced p y q m) := by
  unfold splitPrice avgPaths1
  rw [← Finset.sum_div,Finset.sum_comm]
  apply congrArg (· / (2^50 : ℚ))
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [split_deep]
  rw [Finset.sum_add_distrib,reduced]
  apply congrArg ((∑ i ∈ Finset.Ico m 47, localSum p y q i) + ·)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a ha => collapse_levels p y q m hq hm ha

theorem price_eleven :
    rowPrice p 11 = seamDirectExact 11 + ringCombBothDirectExact 11 +
      avgPaths1 (fun y => reduced p y 11 6) := by
  rw [rowPrice,live_eleven,split_interval p 11 6 (by decide) (by decide)]

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
