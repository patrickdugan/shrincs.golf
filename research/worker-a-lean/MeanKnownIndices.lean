import MeanLastAverage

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

theorem nonzero_sibling (ps : Fin q → PathID) {k i : ℕ} (hi : i < 49) (hk : k ≤ i)
    (hv : value p x ps k ≠ 0) :
    known (pathSet p ps) (i+1) ((pathOf p x).sibling i) ∨
    cut (pathSet p ps) i ((pathOf p x).sibling i) 0 := by
  by_contra! hn
  let b : Fin 10 := ⟨i/5,by omega⟩
  let u : Fin 5 := ⟨i%5,by omega⟩
  have hbu : 5 * b.val + u.val = i := by dsimp [b,u]; omega
  have hm : mask p x ps k b u = false := by
    rw [mask,hbu,if_neg (not_lt.mpr hk)]
    unfold mcOf
    apply decide_eq_false
    intro h
    exact hn.1 (by simpa only [hbu] using h.2)
  have hd : dOf p x ps b u = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro d h
    have he := (Finset.mem_filter.mp h).2
    rw [hbu,if_neg hi.ne] at he
    exact hn.2 ⟨_,⟨d,rfl⟩,he,Fin.zero_le _⟩
  have hz : pay p x ps k b = 0 :=
    Mean.cdf5_avgK_eq_E0_zero q _ _ ⟨u,hm,hd⟩
  exact hv (Finset.prod_eq_zero (Finset.mem_univ b) hz)

theorem nonzero_known (ps : Fin q → PathID) {k : ℕ} (hv : value p x ps k ≠ 0)
    (i : ℕ) (hi : i ≤ 49) (hk : k ≤ i) :
    known (pathSet p ps) i ((pathOf p x).index i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    by_contra hn
    exact hv (miss_final_zero p x ps k hk fun d h => hn
      (show onPath _ 49 _ from ⟨_,⟨d,rfl⟩,h.symm⟩))
  | of_succ i hi ih =>
    let r := pathOf p x
    refine (known_step hi).mpr (.inr ⟨r.index_lt i,?_⟩)
    intro b
    by_cases hb : b = r.branch i
    · rw [hb]
      exact Or.inl (ih (by omega))
    have he : b = !r.branch i := by cases b <;> cases ht : r.branch i <;> simp [ht] at hb ⊢
    rw [he]
    exact nonzero_sibling p x ps hi hk hv

def candidates (ps : Fin q → PathID) (i : ℕ) : Finset ℕ :=
  (Finset.univ.image fun d => (pathOf p (ps d)).index i) ∪
  ((Finset.Ico i 49 ×ˢ Finset.univ).image fun r =>
    jump r.1 ((pathOf p (ps r.2)).index r.1))

theorem candidate_count (ps : Fin q → PathID) (i : ℕ) (hi : i ≤ 49) :
    (candidates p ps i).card ≤ q*(50-i) := by
  refine (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.card_Ico,
    show 50-i = 49-i + 1 by omega,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ q]
  exact le_of_eq (Nat.add_comm _ _)

theorem candidate_lt (ps : Fin q → PathID) (i : ℕ) {v : ℕ} (h : v ∈ candidates p ps i) :
    v < RING_M := by
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
    exact index_lt ..
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    exact jump_lt ..

theorem extra_witness {S : Set Route} {v i : ℕ} (hi : i ≤ 49) (hl : 10 ≤ i)
    (he : extra S i v) : ∃ j ∈ Finset.Ico i 49, onPath S j (prev j v) := by
  induction hi using Nat.decreasingInduction with
  | self => exact (he.2 he.1).elim
  | of_succ i hi ih =>
    rcases (extra_sources hl hi he).1 with h|h
    · exact ⟨i,Finset.mem_Ico.mpr ⟨le_rfl,hi⟩,h⟩
    obtain ⟨j,hj,hp⟩ := ih (by omega) h
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    exact ⟨j,Finset.mem_Ico.mpr ⟨by omega,h₂⟩,hp⟩

theorem known_mem_candidates (ps : Fin q → PathID) {v i : ℕ} (hi : i ≤ 49)
    (hl : 10 ≤ i) (he : known (pathSet p ps) i v) : v ∈ candidates p ps i := by
  by_cases h : onPath (pathSet p ps) i v
  · obtain ⟨_,⟨d,rfl⟩,hd⟩ := h
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d,Finset.mem_univ _,hd⟩))
  obtain ⟨j,hj,_,⟨d,rfl⟩,hd⟩ := extra_witness hi hl ⟨he,h⟩
  apply Finset.mem_union.mpr
  refine Or.inr (Finset.mem_image.mpr ⟨(j,d),Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,?_⟩)
  exact (congrArg (jump j) hd).trans (jump_prev (known_lt he) j)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
