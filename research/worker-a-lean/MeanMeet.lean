import MeanDistantMass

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

noncomputable def eventMass (E : (Fin q → PathID) → Prop) : ℚ :=
  avgPaths q (fun ps => if E ps then 1 else 0)

theorem event_mono {E F : (Fin q → PathID) → Prop} (h : ∀ ps, E ps → F ps) :
    eventMass E ≤ eventMass F := by
  unfold eventMass avgPaths
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun ps _ => ?_
  by_cases he : E ps
  · rw [if_pos he,if_pos (h ps he)]
  · rw [if_neg he]
    split <;> norm_num

theorem event_cover {ι : Type} (s : Finset ι) (E : (Fin q → PathID) → Prop)
    (F : ι → (Fin q → PathID) → Prop)
    (h : ∀ ps, E ps → ∃ z ∈ s, F z ps)
    (B : ℚ) (hb : ∀ z ∈ s, eventMass (F z) ≤ B) :
    eventMass E ≤ (s.card : ℚ) * B := by
  have hs : eventMass E ≤ ∑ z ∈ s, eventMass (F z) := by
    unfold eventMass
    rw [← avgPaths_sum]
    unfold avgPaths
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.sum_le_sum fun ps _ => ?_
    have hn (z : ι) (_ : z ∈ s) : (0:ℚ) ≤ if F z ps then 1 else 0 := by split <;> norm_num
    by_cases he : E ps
    · obtain ⟨z,hz,hf⟩ := h ps he
      rw [if_pos he]
      have ht := Finset.single_le_sum hn hz
      rw [if_pos hf] at ht
      exact ht
    · rw [if_neg he]
      exact Finset.sum_nonneg hn
  refine hs.trans ((Finset.sum_le_sum hb).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

def meetAt (i v : ℕ) (T : Finset (Fin q)) (ps : Fin q → PathID) : Prop :=
  ∀ d ∈ T, (pathOf p (ps d)).index i = v

def paidMeet (a : Family) (c : Cert) (i v : ℕ) (T : Finset (Fin q))
    (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID) :=
  (∀ j, demand p a.l a.v c j (ps (f j))) ∧ meetAt p i v T ps

theorem paidMeet_bound {a : Family} (ha : a ∈ deepCases 0) {c : Cert}
    (hc : c ∈ (quota a 11).certs 11) {i v : ℕ} (hi : 10 ≤ i ∧ i ≤ 49)
    (hu : v < RING_M) (hg : distant a i) (T : Finset (Fin 11))
    (f : Fin c.length ↪ Fin 11) :
    eventMass (paidMeet p a c i v T f) ≤ (1/2048 : ℚ)^11 * (1/2048)^T.card := by
  obtain ⟨ht,⟨hl,_⟩,hh⟩ := Finset.mem_filter.mp hc
  have he : c.length = 11 := le_antisymm hh hl
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,by rw [Fintype.card_fin,Fintype.card_fin,he]⟩
  let e := Equiv.ofBijective f hb
  let u (d : Fin 11) := c.get (e.symm d)
  let L (d : Fin 11) := a.l + (u d).1
  let V (d : Fin 11) := slot (L d) a.v (u d).2
  obtain ⟨hk,_,_,hlo,hhi⟩ := deep_shape _ ha
  have hL (d : Fin 11) : a.l ≤ L d ∧ L d < a.l+10 := by
    have ht' : c ∈ trees a.k 0 a.xs := List.mem_toFinset.mp ht
    have h := ((label_bounds_gen a.k 0 a.xs.length _ (by simp) _ ht').2 (u d)
      (c.get_mem (e.symm d))).2.1
    unfold L
    omega
  have h₁ (d : Fin 11) : 10 ≤ L d ∧ L d ≤ 49 := by have := hL d; omega
  have h₂ (d : Fin 11) : V d < RING_M := prev_lt ..
  have h₃ (d : Fin 11) : i+11 ≤ L d ∨ L d+11 ≤ i := by
    have := hL d
    unfold distant at hg
    omega
  have h := six_mass p L V h₁ h₂ i v hi hu h₃ T
  apply le_trans _ h
  unfold eventMass avgPaths
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun ps _ => ?_
  split
  · rename_i hp
    apply le_of_eq
    symm
    apply if_pos
    intro d
    have hd := hp.1 (e.symm d)
    rw [show f (e.symm d) = d from e.apply_symm_apply d] at hd
    exact ⟨hd,hp.2 d⟩
  · split <;> norm_num

theorem occurs_meet_bound {a : Family} (ha : a ∈ deepCases 0) {c : Cert}
    (hc : c ∈ (quota a 11).certs 11) {i v : ℕ} (hi : 10 ≤ i ∧ i ≤ 49)
    (hu : v < RING_M) (hg : distant a i) (T : Finset (Fin 11)) :
    eventMass (fun ps => occurs (pathSet p ps) a.l a.v c ∧ meetAt p i v T ps)
      ≤ (Nat.factorial 11 : ℚ) * ((1/2048 : ℚ)^11 * (1/2048)^T.card) := by
  obtain ⟨ht,⟨hl,_⟩,hh⟩ := Finset.mem_filter.mp hc
  have he : c.length = 11 := le_antisymm hh hl
  refine le_trans (event_cover Finset.univ _ (paidMeet p a c i v T) ?_ _
    (fun f _ => paidMeet_bound p ha hc hi hu hg T f)) ?_
  · intro ps hp
    have hv := (deep_shape _ ha).2.1
    obtain ⟨f,hf⟩ := exists_payers p ps hv.1 hv.2.1 hv.2.2 (List.mem_toFinset.mp ht) hp.1
    exact ⟨f,Finset.mem_univ _,hf,hp.2⟩
  · rw [Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,he,
      Nat.descFactorial_self]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
