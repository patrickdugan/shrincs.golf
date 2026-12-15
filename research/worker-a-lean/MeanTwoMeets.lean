import MeanTripleIndex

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

def dates (a : Family) (i j : ℕ) :=
  10 ≤ i ∧ j ≤ 49 ∧ i + 11 ≤ j ∧ distant a i ∧ distant a j

def meetings (i j v w : ℕ) (T U : Finset (Fin q)) (ps : Fin q → PathID) :=
  meetAt p i v T ps ∧ meetAt p j w U ps

def paidBoth (a : Family) (c : Cert) (i j v w : ℕ) (T U : Finset (Fin q))
    (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID) :=
  (∀ j, demand p a.l a.v c j (ps (f j))) ∧ meetings p i j v w T U ps

theorem paidBoth_bound {a : Family} (ha : a ∈ deepCases 0) {c : Cert}
    (hc : c ∈ (quota a 11).certs 11) {i j v w : ℕ}
    (hd : dates a i j) (hu : v < RING_M) (hw : w < RING_M) (T U : Finset (Fin 11))
    (f : Fin c.length ↪ Fin 11) :
    eventMass (paidBoth p a c i j v w T U f) ≤ (1/2048 : ℚ)^11 * (1/2048)^T.card * (1/2048)^U.card := by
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
  obtain ⟨hi,hj,hij,hdi,hdj⟩ := hd
  have h₃ (d : Fin 11) : gap11 (L d) i := by
    have := hL d
    unfold distant at hdi
    unfold gap11
    omega
  have h₄ (d : Fin 11) : gap11 (L d) j := by
    have := hL d
    unfold distant at hdj
    unfold gap11
    omega
  have h := divided_mass p L V h₁ h₂ i j v w hi hj hij hu hw h₃ h₄ T U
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
    exact ⟨hd,hp.2.1 d,hp.2.2 d⟩
  · split <;> norm_num

theorem occurs_both {a : Family} (ha : a ∈ deepCases 0) {c : Cert}
    (hc : c ∈ (quota a 11).certs 11) {i j v w : ℕ}
    (hd : dates a i j) (hu : v < RING_M) (hw : w < RING_M) (T U : Finset (Fin 11)) :
    eventMass (fun ps => occurs (pathSet p ps) a.l a.v c ∧ meetings p i j v w T U ps)
      ≤ (Nat.factorial 11 : ℚ) * ((1/2048 : ℚ)^11 * (1/2048)^T.card * (1/2048)^U.card) := by
  obtain ⟨ht,⟨hl,_⟩,hh⟩ := Finset.mem_filter.mp hc
  have he : c.length = 11 := le_antisymm hh hl
  refine le_trans (event_cover Finset.univ _ (paidBoth p a c i j v w T U) ?_ _
    (fun f _ => paidBoth_bound p ha hc hd hu hw T U f)) ?_
  · intro ps hp
    have hv := (deep_shape _ ha).2.1
    obtain ⟨f,hf⟩ := exists_payers p ps hv.1 hv.2.1 hv.2.2 (List.mem_toFinset.mp ht) hp.1
    exact ⟨f,Finset.mem_univ _,hf,hp.2⟩
  · rw [Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,he,
      Nat.descFactorial_self]

theorem cert_both {a : Family} (ha : a ∈ deepCases 0)
    {i j v w : ℕ}
    (hd : dates a i j) (hu : v < RING_M) (hw : w < RING_M) (T U : Finset (Fin 11)) :
    eventMass (fun ps => hasCert p ps a = true ∧ meetings p i j v w T U ps) ≤
      sizeMass a 11 11 * (1/2048)^T.card * (1/2048)^U.card := by
  obtain ⟨_,hv,hl,_,_⟩ := deep_shape _ ha
  refine le_trans (event_cover ((quota a 11).certs 11) _
    (fun c ps => occurs (pathSet p ps) a.l a.v c ∧ meetings p i j v w T U ps) ?_ _
    (fun _ hc => occurs_both p ha hc hd hu hw T U)) ?_
  · intro ps hs
    obtain ⟨_,c,hc,hlen,ho⟩ := (hasCert_iff p ps hv hl.ge).mp hs.1
    obtain ⟨f,_⟩ := exists_payers p ps hv.1 hv.2.1 hv.2.2 hc ho
    have he : quota a 11 = a := by rw [← hl]; cases a; rfl
    rw [he]
    exact ⟨c,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc,hlen,
      by simpa using Fintype.card_le_of_embedding f⟩,ho,hs.2⟩
  · rw [sizeMass,Nat.descFactorial_self]
    exact le_of_eq (by ac_rfl)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
