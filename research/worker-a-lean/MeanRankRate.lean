import MeanWordSplit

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

/-- Retain exactly the unmasked coordinates paid by a nonempty subset
of the proposed pair. Other sites get free coverage in this relaxation. -/
def pairMask (M : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) (a b : Fin q)
    (u : Fin 5) : Bool :=
  M u || !decide ((D u).Nonempty ∧ D u ⊆ {a,b})

theorem pair_active {M : Fin 5 → Bool} {D : Fin 5 → Finset (Fin q)} {a b : Fin q}
    {u : Fin 5} (h : pairMask M D a b u = false) : D u ⊆ {a,b} ∧ (D u).Nonempty := by
  simp [pairMask] at h
  exact ⟨h.2.2,h.2.1⟩

def pairRate (M : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) (a b : Fin q) : ℚ :=
  let N := pairMask M D a b
  if a = b then (Mean.e1NumVal (Finset.univ.filter fun u => N u = false).card : ℚ) /
      (rankCount : ℚ)^2
  else
    let A := (Finset.univ.filter fun u => N u = false ∧ D u = {a}).card
    let B := (Finset.univ.filter fun u => N u = false ∧ D u = {b}).card
    let C := (Finset.univ.filter fun u => N u = false ∧ D u = {a,b}).card
    (Mean.e2NumVal (min A B) (max A B) C : ℚ) / (rankCount : ℚ)^3

theorem pairRate_eq (M : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) (a b : Fin q) :
    MeanMarginal.covered (pairMask M D a b) D = pairRate M D a b := by
  by_cases he : a = b
  · subst b
    have hD (u : Fin 5) (h : pairMask M D a a u = false) : D u = {a} := by
      obtain ⟨hs,j,hj⟩ := pair_active h
      have hsub : D u ⊆ {a} := by simpa using hs
      have hh := Finset.mem_singleton.mp (hsub hj)
      subst j
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hj)
    rw [pairRate,if_pos rfl]
    exact Mean.cdf5_avgK_eq_E1 q _ _ a hD
  · rw [pairRate,if_neg he]
    exact Mean.cdf5_avgK_eq_E2 q _ _ a b he (fun _ h => pair_active h)

theorem pay_le_pairRate (M : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) (a b : Fin q) :
    MeanMarginal.covered M D ≤ pairRate M D a b := by
  rw [← pairRate_eq]
  exact Mean.cdf5_avgK_mono _ _ _ _ (fun u h => by simp [pairMask,h]) (fun _ _ => le_rfl)

def allRates (M : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) : Finset ℚ :=
  insert 1 (insert ((Mean.fnaExtNat M (fun u => (D u).card) : ℚ) / 10^9)
    (Finset.univ.image fun ab : Fin q × Fin q => pairRate M D ab.1 ab.2))

def rankRate (M : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) : ℚ :=
  (allRates M D).min' (Finset.insert_nonempty ..)

theorem rankRate_le_one (M : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) :
    rankRate M D ≤ 1 := Finset.min'_le _ 1 (Finset.mem_insert_self ..)

theorem rankRate_le_pair (M : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) (a b : Fin q) :
    rankRate M D ≤ pairRate M D a b := by
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩

theorem pay_le_rankRate (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) :
    pay p x ps k b ≤ rankRate (mask p x ps k b) (dOf p x ps b) := by
  apply Finset.le_min'
  intro a h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact pay_le_one p x ps k b
  rcases Finset.mem_insert.mp h with rfl|h
  · exact (Mean.cdf5_avgK_le_Fna q _ _).trans (Mean.Fna_le_fnaExtNat _ _)
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
  exact pay_le_pairRate _ _ i j

theorem rank_oneWord (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) (h : oneWord p x ps k b) :
    rankRate (mask p x ps k b) (dOf p x ps b) = 1/1190 := by
  apply le_antisymm _ ((pay_oneWord p x ps k b h).symm.trans_le (pay_le_rankRate p x ps k b))
  obtain ⟨d,hd⟩ := h
  refine (rankRate_le_pair _ _ d d).trans ?_
  have he : pairMask (mask p x ps k b) (dOf p x ps b) d d = fun _ => false := by
    funext u
    simp [pairMask,(hd u).1,(hd u).2]
  rw [pairRate,if_pos rfl,he]
  norm_num [Mean.e1NumVal,rankCount]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
