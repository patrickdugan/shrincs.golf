import MeanTwoMeets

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

noncomputable def days (a : Family) := ((Finset.Ico 10 50 ×ˢ Finset.Ico 10 50) : Finset (ℕ × ℕ)).filter
  (fun ij => dates a ij.1 ij.2)

theorem days_card {a : Family} (ha : a ∈ deepCases 0) : (days a).card ≤ 100 := by
  let t := if a.l ≤ 20 then 30 else 10
  let s := if 30 ≤ a.l then 20 else 40
  obtain ⟨_,_,_,hl,hu⟩ := deep_shape _ ha
  have h : days a ⊆ Finset.Ico t (t+10) ×ˢ Finset.Ico s (s+10) := by
    rintro ⟨i,j⟩ hij
    have hh := (Finset.mem_filter.mp hij).2
    change dates a i j at hh
    unfold dates distant at hh
    rw [Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico]
    dsimp only
    unfold t s
    split_ifs <;> omega
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product,Nat.card_Ico,Nat.card_Ico,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

abbrev Teams := Finset (Fin 11) × Finset (Fin 11)

def twoTeams (r s : ℕ) : Finset Teams :=
  Finset.univ.powersetCard r ×ˢ Finset.univ.powersetCard s

def eightSet : Finset Teams := (twoTeams 3 5 ∪ twoTeams 4 4) ∪ twoTeams 5 3

theorem eight_sum {tu : Teams} (h : tu ∈ eightSet) : tu.1.card + tu.2.card = 8 := by
  simp only [eightSet,twoTeams,Finset.mem_union,Finset.mem_product,Finset.mem_powersetCard] at h
  omega

theorem eight_card : eightSet.card ≤ 261360 := by
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_right
    (Finset.card_union_le _ _) _).trans ?_)
  simp only [twoTeams,Finset.card_product,Finset.card_powersetCard,Finset.card_univ,
    Fintype.card_fin]
  decide

noncomputable def crowdChoices (a : Family) :=
  days a ×ˢ ((Finset.univ : Finset (Fin RING_M × Fin RING_M)) ×ˢ eightSet)

def doubleCrowd (a : Family) (ps : Fin 11 → PathID) : Prop :=
  ∃ z ∈ crowdChoices a, meetings p z.1.1 z.1.2 z.2.1.1.val z.2.1.2.val z.2.2.1 z.2.2.2 ps

def doubleRate : ℚ := (100 * ((2203 * 2203) * 261360)) * (1/2048)^8

theorem double_mass {a : Family} (ha : a ∈ deepCases 0) :
    eventMass (fun ps => hasCert p ps a = true ∧ doubleCrowd p a ps) ≤
      sizeMass a 11 11 * doubleRate := by
  let B := sizeMass a 11 11 * (1/2048 : ℚ)^8
  refine le_trans (event_cover (crowdChoices a) _ (fun z ps => hasCert p ps a = true ∧
    meetings p z.1.1 z.1.2 z.2.1.1.val z.2.1.2.val z.2.2.1 z.2.2.2 ps) ?_ B ?_) ?_
  · rintro ps ⟨he,z,hz,hm⟩
    exact ⟨z,hz,he,hm⟩
  · rintro ⟨⟨i,j⟩,⟨v,w⟩,T,U⟩ hz
    rw [crowdChoices,Finset.mem_product,Finset.mem_product] at hz
    have ht : (T,U) ∈ eightSet := hz.2.2
    have he : T.card + U.card = 8 := eight_sum ht
    have hij : (i,j) ∈ days a := hz.1
    have hd : dates a i j := (Finset.mem_filter.mp hij).2
    have hb := cert_both p ha hd v.isLt w.isLt T U
    rw [mul_assoc,← pow_add,he] at hb
    exact hb
  · have hcard : (crowdChoices a).card ≤ 100 * ((2203 * 2203) * 261360) := by
      rw [crowdChoices,Finset.card_product,Finset.card_product,Finset.card_univ,
        Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul (days_card ha) (Nat.mul_le_mul_left _ eight_card)
    have hnn : 0 ≤ B := mul_nonneg (mass_nn ..) (by positivity)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hnn).trans_eq ?_
    unfold B doubleRate
    push_cast
    ring

theorem double_sum : (∑ a ∈ deepCases 0,
    eventMass (fun ps => hasCert p ps a = true ∧ doubleCrowd p a ps)) ≤
    deepMassCeiling * doubleRate := by
  refine (Finset.sum_le_sum fun _ ha => double_mass p ha).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right deep_mass_eleven (by unfold doubleRate; positivity)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
