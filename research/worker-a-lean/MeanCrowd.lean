import MeanMeet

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

theorem cert_meet_bound {a : Family} (ha : a ∈ deepCases 0)
    {i v : ℕ} (hi : 10 ≤ i ∧ i ≤ 49) (hu : v < RING_M)
    (hg : distant a i) (T : Finset (Fin 11)) :
    eventMass (fun ps => hasCert p ps a = true ∧ meetAt p i v T ps) ≤
      sizeMass a 11 11 * (1/2048)^T.card := by
  obtain ⟨_,hv,hl,_,_⟩ := deep_shape _ ha
  refine le_trans (event_cover ((quota a 11).certs 11) _
    (fun c ps => occurs (pathSet p ps) a.l a.v c ∧ meetAt p i v T ps) ?_ _
    (fun _ hc => occurs_meet_bound p ha hc hi hu hg T)) ?_
  · intro ps hs
    obtain ⟨_,c,hc,hlen,ho⟩ := (hasCert_iff p ps hv hl.ge).mp hs.1
    obtain ⟨f,_⟩ := exists_payers p ps hv.1 hv.2.1 hv.2.2 hc ho
    have he : quota a 11 = a := by rw [← hl]; cases a; rfl
    rw [he]
    exact ⟨c,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc,hlen,
      by simpa using Fintype.card_le_of_embedding f⟩,ho,hs.2⟩
  · rw [sizeMass,Nat.descFactorial_self,mul_assoc,mul_assoc]

def sixes : Finset (Finset (Fin 11)) := Finset.univ.powersetCard 6

def crowded (a : Family) (ps : Fin 11 → PathID) : Prop :=
  ∃ i ∈ Finset.Ico 10 50, distant a i ∧
    ∃ v ∈ Finset.range RING_M, ∃ T ∈ sixes, meetAt p i v T ps

def crowdRate : ℚ := 40 * (2203 * (462 * (1/2048)^6))

theorem crowd_mass {a : Family} (ha : a ∈ deepCases 0) :
    eventMass (fun ps => hasCert p ps a = true ∧ crowded p a ps) ≤
      sizeMass a 11 11 * crowdRate := by
  let B := sizeMass a 11 11 * (1/2048 : ℚ)^6
  let F (i v : ℕ) (ps : Fin 11 → PathID) :=
    hasCert p ps a = true ∧ ∃ T ∈ sixes, meetAt p i v T ps
  have hF (i v : ℕ) (hi : 10 ≤ i ∧ i ≤ 49) (hg : distant a i)
      (hv : v < RING_M) : eventMass (F i v) ≤ 462 * B := by
    have he : sixes.card = 462 := by
      rw [sixes,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      decide
    refine le_trans (event_cover sixes _ (fun T ps =>
      hasCert p ps a = true ∧ meetAt p i v T ps) ?_ B ?_) ?_
    · rintro ps ⟨hh,T,ht,hm⟩
      exact ⟨T,ht,hh,hm⟩
    · intro T ht
      have h := cert_meet_bound p ha hi hv hg T
      rw [(Finset.mem_powersetCard.mp ht).2] at h
      exact h
    · rw [he,Nat.cast_ofNat]
  let I := (Finset.Ico 10 50).filter (distant a)
  let E (i : ℕ) (ps : Fin 11 → PathID) := ∃ v ∈ Finset.range RING_M, F i v ps
  have hE (i : ℕ) (hi : i ∈ I) : eventMass (E i) ≤ 2203 * (462 * B) := by
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    have ht := Finset.mem_Ico.mp hi
    refine le_trans (event_cover (Finset.range RING_M) _ (F i) (fun _ h => h) _
      (fun _ hv => hF _ _ (by omega) hg (Finset.mem_range.mp hv))) ?_
    rw [Finset.card_range,show RING_M = 2203 from rfl,Nat.cast_ofNat]
  refine le_trans (event_cover I _ E ?_ _ hE) ?_
  · rintro ps ⟨hh,i,hi,hg,v,hv,T,ht,hm⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hg⟩,v,hv,hh,T,ht,hm⟩
  · have hcard : I.card ≤ 40 := (Finset.card_filter_le ..).trans (by rw [Nat.card_Ico])
    have hnn : 0 ≤ B := mul_nonneg (mass_nn ..) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right (show (I.card : ℚ) ≤ 40 by exact_mod_cast hcard)
      (by positivity)) ?_
    unfold B crowdRate
    exact le_of_eq (by ac_rfl)

theorem crowd_sum : (∑ a ∈ deepCases 0,
    eventMass (fun ps => hasCert p ps a = true ∧ crowded p a ps)) ≤ deepMassCeiling * crowdRate := by
  refine (Finset.sum_le_sum fun _ ha => crowd_mass p ha).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right deep_mass_eleven (by unfold crowdRate; positivity)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
