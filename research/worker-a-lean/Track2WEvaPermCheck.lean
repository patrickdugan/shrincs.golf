import Track2BlockBridge
import Track2WEvaPermCert

/-!
# Track2WEvaPermCheck: Exact 3-Class Event A Greedy Soundness via `Track2WEvaPermCert`

Tiny pure-proof module (`< 2.0 GiB` RSS, zero `decide +kernel`).
Discharges 100% soundness of the 6-permutation `slotMaxSum3DyN` Event A slot bound shared by
`MeanTable` and `Water`. All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WEvaPermCheck

open Track2NatDyadic
open Track2WExTable
open Track2BlockKernel
open Track2BlockBridge
open Track2WEvaPermCert
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

private theorem term3_le_dyN' {h r f : ℕ} {wRest wR3 wHot : DyN} :
    (h : ℚ) * wHot.toRat + (r : ℚ) * wR3.toRat + (f : ℚ) * wRest.toRat ≤
      (DyN.addUp (DyN.addUp (DyN.mulUp (natDyN h) wHot) (DyN.mulUp (natDyN r) wR3))
        (DyN.mulUp (natDyN f) wRest)).toRat := by
  have mh : (h : ℚ) * wHot.toRat ≤ (DyN.mulUp (natDyN h) wHot).toRat :=
    (mul_le_mul_of_nonneg_right (toRat_natDyN h) (DyN.toRat_nonneg _)).trans (DyN.toRat_mulUp _ _)
  have mr : (r : ℚ) * wR3.toRat ≤ (DyN.mulUp (natDyN r) wR3).toRat :=
    (mul_le_mul_of_nonneg_right (toRat_natDyN r) (DyN.toRat_nonneg _)).trans (DyN.toRat_mulUp _ _)
  have mf : (f : ℚ) * wRest.toRat ≤ (DyN.mulUp (natDyN f) wRest).toRat :=
    (mul_le_mul_of_nonneg_right (toRat_natDyN f) (DyN.toRat_nonneg _)).trans (DyN.toRat_mulUp _ _)
  exact (add_le_add ((add_le_add mh mr).trans (DyN.toRat_addUp _ _)) mf).trans (DyN.toRat_addUp _ _)

/-- Exact 3-cohort greedy inequality under a common permutation `(p0, p1, p2)` of `Fin 3`. -/
theorem slotPermSum3DyN_sound_of_ordered
    {nHot nR3 : ℕ} {cnt h r : Fin 3 → ℕ} {wRest wR3 wHot : Fin 3 → DyN}
    (p0 p1 p2 : Fin 3) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (hab2 : (wR3 p2).toRat ≤ (wHot p2).toRat)
    (hbz2 : (wRest p2).toRat ≤ (wR3 p2).toRat)
    (hordA01 : (wHot p1).toRat - (wR3 p1).toRat ≤ (wHot p0).toRat - (wR3 p0).toRat)
    (hordA12 : (wHot p2).toRat - (wR3 p2).toRat ≤ (wHot p1).toRat - (wR3 p1).toRat)
    (hordB01 : (wR3 p1).toRat - (wRest p1).toRat ≤ (wR3 p0).toRat - (wRest p0).toRat)
    (hordB12 : (wR3 p2).toRat - (wRest p2).toRat ≤ (wR3 p1).toRat - (wRest p1).toRat)
    (hhr : ∀ g : Fin 3, h g + r g ≤ cnt g)
    (hsumH : h 0 + h 1 + h 2 ≤ nHot)
    (hsumHR : h 0 + h 1 + h 2 + (r 0 + r 1 + r 2) ≤ nHot + nR3) :
    (∑ g : Fin 3,
      ((h g : ℚ) * (wHot g).toRat + (r g : ℚ) * (wR3 g).toRat + ((cnt g - h g - r g : ℕ) : ℚ) * (wRest g).toRat)) ≤
      (slotPermSum3DyN nHot nR3 cnt wRest wR3 wHot p0 p1 p2).toRat := by
  have hsum_eq : ∀ f : Fin 3 → ℚ, (∑ g : Fin 3, f g) = f p0 + f p1 + f p2 := by
    intro f
    have hcard : ({p0, p1, p2} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      rfl
    rw [← hcard, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    ring
  have hsum_012 : ∀ f : Fin 3 → ℚ, (∑ g : Fin 3, f g) = f 0 + f 1 + f 2 := by
    intro f
    have hcard : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
    rw [← hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hsum_nat : ∀ f : Fin 3 → ℕ, f p0 + f p1 + f p2 = f 0 + f 1 + f 2 := by
    intro f
    have hq : ((f p0 + f p1 + f p2 : ℕ) : ℚ) = ((f 0 + f 1 + f 2 : ℕ) : ℚ) := by
      have h1 := hsum_eq (fun g => (f g : ℚ))
      have h2 := hsum_012 (fun g => (f g : ℚ))
      push_cast; linarith
    exact_mod_cast hq
  rw [hsum_eq]
  have hH' : h p0 + h p1 + h p2 ≤ nHot := by rw [hsum_nat h]; exact hsumH
  have hHR' : h p0 + h p1 + h p2 + (r p0 + r p1 + r p2) ≤ nHot + nR3 := by
    rw [hsum_nat h, hsum_nat r]; exact hsumHR
  unfold slotPermSum3DyN
  dsimp only
  set gh0 := min (cnt p0) nHot
  set gr0 := min (cnt p0 - gh0) nR3
  set gh1 := min (cnt p1) (nHot - gh0)
  set gr1 := min (cnt p1 - gh1) (nR3 - gr0)
  set gh2 := min (cnt p2) (nHot - gh0 - gh1)
  set gr2 := min (cnt p2 - gh2) (nR3 - gr0 - gr1)
  have hcast : ∀ (c x y : ℕ), x + y ≤ c → ((c - x - y : ℕ) : ℚ) = (c : ℚ) - (x : ℚ) - (y : ℚ) := by
    intro c x y hle
    have h1 : (c - x - y) + x + y = c := by omega
    have hq : ((c - x - y : ℕ) : ℚ) + (x : ℚ) + (y : ℚ) = (c : ℚ) := by exact_mod_cast h1
    linarith
  have hgh0_le : gh0 + gr0 ≤ cnt p0 := by omega
  have hgh1_le : gh1 + gr1 ≤ cnt p1 := by omega
  have hgh2_le : gh2 + gr2 ≤ cnt p2 := by omega
  have hrat :
      ((h p0 : ℚ) * (wHot p0).toRat + (r p0 : ℚ) * (wR3 p0).toRat + ((cnt p0 - h p0 - r p0 : ℕ) : ℚ) * (wRest p0).toRat) +
      ((h p1 : ℚ) * (wHot p1).toRat + (r p1 : ℚ) * (wR3 p1).toRat + ((cnt p1 - h p1 - r p1 : ℕ) : ℚ) * (wRest p1).toRat) +
      ((h p2 : ℚ) * (wHot p2).toRat + (r p2 : ℚ) * (wR3 p2).toRat + ((cnt p2 - h p2 - r p2 : ℕ) : ℚ) * (wRest p2).toRat) ≤
      ((gh0 : ℚ) * (wHot p0).toRat + (gr0 : ℚ) * (wR3 p0).toRat + ((cnt p0 - gh0 - gr0 : ℕ) : ℚ) * (wRest p0).toRat) +
      ((gh1 : ℚ) * (wHot p1).toRat + (gr1 : ℚ) * (wR3 p1).toRat + ((cnt p1 - gh1 - gr1 : ℕ) : ℚ) * (wRest p1).toRat) +
      ((gh2 : ℚ) * (wHot p2).toRat + (gr2 : ℚ) * (wR3 p2).toRat + ((cnt p2 - gh2 - gr2 : ℕ) : ℚ) * (wRest p2).toRat) := by
    rw [hcast _ _ _ (hhr p0), hcast _ _ _ (hhr p1), hcast _ _ _ (hhr p2),
        hcast _ _ _ hgh0_le, hcast _ _ _ hgh1_le, hcast _ _ _ hgh2_le]
    have hH0 : (h p0 : ℚ) ≤ (gh0 : ℚ) := by exact_mod_cast (by have := hhr p0; omega : h p0 ≤ gh0)
    have hH1 : (h p0 : ℚ) + (h p1 : ℚ) ≤ (gh0 : ℚ) + (gh1 : ℚ) := by
      have : h p0 + h p1 ≤ gh0 + gh1 := by have := hhr p0; have := hhr p1; omega
      exact_mod_cast this
    have hH2 : (h p0 : ℚ) + (h p1 : ℚ) + (h p2 : ℚ) ≤ (gh0 : ℚ) + (gh1 : ℚ) + (gh2 : ℚ) := by
      have : h p0 + h p1 + h p2 ≤ gh0 + gh1 + gh2 := by have := hhr p0; have := hhr p1; have := hhr p2; omega
      exact_mod_cast this
    have hU0 : (h p0 : ℚ) + (r p0 : ℚ) ≤ (gh0 : ℚ) + (gr0 : ℚ) := by
      have : h p0 + r p0 ≤ gh0 + gr0 := by have := hhr p0; omega
      exact_mod_cast this
    have hU1 : ((h p0 : ℚ) + (r p0 : ℚ)) + ((h p1 : ℚ) + (r p1 : ℚ)) ≤ ((gh0 : ℚ) + (gr0 : ℚ)) + ((gh1 : ℚ) + (gr1 : ℚ)) := by
      have : (h p0 + r p0) + (h p1 + r p1) ≤ (gh0 + gr0) + (gh1 + gr1) := by have := hhr p0; have := hhr p1; omega
      exact_mod_cast this
    have hU2 : ((h p0 : ℚ) + (r p0 : ℚ)) + ((h p1 : ℚ) + (r p1 : ℚ)) + ((h p2 : ℚ) + (r p2 : ℚ)) ≤
        ((gh0 : ℚ) + (gr0 : ℚ)) + ((gh1 : ℚ) + (gr1 : ℚ)) + ((gh2 : ℚ) + (gr2 : ℚ)) := by
      have : (h p0 + r p0) + (h p1 + r p1) + (h p2 + r p2) ≤ (gh0 + gr0) + (gh1 + gr1) + (gh2 + gr2) := by
        have := hhr p0; have := hhr p1; have := hhr p2; omega
      exact_mod_cast this
    have tA0 : 0 ≤ ((gh0 : ℚ) - (h p0 : ℚ)) * (((wHot p0).toRat - (wR3 p0).toRat) - ((wHot p1).toRat - (wR3 p1).toRat)) :=
      mul_nonneg (by linarith) (by linarith)
    have tA1 : 0 ≤ (((gh0 : ℚ) + (gh1 : ℚ)) - ((h p0 : ℚ) + (h p1 : ℚ))) * (((wHot p1).toRat - (wR3 p1).toRat) - ((wHot p2).toRat - (wR3 p2).toRat)) :=
      mul_nonneg (by linarith) (by linarith)
    have tA2 : 0 ≤ (((gh0 : ℚ) + (gh1 : ℚ) + (gh2 : ℚ)) - ((h p0 : ℚ) + (h p1 : ℚ) + (h p2 : ℚ))) * ((wHot p2).toRat - (wR3 p2).toRat) :=
      mul_nonneg (by linarith) (by linarith)
    have tB0 : 0 ≤ (((gh0 : ℚ) + (gr0 : ℚ)) - ((h p0 : ℚ) + (r p0 : ℚ))) * (((wR3 p0).toRat - (wRest p0).toRat) - ((wR3 p1).toRat - (wRest p1).toRat)) :=
      mul_nonneg (by linarith) (by linarith)
    have tB1 : 0 ≤ ((((gh0 : ℚ) + (gr0 : ℚ)) + ((gh1 : ℚ) + (gr1 : ℚ))) - (((h p0 : ℚ) + (r p0 : ℚ)) + ((h p1 : ℚ) + (r p1 : ℚ)))) * (((wR3 p1).toRat - (wRest p1).toRat) - ((wR3 p2).toRat - (wRest p2).toRat)) :=
      mul_nonneg (by linarith) (by linarith)
    have tB2 : 0 ≤ ((((gh0 : ℚ) + (gr0 : ℚ)) + ((gh1 : ℚ) + (gr1 : ℚ)) + ((gh2 : ℚ) + (gr2 : ℚ))) - (((h p0 : ℚ) + (r p0 : ℚ)) + ((h p1 : ℚ) + (r p1 : ℚ)) + ((h p2 : ℚ) + (r p2 : ℚ)))) * ((wR3 p2).toRat - (wRest p2).toRat) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  refine le_trans hrat ?_
  exact (add_le_add ((add_le_add term3_le_dyN' term3_le_dyN').trans (DyN.toRat_addUp _ _)) term3_le_dyN').trans
    (DyN.toRat_addUp _ _)

private theorem perm3Ok_sound {nHot nR3 : ℕ} {cnt h r : Fin 3 → ℕ}
    {wRest wR3 wHot : Fin 3 → DyN} {p0 p1 p2 : Fin 3}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (hp : perm3Ok wRest wR3 wHot p0 p1 p2 = true)
    (hhr : ∀ g : Fin 3, h g + r g ≤ cnt g)
    (hsumH : h 0 + h 1 + h 2 ≤ nHot)
    (hsumHR : h 0 + h 1 + h 2 + (r 0 + r 1 + r 2) ≤ nHot + nR3) :
    (∑ g : Fin 3,
      ((h g : ℚ) * (wHot g).toRat + (r g : ℚ) * (wR3 g).toRat + ((cnt g - h g - r g : ℕ) : ℚ) * (wRest g).toRat)) ≤
      (slotPermSum3DyN nHot nR3 cnt wRest wR3 wHot p0 p1 p2).toRat := by
  unfold perm3Ok at hp
  simp only [Bool.and_eq_true] at hp
  exact slotPermSum3DyN_sound_of_ordered p0 p1 p2 h01 h02 h12
    ((DyN.leBool_iff _ _).mp hp.1.1.1.1.1) ((DyN.leBool_iff _ _).mp hp.1.1.1.1.2)
    (dyDiffLeBool_spec hp.1.1.1.2) (dyDiffLeBool_spec hp.1.1.2)
    (dyDiffLeBool_spec hp.1.2) (dyDiffLeBool_spec hp.2) hhr hsumH hsumHR

theorem slotMaxSum3DyN_sound_of_commonPerm {nHot nR3 : ℕ} {cnt h r : Fin 3 → ℕ}
    {wRest wR3 wHot : Fin 3 → DyN}
    (hok : commonPerm3Ok wRest wR3 wHot = true)
    (hhr : ∀ g : Fin 3, h g + r g ≤ cnt g)
    (hsumH : h 0 + h 1 + h 2 ≤ nHot)
    (hsumHR : h 0 + h 1 + h 2 + (r 0 + r 1 + r 2) ≤ nHot + nR3) :
    (∑ g : Fin 3,
      ((h g : ℚ) * (wHot g).toRat + (r g : ℚ) * (wR3 g).toRat + ((cnt g - h g - r g : ℕ) : ℚ) * (wRest g).toRat)) ≤
      (slotMaxSum3DyN nHot nR3 cnt wRest wR3 wHot).toRat := by
  unfold commonPerm3Ok at hok
  simp only [Bool.or_eq_true] at hok
  have hmaxL : ∀ a b : DyN, a.toRat ≤ (DyN.maxUp a b).toRat := fun a b => (le_max_left _ _).trans (DyN.toRat_maxUp _ _)
  have hmaxR : ∀ a b : DyN, b.toRat ≤ (DyN.maxUp a b).toRat := fun a b => (le_max_right _ _).trans (DyN.toRat_maxUp _ _)
  unfold slotMaxSum3DyN
  rcases hok with ((((h0 | h1) | h2) | h3) | h4) | h5
  · exact (perm3Ok_sound (by decide) (by decide) (by decide) h0 hhr hsumH hsumHR).trans
      ((hmaxL _ _).trans ((hmaxL _ _).trans (hmaxL _ _)))
  · exact (perm3Ok_sound (by decide) (by decide) (by decide) h1 hhr hsumH hsumHR).trans
      ((hmaxR _ _).trans ((hmaxL _ _).trans (hmaxL _ _)))
  · exact (perm3Ok_sound (by decide) (by decide) (by decide) h2 hhr hsumH hsumHR).trans
      ((hmaxL _ _).trans ((hmaxR _ _).trans (hmaxL _ _)))
  · exact (perm3Ok_sound (by decide) (by decide) (by decide) h3 hhr hsumH hsumHR).trans
      ((hmaxR _ _).trans ((hmaxR _ _).trans (hmaxL _ _)))
  · exact (perm3Ok_sound (by decide) (by decide) (by decide) h4 hhr hsumH hsumHR).trans
      ((hmaxL _ _).trans (hmaxR _ _))
  · exact (perm3Ok_sound (by decide) (by decide) (by decide) h5 hhr hsumH hsumHR).trans
      ((hmaxR _ _).trans (hmaxR _ _))

theorem wEvaCal_slotMaxSum3_sound {b s1 k nHot nR3 : ℕ} {cnt h r : Fin 3 → ℕ}
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) (hs1 : s1 < (if b == 9 then 4 else 5)) (hk : k < 3)
    (hhr : ∀ g : Fin 3, h g + r g ≤ cnt g)
    (hsumH : h 0 + h 1 + h 2 ≤ nHot)
    (hsumHR : h 0 + h 1 + h 2 + (r 0 + r 1 + r 2) ≤ nHot + nR3) :
    (∑ g : Fin 3,
      ((h g : ℚ) * (wEvaCalDyN b s1 k g.1 2).toRat +
       (r g : ℚ) * (wEvaCalDyN b s1 k g.1 1).toRat +
       ((cnt g - h g - r g : ℕ) : ℚ) * (wEvaCalDyN b s1 k g.1 0).toRat)) ≤
      (slotMaxSum3DyN nHot nR3 cnt
        (fun g => wEvaCalDyN b s1 k g.1 0)
        (fun g => wEvaCalDyN b s1 k g.1 1)
        (fun g => wEvaCalDyN b s1 k g.1 2)).toRat :=
  slotMaxSum3DyN_sound_of_commonPerm (wEvaCalAllCommonPermOk_proved hb1 hb9 hs1 hk) hhr hsumH hsumHR

#print axioms slotPermSum3DyN_sound_of_ordered
#print axioms wEvaCal_slotMaxSum3_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WEvaPermCheck
