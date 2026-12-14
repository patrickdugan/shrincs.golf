import ShrincsGolfCandidate.Match.Tapered.CodeWCovGame

/-!
# Stage 4b: Exact Single-Donor `delta`-to-Renewal Geometry and Hazard Bounds on `PathID`

This module proves the exact single-donor geometry, two-sided pointwise hazard sandwich,
pure-`PathID` reduction, and prefix/suffix bit-splitting factorization needed for the
single-donor renewal analysis on `PathID := Fin (2^50)`:

1. Layer-0 root departure (`delta_zero_same_root`, `delta_zero_diff_root`, `delta_zero_root`).
2. Exact single-step `ON` / off-path target-touch classification for ALL layers `l`
   (`child_eq_iff_delta`, `delta_sibling_iff`, `delta_index_succ_iff`, `delta_siblings_eq_iff`,
   and the five transition theorems `on_step_same`, `on_step_diff`, `off_step_miss`,
   `off_step_pJoin`, `off_step_other`).
3. Exact two-sided hazard sandwich `pwLoQ`, `pwLo_lower`, `pwLo_sandwich_any`, and
   `pwLo_sandwich` (generalizing `far_sandwich` down to `d = 10..14` and all `d < 39`),
   plus pure-`PathID` versions (`pathDraws`, `atTargetPath`, `alivePath`, `splitRankPath`,
   `pwLo_sandwich_path`, `pwLo_sandwich_card`).
4. Clean `PathID` prefix/suffix bit splitting `splitPath L hL : PathID ≃ Fin (2^L) × Fin (2^(50-L))`,
   exact prefix/suffix dependence lemmas (`pathBit_pathOf_prefix`, `pathBit_pathOf_suffix`,
   `pathOf_index_depends_prefix`, `pathOf_sibling_depends_prefix`, `pathOf_step_depends_prefix`,
   `pathOf_delta_depends_prefix`, `pathOf_advance_depends_suffix`), exact prefix-suffix
   independence (`splitPath_indep`), and conditioned renewal hazard sandwich
   (`conditional_pwLo_sandwich_path`).
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingle
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.GateC.Renewal
open S2795.Budgets.SignV (qE qE_div qE_add qE_mul qE_mono qE_one)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1000000

/-! ### 1. Layer-0 Root Departure (`delta_zero_root`) -/

theorem index_zero_eq_iff (h r : Route) : h.index 0 = r.index 0 ↔ h.root = r.root := by
  simp only [Route.index]
  cases h.root <;> cases r.root <;> decide

theorem delta_zero_same_root (h r : Route) (he : h.root = r.root) :
    delta h r 0 = 0 :=
  (delta_zero h r 0).mpr ((index_zero_eq_iff h r).mpr he)

theorem delta_zero_diff_root (h r : Route) (hne : h.root ≠ r.root) :
    ∃ u : ℤ, reset false u ∧ delta h r 0 = u % (RING_M : ℤ) := by
  cases ha : h.root <;> cases hb : r.root
  · exact (hne (ha.trans hb.symm)).elim
  · refine ⟨-2, Or.inr rfl, ?_⟩
    simp only [delta, GateA.PrimeRing.relU, GateA.PrimeRing.walkPosInt, ha, hb]
    decide +kernel
  · refine ⟨2, Or.inl rfl, ?_⟩
    simp only [delta, GateA.PrimeRing.relU, GateA.PrimeRing.walkPosInt, ha, hb]
    decide +kernel
  · exact (hne (ha.trans hb.symm)).elim

theorem delta_zero_root (h r : Route) :
    (h.root = r.root → delta h r 0 = 0) ∧
    (h.root ≠ r.root → ∃ u : ℤ, reset false u ∧ delta h r 0 = u % (RING_M : ℤ)) :=
  ⟨delta_zero_same_root h r, delta_zero_diff_root h r⟩

/-! ### 2. Exact Single-Step `ON` / Off-Path Target-Touch Classification -/

theorem coord_lt_of_lt_width {l i : ℕ} (hi : i < width l) : coord l i < RING_M := by
  by_cases hl : l ≤ 10
  · have hi' : i < 2 ^ (l + 1) := by simpa only [width, if_pos hl] using hi
    refine (Nat.mul_lt_mul_of_pos_right hi' (Nat.two_pow_pos (10 - l))).trans_le ?_
    rw [← pow_add, show l + 1 + (10 - l) = 11 by omega]
    decide
  · have hi' : i < RING_M := by simpa only [width, if_neg hl] using hi
    simpa only [coord, show 10 - l = 0 by omega, pow_zero, mul_one] using hi'

theorem coord_modEq_iff {l i j : ℕ} (hi : i < width l) (hj : j < width l) :
    ((coord l i : ℤ) ≡ (coord l j : ℤ) [ZMOD (RING_M : ℤ)]) ↔ i = j := by
  constructor
  · intro h
    unfold Int.ModEq at h
    rw [← Int.natCast_emod, ← Int.natCast_emod,
      Nat.mod_eq_of_lt (coord_lt_of_lt_width hi),
      Nat.mod_eq_of_lt (coord_lt_of_lt_width hj)] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (10 - l)) (Int.ofNat_inj.mp h)
  · intro h
    subst h
    exact Int.ModEq.refl _

theorem delta_emod (h r : Route) (l : ℕ) :
    delta h r l % (RING_M : ℤ) = delta h r l := by
  rw [delta_pos]
  exact Int.emod_emod _ _

private theorem x_mul_xinv_modEq (l : ℕ) :
    (geom.X l : ℤ) * (geom.Xinv l : ℤ) ≡ 1 [ZMOD (RING_M : ℤ)] := by
  unfold Int.ModEq
  rw [← Int.natCast_mul, ← Int.natCast_emod, show RING_M = geom.M from rfl, geom.X_mul_Xinv]
  decide

private theorem xinv_mul_x_modEq (l : ℕ) :
    (geom.Xinv l : ℤ) * (geom.X l : ℤ) ≡ 1 [ZMOD (RING_M : ℤ)] := by
  rw [mul_comm]
  exact x_mul_xinv_modEq l

/-- Master child-collision characterization valid uniformly across ALL layers `l : ℕ`
(prefix `l < 10`, seam `l = 9, 10`, and ring `l ≥ 10`). -/
theorem child_eq_iff_delta (h r : Route) (l : ℕ) (bh br : Bool) :
    child l (h.index l) bh = child l (r.index l) br ↔
      delta h r l = ((br.toNat : ℤ) - (bh.toNat : ℤ)) % (RING_M : ℤ) := by
  have hlt1 : child l (h.index l) bh < width (l + 1) := child_lt (h.index_lt l) bh
  have hlt2 : child l (r.index l) br < width (l + 1) := child_lt (r.index_lt l) br
  rw [← coord_modEq_iff hlt1 hlt2]
  have hc (x : Route) (b : Bool) :
      ((coord (l + 1) (child l (x.index l) b) : ℤ)) ≡
        (coord l (x.index l) : ℤ) + (b.toNat : ℤ) * (geom.X l : ℤ) [ZMOD (RING_M : ℤ)] := by
    unfold Int.ModEq
    rw [xA l, ← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_emod, ← Int.natCast_emod,
      coord_step]
  have hdiff :
      ((coord (l + 1) (child l (h.index l) bh) : ℤ) -
        (coord (l + 1) (child l (r.index l) br) : ℤ)) ≡
      ((coord l (h.index l) : ℤ) - (coord l (r.index l) : ℤ)) +
        ((bh.toNat : ℤ) - (br.toNat : ℤ)) * (geom.X l : ℤ) [ZMOD (RING_M : ℤ)] := by
    have hs := (hc h bh).sub (hc r br)
    have hrw :
        ((coord l (h.index l) : ℤ) + (bh.toNat : ℤ) * (geom.X l : ℤ)) -
          ((coord l (r.index l) : ℤ) + (br.toNat : ℤ) * (geom.X l : ℤ)) =
        ((coord l (h.index l) : ℤ) - (coord l (r.index l) : ℤ)) +
          ((bh.toNat : ℤ) - (br.toNat : ℤ)) * (geom.X l : ℤ) := by ring
    rwa [hrw] at hs
  have hmul :
      (((coord (l + 1) (child l (h.index l) bh) : ℤ) -
        (coord (l + 1) (child l (r.index l) br) : ℤ)) * (geom.Xinv l : ℤ)) ≡
      delta h r l + ((bh.toNat : ℤ) - (br.toNat : ℤ)) [ZMOD (RING_M : ℤ)] := by
    have h1 := hdiff.mul_right (geom.Xinv l : ℤ)
    have h2 :
        (((coord l (h.index l) : ℤ) - (coord l (r.index l) : ℤ)) +
          ((bh.toNat : ℤ) - (br.toNat : ℤ)) * (geom.X l : ℤ)) * (geom.Xinv l : ℤ) =
        ((coord l (h.index l) : ℤ) - (coord l (r.index l) : ℤ)) * (geom.Xinv l : ℤ) +
          ((bh.toNat : ℤ) - (br.toNat : ℤ)) * ((geom.X l : ℤ) * (geom.Xinv l : ℤ)) := by ring
    rw [h2] at h1
    have hdel :
        ((coord l (h.index l) : ℤ) - (coord l (r.index l) : ℤ)) * (geom.Xinv l : ℤ) ≡
          delta h r l [ZMOD (RING_M : ℤ)] := by
      unfold Int.ModEq
      rw [delta_pos, Int.emod_emod]
    have hbit :
        ((bh.toNat : ℤ) - (br.toNat : ℤ)) * ((geom.X l : ℤ) * (geom.Xinv l : ℤ)) ≡
          ((bh.toNat : ℤ) - (br.toNat : ℤ)) [ZMOD (RING_M : ℤ)] := by
      simpa only [mul_one] using (x_mul_xinv_modEq l).mul_left ((bh.toNat : ℤ) - (br.toNat : ℤ))
    exact h1.trans (hdel.add hbit)
  constructor
  · intro heq
    have hz :
        ((coord (l + 1) (child l (h.index l) bh) : ℤ) -
          (coord (l + 1) (child l (r.index l) br) : ℤ)) * (geom.Xinv l : ℤ) ≡
        0 [ZMOD (RING_M : ℤ)] := by
      have hs := heq.sub (Int.ModEq.refl (coord (l + 1) (child l (r.index l) br) : ℤ))
      rw [sub_self] at hs
      simpa only [zero_mul] using hs.mul_right (geom.Xinv l : ℤ)
    have h0 : delta h r l + ((bh.toNat : ℤ) - (br.toNat : ℤ)) ≡ 0 [ZMOD (RING_M : ℤ)] :=
      hmul.symm.trans hz
    have hadd := h0.add (Int.ModEq.refl ((br.toNat : ℤ) - (bh.toNat : ℤ)))
    have hlhs : delta h r l + ((bh.toNat : ℤ) - (br.toNat : ℤ)) +
        ((br.toNat : ℤ) - (bh.toNat : ℤ)) = delta h r l := by ring
    rw [hlhs, zero_add] at hadd
    rw [← delta_emod h r l]
    exact hadd
  · intro hdel
    have h0 : delta h r l + ((bh.toNat : ℤ) - (br.toNat : ℤ)) ≡ 0 [ZMOD (RING_M : ℤ)] := by
      have hd : delta h r l ≡ ((br.toNat : ℤ) - (bh.toNat : ℤ)) [ZMOD (RING_M : ℤ)] := by
        unfold Int.ModEq
        rw [delta_emod]
        exact hdel
      have hs := hd.add (Int.ModEq.refl ((bh.toNat : ℤ) - (br.toNat : ℤ)))
      have hrhs : ((br.toNat : ℤ) - (bh.toNat : ℤ)) + ((bh.toNat : ℤ) - (br.toNat : ℤ)) = 0 := by ring
      rwa [hrhs] at hs
    have hmul0 :
        ((coord (l + 1) (child l (h.index l) bh) : ℤ) -
          (coord (l + 1) (child l (r.index l) br) : ℤ)) * (geom.Xinv l : ℤ) ≡
        0 [ZMOD (RING_M : ℤ)] :=
      hmul.trans h0
    have hv := hmul0.mul_right (geom.X l : ℤ)
    rw [zero_mul, mul_assoc] at hv
    have hw := ((xinv_mul_x_modEq l).mul_left
      ((coord (l + 1) (child l (h.index l) bh) : ℤ) -
        (coord (l + 1) (child l (r.index l) br) : ℤ))).symm.trans hv
    rw [mul_one] at hw
    simpa only [sub_add_cancel, zero_add] using
      hw.add (Int.ModEq.refl (coord (l + 1) (child l (r.index l) br) : ℤ))

theorem delta_sibling_iff (h r : Route) (l : ℕ) :
    h.index (l + 1) = r.sibling l ↔
      delta h r l = (((if r.branch l then 0 else 1) - (if h.branch l then 1 else 0) : ℤ)) %
        (RING_M : ℤ) := by
  have h' := child_eq_iff_delta h r l (h.branch l) (!r.branch l)
  change h.index (l + 1) = r.sibling l ↔ _ at h'
  cases ha : r.branch l <;> cases hb : h.branch l <;> simpa [ha, hb] using h'

theorem delta_index_succ_iff (h r : Route) (l : ℕ) :
    h.index (l + 1) = r.index (l + 1) ↔
      delta h r l = (((if r.branch l then 1 else 0) - (if h.branch l then 1 else 0) : ℤ)) %
        (RING_M : ℤ) := by
  have h' := child_eq_iff_delta h r l (h.branch l) (r.branch l)
  change h.index (l + 1) = r.index (l + 1) ↔ _ at h'
  cases ha : r.branch l <;> cases hb : h.branch l <;> simpa [ha, hb] using h'

theorem delta_siblings_eq_iff (h r : Route) (l : ℕ) :
    h.sibling l = r.sibling l ↔
      delta h r l = (((if r.branch l then 0 else 1) - (if h.branch l then 0 else 1) : ℤ)) %
        (RING_M : ℤ) := by
  have h' := child_eq_iff_delta h r l (!h.branch l) (!r.branch l)
  change h.sibling l = r.sibling l ↔ _ at h'
  cases ha : r.branch l <;> cases hb : h.branch l <;> simpa [ha, hb] using h'

theorem pSib_eq_pJoin_not (b : Bool) :
    GateA.PrimeRing.pSib (bit b) = GateA.PrimeRing.pJoin (bit (!b)) := by
  cases b <;> decide

theorem on_step_same (h r : Route) (l : ℕ)
    (hi : h.index l = r.index l) (hb : h.branch l = r.branch l) :
    h.index (l + 1) = r.index (l + 1) ∧ h.sibling l = r.sibling l ∧
      h.index (l + 1) ≠ r.sibling l := by
  have hidx : h.index (l + 1) = r.index (l + 1) := by
    rw [Route.index, Route.index, hi, hb]
  have hsib : h.sibling l = r.sibling l := by
    rw [Route.sibling, Route.sibling, hi, hb]
  exact ⟨hidx, hsib, hidx.symm ▸ sibling_ne r l⟩

theorem on_step_diff (h r : Route) (l : ℕ)
    (hi : h.index l = r.index l) (hb : h.branch l ≠ r.branch l) :
    h.index (l + 1) = r.sibling l ∧ h.sibling l ≠ r.sibling l ∧
      ∃ u : ℤ, reset false u ∧ delta h r (l + 1) = u % (RING_M : ℤ) := by
  have hnot : h.branch l = !r.branch l := by
    cases ha : h.branch l <;> cases hb' : r.branch l <;> simp_all
  have hidx : h.index (l + 1) = r.sibling l := by
    rw [Route.index, Route.sibling, hi, hnot]
  have hsib : h.sibling l ≠ r.sibling l := by
    rw [Route.sibling, hi, hnot, Bool.not_not]
    exact sibling_ne r l
  obtain ⟨u, hu, hdel⟩ := depart h r l hi hb
  exact ⟨hidx, hsib, u, hu, hdel⟩

theorem off_step_miss (h r : Route) (l : ℕ)
    (hne : h.index l ≠ r.index l)
    (hm1 : delta h r l ≠ (-1 : ℤ) % (RING_M : ℤ))
    (hp1 : delta h r l ≠ (1 : ℤ) % (RING_M : ℤ)) :
    h.index (l + 1) ≠ r.index (l + 1) ∧ h.index (l + 1) ≠ r.sibling l ∧
      h.sibling l ≠ r.sibling l := by
  have hz : delta h r l ≠ 0 := mt (delta_zero h r l).mp hne
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [delta_index_succ_iff] at he
    cases ha : r.branch l <;> cases hb : h.branch l <;> simp [ha, hb] at he
    · exact hz he
    · exact hm1 he
    · exact hp1 he
    · exact hz he
  · intro he
    rw [delta_sibling_iff] at he
    cases ha : r.branch l <;> cases hb : h.branch l <;> simp [ha, hb] at he
    · exact hp1 he
    · exact hz he
    · exact hz he
    · exact hm1 he
  · intro he
    rw [delta_siblings_eq_iff] at he
    cases ha : r.branch l <;> cases hb : h.branch l <;> simp [ha, hb] at he
    · exact hz he
    · exact hp1 he
    · exact hm1 he
    · exact hz he

theorem off_step_pJoin_diff (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ))
    (hb : h.branch l ≠ r.branch l) :
    h.index (l + 1) = r.index (l + 1) ∧ h.index (l + 1) ≠ r.sibling l ∧
      h.sibling l ≠ r.sibling l := by
  have hidx : h.index (l + 1) = r.index (l + 1) := by
    rw [delta_index_succ_iff, hd]
    cases ha : r.branch l <;> cases hc : h.branch l
    · exact (hb (hc.trans ha.symm)).elim
    · simp only [bits, bit, ha, Bool.toNat_false, GateA.PrimeRing.pJoin]
      decide
    · simp only [bits, bit, ha, Bool.toNat_true, GateA.PrimeRing.pJoin]
      decide
    · exact (hb (hc.trans ha.symm)).elim
  have hsib : h.sibling l ≠ r.sibling l := by
    intro he
    rw [delta_siblings_eq_iff, hd] at he
    cases ha : r.branch l <;> cases hc : h.branch l
    · exact (hb (hc.trans ha.symm)).elim
    · simp only [bits, bit, ha, hc, Bool.toNat_false, GateA.PrimeRing.pJoin] at he
      exact absurd he (by decide)
    · simp only [bits, bit, ha, hc, Bool.toNat_true, GateA.PrimeRing.pJoin] at he
      exact absurd he (by decide)
    · exact (hb (hc.trans ha.symm)).elim
  exact ⟨hidx, hidx.symm ▸ sibling_ne r l, hsib⟩

theorem off_step_pJoin_same (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ))
    (hb : h.branch l = r.branch l) :
    h.index (l + 1) ≠ r.index (l + 1) ∧ h.index (l + 1) ≠ r.sibling l ∧
      h.sibling l ≠ r.sibling l ∧
      ∃ u : ℤ, reset false u ∧ delta h r (l + 1) = u % (RING_M : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    rw [delta_index_succ_iff, hd, hb] at he
    cases ha : r.branch l <;>
      simp only [bits, bit, ha, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at he <;>
      exact absurd he (by decide)
  · intro he
    rw [delta_sibling_iff, hd, hb] at he
    cases ha : r.branch l <;>
      simp only [bits, bit, ha, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at he <;>
      exact absurd he (by decide)
  · intro he
    rw [delta_siblings_eq_iff, hd, hb] at he
    cases ha : r.branch l <;>
      simp only [bits, bit, ha, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at he <;>
      exact absurd he (by decide)
  · rw [delta_step, hd, bits, bits, hb]
    cases ha : r.branch l
    · refine ⟨-2, Or.inr rfl, ?_⟩
      simp only [bit, Bool.toNat_false, GateA.PrimeRing.pJoin]
      decide +kernel
    · refine ⟨2, Or.inl rfl, ?_⟩
      simp only [bit, Bool.toNat_true, GateA.PrimeRing.pJoin]
      decide +kernel

theorem off_step_pJoin (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)) :
    (h.branch l ≠ r.branch l →
      h.index (l + 1) = r.index (l + 1) ∧ h.index (l + 1) ≠ r.sibling l ∧
        h.sibling l ≠ r.sibling l) ∧
    (h.branch l = r.branch l →
      h.index (l + 1) ≠ r.index (l + 1) ∧ h.index (l + 1) ≠ r.sibling l ∧
        h.sibling l ≠ r.sibling l ∧
        ∃ u : ℤ, reset false u ∧ delta h r (l + 1) = u % (RING_M : ℤ)) :=
  ⟨off_step_pJoin_diff h r l hd, off_step_pJoin_same h r l hd⟩

theorem off_step_other_same (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
    (hb : h.branch l = r.branch l) :
    h.index (l + 1) = r.sibling l ∧ h.index (l + 1) ≠ r.index (l + 1) ∧
      h.sibling l ≠ r.sibling l ∧
      ∃ u : ℤ, reset false u ∧ delta h r (l + 1) = u % (RING_M : ℤ) := by
  have hcut : h.index (l + 1) = r.sibling l := by
    rw [delta_sibling_iff, hd, hb]
    cases ha : r.branch l <;>
      simp only [bit, Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true,
        GateA.PrimeRing.pJoin] <;> decide
  have hsib : h.sibling l ≠ r.sibling l := by
    intro he
    rw [delta_siblings_eq_iff, hd, hb] at he
    cases ha : r.branch l
    · simp only [ha, bit, Bool.not_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at he
      exact absurd he (by decide)
    · simp only [ha, bit, Bool.not_true, Bool.toNat_false, GateA.PrimeRing.pJoin] at he
      exact absurd he (by decide)
  refine ⟨hcut, hcut.symm ▸ (sibling_ne r l).symm, hsib, ?_⟩
  rw [delta_step, hd, bits, bits, hb]
  cases ha : r.branch l
  · refine ⟨2, Or.inl rfl, ?_⟩
    simp only [bit, Bool.not_false, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
    decide +kernel
  · refine ⟨-2, Or.inr rfl, ?_⟩
    simp only [bit, Bool.not_true, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
    decide +kernel

theorem off_step_other_diff (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
    (hb : h.branch l ≠ r.branch l) :
    h.sibling l = r.sibling l ∧ h.index (l + 1) ≠ r.index (l + 1) ∧
      h.index (l + 1) ≠ r.sibling l ∧
      ∃ u : ℤ, reset true u ∧ delta h r (l + 1) = u % (RING_M : ℤ) := by
  have hsib : h.sibling l = r.sibling l := by
    rw [delta_siblings_eq_iff, hd]
    cases ha : r.branch l <;> cases hc : h.branch l
    · exact (hb (hc.trans ha.symm)).elim
    · simp only [bit, Bool.not_false, Bool.toNat_true, GateA.PrimeRing.pJoin]; decide
    · simp only [bit, Bool.not_true, Bool.toNat_false, GateA.PrimeRing.pJoin]; decide
    · exact (hb (hc.trans ha.symm)).elim
  have hneq1 : h.index (l + 1) ≠ r.index (l + 1) := by
    intro he
    rw [delta_index_succ_iff, hd] at he
    cases ha : r.branch l <;> cases hc : h.branch l
    · exact (hb (hc.trans ha.symm)).elim
    · simp only [ha, hc, bit, Bool.not_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at he
      exact absurd he (by decide)
    · simp only [ha, hc, bit, Bool.not_true, Bool.toNat_false, GateA.PrimeRing.pJoin] at he
      exact absurd he (by decide)
    · exact (hb (hc.trans ha.symm)).elim
  have hneq2 : h.index (l + 1) ≠ r.sibling l := by
    intro he
    rw [delta_sibling_iff, hd] at he
    cases ha : r.branch l <;> cases hc : h.branch l
    · exact (hb (hc.trans ha.symm)).elim
    · simp only [ha, hc, bit, Bool.not_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at he
      exact absurd he (by decide)
    · simp only [ha, hc, bit, Bool.not_true, Bool.toNat_false, GateA.PrimeRing.pJoin] at he
      exact absurd he (by decide)
    · exact (hb (hc.trans ha.symm)).elim
  refine ⟨hsib, hneq1, hneq2, ?_⟩
  rw [delta_step, hd, bits, bits]
  cases ha : r.branch l <;> cases hc : h.branch l
  · exact (hb (hc.trans ha.symm)).elim
  · refine ⟨4, Or.inr (Or.inl (Or.inl rfl)), ?_⟩
    simp only [bit, Bool.not_false, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
    decide +kernel
  · refine ⟨-4, Or.inr (Or.inl (Or.inr rfl)), ?_⟩
    simp only [bit, Bool.not_true, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
    decide +kernel
  · exact (hb (hc.trans ha.symm)).elim

theorem off_step_other (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)) :
    (h.branch l = r.branch l →
      h.index (l + 1) = r.sibling l ∧ h.index (l + 1) ≠ r.index (l + 1) ∧
        h.sibling l ≠ r.sibling l ∧
        ∃ u : ℤ, reset false u ∧ delta h r (l + 1) = u % (RING_M : ℤ)) ∧
    (h.branch l ≠ r.branch l →
      h.sibling l = r.sibling l ∧ h.index (l + 1) ≠ r.index (l + 1) ∧
        h.index (l + 1) ≠ r.sibling l ∧
        ∃ u : ℤ, reset true u ∧ delta h r (l + 1) = u % (RING_M : ℤ)) :=
  ⟨off_step_other_same h r l hd, off_step_other_diff h r l hd⟩

/-! ### 3. Exact Two-Sided Pointwise Hazard Sandwich (`pwLoQ`, `pwLo_sandwich`) and Pure-`PathID` Reduction -/

/-- Exact pointwise lower bound `pwLoQ d` matching `max(0, floorRate d - lost false d d)`
for `d ≤ 14` (`0` for `d ≤ 11`, exact dyadics `1/4096, 3/8192, 7/16384` for `d = 12, 13, 14`)
and `champHazardParams.hLoFAR` for `d ≥ 15`. -/
def pwLoQ (d : ℕ) : GateC.Renewal.Q :=
  if d ≤ 11 then GateC.Renewal.Q.zero
  else if d = 12 then GateC.Renewal.Q.mkQ 1 4096 (by decide)
  else if d = 13 then GateC.Renewal.Q.mkQ 3 8192 (by decide)
  else if d = 14 then GateC.Renewal.Q.mkQ 7 16384 (by decide)
  else champHazardParams.hLoFAR

private theorem rate_zero : rate GateC.Renewal.Q.zero = 0 := by
  simp [rate, GateC.Renewal.Q.zero, GateC.Renewal.Q.ofNat]

theorem pwLoQ_nonneg (d : ℕ) : GateC.Renewal.Q.le GateC.Renewal.Q.zero (pwLoQ d) := by
  unfold pwLoQ
  split_ifs <;> decide

theorem pwLoQ_rate_nonneg (d : ℕ) : 0 ≤ rate (pwLoQ d) := by
  simpa only [rate_zero] using rate_mono (pwLoQ_nonneg d)

theorem hLoFAR_le_pwLoQ {d : ℕ} (hd : 14 ≤ d) :
    GateC.Renewal.Q.le champHazardParams.hLoFAR (pwLoQ d) := by
  unfold pwLoQ
  have h1 : ¬ d ≤ 11 := by omega
  have h2 : d ≠ 12 := by omega
  have h3 : d ≠ 13 := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  split_ifs <;> decide

theorem pwLoQ_le_realHazard (wide : Bool) (d : ℕ) :
    GateC.Renewal.Q.le (pwLoQ d) (realHazard champHazardParams (age wide d)) := by
  by_cases h15 : 15 ≤ d
  · have hpw : pwLoQ d = champHazardParams.hLoFAR := by
      unfold pwLoQ
      have h1 : ¬ d ≤ 11 := by omega
      have h2 : d ≠ 12 := by omega
      have h3 : d ≠ 13 := by omega
      have h4 : d ≠ 14 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
    have hrh : realHazard champHazardParams (age wide d) = champHazardParams.hFAR := by
      cases wide <;> simp only [age, Bool.false_eq_true, if_false, if_true, realHazard] <;>
        split_ifs <;> first | omega | rfl
    rw [hpw, hrh]
    exact champHazardParams.hLo_le
  · have hsmall : ∀ b : Bool, ∀ k < 15,
        GateC.Renewal.Q.le (pwLoQ k) (realHazard champHazardParams (age b k)) := by
      decide +kernel
    exact hsmall wide d (by omega)

theorem pwLo_numeric (wide : Bool) : ∀ d < 39,
    rate (pwLoQ d) + lost wide d d ≤ floorRate d := by
  intro d hD
  by_cases h15 : 15 ≤ d
  · have hpw : pwLoQ d = champHazardParams.hLoFAR := by
      unfold pwLoQ
      have h1 : ¬ d ≤ 11 := by omega
      have h2 : d ≠ 12 := by omega
      have h3 : d ≠ 13 := by omega
      have h4 : d ≠ 14 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
    rw [hpw]
    exact far_numeric wide d hD h15
  · have hsmall : ∀ b : Bool, ∀ k < 15,
        rate (pwLoQ k) + lost b k k ≤ floorRate k := by
      decide +kernel
    exact hsmall wide d (by omega)

theorem pwLo_lower (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 39) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y) :
    Pr[alive p r l d u | draws1] * qE (rate (pwLoQ d)) ≤
      Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | draws1] := by
  refine (mul_le_mul' probEvent_le_one le_rfl).trans ?_
  rw [one_mul]
  apply ENNReal.le_of_add_le_add_right (show qE (lost wide d d) ≠ ∞ from ENNReal.ofReal_ne_top)
  rw [← qE_add (pwLoQ_rate_nonneg d) (lost_nn wide d d)]
  have ha : qE (floorRate d) ≤ Pr[atTarget p r l d u y | draws1] := by
    rw [floorRate, qE_div _ (Nat.two_pow_pos _), Nat.cast_pow, Nat.cast_ofNat]
    exact (walk_sandwich p r l d hl u y).1
  refine ((qE_mono (pwLo_numeric wide d hD)).trans ha).trans ?_
  let E := fun a => alive p r l d u a ∧ atTarget p r l d u y a
  let F := fun a => atTarget p r l d u y a ∧ ¬ alive p r l d u a
  refine le_trans ?_ ((probEvent_or_le draws1 E F).trans
    (add_le_add le_rfl (lost_bound p r hl hu hy d le_rfl)))
  exact probEvent_mono fun a _ h => by
    by_cases he : alive p r l d u a
    · exact .inl ⟨he, h⟩
    · exact .inr ⟨h, he⟩

theorem q_sub_nonneg_of_le {a b : GateC.Renewal.Q} (h : GateC.Renewal.Q.le a b) :
    GateC.Renewal.Q.le GateC.Renewal.Q.zero (GateC.Renewal.Q.sub b a) := by
  unfold GateC.Renewal.Q.le GateC.Renewal.Q.zero GateC.Renewal.Q.ofNat GateC.Renewal.Q.sub at *
  simp only [Int.natCast_one, mul_one] at *
  omega

/-- General two-sided hazard sandwich for ANY `wide : Bool` and ALL `d < 39`. -/
theorem pwLo_sandwich_any (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 39) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y) :
    ∃ z : GateC.Renewal.Q,
      Pr[alive p r l d u | draws1] * qE (rate z) =
        Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | draws1] ∧
      GateC.Renewal.Q.le (pwLoQ d) z ∧
      GateC.Renewal.Q.le z (realHazard champHazardParams (age wide d)) := by
  have hs : 0 < Pr[alive p r l d u | draws1] := positive_survival p r hl hD hu
  have ht : Pr[alive p r l d u | draws1] ≠ ∞ :=
    ne_of_lt (probEvent_le_one.trans_lt ENNReal.one_lt_top)
  obtain ⟨z, hz, he⟩ := exact_ratio _ (fun a => alive p r l d u a ∧ atTarget p r l d u y a) hs
  have he' : Pr[alive p r l d u | draws1] * qE (rate z) =
      Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | draws1] := he
  have hlo := pwLo_lower p r hl hD hu hy
  have hhi : Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | draws1] ≤
      Pr[alive p r l d u | draws1] * qE (rate (realHazard champHazardParams (age wide d))) :=
    conditional_hit p r hl hD hu hy
  rw [← he'] at hlo hhi
  have hrh_nn : 0 ≤ rate (realHazard champHazardParams (age wide d)) := by
    simpa only [rate_zero] using rate_mono (realHazard_bounds champHazardParams (age wide d)).1
  have lo := rate_le hz ((ENNReal.mul_le_mul_iff_right hs.ne' ht).mp hlo)
  have hi := rate_le hrh_nn ((ENNReal.mul_le_mul_iff_right hs.ne' ht).mp hhi)
  exact ⟨z, he', lo, hi⟩

/-- Exact two-sided hazard sandwich for `wide = false` (`rC2 d`) across ALL `d < 39`
(in particular `10 ≤ d < 39`, covering `d = 11, 12, 13, 14` and generalizing `far_sandwich`). -/
theorem pwLo_sandwich (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 39) {u y : ℤ}
    (hu : reset false u) (hy : targets y) :
    ∃ z : GateC.Renewal.Q,
      Pr[alive p r l d u | draws1] * qE (rate z) =
        Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | draws1] ∧
      GateC.Renewal.Q.le (pwLoQ d) z ∧
      GateC.Renewal.Q.le z (realHazard champHazardParams (.rC2 d)) :=
  pwLo_sandwich_any p r hl hD hu hy

/-! #### Pure-`PathID` reduction of `draws1`, `atTarget`, `alive`, and `splitRank` -/

instance : NeZero (2 ^ 50) := ⟨(Nat.two_pow_pos 50).ne'⟩

def pathDraws : ProbComp PathID := $ᵗ PathID

def atTargetPath (p : Pos) (r : Route) (l d : ℕ) (u y : ℤ) (a : PathID) : Prop :=
  advance l d u (pathOf p a) r = y % (RING_M : ℤ)

def alivePath (p : Pos) (r : Route) (l d : ℕ) (u : ℤ) (a : PathID) : Prop :=
  ∀ j < d, ¬ (atTargetPath p r l j u (-1) a ∨ atTargetPath p r l j u 1 a)

theorem pathBit_packChoices (p : Pos) (a : PathID) (z : DepthID) (i : ℕ) :
    pathBit (Route.ofRank p (packChoices a z)) i = pathBit (pathOf p a) i := by
  obtain ⟨hb, hr⟩ := paths_same p a z
  cases i with
  | zero => simp only [pathBit, hr]
  | succ j => simp only [pathBit, bits, hb]

theorem window_packChoices (p : Pos) (a : PathID) (z : DepthID) (n d : ℕ) :
    window n d (Route.ofRank p (packChoices a z)) = window n d (pathOf p a) := by
  funext i
  exact pathBit_packChoices p a z (n + i.val)

theorem code_packChoices (p : Pos) (a : PathID) (z : DepthID) (n d : ℕ) :
    code n d (Route.ofRank p (packChoices a z)) = code n d (pathOf p a) := by
  apply Fin.ext
  simp only [code, window_packChoices]

theorem advance_packChoices (p : Pos) (r : Route) (l d : ℕ) (u : ℤ) (a : PathID) (z : DepthID) :
    advance l d u (Route.ofRank p (packChoices a z)) r = advance l d u (pathOf p a) r := by
  simp only [advance, window_packChoices]

theorem atTarget_packChoices (p : Pos) (r : Route) (l d : ℕ) (u y : ℤ)
    (a : PathID) (z : DepthID) :
    atTarget p r l d u y (packChoices a z) ↔ atTargetPath p r l d u y a := by
  simp only [atTarget, atTargetPath, advance_packChoices]

theorem alive_packChoices (p : Pos) (r : Route) (l d : ℕ) (u : ℤ)
    (a : PathID) (z : DepthID) :
    alive p r l d u (packChoices a z) ↔ alivePath p r l d u a := by
  simp only [alive, alivePath, atTarget_packChoices]

theorem card_filter_packChoices {Q : Fin routes → Prop} {P : PathID → Prop}
    [DecidablePred Q] [DecidablePred P]
    (h : ∀ a z, Q (packChoices a z) ↔ P a) :
    (Finset.univ.filter Q).card = (Finset.univ.filter P).card * rankCount ^ 10 := by
  let e : PathID × DepthID ≃ Fin routes := Equiv.ofBijective _ choice_bijective
  rw [Finset.card_filter, ← e.sum_comp (fun x => if Q x then (1 : ℕ) else 0),
    Fintype.sum_prod_type]
  have hsum : ∀ a : PathID,
      (∑ z : DepthID, if Q (e (a, z)) then (1 : ℕ) else 0) =
        (if P a then 1 else 0) * rankCount ^ 10 := by
    intro a
    have heq : ∀ z : DepthID, (if Q (e (a, z)) then (1 : ℕ) else 0) = if P a then 1 else 0 :=
      fun z => if_congr (h a z) rfl rfl
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  simp only [hsum, ← Finset.sum_mul, ← Finset.card_filter]

theorem probEvent_pathDraws_eq_card (P : PathID → Prop) [DecidablePred P] :
    Pr[P | pathDraws] = ((Finset.univ.filter P).card : ENNReal) / (2 ^ 50 : ENNReal) := by
  rw [pathDraws, probEvent_uniformSample, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem probEvent_pathDraws_eq_qE (P : PathID → Prop) [DecidablePred P] :
    Pr[P | pathDraws] = qE (((Finset.univ.filter P).card : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) := by
  rw [probEvent_pathDraws_eq_card, qE_div _ (Nat.two_pow_pos 50), Nat.cast_pow, Nat.cast_ofNat]

theorem probEvent_draws1_eq_pathDraws {Q : Fin routes → Prop} {P : PathID → Prop}
    (h : ∀ a z, Q (packChoices a z) ↔ P a) :
    Pr[Q | draws1] = Pr[P | pathDraws] := by
  classical
  have hrc_pos : (0 : ℕ) < rankCount ^ 10 := pow_pos (by decide : 0 < rankCount) 10
  rw [draws1, probEvent_uniformSample, Fintype.card_fin, card_filter_packChoices h,
    probEvent_pathDraws_eq_card]
  have hroutes : (routes : ENNReal) = (2 ^ 50 : ENNReal) * ((rankCount ^ 10 : ℕ) : ENNReal) := by
    unfold routes
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_mul, hroutes,
    ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hrc_pos.ne') (ENNReal.natCast_ne_top _)]

theorem probEvent_atTarget_eq_path (p : Pos) (r : Route) (l d : ℕ) (u y : ℤ) :
    Pr[atTarget p r l d u y | draws1] = Pr[atTargetPath p r l d u y | pathDraws] :=
  probEvent_draws1_eq_pathDraws (atTarget_packChoices p r l d u y)

theorem probEvent_alive_eq_path (p : Pos) (r : Route) (l d : ℕ) (u : ℤ) :
    Pr[alive p r l d u | draws1] = Pr[alivePath p r l d u | pathDraws] :=
  probEvent_draws1_eq_pathDraws (alive_packChoices p r l d u)

theorem probEvent_alive_and_atTarget_eq_path (p : Pos) (r : Route) (l d : ℕ) (u y : ℤ) :
    Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | draws1] =
      Pr[fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a | pathDraws] :=
  probEvent_draws1_eq_pathDraws fun a z =>
    and_congr (alive_packChoices p r l d u a z) (atTarget_packChoices p r l d u y a z)

theorem pwLo_sandwich_any_path (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 39) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y) :
    ∃ z : GateC.Renewal.Q,
      Pr[alivePath p r l d u | pathDraws] * qE (rate z) =
        Pr[fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a | pathDraws] ∧
      GateC.Renewal.Q.le (pwLoQ d) z ∧
      GateC.Renewal.Q.le z (realHazard champHazardParams (age wide d)) := by
  obtain ⟨z, he, hlo, hhi⟩ := pwLo_sandwich_any p r hl hD hu hy
  rw [probEvent_alive_eq_path, probEvent_alive_and_atTarget_eq_path] at he
  exact ⟨z, he, hlo, hhi⟩

theorem pwLo_sandwich_path (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 39) {u y : ℤ}
    (hu : reset false u) (hy : targets y) :
    ∃ z : GateC.Renewal.Q,
      Pr[alivePath p r l d u | pathDraws] * qE (rate z) =
        Pr[fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a | pathDraws] ∧
      GateC.Renewal.Q.le (pwLoQ d) z ∧
      GateC.Renewal.Q.le z (realHazard champHazardParams (.rC2 d)) :=
  pwLo_sandwich_any_path p r hl hD hu hy

theorem pwLo_sandwich_card (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 39) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y)
    [DecidablePred (alivePath p r l d u)]
    [DecidablePred (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a)] :
    ∃ z : GateC.Renewal.Q,
      ((Finset.univ.filter (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a)).card : ℚ) =
        ((Finset.univ.filter (alivePath p r l d u)).card : ℚ) * rate z ∧
      GateC.Renewal.Q.le (pwLoQ d) z ∧
      GateC.Renewal.Q.le z (realHazard champHazardParams (age wide d)) := by
  obtain ⟨z, he, hlo, hhi⟩ := pwLo_sandwich_any_path p r hl hD hu hy
  have hz_nn : 0 ≤ rate z := (pwLoQ_rate_nonneg d).trans (rate_mono hlo)
  have h1_nn : 0 ≤ ((Finset.univ.filter (alivePath p r l d u)).card : ℚ) / ((2 ^ 50 : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2_nn : 0 ≤
      ((Finset.univ.filter (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a)).card : ℚ) /
        ((2 ^ 50 : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [probEvent_pathDraws_eq_qE (alivePath p r l d u),
    probEvent_pathDraws_eq_qE (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a),
    ← qE_mul h1_nn] at he
  have hreal :
      ((((Finset.univ.filter (alivePath p r l d u)).card : ℚ) / ((2 ^ 50 : ℕ) : ℚ) * rate z : ℚ) : ℝ) =
      ((((Finset.univ.filter (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a)).card : ℚ) /
        ((2 ^ 50 : ℕ) : ℚ) : ℚ) : ℝ) :=
    (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr (mul_nonneg h1_nn hz_nn))
      (Rat.cast_nonneg.mpr h2_nn)).mp he
  have hq :
      ((Finset.univ.filter (alivePath p r l d u)).card : ℚ) / ((2 ^ 50 : ℕ) : ℚ) * rate z =
      ((Finset.univ.filter (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a)).card : ℚ) /
        ((2 ^ 50 : ℕ) : ℚ) :=
    Rat.cast_inj.mp hreal
  have h250 : ((2 ^ 50 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos 50).ne'
  refine ⟨z, ?_, hlo, hhi⟩
  have hmul := congrArg (· * ((2 ^ 50 : ℕ) : ℚ)) hq
  rw [div_mul_cancel₀ _ h250] at hmul
  rw [mul_right_comm, div_mul_cancel₀ _ h250] at hmul
  exact hmul.symm

/-- Pure-`PathID` window splitting (`Fin (2^50) ≃ Fin (2^d) × (Fin (2^n) × Fin (2^(50-(n+d))))`). -/
abbrev OutsidePath (n d : ℕ) := Fin (2 ^ n) × Fin (2 ^ (50 - (n + d)))

theorem pathBit_pathOf (p : Pos) (a : PathID) {i : ℕ} (hi : i < 50) :
    pathBit (pathOf p a) i = bit (a.val.testBit i) := by
  have h := pathBit_rank p (packChoices a 0) hi
  have hv : (packChoices a 0).val = a.val := by
    simp [packChoices]
  simpa only [pathOf, hv] using h

def splitRankPath (p : Pos) (n d : ℕ) (h : n + d ≤ 50) (a : PathID) :
    Fin (2 ^ d) × OutsidePath n d :=
  (code n d (pathOf p a),
    ⟨a.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
    ⟨a.val / 2 ^ (n + d), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (by rw [← pow_add, Nat.sub_add_cancel h]; exact a.isLt)⟩)

theorem outsidePath_mul {n d : ℕ} (h : n + d ≤ 50) :
    2 ^ 50 = 2 ^ d * Fintype.card (OutsidePath n d) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_assoc, ← pow_add, ← pow_add]
  congr 1
  omega

theorem splitRankPath_bijective (p : Pos) {n d : ℕ} (h : n + d ≤ 50) :
    Function.Bijective (splitRankPath p n d h) := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  refine ⟨?_, outsidePath_mul h⟩
  intro a b e
  have lo : a.val % 2 ^ n = b.val % 2 ^ n := congrArg (fun x => x.2.1.val) e
  have hi : a.val / 2 ^ (n + d) = b.val / 2 ^ (n + d) := congrArg (fun x => x.2.2.val) e
  have mid : window n d (pathOf p a) = window n d (pathOf p b) :=
    bits_inj d (congrArg (fun x => x.1.val) e)
  have hm : a.val / 2 ^ n % 2 ^ d = b.val / 2 ^ n % 2 ^ d := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_div_two_pow, Nat.add_comm i n]
    by_cases hlt : i < d
    · have he := congrFun mid ⟨i, hlt⟩
      unfold window at he
      dsimp only at he
      rw [pathBit_pathOf _ _ (by omega), pathBit_pathOf _ _ (by omega)] at he
      cases ha : a.val.testBit (n + i) <;> cases hb : b.val.testBit (n + i) <;>
        simp [ha, hb, bit] at he ⊢
    · simp [hlt]
  have e' : a.val / 2 ^ n = b.val / 2 ^ n := by
    have ht := Nat.mod_add_div (a.val / 2 ^ n) (2 ^ d)
    rw [hm, Nat.div_div_eq_div_mul, ← pow_add, hi, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mod_add_div] at ht
    exact ht.symm
  apply Fin.ext
  have ht := Nat.mod_add_div a.val (2 ^ n)
  rw [lo, e', Nat.mod_add_div] at ht
  exact ht.symm

theorem count_window_path (p : Pos) {n d : ℕ} (h : n + d ≤ 50)
    (P : ℕ → Bool) (E : Finset (OutsidePath n d)) :
    (Finset.univ.filter fun a : PathID =>
      P (code n d (pathOf p a)).val = true ∧ (splitRankPath p n d h a).2 ∈ E).card =
      ((List.range (2 ^ d)).filter P).length * E.card := by
  let A := ((List.range (2 ^ d)).filter P).toFinset
  have hx : A.card = ((List.range (2 ^ d)).filter P).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [← hx, ← Finset.card_product]
  refine Finset.card_bij
    (fun a _ => ((splitRankPath p n d h a).1.val, (splitRankPath p n d h a).2)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨_, hP, hE⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (splitRankPath p n d h a).1.isLt, hP⟩), hE⟩
  · intro a _ b _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact (splitRankPath_bijective p h).1 (Prod.ext (Fin.ext h₁) h₂)
  · rintro ⟨i, e⟩ hi
    obtain ⟨hi, he⟩ := Finset.mem_product.mp hi
    obtain ⟨hr, hp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    obtain ⟨a, ha⟩ := (splitRankPath_bijective p h).2 (⟨i, List.mem_range.mp hr⟩, e)
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change P (splitRankPath p n d h a).1.val = true ∧ _
      rw [ha]
      exact ⟨hp, he⟩
    · rw [ha]

theorem independent_window_path (p : Pos) {n d : ℕ} (hl : n + d ≤ 50)
    (P : PathID → Prop) (Q : ℕ → Bool)
    (hp : ∀ a b, (splitRankPath p n d hl a).2 = (splitRankPath p n d hl b).2 → P a → P b) :
    Pr[fun a => Q (code n d (pathOf p a)).val = true ∧ P a | pathDraws] =
      (((List.range (2 ^ d)).filter Q).length : ENNReal) / 2 ^ d * Pr[P | pathDraws] := by
  classical
  let E : Finset (OutsidePath n d) :=
    (Finset.univ.filter P).image fun a => (splitRankPath p n d hl a).2
  have he (a : PathID) : (splitRankPath p n d hl a).2 ∈ E ↔ P a := by
    constructor
    · intro ha
      obtain ⟨b, hb, e⟩ := Finset.mem_image.mp ha
      exact hp b a e (Finset.mem_filter.mp hb).2
    · intro ha
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hc := count_window_path p hl Q E
  have hm := count_window_path p hl (fun _ => true) E
  simp only [he] at hc
  simp only [he, true_and, List.filter_true, List.length_range] at hm
  rw [probEvent_pathDraws_eq_card, probEvent_pathDraws_eq_card, hc, hm, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, ← mul_assoc,
    ENNReal.div_mul_cancel (by positivity) (by finiteness)]

/-! ### 4. Clean `PathID` Prefix/Suffix Bit Splitting (`splitPath`) -/

/-- Exact prefix/suffix bit splitting `a ↦ (a % 2^L, a / 2^L)` on `PathID := Fin (2^50)`. -/
def splitPath (L : ℕ) (hL : L ≤ 50) : PathID ≃ Fin (2 ^ L) × Fin (2 ^ (50 - L)) where
  toFun a :=
    (⟨a.val % 2 ^ L, Nat.mod_lt _ (Nat.two_pow_pos L)⟩,
     ⟨a.val / 2 ^ L, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)).mpr
       (by rw [← pow_add, Nat.sub_add_cancel hL]; exact a.isLt)⟩)
  invFun xy :=
    ⟨xy.1.val + 2 ^ L * xy.2.val, by
      have h1 : xy.1.val < 2 ^ L := xy.1.isLt
      have h2 : xy.2.val + 1 ≤ 2 ^ (50 - L) := xy.2.isLt
      have h3 : 2 ^ L * (xy.2.val + 1) ≤ 2 ^ 50 := by
        calc 2 ^ L * (xy.2.val + 1)
            ≤ 2 ^ L * 2 ^ (50 - L) := Nat.mul_le_mul_left (2 ^ L) h2
          _ = 2 ^ (L + (50 - L)) := (pow_add 2 L (50 - L)).symm
          _ = 2 ^ 50 := by rw [Nat.add_sub_of_le hL]
      rw [Nat.mul_succ] at h3
      omega⟩
  left_inv a := Fin.ext (Nat.mod_add_div a.val (2 ^ L))
  right_inv xy := by
    apply Prod.ext <;> apply Fin.ext
    · exact (Nat.add_mul_mod_self_left xy.1.val (2 ^ L) xy.2.val).trans (Nat.mod_eq_of_lt xy.1.isLt)
    · change (xy.1.val + 2 ^ L * xy.2.val) / 2 ^ L = xy.2.val
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt xy.1.isLt, Nat.zero_add]

theorem splitPath_bijective (L : ℕ) (hL : L ≤ 50) : Function.Bijective (splitPath L hL) :=
  (splitPath L hL).bijective

theorem pathBit_pathOf_prefix (p : Pos) (L : ℕ) (hL : L ≤ 50) (a : PathID)
    {i : ℕ} (hi : i < L) :
    pathBit (pathOf p a) i = bit ((splitPath L hL a).1.val.testBit i) := by
  rw [pathBit_pathOf p a (by omega)]
  change bit (a.val.testBit i) = bit ((a.val % 2 ^ L).testBit i)
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

theorem pathBit_pathOf_suffix (p : Pos) (L : ℕ) (hL : L ≤ 50) (a : PathID)
    {i : ℕ} (hLo : L ≤ i) (hHi : i < 50) :
    pathBit (pathOf p a) i = bit ((splitPath L hL a).2.val.testBit (i - L)) := by
  rw [pathBit_pathOf p a hHi]
  change bit (a.val.testBit i) = bit ((a.val / 2 ^ L).testBit (i - L))
  rw [Nat.testBit_div_two_pow]
  congr 2
  omega

theorem pathBit_pathOf_ge50 (p : Pos) (a : PathID) {i : ℕ} (hi : 50 ≤ i) :
    pathBit (pathOf p a) i = bit false := by
  cases i with
  | zero => omega
  | succ j =>
    simp only [pathBit, bits, pathOf, Route.ofRank, decide_eq_false (show ¬ j < 49 by omega),
      Bool.false_and]

theorem pathBit_depends_prefix (p : Pos) (L : ℕ) (hL : L ≤ 50) {a b : PathID}
    (he : (splitPath L hL a).1 = (splitPath L hL b).1) {i : ℕ} (hi : i < L) :
    pathBit (pathOf p a) i = pathBit (pathOf p b) i := by
  rw [pathBit_pathOf_prefix p L hL a hi, pathBit_pathOf_prefix p L hL b hi, he]

theorem pathBit_depends_suffix (p : Pos) (L : ℕ) (hL : L ≤ 50) {a b : PathID}
    (he : (splitPath L hL a).2 = (splitPath L hL b).2) {i : ℕ} (hi : L ≤ i) :
    pathBit (pathOf p a) i = pathBit (pathOf p b) i := by
  by_cases h50 : i < 50
  · rw [pathBit_pathOf_suffix p L hL a hi h50, pathBit_pathOf_suffix p L hL b hi h50, he]
  · rw [pathBit_pathOf_ge50 p a (by omega), pathBit_pathOf_ge50 p b (by omega)]

theorem pathOf_root_depends_prefix (p : Pos) (L : ℕ) (hL : L ≤ 50) (h1 : 1 ≤ L)
    {a b : PathID} (he : (splitPath L hL a).1 = (splitPath L hL b).1) :
    (pathOf p a).root = (pathOf p b).root :=
  bit_inj (pathBit_depends_prefix p L hL he (i := 0) (by omega))

theorem pathOf_branch_depends_prefix (p : Pos) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).1 = (splitPath L hL b).1)
    {l : ℕ} (hl : l + 1 < L) :
    (pathOf p a).branch l = (pathOf p b).branch l :=
  bit_inj (pathBit_depends_prefix p L hL he hl)

theorem pathOf_branch_depends_suffix (p : Pos) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).2 = (splitPath L hL b).2)
    {l : ℕ} (hl : L ≤ l + 1) :
    (pathOf p a).branch l = (pathOf p b).branch l :=
  bit_inj (pathBit_depends_suffix p L hL he hl)

/-- For any `l < L`, `(pathOf p a).index l` depends ONLY on the `L`-bit prefix `(splitPath L hL a).1`.
In particular `index 0` depends only on `L ≥ 1`, and `index (l + 1)` depends only on `l + 1 < L`. -/
theorem pathOf_index_depends_prefix (p : Pos) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).1 = (splitPath L hL b).1)
    {l : ℕ} (hl : l < L) :
    (pathOf p a).index l = (pathOf p b).index l := by
  induction l with
  | zero =>
    rw [Route.index, Route.index, pathOf_root_depends_prefix p L hL (by omega) he]
  | succ k ih =>
    rw [Route.index, Route.index, ih (by omega), pathOf_branch_depends_prefix p L hL he hl]

theorem pathOf_sibling_depends_prefix (p : Pos) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).1 = (splitPath L hL b).1)
    {l : ℕ} (hl : l + 1 < L) :
    (pathOf p a).sibling l = (pathOf p b).sibling l := by
  rw [Route.sibling, Route.sibling,
    pathOf_index_depends_prefix p L hL he (by omega),
    pathOf_branch_depends_prefix p L hL he hl]

/-- Combined step-`l` prefix dependence: for `l + 1 < L`, both `(pathOf p a).index (l + 1)`
and `(pathOf p a).sibling l` depend ONLY on `(splitPath L hL a).1`. -/
theorem pathOf_step_depends_prefix (p : Pos) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).1 = (splitPath L hL b).1)
    {l : ℕ} (hl : l + 1 < L) :
    (pathOf p a).index (l + 1) = (pathOf p b).index (l + 1) ∧
    (pathOf p a).sibling l = (pathOf p b).sibling l :=
  ⟨pathOf_index_depends_prefix p L hL he hl, pathOf_sibling_depends_prefix p L hL he hl⟩

theorem pathOf_delta_depends_prefix (p : Pos) (r : Route) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).1 = (splitPath L hL b).1)
    {l : ℕ} (hl : l < L) :
    delta (pathOf p a) r l = delta (pathOf p b) r l := by
  rw [delta_pos, delta_pos, pathOf_index_depends_prefix p L hL he hl]

theorem pathOf_window_depends_suffix (p : Pos) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).2 = (splitPath L hL b).2)
    {n d : ℕ} (hn : L ≤ n) :
    window n d (pathOf p a) = window n d (pathOf p b) := by
  funext i
  exact pathBit_depends_suffix p L hL he (by omega)

theorem pathOf_advance_depends_suffix (p : Pos) (r : Route) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).2 = (splitPath L hL b).2)
    {l d : ℕ} (hl : L ≤ l + 1) (u : ℤ) :
    advance l d u (pathOf p a) r = advance l d u (pathOf p b) r := by
  simp only [advance, pathOf_window_depends_suffix p L hL he hl]

theorem atTargetPath_depends_suffix (p : Pos) (r : Route) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).2 = (splitPath L hL b).2)
    {l d : ℕ} (hl : L ≤ l + 1) (u y : ℤ) :
    atTargetPath p r l d u y a ↔ atTargetPath p r l d u y b := by
  simp only [atTargetPath, pathOf_advance_depends_suffix p r L hL he hl u]

theorem alivePath_depends_suffix (p : Pos) (r : Route) (L : ℕ) (hL : L ≤ 50)
    {a b : PathID} (he : (splitPath L hL a).2 = (splitPath L hL b).2)
    {l d : ℕ} (hl : L ≤ l + 1) (u : ℤ) :
    alivePath p r l d u a ↔ alivePath p r l d u b := by
  refine forall_congr' fun j => forall_congr' fun _ => not_congr ?_
  exact or_congr (atTargetPath_depends_suffix p r L hL he hl u (-1))
    (atTargetPath_depends_suffix p r L hL he hl u 1)

/-! #### Prefix/Suffix Factorization and Conditioned Renewal Sandwich on `PathID` -/

theorem splitPath_card_mul (L : ℕ) (hL : L ≤ 50)
    (P Q : PathID → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ a b, (splitPath L hL a).1 = (splitPath L hL b).1 → (P a ↔ P b))
    (hQ : ∀ a b, (splitPath L hL a).2 = (splitPath L hL b).2 → (Q a ↔ Q b)) :
    (Finset.univ.filter fun a => P a ∧ Q a).card * 2 ^ 50 =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  let z1 : Fin (2 ^ L) := ⟨0, Nat.two_pow_pos L⟩
  let z2 : Fin (2 ^ (50 - L)) := ⟨0, Nat.two_pow_pos (50 - L)⟩
  let P' : Fin (2 ^ L) → Prop := fun x => P ((splitPath L hL).symm (x, z2))
  let Q' : Fin (2 ^ (50 - L)) → Prop := fun y => Q ((splitPath L hL).symm (z1, y))
  have : DecidablePred P' := fun x => inferInstanceAs (Decidable (P _))
  have : DecidablePred Q' := fun y => inferInstanceAs (Decidable (Q _))
  have hPiff (a : PathID) : P a ↔ P' (splitPath L hL a).1 := by
    refine hP a ((splitPath L hL).symm ((splitPath L hL a).1, z2)) ?_
    simp
  have hQiff (a : PathID) : Q a ↔ Q' (splitPath L hL a).2 := by
    refine hQ a ((splitPath L hL).symm (z1, (splitPath L hL a).2)) ?_
    simp
  have hcard (R : Fin (2 ^ L) → Prop) (S : Fin (2 ^ (50 - L)) → Prop)
      [DecidablePred R] [DecidablePred S] :
      (∑ a : PathID, if R (splitPath L hL a).1 ∧ S (splitPath L hL a).2 then (1 : ℕ) else 0) =
        (Finset.univ.filter R).card * (Finset.univ.filter S).card := by
    rw [← (splitPath L hL).symm.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ x : Fin (2 ^ L),
        (∑ y : Fin (2 ^ (50 - L)),
          if R (splitPath L hL ((splitPath L hL).symm (x, y))).1 ∧
             S (splitPath L hL ((splitPath L hL).symm (x, y))).2 then (1 : ℕ) else 0) =
        (if R x then 1 else 0) * (Finset.univ.filter S).card := by
      intro x
      simp only [Equiv.apply_symm_apply]
      by_cases hx : R x
      · simp only [hx, true_and, ↓reduceIte, one_mul, Finset.card_filter]
      · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero, zero_mul]
    simp only [hstep, ← Finset.sum_mul, ← Finset.card_filter]
  have hPQ : (Finset.univ.filter fun a => P a ∧ Q a).card =
      (Finset.univ.filter P').card * (Finset.univ.filter Q').card := by
    rw [Finset.card_filter, ← hcard P' Q']
    refine Finset.sum_congr rfl fun a _ => if_congr (and_congr (hPiff a) (hQiff a)) rfl rfl
  have hPc : (Finset.univ.filter P).card = (Finset.univ.filter P').card * 2 ^ (50 - L) := by
    have h1 := hcard P' (fun _ => True)
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ,
      Fintype.card_fin] at h1
    rw [Finset.card_filter, ← h1]
    refine Finset.sum_congr rfl fun a _ => if_congr (by simp [hPiff a]) rfl rfl
  have hQc : (Finset.univ.filter Q).card = 2 ^ L * (Finset.univ.filter Q').card := by
    have h1 := hcard (fun _ => True) Q'
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ,
      Fintype.card_fin] at h1
    rw [Finset.card_filter, ← h1]
    refine Finset.sum_congr rfl fun a _ => if_congr (by simp [hQiff a]) rfl rfl
  rw [hPQ, hPc, hQc]
  have hpow : 2 ^ L * 2 ^ (50 - L) = 2 ^ 50 := by
    rw [← pow_add, Nat.add_sub_of_le hL]
  calc (Finset.univ.filter P').card * (Finset.univ.filter Q').card * 2 ^ 50
      = (Finset.univ.filter P').card * (Finset.univ.filter Q').card * (2 ^ L * 2 ^ (50 - L)) := by
          rw [hpow]
    _ = (Finset.univ.filter P').card * 2 ^ (50 - L) * (2 ^ L * (Finset.univ.filter Q').card) := by
          ring

theorem splitPath_indep (L : ℕ) (hL : L ≤ 50) (P Q : PathID → Prop)
    (hP : ∀ a b, (splitPath L hL a).1 = (splitPath L hL b).1 → (P a ↔ P b))
    (hQ : ∀ a b, (splitPath L hL a).2 = (splitPath L hL b).2 → (Q a ↔ Q b)) :
    Pr[fun a => P a ∧ Q a | pathDraws] = Pr[P | pathDraws] * Pr[Q | pathDraws] := by
  classical
  rw [probEvent_pathDraws_eq_card, probEvent_pathDraws_eq_card, probEvent_pathDraws_eq_card]
  have h50 : (2 ^ 50 : ENNReal) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
    exact Nat.cast_ne_zero.mpr (Nat.two_pow_pos 50).ne'
  have htop : (2 ^ 50 : ENNReal) ≠ ∞ := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
    exact ENNReal.natCast_ne_top _
  have hmul := congrArg (fun n : ℕ => (n : ENNReal)) (splitPath_card_mul L hL P Q hP hQ)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hmul
  rw [← ENNReal.mul_div_mul_right _ _ h50 htop, hmul,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h50) (Or.inl htop), mul_mul_mul_comm]

theorem alivePath_iff_delta (p : Pos) (r : Route) (l d : ℕ) (u : ℤ) (a : PathID)
    (hu : delta (pathOf p a) r l = u % (RING_M : ℤ)) :
    alivePath p r l d u a ↔
      ∀ j < d, delta (pathOf p a) r (l + j) ≠ (-1 : ℤ) % (RING_M : ℤ) ∧
        delta (pathOf p a) r (l + j) ≠ (1 : ℤ) % (RING_M : ℤ) := by
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  have hadv : advance l j u (pathOf p a) r = delta (pathOf p a) r (l + j) := by
    rw [← advance_mod, ← hu, advance_eq]
  simp only [atTargetPath, hadv, not_or]

/-- Conditioned renewal hazard sandwich on `PathID`: for ANY prefix event `E` determined by
the first `l + 1` bits (root and `branch 0..l-1`) on which `delta (pathOf p a) r l = u % RING_M`,
the conditioned hit probability at offset `d` is sandwiched between `pwLoQ d` and
`realHazard champHazardParams (age wide d)`. -/
theorem conditional_pwLo_sandwich_path (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 39) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l = u % (RING_M : ℤ)) :
    ∃ z : GateC.Renewal.Q,
      Pr[fun a => E a ∧ alivePath p r l d u a | pathDraws] * qE (rate z) =
        Pr[fun a => E a ∧ alivePath p r l d u a ∧
          delta (pathOf p a) r (l + d) = y % (RING_M : ℤ) | pathDraws] ∧
      GateC.Renewal.Q.le (pwLoQ d) z ∧
      GateC.Renewal.Q.le z (realHazard champHazardParams (age wide d)) := by
  obtain ⟨z, he, hlo, hhi⟩ := pwLo_sandwich_any_path p r hl hD hu hy
  have h1 := splitPath_indep (l + 1) (by omega) E (alivePath p r l d u) hEpre
    (fun a b hab => alivePath_depends_suffix p r (l + 1) (by omega) hab le_rfl u)
  have h2 := splitPath_indep (l + 1) (by omega) E
    (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) hEpre
    (fun a b hab => and_congr
      (alivePath_depends_suffix p r (l + 1) (by omega) hab le_rfl u)
      (atTargetPath_depends_suffix p r (l + 1) (by omega) hab le_rfl u y))
  have heqv :
      (fun a => E a ∧ alivePath p r l d u a ∧ delta (pathOf p a) r (l + d) = y % (RING_M : ℤ)) =
      (fun a => E a ∧ alivePath p r l d u a ∧ atTargetPath p r l d u y a) := by
    funext a
    apply propext
    refine and_congr_right fun hEa => and_congr_right fun _ => ?_
    have hadv : advance l d u (pathOf p a) r = delta (pathOf p a) r (l + d) := by
      rw [← advance_mod, ← hEdel a hEa, advance_eq]
    simp only [atTargetPath, hadv]
  refine ⟨z, ?_, hlo, hhi⟩
  rw [heqv, h1, h2, mul_assoc, he]

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingle
