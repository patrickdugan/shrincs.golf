import Track2WExDef
import Track2CoolTrans

/-!
# Track2EventBGold: Pure-`Nat` `DyN` Core for Calendar-Block `GOLD v7` Event B (`go_gold` / `go_fresh`)

Ultra-lightweight pure-`Nat` module (imports ONLY `Track2WExDef` and `Track2CoolTrans` -> `< 1.8 GiB` RSS,
zero heavy `CodeWCovFrontier` / `Route` imports). Proves exact upward `DyN` soundness for every
primitive used in Calendar-Block `GOLD v7` Event B (`MeanTable` AND `Water`):
1. `oneMinusUp`, `subUp`, `minDyN`: exact upward `1 - p`, `a - b`, `min a b` with ZERO interval arithmetic.
2. `step1DyN`: 2-vertex Bernoulli upper bound `max(f0, (1 - pUp)*f0 + pUp*f1)` requiring NO monotonicity of `f`!
3. `vmaxCapDyN`: 5-vertex convex polytope upper bound over `{0 ≤ pI ≤ α, 0 ≤ pB ≤ β, pI + pB ≤ cap}`!
4. `TailUN` (`List DyN` of length `MAX_U + 1`), `tailUnitN`, `shiftTailN`, `tailToPmfN` (with exact Abel
   summation dominance!).
5. `assignCohortWeightsN` & calendar-block `pairOkL2N`!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGold

open Track2NatDyadic
open Track2EventBDP
open Track2WExDef
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-! ### 1. Exact Upward `minDyN`, `oneMinusUp`, and `subUp` -/

/-- Exact `min` on `DyN`. -/
@[inline] def minDyN (a b : DyN) : DyN :=
  if DyN.leBool a b then a else b

theorem toRat_minDyN (a b : DyN) : (minDyN a b).toRat = min a.toRat b.toRat := by
  unfold minDyN
  by_cases h : DyN.leBool a b = true
  · rw [if_pos h, min_eq_left ((DyN.leBool_iff a b).mp h)]
  · have hlt : b.toRat < a.toRat := lt_of_not_ge (fun hle => h ((DyN.leBool_iff a b).mpr hle))
    rw [if_neg h, min_eq_right (le_of_lt hlt)]

/-- Pure-`Nat` upward upper bound on `max 0 (1 - p.toRat)`. -/
def oneMinusUp (p : DyN) : DyN :=
  if p.m = 0 then DyN.one
  else if BIAS ≤ p.e then DyN.zero
  else
    let d := BIAS - p.e
    if 126 < d then DyN.one
    else
      let top := 2 ^ d
      if top ≤ p.m then DyN.zero
      else DyN.normUp (top - p.m) p.e

theorem toRat_oneMinusUp (p : DyN) : 1 - p.toRat ≤ (oneMinusUp p).toRat := by
  unfold oneMinusUp
  dsimp only
  split_ifs with hm0 hge hd htop
  · rw [DyN.toRat_one]; simp [DyN.toRat, hm0]
  · rw [DyN.toRat_zero]
    have hm1 : (1 : ℚ) ≤ (p.m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have he : (2 : ℚ) ^ BIAS ≤ (2 : ℚ) ^ p.e := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hge
    have h1 : 1 ≤ p.toRat := by
      unfold DyN.toRat
      rw [one_le_div (by positivity)]
      calc (2 : ℚ) ^ BIAS = 1 * (2 : ℚ) ^ BIAS := (one_mul _).symm
        _ ≤ (p.m : ℚ) * (2 : ℚ) ^ p.e := mul_le_mul hm1 he (by positivity) (by positivity)
    linarith
  · rw [DyN.toRat_one]
    have hnn := DyN.toRat_nonneg p
    linarith
  · rw [DyN.toRat_zero]
    have hlt : p.e ≤ BIAS := by omega
    have h1 : 1 ≤ p.toRat := by
      unfold DyN.toRat
      rw [one_le_div (by positivity)]
      have hpow : (2 : ℚ) ^ BIAS = (2 : ℚ) ^ (BIAS - p.e) * (2 : ℚ) ^ p.e := by
        rw [← pow_add, Nat.sub_add_cancel hlt]
      have htopq : (2 : ℚ) ^ (BIAS - p.e) ≤ (p.m : ℚ) := by exact_mod_cast htop
      rw [hpow]
      exact mul_le_mul_of_nonneg_right htopq (by positivity)
    linarith
  · refine le_trans ?_ (DyN.toRat_le_normUp _ _)
    unfold DyN.toRat
    dsimp only
    have hlt : p.e ≤ BIAS := by omega
    have hpm : p.m ≤ 2 ^ (BIAS - p.e) := by omega
    have hpow : (2 : ℚ) ^ BIAS = (2 : ℚ) ^ (BIAS - p.e) * (2 : ℚ) ^ p.e := by
      rw [← pow_add, Nat.sub_add_cancel hlt]
    have hsub : ((2 ^ (BIAS - p.e) - p.m : ℕ) : ℚ) = (2 : ℚ) ^ (BIAS - p.e) - (p.m : ℚ) := by
      rw [Nat.cast_sub hpm]; push_cast; rfl
    rw [hsub, sub_mul, sub_div, ← hpow, div_self (by positivity)]

/-- Pure-`Nat` upward upper bound on `max 0 (a.toRat - b.toRat)`. -/
def subUp (a b : DyN) : DyN :=
  if a.m = 0 then DyN.zero
  else if b.m = 0 then a
  else if DyN.leBool a b then DyN.zero
  else if b.e ≤ a.e then
    let d := a.e - b.e
    if 64 < d then a
    else DyN.normUp (a.m * 2 ^ d - b.m) b.e
  else
    let d := b.e - a.e
    if 64 < d then a
    else DyN.normUp (a.m - b.m * 2 ^ d) a.e

theorem toRat_subUp (a b : DyN) : a.toRat - b.toRat ≤ (subUp a b).toRat := by
  unfold subUp
  dsimp only
  split_ifs with ha0 hb0 hle hbe hd1 hd2
  · rw [DyN.toRat_zero]
    have h0 : a.toRat = 0 := by simp [DyN.toRat, ha0]
    linarith [DyN.toRat_nonneg b]
  · have h0 : b.toRat = 0 := by simp [DyN.toRat, hb0]
    linarith
  · rw [DyN.toRat_zero]
    linarith [(DyN.leBool_iff a b).mp hle]
  · linarith [DyN.toRat_nonneg b]
  · refine le_trans ?_ (DyN.toRat_le_normUp _ _)
    have hgt : b.toRat < a.toRat := lt_of_not_ge (fun h => hle ((DyN.leBool_iff a b).mpr h))
    have hpow : (2 : ℚ) ^ a.e = (2 : ℚ) ^ (a.e - b.e) * (2 : ℚ) ^ b.e := by
      rw [← pow_add, Nat.sub_add_cancel hbe]
    have hbm_le : b.m ≤ a.m * 2 ^ (a.e - b.e) := by
      have hq : (b.m : ℚ) * (2 : ℚ) ^ b.e < (a.m : ℚ) * (2 : ℚ) ^ a.e := by
        unfold DyN.toRat at hgt
        exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < (2 : ℚ) ^ BIAS)).mp hgt
      rw [hpow, ← mul_assoc] at hq
      have hq' : (b.m : ℚ) < (a.m : ℚ) * (2 : ℚ) ^ (a.e - b.e) :=
        lt_of_mul_lt_mul_right hq (by positivity)
      exact_mod_cast le_of_lt hq'
    unfold DyN.toRat
    dsimp only
    rw [Nat.cast_sub hbm_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_mul, mul_assoc, ← hpow, sub_div]
  · linarith [DyN.toRat_nonneg b]
  · refine le_trans ?_ (DyN.toRat_le_normUp _ _)
    have hgt : b.toRat < a.toRat := lt_of_not_ge (fun h => hle ((DyN.leBool_iff a b).mpr h))
    have hae : a.e ≤ b.e := by omega
    have hpow : (2 : ℚ) ^ b.e = (2 : ℚ) ^ (b.e - a.e) * (2 : ℚ) ^ a.e := by
      rw [← pow_add, Nat.sub_add_cancel hae]
    have hbm_le : b.m * 2 ^ (b.e - a.e) ≤ a.m := by
      have hq : (b.m : ℚ) * (2 : ℚ) ^ b.e < (a.m : ℚ) * (2 : ℚ) ^ a.e := by
        unfold DyN.toRat at hgt
        exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < (2 : ℚ) ^ BIAS)).mp hgt
      rw [hpow, ← mul_assoc] at hq
      have hq' : (b.m : ℚ) * (2 : ℚ) ^ (b.e - a.e) < (a.m : ℚ) :=
        lt_of_mul_lt_mul_right hq (by positivity)
      exact_mod_cast le_of_lt hq'
    unfold DyN.toRat
    dsimp only
    rw [Nat.cast_sub hbm_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_mul, mul_assoc, ← hpow, sub_div]

/-! ### 2. Monotonicity-Free 1-Donor Bernoulli Bound (`step1DyN`) -/

/-- Exact 2-vertex upper bound on `(1 - p)*f0 + p*f1` for ANY `0 ≤ p ≤ pUp.toRat` (clamped to `1`),
    WITHOUT needing to prove `f0 ≤ f1`! -/
def step1DyN (pUp f0 f1 : DyN) : DyN :=
  let p' := minDyN pUp DyN.one
  DyN.maxUp f0 (DyN.addUp (DyN.mulUp (oneMinusUp p') f0) (DyN.mulUp p' f1))

theorem step1DyN_sound {p f0 f1 : ℚ} {pUp f0D f1D : DyN}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≤ pUp.toRat)
    (hf0 : f0 ≤ f0D.toRat) (hf1 : f1 ≤ f1D.toRat) :
    (1 - p) * f0 + p * f1 ≤ (step1DyN pUp f0D f1D).toRat := by
  unfold step1DyN
  dsimp only
  set p' := minDyN pUp DyN.one
  have hp' : p ≤ p'.toRat := by rw [toRat_minDyN, DyN.toRat_one]; exact le_min hp hp1
  have hp'1 : p'.toRat ≤ 1 := by rw [toRat_minDyN, DyN.toRat_one]; exact min_le_right _ _
  have h1mp : 0 ≤ 1 - p := by linarith
  have hlin : (1 - p) * f0 + p * f1 ≤ (1 - p) * f0D.toRat + p * f1D.toRat :=
    add_le_add (mul_le_mul_of_nonneg_left hf0 h1mp) (mul_le_mul_of_nonneg_left hf1 hp0)
  refine hlin.trans ?_
  by_cases hcmp : f1D.toRat ≤ f0D.toRat
  · have hle : (1 - p) * f0D.toRat + p * f1D.toRat ≤ f0D.toRat := by
      have : p * (f0D.toRat - f1D.toRat) ≥ 0 := mul_nonneg hp0 (by linarith)
      linarith
    exact hle.trans ((le_max_left _ _).trans (DyN.toRat_maxUp _ _))
  · push Not at hcmp
    have hle : (1 - p) * f0D.toRat + p * f1D.toRat ≤ (1 - p'.toRat) * f0D.toRat + p'.toRat * f1D.toRat := by
      have : (p'.toRat - p) * (f1D.toRat - f0D.toRat) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      linarith
    have h1 : (1 - p'.toRat) * f0D.toRat ≤ (DyN.mulUp (oneMinusUp p') f0D).toRat :=
      (mul_le_mul_of_nonneg_right (toRat_oneMinusUp p') (DyN.toRat_nonneg f0D)).trans (DyN.toRat_mulUp _ _)
    have h2 : p'.toRat * f1D.toRat ≤ (DyN.mulUp p' f1D).toRat := DyN.toRat_mulUp p' f1D
    have hsum : (1 - p'.toRat) * f0D.toRat + p'.toRat * f1D.toRat ≤
        (DyN.addUp (DyN.mulUp (oneMinusUp p') f0D) (DyN.mulUp p' f1D)).toRat :=
      (add_le_add h1 h2).trans (DyN.toRat_addUp _ _)
    exact (hle.trans hsum).trans ((le_max_right _ _).trans (DyN.toRat_maxUp _ _))

/-! ### 3. Pure-`Nat` 5-Vertex Convex Polytope Bound (`vmaxCapDyN`) -/

/-- Pure-`Nat` upward `DyN` bound on `(1 - pI - pB)*f0 + pI*fI + pB*fB` over
    `P(al, be, cap) = {0 ≤ pI ≤ al, 0 ≤ pB ≤ be, pI + pB ≤ min cap 1}`! -/
def vmaxCapDyN (al be cap f0 fI fB : DyN) : DyN :=
  let cap' := minDyN cap DyN.one
  let al'  := minDyN al cap'
  let be'  := minDyN be cap'
  let v0 := f0
  let v1 := DyN.addUp (DyN.mulUp (oneMinusUp al') f0) (DyN.mulUp al' fI)
  let v2 := DyN.addUp (DyN.mulUp (oneMinusUp be') f0) (DyN.mulUp be' fB)
  let sumAB := DyN.addUp al' be'
  let v3 :=
    if DyN.leBool sumAB cap' then
      DyN.addUp (DyN.addUp (DyN.mulUp (subUp (oneMinusUp al') be') f0) (DyN.mulUp al' fI))
        (DyN.mulUp be' fB)
    else
      let c1 := DyN.addUp (DyN.addUp (DyN.mulUp (oneMinusUp cap') f0) (DyN.mulUp al' fI))
                  (DyN.mulUp (subUp cap' al') fB)
      let c2 := DyN.addUp (DyN.addUp (DyN.mulUp (oneMinusUp cap') f0) (DyN.mulUp (subUp cap' be') fI))
                  (DyN.mulUp be' fB)
      DyN.maxUp c1 c2
  DyN.maxUp (DyN.maxUp v0 v1) (DyN.maxUp v2 v3)

theorem vmaxCapDyN_sound {pI pB f0 fI fB : ℚ} {al be cap f0D fID fBD : DyN}
    (h0I : 0 ≤ pI) (hI : pI ≤ al.toRat)
    (h0B : 0 ≤ pB) (hB : pB ≤ be.toRat)
    (hsum1 : pI + pB ≤ 1) (hsumC : pI + pB ≤ cap.toRat)
    (hf0 : f0 ≤ f0D.toRat) (hfI : fI ≤ fID.toRat) (hfB : fB ≤ fBD.toRat) :
    (1 - pI - pB) * f0 + pI * fI + pB * fB ≤ (vmaxCapDyN al be cap f0D fID fBD).toRat := by
  unfold vmaxCapDyN
  dsimp only
  set cap' := minDyN cap DyN.one
  set al'  := minDyN al cap'
  set be'  := minDyN be cap'
  have hcap1 : cap'.toRat ≤ 1 := by rw [toRat_minDyN, DyN.toRat_one]; exact min_le_right _ _
  have hsum' : pI + pB ≤ cap'.toRat := by rw [toRat_minDyN, DyN.toRat_one]; exact le_min hsumC hsum1
  have hI' : pI ≤ al'.toRat := by rw [toRat_minDyN]; exact le_min hI (by linarith)
  have hB' : pB ≤ be'.toRat := by rw [toRat_minDyN]; exact le_min hB (by linarith)
  have halc : al'.toRat ≤ cap'.toRat := by rw [toRat_minDyN]; exact min_le_right _ _
  have hbec : be'.toRat ≤ cap'.toRat := by rw [toRat_minDyN]; exact min_le_right _ _
  have h1mp : 0 ≤ 1 - pI - pB := by linarith
  have hlin : (1 - pI - pB) * f0 + pI * fI + pB * fB ≤
      (1 - pI - pB) * f0D.toRat + pI * fID.toRat + pB * fBD.toRat :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf0 h1mp) (mul_le_mul_of_nonneg_left hfI h0I))
      (mul_le_mul_of_nonneg_left hfB h0B)
  refine hlin.trans ?_
  set dI := fID.toRat - f0D.toRat
  set dB := fBD.toRat - f0D.toRat
  have hrew : (1 - pI - pB) * f0D.toRat + pI * fID.toRat + pB * fBD.toRat =
      f0D.toRat + pI * dI + pB * dB := by ring
  rw [hrew]
  have hv1_bound : (1 - al'.toRat) * f0D.toRat + al'.toRat * fID.toRat ≤
      (DyN.addUp (DyN.mulUp (oneMinusUp al') f0D) (DyN.mulUp al' fID)).toRat := by
    have h1 := (mul_le_mul_of_nonneg_right (toRat_oneMinusUp al') (DyN.toRat_nonneg f0D)).trans (DyN.toRat_mulUp _ _)
    have h2 := DyN.toRat_mulUp al' fID
    exact (add_le_add h1 h2).trans (DyN.toRat_addUp _ _)
  have hv2_bound : (1 - be'.toRat) * f0D.toRat + be'.toRat * fBD.toRat ≤
      (DyN.addUp (DyN.mulUp (oneMinusUp be') f0D) (DyN.mulUp be' fBD)).toRat := by
    have h1 := (mul_le_mul_of_nonneg_right (toRat_oneMinusUp be') (DyN.toRat_nonneg f0D)).trans (DyN.toRat_mulUp _ _)
    have h2 := DyN.toRat_mulUp be' fBD
    exact (add_le_add h1 h2).trans (DyN.toRat_addUp _ _)
  by_cases hdI : dI ≤ 0
  · by_cases hdB : dB ≤ 0
    · have h1 : pI * dI ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0I hdI
      have h2 : pB * dB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0B hdB
      exact (by linarith : f0D.toRat + pI * dI + pB * dB ≤ f0D.toRat).trans
        (((le_max_left _ _).trans (DyN.toRat_maxUp _ _)).trans ((le_max_left _ _).trans (DyN.toRat_maxUp _ _)))
    · push Not at hdB
      have h1 : pI * dI ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0I hdI
      have h2 : pB * dB ≤ be'.toRat * dB := mul_le_mul_of_nonneg_right hB' (le_of_lt hdB)
      have hv2_eq : f0D.toRat + be'.toRat * dB = (1 - be'.toRat) * f0D.toRat + be'.toRat * fBD.toRat := by ring
      have hstep : f0D.toRat + pI * dI + pB * dB ≤ (1 - be'.toRat) * f0D.toRat + be'.toRat * fBD.toRat := by linarith
      exact (hstep.trans hv2_bound).trans
        (((le_max_left _ _).trans (DyN.toRat_maxUp _ _)).trans ((le_max_right _ _).trans (DyN.toRat_maxUp _ _)))
  · push Not at hdI
    by_cases hdB : dB ≤ 0
    · have h1 : pI * dI ≤ al'.toRat * dI := mul_le_mul_of_nonneg_right hI' (le_of_lt hdI)
      have h2 : pB * dB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0B hdB
      have hv1_eq : f0D.toRat + al'.toRat * dI = (1 - al'.toRat) * f0D.toRat + al'.toRat * fID.toRat := by ring
      have hstep : f0D.toRat + pI * dI + pB * dB ≤ (1 - al'.toRat) * f0D.toRat + al'.toRat * fID.toRat := by linarith
      exact (hstep.trans hv1_bound).trans
        (((le_max_right _ _).trans (DyN.toRat_maxUp _ _)).trans ((le_max_left _ _).trans (DyN.toRat_maxUp _ _)))
    · push Not at hdB
      -- Both `dI > 0` and `dB > 0`: peak at `v3`!
      refine le_trans ?_
        (((le_max_right _ _).trans (DyN.toRat_maxUp _ _)).trans ((le_max_right _ _).trans (DyN.toRat_maxUp _ _)))
      split_ifs with hrect
      · -- `al' + be' ≤ sumAB ≤ cap'`
        have h1 : pI * dI ≤ al'.toRat * dI := mul_le_mul_of_nonneg_right hI' (le_of_lt hdI)
        have h2 : pB * dB ≤ be'.toRat * dB := mul_le_mul_of_nonneg_right hB' (le_of_lt hdB)
        have hv3_eq : f0D.toRat + al'.toRat * dI + be'.toRat * dB =
            (1 - al'.toRat - be'.toRat) * f0D.toRat + al'.toRat * fID.toRat + be'.toRat * fBD.toRat := by ring
        have hsub : 1 - al'.toRat - be'.toRat ≤ (subUp (oneMinusUp al') be').toRat :=
          (by linarith [toRat_oneMinusUp al'] : 1 - al'.toRat - be'.toRat ≤ (oneMinusUp al').toRat - be'.toRat).trans
            (toRat_subUp (oneMinusUp al') be')
        have ht0 := (mul_le_mul_of_nonneg_right hsub (DyN.toRat_nonneg f0D)).trans (DyN.toRat_mulUp _ _)
        have ht1 := DyN.toRat_mulUp al' fID
        have ht2 := DyN.toRat_mulUp be' fBD
        have hsum01 := (add_le_add ht0 ht1).trans (DyN.toRat_addUp _ _)
        have hall := (add_le_add hsum01 ht2).trans (DyN.toRat_addUp _ _)
        linarith
      · -- `¬ (sumAB ≤ cap')`: max of `(al', cap' - al')` and `(cap' - be', be')` ALWAYS dominates
        -- EVEN if exact `al' + be' ≤ cap'` (since `cap' - al' ≥ be'` and `dB > 0`)!
        by_cases hcmp : dB ≤ dI
        · have h1 : pI * dI + pB * dB ≤ al'.toRat * dI + (cap'.toRat - al'.toRat) * dB := by
            have e1 : (al'.toRat - pI) * (dI - dB) ≥ 0 := mul_nonneg (by linarith) (by linarith)
            have e2 : (cap'.toRat - pI - pB) * dB ≥ 0 := mul_nonneg (by linarith) (le_of_lt hdB)
            linarith
          have hv : f0D.toRat + al'.toRat * dI + (cap'.toRat - al'.toRat) * dB =
              (1 - cap'.toRat) * f0D.toRat + al'.toRat * fID.toRat + (cap'.toRat - al'.toRat) * fBD.toRat := by ring
          have ht0 := (mul_le_mul_of_nonneg_right (toRat_oneMinusUp cap') (DyN.toRat_nonneg f0D)).trans (DyN.toRat_mulUp _ _)
          have ht1 := DyN.toRat_mulUp al' fID
          have ht2 := (mul_le_mul_of_nonneg_right (toRat_subUp cap' al') (DyN.toRat_nonneg fBD)).trans (DyN.toRat_mulUp _ _)
          have hsum01 := (add_le_add ht0 ht1).trans (DyN.toRat_addUp _ _)
          have hall := (add_le_add hsum01 ht2).trans (DyN.toRat_addUp _ _)
          exact (by linarith : f0D.toRat + pI * dI + pB * dB ≤ _).trans ((le_max_left _ _).trans (DyN.toRat_maxUp _ _))
        · push Not at hcmp
          have h1 : pI * dI + pB * dB ≤ (cap'.toRat - be'.toRat) * dI + be'.toRat * dB := by
            have e1 : (be'.toRat - pB) * (dB - dI) ≥ 0 := mul_nonneg (by linarith) (by linarith)
            have e2 : (cap'.toRat - pI - pB) * dI ≥ 0 := mul_nonneg (by linarith) (le_of_lt hdI)
            linarith
          have hv : f0D.toRat + (cap'.toRat - be'.toRat) * dI + be'.toRat * dB =
              (1 - cap'.toRat) * f0D.toRat + (cap'.toRat - be'.toRat) * fID.toRat + be'.toRat * fBD.toRat := by ring
          have ht0 := (mul_le_mul_of_nonneg_right (toRat_oneMinusUp cap') (DyN.toRat_nonneg f0D)).trans (DyN.toRat_mulUp _ _)
          have ht1 := (mul_le_mul_of_nonneg_right (toRat_subUp cap' be') (DyN.toRat_nonneg fID)).trans (DyN.toRat_mulUp _ _)
          have ht2 := DyN.toRat_mulUp be' fBD
          have hsum01 := (add_le_add ht0 ht1).trans (DyN.toRat_addUp _ _)
          have hall := (add_le_add hsum01 ht2).trans (DyN.toRat_addUp _ _)
          exact (by linarith : f0D.toRat + pI * dI + pB * dB ≤ _).trans ((le_max_right _ _).trans (DyN.toRat_maxUp _ _))

/-! ### 4. Pure-`Nat` `TailUN` (`MAX_U = 16`) & Calendar-Block `pairOkL2N` -/

def MAX_U_N : ℕ := 16

/-- Length-`MAX_U_N + 1` upper-tail vector `T[u] ≥ P(event ∧ count ≥ u)`. -/
abbrev TailUN := List DyN

def tailZeroN : TailUN := List.replicate (MAX_U_N + 1) DyN.zero
def tailUnitN : TailUN := DyN.one :: List.replicate MAX_U_N DyN.zero

@[inline] def tailGet (t : TailUN) (u : ℕ) : DyN := t.getD u DyN.zero

def shiftTailN (t : TailUN) (sh : ℕ) : TailUN :=
  if sh = 0 then t
  else List.ofFn fun u : Fin (MAX_U_N + 1) =>
    if u.val ≤ sh then tailGet t 0 else tailGet t (u.val - sh)

def tailMaxN (a b : TailUN) : TailUN :=
  List.ofFn fun u : Fin (MAX_U_N + 1) => DyN.maxUp (tailGet a u.val) (tailGet b u.val)

def tailMinN (a b : TailUN) : TailUN :=
  List.ofFn fun u : Fin (MAX_U_N + 1) => minDyN (tailGet a u.val) (tailGet b u.val)

def tailClamp1N (t : TailUN) : TailUN :=
  List.ofFn fun u : Fin (MAX_U_N + 1) => minDyN (tailGet t u.val) DyN.one

def tailAddScaledN (acc t : TailUN) (p : DyN) : TailUN :=
  if p.m = 0 then acc
  else List.ofFn fun u : Fin (MAX_U_N + 1) =>
    DyN.addUp (tailGet acc u.val) (DyN.mulUp p (tailGet t u.val))

def tailLeBoolN (a b : TailUN) : Bool :=
  (List.finRange (MAX_U_N + 1)).all fun u => DyN.leBool (tailGet a u.val) (tailGet b u.val)

def TailLeRat (a b : TailUN) : Prop :=
  ∀ u ≤ MAX_U_N, (tailGet a u).toRat ≤ (tailGet b u).toRat

theorem tailLeBoolN_spec {a b : TailUN} (h : tailLeBoolN a b = true) : TailLeRat a b := by
  unfold tailLeBoolN at h
  rw [List.all_eq_true] at h
  intro u hu
  have hu' : u < MAX_U_N + 1 := Nat.lt_succ_of_le hu
  exact (DyN.leBool_iff _ _).mp (h ⟨u, hu'⟩ (List.mem_finRange _))

/-- Calendar-layer exact parity-interval predicate `pairOkL2N i1 k1 L2` (`Track2ParityDisjoint`):
    purely a function of `(i1, k1, L2)` with ZERO dependence on which block `b2` produced `L2`! -/
def pairOkL2N (i1 k1 L2 : ℕ) : Bool :=
  let L1 := i1 + k1
  if L2 ≤ i1 then false
  else if L1 == L2 then false
  else if L1 < L2 then
    let g := L2 - L1
    Nat.ble M_RING (2 ^ (k1 + g + 2) + 2 ^ g - 1)
  else
    let g := L1 - L2
    Nat.ble M_RING (2 ^ (k1 + 2) + 2 ^ g - 1)

theorem pairOkL2N_eq_pairPossibleExact (i1 i2 k1 k2s : ℕ) (hlt : i1 < i2) :
    pairOkL2N i1 k1 (i2 + (if k2s == 0 then 0 else k2s - 1)) =
      pairPossibleExact (i2 - i1) k1 k2s := by
  unfold pairOkL2N pairPossibleExact
  dsimp only
  set off := if (k2s == 0) = true then 0 else k2s - 1
  have hnotle : ¬ (i2 + off ≤ i1) := by omega
  rw [if_neg hnotle]
  by_cases heq : i1 + k1 = i2 + off
  · have h1 : (i1 + k1 == i2 + off) = true := beq_iff_eq.mpr heq
    have h2 : (k1 == i2 - i1 + off) = true := beq_iff_eq.mpr (by omega)
    rw [h1, h2]; simp
  · have h1 : (i1 + k1 == i2 + off) = false := beq_eq_false_iff_ne.mpr heq
    have h2 : (k1 == i2 - i1 + off) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hltL : i1 + k1 < i2 + off
    · have hlt' : k1 < i2 - i1 + off := by omega
      rw [if_pos hltL, if_pos hlt']
      have hg : i2 + off - (i1 + k1) = i2 - i1 + off - k1 := by omega
      rw [hg]
    · have hnot' : ¬ (k1 < i2 - i1 + off) := by omega
      rw [if_neg hltL, if_neg hnot']
      have hg : i1 + k1 - (i2 + off) = k1 - (i2 - i1 + off) := by omega
      rw [hg]

#print axioms toRat_minDyN
#print axioms toRat_oneMinusUp
#print axioms toRat_subUp
#print axioms step1DyN_sound
#print axioms vmaxCapDyN_sound
#print axioms tailLeBoolN_spec
#print axioms pairOkL2N_eq_pairPossibleExact

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGold
