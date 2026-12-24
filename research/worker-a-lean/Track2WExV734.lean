import Track2WExTableSound
import Track2WExFrSound

/-!
# Track2WExV734: 100%-ZERO-FE `v7.34` Weight Tables (`W_EVA` 4-cohort, Pure-Silent `W_IND_SIL`/`W_TOT_SIL`, and `k₁ ≥ 10`)

Ultra-lightweight pure-`Nat` module (zero heavy `CodeWCovFrontier` / `Route` imports -> `< 1.8 GiB` RSS).
Upgrades `Track2WExTable` / `Track2WExTableSound` with the three 100%-ZERO-FE `v7.34` tables:
1. `wEvaV734DyN` + `wEvaV734DyN_sound`: 4-cohort (`far`, `r3`, `r2`, `r1`) `W_EVA` with `ki ∈ {0:k=0, 1:mid, 2:out1, 3:k=2}`,
   `is_mid` (`L₂ - i₁ > 9`), `dc = 0` separated from `r1`, and `g = 1 ≥ g = 2` upward clamp.
2. `wIndTotSilDyN` + `wIndTotSilDyN_sound`: pure-silent `g = 0` (`W_IND_SIL`, `W_TOT_SIL` without `ws_on` / `j_dir`)
   for the 3-age `N_ON` vs `ntop - N_ON` coupling split (`k₁ ≤ 9`).
3. `wIndTotKge10DyN` + `wIndTotKge10DyN_sound`: exact `k₁ ≥ 10` (`L₁ ≠ L₂` sandwich + `L₁ < L₂` / `L₂ < L₁`,
   unconditional `1` when `L₁` is in the allowed future range).

All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExV734

open Track2NatDyadic
open Track2EventBDP
open Track2WExDef
open Track2EventBGold
open Track2WExTable
open Track2WExTableSound
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

private theorem max2_le {a b : ℚ} {aD bD : DyN} (ha : a ≤ aD.toRat) (hb : b ≤ bD.toRat) :
    max a b ≤ (DyN.maxUp aD bD).toRat :=
  (max_le_max ha hb).trans (DyN.toRat_maxUp _ _)

private theorem min2_le {a b : ℚ} {aD bD : DyN} (ha : a ≤ aD.toRat) (hb : b ≤ bD.toRat) :
    min a b ≤ (minDyN aD bD).toRat := by
  rw [toRat_minDyN]; exact min_le_min ha hb

private theorem clamp1_le {a : ℚ} {aD : DyN} (ha : a ≤ aD.toRat) :
    min a 1 ≤ (clamp1DyN aD).toRat := by
  rw [toRat_clamp1DyN]; exact min_le_min ha le_rfl

private theorem mul_le_mulUp {a b : ℚ} {aD bD : DyN}
    (hb0 : 0 ≤ b) (ha : a ≤ aD.toRat) (hb : b ≤ bD.toRat) :
    a * b ≤ (DyN.mulUp aD bD).toRat :=
  (mul_le_mul ha hb hb0 (DyN.toRat_nonneg aD)).trans (DyN.toRat_mulUp aD bD)

private theorem atomRatN_nn (g : ℕ) : 0 ≤ atomRatN g := by
  unfold atomRatN; split_ifs <;> positivity

private theorem preimg_nn (wa g : ℕ) : 0 ≤ min (1 : ℚ) (preimgRateRat wa g) :=
  le_min (by norm_num) (by unfold preimgRateRat; positivity)

private theorem maxRange_nn (lo hi : ℕ) (f : ℕ → ℚ) : 0 ≤ maxRangeRat lo hi f := by
  unfold maxRangeRat
  split_ifs
  · exact le_rfl
  · suffices ∀ (xs : List ℕ) (acc : ℚ), 0 ≤ acc → 0 ≤ xs.foldl (fun a d => max a (f (lo + d))) acc from
      this _ 0 le_rfl
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (le_trans h (le_max_left _ _))

private theorem wSilCohRat_nn (b gCoh L : ℕ) : 0 ≤ wSilCohRat b gCoh L := by
  have hr : ∀ j, 0 ≤ rootInitRat j := fun j => by unfold rootInitRat; split_ifs <;> positivity
  have hb0 : ∀ j, 0 ≤ block0InnerInitRat j := fun j => by unfold block0InnerInitRat; split_ifs <;> positivity
  have hb1 : ∀ j, 0 ≤ block1InitRat j := fun j => by unfold block1InitRat; split_ifs <;> positivity
  unfold wSilCohRat
  split_ifs
  · exact le_rfl
  · match b, gCoh with
    | 1, 0 => exact hb0 L
    | 1, 1 => exact hr L
    | 1, _ + 2 => exact le_rfl
    | 2, 0 => exact hb1 L
    | 2, 1 => exact hb0 L
    | 2, _ + 2 => exact hr L
    | 3, 0 => exact maxRange_nn _ _ _
    | 3, 1 => exact hb1 L
    | 3, _ + 2 => exact le_trans (hr L) (le_max_left _ _)
    | 4, 0 => exact maxRange_nn _ _ _
    | 4, 1 => exact maxRange_nn _ _ _
    | 4, _ + 2 => exact le_trans (hr L) (le_max_left _ _)
    | 0, 0 | _ + 5, 0 => exact maxRange_nn _ _ _
    | 0, 1 | _ + 5, 1 => exact maxRange_nn _ _ _
    | 0, _ + 2 | _ + 5, _ + 2 => exact le_trans (maxRange_nn _ _ _) (le_max_left _ _)

private theorem wsOnRat_nn (b s1 L : ℕ) : 0 ≤ wsOnRat b s1 L := by
  unfold wsOnRat
  split_ifs
  · exact le_rfl
  · exact maxRange_nn _ _ _

/-! ### 1. 100%-ZERO-FE 4-Cohort `W_EVA` (`ki ∈ {0:k=0, 1:mid(k=1), 2:out(k=1), 3:k=2}`) -/

/-- `(k1, isMid)` decoding for `ki ∈ 0..3`. -/
def kiToK1 (ki : ℕ) : ℕ :=
  if ki = 0 then 0 else if ki ≤ 2 then 1 else 2

def kiIsMid (ki : ℕ) : Bool := ki == 1

/-- Calendar layer range `[lo, hi]` for single block-distance `dc ∈ {1, 2, 3, 4}` (`dc = 4` covers all `≥ 4`). -/
def dcRange (b dc : ℕ) : ℕ × ℕ :=
  if dc = 4 then (5 * (b + 4) + 1, 48)
  else (5 * (b + dc) + 1, min 48 (5 * (b + dc) + 5))

/-- Raw `W_EVA` bound over a single `dc ∈ {1, 2, 3, 4}` (ZERO First-Entry!). -/
def wEvaDcRat (b s1 ki gCoh dc : ℕ) : ℚ :=
  let i1 := 5 * b + 1 + s1
  let k1 := kiToK1 ki
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then 0
  else
    let ws1 := wSilCohRat b gCoh L1
    if ws1 = 0 then 0
    else
      let rg := dcRange b dc
      let lo := max (i1 + 1) rg.1
      max ws1 (maxRangeRat lo rg.2 (fun L2 =>
        if pairOkL2N i1 k1 L2 && decide (L1 < L2) && (!(kiIsMid ki) || decide (9 < L2 - i1)) then
          min (ws1 * invBaseRat * atomRatN (L2 - L1)) 1
        else 0))

def wEvaDcDyN (b s1 ki gCoh dc : ℕ) : DyN :=
  let i1 := 5 * b + 1 + s1
  let k1 := kiToK1 ki
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then DyN.zero
  else
    let ws1 := wSilCohDyN b gCoh L1
    if ws1.m = 0 then DyN.zero
    else
      let rg := dcRange b dc
      let lo := max (i1 + 1) rg.1
      let wsBase := DyN.mulUp ws1 invBaseDyN
      DyN.maxUp ws1 (maxRangeDyN lo rg.2 (fun L2 =>
        if pairOkL2N i1 k1 L2 && decide (L1 < L2) && (!(kiIsMid ki) || decide (9 < L2 - i1)) then
          clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L1)))
        else DyN.zero))

theorem wEvaDcDyN_sound (b s1 ki gCoh dc : ℕ) :
    wEvaDcRat b s1 ki gCoh dc ≤ (wEvaDcDyN b s1 ki gCoh dc).toRat := by
  unfold wEvaDcRat wEvaDcDyN
  dsimp only
  set i1 := 5 * b + 1 + s1
  set k1 := kiToK1 ki
  set L1 := i1 + k1
  by_cases hL : L1 < 10 ∨ 49 ≤ L1
  · rw [if_pos hL, if_pos hL]; simp [DyN.toRat_zero]
  · rw [if_neg hL, if_neg hL]
    by_cases hws0 : wSilCohRat b gCoh L1 = 0
    · rw [if_pos hws0]; exact DyN.toRat_nonneg _
    · rw [if_neg hws0]
      by_cases hdm0 : (wSilCohDyN b gCoh L1).m = 0
      · have hle := wSilCohDyN_sound b gCoh L1
        have h0 : (wSilCohDyN b gCoh L1).toRat = 0 := by simp [DyN.toRat, hdm0]
        have hnn := wSilCohRat_nn b gCoh L1
        exact False.elim (hws0 (le_antisymm (by linarith) hnn))
      · rw [if_neg hdm0]
        refine max2_le (wSilCohDyN_sound b gCoh L1) (maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_)
        split_ifs
        · refine clamp1_le (mul_le_mulUp (atomRatN_nn _) ?_ (atomDyN_sound_all _))
          exact mul_le_mulUp (by unfold invBaseRat; positivity) (wSilCohDyN_sound b gCoh L1) invBaseDyN_sound
        · simp [DyN.toRat_zero]

/-- 4-cohort `W_EVA` before `g=1 ≥ g=2` clamp (`c = 0: far, 1: r3, 2: r2, 3: r1`). -/
def wEvaV734RawRat (b s1 ki gCoh c : ℕ) : ℚ :=
  let wFar := wEvaDcRat b s1 ki gCoh 4
  if c = 0 then wFar
  else if c = 1 then max wFar (wEvaDcRat b s1 ki gCoh 3)
  else if c = 2 then max (max wFar (wEvaDcRat b s1 ki gCoh 3)) (wEvaDcRat b s1 ki gCoh 2)
  else max wFar (wEvaDcRat b s1 ki gCoh 1)

def wEvaV734RawDyN (b s1 ki gCoh c : ℕ) : DyN :=
  let wFar := wEvaDcDyN b s1 ki gCoh 4
  if c = 0 then wFar
  else if c = 1 then DyN.maxUp wFar (wEvaDcDyN b s1 ki gCoh 3)
  else if c = 2 then DyN.maxUp (DyN.maxUp wFar (wEvaDcDyN b s1 ki gCoh 3)) (wEvaDcDyN b s1 ki gCoh 2)
  else DyN.maxUp wFar (wEvaDcDyN b s1 ki gCoh 1)

theorem wEvaV734RawDyN_sound (b s1 ki gCoh c : ℕ) :
    wEvaV734RawRat b s1 ki gCoh c ≤ (wEvaV734RawDyN b s1 ki gCoh c).toRat := by
  unfold wEvaV734RawRat wEvaV734RawDyN
  dsimp only
  split_ifs
  · exact wEvaDcDyN_sound b s1 ki gCoh 4
  · exact max2_le (wEvaDcDyN_sound b s1 ki gCoh 4) (wEvaDcDyN_sound b s1 ki gCoh 3)
  · exact max2_le (max2_le (wEvaDcDyN_sound b s1 ki gCoh 4) (wEvaDcDyN_sound b s1 ki gCoh 3))
      (wEvaDcDyN_sound b s1 ki gCoh 2)
  · exact max2_le (wEvaDcDyN_sound b s1 ki gCoh 4) (wEvaDcDyN_sound b s1 ki gCoh 1)

/-- Final `v7.34` 4-cohort `W_EVA` with `g = 1 ≥ g = 2` monotone upward clamp! -/
def wEvaV734Rat (b s1 ki gCoh c : ℕ) : ℚ :=
  if gCoh = 1 then max (wEvaV734RawRat b s1 ki 1 c) (wEvaV734RawRat b s1 ki 2 c)
  else wEvaV734RawRat b s1 ki gCoh c

def wEvaV734DyN (b s1 ki gCoh c : ℕ) : DyN :=
  if gCoh = 1 then DyN.maxUp (wEvaV734RawDyN b s1 ki 1 c) (wEvaV734RawDyN b s1 ki 2 c)
  else wEvaV734RawDyN b s1 ki gCoh c

theorem wEvaV734DyN_sound (b s1 ki gCoh c : ℕ) :
    wEvaV734Rat b s1 ki gCoh c ≤ (wEvaV734DyN b s1 ki gCoh c).toRat := by
  unfold wEvaV734Rat wEvaV734DyN
  split_ifs
  · exact max2_le (wEvaV734RawDyN_sound b s1 ki 1 c) (wEvaV734RawDyN_sound b s1 ki 2 c)
  · exact wEvaV734RawDyN_sound b s1 ki gCoh c

/-! ### 2. 4-Cohort `wIndTotRaw4DyN` & Pure-Silent `g = 0` (`W_IND_SIL`, `W_TOT_SIL` for `k₁ ≤ 9`) -/

private theorem maxRange_le_one (lo hi : ℕ) (f : ℕ → ℚ) (hf : ∀ e, f e ≤ 1) :
    maxRangeRat lo hi f ≤ 1 := by
  unfold maxRangeRat
  split_ifs
  · norm_num
  · suffices ∀ (xs : List ℕ) (acc : ℚ), acc ≤ 1 → xs.foldl (fun a d => max a (f (lo + d))) acc ≤ 1 from
      this _ 0 (by norm_num)
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (max_le h (hf _))

private theorem sandInd4_le_one (i1 k1 lo : ℕ) (m : ℚ) : sandIndR i1 k1 lo m ≤ 1 := by
  unfold sandIndR
  split_ifs
  · norm_num
  · refine maxRange_le_one _ _ _ fun _ => ?_
    split_ifs
    · exact min_le_right _ _
    · norm_num

private theorem sandTot4_le_one (i1 k1 wa lo : ℕ) (m : ℚ) : sandTotR i1 k1 wa lo m ≤ 1 := by
  unfold sandTotR
  split_ifs
  · norm_num
  · refine maxRange_le_one _ _ _ fun _ => ?_
    split_ifs
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · norm_num

def basePair4Rat (b s1 gRaw k1 : ℕ) : ℚ × ℚ :=
  let L1 := 5 * b + 1 + s1 + k1
  let wa := waCalN k1
  if gRaw < 3 then
    let ws := wSilCohRat b gRaw L1; (ws, min ((wa : ℚ) * ws) 1)
  else if gRaw = 3 then
    let ws := wsOnRat b s1 L1; (ws, min ((wa : ℚ) * ws) 1)
  else if b < 2 ∧ k1 = 9 then
    (if s1 < 4 then atomRatN 8 else atomRatN 9, 179 / 512)
  else (0, 0)

def wIndTotRaw4Rat (b s1 ci gRaw k1 : ℕ) : ℚ × ℚ :=
  let i1 := 5 * b + 1 + s1
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then (0, 0)
  else
    let wa := waCalN k1
    let lo := max (i1 + 1) (l2StartCal4 b ci)
    let maxAlo := maxRangeRat lo (L1 - 1) (fun L2 => if pairOkL2N i1 k1 L2 then atomRatN (L1 - L2) else 0)
    let sI := sandIndR i1 k1 lo maxAlo
    let sT := sandTotR i1 k1 wa lo maxAlo
    let bp := basePair4Rat b s1 gRaw k1
    if bp.1 = 0 then (sI, sT)
    else
      (min (max (max sI bp.1) (hiIndRat i1 k1 lo bp.1)) 1,
       min (max (max sT bp.2) (hiTotRat i1 k1 wa lo bp.1)) 1)

theorem wIndTotRaw4DyN_sound (b s1 ci gRaw k1 : ℕ) :
    (wIndTotRaw4Rat b s1 ci gRaw k1).1 ≤ (wIndTotRaw4DyN b s1 ci gRaw k1).1.toRat ∧
    (wIndTotRaw4Rat b s1 ci gRaw k1).2 ≤ (wIndTotRaw4DyN b s1 ci gRaw k1).2.toRat := by
  unfold wIndTotRaw4Rat wIndTotRaw4DyN
  dsimp only
  set i1 := 5 * b + 1 + s1
  set L1 := i1 + k1
  by_cases hL : L1 < 10 ∨ 49 ≤ L1
  · rw [if_pos hL, if_pos hL]; simp [DyN.toRat_zero]
  · rw [if_neg hL, if_neg hL]
    set wa := waCalN k1
    set lo := max (i1 + 1) (l2StartCal4 b ci)
    set maxAloR := maxRangeRat lo (L1 - 1) (fun L2 => if pairOkL2N i1 k1 L2 then atomRatN (L1 - L2) else 0)
    set maxAloD := maxRangeDyN lo (L1 - 1) (fun L2 => if pairOkL2N i1 k1 L2 then atomDyN (L1 - L2) else DyN.zero)
    have hmaxAlo_nn : 0 ≤ maxAloR := maxRange_nn _ _ _
    have hmaxAlo : maxAloR ≤ maxAloD.toRat :=
      maxRangeDyN_sound _ _ _ _ fun L2 _ _ => by
        split_ifs
        · exact atomDyN_sound_all _
        · simp [DyN.toRat_zero]
    have hAloB : maxAloR * invBaseRat ≤ (maxAloD.mulUp invBaseDyN).toRat :=
      mul_le_mulUp (by unfold invBaseRat; positivity) hmaxAlo invBaseDyN_sound
    have hsI : sandIndR i1 k1 lo maxAloR ≤
        (if maxAloD.m = 0 then DyN.zero
         else maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
           if pairOkL2N i1 k1 L3 then clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (atomDyN (L3 - L1))) else DyN.zero)).toRat := by
      unfold sandIndR
      by_cases h0 : maxAloR = 0
      · rw [if_pos h0]; exact DyN.toRat_nonneg _
      · rw [if_neg h0]
        have hdm : maxAloD.m ≠ 0 := fun hm => h0 (le_antisymm (by
          have : maxAloD.toRat = 0 := by simp [DyN.toRat, hm]
          linarith) hmaxAlo_nn)
        rw [if_neg hdm]
        refine maxRangeDyN_sound _ _ _ _ fun L3 _ _ => ?_
        split_ifs
        · exact clamp1_le (mul_le_mulUp (atomRatN_nn _) hAloB (atomDyN_sound_all _))
        · simp [DyN.toRat_zero]
    have hsT : sandTotR i1 k1 wa lo maxAloR ≤
        (if maxAloD.m = 0 then DyN.zero
         else maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
           if pairOkL2N i1 k1 L3 then
             minDyN (clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L3 - L1))))
                    ((ofNatUp wa).mulUp (clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (atomDyN (L3 - L1)))))
           else DyN.zero)).toRat := by
      unfold sandTotR
      by_cases h0 : maxAloR = 0
      · rw [if_pos h0]; exact DyN.toRat_nonneg _
      · rw [if_neg h0]
        have hdm : maxAloD.m ≠ 0 := fun hm => h0 (le_antisymm (by
          have : maxAloD.toRat = 0 := by simp [DyN.toRat, hm]
          linarith) hmaxAlo_nn)
        rw [if_neg hdm]
        refine maxRangeDyN_sound _ _ _ _ fun L3 _ _ => ?_
        split_ifs
        · have hvi_nn : 0 ≤ min (maxAloR * invBaseRat * atomRatN (L3 - L1)) 1 :=
            le_min (mul_nonneg (mul_nonneg hmaxAlo_nn (by unfold invBaseRat; positivity)) (atomRatN_nn _)) (by norm_num)
          have hvi := clamp1_le (mul_le_mulUp (atomRatN_nn (L3 - L1)) hAloB (atomDyN_sound_all _))
          exact min2_le (clamp1_le (mul_le_mulUp (preimg_nn _ _) hAloB (preimgRateDyN_sound _ _)))
            (mul_le_mulUp hvi_nn (toRat_ofNatUp wa) hvi)
        · simp [DyN.toRat_zero]
    set baseD : DyN × DyN :=
      if gRaw < 3 then (wSilCohDyN b gRaw L1, clamp1DyN ((ofNatUp wa).mulUp (wSilCohDyN b gRaw L1)))
      else if gRaw = 3 then (wsOnDyN b s1 L1, clamp1DyN ((ofNatUp wa).mulUp (wsOnDyN b s1 L1)))
      else if b < 2 ∧ k1 = 9 then (if s1 < 4 then atomDyN 8 else atomDyN 9, DyN.ofFracUp 179 512)
      else (DyN.zero, DyN.zero)
    have hbase : 0 ≤ (basePair4Rat b s1 gRaw k1).1 ∧
        (basePair4Rat b s1 gRaw k1).1 ≤ baseD.1.toRat ∧
        (basePair4Rat b s1 gRaw k1).2 ≤ baseD.2.toRat := by
      unfold basePair4Rat; dsimp only [baseD]
      by_cases hg3 : gRaw < 3
      · rw [if_pos hg3, if_pos hg3]
        exact ⟨wSilCohRat_nn _ _ _, wSilCohDyN_sound _ _ _,
               clamp1_le (mul_le_mulUp (wSilCohRat_nn _ _ _) (toRat_ofNatUp wa) (wSilCohDyN_sound _ _ _))⟩
      · rw [if_neg hg3, if_neg hg3]
        by_cases hgEq : gRaw = 3
        · rw [if_pos hgEq, if_pos hgEq]
          exact ⟨wsOnRat_nn _ _ _, wsOnDyN_sound _ _ _,
                 clamp1_le (mul_le_mulUp (wsOnRat_nn _ _ _) (toRat_ofNatUp wa) (wsOnDyN_sound _ _ _))⟩
        · rw [if_neg hgEq, if_neg hgEq]
          by_cases hbk : b < 2 ∧ k1 = 9
          · rw [if_pos hbk, if_pos hbk]
            exact ⟨by split_ifs <;> exact atomRatN_nn _, by split_ifs <;> exact atomDyN_sound_all _,
                   by simpa using DyN.toRat_ofFracUp (num := 179) (den := 512) (by decide)⟩
          · rw [if_neg hbk, if_neg hbk]; simp [DyN.toRat_zero]
    have hsandD1 : sandIndR i1 k1 lo maxAloR ≤
        (if maxAloD.m = 0 then (DyN.zero, DyN.zero)
         else (maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
                if pairOkL2N i1 k1 L3 then clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (atomDyN (L3 - L1))) else DyN.zero),
               maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
                if pairOkL2N i1 k1 L3 then
                  minDyN (clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L3 - L1))))
                         ((ofNatUp wa).mulUp (clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (atomDyN (L3 - L1)))))
                else DyN.zero))).1.toRat := by
      by_cases h : maxAloD.m = 0 <;> simp only [h, ↓reduceIte] at hsI ⊢ <;> exact hsI
    have hsandD2 : sandTotR i1 k1 wa lo maxAloR ≤
        (if maxAloD.m = 0 then (DyN.zero, DyN.zero)
         else (maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
                if pairOkL2N i1 k1 L3 then clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (atomDyN (L3 - L1))) else DyN.zero),
               maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
                if pairOkL2N i1 k1 L3 then
                  minDyN (clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L3 - L1))))
                         ((ofNatUp wa).mulUp (clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (atomDyN (L3 - L1)))))
                else DyN.zero))).2.toRat := by
      by_cases h : maxAloD.m = 0 <;> simp only [h, ↓reduceIte] at hsT ⊢ <;> exact hsT
    by_cases hws0 : (basePair4Rat b s1 gRaw k1).1 = 0
    · rw [if_pos hws0]
      by_cases hdm0 : baseD.1.m = 0
      · rw [if_pos hdm0]; exact ⟨hsandD1, hsandD2⟩
      · rw [if_neg hdm0]
        constructor
        · refine le_trans (le_min ?_ (sandInd4_le_one i1 k1 lo maxAloR)) (toRat_clamp1DyN _).symm.le
          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
            (max2_le (max2_le hsandD1 hbase.2.1) (DyN.toRat_nonneg _))
        · refine le_trans (le_min ?_ (sandTot4_le_one i1 k1 wa lo maxAloR)) (toRat_clamp1DyN _).symm.le
          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
            (max2_le (max2_le hsandD2 hbase.2.2) (DyN.toRat_nonneg _))
    · rw [if_neg hws0]
      have hdm0 : baseD.1.m ≠ 0 := fun hm => hws0 (le_antisymm (by
        have : baseD.1.toRat = 0 := by simp [DyN.toRat, hm]
        linarith [hbase.2.1]) hbase.1)
      rw [if_neg hdm0]
      have hwsB : (basePair4Rat b s1 gRaw k1).1 * invBaseRat ≤ (baseD.1.mulUp invBaseDyN).toRat :=
        mul_le_mulUp (by unfold invBaseRat; positivity) hbase.2.1 invBaseDyN_sound
      have hhiI : hiIndRat i1 k1 lo (basePair4Rat b s1 gRaw k1).1 ≤
          (maxRangeDyN lo 48 (fun L2 =>
            if pairOkL2N i1 k1 L2 then
              if L1 < L2 then clamp1DyN ((baseD.1.mulUp invBaseDyN).mulUp (atomDyN (L2 - L1)))
              else atomDyN (L1 - L2)
            else DyN.zero)).toRat := by
        unfold hiIndRat
        refine maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_
        split_ifs
        · exact clamp1_le (mul_le_mulUp (atomRatN_nn _) hwsB (atomDyN_sound_all _))
        · exact atomDyN_sound_all _
        · simp [DyN.toRat_zero]
      have hhiT : hiTotRat i1 k1 wa lo (basePair4Rat b s1 gRaw k1).1 ≤
          (maxRangeDyN lo 48 (fun L2 =>
            if pairOkL2N i1 k1 L2 then
              if L1 < L2 then
                minDyN (clamp1DyN ((baseD.1.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L2 - L1))))
                       ((ofNatUp wa).mulUp (clamp1DyN ((baseD.1.mulUp invBaseDyN).mulUp (atomDyN (L2 - L1)))))
              else if k1 = 9 ∧ L2 = i1 + 1 then DyN.ofFracUp 51 256
              else revTotDyN wa (L1 - L2)
            else DyN.zero)).toRat := by
        unfold hiTotRat
        exact maxRangeDyN_sound _ _ _ _ fun L2 _ _ => by
          split_ifs
          · have hvi_nn : 0 ≤ min ((basePair4Rat b s1 gRaw k1).1 * invBaseRat * atomRatN (L2 - L1)) 1 :=
              le_min (mul_nonneg (mul_nonneg hbase.1 (by unfold invBaseRat; positivity)) (atomRatN_nn _)) (by norm_num)
            have hvi := clamp1_le (mul_le_mulUp (atomRatN_nn (L2 - L1)) hwsB (atomDyN_sound_all _))
            exact min2_le (clamp1_le (mul_le_mulUp (preimg_nn _ _) hwsB (preimgRateDyN_sound _ _)))
              (mul_le_mulUp hvi_nn (toRat_ofNatUp wa) hvi)
          · simpa using DyN.toRat_ofFracUp (num := 51) (den := 256) (by decide)
          · exact revTotDyN_sound _ _
          · simp [DyN.toRat_zero]
      exact ⟨clamp1_le (max2_le (max2_le hsandD1 hbase.2.1) hhiI),
             clamp1_le (max2_le (max2_le hsandD2 hbase.2.2) hhiT)⟩

/-- Exact pure-silent `g = 0` `v7.34` `(W_IND_SIL, W_TOT_SIL)` with monotone suffix-max across `ci = 3, 2, 1, 0`. -/
def wIndTotSil4Rat (b s1 ci k1 : ℕ) : ℚ × ℚ :=
  let raw (c : ℕ) := wIndTotRaw4Rat b s1 c 0 k1
  let p3 := raw 3
  if ci ≥ 3 then p3
  else
    let p2 := let q := raw 2; (max q.1 p3.1, max q.2 p3.2)
    if ci = 2 then p2
    else
      let p1 := let q := raw 1; (max q.1 p2.1, max q.2 p2.2)
      if ci = 1 then p1
      else let q := raw 0; (max q.1 p1.1, max q.2 p1.2)

def wIndTotSil4DyN (b s1 ci k1 : ℕ) : DyN × DyN :=
  let raw (c : ℕ) := wIndTotRaw4DyN b s1 c 0 k1
  let p3 := raw 3
  if ci ≥ 3 then p3
  else
    let p2 := let q := raw 2; (DyN.maxUp q.1 p3.1, DyN.maxUp q.2 p3.2)
    if ci = 2 then p2
    else
      let p1 := let q := raw 1; (DyN.maxUp q.1 p2.1, DyN.maxUp q.2 p2.2)
      if ci = 1 then p1
      else let q := raw 0; (DyN.maxUp q.1 p1.1, DyN.maxUp q.2 p1.2)

theorem wIndTotSil4DyN_sound (b s1 ci k1 : ℕ) :
    (wIndTotSil4Rat b s1 ci k1).1 ≤ (wIndTotSil4DyN b s1 ci k1).1.toRat ∧
    (wIndTotSil4Rat b s1 ci k1).2 ≤ (wIndTotSil4DyN b s1 ci k1).2.toRat := by
  unfold wIndTotSil4Rat wIndTotSil4DyN
  dsimp only
  have h3 := wIndTotRaw4DyN_sound b s1 3 0 k1
  have h2 := wIndTotRaw4DyN_sound b s1 2 0 k1
  have h1 := wIndTotRaw4DyN_sound b s1 1 0 k1
  have h0 := wIndTotRaw4DyN_sound b s1 0 0 k1
  split_ifs
  · exact h3
  · exact ⟨max2_le h2.1 h3.1, max2_le h2.2 h3.2⟩
  · exact ⟨max2_le h1.1 (max2_le h2.1 h3.1), max2_le h1.2 (max2_le h2.2 h3.2)⟩
  · exact ⟨max2_le h0.1 (max2_le h1.1 (max2_le h2.1 h3.1)),
           max2_le h0.2 (max2_le h1.2 (max2_le h2.2 h3.2))⟩

/-! ### 3. Exact `k₁ ≥ 10` (`L₁ ≠ L₂` Sandwich + Upper/Lower `atom`, ZERO First-Entry!) -/

def wIndTotKge10RawRat (b s1 ci gCoh k1 : ℕ) : ℚ × ℚ :=
  let i1 := 5 * b + 1 + s1
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then (0, 0)
  else
    let lo := max (i1 + 1) (l2StartCal4 b ci)
    if lo ≤ L1 then (1, 1)
    else
      let wa := waCalN k1
      let ws1 := if gCoh = 0 then max (wSilCohRat b 0 L1) (wsOnRat b s1 L1) else wSilCohRat b gCoh L1
      let wt0 := min ((wa : ℚ) * ws1) 1
      let wsB := ws1 * invBaseRat
      let hiI := maxRangeRat lo 48 (fun L2 =>
        if L1 < L2 then min (wsB * atomRatN (L2 - L1)) 1 else atomRatN (L1 - L2))
      let hiT := maxRangeRat lo 48 (fun L2 =>
        if L1 < L2 then
          min (min (wsB * min 1 (preimgRateRat wa (L2 - L1))) 1)
              ((wa : ℚ) * min (wsB * atomRatN (L2 - L1)) 1)
        else min ((wa : ℚ) * atomRatN (L1 - L2)) 1)
      (min (max ws1 hiI) 1, min (max wt0 hiT) 1)

def wIndTotKge10RawDyN (b s1 ci gCoh k1 : ℕ) : DyN × DyN :=
  let i1 := 5 * b + 1 + s1
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then (DyN.zero, DyN.zero)
  else
    let lo := max (i1 + 1) (l2StartCal4 b ci)
    if lo ≤ L1 then (DyN.one, DyN.one)
    else
      let wa := waCalN k1
      let waD := ofNatUp wa
      let ws1 := if gCoh = 0 then DyN.maxUp (wSilCohDyN b 0 L1) (wsOnDyN b s1 L1) else wSilCohDyN b gCoh L1
      let wt0 := clamp1DyN (DyN.mulUp waD ws1)
      let wsB := DyN.mulUp ws1 invBaseDyN
      let hiI := maxRangeDyN lo 48 (fun L2 =>
        if L1 < L2 then clamp1DyN (DyN.mulUp wsB (atomDyN (L2 - L1))) else atomDyN (L1 - L2))
      let hiT := maxRangeDyN lo 48 (fun L2 =>
        if L1 < L2 then
          let vi := clamp1DyN (DyN.mulUp wsB (atomDyN (L2 - L1)))
          minDyN (clamp1DyN (DyN.mulUp wsB (preimgRateDyN wa (L2 - L1)))) (DyN.mulUp waD vi)
        else clamp1DyN (DyN.mulUp waD (atomDyN (L1 - L2))))
      (clamp1DyN (DyN.maxUp ws1 hiI), clamp1DyN (DyN.maxUp wt0 hiT))

theorem wIndTotKge10RawDyN_sound (b s1 ci gCoh k1 : ℕ) :
    (wIndTotKge10RawRat b s1 ci gCoh k1).1 ≤ (wIndTotKge10RawDyN b s1 ci gCoh k1).1.toRat ∧
    (wIndTotKge10RawRat b s1 ci gCoh k1).2 ≤ (wIndTotKge10RawDyN b s1 ci gCoh k1).2.toRat := by
  unfold wIndTotKge10RawRat wIndTotKge10RawDyN
  dsimp only
  set i1 := 5 * b + 1 + s1
  set L1 := i1 + k1
  by_cases hL : L1 < 10 ∨ 49 ≤ L1
  · rw [if_pos hL, if_pos hL]; simp [DyN.toRat_zero]
  · rw [if_neg hL, if_neg hL]
    set lo := max (i1 + 1) (l2StartCal4 b ci)
    by_cases hlo : lo ≤ L1
    · rw [if_pos hlo, if_pos hlo]; simp [DyN.toRat_one]
    · rw [if_neg hlo, if_neg hlo]
      set wa := waCalN k1
      set wsR := if gCoh = 0 then max (wSilCohRat b 0 L1) (wsOnRat b s1 L1) else wSilCohRat b gCoh L1
      set wsD := if gCoh = 0 then DyN.maxUp (wSilCohDyN b 0 L1) (wsOnDyN b s1 L1) else wSilCohDyN b gCoh L1
      have hws_nn : 0 ≤ wsR := by
        dsimp only [wsR]; split_ifs
        · exact le_trans (wSilCohRat_nn b 0 L1) (le_max_left _ _)
        · exact wSilCohRat_nn b gCoh L1
      have hws_le : wsR ≤ wsD.toRat := by
        dsimp only [wsR, wsD]; split_ifs
        · exact max2_le (wSilCohDyN_sound b 0 L1) (wsOnDyN_sound b s1 L1)
        · exact wSilCohDyN_sound b gCoh L1
      have hwsB : wsR * invBaseRat ≤ (DyN.mulUp wsD invBaseDyN).toRat :=
        mul_le_mulUp (by unfold invBaseRat; positivity) hws_le invBaseDyN_sound
      constructor
      · refine clamp1_le (max2_le hws_le (maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_))
        split_ifs
        · exact clamp1_le (mul_le_mulUp (atomRatN_nn _) hwsB (atomDyN_sound_all _))
        · exact atomDyN_sound_all _
      · refine clamp1_le (max2_le (clamp1_le (mul_le_mulUp hws_nn (toRat_ofNatUp wa) hws_le))
          (maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_))
        split_ifs
        · have hvi_nn : 0 ≤ min (wsR * invBaseRat * atomRatN (L2 - L1)) 1 :=
            le_min (mul_nonneg (mul_nonneg hws_nn (by unfold invBaseRat; positivity)) (atomRatN_nn _)) (by norm_num)
          have hvi := clamp1_le (mul_le_mulUp (atomRatN_nn (L2 - L1)) hwsB (atomDyN_sound_all _))
          exact min2_le
            (clamp1_le (mul_le_mulUp (preimg_nn _ _) hwsB (preimgRateDyN_sound _ _)))
            (mul_le_mulUp hvi_nn (toRat_ofNatUp wa) hvi)
        · exact clamp1_le (mul_le_mulUp (atomRatN_nn _) (toRat_ofNatUp wa) (atomDyN_sound_all _))

/-- Final `v7.34` unified `(W_IND, W_TOT)` for ALL `k₁ ∈ 0..18` (`k₁ ≤ 9` uses `wIndTotCal4DyN`, `k₁ ≥ 10` uses `wIndTotKge10`). -/
def wIndTotV734DyN (b s1 ci gCoh k1 : ℕ) : DyN × DyN :=
  if k1 ≤ 9 then wIndTotCal4DyN b s1 ci gCoh k1
  else
    let p3 := wIndTotKge10RawDyN b s1 3 gCoh k1
    if ci ≥ 3 then p3
    else
      let p2 := let q := wIndTotKge10RawDyN b s1 2 gCoh k1; (DyN.maxUp q.1 p3.1, DyN.maxUp q.2 p3.2)
      if ci = 2 then p2
      else
        let p1 := let q := wIndTotKge10RawDyN b s1 1 gCoh k1; (DyN.maxUp q.1 p2.1, DyN.maxUp q.2 p2.2)
        if ci = 1 then p1
        else let q := wIndTotKge10RawDyN b s1 0 gCoh k1; (DyN.maxUp q.1 p1.1, DyN.maxUp q.2 p1.2)

#print axioms wEvaV734DyN_sound
#print axioms wIndTotSil4DyN_sound
#print axioms wIndTotKge10RawDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExV734
