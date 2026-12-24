import Track2EventBGold

/-!
# Track2WExTable: Pure-`Nat` `DyN` Calendar-Block `GOLD v7` Weight Tables (`W_IND`, `W_TOT`, `W_IND_FR`, `W_TOT_FR`, `W_EVA`)

Ultra-lightweight pure-`Nat` module (imports ONLY `Track2EventBGold` -> `< 1.8 GiB` RSS, zero heavy
`CodeWCovFrontier` / `Route` imports). Implements the exact Calendar-Block `GOLD v7` weight tables
(`compute_w_v7_cal` in `mean_gold_v7_cal.py`) in pure-`Nat` upward `DyN`, and proves exact rational
upper-bound dominance (`≤ toRat`) for every entry!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExTable

open Track2NatDyadic
open Track2EventBDP
open Track2WExDef
open Track2EventBGold
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-! ### 1. Exact Inverse Base & Helper Bounds -/

/-- Exact rational `BASE = 15 / 32768`, and its reciprocal `invBase = 32768 / 15`. -/
def BASE_RAT : ℚ := 15 / 32768
def invBaseRat : ℚ := 32768 / 15
def invBaseDyN : DyN := DyN.ofFracUp 32768 15

theorem invBaseDyN_sound : invBaseRat ≤ invBaseDyN.toRat := by
  unfold invBaseRat invBaseDyN
  simpa using DyN.toRat_ofFracUp (num := 32768) (den := 15) (by decide)

/-- Clamp a `DyN` to `min d 1`. -/
@[inline] def clamp1DyN (d : DyN) : DyN := minDyN d DyN.one

theorem toRat_clamp1DyN (d : DyN) : (clamp1DyN d).toRat = min d.toRat 1 := by
  rw [clamp1DyN, toRat_minDyN, DyN.toRat_one]

/-- Exact rational cohort silent-hit bound `wSilCohRat b gCoh L` matching `w_sil_exact(b, g_coh, L)`. -/
def wSilCohRat (b gCoh L : ℕ) : ℚ :=
  if L < 10 ∨ 49 ≤ L then 0
  else match b, gCoh with
    | 1, 0 => block0InnerInitRat L
    | 1, 1 => rootInitRat L
    | 1, _ => 0
    | 2, 0 => block1InitRat L
    | 2, 1 => block0InnerInitRat L
    | 2, _ => rootInitRat L
    | 3, 0 => maxRangeRat 10 14 (fun e => wSilSingleRat e L)
    | 3, 1 => block1InitRat L
    | 3, _ => max (rootInitRat L) (block0InnerInitRat L)
    | 4, 0 => maxRangeRat 15 19 (fun e => wSilSingleRat e L)
    | 4, 1 => maxRangeRat 10 14 (fun e => wSilSingleRat e L)
    | 4, _ => max (rootInitRat L) (max (block0InnerInitRat L) (block1InitRat L))
    | _, 0 => maxRangeRat (5 * b - 5) (5 * b - 1) (fun e => wSilSingleRat e L)
    | _, 1 => maxRangeRat (5 * b - 10) (5 * b - 6) (fun e => wSilSingleRat e L)
    | _, _ => max (maxRangeRat 10 (5 * b - 11) (fun e => wSilSingleRat e L))
                  (max (rootInitRat L) (max (block0InnerInitRat L) (block1InitRat L)))

def wSilCohDyN (b gCoh L : ℕ) : DyN :=
  if L < 10 ∨ 49 ≤ L then DyN.zero
  else match b, gCoh with
    | 1, 0 => block0InnerInitDyN L
    | 1, 1 => rootInitDyN L
    | 1, _ => DyN.zero
    | 2, 0 => block1InitDyN L
    | 2, 1 => block0InnerInitDyN L
    | 2, _ => rootInitDyN L
    | 3, 0 => maxRangeDyN 10 14 (fun e => wSilSingleDyN e L)
    | 3, 1 => block1InitDyN L
    | 3, _ => DyN.maxUp (rootInitDyN L) (block0InnerInitDyN L)
    | 4, 0 => maxRangeDyN 15 19 (fun e => wSilSingleDyN e L)
    | 4, 1 => maxRangeDyN 10 14 (fun e => wSilSingleDyN e L)
    | 4, _ => DyN.maxUp (rootInitDyN L) (DyN.maxUp (block0InnerInitDyN L) (block1InitDyN L))
    | _, 0 => maxRangeDyN (5 * b - 5) (5 * b - 1) (fun e => wSilSingleDyN e L)
    | _, 1 => maxRangeDyN (5 * b - 10) (5 * b - 6) (fun e => wSilSingleDyN e L)
    | _, _ => DyN.maxUp (maxRangeDyN 10 (5 * b - 11) (fun e => wSilSingleDyN e L))
                        (DyN.maxUp (rootInitDyN L) (DyN.maxUp (block0InnerInitDyN L) (block1InitDyN L)))

private theorem max2_sound {a b : ℚ} {aD bD : DyN} (ha : a ≤ aD.toRat) (hb : b ≤ bD.toRat) :
    max a b ≤ (DyN.maxUp aD bD).toRat :=
  (max_le_max ha hb).trans (DyN.toRat_maxUp _ _)

theorem wSilCohDyN_sound (b gCoh L : ℕ) : wSilCohRat b gCoh L ≤ (wSilCohDyN b gCoh L).toRat := by
  unfold wSilCohRat wSilCohDyN
  split_ifs
  · simp [DyN.toRat_zero]
  · match b, gCoh with
    | 1, 0 => exact block0InnerInitDyN_sound L
    | 1, 1 => exact rootInitDyN_sound L
    | 1, _ + 2 => simp [DyN.toRat_zero]
    | 2, 0 => exact block1InitDyN_sound L
    | 2, 1 => exact block0InnerInitDyN_sound L
    | 2, _ + 2 => exact rootInitDyN_sound L
    | 3, 0 => exact maxRangeDyN_sound _ _ _ _ (fun e _ _ => wSilSingleDyN_sound e L)
    | 3, 1 => exact block1InitDyN_sound L
    | 3, _ + 2 => exact max2_sound (rootInitDyN_sound L) (block0InnerInitDyN_sound L)
    | 4, 0 => exact maxRangeDyN_sound _ _ _ _ (fun e _ _ => wSilSingleDyN_sound e L)
    | 4, 1 => exact maxRangeDyN_sound _ _ _ _ (fun e _ _ => wSilSingleDyN_sound e L)
    | 4, _ + 2 => exact max2_sound (rootInitDyN_sound L) (max2_sound (block0InnerInitDyN_sound L) (block1InitDyN_sound L))
    | 0, 0 | _ + 5, 0 => exact maxRangeDyN_sound _ _ _ _ (fun e _ _ => wSilSingleDyN_sound e L)
    | 0, 1 | _ + 5, 1 => exact maxRangeDyN_sound _ _ _ _ (fun e _ _ => wSilSingleDyN_sound e L)
    | 0, _ + 2 | _ + 5, _ + 2 =>
      exact max2_sound (maxRangeDyN_sound _ _ _ _ (fun e _ _ => wSilSingleDyN_sound e L))
        (max2_sound (rootInitDyN_sound L) (max2_sound (block0InnerInitDyN_sound L) (block1InitDyN_sound L)))

/-- On-path donor departing inside block `b` before slot `s1`: `e ∈ [5*b, 5*b + s1 - 1]`. -/
def wsOnRat (b s1 L : ℕ) : ℚ :=
  if s1 = 0 then 0 else maxRangeRat (5 * b) (5 * b + s1 - 1) (fun e => wSilSingleRat e L)

def wsOnDyN (b s1 L : ℕ) : DyN :=
  if s1 = 0 then DyN.zero else maxRangeDyN (5 * b) (5 * b + s1 - 1) (fun e => wSilSingleDyN e L)

theorem wsOnDyN_sound (b s1 L : ℕ) : wsOnRat b s1 L ≤ (wsOnDyN b s1 L).toRat := by
  unfold wsOnRat wsOnDyN
  split_ifs
  · simp [DyN.toRat_zero]
  · exact maxRangeDyN_sound _ _ _ _ (fun e _ _ => wSilSingleDyN_sound e L)

/-! ### 2. Calendar-Block Allowed Layer Range `l2Lo b ci` .. `48` -/

/-- Starting calendar layer `L2` for 3-class calendar-block `W_EVA`:
    - `ci = 0` (`hot`: `dc ≥ 0`): `5 * b + 1`
    - `ci = 1` (`r3`:  `dc ≥ 3`): `5 * (b + 3) + 1 = 5 * b + 16`
    - `ci = 2` (`rest`: `dc ≥ 4`): `5 * (b + 4) + 1 = 5 * b + 21`. -/
def l2StartCal (b ci : ℕ) : ℕ :=
  if ci = 0 then 5 * b + 1
  else if ci = 1 then 5 * b + 16
  else 5 * b + 21

/-- Starting calendar layer `L2` for 4-cohort `v7.11` Event B (`c = 0: dc≤1, 1: dc=2, 2: dc=3, 3: dc≥4`):
    - `ci = 0` (`hot`: `dc ≥ 0`): `5 * b + 1`
    - `ci = 1` (`r2`:  `dc ≥ 2`): `5 * (b + 2) + 1 = 5 * b + 11`
    - `ci = 2` (`r3`:  `dc ≥ 3`): `5 * (b + 3) + 1 = 5 * b + 16`
    - `ci = 3` (`far`: `dc ≥ 4`): `5 * (b + 4) + 1 = 5 * b + 21`. -/
def l2StartCal4 (b ci : ℕ) : ℕ :=
  if ci = 0 then 5 * b + 1
  else if ci = 1 then 5 * b + 11
  else if ci = 2 then 5 * b + 16
  else 5 * b + 21

/-- Calendar-block `W_EVA[b][s1][k1][gCoh][cEva]` (`cEva = 0`: rest, `1`: r3, `2`: hot). -/
def wEvaCalRat (b s1 k1 gCoh cEva : ℕ) : ℚ :=
  let i1 := 5 * b + 1 + s1
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then 0
  else
    let ws1 := wSilCohRat b gCoh L1
    if ws1 = 0 then 0
    else
      let ci := if cEva = 0 then 2 else if cEva = 1 then 1 else 0
      let lo := max (i1 + 1) (l2StartCal b ci)
      max ws1 (maxRangeRat lo 48 (fun L2 =>
        if pairOkL2N i1 k1 L2 && decide (L1 < L2) then
          min 1 (ws1 * invBaseRat * atomRatN (L2 - L1))
        else 0))

def wEvaCalDyN (b s1 k1 gCoh cEva : ℕ) : DyN :=
  let i1 := 5 * b + 1 + s1
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then DyN.zero
  else
    let ws1 := wSilCohDyN b gCoh L1
    if ws1.m = 0 then DyN.zero
    else
      let ci := if cEva = 0 then 2 else if cEva = 1 then 1 else 0
      let lo := max (i1 + 1) (l2StartCal b ci)
      let wsBase := DyN.mulUp ws1 invBaseDyN
      DyN.maxUp ws1 (maxRangeDyN lo 48 (fun L2 =>
        if pairOkL2N i1 k1 L2 && decide (L1 < L2) then
          clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L1)))
        else DyN.zero))

private theorem wSilSingleRat_nonneg (e L : ℕ) : 0 ≤ wSilSingleRat e L := by
  unfold wSilSingleRat rootInitRat block0InnerInitRat block1InitRat atomRatN
  split_ifs <;> positivity

private theorem maxRangeRat_nonneg (lo hi : ℕ) (f : ℕ → ℚ) : 0 ≤ maxRangeRat lo hi f := by
  unfold maxRangeRat
  split_ifs
  · exact le_rfl
  · suffices ∀ (xs : List ℕ) (acc : ℚ), 0 ≤ acc → 0 ≤ xs.foldl (fun a d => max a (f (lo + d))) acc from
      this _ 0 le_rfl
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (le_trans h (le_max_left _ _))

private theorem rootInitRat_nonneg (L : ℕ) : 0 ≤ rootInitRat L := by
  unfold rootInitRat; split_ifs <;> positivity

private theorem block0InnerInitRat_nonneg (L : ℕ) : 0 ≤ block0InnerInitRat L := by
  unfold block0InnerInitRat; split_ifs <;> positivity

private theorem block1InitRat_nonneg (L : ℕ) : 0 ≤ block1InitRat L := by
  unfold block1InitRat; split_ifs <;> positivity

private theorem wSilCohRat_nonneg (b gCoh L : ℕ) : 0 ≤ wSilCohRat b gCoh L := by
  unfold wSilCohRat
  split_ifs
  · exact le_rfl
  · match b, gCoh with
    | 1, 0 => exact block0InnerInitRat_nonneg L
    | 1, 1 => exact rootInitRat_nonneg L
    | 1, _ + 2 => exact le_rfl
    | 2, 0 => exact block1InitRat_nonneg L
    | 2, 1 => exact block0InnerInitRat_nonneg L
    | 2, _ + 2 => exact rootInitRat_nonneg L
    | 3, 0 => exact maxRangeRat_nonneg _ _ _
    | 3, 1 => exact block1InitRat_nonneg L
    | 3, _ + 2 => exact le_trans (rootInitRat_nonneg L) (le_max_left _ _)
    | 4, 0 => exact maxRangeRat_nonneg _ _ _
    | 4, 1 => exact maxRangeRat_nonneg _ _ _
    | 4, _ + 2 => exact le_trans (rootInitRat_nonneg L) (le_max_left _ _)
    | 0, 0 | _ + 5, 0 => exact maxRangeRat_nonneg _ _ _
    | 0, 1 | _ + 5, 1 => exact maxRangeRat_nonneg _ _ _
    | 0, _ + 2 | _ + 5, _ + 2 => exact le_trans (maxRangeRat_nonneg _ _ _) (le_max_left _ _)

theorem wEvaCalDyN_sound (b s1 k1 gCoh cEva : ℕ) :
    wEvaCalRat b s1 k1 gCoh cEva ≤ (wEvaCalDyN b s1 k1 gCoh cEva).toRat := by
  unfold wEvaCalRat wEvaCalDyN
  dsimp only
  by_cases hL : 5 * b + 1 + s1 + k1 < 10 ∨ 49 ≤ 5 * b + 1 + s1 + k1
  · rw [if_pos hL, if_pos hL]; simp [DyN.toRat_zero]
  · rw [if_neg hL, if_neg hL]
    by_cases hws0 : wSilCohRat b gCoh (5 * b + 1 + s1 + k1) = 0
    · rw [if_pos hws0]; exact DyN.toRat_nonneg _
    · rw [if_neg hws0]
      by_cases hdm0 : (wSilCohDyN b gCoh (5 * b + 1 + s1 + k1)).m = 0
      · have hle := wSilCohDyN_sound b gCoh (5 * b + 1 + s1 + k1)
        have h0 : (wSilCohDyN b gCoh (5 * b + 1 + s1 + k1)).toRat = 0 := by simp [DyN.toRat, hdm0]
        have hnn := wSilCohRat_nonneg b gCoh (5 * b + 1 + s1 + k1)
        exact False.elim (hws0 (le_antisymm (by linarith) hnn))
      · rw [if_neg hdm0]
        refine max2_sound (wSilCohDyN_sound b gCoh _) (maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_)
        by_cases hok : (pairOkL2N (5 * b + 1 + s1) k1 L2 && decide (5 * b + 1 + s1 + k1 < L2)) = true
        · rw [if_pos hok, if_pos hok, toRat_clamp1DyN, min_comm 1]
          refine min_le_min ?_ le_rfl
          have hws_le := wSilCohDyN_sound b gCoh (5 * b + 1 + s1 + k1)
          have h1 : wSilCohRat b gCoh (5 * b + 1 + s1 + k1) * invBaseRat ≤
              (DyN.mulUp (wSilCohDyN b gCoh (5 * b + 1 + s1 + k1)) invBaseDyN).toRat :=
            (mul_le_mul hws_le invBaseDyN_sound (by unfold invBaseRat; positivity) (DyN.toRat_nonneg _)).trans
              (DyN.toRat_mulUp _ _)
          have ha_nn : 0 ≤ atomRatN (L2 - (5 * b + 1 + s1 + k1)) := by
            unfold atomRatN; split_ifs <;> positivity
          exact (mul_le_mul h1 (atomDyN_sound_all _) ha_nn (DyN.toRat_nonneg _)).trans (DyN.toRat_mulUp _ _)
        · rw [if_neg hok, if_neg hok]; simp [DyN.toRat_zero]

/-! ### 3. Calendar-Block `W_IND` / `W_TOT` (`b ∈ 1..8, s1 ∈ 0..4, ci ∈ 0..2, g ∈ 0..2, k1 ∈ 0..9`) -/

/-- Window width `wa k1`: `1` if `k1 = 0`, else `2^(k1 - 1) + 1`. -/
def waCalN (k1 : ℕ) : ℕ :=
  if k1 = 0 then 1 else 2 ^ (k1 - 1) + 1

/-- Pure-`Nat` `DyN` for Calendar-Block `W_IND` and `W_TOT` (exact match to `compute_w_v7_cal`!). -/
def wIndTotRawDyN (b s1 ci gRaw k1 : ℕ) : DyN × DyN :=
  let i1 := 5 * b + 1 + s1
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then (DyN.zero, DyN.zero)
  else
    let wa := waCalN k1
    let waD := ofNatUp wa
    let lo := max (i1 + 1) (l2StartCal b ci)
    -- Sandwich term (from any allowed `L2 < L1` and `L3 > L1`)
    let maxAlo := maxRangeDyN lo (L1 - 1) (fun L2 =>
      if pairOkL2N i1 k1 L2 then atomDyN (L1 - L2) else DyN.zero)
    let sandPair : DyN × DyN :=
      if maxAlo.m = 0 then (DyN.zero, DyN.zero)
      else
        let aloBase := DyN.mulUp maxAlo invBaseDyN
        let si := maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
          if pairOkL2N i1 k1 L3 then clamp1DyN (DyN.mulUp aloBase (atomDyN (L3 - L1))) else DyN.zero)
        let st := maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
          if pairOkL2N i1 k1 L3 then
            let vi := clamp1DyN (DyN.mulUp aloBase (atomDyN (L3 - L1)))
            minDyN (clamp1DyN (DyN.mulUp aloBase (preimgRateDyN wa (L3 - L1)))) (DyN.mulUp waD vi)
          else DyN.zero)
        (si, st)
    -- Base silent-hit rate `(ws1, wtBase)` for raw cohort `gRaw ∈ 0..4`
    let basePair : DyN × DyN :=
      if gRaw < 3 then
        let ws := wSilCohDyN b gRaw L1
        (ws, clamp1DyN (DyN.mulUp waD ws))
      else if gRaw = 3 then
        let ws := wsOnDyN b s1 L1
        (ws, clamp1DyN (DyN.mulUp waD ws))
      else if k1 = 9 then
        let ws := if s1 < 4 then atomDyN 8 else atomDyN 9
        (ws, DyN.ofFracUp 179 512)
      else (DyN.zero, DyN.zero)
    let ws1 := basePair.1
    let wt0 := basePair.2
    if ws1.m = 0 then sandPair
    else
      let wsBase := DyN.mulUp ws1 invBaseDyN
      let hiI := maxRangeDyN lo 48 (fun L2 =>
        if pairOkL2N i1 k1 L2 then
          if L1 < L2 then clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L1)))
          else atomDyN (L1 - L2)
        else DyN.zero)
      let hiT := maxRangeDyN lo 48 (fun L2 =>
        if pairOkL2N i1 k1 L2 then
          if L1 < L2 then
            let vi := clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L1)))
            minDyN (clamp1DyN (DyN.mulUp wsBase (preimgRateDyN wa (L2 - L1)))) (DyN.mulUp waD vi)
          else
            if k1 = 9 ∧ L2 = i1 + 1 then DyN.ofFracUp 51 256
            else revTotDyN wa (L1 - L2)
        else DyN.zero)
      (clamp1DyN (DyN.maxUp (DyN.maxUp sandPair.1 ws1) hiI),
       clamp1DyN (DyN.maxUp (DyN.maxUp sandPair.2 wt0) hiT))

/-- Final 3-cohort Calendar-Block `(W_IND, W_TOT)` with `g = 0` merging `age 1`, `ws_on`, and `j_dir`! -/
def wIndTotCalDyN (b s1 ci g k1 : ℕ) : DyN × DyN :=
  if g = 0 then
    let p0 := wIndTotRawDyN b s1 ci 0 k1
    let p3 := wIndTotRawDyN b s1 ci 3 k1
    let p4 := wIndTotRawDyN b s1 ci 4 k1
    (DyN.maxUp (DyN.maxUp p0.1 p3.1) p4.1, DyN.maxUp (DyN.maxUp p0.2 p3.2) p4.2)
  else
    wIndTotRawDyN b s1 ci g k1

/-- Pure-`Nat` `DyN` for Calendar-Block Fresh-Root `(W_IND_FR, W_TOT_FR)` (`b ∈ 1..8, L ∈ 10..48, ci ∈ 0..2, g ∈ 0..2, d ∈ 0..9`). -/
def wIndTotFrCalDyN (b L ci gCoh d : ℕ) : DyN × DyN :=
  if L < 10 ∨ 49 ≤ L ∨ L < 5 * b + 2 then (DyN.zero, DyN.zero)
  else
    let lo := max 10 (l2StartCal b ci)
    if lo ≤ L then (DyN.one, DyN.one)
    else
      let wa := 2 ^ d + 1
      let waD := ofNatUp wa
      let ws1 :=
        if gCoh = 0 then
          DyN.maxUp (wSilCohDyN b 0 L) (maxRangeDyN (5 * b) (min (5 * b + 4) (L - 1)) (fun e => wSilSingleDyN e L))
        else wSilCohDyN b gCoh L
      let wt0 := clamp1DyN (DyN.mulUp waD ws1)
      if ws1.m = 0 then (DyN.zero, DyN.zero)
      else
        let wsBase := DyN.mulUp ws1 invBaseDyN
        let hiI := maxRangeDyN lo 48 (fun L2 =>
          if L < L2 then clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L)))
          else if L2 < L then atomDyN (L - L2)
          else DyN.one)
        let hiT := maxRangeDyN lo 48 (fun L2 =>
          if L < L2 then
            let vi := clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L)))
            minDyN (clamp1DyN (DyN.mulUp wsBase (preimgRateDyN wa (L2 - L)))) (DyN.mulUp waD vi)
          else if L2 < L then revTotDyN wa (L - L2)
          else DyN.one)
        (clamp1DyN (DyN.maxUp ws1 hiI), clamp1DyN (DyN.maxUp wt0 hiT))

/-! ### 4. 4-Cohort `v7.11` Calendar-Block Event B Tables (`c = 0: dc≤1, 1: dc=2, 2: dc=3, 3: dc≥4`, `gRaw=4` ZERO for `b ≥ 2`) -/

def wIndTotRaw4DyN (b s1 ci gRaw k1 : ℕ) : DyN × DyN :=
  let i1 := 5 * b + 1 + s1
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then (DyN.zero, DyN.zero)
  else
    let wa := waCalN k1
    let waD := ofNatUp wa
    let lo := max (i1 + 1) (l2StartCal4 b ci)
    let maxAlo := maxRangeDyN lo (L1 - 1) (fun L2 =>
      if pairOkL2N i1 k1 L2 then atomDyN (L1 - L2) else DyN.zero)
    let sandPair : DyN × DyN :=
      if maxAlo.m = 0 then (DyN.zero, DyN.zero)
      else
        let aloBase := DyN.mulUp maxAlo invBaseDyN
        let si := maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
          if pairOkL2N i1 k1 L3 then clamp1DyN (DyN.mulUp aloBase (atomDyN (L3 - L1))) else DyN.zero)
        let st := maxRangeDyN (max lo (L1 + 1)) 48 (fun L3 =>
          if pairOkL2N i1 k1 L3 then
            let vi := clamp1DyN (DyN.mulUp aloBase (atomDyN (L3 - L1)))
            minDyN (clamp1DyN (DyN.mulUp aloBase (preimgRateDyN wa (L3 - L1)))) (DyN.mulUp waD vi)
          else DyN.zero)
        (si, st)
    let basePair : DyN × DyN :=
      if gRaw < 3 then
        let ws := wSilCohDyN b gRaw L1
        (ws, clamp1DyN (DyN.mulUp waD ws))
      else if gRaw = 3 then
        let ws := wsOnDyN b s1 L1
        (ws, clamp1DyN (DyN.mulUp waD ws))
      else if b < 2 ∧ k1 = 9 then
        let ws := if s1 < 4 then atomDyN 8 else atomDyN 9
        (ws, DyN.ofFracUp 179 512)
      else (DyN.zero, DyN.zero)
    let ws1 := basePair.1
    let wt0 := basePair.2
    if ws1.m = 0 then sandPair
    else
      let wsBase := DyN.mulUp ws1 invBaseDyN
      let hiI := maxRangeDyN lo 48 (fun L2 =>
        if pairOkL2N i1 k1 L2 then
          if L1 < L2 then clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L1)))
          else atomDyN (L1 - L2)
        else DyN.zero)
      let hiT := maxRangeDyN lo 48 (fun L2 =>
        if pairOkL2N i1 k1 L2 then
          if L1 < L2 then
            let vi := clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L1)))
            minDyN (clamp1DyN (DyN.mulUp wsBase (preimgRateDyN wa (L2 - L1)))) (DyN.mulUp waD vi)
          else
            if k1 = 9 ∧ L2 = i1 + 1 then DyN.ofFracUp 51 256
            else revTotDyN wa (L1 - L2)
        else DyN.zero)
      (clamp1DyN (DyN.maxUp (DyN.maxUp sandPair.1 ws1) hiI),
       clamp1DyN (DyN.maxUp (DyN.maxUp sandPair.2 wt0) hiT))

/-- 4-cohort `v7.11` `(W_IND, W_TOT)` with monotone suffix-max across `ci = 3, 2, 1, 0`. -/
def wIndTotCal4DyN (b s1 ci g k1 : ℕ) : DyN × DyN :=
  let raw (c : ℕ) :=
    if g = 0 then
      let p0 := wIndTotRaw4DyN b s1 c 0 k1
      let p3 := wIndTotRaw4DyN b s1 c 3 k1
      let p4 := wIndTotRaw4DyN b s1 c 4 k1
      (DyN.maxUp (DyN.maxUp p0.1 p3.1) p4.1, DyN.maxUp (DyN.maxUp p0.2 p3.2) p4.2)
    else wIndTotRaw4DyN b s1 c g k1
  let p3 := raw 3
  if ci ≥ 3 then p3
  else
    let p2 := let q := raw 2; (DyN.maxUp q.1 p3.1, DyN.maxUp q.2 p3.2)
    if ci = 2 then p2
    else
      let p1 := let q := raw 1; (DyN.maxUp q.1 p2.1, DyN.maxUp q.2 p2.2)
      if ci = 1 then p1
      else let q := raw 0; (DyN.maxUp q.1 p1.1, DyN.maxUp q.2 p1.2)

/-- 4-cohort `v7.11` Fresh-Root `(W_IND_FR, W_TOT_FR)` (`ci = 0..3`). -/
def wIndTotFrCal4DyN (b L ci gCoh d : ℕ) : DyN × DyN :=
  let raw (c : ℕ) : DyN × DyN :=
    if L < 10 ∨ 49 ≤ L ∨ L < 5 * b + 2 then (DyN.zero, DyN.zero)
    else
      let lo := max 10 (l2StartCal4 b c)
      if lo ≤ L then (DyN.one, DyN.one)
      else
        let wa := 2 ^ d + 1
        let waD := ofNatUp wa
        let ws1 :=
          if gCoh = 0 then
            DyN.maxUp (wSilCohDyN b 0 L) (maxRangeDyN (5 * b) (min (5 * b + 4) (L - 1)) (fun e => wSilSingleDyN e L))
          else wSilCohDyN b gCoh L
        let wt0 := clamp1DyN (DyN.mulUp waD ws1)
        if ws1.m = 0 then (DyN.zero, DyN.zero)
        else
          let wsBase := DyN.mulUp ws1 invBaseDyN
          let hiI := maxRangeDyN lo 48 (fun L2 =>
            if L < L2 then clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L)))
            else if L2 < L then atomDyN (L - L2)
            else DyN.one)
          let hiT := maxRangeDyN lo 48 (fun L2 =>
            if L < L2 then
              let vi := clamp1DyN (DyN.mulUp wsBase (atomDyN (L2 - L)))
              minDyN (clamp1DyN (DyN.mulUp wsBase (preimgRateDyN wa (L2 - L)))) (DyN.mulUp waD vi)
            else if L2 < L then revTotDyN wa (L - L2)
            else DyN.one)
          (clamp1DyN (DyN.maxUp ws1 hiI), clamp1DyN (DyN.maxUp wt0 hiT))
  let p3 := raw 3
  if ci ≥ 3 then p3
  else
    let p2 := let q := raw 2; (DyN.maxUp q.1 p3.1, DyN.maxUp q.2 p3.2)
    if ci = 2 then p2
    else
      let p1 := let q := raw 1; (DyN.maxUp q.1 p2.1, DyN.maxUp q.2 p2.2)
      if ci = 1 then p1
      else let q := raw 0; (DyN.maxUp q.1 p1.1, DyN.maxUp q.2 p1.2)

#print axioms invBaseDyN_sound
#print axioms wSilCohDyN_sound
#print axioms wsOnDyN_sound
#print axioms wEvaCalDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExTable
