import Track2WExTableSound

/-!
# Track2WExFrSound: Exact Rational Upper-Bound Soundness for Calendar-Block Fresh-Root `W_IND_FR`, `W_TOT_FR`

Pure-`Nat` module (`< 1.8 GiB` RSS). Factored into `frHiInd_sound` / `frHiTot_sound` so elaboration
completes in `< 10s` with `[propext, Classical.choice, Quot.sound]` ONLY.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExFrSound

open Track2NatDyadic
open Track2EventBDP
open Track2WExDef
open Track2EventBGold
open Track2WExTable
open Track2WExTableSound
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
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

private theorem rootInit_nn (L : ℕ) : 0 ≤ rootInitRat L := by
  unfold rootInitRat
  split_ifs
  · exact le_rfl
  · dsimp only; positivity

private theorem b0_nn (L : ℕ) : 0 ≤ block0InnerInitRat L := by
  unfold block0InnerInitRat
  split_ifs
  · exact le_rfl
  · dsimp only; positivity

private theorem b1_nn (L : ℕ) : 0 ≤ block1InitRat L := by
  unfold block1InitRat
  split_ifs
  · exact le_rfl
  · dsimp only; positivity

private theorem wSilCoh_nn (b gCoh L : ℕ) : 0 ≤ wSilCohRat b gCoh L := by
  unfold wSilCohRat
  split_ifs
  · exact le_rfl
  · match b, gCoh with
    | 1, 0 => exact b0_nn L
    | 1, 1 => exact rootInit_nn L
    | 1, _ + 2 => exact le_rfl
    | 2, 0 => exact b1_nn L
    | 2, 1 => exact b0_nn L
    | 2, _ + 2 => exact rootInit_nn L
    | 3, 0 => exact maxRange_nn _ _ _
    | 3, 1 => exact b1_nn L
    | 3, _ + 2 => exact le_trans (rootInit_nn L) (le_max_left _ _)
    | 4, 0 => exact maxRange_nn _ _ _
    | 4, 1 => exact maxRange_nn _ _ _
    | 4, _ + 2 => exact le_trans (rootInit_nn L) (le_max_left _ _)
    | 0, 0 | _ + 5, 0 => exact maxRange_nn _ _ _
    | 0, 1 | _ + 5, 1 => exact maxRange_nn _ _ _
    | 0, _ + 2 | _ + 5, _ + 2 => exact le_trans (maxRange_nn _ _ _) (le_max_left _ _)

def frHiIndRat (L lo : ℕ) (ws1 : ℚ) : ℚ :=
  maxRangeRat lo 48 (fun L2 =>
    if L < L2 then min (ws1 * invBaseRat * atomRatN (L2 - L)) 1
    else if L2 < L then atomRatN (L - L2)
    else 1)

def frHiTotRat (L wa lo : ℕ) (ws1 : ℚ) : ℚ :=
  maxRangeRat lo 48 (fun L2 =>
    if L < L2 then
      min (min (ws1 * invBaseRat * min 1 (preimgRateRat wa (L2 - L))) 1)
          ((wa : ℚ) * min (ws1 * invBaseRat * atomRatN (L2 - L)) 1)
    else if L2 < L then min 1 (revTotRat wa (L - L2))
    else 1)

private theorem frHiInd_sound (L lo : ℕ) {ws1 : ℚ} {wsD : DyN} (hle : ws1 ≤ wsD.toRat) :
    frHiIndRat L lo ws1 ≤
      (maxRangeDyN lo 48 (fun L2 =>
        if L < L2 then clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (atomDyN (L2 - L)))
        else if L2 < L then atomDyN (L - L2)
        else DyN.one)).toRat := by
  unfold frHiIndRat
  have hwsB : ws1 * invBaseRat ≤ (wsD.mulUp invBaseDyN).toRat :=
    mul_le_mulUp (by unfold invBaseRat; positivity) hle invBaseDyN_sound
  refine maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_
  by_cases hlt : L < L2
  · rw [if_pos hlt, if_pos hlt]; exact clamp1_le (mul_le_mulUp (atomRatN_nn _) hwsB (atomDyN_sound_all _))
  · rw [if_neg hlt, if_neg hlt]
    by_cases hgt : L2 < L
    · rw [if_pos hgt, if_pos hgt]; exact atomDyN_sound_all _
    · rw [if_neg hgt, if_neg hgt]; simp [DyN.toRat_one]

private theorem frHiTot_sound (L wa lo : ℕ) {ws1 : ℚ} {wsD : DyN}
    (hnn : 0 ≤ ws1) (hle : ws1 ≤ wsD.toRat) :
    frHiTotRat L wa lo ws1 ≤
      (maxRangeDyN lo 48 (fun L2 =>
        if L < L2 then
          minDyN (clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L2 - L))))
                 ((ofNatUp wa).mulUp (clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (atomDyN (L2 - L)))))
        else if L2 < L then revTotDyN wa (L - L2)
        else DyN.one)).toRat := by
  unfold frHiTotRat
  have hwsB : ws1 * invBaseRat ≤ (wsD.mulUp invBaseDyN).toRat :=
    mul_le_mulUp (by unfold invBaseRat; positivity) hle invBaseDyN_sound
  refine maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_
  by_cases hlt : L < L2
  · rw [if_pos hlt, if_pos hlt]
    have hvi_nn : 0 ≤ min (ws1 * invBaseRat * atomRatN (L2 - L)) 1 :=
      le_min (mul_nonneg (mul_nonneg hnn (by unfold invBaseRat; positivity)) (atomRatN_nn _)) (by norm_num)
    have hvi := clamp1_le (mul_le_mulUp (atomRatN_nn (L2 - L)) hwsB (atomDyN_sound_all _))
    exact min2_le
      (clamp1_le (mul_le_mulUp (preimg_nn _ _) hwsB (preimgRateDyN_sound _ _)))
      (mul_le_mulUp hvi_nn (toRat_ofNatUp wa) hvi)
  · rw [if_neg hlt, if_neg hlt]
    by_cases hgt : L2 < L
    · rw [if_pos hgt, if_pos hgt]; exact revTotDyN_sound _ _
    · rw [if_neg hgt, if_neg hgt]; simp [DyN.toRat_one]

def frWsRat (b L gCoh : ℕ) : ℚ :=
  if gCoh = 0 then
    max (wSilCohRat b 0 L) (maxRangeRat (5 * b) (min (5 * b + 4) (L - 1)) (fun e => wSilSingleRat e L))
  else wSilCohRat b gCoh L

/-- Exact rational Calendar-Block Fresh-Root `(W_IND_FR, W_TOT_FR)`. -/
def wIndTotFrCalRat (b L ci gCoh d : ℕ) : ℚ × ℚ :=
  if L < 10 ∨ 49 ≤ L ∨ L < 5 * b + 2 then (0, 0)
  else
    let lo := max 10 (l2StartCal b ci)
    if lo ≤ L then (1, 1)
    else
      let wa : ℕ := 2 ^ d + 1
      let ws1 := frWsRat b L gCoh
      let wt0 := min ((wa : ℚ) * ws1) 1
      if ws1 = 0 then (0, 0)
      else (min (max ws1 (frHiIndRat L lo ws1)) 1, min (max wt0 (frHiTotRat L wa lo ws1)) 1)

private theorem wIndTotFrCalDyN_inner_sound (L wa lo : ℕ) {wsR : ℚ} {wsD : DyN}
    (hws_nn : 0 ≤ wsR) (hws_le : wsR ≤ wsD.toRat) :
    (if wsR = 0 then ((0 : ℚ), (0 : ℚ))
     else (min (max wsR (frHiIndRat L lo wsR)) 1,
           min (max (min ((wa : ℚ) * wsR) 1) (frHiTotRat L wa lo wsR)) 1)).1 ≤
    (if wsD.m = 0 then (DyN.zero, DyN.zero)
     else (clamp1DyN (DyN.maxUp wsD (maxRangeDyN lo 48 (fun L2 =>
             if L < L2 then clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (atomDyN (L2 - L)))
             else if L2 < L then atomDyN (L - L2) else DyN.one))),
           clamp1DyN (DyN.maxUp (clamp1DyN ((ofNatUp wa).mulUp wsD)) (maxRangeDyN lo 48 (fun L2 =>
             if L < L2 then minDyN (clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L2 - L))))
                                   ((ofNatUp wa).mulUp (clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (atomDyN (L2 - L)))))
             else if L2 < L then revTotDyN wa (L - L2) else DyN.one))))).1.toRat ∧
    (if wsR = 0 then ((0 : ℚ), (0 : ℚ))
     else (min (max wsR (frHiIndRat L lo wsR)) 1,
           min (max (min ((wa : ℚ) * wsR) 1) (frHiTotRat L wa lo wsR)) 1)).2 ≤
    (if wsD.m = 0 then (DyN.zero, DyN.zero)
     else (clamp1DyN (DyN.maxUp wsD (maxRangeDyN lo 48 (fun L2 =>
             if L < L2 then clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (atomDyN (L2 - L)))
             else if L2 < L then atomDyN (L - L2) else DyN.one))),
           clamp1DyN (DyN.maxUp (clamp1DyN ((ofNatUp wa).mulUp wsD)) (maxRangeDyN lo 48 (fun L2 =>
             if L < L2 then minDyN (clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L2 - L))))
                                   ((ofNatUp wa).mulUp (clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (atomDyN (L2 - L)))))
             else if L2 < L then revTotDyN wa (L - L2) else DyN.one))))).2.toRat := by
  by_cases hws0 : wsR = 0
  · rw [if_pos hws0]
    by_cases hdm0 : wsD.m = 0
    · rw [if_pos hdm0]; simp [DyN.toRat_zero]
    · rw [if_neg hdm0]; exact ⟨DyN.toRat_nonneg _, DyN.toRat_nonneg _⟩
  · rw [if_neg hws0]
    have hdm0 : wsD.m ≠ 0 := fun hm => hws0 (le_antisymm (by
      have : wsD.toRat = 0 := by simp [DyN.toRat, hm]
      linarith) hws_nn)
    rw [if_neg hdm0]
    have hwt0 : min ((wa : ℚ) * wsR) 1 ≤ (clamp1DyN ((ofNatUp wa).mulUp wsD)).toRat :=
      clamp1_le (mul_le_mulUp hws_nn (toRat_ofNatUp wa) hws_le)
    exact ⟨clamp1_le (max2_le hws_le (frHiInd_sound L lo hws_le)),
           clamp1_le (max2_le hwt0 (frHiTot_sound L wa lo hws_nn hws_le))⟩

theorem wIndTotFrCalDyN_sound (b L ci gCoh d : ℕ) :
    (wIndTotFrCalRat b L ci gCoh d).1 ≤ (wIndTotFrCalDyN b L ci gCoh d).1.toRat ∧
    (wIndTotFrCalRat b L ci gCoh d).2 ≤ (wIndTotFrCalDyN b L ci gCoh d).2.toRat := by
  unfold wIndTotFrCalRat wIndTotFrCalDyN
  dsimp only
  by_cases hL : L < 10 ∨ 49 ≤ L ∨ L < 5 * b + 2
  · rw [if_pos hL, if_pos hL]; simp [DyN.toRat_zero]
  · rw [if_neg hL, if_neg hL]
    by_cases hlo : max 10 (l2StartCal b ci) ≤ L
    · rw [if_pos hlo, if_pos hlo]; simp [DyN.toRat_one]
    · rw [if_neg hlo, if_neg hlo]
      have hws_nn : 0 ≤ frWsRat b L gCoh := by
        unfold frWsRat; split_ifs
        · exact le_trans (wSilCoh_nn b 0 L) (le_max_left _ _)
        · exact wSilCoh_nn b gCoh L
      have hws_le : frWsRat b L gCoh ≤
          (if gCoh = 0 then
            DyN.maxUp (wSilCohDyN b 0 L) (maxRangeDyN (5 * b) (min (5 * b + 4) (L - 1)) (fun e => wSilSingleDyN e L))
           else wSilCohDyN b gCoh L).toRat := by
        unfold frWsRat; split_ifs
        · exact max2_le (wSilCohDyN_sound b 0 L) (maxRangeDyN_sound _ _ _ _ fun e _ _ => wSilSingleDyN_sound e L)
        · exact wSilCohDyN_sound b gCoh L
      exact wIndTotFrCalDyN_inner_sound L (2 ^ d + 1) (max 10 (l2StartCal b ci)) hws_nn hws_le

#print axioms wIndTotFrCalDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExFrSound
