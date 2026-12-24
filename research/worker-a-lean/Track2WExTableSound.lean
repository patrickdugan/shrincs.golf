import Track2WExTable

/-!
# Track2WExTableSound: Exact Rational Upper-Bound Soundness for Calendar-Block `W_IND`, `W_TOT`, `W_IND_FR`, `W_TOT_FR`

Pure-`Nat` module (`< 1.8 GiB` RSS). Factored into small helper definitions (`sandPairRat/DyN`,
`basePairRat/DyN`, `hiPairRat/DyN`) so elaboration completes in `< 10s` with `[propext, Classical.choice, Quot.sound]` ONLY.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExTableSound

open Track2NatDyadic
open Track2EventBDP
open Track2WExDef
open Track2EventBGold
open Track2WExTable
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

private theorem atomRatN_nonneg (g : ℕ) : 0 ≤ atomRatN g := by
  unfold atomRatN; split_ifs <;> positivity

private theorem preimgRateRat_nonneg (wa g : ℕ) : 0 ≤ min (1 : ℚ) (preimgRateRat wa g) :=
  le_min (by norm_num) (by unfold preimgRateRat; positivity)

private theorem maxRangeRat_nn (lo hi : ℕ) (f : ℕ → ℚ) : 0 ≤ maxRangeRat lo hi f := by
  unfold maxRangeRat
  split_ifs
  · exact le_rfl
  · suffices ∀ (xs : List ℕ) (acc : ℚ), 0 ≤ acc → 0 ≤ xs.foldl (fun a d => max a (f (lo + d))) acc from
      this _ 0 le_rfl
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (le_trans h (le_max_left _ _))

private theorem maxRangeRat_le_one (lo hi : ℕ) (f : ℕ → ℚ) (hf : ∀ e, f e ≤ 1) :
    maxRangeRat lo hi f ≤ 1 := by
  unfold maxRangeRat
  split_ifs
  · norm_num
  · suffices ∀ (xs : List ℕ) (acc : ℚ), acc ≤ 1 → xs.foldl (fun a d => max a (f (lo + d))) acc ≤ 1 from
      this _ 0 (by norm_num)
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (max_le h (hf _))

private theorem rootInitRat_nn (L : ℕ) : 0 ≤ rootInitRat L := by
  unfold rootInitRat
  split_ifs
  · exact le_rfl
  · dsimp only; positivity

private theorem block0InnerInitRat_nn (L : ℕ) : 0 ≤ block0InnerInitRat L := by
  unfold block0InnerInitRat
  split_ifs
  · exact le_rfl
  · dsimp only; positivity

private theorem block1InitRat_nn (L : ℕ) : 0 ≤ block1InitRat L := by
  unfold block1InitRat
  split_ifs
  · exact le_rfl
  · dsimp only; positivity

private theorem wsOnRat_nonneg (b s1 L : ℕ) : 0 ≤ wsOnRat b s1 L := by
  unfold wsOnRat
  split_ifs
  · exact le_rfl
  · exact maxRangeRat_nn _ _ _

private theorem wSilCohRat_nn (b gCoh L : ℕ) : 0 ≤ wSilCohRat b gCoh L := by
  unfold wSilCohRat
  split_ifs
  · exact le_rfl
  · match b, gCoh with
    | 1, 0 => exact block0InnerInitRat_nn L
    | 1, 1 => exact rootInitRat_nn L
    | 1, _ + 2 => exact le_rfl
    | 2, 0 => exact block1InitRat_nn L
    | 2, 1 => exact block0InnerInitRat_nn L
    | 2, _ + 2 => exact rootInitRat_nn L
    | 3, 0 => exact maxRangeRat_nn _ _ _
    | 3, 1 => exact block1InitRat_nn L
    | 3, _ + 2 => exact le_trans (rootInitRat_nn L) (le_max_left _ _)
    | 4, 0 => exact maxRangeRat_nn _ _ _
    | 4, 1 => exact maxRangeRat_nn _ _ _
    | 4, _ + 2 => exact le_trans (rootInitRat_nn L) (le_max_left _ _)
    | 0, 0 | _ + 5, 0 => exact maxRangeRat_nn _ _ _
    | 0, 1 | _ + 5, 1 => exact maxRangeRat_nn _ _ _
    | 0, _ + 2 | _ + 5, _ + 2 => exact le_trans (maxRangeRat_nn _ _ _) (le_max_left _ _)

/-! ### 1. Factored Rational Helpers & Soundness Lemmas -/

def sandIndR (i1 k1 lo : ℕ) (maxAlo : ℚ) : ℚ :=
  if maxAlo = 0 then 0
  else maxRangeRat (max lo (i1 + k1 + 1)) 48 (fun L3 =>
    if pairOkL2N i1 k1 L3 then min (maxAlo * invBaseRat * atomRatN (L3 - (i1 + k1))) 1 else 0)

def sandTotR (i1 k1 wa lo : ℕ) (maxAlo : ℚ) : ℚ :=
  if maxAlo = 0 then 0
  else maxRangeRat (max lo (i1 + k1 + 1)) 48 (fun L3 =>
    if pairOkL2N i1 k1 L3 then
      min (min (maxAlo * invBaseRat * min 1 (preimgRateRat wa (L3 - (i1 + k1)))) 1)
          ((wa : ℚ) * min (maxAlo * invBaseRat * atomRatN (L3 - (i1 + k1))) 1)
    else 0)

private theorem sandIndR_le_one (i1 k1 lo : ℕ) (maxAlo : ℚ) : sandIndR i1 k1 lo maxAlo ≤ 1 := by
  unfold sandIndR
  split_ifs
  · norm_num
  · refine maxRangeRat_le_one _ _ _ (fun _ => ?_)
    split_ifs
    · exact min_le_right _ _
    · norm_num

private theorem sandTotR_le_one (i1 k1 wa lo : ℕ) (maxAlo : ℚ) : sandTotR i1 k1 wa lo maxAlo ≤ 1 := by
  unfold sandTotR
  split_ifs
  · norm_num
  · refine maxRangeRat_le_one _ _ _ (fun _ => ?_)
    split_ifs
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · norm_num

private theorem sandInd_sound (i1 k1 lo : ℕ) {maxAlo : ℚ} {maxAloD : DyN}
    (hnn : 0 ≤ maxAlo) (hle : maxAlo ≤ maxAloD.toRat) :
    sandIndR i1 k1 lo maxAlo ≤
      (if maxAloD.m = 0 then DyN.zero else maxRangeDyN (max lo (i1 + k1 + 1)) 48 (fun L3 =>
        if pairOkL2N i1 k1 L3 then clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (atomDyN (L3 - (i1 + k1)))) else DyN.zero)).toRat := by
  unfold sandIndR
  by_cases h0 : maxAlo = 0
  · rw [if_pos h0]; exact DyN.toRat_nonneg _
  · rw [if_neg h0]
    have hdm0 : maxAloD.m ≠ 0 := fun hm => h0 (le_antisymm (by
      have : maxAloD.toRat = 0 := by simp [DyN.toRat, hm]
      linarith) hnn)
    rw [if_neg hdm0]
    have haloB : maxAlo * invBaseRat ≤ (maxAloD.mulUp invBaseDyN).toRat :=
      mul_le_mulUp (by unfold invBaseRat; positivity) hle invBaseDyN_sound
    refine maxRangeDyN_sound _ _ _ _ fun L3 _ _ => ?_
    by_cases hok : pairOkL2N i1 k1 L3 = true
    · rw [if_pos hok, if_pos hok]; exact clamp1_le (mul_le_mulUp (atomRatN_nonneg _) haloB (atomDyN_sound_all _))
    · rw [if_neg hok, if_neg hok]; simp [DyN.toRat_zero]

private theorem sandTot_sound (i1 k1 wa lo : ℕ) {maxAlo : ℚ} {maxAloD : DyN}
    (hnn : 0 ≤ maxAlo) (hle : maxAlo ≤ maxAloD.toRat) :
    sandTotR i1 k1 wa lo maxAlo ≤
      (if maxAloD.m = 0 then DyN.zero else maxRangeDyN (max lo (i1 + k1 + 1)) 48 (fun L3 =>
        if pairOkL2N i1 k1 L3 then
          minDyN (clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L3 - (i1 + k1)))))
                 ((ofNatUp wa).mulUp (clamp1DyN ((maxAloD.mulUp invBaseDyN).mulUp (atomDyN (L3 - (i1 + k1))))))
        else DyN.zero)).toRat := by
  unfold sandTotR
  by_cases h0 : maxAlo = 0
  · rw [if_pos h0]; exact DyN.toRat_nonneg _
  · rw [if_neg h0]
    have hdm0 : maxAloD.m ≠ 0 := fun hm => h0 (le_antisymm (by
      have : maxAloD.toRat = 0 := by simp [DyN.toRat, hm]
      linarith) hnn)
    rw [if_neg hdm0]
    have haloB : maxAlo * invBaseRat ≤ (maxAloD.mulUp invBaseDyN).toRat :=
      mul_le_mulUp (by unfold invBaseRat; positivity) hle invBaseDyN_sound
    refine maxRangeDyN_sound _ _ _ _ fun L3 _ _ => ?_
    by_cases hok : pairOkL2N i1 k1 L3 = true
    · rw [if_pos hok, if_pos hok]
      have hvi_nn : 0 ≤ min (maxAlo * invBaseRat * atomRatN (L3 - (i1 + k1))) 1 :=
        le_min (mul_nonneg (mul_nonneg hnn (by unfold invBaseRat; positivity)) (atomRatN_nonneg _)) (by norm_num)
      have hvi := clamp1_le (mul_le_mulUp (atomRatN_nonneg (L3 - (i1 + k1))) haloB (atomDyN_sound_all _))
      exact min2_le
        (clamp1_le (mul_le_mulUp (preimgRateRat_nonneg _ _) haloB (preimgRateDyN_sound _ _)))
        (mul_le_mulUp hvi_nn (toRat_ofNatUp wa) hvi)
    · rw [if_neg hok, if_neg hok]; simp [DyN.toRat_zero]

def basePairRat (b s1 gRaw k1 : ℕ) : ℚ × ℚ :=
  let L1 := 5 * b + 1 + s1 + k1
  let wa := waCalN k1
  if gRaw < 3 then (wSilCohRat b gRaw L1, min ((wa : ℚ) * wSilCohRat b gRaw L1) 1)
  else if gRaw = 3 then (wsOnRat b s1 L1, min ((wa : ℚ) * wsOnRat b s1 L1) 1)
  else if k1 = 9 then (if s1 < 4 then atomRatN 8 else atomRatN 9, (179 : ℚ) / 512)
  else (0, 0)

def hiIndRat (i1 k1 lo : ℕ) (ws1 : ℚ) : ℚ :=
  maxRangeRat lo 48 (fun L2 =>
    if pairOkL2N i1 k1 L2 then
      if i1 + k1 < L2 then min (ws1 * invBaseRat * atomRatN (L2 - (i1 + k1))) 1
      else atomRatN (i1 + k1 - L2)
    else 0)

def hiTotRat (i1 k1 wa lo : ℕ) (ws1 : ℚ) : ℚ :=
  maxRangeRat lo 48 (fun L2 =>
    if pairOkL2N i1 k1 L2 then
      if i1 + k1 < L2 then
        min (min (ws1 * invBaseRat * min 1 (preimgRateRat wa (L2 - (i1 + k1)))) 1)
            ((wa : ℚ) * min (ws1 * invBaseRat * atomRatN (L2 - (i1 + k1))) 1)
      else
        if k1 = 9 ∧ L2 = i1 + 1 then (51 : ℚ) / 256
        else min 1 (revTotRat wa (i1 + k1 - L2))
    else 0)

private theorem hiInd_sound (i1 k1 lo : ℕ) {ws1 : ℚ} {wsD : DyN}
    (hle : ws1 ≤ wsD.toRat) :
    hiIndRat i1 k1 lo ws1 ≤
      (maxRangeDyN lo 48 (fun L2 =>
        if pairOkL2N i1 k1 L2 then
          if i1 + k1 < L2 then clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (atomDyN (L2 - (i1 + k1))))
          else atomDyN (i1 + k1 - L2)
        else DyN.zero)).toRat := by
  unfold hiIndRat
  have hwsB : ws1 * invBaseRat ≤ (wsD.mulUp invBaseDyN).toRat :=
    mul_le_mulUp (by unfold invBaseRat; positivity) hle invBaseDyN_sound
  refine maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_
  by_cases hok : pairOkL2N i1 k1 L2 = true
  · rw [if_pos hok, if_pos hok]
    by_cases hlt : i1 + k1 < L2
    · rw [if_pos hlt, if_pos hlt]; exact clamp1_le (mul_le_mulUp (atomRatN_nonneg _) hwsB (atomDyN_sound_all _))
    · rw [if_neg hlt, if_neg hlt]; exact atomDyN_sound_all _
  · rw [if_neg hok, if_neg hok]; simp [DyN.toRat_zero]

private theorem hiTot_sound (i1 k1 wa lo : ℕ) {ws1 : ℚ} {wsD : DyN}
    (hnn : 0 ≤ ws1) (hle : ws1 ≤ wsD.toRat) :
    hiTotRat i1 k1 wa lo ws1 ≤
      (maxRangeDyN lo 48 (fun L2 =>
        if pairOkL2N i1 k1 L2 then
          if i1 + k1 < L2 then
            minDyN (clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (preimgRateDyN wa (L2 - (i1 + k1)))))
                   ((ofNatUp wa).mulUp (clamp1DyN ((wsD.mulUp invBaseDyN).mulUp (atomDyN (L2 - (i1 + k1))))))
          else
            if k1 = 9 ∧ L2 = i1 + 1 then DyN.ofFracUp 51 256
            else revTotDyN wa (i1 + k1 - L2)
        else DyN.zero)).toRat := by
  unfold hiTotRat
  have hwsB : ws1 * invBaseRat ≤ (wsD.mulUp invBaseDyN).toRat :=
    mul_le_mulUp (by unfold invBaseRat; positivity) hle invBaseDyN_sound
  refine maxRangeDyN_sound _ _ _ _ fun L2 _ _ => ?_
  by_cases hok : pairOkL2N i1 k1 L2 = true
  · rw [if_pos hok, if_pos hok]
    by_cases hlt : i1 + k1 < L2
    · rw [if_pos hlt, if_pos hlt]
      have hvi_nn : 0 ≤ min (ws1 * invBaseRat * atomRatN (L2 - (i1 + k1))) 1 :=
        le_min (mul_nonneg (mul_nonneg hnn (by unfold invBaseRat; positivity)) (atomRatN_nonneg _)) (by norm_num)
      have hvi := clamp1_le (mul_le_mulUp (atomRatN_nonneg (L2 - (i1 + k1))) hwsB (atomDyN_sound_all _))
      exact min2_le
        (clamp1_le (mul_le_mulUp (preimgRateRat_nonneg _ _) hwsB (preimgRateDyN_sound _ _)))
        (mul_le_mulUp hvi_nn (toRat_ofNatUp wa) hvi)
    · rw [if_neg hlt, if_neg hlt]
      by_cases hk9 : k1 = 9 ∧ L2 = i1 + 1
      · rw [if_pos hk9, if_pos hk9]; simpa using DyN.toRat_ofFracUp (num := 51) (den := 256) (by decide)
      · rw [if_neg hk9, if_neg hk9]; exact revTotDyN_sound _ _
  · rw [if_neg hok, if_neg hok]; simp [DyN.toRat_zero]

/-! ### 2. Full `wIndTotRawRat` and `wIndTotCalRat` Soundness -/

def wIndTotRawRat (b s1 ci gRaw k1 : ℕ) : ℚ × ℚ :=
  let i1 := 5 * b + 1 + s1
  let L1 := i1 + k1
  if L1 < 10 ∨ 49 ≤ L1 then (0, 0)
  else
    let wa := waCalN k1
    let lo := max (i1 + 1) (l2StartCal b ci)
    let maxAlo := maxRangeRat lo (L1 - 1) (fun L2 => if pairOkL2N i1 k1 L2 then atomRatN (L1 - L2) else 0)
    let sI := sandIndR i1 k1 lo maxAlo
    let sT := sandTotR i1 k1 wa lo maxAlo
    let bp := basePairRat b s1 gRaw k1
    if bp.1 = 0 then (sI, sT)
    else
      (min (max (max sI bp.1) (hiIndRat i1 k1 lo bp.1)) 1,
       min (max (max sT bp.2) (hiTotRat i1 k1 wa lo bp.1)) 1)

def wIndTotCalRat (b s1 ci g k1 : ℕ) : ℚ × ℚ :=
  if g = 0 then
    let p0 := wIndTotRawRat b s1 ci 0 k1
    let p3 := wIndTotRawRat b s1 ci 3 k1
    let p4 := wIndTotRawRat b s1 ci 4 k1
    (max (max p0.1 p3.1) p4.1, max (max p0.2 p3.2) p4.2)
  else
    wIndTotRawRat b s1 ci g k1

theorem wIndTotRawDyN_sound (b s1 ci gRaw k1 : ℕ) :
    (wIndTotRawRat b s1 ci gRaw k1).1 ≤ (wIndTotRawDyN b s1 ci gRaw k1).1.toRat ∧
    (wIndTotRawRat b s1 ci gRaw k1).2 ≤ (wIndTotRawDyN b s1 ci gRaw k1).2.toRat := by
  unfold wIndTotRawRat wIndTotRawDyN
  dsimp only
  set i1 := 5 * b + 1 + s1
  set L1 := i1 + k1
  by_cases hL : L1 < 10 ∨ 49 ≤ L1
  · rw [if_pos hL, if_pos hL]; simp [DyN.toRat_zero]
  · rw [if_neg hL, if_neg hL]
    set wa := waCalN k1
    set lo := max (i1 + 1) (l2StartCal b ci)
    set maxAloR := maxRangeRat lo (L1 - 1) (fun L2 => if pairOkL2N i1 k1 L2 then atomRatN (L1 - L2) else 0)
    set maxAloD := maxRangeDyN lo (L1 - 1) (fun L2 => if pairOkL2N i1 k1 L2 then atomDyN (L1 - L2) else DyN.zero)
    have hmaxAlo_nn : 0 ≤ maxAloR := maxRangeRat_nn _ _ _
    have hmaxAlo : maxAloR ≤ maxAloD.toRat :=
      maxRangeDyN_sound _ _ _ _ fun L2 _ _ => by
        by_cases hok : pairOkL2N i1 k1 L2 = true
        · rw [if_pos hok, if_pos hok]; exact atomDyN_sound_all _
        · rw [if_neg hok, if_neg hok]; simp [DyN.toRat_zero]
    have hsI := sandInd_sound i1 k1 lo hmaxAlo_nn hmaxAlo
    have hsT := sandTot_sound i1 k1 wa lo hmaxAlo_nn hmaxAlo
    set baseD : DyN × DyN :=
      if gRaw < 3 then (wSilCohDyN b gRaw L1, clamp1DyN ((ofNatUp wa).mulUp (wSilCohDyN b gRaw L1)))
      else if gRaw = 3 then (wsOnDyN b s1 L1, clamp1DyN ((ofNatUp wa).mulUp (wsOnDyN b s1 L1)))
      else if k1 = 9 then (if s1 < 4 then atomDyN 8 else atomDyN 9, DyN.ofFracUp 179 512)
      else (DyN.zero, DyN.zero)
    have hbase : 0 ≤ (basePairRat b s1 gRaw k1).1 ∧
        (basePairRat b s1 gRaw k1).1 ≤ baseD.1.toRat ∧
        (basePairRat b s1 gRaw k1).2 ≤ baseD.2.toRat := by
      unfold basePairRat; dsimp only [baseD]
      by_cases hg3 : gRaw < 3
      · rw [if_pos hg3, if_pos hg3]
        exact ⟨wSilCohRat_nn _ _ _, wSilCohDyN_sound _ _ _,
               clamp1_le (mul_le_mulUp (wSilCohRat_nn _ _ _) (toRat_ofNatUp wa) (wSilCohDyN_sound _ _ _))⟩
      · rw [if_neg hg3, if_neg hg3]
        by_cases hgEq : gRaw = 3
        · rw [if_pos hgEq, if_pos hgEq]
          exact ⟨wsOnRat_nonneg _ _ _, wsOnDyN_sound _ _ _,
                 clamp1_le (mul_le_mulUp (wsOnRat_nonneg _ _ _) (toRat_ofNatUp wa) (wsOnDyN_sound _ _ _))⟩
        · rw [if_neg hgEq, if_neg hgEq]
          by_cases hk9 : k1 = 9
          · rw [if_pos hk9, if_pos hk9]
            refine ⟨by split_ifs <;> exact atomRatN_nonneg _,
                    by split_ifs <;> exact atomDyN_sound_all _,
                    by simpa using DyN.toRat_ofFracUp (num := 179) (den := 512) (by decide)⟩
          · rw [if_neg hk9, if_neg hk9]; simp [DyN.toRat_zero]
    -- Match the `if maxAloD.m = 0` tuple projection cleanly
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
    by_cases hws0 : (basePairRat b s1 gRaw k1).1 = 0
    · rw [if_pos hws0]
      by_cases hdm0 : baseD.1.m = 0
      · rw [if_pos hdm0]; exact ⟨hsandD1, hsandD2⟩
      · rw [if_neg hdm0]
        constructor
        · refine le_trans (le_min ?_ (sandIndR_le_one i1 k1 lo maxAloR)) (toRat_clamp1DyN _).symm.le
          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
            (max2_le (max2_le hsandD1 hbase.2.1) (DyN.toRat_nonneg _))
        · refine le_trans (le_min ?_ (sandTotR_le_one i1 k1 wa lo maxAloR)) (toRat_clamp1DyN _).symm.le
          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
            (max2_le (max2_le hsandD2 hbase.2.2) (DyN.toRat_nonneg _))
    · rw [if_neg hws0]
      have hdm0 : baseD.1.m ≠ 0 := fun hm => hws0 (le_antisymm (by
        have : baseD.1.toRat = 0 := by simp [DyN.toRat, hm]
        linarith [hbase.2.1]) hbase.1)
      rw [if_neg hdm0]
      exact ⟨clamp1_le (max2_le (max2_le hsandD1 hbase.2.1) (hiInd_sound i1 k1 lo hbase.2.1)),
             clamp1_le (max2_le (max2_le hsandD2 hbase.2.2) (hiTot_sound i1 k1 wa lo hbase.1 hbase.2.1))⟩

theorem wIndTotCalDyN_sound (b s1 ci g k1 : ℕ) :
    (wIndTotCalRat b s1 ci g k1).1 ≤ (wIndTotCalDyN b s1 ci g k1).1.toRat ∧
    (wIndTotCalRat b s1 ci g k1).2 ≤ (wIndTotCalDyN b s1 ci g k1).2.toRat := by
  unfold wIndTotCalRat wIndTotCalDyN
  by_cases hg0 : g = 0
  · rw [if_pos hg0, if_pos hg0]
    have h0 := wIndTotRawDyN_sound b s1 ci 0 k1
    have h3 := wIndTotRawDyN_sound b s1 ci 3 k1
    have h4 := wIndTotRawDyN_sound b s1 ci 4 k1
    exact ⟨max2_le (max2_le h0.1 h3.1) h4.1, max2_le (max2_le h0.2 h3.2) h4.2⟩
  · rw [if_neg hg0, if_neg hg0]; exact wIndTotRawDyN_sound b s1 ci g k1

#print axioms wIndTotRawDyN_sound
#print axioms wIndTotCalDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExTableSound
