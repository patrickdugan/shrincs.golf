import Track2EventBGoldFull

/-!
# Track2EventBGoldRec: Universal 2-Group Cohort Recurrence, `TailUN` Lifts, and `O(q)` Multi-Layer Tail Bound

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` imports).
Completes all pure-`Nat` Event B DP recurrence soundness theorems shared by Water (`go_water`)
and MeanTable (`GOLD v7.3` `go_gold` / `go_fresh`):
1. `restProbsDyN` & `pb2D_cohort3_sound`: universal 2-group (`hot` + `r3 ++ far`) 3-cohort greedy
   Poisson-Binomial + 2D monotone envelope dominance theorem with ZERO monotonicity assumptions on `G`.
2. `eval2DMonoTailN` & `pb2D_cohort3_tail_sound`: 1D `TailUN` (`u = 0..MAX_U`) coordinatewise lift.
3. `vmaxFoldTailN` & `vmaxFoldTailN_sound`: 1D `TailUN` coordinatewise lift of `vmaxFoldDyN_sound`
   for the `n = 2` 32-state stopping-time DP.
4. `tailHitsBoundDyN` & `tailHitsBoundDyN_sound`: `O(q)` 1-D Poisson-Binomial tail bound
   `(poissonBinomUpN need pSumD).getD need DyN.zero` on `P(TotalHits ≥ need)`.
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldRec

open Track2NatDyadic
open Track2EventBDP
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldDP
open Track2EventBGoldAssign
open Track2EventBGoldFull
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Helper: Pointwise Domination & Cohort-3 Permutation Extraction -/

private theorem pbExpect_mono_fn {maxU : ℕ} {f g : ℕ → ℚ} (hfg : ∀ u ≤ maxU, f u ≤ g u)
    {ps : List ℚ} (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    ∀ base, pbExpect maxU f ps base ≤ pbExpect maxU g ps base := by
  induction ps with
  | nil => intro base; exact hfg _ (Nat.min_le_left maxU base)
  | cons p ps ih =>
    intro base
    have hp := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (List.mem_cons_of_mem p hq)
    simp only [pbExpect]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hps' base) (by linarith))
      (mul_le_mul_of_nonneg_left (ih hps' (base + 1)) hp.1)

/-- Exact 3-cohort probability domination predicate for a single donor group of size `cnt`. -/
def Cohort3Dom (cnt ntop nd maxW : ℕ) (wi0 wi1 wi2 wt0 wt1 wt2 : DyN) (psRat : List ℚ) : Prop :=
  ∃ n0 n1 n2 : ℕ, n0 + n1 + n2 = cnt ∧ n0 ≤ ntop ∧ n1 ≤ nd ∧
    (∀ p ∈ psRat, 0 ≤ p ∧ p ≤ 1) ∧
    ∃ qs : List ℚ,
      List.Perm qs (List.replicate n0 (dwProbDyN maxW wi0 wt0).toRat ++
                    List.replicate n1 (dwProbDyN maxW wi1 wt1).toRat ++
                    List.replicate n2 (dwProbDyN maxW wi2 wt2).toRat) ∧
      psRat.length = qs.length ∧
      ∀ i (h1 : i < psRat.length) (h2 : i < qs.length), psRat[i] ≤ qs[i]

private theorem cohort3Dom_extract {cnt ntop nd maxW : ℕ} {wi0 wi1 wi2 wt0 wt1 wt2 : DyN}
    {psRat : List ℚ} (h : Cohort3Dom cnt ntop nd maxW wi0 wi1 wi2 wt0 wt1 wt2 psRat) :
    ∃ qs actPerm : List ℚ,
      psRat.length = qs.length ∧
      (∀ i (h1 : i < psRat.length) (h2 : i < qs.length), 0 ≤ psRat[i] ∧ psRat[i] ≤ qs[i] ∧ qs[i] ≤ 1) ∧
      List.Perm qs actPerm ∧
      actPerm.length = (cohortProbsDyN cnt ntop nd maxW wi0 wi1 wi2 wt0 wt1 wt2).length ∧
      ∀ i (h1 : i < actPerm.length) (h2 : i < (cohortProbsDyN cnt ntop nd maxW wi0 wi1 wi2 wt0 wt1 wt2).length),
        0 ≤ actPerm[i] ∧ actPerm[i] ≤ (cohortProbsDyN cnt ntop nd maxW wi0 wi1 wi2 wt0 wt1 wt2)[i].toRat ∧ actPerm[i] ≤ 1 := by
  obtain ⟨n0, n1, n2, hsum, hn0, hn1, hp0, qs, hperm_qs, hlen_qs, hle_qs⟩ := h
  set w0 := dwProbDyN maxW wi0 wt0
  set w1 := dwProbDyN maxW wi1 wt1
  set w2 := dwProbDyN maxW wi2 wt2
  have hqs_ok : ∀ i (h1 : i < psRat.length) (h2 : i < qs.length),
      0 ≤ psRat[i] ∧ psRat[i] ≤ qs[i] ∧ qs[i] ≤ 1 := by
    intro i h1 h2
    have hmem : psRat[i] ∈ psRat := List.getElem_mem h1
    have hqmem : qs[i] ∈ List.replicate n0 w0.toRat ++ List.replicate n1 w1.toRat ++ List.replicate n2 w2.toRat :=
      hperm_qs.subset (List.getElem_mem h2)
    have hq1 : qs[i] ≤ 1 := by
      simp only [List.mem_append, List.mem_replicate] at hqmem
      rcases hqmem with (⟨_, heq⟩ | ⟨_, heq⟩) | ⟨_, heq⟩ <;> (rw [heq]; exact dwProbDyN_le_one _ _ _)
    exact ⟨(hp0 _ hmem).1, hle_qs i h1 h2, hq1⟩
  obtain ⟨actPerm, hperm_act, hlen_act, hle_act⟩ :=
    assignCohort3DyN_sound (cnt := cnt) (ntop := ntop) (nd := nd) (w0 := w0) (w1 := w1) (w2 := w2) hsum hn0 hn1
  have hact_bd : ∀ i (h1 : i < actPerm.length) (h2 : i < (assignCohort3DyN cnt ntop nd w0 w1 w2).length),
      0 ≤ actPerm[i] ∧ actPerm[i] ≤ (assignCohort3DyN cnt ntop nd w0 w1 w2)[i].toRat ∧ actPerm[i] ≤ 1 := by
    intro i h1 h2
    have hmem : actPerm[i] ∈ List.replicate n0 w0.toRat ++ List.replicate n1 w1.toRat ++ List.replicate n2 w2.toRat :=
      hperm_act.symm.subset (List.getElem_mem h1)
    have h01 : 0 ≤ actPerm[i] ∧ actPerm[i] ≤ 1 := by
      simp only [List.mem_append, List.mem_replicate] at hmem
      rcases hmem with (⟨_, heq⟩ | ⟨_, heq⟩) | ⟨_, heq⟩ <;>
        (rw [heq]; exact ⟨DyN.toRat_nonneg _, dwProbDyN_le_one _ _ _⟩)
    exact ⟨h01.1, hle_act i h1 h2, h01.2⟩
  exact ⟨qs, actPerm, hlen_qs, hqs_ok, hperm_qs.trans hperm_act, hlen_act, hact_bd⟩

private theorem append_pointwise_dom {α β : Type*} {P : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (hl1 : a1.length = b1.length) (hl2 : a2.length = b2.length)
    (h1 : ∀ i (ha : i < a1.length) (hb : i < b1.length), P a1[i] b1[i])
    (h2 : ∀ i (ha : i < a2.length) (hb : i < b2.length), P a2[i] b2[i]) :
    ∀ i (ha : i < (a1 ++ a2).length) (hb : i < (b1 ++ b2).length), P (a1 ++ a2)[i] (b1 ++ b2)[i] := by
  intro i ha hb
  by_cases hi : i < a1.length
  · have hib : i < b1.length := by omega
    rw [List.getElem_append_left hi, List.getElem_append_left hib]
    exact h1 i hi hib
  · have hia : i - a1.length < a2.length := by simp only [List.length_append] at ha; omega
    have hib : i - b1.length < b2.length := by simp only [List.length_append] at hb; omega
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have heq : i - b1.length = i - a1.length := by omega
    simpa [heq] using h2 (i - a1.length) hia (by omega)

/-! ### 2. Universal 2-Group (`hot` + `r3 ++ far`) Cohort-3 Soundness (`pb2D_cohort3_sound`) -/

/-- Combined rest-donor probability list (`r3` concatenated with `far`). -/
def restProbsDyN (r3Cur mCur ntop nd maxW : ℕ)
    (wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2 : DyN) : List DyN :=
  cohortProbsDyN r3Cur ntop nd maxW wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 ++
  cohortProbsDyN mCur  ntop nd maxW wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2

/-- **Universal 2-Group (`hot` + `r3 ++ far`) Single-Step Event B Soundness (`pb2D_cohort3_sound`)**:
    For ANY continuation `G : ℕ → ℕ → ℚ` bounded pointwise on `[0..mh] × [0..mr]` by `gD : ℕ → ℕ → DyN`,
    and ANY independent `hot`, `r3`, and `far` donor probability lists satisfying `Cohort3Dom`,
    the exact nested Poisson-Binomial expectation is bounded above by `eval2DMonoDyN`! -/
theorem pb2D_cohort3_sound {mh mr hot r3Cur mCur ntop nd maxW : ℕ}
    {wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2
     wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
     wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2 : DyN}
    {psHot psR3 psFar : List ℚ}
    {G : ℕ → ℕ → ℚ} {gD : ℕ → ℕ → DyN}
    (hG : ∀ uh ≤ mh, ∀ ur ≤ mr, G uh ur ≤ (gD uh ur).toRat)
    (hHot : Cohort3Dom hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2 psHot)
    (hR3  : Cohort3Dom r3Cur ntop nd maxW wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 psR3)
    (hFar : Cohort3Dom mCur  ntop nd maxW wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2 psFar) :
    pbExpect mh (fun uh => pbExpect mr (fun ur => G uh ur) (psR3 ++ psFar) 0) psHot 0 ≤
      (eval2DMonoDyN mh mr
        (cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2)
        (restProbsDyN r3Cur mCur ntop nd maxW
          wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2)
        gD).toRat := by
  obtain ⟨qsH, actH, hlenH1, hokH, hpermH, hlenH2, hbdH⟩ := cohort3Dom_extract hHot
  obtain ⟨qs1, act1, hlen11, hok1, hperm1, hlen12, hbd1⟩ := cohort3Dom_extract hR3
  obtain ⟨qs2, act2, hlen21, hok2, hperm2, hlen22, hbd2⟩ := cohort3Dom_extract hFar
  set psRest := psR3 ++ psFar
  set qsR := qs1 ++ qs2
  set actR := act1 ++ act2
  set hotD := cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2
  set restD := restProbsDyN r3Cur mCur ntop nd maxW
    wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
  have hH_01 : ∀ p ∈ psHot, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have h := hokH i hi (by omega); exact ⟨h.1, le_trans h.2.1 h.2.2⟩
  have hR_len1 : psRest.length = qsR.length := by simp [psRest, qsR, hlen11, hlen21]
  have hR_ok : ∀ i (h1 : i < psRest.length) (h2 : i < qsR.length),
      0 ≤ psRest[i] ∧ psRest[i] ≤ qsR[i] ∧ qsR[i] ≤ 1 :=
    append_pointwise_dom (P := fun x y => 0 ≤ x ∧ x ≤ y ∧ y ≤ 1) hlen11 hlen21 hok1 hok2
  have hR_01 : ∀ p ∈ psRest, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have h := hR_ok i hi (by omega); exact ⟨h.1, le_trans h.2.1 h.2.2⟩
  have hR_perm : List.Perm qsR actR := hperm1.append hperm2
  have hR_len2 : actR.length = restD.length := by simp [actR, restD, restProbsDyN, hlen12, hlen22]
  have hR_bd : ∀ i (h1 : i < actR.length) (h2 : i < restD.length),
      0 ≤ actR[i] ∧ actR[i] ≤ restD[i].toRat ∧ actR[i] ≤ 1 :=
    append_pointwise_dom (P := fun x (y : DyN) => 0 ≤ x ∧ x ≤ y.toRat ∧ x ≤ 1) hlen12 hlen22 hbd1 hbd2
  have hactR_01 : ∀ p ∈ actR, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have h := hR_bd i hi (by omega); exact ⟨h.1, h.2.2⟩
  -- Step 1: Replace `G` by `monoEnv2D gD`, then lift `psRest → qsR → actR` for each `uh`!
  let M : ℕ → ℕ → ℚ := fun uh ur => (monoEnv2D gD uh ur).toRat
  have hinner_le : ∀ uh ≤ mh,
      pbExpect mr (fun ur => G uh ur) psRest 0 ≤ pbExpect mr (fun ur => M uh ur) actR 0 := by
    intro uh huh
    have s1 : pbExpect mr (fun ur => G uh ur) psRest 0 ≤ pbExpect mr (fun ur => M uh ur) psRest 0 :=
      pbExpect_mono_fn (fun ur hur => le_trans (hG uh huh ur hur) (monoEnv2D_ge gD uh ur)) hR_01 0
    have s2 : pbExpect mr (fun ur => M uh ur) psRest 0 ≤ pbExpect mr (fun ur => M uh ur) qsR 0 :=
      pbExpect_mono_probs (monoEnv2D_mono_r gD uh) hR_len1 hR_ok 0
    have s3 : pbExpect mr (fun ur => M uh ur) qsR 0 = pbExpect mr (fun ur => M uh ur) actR 0 :=
      pbExpect_perm mr (fun ur => M uh ur) hR_perm 0
    exact le_trans s1 (le_trans s2 (le_of_eq s3))
  have hstep1 :
      pbExpect mh (fun uh => pbExpect mr (fun ur => G uh ur) psRest 0) psHot 0 ≤
      pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) psHot 0 :=
    pbExpect_mono_fn hinner_le hH_01 0
  -- Step 2: `fun uh => pbExpect mr (M uh) actR 0` is monotone in `uh`, so lift `psHot → qsH → actH`!
  have houter_mono : Monotone (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) := by
    intro a b hab
    exact pbExpect_mono_fn (fun ur _ => monoEnv2D_mono_h gD ur hab) hactR_01 0
  have hstep2 :
      pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) psHot 0 ≤
      pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) qsH 0 :=
    pbExpect_mono_probs houter_mono hlenH1 hokH 0
  have hstep3 :
      pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) qsH 0 =
      pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) actH 0 :=
    pbExpect_perm mh _ hpermH 0
  -- Step 3: Notice `eval2DMonoDyN` on `gD` uses `monoEnv2D gD`, which equals `monoEnv2D (monoEnv2D gD)`?
  -- Even simpler: `pb2D_monoEnv_sound` needs `M uh ur ≤ (gD uh ur).toRat`? No, we just apply `pb2D_monoEnv_sound`
  -- directly to `G' := M`? Wait: `M uh ur` may exceed `gD uh ur`, so instead apply `pb2D_monoEnv_sound`
  -- on `monoEnv2D gD` directly — OR prove `monoEnv2D (monoEnv2D gD) = monoEnv2D gD`! Wait: easier!
  -- Actually `hinner_le` + `hstep2` + `hstep3` gives `pbExpect mh (fun uh => pbExpect mr (M uh) actR 0) actH 0`,
  -- and in `pb2D_monoEnv_sound`, steps 1-3 literally bound `pbExpect mh (fun uh => pbExpect mr (M uh) actR 0) actH 0`
  -- by `eval2DMonoDyN mh mr hotD restD gD`! Let's prove that 8-line bridge right here!
  have hstep4 :
      pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) actH 0 ≤
      (eval2DMonoDyN mh mr hotD restD gD).toRat := by
    have hactH_01 : ∀ p ∈ actH, 0 ≤ p ∧ p ≤ 1 := by
      intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have h := hbdH i hi (by omega); exact ⟨h.1, h.2.2⟩
    let pmfH := poissonBinomUpN mh hotD
    let pmfR := poissonBinomUpN mr restD
    let innerSum : ℕ → ℚ := fun uh =>
      ∑ ur ∈ Finset.range (mr + 1), (pmfR.getD ur DyN.zero).toRat * M uh ur
    have hs1 : pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) actH 0 ≤
        pbExpect mh innerSum actH 0 :=
      pbExpect_mono_fn (fun uh _ =>
        poissonBinomUpN_sound (fun ur _ => DyN.toRat_nonneg _) (monoEnv2D_mono_r gD uh) hR_len2 hR_bd) hactH_01 0
    have hinner0 : ∀ uh ≤ mh, 0 ≤ innerSum uh := fun uh _ =>
      Finset.sum_nonneg fun ur _ => mul_nonneg (DyN.toRat_nonneg _) (DyN.toRat_nonneg _)
    have hinnerMono : Monotone innerSum := fun a b hab =>
      Finset.sum_le_sum fun ur _ => mul_le_mul_of_nonneg_left (monoEnv2D_mono_h gD ur hab) (DyN.toRat_nonneg _)
    have hs2 : pbExpect mh innerSum actH 0 ≤
        ∑ uh ∈ Finset.range (mh + 1), (pmfH.getD uh DyN.zero).toRat * innerSum uh :=
      poissonBinomUpN_sound hinner0 hinnerMono hlenH2 hbdH
    have hs3 : (∑ uh ∈ Finset.range (mh + 1), (pmfH.getD uh DyN.zero).toRat * innerSum uh) ≤
        (eval2DMonoDyN mh mr hotD restD gD).toRat := by
      unfold eval2DMonoDyN
      refine le_trans ?_ (sumRangeDyN_sound _ (mh + 1))
      refine Finset.sum_le_sum fun uh _ => ?_
      dsimp only [pmfH, pmfR, innerSum, M]
      by_cases hzm : ((poissonBinomUpN mh hotD).getD uh DyN.zero).m = 0
      · rw [if_pos hzm]
        have hz : ((poissonBinomUpN mh hotD).getD uh DyN.zero).toRat = 0 := by unfold DyN.toRat; rw [hzm]; simp
        rw [hz, zero_mul, DyN.toRat_zero]
      · rw [if_neg hzm]
        refine le_trans ?_ (DyN.toRat_mulUp _ _)
        refine mul_le_mul_of_nonneg_left ?_ (DyN.toRat_nonneg _)
        refine le_trans ?_ (sumRangeDyN_sound _ (mr + 1))
        refine Finset.sum_le_sum fun ur _ => ?_
        by_cases hrm : ((poissonBinomUpN mr restD).getD ur DyN.zero).m = 0
        · rw [if_pos hrm]
          have hz : ((poissonBinomUpN mr restD).getD ur DyN.zero).toRat = 0 := by unfold DyN.toRat; rw [hrm]; simp
          rw [hz, zero_mul, DyN.toRat_zero]
        · rw [if_neg hrm]
          exact DyN.toRat_mulUp _ _
    exact le_trans hs1 (le_trans hs2 hs3)
  exact le_trans hstep1 (le_trans hstep2 (hstep3 ▸ hstep4))

/-! ### 3. 1D `TailUN` Lifts (`eval2DMonoTailN` & `vmaxFoldTailN`) -/

/-- Coordinatewise `TailUN` lift of `eval2DMonoDyN` (clamped to `1` per coordinate `u ∈ 0..maxU`). -/
def eval2DMonoTailN (maxU mh mr : ℕ) (hotD restD : List DyN) (gT : ℕ → ℕ → TailUN) : TailUN :=
  List.ofFn fun u : Fin (maxU + 1) =>
    clamp1DyN (eval2DMonoDyN mh mr hotD restD (fun uh ur => (gT uh ur).getD u.1 DyN.zero))

theorem pb2D_cohort3_tail_sound {maxU mh mr hot r3Cur mCur ntop nd maxW : ℕ}
    {wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2
     wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
     wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2 : DyN}
    {psHot psR3 psFar : List ℚ}
    {G : ℕ → ℕ → ℕ → ℚ} {gT : ℕ → ℕ → TailUN}
    (hG1 : ∀ uh ≤ mh, ∀ ur ≤ mr, ∀ u ≤ maxU, G uh ur u ≤ 1)
    (hG : ∀ uh ≤ mh, ∀ ur ≤ mr, ∀ u ≤ maxU, G uh ur u ≤ ((gT uh ur).getD u DyN.zero).toRat)
    (hHot : Cohort3Dom hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2 psHot)
    (hR3  : Cohort3Dom r3Cur ntop nd maxW wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 psR3)
    (hFar : Cohort3Dom mCur  ntop nd maxW wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2 psFar)
    {u : ℕ} (hu : u ≤ maxU) :
    pbExpect mh (fun uh => pbExpect mr (fun ur => G uh ur u) (psR3 ++ psFar) 0) psHot 0 ≤
      ((eval2DMonoTailN maxU mh mr
        (cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2)
        (restProbsDyN r3Cur mCur ntop nd maxW
          wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2)
        gT).getD u DyN.zero).toRat := by
  have huLt : u < maxU + 1 := by omega
  have hget : (eval2DMonoTailN maxU mh mr
      (cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2)
      (restProbsDyN r3Cur mCur ntop nd maxW
        wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2)
      gT).getD u DyN.zero =
      clamp1DyN (eval2DMonoDyN mh mr
        (cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2)
        (restProbsDyN r3Cur mCur ntop nd maxW
          wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2)
        (fun uh ur => (gT uh ur).getD u DyN.zero)) := by
    unfold eval2DMonoTailN
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [huLt]), Option.getD_some, List.getElem_ofFn]
  rw [hget, toRat_clamp1DyN]
  refine le_min (pb2D_cohort3_sound (fun uh huh ur hur => hG uh huh ur hur u hu) hHot hR3 hFar) ?_
  -- Also bounded by `1` since `G ≤ 1` and all donor probs are in `[0, 1]`!
  obtain ⟨_, _, _, _, _, _, hH01, _⟩ := hHot
  obtain ⟨_, _, _, _, _, _, h101, _⟩ := hR3
  obtain ⟨_, _, _, _, _, _, h201, _⟩ := hFar
  have hR01 : ∀ p ∈ psR3 ++ psFar, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp; rcases List.mem_append.mp hp with h | h
    · exact h101 p h
    · exact h201 p h
  have hpb1 : ∀ {m : ℕ} {ps : List ℚ} {f : ℕ → ℚ},
      (∀ k ≤ m, f k ≤ 1) → (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) → ∀ b, pbExpect m f ps b ≤ 1 := by
    intro m ps f hf hps
    induction ps with
    | nil => intro b; exact hf _ (Nat.min_le_left m b)
    | cons p ps ih =>
      intro b
      have hp := hps p (List.mem_cons_self ..)
      have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (List.mem_cons_of_mem p hq)
      simp only [pbExpect]
      have h1 := ih hps' b
      have h2 := ih hps' (b + 1)
      have hm1 : (1 - p) * pbExpect m f ps b ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      have hm2 : p * pbExpect m f ps (b + 1) ≤ p * 1 := mul_le_mul_of_nonneg_left h2 hp.1
      linarith
  exact hpb1 (fun uh huh => hpb1 (fun ur hur => hG1 uh huh ur hur u hu) hR01 0) hH01 0

/-- Coordinatewise `TailUN` lift of `vmaxFoldDyN` for the `n = 2` 32-state DP. -/
def vmaxFoldTailN {σ : Type*} (maxU : ℕ) (stop : σ → Bool) (stepI stepB : σ → σ)
    (baseT : σ → TailUN) (ws : List (DyN × DyN × DyN)) (s : σ) : TailUN :=
  List.ofFn fun u : Fin (maxU + 1) =>
    clamp1DyN (vmaxFoldDyN stop stepI stepB (fun st => (baseT st).getD u.1 DyN.zero) ws s)

theorem vmaxFoldTailN_sound {σ : Type*} {maxU : ℕ} (stop : σ → Bool) (stepI stepB : σ → σ)
    {base : σ → ℕ → ℚ} {baseT : σ → TailUN}
    (hbase1 : ∀ s, ∀ u ≤ maxU, base s u ≤ 1)
    (hbase : ∀ s, ∀ u ≤ maxU, base s u ≤ ((baseT s).getD u DyN.zero).toRat)
    {ps : List (ℚ × ℚ)} {ws : List (DyN × DyN × DyN)}
    (hlen : ps.length = ws.length)
    (hdom : ∀ i (h1 : i < ps.length) (h2 : i < ws.length),
      0 ≤ ps[i].1 ∧ ps[i].1 ≤ ws[i].1.toRat ∧
      0 ≤ ps[i].2 ∧ ps[i].2 ≤ ws[i].2.1.toRat ∧
      ps[i].1 + ps[i].2 ≤ 1 ∧ ps[i].1 + ps[i].2 ≤ ws[i].2.2.toRat)
    (s : σ) {u : ℕ} (hu : u ≤ maxU) :
    trinomialExpect stop stepI stepB (fun st => base st u) ps s ≤
      ((vmaxFoldTailN maxU stop stepI stepB baseT ws s).getD u DyN.zero).toRat := by
  have huLt : u < maxU + 1 := by omega
  have hget : (vmaxFoldTailN maxU stop stepI stepB baseT ws s).getD u DyN.zero =
      clamp1DyN (vmaxFoldDyN stop stepI stepB (fun st => (baseT st).getD u DyN.zero) ws s) := by
    unfold vmaxFoldTailN
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [huLt]), Option.getD_some, List.getElem_ofFn]
  rw [hget, toRat_clamp1DyN]
  refine le_min (vmaxFoldDyN_sound stop stepI stepB (fun st => hbase st u hu) ps ws hlen hdom s) ?_
  -- Also `trinomialExpect ≤ 1` when `base ≤ 1` and all `(pI, pB)` are valid sub-distributions!
  have htri1 : ∀ (qs : List (ℚ × ℚ)),
      (∀ q ∈ qs, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1) →
      ∀ st, trinomialExpect stop stepI stepB (fun st => base st u) qs st ≤ 1 := by
    intro qs
    induction qs with
    | nil => intro _ st; exact hbase1 st u hu
    | cons q qs ih =>
      intro hqs st
      have hq := hqs q (List.mem_cons_self ..)
      have hqs' : ∀ x ∈ qs, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := fun x hx => hqs x (List.mem_cons_of_mem q hx)
      simp only [trinomialExpect]
      split_ifs
      · exact hbase1 st u hu
      · have h0 := ih hqs' st
        have hI := ih hqs' (stepI st)
        have hB := ih hqs' (stepB st)
        have m0 : (1 - q.1 - q.2) * trinomialExpect stop stepI stepB (fun st => base st u) qs st ≤ (1 - q.1 - q.2) * 1 :=
          mul_le_mul_of_nonneg_left h0 (by linarith)
        have mI : q.1 * trinomialExpect stop stepI stepB (fun st => base st u) qs (stepI st) ≤ q.1 * 1 :=
          mul_le_mul_of_nonneg_left hI hq.1
        have mB : q.2 * trinomialExpect stop stepI stepB (fun st => base st u) qs (stepB st) ≤ q.2 * 1 :=
          mul_le_mul_of_nonneg_left hB hq.2.1
        linarith
  refine htri1 ps (fun q hq => ?_) s
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  have hd := hdom i hi (by omega)
  exact ⟨hd.1, hd.2.2.1, hd.2.2.2.2.1⟩

/-! ### 4. `O(q)` 1-D Poisson-Binomial Tail Bound `P(TotalHits ≥ need)` (`tailHitsBoundDyN`) -/

/-- Exact `O(q)` upward `DyN` bound on `P(TotalHits ≥ need)` using tail absorption at `maxU = need`. -/
def tailHitsBoundDyN (need : ℕ) (psD : List DyN) : DyN :=
  clamp1DyN ((poissonBinomUpN need psD).getD need DyN.zero)

theorem tailHitsBoundDyN_sound {need : ℕ} {psRat : List ℚ} {psD : List DyN}
    (hlen : psRat.length = psD.length)
    (hbd : ∀ i (h1 : i < psRat.length) (h2 : i < psD.length),
      0 ≤ psRat[i] ∧ psRat[i] ≤ psD[i].toRat ∧ psRat[i] ≤ 1) :
    pbExpect need (fun u => if need ≤ u then (1 : ℚ) else 0) psRat 0 ≤
      (tailHitsBoundDyN need psD).toRat := by
  unfold tailHitsBoundDyN
  rw [toRat_clamp1DyN]
  have hf0 : ∀ u ≤ need, 0 ≤ (if need ≤ u then (1 : ℚ) else 0) := by
    intro u _; split_ifs <;> norm_num
  have hfMono : Monotone (fun u => if need ≤ u then (1 : ℚ) else 0) := by
    intro a b hab
    dsimp only
    by_cases ha : need ≤ a
    · rw [if_pos ha, if_pos (by omega)]
    · rw [if_neg ha]; split_ifs <;> norm_num
  have hpb := poissonBinomUpN_sound (maxU := need) hf0 hfMono hlen hbd
  have hsum : (∑ u ∈ Finset.range (need + 1),
      ((poissonBinomUpN need psD).getD u DyN.zero).toRat * (if need ≤ u then (1 : ℚ) else 0)) =
      ((poissonBinomUpN need psD).getD need DyN.zero).toRat := by
    rw [Finset.sum_range_succ]
    have hprev : (∑ u ∈ Finset.range need,
        ((poissonBinomUpN need psD).getD u DyN.zero).toRat * (if need ≤ u then (1 : ℚ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hlt : u < need := Finset.mem_range.mp hu
      rw [if_neg (by omega), mul_zero]
    rw [hprev, zero_add, if_pos (le_refl need), mul_one]
  refine le_min (hsum ▸ hpb) ?_
  have hpb1 : ∀ {ps : List ℚ}, (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) →
      ∀ b, pbExpect need (fun u => if need ≤ u then (1 : ℚ) else 0) ps b ≤ 1 := by
    intro ps
    induction ps with
    | nil => intro _ b; simp only [pbExpect]; split_ifs <;> norm_num
    | cons p ps ih =>
      intro hps b
      have hp := hps p (List.mem_cons_self ..)
      have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (List.mem_cons_of_mem p hq)
      simp only [pbExpect]
      have h1 := ih hps' b
      have h2 := ih hps' (b + 1)
      have m1 : (1 - p) * pbExpect need (fun u => if need ≤ u then (1 : ℚ) else 0) ps b ≤ (1 - p) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have m2 : p * pbExpect need (fun u => if need ≤ u then (1 : ℚ) else 0) ps (b + 1) ≤ p * 1 :=
        mul_le_mul_of_nonneg_left h2 hp.1
      linarith
  refine hpb1 (fun p hp => ?_) 0
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have h := hbd i hi (by omega)
  exact ⟨h.1, h.2.2⟩

#print axioms pb2D_cohort3_sound
#print axioms pb2D_cohort3_tail_sound
#print axioms vmaxFoldTailN_sound
#print axioms tailHitsBoundDyN_sound

/-! ### 5. 4-Cohort (`hot` + `r2 ++ r3 ++ far`) Lift (`v7.11`) -/

/-- Combined 3-slice rest-donor probability list (`r2 ++ r3 ++ far`) for `v7.11`. -/
def restProbs3DyN (r2Cur r3Cur mCur ntop nd maxW : ℕ)
    (wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
     wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
     wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2 : DyN) : List DyN :=
  cohortProbsDyN r2Cur ntop nd maxW wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 ++
  cohortProbsDyN r3Cur ntop nd maxW wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2 ++
  cohortProbsDyN mCur  ntop nd maxW wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2

theorem pb2D_cohort3_4g_sound {mh mr hot r2Cur r3Cur mCur ntop nd maxW : ℕ}
    {wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2
     wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
     wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
     wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2 : DyN}
    {psHot psR2 psR3 psFar : List ℚ}
    {G : ℕ → ℕ → ℚ} {gD : ℕ → ℕ → DyN}
    (hG : ∀ uh ≤ mh, ∀ ur ≤ mr, G uh ur ≤ (gD uh ur).toRat)
    (hHot : Cohort3Dom hot   ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2 psHot)
    (hR2  : Cohort3Dom r2Cur ntop nd maxW wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 psR2)
    (hR3  : Cohort3Dom r3Cur ntop nd maxW wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2 psR3)
    (hFar : Cohort3Dom mCur  ntop nd maxW wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2 psFar) :
    pbExpect mh (fun uh => pbExpect mr (fun ur => G uh ur) (psR2 ++ psR3 ++ psFar) 0) psHot 0 ≤
      (eval2DMonoDyN mh mr
        (cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2)
        (restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
          wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
          wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
          wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2)
        gD).toRat := by
  obtain ⟨qsH, actH, hlenH1, hokH, hpermH, hlenH2, hbdH⟩ := cohort3Dom_extract hHot
  obtain ⟨qs1, act1, hlen11, hok1, hperm1, hlen12, hbd1⟩ := cohort3Dom_extract hR2
  obtain ⟨qs2, act2, hlen21, hok2, hperm2, hlen22, hbd2⟩ := cohort3Dom_extract hR3
  obtain ⟨qs3, act3, hlen31, hok3, hperm3, hlen32, hbd3⟩ := cohort3Dom_extract hFar
  set psRest := psR2 ++ psR3 ++ psFar
  set qsR := qs1 ++ qs2 ++ qs3
  set actR := act1 ++ act2 ++ act3
  set hotD := cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2
  set restD := restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
    wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
    wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
    wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2
  have hH_01 : ∀ p ∈ psHot, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have h := hokH i hi (by omega); exact ⟨h.1, le_trans h.2.1 h.2.2⟩
  have h12_len1 : (psR2 ++ psR3).length = (qs1 ++ qs2).length := by simp [hlen11, hlen21]
  have h12_ok := append_pointwise_dom (P := fun x y => 0 ≤ x ∧ x ≤ y ∧ y ≤ 1) hlen11 hlen21 hok1 hok2
  have hR_len1 : psRest.length = qsR.length := by simp [psRest, qsR, hlen11, hlen21, hlen31]
  have hR_ok : ∀ i (h1 : i < psRest.length) (h2 : i < qsR.length),
      0 ≤ psRest[i] ∧ psRest[i] ≤ qsR[i] ∧ qsR[i] ≤ 1 :=
    append_pointwise_dom (P := fun x y => 0 ≤ x ∧ x ≤ y ∧ y ≤ 1) h12_len1 hlen31 h12_ok hok3
  have hR_01 : ∀ p ∈ psRest, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have h := hR_ok i hi (by omega); exact ⟨h.1, le_trans h.2.1 h.2.2⟩
  have hR_perm : List.Perm qsR actR := (hperm1.append hperm2).append hperm3
  have h12_len2 : (act1 ++ act2).length = (cohortProbsDyN r2Cur ntop nd maxW wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 ++
      cohortProbsDyN r3Cur ntop nd maxW wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2).length := by simp [hlen12, hlen22]
  have h12_bd := append_pointwise_dom (P := fun x (y : DyN) => 0 ≤ x ∧ x ≤ y.toRat ∧ x ≤ 1) hlen12 hlen22 hbd1 hbd2
  have hR_len2 : actR.length = restD.length := by simp [actR, restD, restProbs3DyN, hlen12, hlen22, hlen32]
  have hR_bd : ∀ i (h1 : i < actR.length) (h2 : i < restD.length),
      0 ≤ actR[i] ∧ actR[i] ≤ restD[i].toRat ∧ actR[i] ≤ 1 :=
    append_pointwise_dom (P := fun x (y : DyN) => 0 ≤ x ∧ x ≤ y.toRat ∧ x ≤ 1) h12_len2 hlen32 h12_bd hbd3
  have hactR_01 : ∀ p ∈ actR, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have h := hR_bd i hi (by omega); exact ⟨h.1, h.2.2⟩
  let M : ℕ → ℕ → ℚ := fun uh ur => (monoEnv2D gD uh ur).toRat
  have hinner_le : ∀ uh ≤ mh,
      pbExpect mr (fun ur => G uh ur) psRest 0 ≤ pbExpect mr (fun ur => M uh ur) actR 0 := by
    intro uh huh
    have s1 := pbExpect_mono_fn (fun ur hur => le_trans (hG uh huh ur hur) (monoEnv2D_ge gD uh ur)) hR_01 0
    have s2 := pbExpect_mono_probs (maxU := mr) (monoEnv2D_mono_r gD uh) hR_len1 hR_ok 0
    have s3 := pbExpect_perm mr (fun ur => M uh ur) hR_perm 0
    exact le_trans s1 (le_trans s2 (le_of_eq s3))
  have hstep1 := pbExpect_mono_fn hinner_le hH_01 0
  have houter_mono : Monotone (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) :=
    fun a b hab => pbExpect_mono_fn (fun ur _ => monoEnv2D_mono_h gD ur hab) hactR_01 0
  have hstep2 := pbExpect_mono_probs (maxU := mh) houter_mono hlenH1 hokH 0
  have hstep3 := pbExpect_perm mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) hpermH 0
  have hstep4 :
      pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) actH 0 ≤
      (eval2DMonoDyN mh mr hotD restD gD).toRat := by
    have hactH_01 : ∀ p ∈ actH, 0 ≤ p ∧ p ≤ 1 := by
      intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have h := hbdH i hi (by omega); exact ⟨h.1, h.2.2⟩
    let pmfH := poissonBinomUpN mh hotD
    let pmfR := poissonBinomUpN mr restD
    let innerSum : ℕ → ℚ := fun uh =>
      ∑ ur ∈ Finset.range (mr + 1), (pmfR.getD ur DyN.zero).toRat * M uh ur
    have hs1 : pbExpect mh (fun uh => pbExpect mr (fun ur => M uh ur) actR 0) actH 0 ≤
        pbExpect mh innerSum actH 0 :=
      pbExpect_mono_fn (fun uh _ =>
        poissonBinomUpN_sound (fun ur _ => DyN.toRat_nonneg _) (monoEnv2D_mono_r gD uh) hR_len2 hR_bd) hactH_01 0
    have hinner0 : ∀ uh ≤ mh, 0 ≤ innerSum uh := fun uh _ =>
      Finset.sum_nonneg fun ur _ => mul_nonneg (DyN.toRat_nonneg _) (DyN.toRat_nonneg _)
    have hinnerMono : Monotone innerSum := fun a b hab =>
      Finset.sum_le_sum fun ur _ => mul_le_mul_of_nonneg_left (monoEnv2D_mono_h gD ur hab) (DyN.toRat_nonneg _)
    have hs2 := poissonBinomUpN_sound hinner0 hinnerMono hlenH2 hbdH
    have hs3 : (∑ uh ∈ Finset.range (mh + 1), (pmfH.getD uh DyN.zero).toRat * innerSum uh) ≤
        (eval2DMonoDyN mh mr hotD restD gD).toRat := by
      unfold eval2DMonoDyN
      refine le_trans ?_ (sumRangeDyN_sound _ (mh + 1))
      refine Finset.sum_le_sum fun uh _ => ?_
      dsimp only [pmfH, pmfR, innerSum, M]
      by_cases hzm : ((poissonBinomUpN mh hotD).getD uh DyN.zero).m = 0
      · rw [if_pos hzm]
        have hz : ((poissonBinomUpN mh hotD).getD uh DyN.zero).toRat = 0 := by unfold DyN.toRat; rw [hzm]; simp
        rw [hz, zero_mul, DyN.toRat_zero]
      · rw [if_neg hzm]
        refine le_trans ?_ (DyN.toRat_mulUp _ _)
        refine mul_le_mul_of_nonneg_left ?_ (DyN.toRat_nonneg _)
        refine le_trans ?_ (sumRangeDyN_sound _ (mr + 1))
        refine Finset.sum_le_sum fun ur _ => ?_
        by_cases hrm : ((poissonBinomUpN mr restD).getD ur DyN.zero).m = 0
        · rw [if_pos hrm]
          have hz : ((poissonBinomUpN mr restD).getD ur DyN.zero).toRat = 0 := by unfold DyN.toRat; rw [hrm]; simp
          rw [hz, zero_mul, DyN.toRat_zero]
        · rw [if_neg hrm]
          exact DyN.toRat_mulUp _ _
    exact le_trans hs1 (le_trans hs2 hs3)
  exact le_trans hstep1 (le_trans hstep2 (hstep3 ▸ hstep4))

theorem pb2D_cohort3_4g_tail_sound {maxU mh mr hot r2Cur r3Cur mCur ntop nd maxW : ℕ}
    {wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2
     wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
     wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
     wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2 : DyN}
    {psHot psR2 psR3 psFar : List ℚ}
    {G : ℕ → ℕ → ℕ → ℚ} {gT : ℕ → ℕ → TailUN}
    (hG1 : ∀ uh ≤ mh, ∀ ur ≤ mr, ∀ u ≤ maxU, G uh ur u ≤ 1)
    (hG : ∀ uh ≤ mh, ∀ ur ≤ mr, ∀ u ≤ maxU, G uh ur u ≤ ((gT uh ur).getD u DyN.zero).toRat)
    (hHot : Cohort3Dom hot   ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2 psHot)
    (hR2  : Cohort3Dom r2Cur ntop nd maxW wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2 psR2)
    (hR3  : Cohort3Dom r3Cur ntop nd maxW wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2 psR3)
    (hFar : Cohort3Dom mCur  ntop nd maxW wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2 psFar)
    {u : ℕ} (hu : u ≤ maxU) :
    pbExpect mh (fun uh => pbExpect mr (fun ur => G uh ur u) (psR2 ++ psR3 ++ psFar) 0) psHot 0 ≤
      ((eval2DMonoTailN maxU mh mr
        (cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2)
        (restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
          wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
          wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
          wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2)
        gT).getD u DyN.zero).toRat := by
  have huLt : u < maxU + 1 := by omega
  have hget : (eval2DMonoTailN maxU mh mr
      (cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2)
      (restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
        wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
        wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
        wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2)
      gT).getD u DyN.zero =
      clamp1DyN (eval2DMonoDyN mh mr
        (cohortProbsDyN hot ntop nd maxW wi0_0 wi0_1 wi0_2 wt0_0 wt0_1 wt0_2)
        (restProbs3DyN r2Cur r3Cur mCur ntop nd maxW
          wi1_0 wi1_1 wi1_2 wt1_0 wt1_1 wt1_2
          wi2_0 wi2_1 wi2_2 wt2_0 wt2_1 wt2_2
          wi3_0 wi3_1 wi3_2 wt3_0 wt3_1 wt3_2)
        (fun uh ur => (gT uh ur).getD u DyN.zero)) := by
    unfold eval2DMonoTailN
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [huLt]), Option.getD_some, List.getElem_ofFn]
  rw [hget, toRat_clamp1DyN]
  refine le_min (pb2D_cohort3_4g_sound (fun uh huh ur hur => hG uh huh ur hur u hu) hHot hR2 hR3 hFar) ?_
  obtain ⟨_, _, _, _, _, _, hH01, _⟩ := hHot
  obtain ⟨_, _, _, _, _, _, h101, _⟩ := hR2
  obtain ⟨_, _, _, _, _, _, h201, _⟩ := hR3
  obtain ⟨_, _, _, _, _, _, h301, _⟩ := hFar
  have hR01 : ∀ p ∈ psR2 ++ psR3 ++ psFar, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp
    rcases List.mem_append.mp hp with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact h101 p h1
      · exact h201 p h2
    · exact h301 p h3
  have hpb1 : ∀ {m : ℕ} {ps : List ℚ} {f : ℕ → ℚ},
      (∀ k ≤ m, f k ≤ 1) → (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) → ∀ b, pbExpect m f ps b ≤ 1 := by
    intro m ps f hf hps
    induction ps with
    | nil => intro b; exact hf _ (Nat.min_le_left m b)
    | cons p ps ih =>
      intro b
      have hp := hps p (List.mem_cons_self ..)
      have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (List.mem_cons_of_mem p hq)
      simp only [pbExpect]
      have hm1 := mul_le_mul_of_nonneg_left (ih hps' b) (by linarith : 0 ≤ 1 - p)
      have hm2 := mul_le_mul_of_nonneg_left (ih hps' (b + 1)) hp.1
      linarith
  exact hpb1 (fun uh huh => hpb1 (fun ur hur => hG1 uh huh ur hur u hu) hR01 0) hH01 0

#print axioms pb2D_cohort3_4g_sound
#print axioms pb2D_cohort3_4g_tail_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldRec
