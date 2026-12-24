import Track2WEvaPermCheck

/-!
# Track2EventBGoldDepthSound: Full Inductive Soundness of `goFreshTailN` and `goGoldTailN` (`v7.11`)

Ultra-lightweight pure-`Nat` module (`< 2.5 GiB` RSS, zero `decide +kernel`, zero heavy `Route` imports).
Provides:
1. **`sumProbRangeN_sound`** & **`sumGoldWtN_sound`**: exact upward `DyN` union-bound dominance across layers.
2. **`runFrAllN_sound`**: exact soundness of `v7.11` Pigeonhole + Union-Bound + `W_TOT` tail-count fresh-root filter for ALL `n ≥ 1`.
3. **`FreshTailSpec` & `goFreshTailN_sound`**: full fuel-induction (`left = stopD - d`) soundness
   for `v7.11` 4-cohort `goFreshTailN` (`hot=dc≤1, r2=dc=2, r3=dc=3, far=dc≥4`, delayed `extraFr` promotion at `kv + d ≥ 10`,
   per-`u` `tailHitsVecDyN` + `stopB0` at `n ≥ 8`, zero-double-counting `shiftCountN`/`doneCountN`, native 2D monotone envelope!).
4. **`GoldTailSpec` & `goGoldTailN_sound`**: full fuel-induction (`left = stopK - k`) soundness
   for `v7.11` 4-cohort `goGoldTailN` (`shiftCountN`/`doneCountN` across `left == 0`, `n ≠ 2`, `n = 2` `mr ≥ 2`,
   and `n = 2` `vmaxFoldTailN`, plus `tailMinN` + `runFrAllN` fresh-root tightening for ALL `n ≥ 1`!).
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldDepthSound

open Track2NatDyadic
open Track2EventBDP
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldDP
open Track2EventBGoldAssign
open Track2EventBGoldFull
open Track2EventBGoldRec
open Track2EventBGoldExec
open Track2WEvaPermCheck
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. `sumProbRangeN` Union-Bound Soundness (`n ≥ 8` Cutoff in `goFreshTailN`) -/

private theorem list_map_sum_nonneg {α : Type*} (l : List α) (f : α → ℚ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf x (List.mem_cons_self ..)) (ih fun y hy => hf y (List.mem_cons_of_mem x hy))

/-- Exact union-bound soundness of `sumProbRangeN` for nonnegative per-layer probabilities `pR`. -/
theorem sumProbRangeN_sound {b s1 kv lv d stopD c g : ℕ} {pR : ℕ → ℚ}
    (hp0 : ∀ off < stopD - d, 0 ≤ pR (d + off))
    (hp : ∀ off < stopD - d,
      pR (d + off) ≤ (dwProbDyN (2 ^ (d + off) + 1)
        (wIndFrEffN b s1 kv lv (d + off) c g)
        (wTotFrEffN b s1 kv lv (d + off) c g)).toRat) :
    min 1 (∑ off ∈ Finset.range (stopD - d), pR (d + off)) ≤
      (sumProbRangeN b s1 kv lv d stopD c g).toRat := by
  unfold sumProbRangeN
  have hgen : ∀ (l : List ℕ) (initR : ℚ) (initD : DyN),
      (∀ x ∈ l, 0 ≤ pR (d + x)) →
      (∀ x ∈ l, pR (d + x) ≤ (dwProbDyN (2 ^ (d + x) + 1)
        (wIndFrEffN b s1 kv lv (d + x) c g)
        (wTotFrEffN b s1 kv lv (d + x) c g)).toRat) →
      0 ≤ initR → initR ≤ initD.toRat →
      min 1 (initR + (l.map fun x => pR (d + x)).sum) ≤
        (l.foldl (fun acc off =>
          let t := d + off
          let wi := wIndFrEffN b s1 kv lv t c g
          let wt := wTotFrEffN b s1 kv lv t c g
          let pt := dwProbDyN (2 ^ t + 1) wi wt
          clamp1DyN (DyN.addUp acc pt)) initD).toRat := by
    intro l
    induction l with
    | nil =>
      intro initR initD _ _ _ hinit
      simp only [List.map_nil, List.sum_nil, add_zero, List.foldl_nil]
      exact le_trans (min_le_right _ _) hinit
    | cons a tl ih =>
      intro initR initD hnn hle h0 hinit
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      have ha0 := hnn a (List.mem_cons_self ..)
      have ha := hle a (List.mem_cons_self ..)
      have htsum0 : 0 ≤ (tl.map fun x => pR (d + x)).sum :=
        list_map_sum_nonneg tl (fun x => pR (d + x)) (fun x hx => hnn x (List.mem_cons_of_mem a hx))
      have hstep_le : min 1 (initR + pR (d + a)) ≤
          (clamp1DyN (DyN.addUp initD (dwProbDyN (2 ^ (d + a) + 1)
            (wIndFrEffN b s1 kv lv (d + a) c g)
            (wTotFrEffN b s1 kv lv (d + a) c g)))).toRat := by
        rw [toRat_clamp1DyN, min_comm 1]
        exact min_le_min ((add_le_add hinit ha).trans (DyN.toRat_addUp _ _)) le_rfl
      have hrec := ih (min 1 (initR + pR (d + a)))
        (clamp1DyN (DyN.addUp initD (dwProbDyN (2 ^ (d + a) + 1)
          (wIndFrEffN b s1 kv lv (d + a) c g)
          (wTotFrEffN b s1 kv lv (d + a) c g))))
        (fun x hx => hnn x (List.mem_cons_of_mem a hx))
        (fun x hx => hle x (List.mem_cons_of_mem a hx))
        (le_min (by norm_num) (add_nonneg h0 ha0)) hstep_le
      refine le_trans ?_ hrec
      by_cases h1 : initR + pR (d + a) ≤ 1
      · rw [min_eq_right h1]
        exact min_le_min le_rfl (by linarith)
      · have hgt1 : 1 ≤ initR + pR (d + a) := le_of_not_ge h1
        rw [min_eq_left hgt1, min_eq_left (by linarith : (1 : ℚ) ≤ 1 + (tl.map fun x => pR (d + x)).sum)]
        exact min_le_left _ _
  have hsum_eq : (∑ off ∈ Finset.range (stopD - d), pR (d + off)) =
      ((List.range (stopD - d)).map fun off => pR (d + off)).sum := by
    have h : ∀ (m : ℕ) (f : ℕ → ℚ), (∑ x ∈ Finset.range m, f x) = ((List.range m).map f).sum := by
      intro m f; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
    exact h (stopD - d) (fun off => pR (d + off))
  rw [hsum_eq]
  have hres := hgen (List.range (stopD - d)) 0 DyN.zero
    (fun x hx => hp0 x (List.mem_range.mp hx))
    (fun x hx => hp x (List.mem_range.mp hx))
    le_rfl (by simp [DyN.toRat_zero])
  simpa using hres

/-- Exact union-bound soundness of `sumGoldWtN` for nonnegative per-layer probabilities `pR`. -/
theorem sumGoldWtN_sound {b s1 k kHi c g : ℕ} {pR : ℕ → ℚ}
    (hp0 : ∀ off < kHi - k, 0 ≤ pR (k + off))
    (hp : ∀ off < kHi - k, pR (k + off) ≤ (wTotCalDyN b s1 c g (k + off)).toRat) :
    min 1 (∑ off ∈ Finset.range (kHi - k), pR (k + off)) ≤
      (sumGoldWtN b s1 k kHi c g).toRat := by
  unfold sumGoldWtN
  have hgen : ∀ (l : List ℕ) (initR : ℚ) (initD : DyN),
      (∀ x ∈ l, 0 ≤ pR (k + x)) →
      (∀ x ∈ l, pR (k + x) ≤ (wTotCalDyN b s1 c g (k + x)).toRat) →
      0 ≤ initR → initR ≤ initD.toRat →
      min 1 (initR + (l.map fun x => pR (k + x)).sum) ≤
        (l.foldl (fun acc off => clamp1DyN (DyN.addUp acc (wTotCalDyN b s1 c g (k + off)))) initD).toRat := by
    intro l
    induction l with
    | nil =>
      intro initR initD _ _ _ hinit
      simp only [List.map_nil, List.sum_nil, add_zero, List.foldl_nil]
      exact le_trans (min_le_right _ _) hinit
    | cons a tl ih =>
      intro initR initD hnn hle h0 hinit
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      have ha0 := hnn a (List.mem_cons_self ..)
      have ha := hle a (List.mem_cons_self ..)
      have htsum0 : 0 ≤ (tl.map fun x => pR (k + x)).sum :=
        list_map_sum_nonneg tl (fun x => pR (k + x)) (fun x hx => hnn x (List.mem_cons_of_mem a hx))
      have hstep_le : min 1 (initR + pR (k + a)) ≤
          (clamp1DyN (DyN.addUp initD (wTotCalDyN b s1 c g (k + a)))).toRat := by
        rw [toRat_clamp1DyN, min_comm 1]
        exact min_le_min ((add_le_add hinit ha).trans (DyN.toRat_addUp _ _)) le_rfl
      have hrec := ih (min 1 (initR + pR (k + a)))
        (clamp1DyN (DyN.addUp initD (wTotCalDyN b s1 c g (k + a))))
        (fun x hx => hnn x (List.mem_cons_of_mem a hx))
        (fun x hx => hle x (List.mem_cons_of_mem a hx))
        (le_min (by norm_num) (add_nonneg h0 ha0)) hstep_le
      refine le_trans ?_ hrec
      by_cases h1 : initR + pR (k + a) ≤ 1
      · rw [min_eq_right h1]; exact min_le_min le_rfl (by linarith)
      · have hgt1 : 1 ≤ initR + pR (k + a) := le_of_not_ge h1
        rw [min_eq_left hgt1, min_eq_left (by linarith : (1 : ℚ) ≤ 1 + (tl.map fun x => pR (k + x)).sum)]
        exact min_le_left _ _
  have hsum_eq : (∑ off ∈ Finset.range (kHi - k), pR (k + off)) =
      ((List.range (kHi - k)).map fun off => pR (k + off)).sum := by
    have h : ∀ (m : ℕ) (f : ℕ → ℚ), (∑ x ∈ Finset.range m, f x) = ((List.range m).map f).sum := by
      intro m f; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
    exact h (kHi - k) (fun off => pR (k + off))
  rw [hsum_eq]
  have hres := hgen (List.range (kHi - k)) 0 DyN.zero
    (fun x hx => hp0 x (List.mem_range.mp hx))
    (fun x hx => hp x (List.mem_range.mp hx))
    le_rfl (by simp [DyN.toRat_zero])
  simpa using hres

/-- Exact soundness of `runFrAllN`: Pigeonhole + Union-Bound + `W_TOT` tail-count filter for ALL `n ≥ 1`. -/
theorem runFrAllN_sound {b s1 r2_0 r3_0 ntop nd stopK n k hot rest : ℕ}
    {fr : TailUN} {gU : ℕ → ℚ}
    (h1 : n = 1 → ∀ u ≤ MAX_U_N, gU u ≤ (fr.getD u DyN.zero).toRat)
    (hge2 : n ≠ 1 →
      gU 0 ≤ (fr.getD 0 DyN.zero).toRat ∧
      (∀ u ≤ MAX_U_N, gU u ≤ gU 0) ∧
      (let stopCnt := min stopK (max k (10 - s1))
       let stopB0 := min stopCnt (max k (5 - s1))
       let remCnt := 10 - s1 - k
       let capU := if remCnt == 0 then 0 else min MAX_U_N (hot + rest)
       let r2Cur := min r2_0 rest
       let r3Cur := min r3_0 (rest - r2Cur)
       let mCur := rest - r2Cur - r3Cur
       let psc :=
         (if stopB0 > k then
            assignCohort3DyN hot ntop nd
              (sumGoldWtN b s1 k stopB0 0 0) (sumGoldWtN b s1 k stopB0 0 1) (sumGoldWtN b s1 k stopB0 0 2)
          else []) ++
         assignCohort3DyN r2Cur ntop nd
           (sumGoldWtN b s1 k stopCnt 1 0) (sumGoldWtN b s1 k stopCnt 1 1) (sumGoldWtN b s1 k stopCnt 1 2) ++
         assignCohort3DyN r3Cur ntop nd
           (sumGoldWtN b s1 k stopCnt 2 0) (sumGoldWtN b s1 k stopCnt 2 1) (sumGoldWtN b s1 k stopCnt 2 2) ++
         assignCohort3DyN mCur ntop nd
           (sumGoldWtN b s1 k stopCnt 3 0) (sumGoldWtN b s1 k stopCnt 3 1) (sumGoldWtN b s1 k stopCnt 3 2)
       let capC := min psc.length capU
       let tc := tailHitsVecDyN capC psc
       (∀ u ≤ MAX_U_N, 0 < u → (capU = 0 ∨ stopCnt ≤ k) → gU u ≤ 0) ∧
       (∀ u ≤ MAX_U_N, capU < u → gU u ≤ 0) ∧
       (∀ u ≤ MAX_U_N, 0 < u → u ≤ capU → k < stopCnt →
         gU u ≤ (n : ℚ) * (if (u + n - 1) / n ≤ MAX_U_N then (fr.getD ((u + n - 1) / n) DyN.zero).toRat else 0) ∧
         gU u ≤ (if u ≤ capC then (tc.getD u DyN.zero).toRat else 0)))) :
    ∀ u ≤ MAX_U_N,
      gU u ≤ ((runFrAllN b s1 r2_0 r3_0 ntop nd stopK n k hot rest fr).getD u DyN.zero).toRat := by
  intro u hu
  unfold runFrAllN; dsimp only
  by_cases hn1 : n = 1
  · rw [if_pos (by simp [hn1])]; exact h1 hn1 u hu
  · rw [if_neg (by simp [hn1])]
    obtain ⟨hp0, hmono0, hstop, hgt, hmid⟩ := hge2 hn1
    set p0 := fr.getD 0 DyN.zero
    by_cases hm0 : p0.m = 0
    · rw [if_pos (by simp [hm0])]
      have hz : p0.toRat = 0 := by unfold DyN.toRat; rw [hm0]; simp
      have htz : (Track2EventBGold.tailZeroN.getD u DyN.zero).toRat = 0 := by
        unfold Track2EventBGold.tailZeroN
        by_cases hlt : u < MAX_U_N + 1
        · simp [List.getD_eq_getElem?_getD, hlt, DyN.toRat_zero]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), DyN.toRat_zero]
      rw [htz]; exact le_trans (hmono0 u hu) (hz ▸ hp0)
    · rw [if_neg (by simp [hm0])]
      set stopCnt := min stopK (max k (10 - s1))
      set remCnt := 10 - s1 - k
      set capU := if remCnt == 0 then 0 else min MAX_U_N (hot + rest)
      by_cases hcs : (capU == 0 || decide (stopCnt ≤ k)) = true
      · rw [if_pos hcs]
        unfold constTailN
        have hlt : u < MAX_U_N + 1 := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_ofFn]
        by_cases hu0 : u = 0
        · subst hu0; rw [if_pos (Nat.zero_le _)]; exact hp0
        · rw [if_neg (by omega), DyN.toRat_zero]
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcs
          exact hstop u hu (by omega) hcs
      · rw [if_neg hcs]
        have hcs' : ¬ (capU = 0 ∨ stopCnt ≤ k) := by
          simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using hcs
        have hlt : u < MAX_U_N + 1 := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt),
            Option.getD_some, List.getElem_ofFn]
        by_cases hu0 : u = 0
        · subst hu0; rw [if_pos rfl]; exact hp0
        · rw [if_neg (by simp [hu0])]
          by_cases huc : u ≤ capU
          · rw [if_pos huc, toRat_minDyN, toRat_minDyN]
            obtain ⟨hpm, htc⟩ := hmid u hu (by omega) huc (by omega)
            refine le_min (le_trans (hmono0 u hu) hp0) (le_min ?_ ?_)
            · refine le_trans hpm ?_
              by_cases hm : (u + n - 1) / n ≤ MAX_U_N
              · rw [if_pos hm, if_pos hm]
                exact (mul_le_mul_of_nonneg_right (toRat_ofNatUp n) (DyN.toRat_nonneg _)).trans (DyN.toRat_mulUp _ _)
              · rw [if_neg hm, if_neg hm, mul_zero, DyN.toRat_zero]
            · refine le_trans htc ?_
              split_ifs <;> simp [DyN.toRat_zero]
          · rw [if_neg huc, DyN.toRat_zero]; exact hgt u hu (by omega)

/-! ### 2. Helpers for `TailUN` Coordinates -/

private theorem tailUnitN_getD_one {u : ℕ} (hu : u ≤ MAX_U_N) :
    (Track2EventBGold.tailUnitN.getD u DyN.zero).toRat = if u = 0 then 1 else 0 := by
  unfold Track2EventBGold.tailUnitN
  cases u with
  | zero => simp [DyN.toRat_one]
  | succ u =>
    have hlt : u < MAX_U_N := by omega
    simp [List.getD_eq_getElem?_getD, hlt, DyN.toRat_zero]

private theorem tailUnitN_getD_zero_eq :
    (Track2EventBGold.tailUnitN.getD 0 DyN.zero).toRat = 1 := by
  simp [Track2EventBGold.tailUnitN, DyN.toRat_one]

private theorem tailZeroN_getD_zero (u : ℕ) :
    (Track2EventBGold.tailZeroN.getD u DyN.zero).toRat = 0 := by
  unfold Track2EventBGold.tailZeroN
  by_cases hlt : u < MAX_U_N + 1
  · simp [List.getD_eq_getElem?_getD, hlt, DyN.toRat_zero]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), DyN.toRat_zero]

private theorem shiftTailN_unit_ge (capU u : ℕ) (hu : u ≤ MAX_U_N) :
    (if u ≤ capU then (1 : ℚ) else 0) ≤
      ((shiftTailN Track2EventBGold.tailUnitN capU).getD u DyN.zero).toRat := by
  unfold shiftTailN tailGet
  by_cases hc : capU = 0
  · subst hc
    rw [if_pos rfl, tailUnitN_getD_one hu]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [if_neg (by omega), if_neg hu0]
  · rw [if_neg hc]
    have hlt : u < MAX_U_N + 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt),
        Option.getD_some, List.getElem_ofFn]
    by_cases hle : u ≤ capU
    · rw [if_pos hle, if_pos hle]; simp [Track2EventBGold.tailUnitN, DyN.toRat_one]
    · rw [if_neg hle, if_neg hle]; exact DyN.toRat_nonneg _

private theorem shiftTailN_getD_ge {t : TailUN} {f : ℕ → ℚ}
    (hf : ∀ u ≤ MAX_U_N, f u ≤ (t.getD u DyN.zero).toRat)
    (sh u : ℕ) (hu : u ≤ MAX_U_N) :
    (if u ≤ sh then f 0 else f (u - sh)) ≤ ((shiftTailN t sh).getD u DyN.zero).toRat := by
  unfold shiftTailN tailGet
  by_cases hsh : sh = 0
  · subst hsh
    rw [if_pos rfl]
    by_cases hu0 : u = 0
    · subst hu0; rw [if_pos (Nat.zero_le _)]; exact hf 0 (Nat.zero_le _)
    · rw [if_neg (by omega)]; simpa using hf u hu
  · rw [if_neg hsh]
    have hlt : u < MAX_U_N + 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt),
        Option.getD_some, List.getElem_ofFn]
    by_cases hle : u ≤ sh
    · rw [if_pos hle, if_pos hle]; exact hf 0 (Nat.zero_le _)
    · rw [if_neg hle, if_neg hle]; exact hf (u - sh) (by omega)

private theorem tailMinN_getD' (a b : TailUN) {u : ℕ} (hu : u ≤ MAX_U_N) :
    ((Track2EventBGold.tailMinN a b).getD u DyN.zero).toRat =
      min ((a.getD u DyN.zero).toRat) ((b.getD u DyN.zero).toRat) := by
  unfold Track2EventBGold.tailMinN tailGet
  have hlt : u < MAX_U_N + 1 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_ofFn]
  exact toRat_minDyN _ _

private theorem tailMaxN_getD' (a b : TailUN) {u : ℕ} (hu : u ≤ MAX_U_N) :
    max ((a.getD u DyN.zero).toRat) ((b.getD u DyN.zero).toRat) ≤
      ((Track2EventBGold.tailMaxN a b).getD u DyN.zero).toRat := by
  unfold Track2EventBGold.tailMaxN tailGet
  have hlt : u < MAX_U_N + 1 := by omega
  conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), Option.getD_some, List.getElem_ofFn]
  exact DyN.toRat_maxUp _ _

private theorem child_tail_le_one (sh capD : ℕ) (condDone condReq : Bool)
    {f : ℕ → ℚ} (hf : ∀ w ≤ MAX_U_N, f w ≤ 1) {v : ℕ} (hv : v ≤ MAX_U_N) :
    (if condDone = true then
      (if condReq = true then (if v ≤ capD then (1 : ℚ) else 0) else 0)
     else if v ≤ sh then f 0 else f (v - sh)) ≤ 1 := by
  by_cases hd : condDone = true
  · rw [if_pos hd]
    by_cases hr : condReq = true
    · rw [if_pos hr]; by_cases hv' : v ≤ capD <;> simp [hv']
    · rw [if_neg hr]; norm_num
  · rw [if_neg hd]
    by_cases hvj : v ≤ sh
    · rw [if_pos hvj]; exact hf 0 (Nat.zero_le _)
    · rw [if_neg hvj]; exact hf (v - sh) (by omega)

private theorem child_tail_le_dyN (sh capD : ℕ) (condDone condReq : Bool)
    {f : ℕ → ℚ} {t : TailUN} (hf : ∀ w ≤ MAX_U_N, f w ≤ (t.getD w DyN.zero).toRat)
    {v : ℕ} (hv : v ≤ MAX_U_N) :
    (if condDone = true then
      (if condReq = true then (if v ≤ capD then (1 : ℚ) else 0) else 0)
     else if v ≤ sh then f 0 else f (v - sh)) ≤
    ((if condDone = true then
       (if condReq = true then shiftTailN Track2EventBGold.tailUnitN capD else Track2EventBGold.tailZeroN)
      else shiftTailN t sh).getD v DyN.zero).toRat := by
  by_cases hd : condDone = true
  · rw [if_pos hd, if_pos hd]
    by_cases hr : condReq = true
    · rw [if_pos hr, if_pos hr]; exact shiftTailN_unit_ge capD v hv
    · rw [if_neg hr, if_neg hr, tailZeroN_getD_zero]
  · rw [if_neg hd, if_neg hd]
    exact shiftTailN_getD_ge hf sh v hv

/-! ### 3. Full Inductive Soundness of `goFreshTailN` (`v7.11` 4-cohort) -/

/-- Exact abstract recurrence predicate for a `v7.11` 4-cohort fresh-root witness-tree survival tail family
    `F left n d hot rest extraFr u ∈ [0, 1]` (`u ≤ MAX_U_N`). -/
structure FreshTailSpec (qTot b s1 kv lv r2_0 r3_0 ntop nd stopD tailShift effBase free10 free11 : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop where
  le_one : ∀ left n d hot rest extraFr u, u ≤ MAX_U_N → F left n d hot rest extraFr u ≤ 1
  promote_ge10 : ∀ left n d hot rest extraFr u, u ≤ MAX_U_N → 10 ≤ kv + d →
    let ex := min rest extraFr
    F (left + 1) n d hot rest extraFr u ≤ F (left + 1) n d (hot + ex) (rest - ex) 0 u
  base0 : ∀ n d hot rest extraFr u, u ≤ MAX_U_N →
    let limAtEnd := effBase + (if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0)
    ¬ (n == 0 || n * 2 ^ tailShift ≤ limAtEnd) → F 0 n d hot rest extraFr u ≤ 0
  prune : ∀ left n d hot rest extraFr u, u ≤ MAX_U_N →
    (kv + d ≥ 10 → extraFr = 0) →
    let kt := kv + d
    let tailQLvs := if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
    let f10Rem := if kt ≤ 10 then free10 else 0
    let f11Rem := if kt ≤ 11 && kv + stopD > 11 then free11 else 0
    let unitLvs := 2 ^ (left + 1 + tailShift)
    (n - hot - rest - f10Rem - f11Rem) * unitLvs > effBase + tailQLvs →
    F (left + 1) n d hot rest extraFr u ≤ 0
  big_n : ∀ left n d hot rest extraFr u, u ≤ MAX_U_N → n ≠ 0 → 8 ≤ n →
    (kv + d ≥ 10 → extraFr = 0) →
    let kt := kv + d
    let tailQLvs := if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
    let f10Rem := if kt ≤ 10 then free10 else 0
    let f11Rem := if kt ≤ 11 && kv + stopD > 11 then free11 else 0
    let f10Lvs := if f10Rem > 0 then f10Rem * 2 ^ ((stopD - max d (10 - kv)) + tailShift) else 0
    let f11Lvs := if f11Rem > 0 then f11Rem * 2 ^ ((stopD - max d (11 - kv)) + tailShift) else 0
    let limAtEnd := effBase + tailQLvs + f10Lvs + f11Lvs
    let unitLvs := 2 ^ (left + 1 + tailShift)
    let need := n - limAtEnd / unitLvs
    let exAll := min rest extraFr
    let hAll := hot + exAll
    let rAll := rest - exAll
    let r2All := min r2_0 rAll
    let r3All := min r3_0 (rAll - r2All)
    let mAll := rAll - r2All - r3All
    let remCnt := 10 - s1 - kt
    let capU := if remCnt == 0 then 0 else min MAX_U_N (min (hot + rest) (if remCnt ≥ 10 then 80 else n * 2 ^ remCnt))
    let ps :=
      assignCohort3DyN hAll ntop nd (sumProbRangeN b s1 kv lv d stopD 0 0) (sumProbRangeN b s1 kv lv d stopD 0 1) (sumProbRangeN b s1 kv lv d stopD 0 2) ++
      assignCohort3DyN r2All ntop nd (sumProbRangeN b s1 kv lv d stopD 1 0) (sumProbRangeN b s1 kv lv d stopD 1 1) (sumProbRangeN b s1 kv lv d stopD 1 2) ++
      assignCohort3DyN r3All ntop nd (sumProbRangeN b s1 kv lv d stopD 2 0) (sumProbRangeN b s1 kv lv d stopD 2 1) (sumProbRangeN b s1 kv lv d stopD 2 2) ++
      assignCohort3DyN mAll ntop nd (sumProbRangeN b s1 kv lv d stopD 3 0) (sumProbRangeN b s1 kv lv d stopD 3 1) (sumProbRangeN b s1 kv lv d stopD 3 2)
    let capAll := min (hot + rest) (max need capU)
    let tailAll := tailHitsVecDyN capAll ps
    let stopCnt := min stopD (max d (10 - s1 - kv))
    let stopB0 := min stopCnt (max d (5 - s1 - kv))
    let r2Cur := min r2_0 rest
    let r3Cur := min r3_0 (rest - r2Cur)
    let mCur := rest - r2Cur - r3Cur
    let capC := min (hot + rest) capU
    let tailCnt :=
      if capU > 0 && stopCnt > d then
        let psc :=
          (if stopB0 > d then
             assignCohort3DyN hot ntop nd (sumProbRangeN b s1 kv lv d stopB0 0 0) (sumProbRangeN b s1 kv lv d stopB0 0 1) (sumProbRangeN b s1 kv lv d stopB0 0 2)
           else []) ++
          assignCohort3DyN r2Cur ntop nd (sumProbRangeN b s1 kv lv d stopCnt 1 0) (sumProbRangeN b s1 kv lv d stopCnt 1 1) (sumProbRangeN b s1 kv lv d stopCnt 1 2) ++
          assignCohort3DyN r3Cur ntop nd (sumProbRangeN b s1 kv lv d stopCnt 2 0) (sumProbRangeN b s1 kv lv d stopCnt 2 1) (sumProbRangeN b s1 kv lv d stopCnt 2 2) ++
          assignCohort3DyN mCur ntop nd (sumProbRangeN b s1 kv lv d stopCnt 3 0) (sumProbRangeN b s1 kv lv d stopCnt 3 1) (sumProbRangeN b s1 kv lv d stopCnt 3 2)
        tailHitsVecDyN capC psc
      else []
    (need > hot + rest → F (left + 1) n d hot rest extraFr u ≤ 0) ∧
    (0 < need → need ≤ hot + rest →
      F (left + 1) n d hot rest extraFr u ≤
        if u ≤ capU then
          min ((if max need u ≤ capAll then tailAll.getD (max need u) DyN.zero else DyN.zero).toRat)
              ((if u == 0 then DyN.one else if stopCnt > d && u ≤ capC then tailCnt.getD u DyN.zero else DyN.zero).toRat)
        else 0)
  step : ∀ left n d hot rest extraFr, n ≠ 0 → n < 8 →
    (kv + d ≥ 10 → extraFr = 0) →
    let kt := kv + d
    let maxW := if n == 1 then 2 else min (2 * n) (2 ^ d + 1)
    let multKill := if n == 1 then 1 else 2
    let fHere := (if kt == 10 then free10 else 0) + (if kt == 11 then free11 else 0)
    let tailMult := 2 ^ tailShift
    let tailQLvs := if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
    let baseReq := 2 * n - multKill * fHere
    let maxUseful :=
      if left == 0 then
        if baseReq * tailMult ≤ effBase + tailQLvs then 0
        else (baseReq - (effBase + tailQLvs) / tailMult + multKill - 1) / multKill
      else (baseReq + multKill - 1) / multKill
    let r2Cur := min r2_0 rest
    let r3Cur := min r3_0 (rest - r2Cur)
    let mCur := rest - r2Cur - r3Cur
    ∃ psHot psR2 psR3 psFar : List ℚ,
      Cohort3Dom hot ntop nd maxW
        (wIndFrEffN b s1 kv lv d 0 0) (wIndFrEffN b s1 kv lv d 0 1) (wIndFrEffN b s1 kv lv d 0 2)
        (wTotFrEffN b s1 kv lv d 0 0) (wTotFrEffN b s1 kv lv d 0 1) (wTotFrEffN b s1 kv lv d 0 2) psHot ∧
      Cohort3Dom r2Cur ntop nd maxW
        (wIndFrEffN b s1 kv lv d 1 0) (wIndFrEffN b s1 kv lv d 1 1) (wIndFrEffN b s1 kv lv d 1 2)
        (wTotFrEffN b s1 kv lv d 1 0) (wTotFrEffN b s1 kv lv d 1 1) (wTotFrEffN b s1 kv lv d 1 2) psR2 ∧
      Cohort3Dom r3Cur ntop nd maxW
        (wIndFrEffN b s1 kv lv d 2 0) (wIndFrEffN b s1 kv lv d 2 1) (wIndFrEffN b s1 kv lv d 2 2)
        (wTotFrEffN b s1 kv lv d 2 0) (wTotFrEffN b s1 kv lv d 2 1) (wTotFrEffN b s1 kv lv d 2 2) psR3 ∧
      Cohort3Dom mCur ntop nd maxW
        (wIndFrEffN b s1 kv lv d 3 0) (wIndFrEffN b s1 kv lv d 3 1) (wIndFrEffN b s1 kv lv d 3 2)
        (wTotFrEffN b s1 kv lv d 3 0) (wTotFrEffN b s1 kv lv d 3 1) (wTotFrEffN b s1 kv lv d 3 2) psFar ∧
      ∀ u ≤ MAX_U_N,
        F (left + 1) n d hot rest extraFr u ≤
          pbExpect (min hot maxUseful) (fun uh =>
            pbExpect (min rest maxUseful) (fun ur =>
              let j := uh + ur
              if j ≥ maxUseful then (if u ≤ doneCountN s1 kt maxUseful ur then (1 : ℚ) else 0)
              else if left == 0 then 0
              else
                let rem := baseReq - multKill * j
                let sh := shiftCountN s1 kt uh ur
                if u ≤ sh then F left rem (d + 1) (hot - uh) (rest - ur) extraFr 0
                else F left rem (d + 1) (hot - uh) (rest - ur) extraFr (u - sh))
              (psR2 ++ psR3 ++ psFar) 0) psHot 0

theorem goFreshTailN_sound
    {qTot b s1 kv lv r2_0 r3_0 ntop nd stopD tailShift effBase free10 free11 : ℕ}
    {F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (spec : FreshTailSpec qTot b s1 kv lv r2_0 r3_0 ntop nd stopD tailShift effBase free10 free11 F)
    (hZeroTerm : ∀ left n d hot rest extraFr u, u ≤ MAX_U_N → 0 < u →
      (n = 0 ∨ n * 2 ^ (left + tailShift) ≤
        effBase + (if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0) +
        (if left > 0 ∧ kv + d ≤ 10 ∧ free10 > 0 then free10 * 2 ^ ((stopD - max d (10 - kv)) + tailShift) else 0) +
        (if left > 0 ∧ kv + d ≤ 11 ∧ kv + stopD > 11 ∧ free11 > 0 then free11 * 2 ^ ((stopD - max d (11 - kv)) + tailShift) else 0)) →
      F left n d hot rest extraFr u ≤ 0) :
    ∀ left n d hot rest extraFr u, u ≤ MAX_U_N →
      F left n d hot rest extraFr u ≤
        ((goFreshTailN qTot b s1 kv lv r2_0 r3_0 ntop nd stopD tailShift effBase free10 free11
            left n d hot rest extraFr).getD u DyN.zero).toRat := by
  intro left
  induction left with
  | zero =>
    intro n d hot rest extraFr u hu
    unfold goFreshTailN; dsimp only
    by_cases hcond : (n == 0 || decide (n * 2 ^ tailShift ≤ effBase + if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0)) = true
    · rw [if_pos hcond]
      by_cases hu0 : u = 0
      · subst hu0; rw [tailUnitN_getD_zero_eq]; exact spec.le_one 0 n d hot rest extraFr 0 hu
      · rw [tailUnitN_getD_one hu, if_neg hu0]
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        refine hZeroTerm 0 n d hot rest extraFr u hu (by omega) ?_
        rcases hcond with rfl | hle
        · exact Or.inl rfl
        · right; simpa using hle
    · rw [if_neg hcond, tailZeroN_getD_zero]
      exact spec.base0 n d hot rest extraFr u hu (by simpa using hcond)
  | succ left ih =>
    intro n d hot0 rest0 extraFr0 u hu
    have hnorm :
        let exProm := if kv + d ≥ 10 then min rest0 extraFr0 else 0
        F (left + 1) n d hot0 rest0 extraFr0 u ≤
          F (left + 1) n d (hot0 + exProm) (rest0 - exProm) (if kv + d ≥ 10 then 0 else extraFr0) u := by
      dsimp only
      by_cases h10 : kv + d ≥ 10
      · rw [if_pos h10, if_pos h10]
        exact spec.promote_ge10 left n d hot0 rest0 extraFr0 u hu h10
      · rw [if_neg h10, if_neg h10, Nat.add_zero, Nat.sub_zero]
    refine le_trans hnorm ?_
    unfold goFreshTailN; dsimp only
    set exProm := if kv + d ≥ 10 then min rest0 extraFr0 else 0
    set hot := hot0 + exProm
    set rest := rest0 - exProm
    set extraFr := if kv + d ≥ 10 then 0 else extraFr0
    have hex10 : kv + d ≥ 10 → extraFr = 0 := fun h => by dsimp only [extraFr]; rw [if_pos h]
    by_cases hn0 : n = 0
    · rw [if_pos (by simp [hn0])]
      by_cases hu0 : u = 0
      · subst hu0; rw [tailUnitN_getD_zero_eq]; exact spec.le_one _ n d hot rest extraFr 0 hu
      · rw [tailUnitN_getD_one hu, if_neg hu0]
        exact hZeroTerm (left + 1) n d hot rest extraFr u hu (by omega) (Or.inl hn0)
    · rw [if_neg (by simp [hn0])]
      set tailQLvs := if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
      set f10Rem := if kv + d ≤ 10 then free10 else 0
      set f11Rem := if kv + d ≤ 11 && decide (kv + stopD > 11) then free11 else 0
      set f10Lvs := if f10Rem > 0 then f10Rem * 2 ^ ((stopD - max d (10 - kv)) + tailShift) else 0
      set f11Lvs := if f11Rem > 0 then f11Rem * 2 ^ ((stopD - max d (11 - kv)) + tailShift) else 0
      set limAtEnd := effBase + tailQLvs + f10Lvs + f11Lvs
      set unitLvs := 2 ^ (left + 1 + tailShift)
      by_cases hlim : n * unitLvs ≤ limAtEnd
      · rw [if_pos hlim]
        by_cases hu0 : u = 0
        · subst hu0; rw [tailUnitN_getD_zero_eq]; exact spec.le_one _ n d hot rest extraFr 0 hu
        · rw [tailUnitN_getD_one hu, if_neg hu0]
          refine hZeroTerm (left + 1) n d hot rest extraFr u hu (by omega) (Or.inr ?_)
          have hf10 : f10Lvs = (if left + 1 > 0 ∧ kv + d ≤ 10 ∧ free10 > 0 then free10 * 2 ^ ((stopD - max d (10 - kv)) + tailShift) else 0) := by
            dsimp only [f10Lvs, f10Rem]; split_ifs <;> omega
          have hf11 : f11Lvs = (if left + 1 > 0 ∧ kv + d ≤ 11 ∧ kv + stopD > 11 ∧ free11 > 0 then free11 * 2 ^ ((stopD - max d (11 - kv)) + tailShift) else 0) := by
            dsimp only [f11Lvs, f11Rem]; split_ifs <;> simp_all <;> omega
          dsimp only [limAtEnd, unitLvs] at hlim; linarith
      · rw [if_neg hlim]
        by_cases hprune : (n - hot - rest - f10Rem - f11Rem) * unitLvs > effBase + tailQLvs
        · rw [if_pos hprune, tailZeroN_getD_zero]
          exact spec.prune left n d hot rest extraFr u hu hex10 hprune
        · rw [if_neg hprune]
          by_cases hge8 : 8 ≤ n
          · rw [if_pos hge8]
            set need := n - limAtEnd / unitLvs
            have hneed_pos : 0 < need := by
              by_contra h0
              have hle_div : n ≤ limAtEnd / unitLvs := by omega
              exact hlim ((Nat.mul_le_mul_right unitLvs hle_div).trans (Nat.div_mul_le_self limAtEnd unitLvs))
            rw [if_neg (by simp; omega)]
            by_cases hneedhi : need > hot + rest
            · rw [if_pos hneedhi, tailZeroN_getD_zero]
              exact (spec.big_n left n d hot rest extraFr u hu hn0 hge8 hex10).1 hneedhi
            · rw [if_neg hneedhi]
              have hneed_le : need ≤ hot + rest := Nat.le_of_not_gt hneedhi
              have hbd := (spec.big_n left n d hot rest extraFr u hu hn0 hge8 hex10).2 hneed_pos hneed_le
              refine le_trans hbd ?_
              have hlt : u < MAX_U_N + 1 := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt),
                  Option.getD_some, List.getElem_ofFn]
              by_cases hcu : u ≤ (if 10 - s1 - (kv + d) == 0 then 0 else min MAX_U_N (min (hot + rest) (if 10 - s1 - (kv + d) ≥ 10 then 80 else n * 2 ^ (10 - s1 - (kv + d)))))
              · rw [if_pos hcu, if_pos hcu, toRat_minDyN]
              · rw [if_neg hcu, if_neg hcu, DyN.toRat_zero]
          · rw [if_neg hge8]
            have hlt8 : n < 8 := by omega
            obtain ⟨psHot, psR2, psR3, psFar, hHot, hR2, hR3, hFar, hstep⟩ := spec.step left n d hot rest extraFr hn0 hlt8 hex10
            refine le_trans (hstep u hu) ?_
            refine pb2D_cohort3_4g_tail_sound ?_ ?_ hHot hR2 hR3 hFar hu
            · intro uh _ ur _ v hv; dsimp only
              by_cases hj : uh + ur ≥ _
              · rw [if_pos hj]; by_cases hvc : v ≤ doneCountN s1 (kv + d) _ ur <;> simp [hvc]
              · rw [if_neg hj]
                by_cases hl0 : (left == 0) = true
                · rw [if_pos hl0]; norm_num
                · rw [if_neg hl0]
                  by_cases hvj : v ≤ shiftCountN s1 (kv + d) uh ur
                  · rw [if_pos hvj]; exact spec.le_one left _ (d + 1) (hot - uh) (rest - ur) extraFr 0 (Nat.zero_le _)
                  · rw [if_neg hvj]; exact spec.le_one left _ (d + 1) (hot - uh) (rest - ur) extraFr (v - shiftCountN s1 (kv + d) uh ur) (by omega)
            · intro uh _ ur _ v hv; dsimp only
              by_cases hj : uh + ur ≥ _
              · rw [if_pos hj, if_pos hj]; exact shiftTailN_unit_ge _ v hv
              · rw [if_neg hj, if_neg hj]
                by_cases hl0 : (left == 0) = true
                · rw [if_pos hl0, if_pos hl0, tailZeroN_getD_zero]
                · rw [if_neg hl0, if_neg hl0]
                  exact shiftTailN_getD_ge (fun w hw => ih _ (d + 1) (hot - uh) (rest - ur) extraFr w hw) (shiftCountN s1 (kv + d) uh ur) v hv

/-! ### 4. Full Inductive Soundness of `goGoldTailN` (`v7.11` 4-cohort) -/

/-- Exact abstract recurrence predicate for a Calendar-Block `v7.11` 4-cohort Event B witness-tree survival
    tail family `G left n k hot rest maxRuns u ∈ [0, 1]` (`u ≤ MAX_U_N`). -/
structure GoldTailSpec (qTot qAv b s1 r2_0 r3_0 ntop nd nOn stopK tailShift effBase startK uBase reqD : ℕ)
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop where
  le_one : ∀ left n k hot rest maxRuns u, u ≤ MAX_U_N → G left n k hot rest maxRuns u ≤ 1
  zero_n_lt : ∀ left k hot rest maxRuns u, u ≤ MAX_U_N → k < reqD → G left 0 k hot rest maxRuns u ≤ 0
  zero_n_u_pos : ∀ left k hot rest maxRuns u, u ≤ MAX_U_N → 0 < u → G left 0 k hot rest maxRuns u ≤ 0
  base0_fail : ∀ n k hot rest maxRuns u, u ≤ MAX_U_N → n ≠ 0 →
    let limAtEnd := effBase + (if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0)
    ¬ (n * 2 ^ tailShift ≤ limAtEnd) → G 0 n k hot rest maxRuns u ≤ 0
  base0_u_pos : ∀ n k hot rest maxRuns u, u ≤ MAX_U_N → 0 < u → G 0 n k hot rest maxRuns u ≤ 0
  prune : ∀ left n k hot rest maxRuns u, u ≤ MAX_U_N → n ≠ 0 →
    let limAtEnd := effBase + (if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0)
    (n - hot - rest) * 2 ^ (left + 1 + tailShift) > limAtEnd →
    G (left + 1) n k hot rest maxRuns u ≤ 0
  run_fr_bd : ∀ left n k hot rest maxRuns u, u ≤ MAX_U_N → n ≠ 0 →
    let limAtEnd := effBase + (if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0)
    (n * 2 ^ (left + 1 + tailShift) ≤ limAtEnd ∨ (3 ≤ k ∧ k ≤ 9)) →
    let uBef := uBase + (qAv - hot - rest)
    let free10 := min 2 uBef
    let free11 := binF11N (uBef - 2)
    let i := 5 * b + 1 + s1
    let lv := i + k
    let stopD := min 10 (49 - lv)
    let endD := min 11 (49 - lv)
    let tshift := endD - stopD
    let eb := if lv + endD ≤ 49 then siteBoundN qTot (lv + endD) else 0
    let extraFr := if b ≥ 2 then nOn else 0
    let frRaw :=
      if k < 3 then constTailN MAX_U_N DyN.one
      else if k > 9 then Track2EventBGold.tailUnitN
      else if lv ≥ 49 then Track2EventBGold.tailUnitN
      else goFreshTailN qTot b s1 k lv r2_0 r3_0 ntop nd stopD tshift eb free10 free11
            stopD 1 0 hot rest extraFr
    let frT := runFrAllN b s1 r2_0 r3_0 ntop nd stopK n k hot rest frRaw
    G (left + 1) n k hot rest maxRuns u ≤ (frT.getD u DyN.zero).toRat
  last_layer : ∀ n k hot rest maxRuns, n ≠ 0 →
    let limAtEnd := effBase + (if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0)
    let maxW := min (2 * n) (2 ^ (k - startK) + 1)
    let multKill := if n == 1 then 1 else 2
    let need :=
      if k + 1 < reqD then (2 * n + multKill - 1) / multKill
      else if 2 * n * 2 ^ tailShift ≤ limAtEnd then 0
      else (2 * n - limAtEnd / 2 ^ tailShift + multKill - 1) / multKill
    let r2Cur := min r2_0 rest
    let r3Cur := min r3_0 (rest - r2Cur)
    let mCur := rest - r2Cur - r3Cur
    ∃ psHot psR2 psR3 psFar : List ℚ,
      Cohort3Dom hot ntop nd maxW
        (wIndCalDyN b s1 0 0 k) (wIndCalDyN b s1 0 1 k) (wIndCalDyN b s1 0 2 k)
        (wTotCalDyN b s1 0 0 k) (wTotCalDyN b s1 0 1 k) (wTotCalDyN b s1 0 2 k) psHot ∧
      Cohort3Dom r2Cur ntop nd maxW
        (wIndCalDyN b s1 1 0 k) (wIndCalDyN b s1 1 1 k) (wIndCalDyN b s1 1 2 k)
        (wTotCalDyN b s1 1 0 k) (wTotCalDyN b s1 1 1 k) (wTotCalDyN b s1 1 2 k) psR2 ∧
      Cohort3Dom r3Cur ntop nd maxW
        (wIndCalDyN b s1 2 0 k) (wIndCalDyN b s1 2 1 k) (wIndCalDyN b s1 2 2 k)
        (wTotCalDyN b s1 2 0 k) (wTotCalDyN b s1 2 1 k) (wTotCalDyN b s1 2 2 k) psR3 ∧
      Cohort3Dom mCur ntop nd maxW
        (wIndCalDyN b s1 3 0 k) (wIndCalDyN b s1 3 1 k) (wIndCalDyN b s1 3 2 k)
        (wTotCalDyN b s1 3 0 k) (wTotCalDyN b s1 3 1 k) (wTotCalDyN b s1 3 2 k) psFar ∧
      ∀ u ≤ MAX_U_N,
        G 1 n k hot rest maxRuns u ≤
          pbExpect (min hot need) (fun uh =>
            pbExpect (min rest need) (fun ur =>
              if uh + ur ≥ need then (if u ≤ doneCountN s1 k need ur then (1 : ℚ) else 0) else 0)
              (psR2 ++ psR3 ++ psFar) 0) psHot 0
  step_ne2 : ∀ left n k hot rest maxRuns, left ≠ 0 → n ≠ 0 → n ≠ 2 →
    let maxW := if n == 1 then 2 else min (2 * n) (2 ^ (k - startK) + 1)
    let multKill := if n == 1 then 1 else 2
    let maxUseful := (2 * n + multKill - 1) / multKill
    let r2Cur := min r2_0 rest
    let r3Cur := min r3_0 (rest - r2Cur)
    let mCur := rest - r2Cur - r3Cur
    ∃ psHot psR2 psR3 psFar : List ℚ,
      Cohort3Dom hot ntop nd maxW
        (wIndCalDyN b s1 0 0 k) (wIndCalDyN b s1 0 1 k) (wIndCalDyN b s1 0 2 k)
        (wTotCalDyN b s1 0 0 k) (wTotCalDyN b s1 0 1 k) (wTotCalDyN b s1 0 2 k) psHot ∧
      Cohort3Dom r2Cur ntop nd maxW
        (wIndCalDyN b s1 1 0 k) (wIndCalDyN b s1 1 1 k) (wIndCalDyN b s1 1 2 k)
        (wTotCalDyN b s1 1 0 k) (wTotCalDyN b s1 1 1 k) (wTotCalDyN b s1 1 2 k) psR2 ∧
      Cohort3Dom r3Cur ntop nd maxW
        (wIndCalDyN b s1 2 0 k) (wIndCalDyN b s1 2 1 k) (wIndCalDyN b s1 2 2 k)
        (wTotCalDyN b s1 2 0 k) (wTotCalDyN b s1 2 1 k) (wTotCalDyN b s1 2 2 k) psR3 ∧
      Cohort3Dom mCur ntop nd maxW
        (wIndCalDyN b s1 3 0 k) (wIndCalDyN b s1 3 1 k) (wIndCalDyN b s1 3 2 k)
        (wTotCalDyN b s1 3 0 k) (wTotCalDyN b s1 3 1 k) (wTotCalDyN b s1 3 2 k) psFar ∧
      ∀ u ≤ MAX_U_N,
        G (left + 1) n k hot rest maxRuns u ≤
          pbExpect (min hot maxUseful) (fun uh =>
            pbExpect (min rest maxUseful) (fun ur =>
              let j := uh + ur
              if j ≥ maxUseful then
                (if k + 1 ≥ reqD then (if u ≤ doneCountN s1 k maxUseful ur then (1 : ℚ) else 0) else 0)
              else
                let rem := 2 * n - multKill * j
                let nruns := if rem == 2 then (if n == 1 then 1 else 2) else (if rem == 1 then 1 else 0)
                let sh := shiftCountN s1 k uh ur
                if u ≤ sh then G left rem (k + 1) (hot - uh) (rest - ur) nruns 0
                else G left rem (k + 1) (hot - uh) (rest - ur) nruns (u - sh))
              (psR2 ++ psR3 ++ psFar) 0) psHot 0
  step_n2 : ∀ left k hot rest maxRuns, left ≠ 0 →
    let r2Cur := min r2_0 rest
    let r3Cur := min r3_0 (rest - r2Cur)
    let mCur := rest - r2Cur - r3Cur
    (2 ≤ maxRuns ∧
      ∃ psHot psR2 psR3 psFar : List ℚ,
        Cohort3Dom hot ntop nd (min 4 (2 ^ (k - startK) + 1))
          (wIndCalDyN b s1 0 0 k) (wIndCalDyN b s1 0 1 k) (wIndCalDyN b s1 0 2 k)
          (wTotCalDyN b s1 0 0 k) (wTotCalDyN b s1 0 1 k) (wTotCalDyN b s1 0 2 k) psHot ∧
        Cohort3Dom r2Cur ntop nd (min 4 (2 ^ (k - startK) + 1))
          (wIndCalDyN b s1 1 0 k) (wIndCalDyN b s1 1 1 k) (wIndCalDyN b s1 1 2 k)
          (wTotCalDyN b s1 1 0 k) (wTotCalDyN b s1 1 1 k) (wTotCalDyN b s1 1 2 k) psR2 ∧
        Cohort3Dom r3Cur ntop nd (min 4 (2 ^ (k - startK) + 1))
          (wIndCalDyN b s1 2 0 k) (wIndCalDyN b s1 2 1 k) (wIndCalDyN b s1 2 2 k)
          (wTotCalDyN b s1 2 0 k) (wTotCalDyN b s1 2 1 k) (wTotCalDyN b s1 2 2 k) psR3 ∧
        Cohort3Dom mCur ntop nd (min 4 (2 ^ (k - startK) + 1))
          (wIndCalDyN b s1 3 0 k) (wIndCalDyN b s1 3 1 k) (wIndCalDyN b s1 3 2 k)
          (wTotCalDyN b s1 3 0 k) (wTotCalDyN b s1 3 1 k) (wTotCalDyN b s1 3 2 k) psFar ∧
        ∀ u ≤ MAX_U_N,
          G (left + 1) 2 k hot rest maxRuns u ≤
            pbExpect (min hot 4) (fun uh =>
              pbExpect (min rest 4) (fun ur =>
                let j := uh + ur
                if j ≥ 4 then
                  (if k + 1 ≥ reqD then (if u ≤ doneCountN s1 k 4 ur then (1 : ℚ) else 0) else 0)
                else
                  let rem := 4 - j
                  let nruns := if rem == 2 then 2 else (if rem == 1 then 1 else 0)
                  let sh := shiftCountN s1 k uh ur
                  if u ≤ sh then G left rem (k + 1) (hot - uh) (rest - ur) nruns 0
                  else G left rem (k + 1) (hot - uh) (rest - ur) nruns (u - sh))
                (psR2 ++ psR3 ++ psFar) 0) psHot 0) ∨
    (let mkTriple (wi wt : DyN) : DyN × DyN × DyN := (minDyN wt wi, minDyN wt (DyN.mulUp (ofNatUp 2) wi), wt)
     let mkList (cnt c : ℕ) : List (DyN × DyN × DyN) :=
       List.zipWith mkTriple
         (assignCohort3DyN cnt ntop nd (wIndCalDyN b s1 c 0 k) (wIndCalDyN b s1 c 1 k) (wIndCalDyN b s1 c 2 k))
         (assignCohort3DyN cnt ntop nd (wTotCalDyN b s1 c 0 k) (wTotCalDyN b s1 c 1 k) (wTotCalDyN b s1 c 2 k))
     let maxA := min 1 (hot + rest)
     let stopFn : (ℕ × ℕ × ℕ) → Bool := fun (a, uh, ur) => decide (a + uh + ur ≥ 4)
     let baseR : (ℕ × ℕ × ℕ) → ℕ → ℚ := fun (a, uh, ur) u =>
       let j := uh + ur
       if j ≥ 4 || a + j ≥ 4 then
         (if k + 1 ≥ reqD then (if u ≤ doneCountN s1 k 4 ur then (1 : ℚ) else 0) else 0)
       else
         let rem := 4 - a - j
         let nruns := if rem == 2 then min 2 (1 + a) else (if rem == 1 then 1 else 0)
         let sh := shiftCountN s1 k uh ur
         if u ≤ sh then G left rem (k + 1) (hot - uh) (rest - ur) nruns 0
         else G left rem (k + 1) (hot - uh) (rest - ur) nruns (u - sh)
     let triR := mkList r2Cur 1 ++ mkList r3Cur 2 ++ mkList mCur 3
     ∃ psH psR : List (ℚ × ℚ),
       psH.length = (mkList hot 0).length ∧
       (∀ i (h1 : i < psH.length) (h2 : i < (mkList hot 0).length),
         0 ≤ psH[i].1 ∧ psH[i].1 ≤ (mkList hot 0)[i].1.toRat ∧
         0 ≤ psH[i].2 ∧ psH[i].2 ≤ (mkList hot 0)[i].2.1.toRat ∧
         psH[i].1 + psH[i].2 ≤ 1 ∧ psH[i].1 + psH[i].2 ≤ (mkList hot 0)[i].2.2.toRat) ∧
       psR.length = triR.length ∧
       (∀ i (h1 : i < psR.length) (h2 : i < triR.length),
         0 ≤ psR[i].1 ∧ psR[i].1 ≤ triR[i].1.toRat ∧
         0 ≤ psR[i].2 ∧ psR[i].2 ≤ triR[i].2.1.toRat ∧
         psR[i].1 + psR[i].2 ≤ 1 ∧ psR[i].1 + psR[i].2 ≤ triR[i].2.2.toRat) ∧
       ∀ u ≤ MAX_U_N,
         G (left + 1) 2 k hot rest maxRuns u ≤
           trinomialExpect stopFn
             (fun (a, uh, ur) => (min maxA (a + 1), uh + 1, ur))
             (fun (a, uh, ur) => (a, uh + 1, ur))
             (fun st => trinomialExpect stopFn
               (fun (a, uh, ur) => (min maxA (a + 1), uh, ur + 1))
               (fun (a, uh, ur) => (a, uh, ur + 1))
               (fun st2 => baseR st2 u) psR st)
             psH (0, 0, 0))

private theorem trinomialExpect_le_one {σ : Type*} (stop : σ → Bool) (stepI stepB : σ → σ)
    {base : σ → ℚ} (hb : ∀ s, base s ≤ 1) :
    ∀ (qs : List (ℚ × ℚ)), (∀ q ∈ qs, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1) →
      ∀ s, trinomialExpect stop stepI stepB base qs s ≤ 1
  | [], _, s => hb s
  | q :: qs, hqs, s => by
    have hq := hqs q (List.mem_cons_self ..)
    have hqs' : ∀ x ∈ qs, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := fun x hx => hqs x (List.mem_cons_of_mem q hx)
    simp only [trinomialExpect]
    by_cases hs : stop s = true
    · rw [if_pos hs]; exact hb s
    · rw [if_neg hs]
      have m0 := mul_le_mul_of_nonneg_left (trinomialExpect_le_one stop stepI stepB hb qs hqs' s) (by linarith : 0 ≤ 1 - q.1 - q.2)
      have m1 := mul_le_mul_of_nonneg_left (trinomialExpect_le_one stop stepI stepB hb qs hqs' (stepI s)) hq.1
      have m2 := mul_le_mul_of_nonneg_left (trinomialExpect_le_one stop stepI stepB hb qs hqs' (stepB s)) hq.2.1
      linarith

private theorem nested_vmaxFoldTailN_sound {σ : Type*}
    (stop : σ → Bool) (stepIH stepBH stepIR stepBR : σ → σ)
    {baseR : σ → ℕ → ℚ} {baseT : σ → TailUN}
    {psH psR : List (ℚ × ℚ)} {triH triR : List (DyN × DyN × DyN)}
    (hb1 : ∀ s v, v ≤ MAX_U_N → baseR s v ≤ 1)
    (hbLe : ∀ s v, v ≤ MAX_U_N → baseR s v ≤ ((baseT s).getD v DyN.zero).toRat)
    (hlenH : psH.length = triH.length)
    (hdomH : ∀ i (h1 : i < psH.length) (h2 : i < triH.length),
      0 ≤ psH[i].1 ∧ psH[i].1 ≤ triH[i].1.toRat ∧
      0 ≤ psH[i].2 ∧ psH[i].2 ≤ triH[i].2.1.toRat ∧
      psH[i].1 + psH[i].2 ≤ 1 ∧ psH[i].1 + psH[i].2 ≤ triH[i].2.2.toRat)
    (hlenR : psR.length = triR.length)
    (hdomR : ∀ i (h1 : i < psR.length) (h2 : i < triR.length),
      0 ≤ psR[i].1 ∧ psR[i].1 ≤ triR[i].1.toRat ∧
      0 ≤ psR[i].2 ∧ psR[i].2 ≤ triR[i].2.1.toRat ∧
      psR[i].1 + psR[i].2 ≤ 1 ∧ psR[i].1 + psR[i].2 ≤ triR[i].2.2.toRat)
    (s0 : σ) {u : ℕ} (hu : u ≤ MAX_U_N) :
    trinomialExpect stop stepIH stepBH
      (fun st => trinomialExpect stop stepIR stepBR (fun st2 => baseR st2 u) psR st) psH s0 ≤
      ((vmaxFoldTailN MAX_U_N stop stepIH stepBH
         (vmaxFoldTailN MAX_U_N stop stepIR stepBR baseT triR) triH s0).getD u DyN.zero).toRat := by
  have hpsR01 : ∀ q ∈ psR, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have hd := hdomR i hi (by omega); exact ⟨hd.1, hd.2.2.1, hd.2.2.2.2.1⟩
  exact vmaxFoldTailN_sound stop stepIH stepBH
    (fun st v hv => trinomialExpect_le_one stop stepIR stepBR (fun st2 => hb1 st2 v hv) psR hpsR01 st)
    (fun st v hv => vmaxFoldTailN_sound stop stepIR stepBR hb1 hbLe hlenR hdomR st hv)
    hlenH hdomH s0 hu

/-- **Full Fuel-Induction Soundness of `goGoldTailN` (`v7.11` 4-cohort)**:
    For ANY `left, n, k, hot, rest, maxRuns` and ANY `u ≤ MAX_U_N`, any family `G` satisfying
    `GoldTailSpec` is upper-bounded coordinatewise by `goGoldTailN`! -/
theorem goGoldTailN_sound
    {qTot qAv b s1 r2_0 r3_0 ntop nd nOn stopK tailShift effBase startK uBase reqD : ℕ}
    {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (spec : GoldTailSpec qTot qAv b s1 r2_0 r3_0 ntop nd nOn stopK tailShift effBase startK uBase reqD G) :
    ∀ left n k hot rest maxRuns u, u ≤ MAX_U_N →
      G left n k hot rest maxRuns u ≤
        ((goGoldTailN qTot qAv b s1 r2_0 r3_0 ntop nd nOn stopK tailShift effBase startK uBase reqD
            left n k hot rest maxRuns).getD u DyN.zero).toRat := by
  intro left
  induction left with
  | zero =>
    intro n k hot rest maxRuns u hu
    unfold goGoldTailN; dsimp only
    by_cases hn0 : n = 0
    · subst hn0; rw [if_pos rfl]
      by_cases hk : k ≥ reqD
      · rw [if_pos hk]
        by_cases hu0 : u = 0
        · subst hu0; rw [tailUnitN_getD_zero_eq]; exact spec.le_one 0 0 k hot rest maxRuns 0 hu
        · rw [tailUnitN_getD_one hu, if_neg hu0]; exact spec.zero_n_u_pos 0 k hot rest maxRuns u hu (by omega)
      · rw [if_neg hk, tailZeroN_getD_zero]; exact spec.zero_n_lt 0 k hot rest maxRuns u hu (by omega)
    · rw [if_neg (by simp [hn0])]
      by_cases hlim : n * 2 ^ tailShift ≤ effBase + if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
      · rw [if_pos hlim]
        by_cases hu0 : u = 0
        · subst hu0; rw [tailUnitN_getD_zero_eq]; exact spec.le_one 0 n k hot rest maxRuns 0 hu
        · rw [tailUnitN_getD_one hu, if_neg hu0]; exact spec.base0_u_pos n k hot rest maxRuns u hu (by omega)
      · rw [if_neg hlim, tailZeroN_getD_zero]; exact spec.base0_fail n k hot rest maxRuns u hu hn0 hlim
  | succ left ih =>
    intro n k hot rest maxRuns u hu
    unfold goGoldTailN; dsimp only
    by_cases hn0 : n = 0
    · subst hn0; rw [if_pos rfl]
      by_cases hk : k ≥ reqD
      · rw [if_pos hk]
        by_cases hu0 : u = 0
        · subst hu0; rw [tailUnitN_getD_zero_eq]; exact spec.le_one _ 0 k hot rest maxRuns 0 hu
        · rw [tailUnitN_getD_one hu, if_neg hu0]; exact spec.zero_n_u_pos _ k hot rest maxRuns u hu (by omega)
      · rw [if_neg hk, tailZeroN_getD_zero]; exact spec.zero_n_lt _ k hot rest maxRuns u hu (by omega)
    · rw [if_neg (by simp [hn0])]
      set limAtEnd := effBase + if tailShift > 0 then qTot * (2 ^ tailShift - 1) else 0
      by_cases hlim : n * 2 ^ (left + 1 + tailShift) ≤ limAtEnd
      · rw [if_pos hlim]
        exact spec.run_fr_bd left n k hot rest maxRuns u hu hn0 (Or.inl hlim)
      · rw [if_neg hlim]
        by_cases hprune : (n - hot - rest) * 2 ^ (left + 1 + tailShift) > limAtEnd
        · rw [if_pos hprune, tailZeroN_getD_zero]
          exact spec.prune left n k hot rest maxRuns u hu hn0 hprune
        · rw [if_neg hprune]
          suffices hbest : ∀ best : TailUN, G (left + 1) n k hot rest maxRuns u ≤ (best.getD u DyN.zero).toRat →
              G (left + 1) n k hot rest maxRuns u ≤
                ((if (decide (3 ≤ k) && decide (k ≤ 9)) = true then
                    Track2EventBGold.tailMinN best
                      (runFrAllN b s1 r2_0 r3_0 ntop nd stopK n k hot rest
                        (if k < 3 then constTailN MAX_U_N DyN.one
                         else if k > 9 then Track2EventBGold.tailUnitN
                         else if 5 * b + 1 + s1 + k ≥ 49 then Track2EventBGold.tailUnitN
                         else goFreshTailN qTot b s1 k (5 * b + 1 + s1 + k) r2_0 r3_0 ntop nd
                                (min 10 (49 - (5 * b + 1 + s1 + k)))
                                (min 11 (49 - (5 * b + 1 + s1 + k)) - min 10 (49 - (5 * b + 1 + s1 + k)))
                                (if 5 * b + 1 + s1 + k + min 11 (49 - (5 * b + 1 + s1 + k)) ≤ 49
                                 then siteBoundN qTot (5 * b + 1 + s1 + k + min 11 (49 - (5 * b + 1 + s1 + k))) else 0)
                                (min 2 (uBase + (qAv - hot - rest))) (binF11N (uBase + (qAv - hot - rest) - 2))
                                (min 10 (49 - (5 * b + 1 + s1 + k))) 1 0 hot rest (if b ≥ 2 then nOn else 0)))
                  else best).getD u DyN.zero).toRat by
            apply hbest
            by_cases hleft0 : left = 0
            · subst hleft0; rw [if_pos rfl]
              obtain ⟨psHot, psR2, psR3, psFar, hHot, hR2, hR3, hFar, hlast⟩ := spec.last_layer n k hot rest maxRuns hn0
              refine le_trans (hlast u hu) ?_
              refine pb2D_cohort3_4g_tail_sound ?_ ?_ hHot hR2 hR3 hFar hu
              · intro uh _ ur _ v hv; dsimp only
                by_cases hge : uh + ur ≥ _
                · rw [if_pos hge]; by_cases hv' : v ≤ doneCountN s1 k _ ur <;> simp [hv']
                · rw [if_neg hge]; norm_num
              · intro uh _ ur _ v hv; dsimp only
                by_cases hge : uh + ur ≥ _
                · rw [if_pos hge, if_pos hge]; exact shiftTailN_unit_ge _ v hv
                · rw [if_neg hge, if_neg hge, tailZeroN_getD_zero]
            · rw [if_neg (by simp [hleft0])]
              by_cases hn2 : n ≠ 2
              · rw [if_pos (by simp [hn2])]
                obtain ⟨psHot, psR2, psR3, psFar, hHot, hR2, hR3, hFar, hstep⟩ := spec.step_ne2 left n k hot rest maxRuns hleft0 hn0 hn2
                refine le_trans (hstep u hu) ?_
                refine pb2D_cohort3_4g_tail_sound ?_ ?_ hHot hR2 hR3 hFar hu
                · intro uh _ ur _ v hv
                  simpa only [decide_eq_true_eq] using
                    child_tail_le_one (shiftCountN s1 k uh ur) (doneCountN s1 k _ ur)
                      (decide (uh + ur ≥ _)) (decide (k + 1 ≥ reqD))
                      (fun w hw => spec.le_one left _ (k + 1) (hot - uh) (rest - ur) _ w hw) hv
                · intro uh _ ur _ v hv
                  simpa only [decide_eq_true_eq] using
                    child_tail_le_dyN (shiftCountN s1 k uh ur) (doneCountN s1 k _ ur)
                      (decide (uh + ur ≥ _)) (decide (k + 1 ≥ reqD))
                      (fun w hw => ih _ (k + 1) (hot - uh) (rest - ur) _ w hw) hv
              · push_neg at hn2; subst hn2
                rw [if_neg (by decide)]
                refine le_trans ?_ (tailMaxN_getD' _ _ hu)
                rcases spec.step_n2 left k hot rest maxRuns hleft0 with
                  ⟨hmr2, psHot, psR2, psR3, psFar, hHot, hR2, hR3, hFar, hstep2⟩ |
                  ⟨psH, psR, hlenH, hdomH, hlenR, hdomR, hvmax⟩
                · refine le_trans ?_ (le_max_left _ _)
                  rw [if_neg (by omega)]
                  refine le_trans (hstep2 u hu) ?_
                  refine pb2D_cohort3_4g_tail_sound ?_ ?_ hHot hR2 hR3 hFar hu
                  · intro uh _ ur _ v hv
                    simpa only [decide_eq_true_eq] using
                      child_tail_le_one (shiftCountN s1 k uh ur) (doneCountN s1 k 4 ur)
                        (decide (uh + ur ≥ 4)) (decide (k + 1 ≥ reqD))
                        (fun w hw => spec.le_one left _ (k + 1) (hot - uh) (rest - ur) _ w hw) hv
                  · intro uh _ ur _ v hv
                    simpa only [decide_eq_true_eq] using
                      child_tail_le_dyN (shiftCountN s1 k uh ur) (doneCountN s1 k 4 ur)
                        (decide (uh + ur ≥ 4)) (decide (k + 1 ≥ reqD))
                        (fun w hw => ih _ (k + 1) (hot - uh) (rest - ur) _ w hw) hv
                · refine le_trans ?_ (le_max_right _ _)
                  refine le_trans (hvmax u hu) ?_
                  refine nested_vmaxFoldTailN_sound _ _ _ _ _ ?_ ?_ hlenH hdomH hlenR hdomR (0, 0, 0) hu
                  · intro ⟨a, uh, ur⟩ v hv
                    simpa only [decide_eq_true_eq] using
                      child_tail_le_one (shiftCountN s1 k uh ur) (doneCountN s1 k 4 ur)
                        (decide (uh + ur ≥ 4) || decide (a + (uh + ur) ≥ 4)) (decide (k + 1 ≥ reqD))
                        (fun w hw => spec.le_one left _ (k + 1) (hot - uh) (rest - ur) _ w hw) hv
                  · intro ⟨a, uh, ur⟩ v hv
                    simpa only [decide_eq_true_eq] using
                      child_tail_le_dyN (shiftCountN s1 k uh ur) (doneCountN s1 k 4 ur)
                        (decide (uh + ur ≥ 4) || decide (a + (uh + ur) ≥ 4)) (decide (k + 1 ≥ reqD))
                        (fun w hw => ih _ (k + 1) (hot - uh) (rest - ur) _ w hw) hv
          intro best hle
          by_cases hmin : (decide (3 ≤ k) && decide (k ≤ 9)) = true
          · rw [if_pos hmin, tailMinN_getD' _ _ hu]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmin
            exact le_min hle (spec.run_fr_bd left n k hot rest maxRuns u hu hn0 (Or.inr hmin))
          · rw [if_neg hmin]; exact hle

#print axioms sumProbRangeN_sound
#print axioms sumGoldWtN_sound
#print axioms runFrAllN_sound
#print axioms goFreshTailN_sound
#print axioms goGoldTailN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldDepthSound
