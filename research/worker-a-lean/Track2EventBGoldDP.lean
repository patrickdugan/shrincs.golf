import Track2EventBGoldCheck

/-!
# Track2EventBGoldDP: Pure-`Nat` `DyN` 2D Monotone Envelope, Two-Group Poisson-Binomial, and 1D `TailU` Operations

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` / `CodeWCovFrontier` imports).
Provides the core recursive building blocks shared by BOTH Water (`go_water`) and MeanTable (`GOLD v7.3`):
1. `tailUnitN`, `tailZeroN`, `tailShiftN`, `tailMaxN`, `tailMinN`, `tailClamp1N` + exact `toRat` bounds.
2. `tailMonotonizeN_ge` & `tailMonotonizeN_antitone`: exact soundness of backward monotonization
   closing the chain with `Track2EventBGoldCheck.tailBinsToPmfN_sound`.
3. `monoEnv2D`: exact 2D cumulative-max envelope `max(gD uh ur, monoEnv2D (uh-1) ur, monoEnv2D uh (ur-1))`,
   proved pointwise `≥ gD` and monotone in BOTH `uh` and `ur` with ZERO monotonicity hypothesis on `gD`!
4. `eval2DMonoDyN` & `pb2D_monoEnv_sound`: exact upward `DyN` two-group (`hot` + `rest`) Poisson-Binomial
   expectation bound dominating `pbExpect` for ALL `0 ≤ p_true ≤ min 1 p_up` (including `p_up = 1`!).
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldDP

open Track2NatDyadic
open Track2EventBDP
open Track2CoolTrans
open Track2WExDef
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Pure-`Nat` 1D `TailU` Operations (`List DyN` of length `maxU + 1`) -/

def tailUnitN (maxU : ℕ) : List DyN :=
  DyN.one :: List.replicate maxU DyN.zero

def tailZeroN (maxU : ℕ) : List DyN :=
  List.replicate (maxU + 1) DyN.zero

def tailShiftN (maxU sh : ℕ) (t : List DyN) : List DyN :=
  List.ofFn fun u : Fin (maxU + 1) =>
    if u.val ≤ sh then t.getD 0 DyN.zero else t.getD (u.val - sh) DyN.zero

def tailMaxN (maxU : ℕ) (a b : List DyN) : List DyN :=
  List.ofFn fun u : Fin (maxU + 1) => DyN.maxUp (a.getD u.val DyN.zero) (b.getD u.val DyN.zero)

def tailMinN (maxU : ℕ) (a b : List DyN) : List DyN :=
  List.ofFn fun u : Fin (maxU + 1) => minDyN (a.getD u.val DyN.zero) (b.getD u.val DyN.zero)

def tailClamp1N (maxU : ℕ) (t : List DyN) : List DyN :=
  List.ofFn fun u : Fin (maxU + 1) => clamp1DyN (t.getD u.val DyN.zero)

private theorem getD_ofFn_dy {n i : ℕ} (f : Fin n → DyN) (hi : i < n) :
    (List.ofFn f).getD i DyN.zero = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem tailShiftN_getD {maxU sh u : ℕ} (t : List DyN) (hu : u ≤ maxU) :
    (tailShiftN maxU sh t).getD u DyN.zero =
      if u ≤ sh then t.getD 0 DyN.zero else t.getD (u - sh) DyN.zero := by
  unfold tailShiftN
  rw [getD_ofFn_dy _ (Nat.lt_succ_of_le hu)]

theorem tailMaxN_toRat_ge_left {maxU u : ℕ} (a b : List DyN) (hu : u ≤ maxU) :
    (a.getD u DyN.zero).toRat ≤ ((tailMaxN maxU a b).getD u DyN.zero).toRat := by
  unfold tailMaxN
  rw [getD_ofFn_dy _ (Nat.lt_succ_of_le hu)]
  exact le_trans (le_max_left _ _) (DyN.toRat_maxUp _ _)

theorem tailMaxN_toRat_ge_right {maxU u : ℕ} (a b : List DyN) (hu : u ≤ maxU) :
    (b.getD u DyN.zero).toRat ≤ ((tailMaxN maxU a b).getD u DyN.zero).toRat := by
  unfold tailMaxN
  rw [getD_ofFn_dy _ (Nat.lt_succ_of_le hu)]
  exact le_trans (le_max_right _ _) (DyN.toRat_maxUp _ _)

theorem tailMinN_toRat {maxU u : ℕ} (a b : List DyN) (hu : u ≤ maxU) :
    ((tailMinN maxU a b).getD u DyN.zero).toRat =
      min (a.getD u DyN.zero).toRat (b.getD u DyN.zero).toRat := by
  unfold tailMinN
  rw [getD_ofFn_dy _ (Nat.lt_succ_of_le hu), toRat_minDyN]

theorem tailClamp1N_toRat {maxU u : ℕ} (t : List DyN) (hu : u ≤ maxU) :
    ((tailClamp1N maxU t).getD u DyN.zero).toRat = min (t.getD u DyN.zero).toRat 1 := by
  unfold tailClamp1N
  rw [getD_ofFn_dy _ (Nat.lt_succ_of_le hu), toRat_clamp1DyN]

/-! ### 2. Backward Monotonization Soundness (`tailMonotonizeN`) -/

theorem tailMonotonizeN_length : ∀ (t : List DyN), (tailMonotonizeN t).length = t.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
    simp only [tailMonotonizeN, List.length_cons]
    exact congrArg (· + 1) (tailMonotonizeN_length (y :: ys))

theorem tailMonotonizeN_ge : ∀ (t : List DyN) (i : ℕ),
    (t.getD i DyN.zero).toRat ≤ ((tailMonotonizeN t).getD i DyN.zero).toRat
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | x :: y :: ys, 0 => by
    simp only [tailMonotonizeN, List.getD_cons_zero]
    exact le_trans (le_max_left _ _) (DyN.toRat_maxUp _ _)
  | x :: y :: ys, i + 1 => by
    simp only [tailMonotonizeN, List.getD_cons_succ]
    exact tailMonotonizeN_ge (y :: ys) i

private theorem tailMonotonizeN_head_ge_succ : ∀ (t : List DyN),
    ((tailMonotonizeN t).getD 1 DyN.zero).toRat ≤ ((tailMonotonizeN t).getD 0 DyN.zero).toRat
  | [] => le_rfl
  | [_] => by simp [tailMonotonizeN, DyN.toRat_zero, DyN.toRat_nonneg]
  | x :: y :: ys => by
    simp only [tailMonotonizeN, List.getD_cons_zero, List.getD_cons_succ]
    have hne : tailMonotonizeN (y :: ys) ≠ [] := by
      intro h; have hlen := tailMonotonizeN_length (y :: ys); rw [h] at hlen; simp at hlen
    cases h : tailMonotonizeN (y :: ys) with
    | nil => exact absurd h hne
    | cons z zs =>
      simp only [List.headD_cons, List.getD_cons_zero]
      exact le_trans (le_max_right _ _) (DyN.toRat_maxUp _ _)

theorem tailMonotonizeN_antitone_step : ∀ (t : List DyN) (i : ℕ),
    ((tailMonotonizeN t).getD (i + 1) DyN.zero).toRat ≤ ((tailMonotonizeN t).getD i DyN.zero).toRat
  | [], _ => le_rfl
  | [_], 0 => by simp [tailMonotonizeN, DyN.toRat_zero, DyN.toRat_nonneg]
  | [_], _ + 1 => by simp [tailMonotonizeN]
  | x :: y :: ys, 0 => tailMonotonizeN_head_ge_succ (x :: y :: ys)
  | x :: y :: ys, i + 1 => by
    simp only [tailMonotonizeN, List.getD_cons_succ]
    exact tailMonotonizeN_antitone_step (y :: ys) i

/-! ### 3. Exact 2D Monotone Envelope (`monoEnv2D`) & Two-Group `poissonBinomUpN` Soundness -/

/-- Exact (zero-rounding) `max` on `DyN` via `DyN.leBool`. -/
@[inline] def maxDyN (a b : DyN) : DyN :=
  if DyN.leBool a b then b else a

theorem toRat_maxDyN (a b : DyN) : (maxDyN a b).toRat = max a.toRat b.toRat := by
  unfold maxDyN
  split_ifs with h
  · exact (max_eq_right ((DyN.leBool_iff a b).mp h)).symm
  · have hlt : b.toRat < a.toRat := lt_of_not_ge (fun hle => h ((DyN.leBool_iff a b).mpr hle))
    exact (max_eq_left hlt.le).symm

/-- Exact 1D cumulative-max envelope (`max_{i ≤ n} f i`), purely structural (zero rounding!). -/
def monoEnv1D (f : ℕ → DyN) : ℕ → DyN
  | 0 => f 0
  | n + 1 => maxDyN (f (n + 1)) (monoEnv1D f n)

theorem monoEnv1D_ge (f : ℕ → DyN) : ∀ n, (f n).toRat ≤ (monoEnv1D f n).toRat
  | 0 => le_rfl
  | n + 1 => by simp only [monoEnv1D, toRat_maxDyN]; exact le_max_left _ _

theorem monoEnv1D_step (f : ℕ → DyN) (n : ℕ) :
    (monoEnv1D f n).toRat ≤ (monoEnv1D f (n + 1)).toRat := by
  simp only [monoEnv1D, toRat_maxDyN]; exact le_max_right _ _

theorem monoEnv1D_mono (f : ℕ → DyN) : Monotone (fun n => (monoEnv1D f n).toRat) :=
  monotone_nat_of_le_succ (monoEnv1D_step f)

theorem monoEnv1D_mono_fn {f g : ℕ → DyN} (h : ∀ i, (f i).toRat ≤ (g i).toRat) :
    ∀ n, (monoEnv1D f n).toRat ≤ (monoEnv1D g n).toRat
  | 0 => h 0
  | n + 1 => by
    simp only [monoEnv1D, toRat_maxDyN]
    exact max_le_max (h (n + 1)) (monoEnv1D_mono_fn h n)

/-- Exact 2D cumulative-max envelope `max_{i ≤ uh} max_{j ≤ ur} gD i j`, purely structural! -/
def monoEnv2D (gD : ℕ → ℕ → DyN) (uh ur : ℕ) : DyN :=
  monoEnv1D (fun i => monoEnv1D (fun j => gD i j) ur) uh

theorem monoEnv2D_ge (gD : ℕ → ℕ → DyN) (uh ur : ℕ) :
    (gD uh ur).toRat ≤ (monoEnv2D gD uh ur).toRat :=
  le_trans (monoEnv1D_ge (fun j => gD uh j) ur)
    (monoEnv1D_ge (fun i => monoEnv1D (fun j => gD i j) ur) uh)

theorem monoEnv2D_mono_h (gD : ℕ → ℕ → DyN) (ur : ℕ) :
    Monotone (fun uh => (monoEnv2D gD uh ur).toRat) :=
  monoEnv1D_mono (fun i => monoEnv1D (fun j => gD i j) ur)

theorem monoEnv2D_mono_r (gD : ℕ → ℕ → DyN) (uh : ℕ) :
    Monotone (fun ur => (monoEnv2D gD uh ur).toRat) := by
  intro a b hab
  exact monoEnv1D_mono_fn (fun i => monoEnv1D_mono (fun j => gD i j) hab) uh

/-- Upward `DyN` sum of `f 0, ..., f (n - 1)`. -/
def sumRangeDyN (f : ℕ → DyN) : ℕ → DyN
  | 0 => DyN.zero
  | n + 1 => DyN.addUp (sumRangeDyN f n) (f n)

theorem sumRangeDyN_sound (f : ℕ → DyN) :
    ∀ n, (∑ i ∈ Finset.range n, (f i).toRat) ≤ (sumRangeDyN f n).toRat
  | 0 => by simp [sumRangeDyN, DyN.toRat_zero]
  | n + 1 => by
    rw [Finset.sum_range_succ, sumRangeDyN]
    exact le_trans (add_le_add (sumRangeDyN_sound f n) le_rfl) (DyN.toRat_addUp _ _)

/-- Exact upward `DyN` two-group (`hot` + `rest`) expectation over `monoEnv2D gD`. -/
def eval2DMonoDyN (hot rest : ℕ) (psH psR : List DyN) (gD : ℕ → ℕ → DyN) : DyN :=
  let pmfH := poissonBinomUpN hot psH
  let pmfR := poissonBinomUpN rest psR
  sumRangeDyN (fun uh =>
    let ph := pmfH.getD uh DyN.zero
    if ph.m = 0 then DyN.zero
    else
      DyN.mulUp ph (sumRangeDyN (fun ur =>
        let pr := pmfR.getD ur DyN.zero
        if pr.m = 0 then DyN.zero else DyN.mulUp pr (monoEnv2D gD uh ur)) (rest + 1))) (hot + 1)

private theorem pbExpect_mono_fn {maxU : ℕ} {f g : ℕ → ℚ}
    (hfg : ∀ u ≤ maxU, f u ≤ g u) {ps : List ℚ} (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    ∀ base, pbExpect maxU f ps base ≤ pbExpect maxU g ps base := by
  induction ps with
  | nil =>
    intro base
    exact hfg (min maxU base) (Nat.min_le_left _ _)
  | cons p ps ih =>
    intro base
    have hp := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (List.mem_cons_of_mem p hq)
    simp only [pbExpect]
    have h1 := mul_le_mul_of_nonneg_left (ih hps' base) (by linarith : 0 ≤ 1 - p)
    have h2 := mul_le_mul_of_nonneg_left (ih hps' (base + 1)) hp.1
    linarith

/-- **Universal Two-Group (`hot` + `rest`) `poissonBinomUpN` Soundness Theorem (`pb2D_monoEnv_sound`)**:
    For ANY arbitrary `G : ℕ → ℕ → ℚ` (ZERO monotonicity required on `G`!) bounded pointwise by `gD`,
    and ANY independent Bernoulli probabilities `psHRat ≤ min 1 psHDyN`, `psRRat ≤ min 1 psRDyN`,
    the exact nested expectation `E_{uh, ur}[G(min hot uh, min rest ur)]` is bounded above by
    `(eval2DMonoDyN hot rest psHDyN psRDyN gD).toRat`! -/
theorem pb2D_monoEnv_sound {hot rest : ℕ}
    {G : ℕ → ℕ → ℚ} {gD : ℕ → ℕ → DyN}
    (hG : ∀ uh ≤ hot, ∀ ur ≤ rest, G uh ur ≤ (gD uh ur).toRat)
    {psHRat psRRat : List ℚ} {psHDyN psRDyN : List DyN}
    (hlenH : psHRat.length = psHDyN.length)
    (hbdH : ∀ i (h1 : i < psHRat.length) (h2 : i < psHDyN.length),
      0 ≤ psHRat[i] ∧ psHRat[i] ≤ psHDyN[i].toRat ∧ psHRat[i] ≤ 1)
    (hlenR : psRRat.length = psRDyN.length)
    (hbdR : ∀ i (h1 : i < psRRat.length) (h2 : i < psRDyN.length),
      0 ≤ psRRat[i] ∧ psRRat[i] ≤ psRDyN[i].toRat ∧ psRRat[i] ≤ 1) :
    pbExpect hot (fun uh => pbExpect rest (fun ur => G uh ur) psRRat 0) psHRat 0 ≤
      (eval2DMonoDyN hot rest psHDyN psRDyN gD).toRat := by
  have hH_ok : ∀ p ∈ psHRat, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h := hbdH i hi (by omega)
    exact ⟨h.1, h.2.2⟩
  have hR_ok : ∀ p ∈ psRRat, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h := hbdR i hi (by omega)
    exact ⟨h.1, h.2.2⟩
  let pmfH := poissonBinomUpN hot psHDyN
  let pmfR := poissonBinomUpN rest psRDyN
  let innerSum : ℕ → ℚ := fun uh =>
    ∑ ur ∈ Finset.range (rest + 1), (pmfR.getD ur DyN.zero).toRat * (monoEnv2D gD uh ur).toRat
  -- Step 1: Bound inner expectation for each `uh ≤ hot` via `monoEnv2D` + `poissonBinomUpN_sound`!
  have hstep1 :
      pbExpect hot (fun uh => pbExpect rest (fun ur => G uh ur) psRRat 0) psHRat 0 ≤
      pbExpect hot innerSum psHRat 0 := by
    refine pbExpect_mono_fn (fun uh huh => ?_) hH_ok 0
    have hinner1 :
        pbExpect rest (fun ur => G uh ur) psRRat 0 ≤
        pbExpect rest (fun ur => (monoEnv2D gD uh ur).toRat) psRRat 0 :=
      pbExpect_mono_fn (fun ur hur => le_trans (hG uh huh ur hur) (monoEnv2D_ge gD uh ur)) hR_ok 0
    have hinner2 :
        pbExpect rest (fun ur => (monoEnv2D gD uh ur).toRat) psRRat 0 ≤ innerSum uh :=
      poissonBinomUpN_sound (fun ur _ => DyN.toRat_nonneg _) (monoEnv2D_mono_r gD uh) hlenR hbdR
    exact le_trans hinner1 hinner2
  -- Step 2: `innerSum` is nonnegative and monotone in `uh`, so apply `poissonBinomUpN_sound` to `uh`!
  have hinner0 : ∀ uh ≤ hot, 0 ≤ innerSum uh := fun uh _ =>
    Finset.sum_nonneg fun ur _ => mul_nonneg (DyN.toRat_nonneg _) (DyN.toRat_nonneg _)
  have hinnerMono : Monotone innerSum := by
    intro a b hab
    refine Finset.sum_le_sum fun ur _ =>
      mul_le_mul_of_nonneg_left (monoEnv2D_mono_h gD ur hab) (DyN.toRat_nonneg _)
  have hstep2 :
      pbExpect hot innerSum psHRat 0 ≤
      ∑ uh ∈ Finset.range (hot + 1), (pmfH.getD uh DyN.zero).toRat * innerSum uh :=
    poissonBinomUpN_sound hinner0 hinnerMono hlenH hbdH
  -- Step 3: Bound the exact rational double sum by `eval2DMonoDyN`!
  have hstep3 :
      (∑ uh ∈ Finset.range (hot + 1), (pmfH.getD uh DyN.zero).toRat * innerSum uh) ≤
      (eval2DMonoDyN hot rest psHDyN psRDyN gD).toRat := by
    unfold eval2DMonoDyN
    refine le_trans ?_ (sumRangeDyN_sound _ (hot + 1))
    refine Finset.sum_le_sum fun uh _ => ?_
    dsimp only [pmfH, pmfR, innerSum]
    by_cases hzm : (poissonBinomUpN hot psHDyN |>.getD uh DyN.zero).m = 0
    · rw [if_pos hzm]
      have hz : ((poissonBinomUpN hot psHDyN).getD uh DyN.zero).toRat = 0 := by
        unfold DyN.toRat; rw [hzm]; simp
      rw [hz, zero_mul, DyN.toRat_zero]
    · rw [if_neg hzm]
      refine le_trans ?_ (DyN.toRat_mulUp _ _)
      refine mul_le_mul_of_nonneg_left ?_ (DyN.toRat_nonneg _)
      refine le_trans ?_ (sumRangeDyN_sound _ (rest + 1))
      refine Finset.sum_le_sum fun ur _ => ?_
      by_cases hrm : ((poissonBinomUpN rest psRDyN).getD ur DyN.zero).m = 0
      · rw [if_pos hrm]
        have hz : ((poissonBinomUpN rest psRDyN).getD ur DyN.zero).toRat = 0 := by
          unfold DyN.toRat; rw [hrm]; simp
        rw [hz, zero_mul, DyN.toRat_zero]
      · rw [if_neg hrm]
        exact DyN.toRat_mulUp _ _
  exact le_trans hstep1 (le_trans hstep2 hstep3)

#print axioms tailShiftN_getD
#print axioms tailMonotonizeN_ge
#print axioms tailMonotonizeN_antitone_step
#print axioms monoEnv2D_ge
#print axioms monoEnv2D_mono_h
#print axioms monoEnv2D_mono_r
#print axioms pb2D_monoEnv_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldDP
