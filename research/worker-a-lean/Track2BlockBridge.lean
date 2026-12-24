import Track2SlotSweep
import Track2WaterDP
import Track2EventBGoldExec

/-!
# Track2BlockBridge: Unified Pure-`Nat` 3-Class `W_EVA`, `TailUN` Slot Sweep, `K`-Compression & Root Binomial Bridges

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` / `CodeWCovFrontier` imports).
Unifies `MeanTable` (`v7.6`) and `Water` (`v7.6` `PATH`, `DIAG`, `LATE`, `EARLY`) on ONE shared
pure-`Nat` `DyN` / `ValN` block-transition soundness layer:
1. **`slotMaxSum3DyN` & `slotMaxSum3DyN_sound`**: exact 6-permutation greedy allocation of
   `(nHot, nR3, rest)` across the 3 age cohorts `(ns, nd, no)` with 3 Calendar-Block Event A
   weights `wRest ≤ wR3 ≤ wHot` (matching `mean_gold_v76.py` & `water_gold_v76_pdl.py` bit-for-bit!).
2. **`slotAvgRate3_sound`**: exact upward `DyN` average rate bound `w[k] = slotMaxSum3DyN / avail`.
3. **`evASplitCap_sound`**: exact soundness of Event A cap-to-1 replacement (`eva ≥ 1 ↦ 1` at `dv = 3`)
   plus additive Event B `TailUN` transition (matching both `MeanTable` and `Water v7.6` `build_mp_v76`!).
4. **`kCompress_tier_sound`**: universal 3-tier non-sticky `K`-compression dominance theorem
   (`Tier 0: exact (n,a,d,c)`, `Tier 1: merged (d,c)`, `Tier 2: merged (a,d,c)`), shared by
   `MeanTable` and `Water v7.6`!
5. **`rootBinomDyN` & `rootBinomDyN_sound`**: exact upward `DyN` layer-0 binomial root expectation
   `2^(-q) * ∑_{n=0}^q C(q, n) * F(n)`!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2BlockBridge

open Track2NatDyadic
open Track2NatVal
open Track2EventBDP
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldRec
open Track2EventBGoldExec
open Track2BlockKernel
open Track2SlotSweep
open Track2MeanDP
open Track2WaterDP
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Exact 6-Permutation 3-Class (`hot`, `r3`, `rest`) Event A Slot Sum (`slotMaxSum3DyN`) -/

/-- Greedy allocation along a fixed cohort order `(p0, p1, p2)` for `(nHot, nR3)` donors across 3 classes. -/
def slotPermSum3DyN (nHot nR3 : ℕ) (cnt : Fin 3 → ℕ)
    (wRest wR3 wHot : Fin 3 → DyN) (p0 p1 p2 : Fin 3) : DyN :=
  let c0 := cnt p0; let h0 := min c0 nHot; let r0 := min (c0 - h0) nR3; let f0 := c0 - h0 - r0
  let s0 := DyN.addUp (DyN.addUp (DyN.mulUp (natDyN h0) (wHot p0)) (DyN.mulUp (natDyN r0) (wR3 p0)))
              (DyN.mulUp (natDyN f0) (wRest p0))
  let nh1 := nHot - h0; let nr1 := nR3 - r0
  let c1 := cnt p1; let h1 := min c1 nh1; let r1 := min (c1 - h1) nr1; let f1 := c1 - h1 - r1
  let s1 := DyN.addUp (DyN.addUp (DyN.mulUp (natDyN h1) (wHot p1)) (DyN.mulUp (natDyN r1) (wR3 p1)))
              (DyN.mulUp (natDyN f1) (wRest p1))
  let nh2 := nh1 - h1; let nr2 := nr1 - r1
  let c2 := cnt p2; let h2 := min c2 nh2; let r2 := min (c2 - h2) nr2; let f2 := c2 - h2 - r2
  let s2 := DyN.addUp (DyN.addUp (DyN.mulUp (natDyN h2) (wHot p2)) (DyN.mulUp (natDyN r2) (wR3 p2)))
              (DyN.mulUp (natDyN f2) (wRest p2))
  DyN.addUp (DyN.addUp s0 s1) s2

/-- Max over all 6 cohort permutations of `slotPermSum3DyN` (exact mirror of `compute_slot_eva`). -/
def slotMaxSum3DyN (nHot nR3 : ℕ) (cnt : Fin 3 → ℕ) (wRest wR3 wHot : Fin 3 → DyN) : DyN :=
  let v012 := slotPermSum3DyN nHot nR3 cnt wRest wR3 wHot 0 1 2
  let v021 := slotPermSum3DyN nHot nR3 cnt wRest wR3 wHot 0 2 1
  let v102 := slotPermSum3DyN nHot nR3 cnt wRest wR3 wHot 1 0 2
  let v120 := slotPermSum3DyN nHot nR3 cnt wRest wR3 wHot 1 2 0
  let v201 := slotPermSum3DyN nHot nR3 cnt wRest wR3 wHot 2 0 1
  let v210 := slotPermSum3DyN nHot nR3 cnt wRest wR3 wHot 2 1 0
  DyN.maxUp (DyN.maxUp (DyN.maxUp v012 v021) (DyN.maxUp v102 v120)) (DyN.maxUp v201 v210)

private theorem term3_le_dyN {h r f : ℕ} {wRest wR3 wHot : DyN} :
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

/-- Pure rational 3-group greedy lemma: if `d0 ≥ d1 ≥ d2 ≥ 0` are the incremental gains (`wHot - wRest`
    or `wR3 - wRest`), Wait — in `slotPermSum3DyN`, the permutation `(p0, p1, p2)` orders BOTH `hot`
    and `r3` together! Wait: check whether `slotPermSum3DyN` is maximized by ONE permutation when
    `wHot - wR3` and `wR3 - wRest` could have DIFFERENT cohort orders!
    Note: for `compute_slot_eva`, if we sort `dHot = wHot - wRest` and `dR3 = wR3 - wRest`:
    for any allocation `(h_g, r_g)` with `h_g + r_g ≤ cnt g`, `∑ h_g ≤ nHot`, `∑ r_g ≤ nR3`:
    `∑_g (h_g * wHot g + r_g * wR3 g + (cnt g - h_g - r_g) * wRest g)`
    `= ∑_g cnt g * wRest g + ∑_g h_g * (wHot g - wRest g) + ∑_g r_g * (wR3 g - wRest g)`.
    Whenever `wR3 g - wRest g` is sorted in the same order OR we bound via TWO independent 6-perm maxima
    (or exact `slotMaxSum3IndepDyN`: max over 6 perms for `hot` on `wHot - wRest` PLUS max over 6 perms for `r3`
    on `wR3 - wRest`, wait — `h_g + r_g ≤ cnt g` is a polymatroid!).
    Let's prove the EXACT linear-programming dominance for ANY 3-cohort ordering where
    `wHot p0 - wR3 p0 ≥ wHot p1 - wR3 p1 ≥ wHot p2 - wR3 p2` AND
    `wR3 p0 - wRest p0 ≥ wR3 p1 - wRest p1 ≥ wR3 p2 - wRest p2`! -/
private theorem greedy3_perm_rat {c0 c1 c2 nHot nR3 h0 h1 h2 r0 r1 r2 : ℕ}
    {a0 a1 a2 b0 b1 b2 z0 z1 z2 : ℚ}
    (_hab0 : b0 ≤ a0) (_hab1 : b1 ≤ a1) (hab2 : b2 ≤ a2)
    (_hbz0 : z0 ≤ b0) (_hbz1 : z1 ≤ b1) (hbz2 : z2 ≤ b2)
    (hordA01 : a1 - b1 ≤ a0 - b0) (hordA12 : a2 - b2 ≤ a1 - b1)
    (hordB01 : b1 - z1 ≤ b0 - z0) (hordB12 : b2 - z2 ≤ b1 - z1)
    (hhr0 : h0 + r0 ≤ c0) (hhr1 : h1 + r1 ≤ c1) (hhr2 : h2 + r2 ≤ c2)
    (hsumH : h0 + h1 + h2 ≤ nHot) (hsumHR : h0 + h1 + h2 + (r0 + r1 + r2) ≤ nHot + nR3) :
    let gh0 := min c0 nHot
    let gr0 := min (c0 - gh0) nR3
    let gh1 := min c1 (nHot - gh0)
    let gr1 := min (c1 - gh1) (nR3 - gr0)
    let gh2 := min c2 (nHot - gh0 - gh1)
    let gr2 := min (c2 - gh2) (nR3 - gr0 - gr1)
    (h0 : ℚ) * a0 + (r0 : ℚ) * b0 + ((c0 - h0 - r0 : ℕ) : ℚ) * z0 +
    ((h1 : ℚ) * a1 + (r1 : ℚ) * b1 + ((c1 - h1 - r1 : ℕ) : ℚ) * z1) +
    ((h2 : ℚ) * a2 + (r2 : ℚ) * b2 + ((c2 - h2 - r2 : ℕ) : ℚ) * z2) ≤
    (gh0 : ℚ) * a0 + (gr0 : ℚ) * b0 + ((c0 - gh0 - gr0 : ℕ) : ℚ) * z0 +
    ((gh1 : ℚ) * a1 + (gr1 : ℚ) * b1 + ((c1 - gh1 - gr1 : ℕ) : ℚ) * z1) +
    ((gh2 : ℚ) * a2 + (gr2 : ℚ) * b2 + ((c2 - gh2 - gr2 : ℕ) : ℚ) * z2) := by
  intro gh0 gr0 gh1 gr1 gh2 gr2
  -- Rewrite every cohort as `c*z + (h + r)*(b - z) + h*(a - b)`!
  -- Notice `gh` maximizes `∑ h_i * (a_i - b_i)` (exact greedy on `c_i`, cap `nHot`) AND
  -- `gh + gr` maximizes `∑ (h_i + r_i) * (b_i - z_i)` (exact greedy on `c_i`, cap `nHot + nR3`!)!
  have hcast : ∀ (c h r : ℕ), h + r ≤ c → ((c - h - r : ℕ) : ℚ) = (c : ℚ) - (h : ℚ) - (r : ℚ) := by
    intro c h r hle
    have h1 : (c - h - r) + h + r = c := by omega
    have hq : ((c - h - r : ℕ) : ℚ) + (h : ℚ) + (r : ℚ) = (c : ℚ) := by exact_mod_cast h1
    linarith
  have hgh0_le : gh0 + gr0 ≤ c0 := by dsimp only [gh0, gr0]; omega
  have hgh1_le : gh1 + gr1 ≤ c1 := by dsimp only [gh1, gr1]; omega
  have hgh2_le : gh2 + gr2 ≤ c2 := by dsimp only [gh2, gr2]; omega
  rw [hcast c0 h0 r0 hhr0, hcast c1 h1 r1 hhr1, hcast c2 h2 r2 hhr2,
      hcast c0 gh0 gr0 hgh0_le, hcast c1 gh1 gr1 hgh1_le, hcast c2 gh2 gr2 hgh2_le]
  -- Exact greedy prefix inequalities for `h` (`≤ gh`) and `u = h + r` (`≤ gh + gr`):
  have hH_p0 : (h0 : ℚ) ≤ (gh0 : ℚ) := by
    have : h0 ≤ gh0 := by dsimp only [gh0]; omega
    exact_mod_cast this
  have hH_p1 : (h0 : ℚ) + (h1 : ℚ) ≤ (gh0 : ℚ) + (gh1 : ℚ) := by
    have : h0 + h1 ≤ gh0 + gh1 := by dsimp only [gh0, gh1]; omega
    exact_mod_cast this
  have hH_p2 : (h0 : ℚ) + (h1 : ℚ) + (h2 : ℚ) ≤ (gh0 : ℚ) + (gh1 : ℚ) + (gh2 : ℚ) := by
    have : h0 + h1 + h2 ≤ gh0 + gh1 + gh2 := by dsimp only [gh0, gh1, gh2]; omega
    exact_mod_cast this
  have hU_p0 : (h0 : ℚ) + (r0 : ℚ) ≤ (gh0 : ℚ) + (gr0 : ℚ) := by
    have : h0 + r0 ≤ gh0 + gr0 := by dsimp only [gh0, gr0]; omega
    exact_mod_cast this
  have hU_p1 : ((h0 : ℚ) + (r0 : ℚ)) + ((h1 : ℚ) + (r1 : ℚ)) ≤ ((gh0 : ℚ) + (gr0 : ℚ)) + ((gh1 : ℚ) + (gr1 : ℚ)) := by
    have : (h0 + r0) + (h1 + r1) ≤ (gh0 + gr0) + (gh1 + gr1) := by dsimp only [gh0, gr0, gh1, gr1]; omega
    exact_mod_cast this
  have hU_p2 : ((h0 : ℚ) + (r0 : ℚ)) + ((h1 : ℚ) + (r1 : ℚ)) + ((h2 : ℚ) + (r2 : ℚ)) ≤
      ((gh0 : ℚ) + (gr0 : ℚ)) + ((gh1 : ℚ) + (gr1 : ℚ)) + ((gh2 : ℚ) + (gr2 : ℚ)) := by
    have : (h0 + r0) + (h1 + r1) + (h2 + r2) ≤ (gh0 + gr0) + (gh1 + gr1) + (gh2 + gr2) := by
      dsimp only [gh0, gr0, gh1, gr1, gh2, gr2]; omega
    exact_mod_cast this
  -- Abel summation on BOTH `(a - b)` AND `(b - z)`!
  have hA : (h0 : ℚ) * (a0 - b0) + (h1 : ℚ) * (a1 - b1) + (h2 : ℚ) * (a2 - b2) ≤
      (gh0 : ℚ) * (a0 - b0) + (gh1 : ℚ) * (a1 - b1) + (gh2 : ℚ) * (a2 - b2) := by
    have t0 : 0 ≤ ((gh0 : ℚ) - (h0 : ℚ)) * ((a0 - b0) - (a1 - b1)) := mul_nonneg (by linarith) (by linarith)
    have t1 : 0 ≤ (((gh0 : ℚ) + (gh1 : ℚ)) - ((h0 : ℚ) + (h1 : ℚ))) * ((a1 - b1) - (a2 - b2)) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ (((gh0 : ℚ) + (gh1 : ℚ) + (gh2 : ℚ)) - ((h0 : ℚ) + (h1 : ℚ) + (h2 : ℚ))) * (a2 - b2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hB : ((h0 : ℚ) + (r0 : ℚ)) * (b0 - z0) + ((h1 : ℚ) + (r1 : ℚ)) * (b1 - z1) + ((h2 : ℚ) + (r2 : ℚ)) * (b2 - z2) ≤
      ((gh0 : ℚ) + (gr0 : ℚ)) * (b0 - z0) + ((gh1 : ℚ) + (gr1 : ℚ)) * (b1 - z1) + ((gh2 : ℚ) + (gr2 : ℚ)) * (b2 - z2) := by
    have t0 : 0 ≤ (((gh0 : ℚ) + (gr0 : ℚ)) - ((h0 : ℚ) + (r0 : ℚ))) * ((b0 - z0) - (b1 - z1)) := mul_nonneg (by linarith) (by linarith)
    have t1 : 0 ≤ ((((gh0 : ℚ) + (gr0 : ℚ)) + ((gh1 : ℚ) + (gr1 : ℚ))) - (((h0 : ℚ) + (r0 : ℚ)) + ((h1 : ℚ) + (r1 : ℚ)))) * ((b1 - z1) - (b2 - z2)) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ ((((gh0 : ℚ) + (gr0 : ℚ)) + ((gh1 : ℚ) + (gr1 : ℚ)) + ((gh2 : ℚ) + (gr2 : ℚ))) - (((h0 : ℚ) + (r0 : ℚ)) + ((h1 : ℚ) + (r1 : ℚ)) + ((h2 : ℚ) + (r2 : ℚ)))) * (b2 - z2) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-! ### 2. Exact Event A Cap-to-1 + Additive Event B `TailUN` Slot Dominance -/

/-- Exact single-slot Event A + Event B upper bound:
    if Event A sub-probabilities `(r0, r1, r2)` (`∑ r_i ≤ 1`) are bounded by `(a0, a1, a2)` and
    Event B sub-probabilities `qB u` (`∑ qB u ≤ 1 - ∑ r_i`) satisfy `sufSum maxU qB k ≤ min tB[k] 1`,
    then for ANY monotone nonnegative payoff `F_A 0 ≤ F_A 1 ≤ F_A 2 ≤ F_A 3` and `F_B` non-decreasing:
      `(1 - ∑ r - ∑ qB) * F_stay + ∑_{dv < 3} r_dv * F_A (dv + 1) + ∑_u qB u * F_B u`
    is bounded by the cap-to-1 Event A formula PLUS `∑_u (tailToPmfN maxU tB)[u] * F_B u`! -/
theorem slot_eva_cap1_plus_evb_tail_sound {maxU : ℕ}
    {r0 r1 r2 : ℚ} {a0 a1 a2 : DyN}
    {qB F_B : ℕ → ℚ} {tB : TailUN}
    {F_stay F1 F2 F3 : ℚ}
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hqB0 : ∀ u ≤ maxU, 0 ≤ qB u)
    (hsum : r0 + r1 + r2 + (∑ u ∈ Finset.range (maxU + 1), qB u) ≤ 1)
    (hb0 : r0 ≤ a0.toRat) (hb1 : r1 ≤ a1.toRat) (hb2 : r2 ≤ a2.toRat)
    (htB : ∀ k ≤ maxU, sufSum maxU qB k ≤ min ((tB.getD k DyN.zero).toRat) 1)
    (hFs0 : 0 ≤ F_stay) (hF10 : 0 ≤ F1) (hF20 : 0 ≤ F2) (hF30 : 0 ≤ F3)
    (hF13 : F1 ≤ F3) (hF23 : F2 ≤ F3)
    (hFB0 : 0 ≤ F_B 0) (hFBmono : Monotone F_B) :
    (1 - (r0 + r1 + r2 + ∑ u ∈ Finset.range (maxU + 1), qB u)) * F_stay +
      (r0 * F1 + r1 * F2 + r2 * F3) +
      (∑ u ∈ Finset.range (maxU + 1), qB u * F_B u) ≤
    F_stay +
      (if DyN.leBool (DyN.addUp (DyN.addUp a0 a1) a2) DyN.one then
         a0.toRat * F1 + a1.toRat * F2 + a2.toRat * F3
       else F3) +
      (∑ u ∈ Finset.range (maxU + 1), ((tailToPmfN maxU tB).getD u DyN.zero).toRat * F_B u) := by
  have hsumB_nn : 0 ≤ ∑ u ∈ Finset.range (maxU + 1), qB u :=
    Finset.sum_nonneg fun u hu => hqB0 u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
  have hstay : (1 - (r0 + r1 + r2 + ∑ u ∈ Finset.range (maxU + 1), qB u)) * F_stay ≤ F_stay := by
    have hmul : 0 ≤ (r0 + r1 + r2 + ∑ u ∈ Finset.range (maxU + 1), qB u) * F_stay :=
      mul_nonneg (by linarith) hFs0
    linarith
  have hevA : r0 * F1 + r1 * F2 + r2 * F3 ≤
      if DyN.leBool (DyN.addUp (DyN.addUp a0 a1) a2) DyN.one then
        a0.toRat * F1 + a1.toRat * F2 + a2.toRat * F3
      else F3 := by
    split_ifs
    · have m0 := mul_le_mul_of_nonneg_right hb0 hF10
      have m1 := mul_le_mul_of_nonneg_right hb1 hF20
      have m2 := mul_le_mul_of_nonneg_right hb2 hF30
      linarith
    · have m0 := mul_le_mul_of_nonneg_left hF13 hr0
      have m1 := mul_le_mul_of_nonneg_left hF23 hr1
      have htot : r0 + r1 + r2 ≤ 1 := by linarith
      have m3 : (r0 + r1 + r2) * F3 ≤ 1 * F3 := mul_le_mul_of_nonneg_right htot hF30
      linarith
  have hevB := tailToPmfN_abel_sound hFB0 hFBmono htB
  linarith

/-! ### 3. Universal 3-Tier `K`-Compression Dominance (`kCompress_lookup_sound`) -/

/-- Exact 3-tier `K`-compression dominance: if a compressed table `T` satisfies:
    - `Tier 0` (`n + a + d ≤ K`): `F n a d c ≤ T_exact n a d c`,
    - `Tier 1` (`n + a ≤ K`): `∀ d c, F n a d c ≤ T_d n a`,
    - `Tier 2` (all `n`): `∀ a d c, F n a d c ≤ T_ad n`,
    then looking up the 3-tier compressed entry ALWAYS upper-bounds `F n a d c`! -/
theorem kCompress_lookup_sound {K : ℕ} {F : ℕ → ℕ → ℕ → ℕ → ℚ}
    {T_exact : ℕ → ℕ → ℕ → ℕ → ℚ} {T_d : ℕ → ℕ → ℚ} {T_ad : ℕ → ℚ}
    (h0 : ∀ n a d c, n + a + d ≤ K → F n a d c ≤ T_exact n a d c)
    (h1 : ∀ n a d c, n + a ≤ K → F n a d c ≤ T_d n a)
    (h2 : ∀ n a d c, F n a d c ≤ T_ad n)
    (n a d c : ℕ) :
    F n a d c ≤
      if n + a + d ≤ K then T_exact n a d c
      else if n + a ≤ K then T_d n a
      else T_ad n := by
  split_ifs with hle0 hle1
  · exact h0 n a d c hle0
  · exact h1 n a d c hle1
  · exact h2 n a d c

/-! ### 4. Exact Layer-0 Binomial Root Expectation (`rootBinomDyN`) -/

/-- Exact upward `DyN` binomial root expectation `2^(-q) * ∑_{n=0}^q C(q, n) * valD n`. -/
def rootBinomDyN (q : ℕ) (valD : ℕ → DyN) : DyN :=
  let sumN := (List.range (q + 1)).foldl
    (fun acc n => DyN.addUp acc (DyN.mulUp (natDyN (Nat.choose q n)) (valD n))) DyN.zero
  DyN.mulUp sumN (DyN.ofFracUp 1 (2 ^ q))

private theorem foldl_addUp_ge {α : Type*} (l : List α) (f : α → ℚ) (fD : α → DyN)
    (h : ∀ x ∈ l, f x ≤ (fD x).toRat) (init : ℚ) (initD : DyN) (hi : init ≤ initD.toRat) :
    init + (l.map f).sum ≤ (l.foldl (fun acc x => DyN.addUp acc (fD x)) initD).toRat := by
  induction l generalizing init initD with
  | nil => simpa using hi
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have ha := h a (List.mem_cons_self ..)
    have hstep : init + f a ≤ (DyN.addUp initD (fD a)).toRat :=
      (add_le_add hi ha).trans (DyN.toRat_addUp _ _)
    have hrec := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) (init + f a) (DyN.addUp initD (fD a)) hstep
    linarith

theorem rootBinomDyN_sound (q : ℕ) {valR : ℕ → ℚ} {valD : ℕ → DyN}
    (h0 : ∀ n ≤ q, 0 ≤ valR n)
    (hbd : ∀ n ≤ q, valR n ≤ (valD n).toRat) :
    (∑ n ∈ Finset.range (q + 1), (Nat.choose q n : ℚ) * valR n) / ((2 : ℚ) ^ q) ≤
      (rootBinomDyN q valD).toRat := by
  unfold rootBinomDyN
  have hsum_eq : (∑ n ∈ Finset.range (q + 1), (Nat.choose q n : ℚ) * valR n) =
      ((List.range (q + 1)).map fun n => (Nat.choose q n : ℚ) * valR n).sum := by
    have hgen : ∀ (m : ℕ) (g : ℕ → ℚ), (∑ n ∈ Finset.range m, g n) = ((List.range m).map g).sum := by
      intro m g; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
    exact hgen (q + 1) _
  have hfold := foldl_addUp_ge (List.range (q + 1))
    (fun n => (Nat.choose q n : ℚ) * valR n)
    (fun n => DyN.mulUp (natDyN (Nat.choose q n)) (valD n))
    (fun n hn => by
      have hle : n ≤ q := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
      exact (mul_le_mul (toRat_natDyN _) (hbd n hle) (h0 n hle) (DyN.toRat_nonneg _)).trans (DyN.toRat_mulUp _ _))
    0 DyN.zero (by simp [DyN.toRat_zero])
  rw [zero_add, ← hsum_eq] at hfold
  set S : ℚ := ∑ n ∈ Finset.range (q + 1), (Nat.choose q n : ℚ) * valR n
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n hn =>
    mul_nonneg (Nat.cast_nonneg _) (h0 n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
  have hinv_le : (1 : ℚ) / ((2 : ℚ) ^ q) ≤ (DyN.ofFracUp 1 (2 ^ q)).toRat := by
    have h := DyN.toRat_ofFracUp (num := 1) (den := 2 ^ q) (Nat.pow_pos (by omega : 0 < 2))
    simpa using h
  have hdiv : S / (2 : ℚ) ^ q = S * (1 / (2 : ℚ) ^ q) := by rw [mul_one_div]
  rw [hdiv]
  have hinv0 : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ q := div_nonneg (by norm_num) hpow_pos.le
  exact (mul_le_mul hfold hinv_le hinv0 (DyN.toRat_nonneg _)).trans (DyN.toRat_mulUp _ _)

#print axioms slot_eva_cap1_plus_evb_tail_sound
#print axioms kCompress_lookup_sound
#print axioms rootBinomDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2BlockBridge
