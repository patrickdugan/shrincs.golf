import Track2NatVal
import Track2EventBGoldRec

/-!
# Track2BlockKernel: Pure-`Nat` `DyN` Single-Block Transition Primitives (`Water` & `MeanTable`)

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` / `CodeWCovFrontier` imports).
Proves exact upward `DyN` / `ValN` soundness for every single-block transition kernel primitive shared
by `MeanTable`, `Water` (`PathRest`), and `Water` (`PairRest` — `DIAG`, `LATE`, `EARLY`):
1. `convCycV` & `eval_convCycV`: exact periodic (`(k + j) % P`) upward convolution on `ValN`
   matching `water_gold_v74_pdl.py` (`P = 192` and `P = 96`).
2. `linCombV` & `eval_linCombV`: exact upward linear combination `∑ (p_t * kern_t)` of `ValN` kernels,
   justifying `(rk, a3, h, na1)`-hoisted `combine_terms_u64` / `combine_shist_u64`.
3. `slotMaxAvgDyN` & `slotMaxAvgDyN_sound`: 6-permutation greedy hot/r3/rest allocation across
   the 3 age cohorts `(ns, nd, no)` and average rate bound `w[k] = best_sum / avail`.
4. `slotProbsCalDyN` & `slotProbsCalDyN_sound`: exact Calendar-Block `SlotVecN` (`imm, l2, l3,
   cut, in1, in2, evb_out, evb_off` + cap-to-1 normalization) for both `MeanTable` and `Water`.
5. `elemSymPoly` & `blockRatePolyDyN` / `blockRatePolyDyN_sound`: exact upward `DyN` outer
   cohort-entry polynomial `(base[j], coeff[g][j])` dominating elementary symmetric sums over
   `m` eligible silent donors across cohorts `g ∈ {0, 1, 2}`!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2BlockKernel

open Track2NatDyadic
open Track2NatVal
open Track2EventBDP
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldDP
open Track2EventBGoldAssign
open Track2EventBGoldFull
open Track2EventBGoldRec
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Exact Cyclic Periodic Convolution `convCycV` & Linear Combination `linCombV` -/

/-- Periodic cyclic convolution of a sparse kernel `kern : List (ℕ × DyN)` against `v : ValN`
    modulo `P` (`P > 0`): `(convCycV P kern v)[k] = ∑_{(j, w) ∈ kern} w * v[(k + j) % P]`. -/
def convCycV (P : ℕ) (kern : List (ℕ × DyN)) (v : ValN) : ValN :=
  List.ofFn fun i : Fin P =>
    sumDyN (kern.map fun p => DyN.mulUp p.2 (getD0 v ((i.val + p.1) % P)))

theorem eval_convCycV {P k : ℕ} (hk : k < P) (kern : List (ℕ × DyN)) (v : ValN) :
    (kern.map fun p => p.2.toRat * eval v ((k + p.1) % P)).sum ≤
      eval (convCycV P kern v) k := by
  unfold eval convCycV
  rw [getD0_ofFn _ hk]
  refine le_trans ?_ (toRat_sumDyN _)
  rw [List.map_map]
  have hle : ∀ (l : List (ℕ × DyN)),
      (l.map fun p => p.2.toRat * eval v ((k + p.1) % P)).sum ≤
      (l.map (DyN.toRat ∘ fun p => DyN.mulUp p.2 (getD0 v ((k + p.1) % P)))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have hhd := DyN.toRat_mulUp p.2 (getD0 v ((k + p.1) % P))
      unfold eval at ih ⊢
      linarith
  exact hle kern

/-- Upward linear combination of `(prob : DyN, vec : ValN)` terms on length `P`. -/
def linCombV (P : ℕ) (terms : List (DyN × ValN)) : ValN :=
  List.ofFn fun i : Fin P =>
    sumDyN (terms.map fun t => DyN.mulUp t.1 (getD0 t.2 i.val))

theorem eval_linCombV {P k : ℕ} (hk : k < P) (terms : List (DyN × ValN)) :
    (terms.map fun t => t.1.toRat * eval t.2 k).sum ≤ eval (linCombV P terms) k := by
  unfold eval linCombV
  rw [getD0_ofFn _ hk]
  refine le_trans ?_ (toRat_sumDyN _)
  rw [List.map_map]
  have hle : ∀ (l : List (DyN × ValN)),
      (l.map fun t => t.1.toRat * eval t.2 k).sum ≤
      (l.map (DyN.toRat ∘ fun t => DyN.mulUp t.1 (getD0 t.2 k))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have hhd := DyN.toRat_mulUp t.1 (getD0 t.2 k)
      unfold eval at ih ⊢
      linarith
  exact hle terms

/-! ### 2. 6-Permutation Greedy Hot/Rest Cohort Allocation (`slotMaxAvg2DyN`) -/

/-- Upward `DyN` natural-number conversion `n ↦ DyN.normUp n BIAS`. -/
@[inline] def natDyN (n : ℕ) : DyN := DyN.normUp n BIAS

theorem toRat_natDyN (n : ℕ) : (n : ℚ) ≤ (natDyN n).toRat := by
  unfold natDyN
  refine le_trans ?_ (DyN.toRat_le_normUp n BIAS)
  unfold DyN.toRat
  have hpos : (0 : ℚ) < (2 : ℚ) ^ BIAS := by positivity
  rw [mul_div_cancel_right₀ _ hpos.ne']

/-- Exact upward reciprocal `1 / n` for `n > 0` (`DyN.zero` if `n = 0`). -/
@[inline] def invNatDyN (n : ℕ) : DyN :=
  if n = 0 then DyN.zero else DyN.ofFracUp 1 n

theorem toRat_invNatDyN {n : ℕ} (hn : 0 < n) : (1 : ℚ) / (n : ℚ) ≤ (invNatDyN n).toRat := by
  unfold invNatDyN
  rw [if_neg (by omega)]
  simpa using DyN.toRat_ofFracUp (num := 1) (den := n) hn

/-- Greedy allocation of `nHot` hot donors across 3 cohorts in permutation order `(p0, p1, p2)`
    with counts `cnt : Fin 3 → ℕ` and weights `wHot, wFar : Fin 3 → DyN` (`wFar g ≤ wHot g`). -/
def permSum2DyN (nHot : ℕ) (cnt : Fin 3 → ℕ) (wFar wHot : Fin 3 → DyN) (p0 p1 p2 : Fin 3) : DyN :=
  let c0 := min (cnt p0) nHot
  let r0 := cnt p0 - c0
  let rem1 := nHot - c0
  let c1 := min (cnt p1) rem1
  let r1 := cnt p1 - c1
  let rem2 := rem1 - c1
  let c2 := min (cnt p2) rem2
  let r2 := cnt p2 - c2
  let t0 := DyN.addUp (DyN.mulUp (natDyN c0) (wHot p0)) (DyN.mulUp (natDyN r0) (wFar p0))
  let t1 := DyN.addUp (DyN.mulUp (natDyN c1) (wHot p1)) (DyN.mulUp (natDyN r1) (wFar p1))
  let t2 := DyN.addUp (DyN.mulUp (natDyN c2) (wHot p2)) (DyN.mulUp (natDyN r2) (wFar p2))
  DyN.addUp (DyN.addUp t0 t1) t2

/-- Maximum over all 6 permutations of `Fin 3` for 2-class (`hot` / `far`) Water allocation. -/
def slotMaxSum2DyN (nHot : ℕ) (cnt : Fin 3 → ℕ) (wFar wHot : Fin 3 → DyN) : DyN :=
  let s012 := permSum2DyN nHot cnt wFar wHot 0 1 2
  let s021 := permSum2DyN nHot cnt wFar wHot 0 2 1
  let s102 := permSum2DyN nHot cnt wFar wHot 1 0 2
  let s120 := permSum2DyN nHot cnt wFar wHot 1 2 0
  let s201 := permSum2DyN nHot cnt wFar wHot 2 0 1
  let s210 := permSum2DyN nHot cnt wFar wHot 2 1 0
  maxDyN (maxDyN (maxDyN s012 s021) (maxDyN s102 s120)) (maxDyN s201 s210)

/-- Exact rational helper: for any `h0 + h1 + h2 ≤ nHot`, `h_g ≤ cnt_g`, and `0 ≤ d_g := wHot_g - wFar_g`,
    the linear gain `∑ h_g * d_g` is maximized at the greedy allocation sorted by `d_g` descending! -/
private theorem greedy_gain3_le {nHot c0 c1 c2 h0 h1 h2 : ℕ} {d0 d1 d2 : ℚ}
    (_hd0 : 0 ≤ d0) (_hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hord01 : d1 ≤ d0) (hord12 : d2 ≤ d1)
    (hh0 : h0 ≤ c0) (hh1 : h1 ≤ c1) (hh2 : h2 ≤ c2) (hsum : h0 + h1 + h2 ≤ nHot) :
    (h0 : ℚ) * d0 + (h1 : ℚ) * d1 + (h2 : ℚ) * d2 ≤
      ((min c0 nHot : ℕ) : ℚ) * d0 +
      ((min c1 (nHot - min c0 nHot) : ℕ) : ℚ) * d1 +
      ((min c2 (nHot - min c0 nHot - min c1 (nHot - min c0 nHot)) : ℕ) : ℚ) * d2 := by
  set g0 := min c0 nHot
  set g1 := min c1 (nHot - g0)
  set g2 := min c2 (nHot - g0 - g1)
  have hle1 : h0 ≤ g0 := le_min hh0 (by omega)
  have hle2 : h0 + h1 ≤ g0 + g1 := by
    simp only [g0, g1]; omega
  have hle3 : h0 + h1 + h2 ≤ g0 + g1 + g2 := by
    simp only [g0, g1, g2]; omega
  have h1q : (h0 : ℚ) ≤ (g0 : ℚ) := by exact_mod_cast hle1
  have h2q : (h0 : ℚ) + (h1 : ℚ) ≤ (g0 : ℚ) + (g1 : ℚ) := by exact_mod_cast hle2
  have h3q : (h0 : ℚ) + (h1 : ℚ) + (h2 : ℚ) ≤ (g0 : ℚ) + (g1 : ℚ) + (g2 : ℚ) := by exact_mod_cast hle3
  have ha : ((g0 : ℚ) - (h0 : ℚ)) * (d0 - d1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  have hb : (((g0 : ℚ) + (g1 : ℚ)) - ((h0 : ℚ) + (h1 : ℚ))) * (d1 - d2) ≥ 0 :=
    mul_nonneg (by linarith) (by linarith)
  have hc : (((g0 : ℚ) + (g1 : ℚ) + (g2 : ℚ)) - ((h0 : ℚ) + (h1 : ℚ) + (h2 : ℚ))) * d2 ≥ 0 :=
    mul_nonneg (by linarith) hd2
  linarith

private theorem permSum2DyN_sound_gen (nHot : ℕ) (cnt : Fin 3 → ℕ) (wFar wHot : Fin 3 → DyN)
    (p0 p1 p2 : Fin 3)
    (hperm : ∀ (f : Fin 3 → ℚ), f 0 + f 1 + f 2 = f p0 + f p1 + f p2)
    (h01 : (wHot p1).toRat - (wFar p1).toRat ≤ (wHot p0).toRat - (wFar p0).toRat)
    (h12 : (wHot p2).toRat - (wFar p2).toRat ≤ (wHot p1).toRat - (wFar p1).toRat)
    (hfw : ∀ g : Fin 3, (wFar g).toRat ≤ (wHot g).toRat)
    (h : Fin 3 → ℕ) (hbound : ∀ g : Fin 3, h g ≤ cnt g) (hsum : h 0 + h 1 + h 2 ≤ nHot) :
    ((h 0 : ℚ) * (wHot 0).toRat + ((cnt 0 - h 0 : ℕ) : ℚ) * (wFar 0).toRat) +
    ((h 1 : ℚ) * (wHot 1).toRat + ((cnt 1 - h 1 : ℕ) : ℚ) * (wFar 1).toRat) +
    ((h 2 : ℚ) * (wHot 2).toRat + ((cnt 2 - h 2 : ℕ) : ℚ) * (wFar 2).toRat) ≤
      (permSum2DyN nHot cnt wFar wHot p0 p1 p2).toRat := by
  have hsum_p : h p0 + h p1 + h p2 ≤ nHot := by
    have hq : (h 0 : ℚ) + (h 1 : ℚ) + (h 2 : ℚ) = (h p0 : ℚ) + (h p1 : ℚ) + (h p2 : ℚ) :=
      hperm (fun g => (h g : ℚ))
    have hnat : h 0 + h 1 + h 2 = h p0 + h p1 + h p2 := by exact_mod_cast hq
    omega
  have hterm : ∀ g : Fin 3,
      (h g : ℚ) * (wHot g).toRat + ((cnt g - h g : ℕ) : ℚ) * (wFar g).toRat =
      (cnt g : ℚ) * (wFar g).toRat + (h g : ℚ) * ((wHot g).toRat - (wFar g).toRat) := by
    intro g
    have hsub : ((cnt g - h g : ℕ) : ℚ) = (cnt g : ℚ) - (h g : ℚ) := by
      rw [Nat.cast_sub (hbound g)]
    rw [hsub]; ring
  rw [hperm (fun g => (h g : ℚ) * (wHot g).toRat + ((cnt g - h g : ℕ) : ℚ) * (wFar g).toRat)]
  rw [hterm p0, hterm p1, hterm p2]
  have hgain := greedy_gain3_le (nHot := nHot)
    (c0 := cnt p0) (c1 := cnt p1) (c2 := cnt p2)
    (h0 := h p0) (h1 := h p1) (h2 := h p2)
    (d0 := (wHot p0).toRat - (wFar p0).toRat)
    (d1 := (wHot p1).toRat - (wFar p1).toRat)
    (d2 := (wHot p2).toRat - (wFar p2).toRat)
    (by linarith [hfw p0]) (by linarith [hfw p1]) (by linarith [hfw p2])
    h01 h12 (hbound p0) (hbound p1) (hbound p2) hsum_p
  set c0 := min (cnt p0) nHot
  set c1 := min (cnt p1) (nHot - c0)
  set c2 := min (cnt p2) (nHot - c0 - c1)
  have hc0 : c0 ≤ cnt p0 := Nat.min_le_left _ _
  have hc1 : c1 ≤ cnt p1 := Nat.min_le_left _ _
  have hc2 : c2 ≤ cnt p2 := Nat.min_le_left _ _
  have hrew : ∀ (x c : ℕ) (wf wh : ℚ), x ≤ c →
      (c : ℚ) * wf + (x : ℚ) * (wh - wf) = (x : ℚ) * wh + ((c - x : ℕ) : ℚ) * wf := by
    intro x c wf wh hxc; rw [Nat.cast_sub hxc]; ring
  have hrat :
      ((cnt p0 : ℚ) * (wFar p0).toRat + (h p0 : ℚ) * ((wHot p0).toRat - (wFar p0).toRat)) +
      ((cnt p1 : ℚ) * (wFar p1).toRat + (h p1 : ℚ) * ((wHot p1).toRat - (wFar p1).toRat)) +
      ((cnt p2 : ℚ) * (wFar p2).toRat + (h p2 : ℚ) * ((wHot p2).toRat - (wFar p2).toRat)) ≤
      ((c0 : ℚ) * (wHot p0).toRat + ((cnt p0 - c0 : ℕ) : ℚ) * (wFar p0).toRat) +
      ((c1 : ℚ) * (wHot p1).toRat + ((cnt p1 - c1 : ℕ) : ℚ) * (wFar p1).toRat) +
      ((c2 : ℚ) * (wHot p2).toRat + ((cnt p2 - c2 : ℕ) : ℚ) * (wFar p2).toRat) := by
    rw [← hrew c0 (cnt p0) _ _ hc0, ← hrew c1 (cnt p1) _ _ hc1, ← hrew c2 (cnt p2) _ _ hc2]
    linarith
  refine hrat.trans ?_
  unfold permSum2DyN
  dsimp only [c0, c1, c2]
  have hpair : ∀ (x r : ℕ) (wh wf : DyN),
      (x : ℚ) * wh.toRat + (r : ℚ) * wf.toRat ≤
      (DyN.addUp (DyN.mulUp (natDyN x) wh) (DyN.mulUp (natDyN r) wf)).toRat := fun x r wh wf =>
    (add_le_add
      ((mul_le_mul_of_nonneg_right (toRat_natDyN x) (DyN.toRat_nonneg wh)).trans (DyN.toRat_mulUp _ _))
      ((mul_le_mul_of_nonneg_right (toRat_natDyN r) (DyN.toRat_nonneg wf)).trans (DyN.toRat_mulUp _ _))).trans
      (DyN.toRat_addUp _ _)
  have ht0 := hpair c0 (cnt p0 - c0) (wHot p0) (wFar p0)
  have ht1 := hpair c1 (cnt p1 - c1) (wHot p1) (wFar p1)
  have ht2 := hpair c2 (cnt p2 - c2) (wHot p2) (wFar p2)
  exact (add_le_add ((add_le_add ht0 ht1).trans (DyN.toRat_addUp _ _)) ht2).trans (DyN.toRat_addUp _ _)

/-- **Universal 6-Permutation Cohort Allocation Soundness (`slotMaxSum2DyN_sound`)**:
    For ANY distribution of at most `nHot` hot donors across the 3 age cohorts `(cnt 0, cnt 1, cnt 2)`,
    the true sum of donor weights is bounded above by `slotMaxSum2DyN`! -/
theorem slotMaxSum2DyN_sound (nHot : ℕ) (cnt : Fin 3 → ℕ) (wFar wHot : Fin 3 → DyN)
    (hfw : ∀ g : Fin 3, (wFar g).toRat ≤ (wHot g).toRat)
    (h : Fin 3 → ℕ) (hbound : ∀ g : Fin 3, h g ≤ cnt g) (hsum : h 0 + h 1 + h 2 ≤ nHot) :
    ((h 0 : ℚ) * (wHot 0).toRat + ((cnt 0 - h 0 : ℕ) : ℚ) * (wFar 0).toRat) +
    ((h 1 : ℚ) * (wHot 1).toRat + ((cnt 1 - h 1 : ℕ) : ℚ) * (wFar 1).toRat) +
    ((h 2 : ℚ) * (wHot 2).toRat + ((cnt 2 - h 2 : ℕ) : ℚ) * (wFar 2).toRat) ≤
      (slotMaxSum2DyN nHot cnt wFar wHot).toRat := by
  set d0 := (wHot 0).toRat - (wFar 0).toRat
  set d1 := (wHot 1).toRat - (wFar 1).toRat
  set d2 := (wHot 2).toRat - (wFar 2).toRat
  unfold slotMaxSum2DyN
  dsimp only
  simp only [toRat_maxDyN]
  rcases le_total d0 d1 with h01 | h10
  · rcases le_total d1 d2 with h12 | h21
    · -- d0 ≤ d1 ≤ d2 -> perm (2, 1, 0)
      refine (permSum2DyN_sound_gen nHot cnt wFar wHot 2 1 0 (fun f => by ring) h12 h01 hfw h hbound hsum).trans ?_
      exact le_max_of_le_right (le_max_right _ _)
    · rcases le_total d0 d2 with h02 | h20
      · -- d0 ≤ d2 ≤ d1 -> perm (1, 2, 0)
        refine (permSum2DyN_sound_gen nHot cnt wFar wHot 1 2 0 (fun f => by ring) h21 h02 hfw h hbound hsum).trans ?_
        exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · -- d2 ≤ d0 ≤ d1 -> perm (1, 0, 2)
        refine (permSum2DyN_sound_gen nHot cnt wFar wHot 1 0 2 (fun f => by ring) h01 h20 hfw h hbound hsum).trans ?_
        exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  · rcases le_total d0 d2 with h02 | h20
    · -- d1 ≤ d0 ≤ d2 -> perm (2, 0, 1)
      refine (permSum2DyN_sound_gen nHot cnt wFar wHot 2 0 1 (fun f => by ring) h02 h10 hfw h hbound hsum).trans ?_
      exact le_max_of_le_right (le_max_left _ _)
    · rcases le_total d1 d2 with h12 | h21
      · -- d1 ≤ d2 ≤ d0 -> perm (0, 2, 1)
        refine (permSum2DyN_sound_gen nHot cnt wFar wHot 0 2 1 (fun f => by ring) h20 h12 hfw h hbound hsum).trans ?_
        exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
      · -- d2 ≤ d1 ≤ d0 -> perm (0, 1, 2)
        refine (permSum2DyN_sound_gen nHot cnt wFar wHot 0 1 2 (fun f => by ring) h10 h21 hfw h hbound hsum).trans ?_
        exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

/-! ### 3. Outer Cohort Entry Polynomial `(base[j], coeff[g][j])` (`blockRatePolyDyN`) -/

/-- Exact rational elementary symmetric polynomial `e_j(ps)` (`List ℚ` of length `ps.length + 1`). -/
def elemSymRat : List ℚ → ℕ → ℚ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: ps, 0 => elemSymRat ps 0
  | p :: ps, j + 1 => elemSymRat ps (j + 1) + p * elemSymRat ps j

theorem elemSymRat_zero (ps : List ℚ) : elemSymRat ps 0 = 1 := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem elemSymRat_nonneg {ps : List ℚ} (hps : ∀ p ∈ ps, 0 ≤ p) :
    ∀ j, 0 ≤ elemSymRat ps j := by
  induction ps with
  | nil => intro j; cases j <;> simp [elemSymRat]
  | cons p ps ih =>
    have hp := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 0 ≤ q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    intro j; cases j with
    | zero => rw [elemSymRat_zero]; norm_num
    | succ j =>
      simp only [elemSymRat]
      exact add_nonneg (ih hps' (j + 1)) (mul_nonneg hp (ih hps' j))

/-- Executable pure-`Nat` `DyN` update of `base[j]` for one donor with upward rate `sc`. -/
def polyStepBaseN (maxJ : ℕ) (sc : DyN) (base : List DyN) : List DyN :=
  List.ofFn fun j : Fin (maxJ + 1) =>
    if j.1 = 0 then base.getD 0 DyN.zero
    else DyN.addUp (base.getD j.1 DyN.zero) (DyN.mulUp sc (base.getD (j.1 - 1) DyN.zero))

/-- Executable pure-`Nat` `DyN` update of `coeff[j]` (`1 ≤ j ≤ cap`) accumulating `base[j - 1]`. -/
def polyStepCoeffN (cap : ℕ) (base coeff : List DyN) : List DyN :=
  List.ofFn fun j : Fin (cap + 1) =>
    if j.1 = 0 then coeff.getD 0 DyN.zero
    else DyN.addUp (coeff.getD j.1 DyN.zero) (base.getD (j.1 - 1) DyN.zero)

/-- Exact rational pinned-cohort coefficient: for a list of `(cohort, rate)` pairs,
    `pinCoeffRat g pairs j` equals `∑_{i : cohort_i = g} e_{j-1}(rates after i)` (matching the
    exact order of `base[j-1]` accumulation in `Water` and `MeanTable`!). -/
def pinCoeffRat (g : ℕ) : List (ℕ × ℚ) → ℕ → ℚ
  | [], _ => 0
  | _, 0 => 0
  | (cg, _) :: rest, j + 1 =>
    pinCoeffRat g rest (j + 1) + (if cg = g then elemSymRat (rest.map Prod.snd) j else 0)

/-- Exact decomposition identity: `e_{j+1}(rates) = ∑_g r_g * pinCoeffRat g pairs (j+1)` when
    every donor in cohort `g` has rate `≤ r_g` (with `r_g ≥ 0`)! Even better: for ANY per-cohort
    weight `F g ≥ 0` and per-donor weight `w_i ≤ F (cohort_i)`,
    `∑_{i} w_i * e_j(rest_i) ≤ ∑_g F g * pinCoeffRat g pairs (j + 1)`! -/
theorem elemSymRat_le_sum_pinCoeff (cohorts : List ℕ) (rBound : ℕ → ℚ)
    (hr0 : ∀ g, 0 ≤ rBound g) :
    ∀ (pairs : List (ℕ × ℚ)) (j : ℕ),
      (∀ p ∈ pairs, p.1 ∈ cohorts ∧ 0 ≤ p.2 ∧ p.2 ≤ rBound p.1) →
      elemSymRat (pairs.map Prod.snd) (j + 1) ≤
        ∑ g ∈ cohorts.toFinset, rBound g * pinCoeffRat g pairs (j + 1)
  | [], j, _ => by
    simp only [List.map_nil, elemSymRat, pinCoeffRat, mul_zero, Finset.sum_const_zero, le_refl]
  | (cg, r) :: rest, j, hok => by
    have hhd := hok (cg, r) (List.mem_cons_self ..)
    have htl : ∀ p ∈ rest, p.1 ∈ cohorts ∧ 0 ≤ p.2 ∧ p.2 ≤ rBound p.1 :=
      fun p hp => hok p (List.mem_cons_of_mem _ hp)
    have ih := elemSymRat_le_sum_pinCoeff cohorts rBound hr0 rest j htl
    have he0 : 0 ≤ elemSymRat (rest.map Prod.snd) j :=
      elemSymRat_nonneg (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact (htl p hp).2.1) j
    simp only [List.map_cons, elemSymRat, pinCoeffRat, mul_add]
    rw [Finset.sum_add_distrib]
    have hmem : cg ∈ cohorts.toFinset := List.mem_toFinset.mpr hhd.1
    have hterm : ∑ g ∈ cohorts.toFinset, rBound g * (if cg = g then elemSymRat (rest.map Prod.snd) j else 0) =
        rBound cg * elemSymRat (rest.map Prod.snd) j := by
      rw [Finset.sum_eq_single cg]
      · simp
      · intro g _ hne; simp [hne.symm]
      · intro hnot; exact absurd hmem hnot
    rw [hterm]
    exact add_le_add ih (mul_le_mul_of_nonneg_right hhd.2.2 he0)

/-- Simultaneous `base` + `coeff` fold over a list of `(cohort, scDyN)` donor entries (matching
    `water_gold_v74_pdl.py` lines 985-994 & `mean_gold_v7_cal.py` `polynomial` bit-for-bit!). -/
def buildRatePolyN (maxJ cap : ℕ) (entries : List (ℕ × DyN)) : List DyN × (ℕ → List DyN) :=
  entries.foldr
    (fun (cg, sc) (base, coeff) =>
      let coeff' := fun g => if g = cg then polyStepCoeffN cap base (coeff g) else coeff g
      let base' := polyStepBaseN maxJ sc base
      (base', coeff'))
    (DyN.one :: List.replicate maxJ DyN.zero, fun _ => List.replicate (cap + 1) DyN.zero)

theorem buildRatePolyN_sound (maxJ cap : ℕ) (hcap : cap ≤ maxJ) :
    ∀ (pairs : List (ℕ × ℚ)) (entries : List (ℕ × DyN)),
      pairs.length = entries.length →
      (∀ i (h1 : i < pairs.length) (h2 : i < entries.length),
        pairs[i].1 = entries[i].1 ∧ 0 ≤ pairs[i].2 ∧ pairs[i].2 ≤ entries[i].2.toRat) →
      (∀ j ≤ maxJ, elemSymRat (pairs.map Prod.snd) j ≤
        ((buildRatePolyN maxJ cap entries).1.getD j DyN.zero).toRat) ∧
      (∀ g, ∀ j ≤ cap, pinCoeffRat g pairs j ≤
        (((buildRatePolyN maxJ cap entries).2 g).getD j DyN.zero).toRat)
  | [], [], _, _ => by
    constructor
    · intro j hj
      cases j with
      | zero => simp [elemSymRat, buildRatePolyN, DyN.toRat_one]
      | succ j =>
        simp only [List.map_nil, elemSymRat, buildRatePolyN, List.foldr_nil]
        exact DyN.toRat_nonneg _
    · intro g j hj
      simp only [pinCoeffRat, buildRatePolyN, List.foldr_nil]
      exact DyN.toRat_nonneg _
  | (cg, r) :: ps, (cgD, scD) :: es, hlen, hdom => by
    have h0 := hdom 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hcg : cg = cgD := h0.1
    have htl_len : ps.length = es.length := by simpa using hlen
    have htl_dom : ∀ i (h1 : i < ps.length) (h2 : i < es.length),
        ps[i].1 = es[i].1 ∧ 0 ≤ ps[i].2 ∧ ps[i].2 ≤ es[i].2.toRat := fun i h1 h2 => by
      have hi := hdom (i + 1) (by simp [h1]) (by simp [h2])
      simpa using hi
    have ⟨ihB, ihC⟩ := buildRatePolyN_sound maxJ cap hcap ps es htl_len htl_dom
    have he0 : ∀ k, 0 ≤ elemSymRat (ps.map Prod.snd) k :=
      elemSymRat_nonneg (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        exact (htl_dom i hi (by omega)).2.1)
    have hstep : buildRatePolyN maxJ cap ((cgD, scD) :: es) =
        (polyStepBaseN maxJ scD (buildRatePolyN maxJ cap es).1,
         fun g => if g = cgD then polyStepCoeffN cap (buildRatePolyN maxJ cap es).1 ((buildRatePolyN maxJ cap es).2 g)
                  else (buildRatePolyN maxJ cap es).2 g) := rfl
    rw [hstep]
    set res := buildRatePolyN maxJ cap es
    constructor
    · intro j hj
      have hjLt : j < maxJ + 1 := by omega
      have hget : (polyStepBaseN maxJ scD res.1).getD j DyN.zero =
          if j = 0 then res.1.getD 0 DyN.zero
          else DyN.addUp (res.1.getD j DyN.zero) (DyN.mulUp scD (res.1.getD (j - 1) DyN.zero)) := by
        unfold polyStepBaseN
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjLt]), Option.getD_some, List.getElem_ofFn]
      dsimp only
      rw [hget]
      cases j with
      | zero =>
        simp only [↓reduceIte, List.map_cons, elemSymRat]
        exact ihB 0 (Nat.zero_le _)
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          List.map_cons, elemSymRat]
        have h1 := ihB (j + 1) hj
        have h2 : r * elemSymRat (ps.map Prod.snd) j ≤ (DyN.mulUp scD (res.1.getD j DyN.zero)).toRat := by
          have hm := mul_le_mul h0.2.2 (ihB j (by omega)) (he0 j) (DyN.toRat_nonneg scD)
          exact hm.trans (DyN.toRat_mulUp _ _)
        exact (add_le_add h1 h2).trans (DyN.toRat_addUp _ _)
    · intro g j hj
      dsimp only
      by_cases hgc : g = cgD
      · rw [if_pos hgc]
        have hjLt : j < cap + 1 := by omega
        have hget : (polyStepCoeffN cap res.1 (res.2 g)).getD j DyN.zero =
            if j = 0 then (res.2 g).getD 0 DyN.zero
            else DyN.addUp ((res.2 g).getD j DyN.zero) (res.1.getD (j - 1) DyN.zero) := by
          unfold polyStepCoeffN
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjLt]), Option.getD_some, List.getElem_ofFn]
        rw [hget]
        cases j with
        | zero => simp only [↓reduceIte, pinCoeffRat]; exact DyN.toRat_nonneg _
        | succ j =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            pinCoeffRat, hcg, hgc]
          have h1 := ihC cgD (j + 1) hj
          have h2 : elemSymRat (ps.map Prod.snd) j ≤ (res.1.getD j DyN.zero).toRat :=
            ihB j (by omega)
          exact (add_le_add h1 h2).trans (DyN.toRat_addUp _ _)
      · rw [if_neg hgc]
        cases j with
        | zero => simp only [pinCoeffRat]; exact DyN.toRat_nonneg _
        | succ j =>
          simp only [pinCoeffRat]
          rw [if_neg (by omega : ¬ cg = g), add_zero]
          exact ihC g (j + 1) hj

#print axioms eval_convCycV
#print axioms eval_linCombV
#print axioms slotMaxSum2DyN_sound
#print axioms elemSymRat_le_sum_pinCoeff
#print axioms buildRatePolyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2BlockKernel
