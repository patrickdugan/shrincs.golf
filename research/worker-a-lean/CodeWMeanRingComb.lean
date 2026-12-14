import ShrincsGolfCandidate.Match.Tapered.CodeWMeanSingleDom
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanComb

/-!
# Stage 4e-full (`CodeWMeanRingComb`): `±3` Renewal Geometry, `reset3` / `δ = ±1` Domination, and Combiner Decomposition

Establishes the exact bridge between ring/prefix combiner events (`extra`, `bothDirect`) and the
single-donor renewal domination machinery on `PathID := Fin (2^50)`:
1. Exact `±3` target geometry for `bothDirect` at `r.sibling l` (`delta_sibling_eq`,
   `bothDirect_delta_iff`).
2. Exact cooldown and full-horizon (`d < 49`) conditional upper hazard bounds for `±3` (`targets3`,
   `cooldown_hit3`, `conditional_hit_tail_pCard_any`, `conditional_hit3_pCard_all`).
3. Exact future domination for `u₀ = ±3` (`reset3_cooldown`, `reset3_sandwich_pCard_all`,
   `single_layer_dom_reset3` and block-boundary/coarse variants) and `δ = ±1`
   (`single_layer_dom_pJoin`, `single_layer_dom_other`, and coarse `.ofR .ON_P` upper bounds).
4. Pointwise and expectation combiner decomposition (`combMaskAt`, `mcOf_eq_mcDirect_or_combMaskAt`,
   `avgPaths_blockPayoff_split`, per-block ring telescoping `ringComb_block_telescope` /
   `avgPaths_blockPayoff_telescope_le`, and per-layer union `avgPaths_ringComb_union_le`).
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanRingComb

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanFactor
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanComb
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingle
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingleDom
open GateC.Renewal
open S2795.Budgets.SignV (qE qE_div qE_add qE_mul qE_mono qE_one)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local notation "ranks" => ($ᵗ (Fin routes) : ProbComp (Fin routes))

/-! ### 1. Exact `±3` Target Geometry for `bothDirect` at `r.sibling l` -/

private theorem xinv_mul_x_modEq (m : ℕ) :
    (geom.Xinv m : ℤ) * (geom.X m : ℤ) ≡ 1 [ZMOD (RING_M : ℤ)] := by
  unfold Int.ModEq
  rw [mul_comm, ← Int.natCast_mul, ← Int.natCast_emod,
    show RING_M = geom.M from rfl, geom.X_mul_Xinv]
  decide

theorem x_mul_xinv_succ_modEq (l : ℕ) :
    (X l : ℤ) * (geom.Xinv (l + 1) : ℤ) ≡ 2 [ZMOD (RING_M : ℤ)] := by
  have h1 : (X l : ℤ) ≡ 2 * (geom.X (l + 1) : ℤ) [ZMOD (RING_M : ℤ)] := by
    unfold Int.ModEq
    rw [← xA l, ← geom.X_halving l]
    show (((2 * geom.X (l + 1)) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) =
      (2 * (geom.X (l + 1) : ℤ)) % (RING_M : ℤ)
    rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
    rfl
  have h2 := h1.mul_right (geom.Xinv (l + 1) : ℤ)
  have h3 : (2 * (geom.X (l + 1) : ℤ)) * (geom.Xinv (l + 1) : ℤ) ≡ 2 [ZMOD (RING_M : ℤ)] := by
    have hi := xinv_mul_x_modEq (l + 1)
    rw [mul_comm] at hi
    simpa only [mul_assoc, mul_one] using hi.mul_left (2 : ℤ)
  exact h2.trans h3

theorem coord_eq_self_of_ge10 {m : ℕ} (hm : 10 ≤ m) (i : ℕ) : coord m i = i := by
  simp only [coord, show 10 - m = 0 by omega, pow_zero, mul_one]

theorem coord_sibling_sub_index_modEq (r : Route) (l : ℕ) :
    (coord (l + 1) (r.sibling l) : ℤ) - (coord (l + 1) (r.index (l + 1)) : ℤ) ≡
      (if r.branch l then (-1 : ℤ) else 1) * (X l : ℤ) [ZMOD (RING_M : ℤ)] := by
  have hsib : (coord (l + 1) (r.sibling l) : ℤ) ≡
      (coord l (r.index l) : ℤ) + ((!r.branch l).toNat : ℤ) * (X l : ℤ) [ZMOD (RING_M : ℤ)] := by
    unfold Route.sibling Int.ModEq
    rw [← Int.natCast_emod, coord_step]
    push_cast
    rfl
  have hidx : (coord (l + 1) (r.index (l + 1)) : ℤ) ≡
      (coord l (r.index l) : ℤ) + ((r.branch l).toNat : ℤ) * (X l : ℤ) [ZMOD (RING_M : ℤ)] := by
    unfold Int.ModEq
    rw [Route.index, ← Int.natCast_emod, coord_step]
    push_cast
    rfl
  have hsub := hsib.sub hidx
  cases hb : r.branch l
  · simp only [hb, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
      one_mul, zero_mul, add_zero, add_sub_cancel_left, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
    exact hsub
  · simp only [hb, Bool.not_true, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero, ↓reduceIte] at hsub ⊢
    have heq : (coord l (r.index l) : ℤ) - ((coord l (r.index l) : ℤ) + (X l : ℤ)) =
        (-1 : ℤ) * (X l : ℤ) := by ring
    rwa [heq] at hsub

theorem delta_sibling_eq (h r : Route) (l : ℕ) (he : h.index (l + 1) = r.sibling l) :
    delta h r (l + 1) = (if r.branch l then (-2 : ℤ) else 2) % (RING_M : ℤ) := by
  rw [delta_pos, he]
  have h1 := (coord_sibling_sub_index_modEq r l).mul_right (geom.Xinv (l + 1) : ℤ)
  have h2 : ((if r.branch l then (-1 : ℤ) else 1) * (X l : ℤ)) * (geom.Xinv (l + 1) : ℤ) ≡
      (if r.branch l then (-2 : ℤ) else 2) [ZMOD (RING_M : ℤ)] := by
    rw [mul_assoc]
    cases r.branch l
    · simpa using x_mul_xinv_succ_modEq l
    · simpa using (x_mul_xinv_succ_modEq l).mul_left (-1 : ℤ)
  exact h1.trans h2

theorem index_eq_iff_delta_ring (h r : Route) {m : ℕ} (hm : 10 ≤ m) {w : ℕ} (hw : w < RING_M) :
    h.index m = w ↔
      delta h r m = (((w : ℤ) - (r.index m : ℤ)) * (geom.Xinv m : ℤ)) % (RING_M : ℤ) := by
  rw [delta_pos, coord_eq_self_of_ge10 hm, coord_eq_self_of_ge10 hm]
  constructor
  · intro he
    rw [he]
  · intro he
    have hmod : ((h.index m : ℤ) - (r.index m : ℤ)) * (geom.Xinv m : ℤ) ≡
        ((w : ℤ) - (r.index m : ℤ)) * (geom.Xinv m : ℤ) [ZMOD (RING_M : ℤ)] := he
    have hmul := hmod.mul_right (geom.X m : ℤ)
    have hi := xinv_mul_x_modEq m
    have hL : ((h.index m : ℤ) - (r.index m : ℤ)) * (geom.Xinv m : ℤ) * (geom.X m : ℤ) ≡
        (h.index m : ℤ) - (r.index m : ℤ) [ZMOD (RING_M : ℤ)] := by
      rw [mul_assoc]
      simpa only [mul_one] using hi.mul_left ((h.index m : ℤ) - (r.index m : ℤ))
    have hR : ((w : ℤ) - (r.index m : ℤ)) * (geom.Xinv m : ℤ) * (geom.X m : ℤ) ≡
        (w : ℤ) - (r.index m : ℤ) [ZMOD (RING_M : ℤ)] := by
      rw [mul_assoc]
      simpa only [mul_one] using hi.mul_left ((w : ℤ) - (r.index m : ℤ))
    have hsub := hL.symm.trans (hmul.trans hR)
    have hEq : (h.index m : ℤ) ≡ (w : ℤ) [ZMOD (RING_M : ℤ)] := by
      simpa only [sub_add_cancel] using hsub.add (Int.ModEq.refl (r.index m : ℤ))
    have hlt : h.index m < RING_M := by
      have hc := coord_lt h m
      rwa [coord_eq_self_of_ge10 hm] at hc
    unfold Int.ModEq at hEq
    rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hw] at hEq
    exact Int.ofNat_inj.mp hEq

private theorem combRing_addM_modEq (a b : ℕ) :
    (combRing.addM a b : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD (RING_M : ℤ)] := by
  unfold GateC.PrimeRing3.addM Int.ModEq
  show (((a + b) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) = ((a : ℤ) + (b : ℤ)) % (RING_M : ℤ)
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add]

private theorem combRing_subM_modEq (a b : ℕ) :
    (combRing.subM a b : ℤ) ≡ (a : ℤ) - (b : ℤ) [ZMOD (RING_M : ℤ)] := by
  unfold GateC.PrimeRing3.subM Int.ModEq
  show (((a + (RING_M - b % RING_M)) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) =
    ((a : ℤ) - (b : ℤ)) % (RING_M : ℤ)
  rw [Int.natCast_emod, Int.emod_emod]
  have hle : b % RING_M ≤ RING_M := le_of_lt (Nat.mod_lt b (by decide))
  rw [Int.natCast_add, Int.natCast_sub hle, Int.natCast_emod]
  have hmod : ((a : ℤ) + ((RING_M : ℤ) - (b : ℤ) % (RING_M : ℤ))) ≡
      (a : ℤ) - (b : ℤ) [ZMOD (RING_M : ℤ)] := by
    have hM0 : (RING_M : ℤ) ≡ 0 [ZMOD (RING_M : ℤ)] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
    have hb0 : (b : ℤ) % (RING_M : ℤ) ≡ (b : ℤ) [ZMOD (RING_M : ℤ)] := Int.mod_modEq _ _
    have hstep := (Int.ModEq.refl (a : ℤ)).add (hM0.sub hb0)
    simpa only [zero_sub, ← sub_eq_add_neg] using hstep
  exact hmod

theorem prev_sibling_iff_delta (h r : Route) {l : ℕ} (hl : 9 ≤ l) :
    h.index (l + 1) = prev (l + 1) (r.sibling l) ↔
      delta h r (l + 1) = (if r.branch l then (-3 : ℤ) else 1) % (RING_M : ℤ) := by
  have hm : 10 ≤ l + 1 := by omega
  rw [index_eq_iff_delta_ring h r hm (prev_lt (l + 1) (r.sibling l))]
  have hp : (prev (l + 1) (r.sibling l) : ℤ) - (r.index (l + 1) : ℤ) ≡
      ((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) - (geom.X (l + 1) : ℤ) [ZMOD (RING_M : ℤ)] := by
    unfold prev
    rw [xC, ← xA]
    have hsub := (combRing_subM_modEq (r.sibling l) (geom.X (l + 1))).sub
      (Int.ModEq.refl (r.index (l + 1) : ℤ))
    have heq : (r.sibling l : ℤ) - (geom.X (l + 1) : ℤ) - (r.index (l + 1) : ℤ) =
        ((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) - (geom.X (l + 1) : ℤ) := by ring
    rwa [heq] at hsub
  have hsib : ((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) * (geom.Xinv (l + 1) : ℤ) ≡
      (if r.branch l then (-2 : ℤ) else 2) [ZMOD (RING_M : ℤ)] := by
    have hcs := coord_sibling_sub_index_modEq r l
    rw [coord_eq_self_of_ge10 hm, coord_eq_self_of_ge10 hm] at hcs
    have h1 := hcs.mul_right (geom.Xinv (l + 1) : ℤ)
    have h2 : ((if r.branch l then (-1 : ℤ) else 1) * (X l : ℤ)) * (geom.Xinv (l + 1) : ℤ) ≡
        (if r.branch l then (-2 : ℤ) else 2) [ZMOD (RING_M : ℤ)] := by
      rw [mul_assoc]
      cases r.branch l
      · simpa using x_mul_xinv_succ_modEq l
      · simpa using (x_mul_xinv_succ_modEq l).mul_left (-1 : ℤ)
    exact h1.trans h2
  have hgx : (geom.X (l + 1) : ℤ) * (geom.Xinv (l + 1) : ℤ) ≡ 1 [ZMOD (RING_M : ℤ)] := by
    rw [mul_comm]
    exact xinv_mul_x_modEq (l + 1)
  have hRHS : ((prev (l + 1) (r.sibling l) : ℤ) - (r.index (l + 1) : ℤ)) * (geom.Xinv (l + 1) : ℤ) ≡
      (if r.branch l then (-3 : ℤ) else 1) [ZMOD (RING_M : ℤ)] := by
    have hmul := hp.mul_right (geom.Xinv (l + 1) : ℤ)
    have hdist : (((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) - (geom.X (l + 1) : ℤ)) *
        (geom.Xinv (l + 1) : ℤ) =
        ((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) * (geom.Xinv (l + 1) : ℤ) -
        (geom.X (l + 1) : ℤ) * (geom.Xinv (l + 1) : ℤ) := by ring
    rw [hdist] at hmul
    have hcomb := hmul.trans (hsib.sub hgx)
    cases hb : r.branch l <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcomb ⊢ <;>
      simpa using hcomb
  change delta h r (l + 1) = _ ↔ delta h r (l + 1) = _
  rw [hRHS]

theorem jump_sibling_iff_delta (h r : Route) {l : ℕ} (hl : 9 ≤ l) :
    h.index (l + 1) = jump (l + 1) (r.sibling l) ↔
      delta h r (l + 1) = (if r.branch l then (-1 : ℤ) else 3) % (RING_M : ℤ) := by
  have hm : 10 ≤ l + 1 := by omega
  rw [index_eq_iff_delta_ring h r hm (jump_lt (l + 1) (r.sibling l))]
  have hj : (jump (l + 1) (r.sibling l) : ℤ) - (r.index (l + 1) : ℤ) ≡
      ((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) + (geom.X (l + 1) : ℤ) [ZMOD (RING_M : ℤ)] := by
    unfold jump
    rw [xC, ← xA]
    have hadd := (combRing_addM_modEq (r.sibling l) (geom.X (l + 1))).sub
      (Int.ModEq.refl (r.index (l + 1) : ℤ))
    have heq : (r.sibling l : ℤ) + (geom.X (l + 1) : ℤ) - (r.index (l + 1) : ℤ) =
        ((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) + (geom.X (l + 1) : ℤ) := by ring
    rwa [heq] at hadd
  have hsib : ((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) * (geom.Xinv (l + 1) : ℤ) ≡
      (if r.branch l then (-2 : ℤ) else 2) [ZMOD (RING_M : ℤ)] := by
    have hcs := coord_sibling_sub_index_modEq r l
    rw [coord_eq_self_of_ge10 hm, coord_eq_self_of_ge10 hm] at hcs
    have h1 := hcs.mul_right (geom.Xinv (l + 1) : ℤ)
    have h2 : ((if r.branch l then (-1 : ℤ) else 1) * (X l : ℤ)) * (geom.Xinv (l + 1) : ℤ) ≡
        (if r.branch l then (-2 : ℤ) else 2) [ZMOD (RING_M : ℤ)] := by
      rw [mul_assoc]
      cases r.branch l
      · simpa using x_mul_xinv_succ_modEq l
      · simpa using (x_mul_xinv_succ_modEq l).mul_left (-1 : ℤ)
    exact h1.trans h2
  have hgx : (geom.X (l + 1) : ℤ) * (geom.Xinv (l + 1) : ℤ) ≡ 1 [ZMOD (RING_M : ℤ)] := by
    rw [mul_comm]
    exact xinv_mul_x_modEq (l + 1)
  have hRHS : ((jump (l + 1) (r.sibling l) : ℤ) - (r.index (l + 1) : ℤ)) * (geom.Xinv (l + 1) : ℤ) ≡
      (if r.branch l then (-1 : ℤ) else 3) [ZMOD (RING_M : ℤ)] := by
    have hmul := hj.mul_right (geom.Xinv (l + 1) : ℤ)
    have hdist : (((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) + (geom.X (l + 1) : ℤ)) *
        (geom.Xinv (l + 1) : ℤ) =
        ((r.sibling l : ℤ) - (r.index (l + 1) : ℤ)) * (geom.Xinv (l + 1) : ℤ) +
        (geom.X (l + 1) : ℤ) * (geom.Xinv (l + 1) : ℤ) := by ring
    rw [hdist] at hmul
    have hcomb := hmul.trans (hsib.add hgx)
    cases hb : r.branch l <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcomb ⊢ <;>
      simpa using hcomb
  change delta h r (l + 1) = _ ↔ delta h r (l + 1) = _
  rw [hRHS]

/-- Exact `bothDirect` parent-to-`delta` characterization at `r.sibling l` (`9 ≤ l`):
one external parent is always at `δ = ±1` and the other is always at `δ = ±3`. -/
theorem bothDirect_delta_iff (h r : Route) {l : ℕ} (hl : 9 ≤ l) :
    (r.branch l = false →
      (h.index (l + 1) = prev (l + 1) (r.sibling l) ↔ delta h r (l + 1) = (1 : ℤ) % (RING_M : ℤ)) ∧
      (h.index (l + 1) = jump (l + 1) (r.sibling l) ↔ delta h r (l + 1) = (3 : ℤ) % (RING_M : ℤ))) ∧
    (r.branch l = true →
      (h.index (l + 1) = prev (l + 1) (r.sibling l) ↔ delta h r (l + 1) = (-3 : ℤ) % (RING_M : ℤ)) ∧
      (h.index (l + 1) = jump (l + 1) (r.sibling l) ↔ delta h r (l + 1) = (-1 : ℤ) % (RING_M : ℤ))) := by
  have hp := prev_sibling_iff_delta h r hl
  have hj := jump_sibling_iff_delta h r hl
  constructor
  · intro hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp hj
    exact ⟨hp, hj⟩
  · intro hb
    simp only [hb, ↓reduceIte] at hp hj
    exact ⟨hp, hj⟩

/-! ### 2. Exact Cooldown and Full-Horizon Upper Hazard for `±3` (`targets3`) -/

/-- Outer `bothDirect` combiner target residues `±3`. -/
def targets3 (y : ℤ) : Prop := y = 3 ∨ y = -3

/-- Wide reset offsets strictly away from `±3` (`±4` and `±6`). -/
def resetWide46 (u : ℤ) : Prop := (u = 4 ∨ u = -4) ∨ (u = 6 ∨ u = -6)

theorem targets3_imp_reset_true {u₀ : ℤ} (hu : targets3 u₀) : reset true u₀ :=
  Or.inl hu

theorem resetWide46_imp_reset_true {u₀ : ℤ} (hu : resetWide46 u₀) : reset true u₀ :=
  Or.inr hu

theorem advance_ne_of_hitCount_zero (h r : Route) {l₀ d : ℕ} {u₀ y : ℤ}
    (hz : geom.hitCount d u₀ (code (l₀ + 1) d r).val y = 0) :
    advance l₀ d u₀ h r ≠ y % (RING_M : ℤ) := by
  intro he
  have hpred := (advance_hit h r l₀ d u₀ y).mp he
  unfold GateA.PrimeRing.hitCount at hz
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hz
  exact hz (code (l₀ + 1) d h).val (List.mem_range.mpr (code (l₀ + 1) d h).isLt) hpred

theorem hitCount_cooldown_hit3_c2 {u y : ℤ} {d B : ℕ} (hd : d ≤ 9) (hB : B < 2 ^ d)
    (hu : reset false u) (hy : targets3 y) :
    geom.hitCount d u B y = 0 :=
  geom.zero_cooldown_pm2_and_outer d hd u hu B hB y (by unfold targets3 at hy; omega)

theorem hitCount_cooldown_hit3_wide {u y : ℤ} {d B : ℕ} (hd : d ≤ 8) (hB : B < 2 ^ d)
    (hu : reset true u) (hy : targets3 y) (h0 : d = 0 → u ≠ y) :
    geom.hitCount d u B y = 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    have hB0 : B = 0 := by omega
    subst hB0
    have hne : u ≠ y := h0 rfl
    rcases (show (u = 3 ∨ u = -3) ∨ (u = 4 ∨ u = -4) ∨ (u = 6 ∨ u = -6) from hu) with
      (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
      rcases hy with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · have hcond : (u = 4 ∨ u = -4) ∨ (u = 6 ∨ u = -6) ∨ (1 ≤ d ∧ (u = 3 ∨ u = -3)) := by
      rcases (show (u = 3 ∨ u = -3) ∨ (u = 4 ∨ u = -4) ∨ (u = 6 ∨ u = -6) from hu) with
        h | h | h
      · exact Or.inr (Or.inr ⟨by omega, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    exact geom.zero_cooldown_c4_outer d hd u hcond B hB y (by unfold targets3 at hy; omega)

theorem cooldown_hit3_c2 (h r : Route) {l₀ d : ℕ} (hd : d ≤ 9)
    {u₀ y : ℤ} (hu : reset false u₀) (hy : targets3 y) :
    advance l₀ d u₀ h r ≠ y % (RING_M : ℤ) :=
  advance_ne_of_hitCount_zero h r
    (hitCount_cooldown_hit3_c2 hd (code (l₀ + 1) d r).isLt hu hy)

theorem cooldown_hit3_c4 (h r : Route) {l₀ d : ℕ} (hd : d ≤ 8)
    {u₀ y : ℤ} (hu : resetWide46 u₀) (hy : targets3 y) :
    advance l₀ d u₀ h r ≠ y % (RING_M : ℤ) :=
  advance_ne_of_hitCount_zero h r
    (hitCount_cooldown_hit3_wide hd (code (l₀ + 1) d r).isLt (Or.inr hu) hy fun _ => by
      rcases hu with (rfl | rfl) | (rfl | rfl) <;> rcases hy with rfl | rfl <;> omega)

theorem cooldown_hit3_wide (h r : Route) {l₀ d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    {u₀ y : ℤ} (hu : reset true u₀) (hy : targets3 y) :
    advance l₀ d u₀ h r ≠ y % (RING_M : ℤ) :=
  advance_ne_of_hitCount_zero h r
    (hitCount_cooldown_hit3_wide hd8 (code (l₀ + 1) d r).isLt hu hy fun h0 => by omega)

/-- Unified cooldown exclusion for `±3` hits (`d ≤ 9` for `C2`, `d ≤ 8` for `C4` with `d = 0 → u₀ ≠ y`). -/
theorem cooldown_hit3 (h r : Route) {l₀ d : ℕ} {wide : Bool} {u₀ y : ℤ}
    (hu : reset wide u₀) (hy : targets3 y)
    (hd : d ≤ if wide then 8 else 9) (h0 : wide = true → d = 0 → u₀ ≠ y) :
    advance l₀ d u₀ h r ≠ y % (RING_M : ℤ) := by
  cases wide
  · exact cooldown_hit3_c2 h r hd hu hy
  · exact advance_ne_of_hitCount_zero h r
      (hitCount_cooldown_hit3_wide hd (code (l₀ + 1) d r).isLt hu hy (h0 rfl))

theorem hit_cap3 {wide : Bool} {u y : ℤ} (hu : reset wide u) (hy : targets3 y)
    (d B : ℕ) (hB : B < 2 ^ d) (h0 : wide = true → d = 0 → u ≠ y) :
    geom.hitCount d u B y ≤ hitCap wide d := by
  unfold hitCap
  by_cases hd : d ≤ if wide then 8 else 9
  · rw [if_pos hd]
    cases wide
    · exact (hitCount_cooldown_hit3_c2 hd hB hu hy).le
    · exact (hitCount_cooldown_hit3_wide hd hB hu hy (h0 rfl)).le
  · rw [if_neg hd]
    exact geom.exact_tail_bound ..

theorem raw_upper3 (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets3 y)
    (h0 : wide = true → d = 0 → u ≠ y) :
    Pr[atTarget p r l d u y | ranks] ≤ qE (cost wide d) := by
  unfold atTarget
  rw [advance_probability p r l d hl, cost, qE_div _ (Nat.two_pow_pos _),
    Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hit_cap3 hu hy _ _ (code (l + 1) d r).isLt h0)) _

/-! #### Local `pCard` probability bridge & tail bound for arbitrary target residue `y : ℤ` -/

private theorem probEvent_pathDraws_eq_pCard_qE (P : PathID → Prop) :
    Pr[P | pathDraws] = qE ((pCard P : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) := by
  have : DecidablePred P := Classical.decPred P
  rw [pCard_eq_card P]
  exact probEvent_pathDraws_eq_qE P

private theorem qE_le_qE_iff_rat {a b : ℚ} (hb : 0 ≤ b) : qE a ≤ qE b ↔ a ≤ b := by
  constructor
  · intro h
    have h' := (ENNReal.ofReal_le_ofReal_iff (p := (a : ℝ)) (q := (b : ℝ))
      (by exact_mod_cast hb)).mp h
    exact_mod_cast h'
  · exact qE_mono

private theorem pCard_atTargetPath_le_cost_t1 (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets y) :
    (pCard (atTargetPath p r l d u y) : ℚ) ≤ cost wide d * ((2 ^ 50 : ℕ) : ℚ) := by
  have h1 : Pr[atTargetPath p r l d u y | pathDraws] ≤ qE (cost wide d) := by
    rw [← probEvent_atTarget_eq_path]
    exact raw_upper p r hl hu hy
  rw [probEvent_pathDraws_eq_pCard_qE] at h1
  have h2 := (qE_le_qE_iff_rat (cost_nn wide d)).mp h1
  have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  exact (div_le_iff₀ h250).mp h2

theorem pCard_atTargetPath_le_cost3 (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets3 y)
    (h0 : wide = true → d = 0 → u ≠ y) :
    (pCard (atTargetPath p r l d u y) : ℚ) ≤ cost wide d * ((2 ^ 50 : ℕ) : ℚ) := by
  have h1 : Pr[atTargetPath p r l d u y | pathDraws] ≤ qE (cost wide d) := by
    rw [← probEvent_atTarget_eq_path]
    exact raw_upper3 p r hl hu hy h0
  rw [probEvent_pathDraws_eq_pCard_qE] at h1
  have h2 := (qE_le_qE_iff_rat (cost_nn wide d)).mp h1
  have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  exact (div_le_iff₀ h250).mp h2

theorem pCard_atTargetPath_le_cost_tail (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (h10 : 10 ≤ d) {wide : Bool} (u y : ℤ) :
    (pCard (atTargetPath p r l d u y) : ℚ) ≤ cost wide d * ((2 ^ 50 : ℕ) : ℚ) := by
  have h1 : Pr[atTargetPath p r l d u y | pathDraws] ≤ qE (cost wide d) := by
    rw [← probEvent_atTarget_eq_path]
    unfold atTarget
    have hhc : hitCap wide d = (2 ^ d + RING_M - 1) / RING_M := by
      unfold hitCap
      cases wide
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [if_neg (by omega)]
      · simp only [↓reduceIte]
        rw [if_neg (by omega)]
    rw [cost, hhc, qE_div _ (Nat.two_pow_pos _), Nat.cast_pow, Nat.cast_ofNat]
    exact (walk_sandwich p r l d hl u y).2
  rw [probEvent_pathDraws_eq_pCard_qE] at h1
  have h2 := (qE_le_qE_iff_rat (cost_nn wide d)).mp h1
  have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  exact (div_le_iff₀ h250).mp h2

private theorem pCard_atTargetPath_ge_floor_any (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (u y : ℤ) :
    floorRate d * ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard (atTargetPath p r l d u y) : ℚ) := by
  have h1 : qE (floorRate d) ≤ Pr[atTargetPath p r l d u y | pathDraws] := by
    rw [← probEvent_atTarget_eq_path, floorRate, qE_div _ (Nat.two_pow_pos _),
      Nat.cast_pow, Nat.cast_ofNat]
    exact (walk_sandwich p r l d hl u y).1
  rw [probEvent_pathDraws_eq_pCard_qE] at h1
  have h2 := (qE_le_qE_iff_rat (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp h1
  have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  exact (le_div_iff₀ h250).mp h2

private theorem reserve_eq_one_sub_sum_loc (wide : Bool) (n : ℕ) :
    reserve wide n + ∑ j ∈ Finset.range n, (cost wide j + cost wide j) = 1 := by
  induction n with
  | zero => simp [reserve]
  | succ n ih =>
    rw [Finset.sum_range_succ, reserve]
    linarith

private theorem reserve_20_ge_loc : ∀ w : Bool, (49 : ℚ) / 50 ≤ reserve w 20 := by
  decide +kernel

private theorem reserve_ge_tail_loc (wide : Bool) {d : ℕ} (hd : d < 49) :
    (95 : ℚ) / 100 ≤ reserve wide d := by
  by_cases h20 : d ≤ 20
  · have hsmall : ∀ w : Bool, ∀ k ≤ 20, (95 : ℚ) / 100 ≤ reserve w k := by decide +kernel
    exact hsmall wide d h20
  · have hstep : ∀ k, 20 ≤ k → k ≤ 48 →
        reserve wide 20 - ((k - 20 : ℕ) : ℚ) * (2 * (455 / 10 ^ 6)) ≤ reserve wide k := by
      intro k hk _
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hcm : cost wide m ≤ 455 / 10 ^ 6 := cost_le_tail hm
        have hrec : reserve wide (m + 1) = reserve wide m - (cost wide m + cost wide m) := rfl
        have hsub : ((m + 1 - 20 : ℕ) : ℚ) = ((m - 20 : ℕ) : ℚ) + 1 := by
          have : m + 1 - 20 = (m - 20) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        have hih := ih (by omega)
        rw [hrec, hsub]
        linarith
    have h1 := hstep d (by omega) (by omega)
    have h2 := reserve_20_ge_loc wide
    have h3 : ((d - 20 : ℕ) : ℚ) ≤ 28 := by exact_mod_cast (show d - 20 ≤ 28 by omega)
    nlinarith

private theorem pCard_alivePath_step_sub_loc (p : Pos) (r : Route) {l m d : ℕ}
    (_hmd : m ≤ d) (hl : l + d ≤ 49) {u : ℤ} {wide : Bool} (hu : reset wide u) :
    (pCard (alivePath p r l m u) : ℚ) - (pCard (alivePath p r l d u) : ℚ) ≤
      (∑ j ∈ Finset.Ico m d, (cost wide j + cost wide j)) * ((2 ^ 50 : ℕ) : ℚ) := by
  have hsub :
      pCard (alivePath p r l m u) ≤
        pCard (alivePath p r l d u) +
        ∑ j ∈ Finset.Ico m d,
          (pCard (atTargetPath p r l j u (-1)) + pCard (atTargetPath p r l j u 1)) := by
    have hcov :
        pFinset (alivePath p r l m u) ⊆
          pFinset (alivePath p r l d u) ∪
          (Finset.Ico m d).biUnion (fun j =>
            pFinset (atTargetPath p r l j u (-1)) ∪ pFinset (atTargetPath p r l j u 1)) := by
      intro a ha
      have ham : alivePath p r l m u a := mem_pFinset.mp ha
      rw [Finset.mem_union]
      by_cases had : alivePath p r l d u a
      · exact Or.inl (mem_pFinset.mpr had)
      · right
        unfold alivePath at had
        push Not at had
        obtain ⟨j, hj, hhit⟩ := had
        have hjm : m ≤ j := by
          by_contra hlt
          exact ham j (by omega) hhit
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hjm, hj⟩, ?_⟩
        rw [Finset.mem_union]
        exact hhit.imp mem_pFinset.mpr mem_pFinset.mpr
    simp only [pCard_def]
    calc (pFinset (alivePath p r l m u)).card
        ≤ (pFinset (alivePath p r l d u) ∪
            (Finset.Ico m d).biUnion (fun j =>
              pFinset (atTargetPath p r l j u (-1)) ∪
              pFinset (atTargetPath p r l j u 1))).card := Finset.card_le_card hcov
      _ ≤ (pFinset (alivePath p r l d u)).card +
            ((Finset.Ico m d).biUnion (fun j =>
              pFinset (atTargetPath p r l j u (-1)) ∪
              pFinset (atTargetPath p r l j u 1))).card := Finset.card_union_le _ _
      _ ≤ (pFinset (alivePath p r l d u)).card +
            ∑ j ∈ Finset.Ico m d,
              (pFinset (atTargetPath p r l j u (-1)) ∪
               pFinset (atTargetPath p r l j u 1)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (pFinset (alivePath p r l d u)).card +
            ∑ j ∈ Finset.Ico m d,
              ((pFinset (atTargetPath p r l j u (-1))).card +
               (pFinset (atTargetPath p r l j u 1)).card) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _) _
  have hq : (pCard (alivePath p r l m u) : ℚ) - (pCard (alivePath p r l d u) : ℚ) ≤
      ∑ j ∈ Finset.Ico m d,
        ((pCard (atTargetPath p r l j u (-1)) : ℚ) + (pCard (atTargetPath p r l j u 1) : ℚ)) := by
    have hq' : (pCard (alivePath p r l m u) : ℚ) ≤
        (pCard (alivePath p r l d u) : ℚ) +
        ∑ j ∈ Finset.Ico m d,
          ((pCard (atTargetPath p r l j u (-1)) : ℚ) + (pCard (atTargetPath p r l j u 1) : ℚ)) := by
      exact_mod_cast hsub
    linarith
  refine hq.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨_, hjd⟩ := Finset.mem_Ico.mp hj
  rw [add_mul]
  exact add_le_add
    (pCard_atTargetPath_le_cost_t1 p r (by omega) hu (Or.inl rfl))
    (pCard_atTargetPath_le_cost_t1 p r (by omega) hu (Or.inr rfl))

private theorem pCard_alivePath_ge_reserve_loc (p : Pos) (r : Route) {l d : ℕ}
    (hl : l + d ≤ 49) {u : ℤ} {wide : Bool} (hu : reset wide u) :
    reserve wide d * ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard (alivePath p r l d u) : ℚ) := by
  have h0 : pCard (alivePath p r l 0 u) = 2 ^ 50 :=
    pCard_univ fun _ j hj => (Nat.not_lt_zero j hj).elim
  have hsub := pCard_alivePath_step_sub_loc p r (Nat.zero_le d) hl hu
  rw [h0, Nat.Ico_zero_eq_range] at hsub
  have hres : reserve wide d = 1 - ∑ j ∈ Finset.range d, (cost wide j + cost wide j) := by
    linarith [reserve_eq_one_sub_sum_loc wide d]
  rw [hres, sub_mul, one_mul]
  linarith

private theorem atTargetPath_depends_prefix_loc (p : Pos) (r : Route) {l j : ℕ} (hl : l + j < 50)
    (u x : ℤ) {a b : PathID}
    (he : (splitPath (l + j + 1) (by omega) a).1 = (splitPath (l + j + 1) (by omega) b).1) :
    atTargetPath p r l j u x a ↔ atTargetPath p r l j u x b := by
  have hw : window (l + 1) j (pathOf p a) = window (l + 1) j (pathOf p b) := by
    funext i
    exact pathBit_depends_prefix p (l + j + 1) (by omega) he (by omega)
  simp only [atTargetPath, advance, hw]

private theorem alivePath_depends_prefix_loc (p : Pos) (r : Route) {l j : ℕ} (hl : l + j < 50)
    (u : ℤ) {a b : PathID}
    (he : (splitPath (l + j + 1) (by omega) a).1 = (splitPath (l + j + 1) (by omega) b).1) :
    alivePath p r l j u a ↔ alivePath p r l j u b := by
  refine forall_congr' fun k => forall_congr' fun hk => not_congr ?_
  have hw : window (l + 1) k (pathOf p a) = window (l + 1) k (pathOf p b) := by
    funext i
    exact pathBit_depends_prefix p (l + j + 1) (by omega) he (by omega)
  simp only [atTargetPath, advance, hw]

/-- Tail conditional upper hazard bound (`39 ≤ d < 49`) for ANY target residue `y : ℤ`
(including both `±1` and `±3`). -/
theorem conditional_hit_tail_pCard_any (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (h39 : 39 ≤ d) (h49 : d < 49) {u : ℤ} {wide : Bool} (hu : reset wide u) (y : ℤ) :
    (pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) ≤
      (pCard (alivePath p r l d u) : ℚ) * hFAR := by
  let m : ℕ := d - 17
  let F : Fin m → Bool → PathID → Prop := fun j b a =>
    alivePath p r l j.val u a ∧ atTargetPath p r l j.val u (if b then 1 else -1) a
  have hdisj : ∀ (j₁ j₂ : Fin m) (b₁ b₂ : Bool) (a : PathID),
      F j₁ b₁ a → F j₂ b₂ a → j₁ = j₂ ∧ b₁ = b₂ := by
    intro j₁ j₂ b₁ b₂ a h1 h2
    have hj : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hno := h2.1 j₁.val hlt
        have h1' := h1.2
        cases b₁
        · exact hno (Or.inl (by simpa using h1'))
        · exact hno (Or.inr (by simpa using h1'))
      · have hno := h1.1 j₂.val hgt
        have h2' := h2.2
        cases b₂
        · exact hno (Or.inl (by simpa using h2'))
        · exact hno (Or.inr (by simpa using h2'))
    subst hj
    refine ⟨rfl, ?_⟩
    by_contra hbn
    have h1' := h1.2
    have h2' := h2.2
    unfold atTargetPath at h1' h2'
    rw [h1'] at h2'
    cases b₁ <;> cases b₂
    · exact hbn rfl
    · exact absurd h2' (by decide)
    · exact absurd h2' (by decide)
    · exact hbn rfl
  have hunion : ∀ a : PathID,
      ¬ alivePath p r l m u a ↔ ∃ jb : Fin m × Bool, F jb.1 jb.2 a := by
    intro a
    constructor
    · intro hna
      unfold alivePath at hna
      push Not at hna
      let P : ℕ → Prop := fun k =>
        k < m ∧ (atTargetPath p r l k u (-1) a ∨ atTargetPath p r l k u 1 a)
      have hex : ∃ k, P k := hna
      classical
      let k₀ := Nat.find hex
      have hk₀ : P k₀ := Nat.find_spec hex
      have hmin : ∀ j < k₀, ¬ (atTargetPath p r l j u (-1) a ∨ atTargetPath p r l j u 1 a) := by
        intro j hj hhit
        exact Nat.find_min hex hj ⟨lt_trans hj hk₀.1, hhit⟩
      rcases hk₀.2 with hm1 | hp1
      · exact ⟨(⟨k₀, hk₀.1⟩, false), hmin, by simpa using hm1⟩
      · exact ⟨(⟨k₀, hk₀.1⟩, true), hmin, by simpa using hp1⟩
    · rintro ⟨⟨j, b⟩, _, hhit⟩ ha
      have hno := ha j.val j.isLt
      cases b
      · exact hno (Or.inl (by simpa using hhit))
      · exact hno (Or.inr (by simpa using hhit))
  have hcard_not_alive :
      pCard (fun a => ¬ alivePath p r l m u a) =
        ∑ jb : Fin m × Bool, pCard (F jb.1 jb.2) := by
    have heq : pFinset (fun a => ¬ alivePath p r l m u a) =
        Finset.univ.biUnion (fun jb : Fin m × Bool => pFinset (F jb.1 jb.2)) := by
      ext a
      simp only [mem_pFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, hunion]
    simp only [pCard_def]
    rw [heq, Finset.card_biUnion]
    intro jb1 _ jb2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨hj, hb⟩ := hdisj jb1.1 jb2.1 jb1.2 jb2.2 a (mem_pFinset.mp h1) (mem_pFinset.mp h2)
    exact hne (Prod.ext hj hb)
  have hcard_nah_m :
      pCard (fun a => ¬ alivePath p r l m u a ∧ atTargetPath p r l d u y a) =
        ∑ jb : Fin m × Bool,
          pCard (fun a => F jb.1 jb.2 a ∧ atTargetPath p r l d u y a) := by
    have heq : pFinset (fun a => ¬ alivePath p r l m u a ∧ atTargetPath p r l d u y a) =
        Finset.univ.biUnion (fun jb : Fin m × Bool =>
          pFinset (fun a : PathID => F jb.1 jb.2 a ∧ atTargetPath p r l d u y a)) := by
      ext a
      simp only [mem_pFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, hunion]
      exact ⟨fun ⟨⟨jb, hF⟩, hT⟩ => ⟨jb, hF, hT⟩, fun ⟨jb, hF, hT⟩ => ⟨⟨jb, hF⟩, hT⟩⟩
    simp only [pCard_def]
    rw [heq, Finset.card_biUnion]
    intro jb1 _ jb2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨hj, hb⟩ := hdisj jb1.1 jb2.1 jb1.2 jb2.2 a
      (mem_pFinset.mp h1).1 (mem_pFinset.mp h2).1
    exact hne (Prod.ext hj hb)
  have hterm_ge : ∀ jb : Fin m × Bool,
      ((59 : ℚ) / 131072) * (pCard (F jb.1 jb.2) : ℚ) ≤
        (pCard (fun a : PathID => F jb.1 jb.2 a ∧ atTargetPath p r l d u y a) : ℚ) := by
    intro ⟨j, b⟩
    let x : ℤ := if b then 1 else -1
    have hj_lt : l + j.val < 50 := by have := j.isLt; omega
    have hrem_ge : 17 ≤ d - j.val := by have := j.isLt; omega
    have hL : l + j.val + 1 ≤ 50 := by omega
    have heqv :
        pCard (fun a : PathID => F j b a ∧ atTargetPath p r l d u y a) =
        pCard (fun a : PathID => F j b a ∧ atTargetPath p r (l + j.val) (d - j.val) x y a) := by
      refine pCard_ext fun a => and_congr_right fun hF => ?_
      have hadv : advance l d u (pathOf p a) r =
          advance (l + j.val) (d - j.val) x (pathOf p a) r := by
        have hsum : j.val + (d - j.val) = d := by have := j.isLt; omega
        conv_lhs => rw [← hsum, advance_add]
        have hhit : advance l j.val u (pathOf p a) r = x % (RING_M : ℤ) := hF.2
        rw [hhit, advance_mod]
      simp only [atTargetPath, hadv]
    rw [heqv]
    have hmul_nat := pCard_splitPath_mul (l + j.val + 1) hL (F j b)
      (atTargetPath p r (l + j.val) (d - j.val) x y)
      (fun a1 a2 hab => and_congr
        (alivePath_depends_prefix_loc p r hj_lt u hab)
        (atTargetPath_depends_prefix_loc p r hj_lt u x hab))
      (fun a1 a2 hab => atTargetPath_depends_suffix p r (l + j.val + 1) hL hab le_rfl x y)
    have hmul_q :
        (pCard (fun a : PathID => F j b a ∧ atTargetPath p r (l + j.val) (d - j.val) x y a) : ℚ) *
          ((2 ^ 50 : ℕ) : ℚ) =
        (pCard (F j b) : ℚ) * (pCard (atTargetPath p r (l + j.val) (d - j.val) x y) : ℚ) := by
      exact_mod_cast hmul_nat
    have hfl : ((59 : ℚ) / 131072) * ((2 ^ 50 : ℕ) : ℚ) ≤
        (pCard (atTargetPath p r (l + j.val) (d - j.val) x y) : ℚ) :=
      (mul_le_mul_of_nonneg_right (floorRate_ge_cLo hrem_ge) (Nat.cast_nonneg _)).trans
        (pCard_atTargetPath_ge_floor_any p r (l := l + j.val) (d := d - j.val)
          (by have := j.isLt; omega) x y)
    have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
    have hprod :
        ((59 : ℚ) / 131072) * (pCard (F j b) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) ≤
        (pCard (fun a : PathID => F j b a ∧ atTargetPath p r (l + j.val) (d - j.val) x y a) : ℚ) *
          ((2 ^ 50 : ℕ) : ℚ) := by
      rw [hmul_q]
      calc ((59 : ℚ) / 131072) * (pCard (F j b) : ℚ) * ((2 ^ 50 : ℕ) : ℚ)
          = (pCard (F j b) : ℚ) * (((59 : ℚ) / 131072) * ((2 ^ 50 : ℕ) : ℚ)) := by ring
        _ ≤ (pCard (F j b) : ℚ) * (pCard (atTargetPath p r (l + j.val) (d - j.val) x y) : ℚ) :=
          mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_right hprod h250
  have hnah_ge :
      ((59 : ℚ) / 131072) * (((2 ^ 50 : ℕ) : ℚ) - (pCard (alivePath p r l m u) : ℚ)) ≤
      (pCard (fun a : PathID => ¬ alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) := by
    have hmono :
        pCard (fun a : PathID => ¬ alivePath p r l m u a ∧ atTargetPath p r l d u y a) ≤
        pCard (fun a : PathID => ¬ alivePath p r l d u a ∧ atTargetPath p r l d u y a) :=
      pCard_mono fun a ⟨hna, ht⟩ => ⟨fun had => hna fun j hj => had j (by omega), ht⟩
    have hcompl :
        pCard (alivePath p r l m u) + pCard (fun a : PathID => ¬ alivePath p r l m u a) = 2 ^ 50 := by
      have h := pCard_disj2 (fun _ : PathID => True) (alivePath p r l m u)
      have hT : pCard (fun _ : PathID => True) = 2 ^ 50 := pCard_univ fun _ => trivial
      have h1 : pCard (fun a : PathID => True ∧ alivePath p r l m u a) = pCard (alivePath p r l m u) :=
        pCard_ext fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩
      have h2 : pCard (fun a : PathID => True ∧ ¬ alivePath p r l m u a) =
          pCard (fun a : PathID => ¬ alivePath p r l m u a) :=
        pCard_ext fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩
      rw [hT, h1, h2] at h
      exact h.symm
    have hcompl_q :
        (pCard (fun a : PathID => ¬ alivePath p r l m u a) : ℚ) =
        ((2 ^ 50 : ℕ) : ℚ) - (pCard (alivePath p r l m u) : ℚ) := by
      have hq : (pCard (alivePath p r l m u) : ℚ) +
          (pCard (fun a : PathID => ¬ alivePath p r l m u a) : ℚ) = ((2 ^ 50 : ℕ) : ℚ) := by
        exact_mod_cast hcompl
      linarith
    have hsum_ge :
        ((59 : ℚ) / 131072) * (pCard (fun a : PathID => ¬ alivePath p r l m u a) : ℚ) ≤
        (pCard (fun a : PathID => ¬ alivePath p r l m u a ∧ atTargetPath p r l d u y a) : ℚ) := by
      rw [hcard_not_alive, hcard_nah_m, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun jb _ => hterm_ge jb
    rw [hcompl_q] at hsum_ge
    exact hsum_ge.trans (by exact_mod_cast hmono)
  have hpart_at :
      (pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) +
      (pCard (fun a => ¬ alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) =
      (pCard (atTargetPath p r l d u y) : ℚ) := by
    have hnat :
        pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) +
        pCard (fun a => ¬ alivePath p r l d u a ∧ atTargetPath p r l d u y a) =
        pCard (atTargetPath p r l d u y) := by
      have h := pCard_disj2 (atTargetPath p r l d u y) (alivePath p r l d u)
      have h1 : pCard (fun a => atTargetPath p r l d u y a ∧ alivePath p r l d u a) =
          pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) :=
        pCard_ext fun _ => and_comm
      have h2 : pCard (fun a => atTargetPath p r l d u y a ∧ ¬ alivePath p r l d u a) =
          pCard (fun a => ¬ alivePath p r l d u a ∧ atTargetPath p r l d u y a) :=
        pCard_ext fun _ => and_comm
      rw [h1, h2] at h
      exact h.symm
    exact_mod_cast hnat
  have hH_le : (pCard (atTargetPath p r l d u y) : ℚ) ≤
      (455 / 10 ^ 6) * ((2 ^ 50 : ℕ) : ℚ) :=
    (pCard_atTargetPath_le_cost_tail p r hl (by omega) (wide := wide) u y).trans
      (mul_le_mul_of_nonneg_right (cost_le_tail (by omega)) (by positivity))
  have hSm_le :
      (pCard (alivePath p r l m u) : ℚ) - (pCard (alivePath p r l d u) : ℚ) ≤
        (17 * (2 * (455 / 10 ^ 6))) * ((2 ^ 50 : ℕ) : ℚ) := by
    refine (pCard_alivePath_step_sub_loc p r (by omega) hl hu).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (∑ j ∈ Finset.Ico m d, (cost wide j + cost wide j))
        ≤ ∑ _j ∈ Finset.Ico m d, (2 * (455 / 10 ^ 6) : ℚ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj20 : 20 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
          have hc := cost_le_tail (wide := wide) hj20
          linarith
      _ = ((Finset.Ico m d).card : ℚ) * (2 * (455 / 10 ^ 6)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 17 * (2 * (455 / 10 ^ 6)) := by
          rw [Nat.card_Ico, show d - m = 17 by omega]; norm_num
  have hSd_ge : ((95 : ℚ) / 100) * ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard (alivePath p r l d u) : ℚ) :=
    (mul_le_mul_of_nonneg_right (reserve_ge_tail_loc wide h49) (by positivity)).trans
      (pCard_alivePath_ge_reserve_loc p r hl hu)
  have h250_nn : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
  unfold hFAR at *
  nlinarith

private theorem realHazard_eq_hFAR_of_ge15 {wide : Bool} {d : ℕ} (hd : 15 ≤ d) :
    Closure.rate (realHazard champHazardParams (age wide d)) = hFAR := by
  have hq : realHazard champHazardParams (age wide d) = champHazardParams.hFAR := by
    cases wide <;> simp only [age, realHazard, Bool.false_eq_true, ↓reduceIte]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [hq, hFAR_eq_champ]

/-- Unconditioned full-horizon (`d < 49`) conditional upper hazard bound for `±3` hits. -/
theorem conditional_hit3_pCard_uncond (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (h49 : d < 49) {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets3 y)
    (h0 : wide = true → d = 0 → u ≠ y) :
    (pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) ≤
      (pCard (alivePath p r l d u) : ℚ) *
        Closure.rate (realHazard champHazardParams (age wide d)) := by
  by_cases h39 : d < 39
  · obtain ⟨_, _, hcost⟩ := age_bound wide d h39
    have h1 : (pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) ≤
        (pCard (atTargetPath p r l d u y) : ℚ) := by
      exact_mod_cast pCard_mono (P := fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a)
        (Q := atTargetPath p r l d u y) fun _ h => h.2
    have h2 := pCard_atTargetPath_le_cost3 p r hl hu hy h0
    have h3 := pCard_alivePath_ge_reserve_loc p r hl hu
    have hr_nn : 0 ≤ Closure.rate (realHazard champHazardParams (age wide d)) :=
      (pwLoQ_rate_nonneg d).trans (rate_mono (pwLoQ_le_realHazard wide d))
    have h250_nn : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
    calc (pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ)
        ≤ (pCard (atTargetPath p r l d u y) : ℚ) := h1
      _ ≤ cost wide d * ((2 ^ 50 : ℕ) : ℚ) := h2
      _ ≤ (reserve wide d * Closure.rate (realHazard champHazardParams (age wide d))) *
            ((2 ^ 50 : ℕ) : ℚ) := mul_le_mul_of_nonneg_right hcost h250_nn
      _ = (reserve wide d * ((2 ^ 50 : ℕ) : ℚ)) *
            Closure.rate (realHazard champHazardParams (age wide d)) := by ring
      _ ≤ (pCard (alivePath p r l d u) : ℚ) *
            Closure.rate (realHazard champHazardParams (age wide d)) :=
          mul_le_mul_of_nonneg_right h3 hr_nn
  · rw [realHazard_eq_hFAR_of_ge15 (by omega)]
    exact conditional_hit_tail_pCard_any p r hl (by omega) h49 hu y

/-- Full-horizon (`d < 49`) conditional upper hazard bound for `±3` hits given any `(l₀ + 1)`-bit
prefix event `E` establishing `delta (pathOf p a) r l₀ = u₀ % RING_M`. -/
theorem conditional_hit3_pCard_all (p : Pos) (r : Route) {l₀ d : ℕ}
    (hl : l₀ + d ≤ 49) (h49 : d < 49) {wide : Bool} {u₀ y : ℤ}
    (hu : reset wide u₀) (hy : targets3 y) (h0 : wide = true → d = 0 → u₀ ≠ y)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ)) :
    (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧
        delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) : ℚ) ≤
      (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a) : ℚ) *
        Closure.rate (realHazard champHazardParams (age wide d)) := by
  have hL : l₀ + 1 ≤ 50 := by omega
  have heqv :
      pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧
          delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) =
      pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧ atTargetPath p r l₀ d u₀ y a) := by
    refine pCard_ext fun a => and_congr_right fun hEa => and_congr_right fun _ => ?_
    have hadv : advance l₀ d u₀ (pathOf p a) r = delta (pathOf p a) r (l₀ + d) := by
      rw [← advance_mod, ← hEdel a hEa, advance_eq]
    simp only [atTargetPath, hadv]
  rw [heqv]
  have h1 := pCard_splitPath_mul (l₀ + 1) hL E (alivePath p r l₀ d u₀) hEpre
    (fun a b hab => alivePath_depends_suffix p r (l₀ + 1) hL hab le_rfl u₀)
  have h2 := pCard_splitPath_mul (l₀ + 1) hL E
    (fun a => alivePath p r l₀ d u₀ a ∧ atTargetPath p r l₀ d u₀ y a) hEpre
    (fun a b hab => and_congr
      (alivePath_depends_suffix p r (l₀ + 1) hL hab le_rfl u₀)
      (atTargetPath_depends_suffix p r (l₀ + 1) hL hab le_rfl u₀ y))
  have h1q : (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
      (pCard E : ℚ) * (pCard (alivePath p r l₀ d u₀) : ℚ) := by
    exact_mod_cast h1
  have h2q : (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧ atTargetPath p r l₀ d u₀ y a) : ℚ) *
      ((2 ^ 50 : ℕ) : ℚ) =
      (pCard E : ℚ) * (pCard (fun a => alivePath p r l₀ d u₀ a ∧ atTargetPath p r l₀ d u₀ y a) : ℚ) := by
    exact_mod_cast h2
  have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  have huncond := conditional_hit3_pCard_uncond p r hl h49 hu hy h0
  have hprod :
      (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧ atTargetPath p r l₀ d u₀ y a) : ℚ) *
        ((2 ^ 50 : ℕ) : ℚ) ≤
      ((pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a) : ℚ) *
        Closure.rate (realHazard champHazardParams (age wide d))) * ((2 ^ 50 : ℕ) : ℚ) := by
    rw [h2q]
    calc (pCard E : ℚ) *
            (pCard (fun a => alivePath p r l₀ d u₀ a ∧ atTargetPath p r l₀ d u₀ y a) : ℚ)
        ≤ (pCard E : ℚ) *
            ((pCard (alivePath p r l₀ d u₀) : ℚ) *
              Closure.rate (realHazard champHazardParams (age wide d))) :=
          mul_le_mul_of_nonneg_left huncond (Nat.cast_nonneg _)
      _ = ((pCard E : ℚ) * (pCard (alivePath p r l₀ d u₀) : ℚ)) *
            Closure.rate (realHazard champHazardParams (age wide d)) := by ring
      _ = ((pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ)) *
            Closure.rate (realHazard champHazardParams (age wide d)) := by rw [← h1q]
      _ = ((pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a) : ℚ) *
            Closure.rate (realHazard champHazardParams (age wide d))) * ((2 ^ 50 : ℕ) : ℚ) := by
          ring
  exact le_of_mul_le_mul_right hprod h250

/-- Specialization of `conditional_hit3_pCard_all` to `wide = false` (`u₀ = ±2`, all `0 ≤ d < 49`). -/
theorem conditional_hit3_pCard_c2 (p : Pos) (r : Route) {l₀ d : ℕ}
    (hl : l₀ + d ≤ 49) (h49 : d < 49) {u₀ y : ℤ}
    (hu : reset false u₀) (hy : targets3 y)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ)) :
    (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧
        delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) : ℚ) ≤
      (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a) : ℚ) *
        Closure.rate (realHazard champHazardParams (.rC2 d)) :=
  conditional_hit3_pCard_all p r hl h49 (wide := false) hu hy (fun h => by cases h) E hEpre hEdel

/-- Specialization of `conditional_hit3_pCard_all` to the tail `39 ≤ d < 49` (`hFAR`). -/
theorem conditional_hit3_pCard_tail (p : Pos) (r : Route) {l₀ d : ℕ}
    (hl : l₀ + d ≤ 49) (h39 : 39 ≤ d) (h49 : d < 49) {wide : Bool} {u₀ y : ℤ}
    (hu : reset wide u₀) (hy : targets3 y)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ)) :
    (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧
        delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) : ℚ) ≤
      (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a) : ℚ) * hFAR := by
  have h := conditional_hit3_pCard_all p r hl h49 hu hy (fun _ hd0 => by omega) E hEpre hEdel
  rwa [realHazard_eq_hFAR_of_ge15 (by omega)] at h

/-! ### 3. Exact Future Domination for `u₀ = ±3` (`reset3`) and `δ = ±1` (`pJoin` / `other`) -/

/-- Exact cooldown for `u₀ = ±3` against `±1` hits (`d ≤ 8`). -/
theorem reset3_cooldown (h r : Route) {l₀ d : ℕ} (hd : d ≤ 8)
    {u₀ y : ℤ} (hu : targets3 u₀) (hy : targets y) :
    advance l₀ d u₀ h r ≠ y % (RING_M : ℤ) :=
  advance_ne_of_hitCount_zero h r
    (geom.zero_cooldown_pm3 d hd u₀ hu (code (l₀ + 1) d r).val (code (l₀ + 1) d r).isLt y
      (by unfold targets at hy; omega))

/-- For `u₀ = ±3`, `alivePath` holds unconditionally for all `d ≤ 9` (every `j < d` has `j ≤ 8`). -/
theorem reset3_alive_le_9 (p : Pos) (r : Route) {l₀ d : ℕ} (hd : d ≤ 9)
    {u₀ : ℤ} (hu : targets3 u₀) (a : PathID) :
    alivePath p r l₀ d u₀ a := by
  intro j hj hhit
  rcases hhit with hm1 | hp1
  · exact reset3_cooldown (pathOf p a) r (by omega) hu (Or.inl rfl) hm1
  · exact reset3_cooldown (pathOf p a) r (by omega) hu (Or.inr rfl) hp1

/-- Full-horizon two-sided hazard sandwich for `u₀ = ±3` (inherits `wide = true` directly). -/
theorem reset3_sandwich_pCard_all (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 49) {u₀ y : ℤ} (hu : targets3 u₀) (hy : targets y) :
    ∃ z : ℚ,
      (pCard (fun a => alivePath p r l d u₀ a ∧ atTargetPath p r l d u₀ y a) : ℚ) =
        (pCard (alivePath p r l d u₀) : ℚ) * z ∧
      Closure.rate (pwLoQ d) ≤ z ∧
      z ≤ Closure.rate (realHazard champHazardParams (.rC4 d)) :=
  pwLo_sandwich_pCard_all p r hl hD (wide := true) (targets3_imp_reset_true hu) hy

/-- Prefix-conditioned full-horizon two-sided hazard sandwich for `u₀ = ±3`. -/
theorem conditional_reset3_sandwich_pCard_all (p : Pos) (r : Route) {l₀ d : ℕ}
    (hl : l₀ + d ≤ 49) (hD : d < 49) {u₀ y : ℤ} (hu : targets3 u₀) (hy : targets y)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ)) :
    ∃ z : ℚ,
      (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧
          delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) : ℚ) =
        (pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a) : ℚ) * z ∧
      Closure.rate (pwLoQ d) ≤ z ∧
      z ≤ Closure.rate (realHazard champHazardParams (.rC4 d)) :=
  conditional_pwLo_sandwich_pCard_all p r hl hD (wide := true)
    (targets3_imp_reset_true hu) hy E hEpre hEdel

/-- Exact dominating `StepState` for a `u₀ = ±3` (wide `d = 0`) reset at intra-block offset `u`.
At `u > 0`, `.C4_0` dominates directly (`endState .C4_0 = .C4_1` enters Block 1 at `d = 5 - u ≤ 4`).
At `u = 0`, `.ofR .C4_1` is required because `d = 9` lands at `u = 4` of Block 1 (`realHazard (.rC4 9) = hMAX > 0`),
and `.ofR .C4_1` transitions at `u = 4` (`d = 4`) into `.ofR .C4_2` (`collapseEval hMAX`) for Block 1 (`d = 5..9`). -/
def reset3State (u : Fin 5) : StepState :=
  if u.val = 0 then .ofR .C4_1 else .C4_0

theorem reset3State_uOf_succ (l : ℕ) :
    reset3State (uOf (l + 1)) = nextStepState (uOf l) .C4_0 := by
  have hmod : l % 5 = 0 ∨ l % 5 = 1 ∨ l % 5 = 2 ∨ l % 5 = 3 ∨ l % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h <;>
    simp [reset3State, uOf, nextStepState, endState, Nat.add_mod, h]

theorem offDom_reset3 (u : Fin 5) : offDom true 0 u (reset3State u) := by
  fin_cases u <;> simp [reset3State, offDom]

theorem stepLe_reset3State_max (u : Fin 5) : StepLe (reset3State u) (.ofR .MAX) := by
  fin_cases u
  · exact rstateLe_c41_max
  · exact stepLe_c40_max
  · exact stepLe_c40_max
  · exact stepLe_c40_max
  · exact stepLe_c40_max

theorem stepLe_reset3State_onP (u : Fin 5) : StepLe (reset3State u) (.ofR .ON_P) :=
  stepLe_trans (stepLe_reset3State_max u) rstateLe_max_onP

/-- Exact single-donor future domination from `delta = ±3` at ANY layer `l₀ ≤ 49`,
using `reset3State (uOf l₀)` (`= .C4_0` when `l₀ % 5 ≠ 0`, `= .ofR .C4_1` when `l₀ % 5 = 0`). -/
theorem single_layer_dom_reset3 (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + rem = 49)
    {u₀ : ℤ} (hu₀ : targets3 u₀)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a l₀ rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval rem (uOf l₀) (reset3State (uOf l₀)) (fun tr stF => G tr (isOn stF)) := by
  have hdom := single_layer_dom_off_pSum p r (l₀ := l₀) (l := l₀) (rem := rem)
    le_rfl hl (wide := true) (u₀ := u₀) (targets3_imp_reset_true hu₀)
    E hEpre hEdel (reset3State (uOf l₀)) (by simpa only [Nat.sub_self] using offDom_reset3 (uOf l₀))
    G hG
  have heqv : ∀ a : PathID, (E a ∧ alivePath p r l₀ (l₀ - l₀) u₀ a) ↔ E a := by
    intro a
    simp only [Nat.sub_self, and_iff_left_iff_imp]
    intro _ j hj
    exact (Nat.not_lt_zero j hj).elim
  rw [pSum_ext _ heqv, pCard_ext heqv] at hdom
  exact hdom

/-- Interior-block specialization of `single_layer_dom_reset3` (`l₀ % 5 ≠ 0`, state `.C4_0`). -/
theorem single_layer_dom_reset3_c40 (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + rem = 49)
    (hu_ne : l₀ % 5 ≠ 0) {u₀ : ℤ} (hu₀ : targets3 u₀)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a l₀ rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval rem (uOf l₀) .C4_0 (fun tr stF => G tr (isOn stF)) := by
  have hst : reset3State (uOf l₀) = .C4_0 := by
    simp [reset3State, uOf, hu_ne]
  have h := single_layer_dom_reset3 p r hl hu₀ E hEpre hEdel G hG
  rwa [hst] at h

/-- Block-start specialization of `single_layer_dom_reset3` (`l₀ % 5 = 0`, state `.ofR .C4_1`). -/
theorem single_layer_dom_reset3_c41 (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + rem = 49)
    (hu_eq : l₀ % 5 = 0) {u₀ : ℤ} (hu₀ : targets3 u₀)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a l₀ rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval rem (uOf l₀) (.ofR .C4_1) (fun tr stF => G tr (isOn stF)) := by
  have hst : reset3State (uOf l₀) = .ofR .C4_1 := by
    simp [reset3State, uOf, hu_eq]
  have h := single_layer_dom_reset3 p r hl hu₀ E hEpre hEdel G hG
  rwa [hst] at h

/-- Successor-layer form of `single_layer_dom_reset3` at `l₀ = l + 1` (for `bothDirect` at `r.sibling l`),
giving `nextStepState (uOf l) .C4_0` uniformly for ALL `l < 49`. -/
theorem single_layer_dom_reset3_succ (p : Pos) (r : Route) {l rem : ℕ} (hl : l + 1 + rem = 49)
    {u₀ : ℤ} (hu₀ : targets3 u₀)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l + 2) (by omega) a).1 = (splitPath (l + 2) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r (l + 1) = u₀ % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a (l + 1) rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval rem (uOf (l + 1)) (nextStepState (uOf l) .C4_0)
          (fun tr stF => G tr (isOn stF)) := by
  have h := single_layer_dom_reset3 p r hl hu₀ E hEpre hEdel G hG
  rwa [reset3State_uOf_succ l] at h

/-- Coarse `.ofR .MAX` upper bound for `u₀ = ±3` at any layer `l₀ ≤ 49`. -/
theorem single_layer_dom_reset3_max (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + rem = 49)
    {u₀ : ℤ} (hu₀ : targets3 u₀)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a l₀ rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval rem (uOf l₀) (.ofR .MAX) (fun tr stF => G tr (isOn stF)) := by
  refine (single_layer_dom_reset3 p r hl hu₀ E hEpre hEdel G hG).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact chainEval_mono rem (uOf l₀) (fun tr stF => G tr (isOn stF))
    (stepLe_reset3State_max (uOf l₀))
    fun t1 t2 st1 st2 ht hst => hG.2 t1 t2 _ _ ht (isOn_mono hst)

/-- Coarse `.ofR .ON_P` upper bound for `u₀ = ±3` at any layer `l₀ ≤ 49`. -/
theorem single_layer_dom_reset3_onP (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + rem = 49)
    {u₀ : ℤ} (hu₀ : targets3 u₀)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a l₀ rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval rem (uOf l₀) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by
  refine (single_layer_dom_reset3 p r hl hu₀ E hEpre hEdel G hG).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact chainEval_mono rem (uOf l₀) (fun tr stF => G tr (isOn stF))
    (stepLe_reset3State_onP (uOf l₀))
    fun t1 t2 st1 st2 ht hst => hG.2 t1 t2 _ _ ht (isOn_mono hst)

/-! #### Exact `δ = ±1` (`pJoin` and `other`) single-donor future domination -/

private theorem pJoin_same_delta_loc (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ))
    (hb : h.branch l = r.branch l) :
    delta h r (l + 1) = (if r.branch l then (2 : ℤ) else -2) % (RING_M : ℤ) := by
  rw [delta_step, hd, bits, bits, hb]
  cases ha : r.branch l
  · simp only [bit, Bool.toNat_false, GateA.PrimeRing.pJoin, Bool.false_eq_true, ↓reduceIte]
    decide +kernel
  · simp only [bit, Bool.toNat_true, GateA.PrimeRing.pJoin, ↓reduceIte]
    decide +kernel

private theorem other_same_delta_loc (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
    (hb : h.branch l = r.branch l) :
    delta h r (l + 1) = (if r.branch l then (-2 : ℤ) else 2) % (RING_M : ℤ) := by
  rw [delta_step, hd, bits, bits, hb]
  cases ha : r.branch l
  · simp only [bit, Bool.not_false, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin,
      Bool.false_eq_true, ↓reduceIte]
    decide +kernel
  · simp only [bit, Bool.not_true, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin,
      ↓reduceIte]
    decide +kernel

private theorem other_diff_delta_loc (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
    (hb : h.branch l ≠ r.branch l) :
    delta h r (l + 1) = (if r.branch l then (-4 : ℤ) else 4) % (RING_M : ℤ) := by
  rw [delta_step, hd, bits, bits]
  cases ha : r.branch l <;> cases hc : h.branch l
  · exact (hb (hc.trans ha.symm)).elim
  · simp only [bit, Bool.not_false, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin,
      Bool.false_eq_true, ↓reduceIte]
    decide +kernel
  · simp only [bit, Bool.not_true, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin,
      ↓reduceIte]
    decide +kernel
  · exact (hb (hc.trans ha.symm)).elim

private theorem reset_ite_pm2_loc (b : Bool) : reset false (if b then (-2 : ℤ) else 2) := by
  cases b <;> simp [reset]

private theorem reset_ite_mp2_loc (b : Bool) : reset false (if b then (2 : ℤ) else -2) := by
  cases b <;> simp [reset]

private theorem reset_ite_pm4_loc (b : Bool) : reset true (if b then (-4 : ℤ) else 4) := by
  cases b <;> simp [reset]

private theorem prefix_mono_succ {l : ℕ} (hl : l + 2 ≤ 50) (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
      (E a ↔ E b)) :
    ∀ a b, (splitPath (l + 2) hl a).1 = (splitPath (l + 2) hl b).1 → (E a ↔ E b) := by
  intro a b hab
  apply hEpre
  apply Fin.ext
  have hv : a.val % 2 ^ (l + 2) = b.val % 2 ^ (l + 2) := congrArg Fin.val hab
  have hdiv : 2 ^ (l + 1) ∣ 2 ^ (l + 2) := ⟨2, by rw [pow_succ]⟩
  calc a.val % 2 ^ (l + 1) = (a.val % 2 ^ (l + 2)) % 2 ^ (l + 1) :=
        (Nat.mod_mod_of_dvd a.val hdiv).symm
    _ = (b.val % 2 ^ (l + 2)) % 2 ^ (l + 1) := by rw [hv]
    _ = b.val % 2 ^ (l + 1) := Nat.mod_mod_of_dvd b.val hdiv

private theorem branch_depends_prefix_succ (p : Pos) {l : ℕ} (hl : l < 49) {a b : PathID}
    (hab : (splitPath (l + 2) (by omega) a).1 = (splitPath (l + 2) (by omega) b).1) :
    (pathOf p a).branch l = (pathOf p b).branch l :=
  pathOf_branch_depends_prefix p (l + 2) (by omega) hab (by omega)

/-- Exact single-donor future domination from the rejoin side `delta = pJoin (bits r l₀) % RING_M`. -/
theorem single_layer_dom_pJoin (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + (rem + 1) = 49)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = GateA.PrimeRing.pJoin (bits r l₀) % (RING_M : ℤ))
    (G : (Fin (rem + 1) → Bool × Bool) → Bool → ℚ) (hG : MonoG (rem + 1) G) :
    pSum E (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
      (pCard E : ℚ) *
        ((1 / 2 : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (.ofR .ON_0))
            (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) +
         (1 / 2 : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (bktOf (uOf l₀)))
            (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF))) := by
  have hl49 : l₀ < 49 := by omega
  have hrem : (l₀ + 1) + rem = 49 := by omega
  let Ediff : PathID → Prop := fun a => E a ∧ (pathOf p a).branch l₀ = !(r.branch l₀)
  let Esame : PathID → Prop := fun a => E a ∧ (pathOf p a).branch l₀ = r.branch l₀
  have hpart : pSum E (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) =
      pSum Esame (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) +
      pSum Ediff (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) := by
    have hd := pSum_disj2 E (fun a => (pathOf p a).branch l₀ = r.branch l₀)
      (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a))
    rw [hd]
    congr 1
    exact pSum_ext _ fun a => and_congr_right fun _ => by
      cases (pathOf p a).branch l₀ <;> cases r.branch l₀ <;> simp
  have hcard_same : (pCard Esame : ℚ) = (1 / 2 : ℚ) * (pCard E : ℚ) :=
    split_half_branch_pCard p hl49 (r.branch l₀) E hEpre
  have hcard_diff : (pCard Ediff : ℚ) = (1 / 2 : ℚ) * (pCard E : ℚ) :=
    split_half_branch_pCard p hl49 (!(r.branch l₀)) E hEpre
  have hEpre2 := prefix_mono_succ (by omega : l₀ + 2 ≤ 50) E hEpre
  have hEdiff_pre : ∀ a b, (splitPath (l₀ + 2) (by omega) a).1 = (splitPath (l₀ + 2) (by omega) b).1 →
      (Ediff a ↔ Ediff b) := fun a b hab =>
    and_congr (hEpre2 a b hab) (by rw [branch_depends_prefix_succ p hl49 hab])
  have hEsame_pre : ∀ a b, (splitPath (l₀ + 2) (by omega) a).1 = (splitPath (l₀ + 2) (by omega) b).1 →
      (Esame a ↔ Esame b) := fun a b hab =>
    and_congr (hEpre2 a b hab) (by rw [branch_depends_prefix_succ p hl49 hab])
  have hdiff_le :
      pSum Ediff (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
        (pCard Ediff : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (.ofR .ON_0))
            (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) := by
    have hstep : ∀ a, Ediff a → stepMask p r a l₀ = (false, false) := by
      intro a ⟨hEa, hba⟩
      have hne : (pathOf p a).branch l₀ ≠ r.branch l₀ := by
        rw [hba]; cases r.branch l₀ <;> decide
      have hpj := off_step_pJoin_diff (pathOf p a) r l₀ (hEdel a hEa) hne
      simp [stepMask, hpj.2.1, hpj.2.2]
    have hcongr : pSum Ediff (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) =
        pSum Ediff (fun a => G (Fin.cons (false, false) (remTrace p r a (l₀ + 1) rem))
          (termOn p r a)) :=
      pSum_congr fun a ha => by rw [remTrace_succ, hstep a ha]
    rw [hcongr]
    have hEdiff_on : ∀ a, Ediff a → delta (pathOf p a) r (l₀ + 1) = 0 := by
      intro a ⟨hEa, hba⟩
      have hne : (pathOf p a).branch l₀ ≠ r.branch l₀ := by
        rw [hba]; cases r.branch l₀ <;> decide
      exact (delta_zero (pathOf p a) r (l₀ + 1)).mpr
        (off_step_pJoin_diff (pathOf p a) r l₀ (hEdel a hEa) hne).1
    have hdom := single_layer_dom_on_pSum p r hrem Ediff hEdiff_pre hEdiff_on
      (fun rest b => G (Fin.cons (false, false) rest) b) (monoG_cons hG false false)
    have hns : nextStepState (uOf l₀) (.ofR .ON_0) = .ofR .ON_0 := by
      unfold nextStepState; split <;> rfl
    rwa [← nextU_uOf l₀, ← hns] at hdom
  have hsame_le :
      pSum Esame (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
        (pCard Esame : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (bktOf (uOf l₀)))
            (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) := by
    have hstep : ∀ a, Esame a → stepMask p r a l₀ = (false, false) := by
      intro a ⟨hEa, hba⟩
      have hpj := off_step_pJoin_same (pathOf p a) r l₀ (hEdel a hEa) hba
      simp [stepMask, hpj.2.1, hpj.2.2.1]
    have hcongr : pSum Esame (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) =
        pSum Esame (fun a => G (Fin.cons (false, false) (remTrace p r a (l₀ + 1) rem))
          (termOn p r a)) :=
      pSum_congr fun a ha => by rw [remTrace_succ, hstep a ha]
    rw [hcongr]
    let u₁ : ℤ := if r.branch l₀ then 2 else -2
    have hEsame_del : ∀ a, Esame a → delta (pathOf p a) r (l₀ + 1) = u₁ % (RING_M : ℤ) :=
      fun a ⟨hEa, hba⟩ => pJoin_same_delta_loc (pathOf p a) r l₀ (hEdel a hEa) hba
    have hdom := single_layer_dom_off_pSum p r (l₀ := l₀ + 1) (l := l₀ + 1) (rem := rem)
      le_rfl hrem (wide := false) (u₀ := u₁) (reset_ite_mp2_loc (r.branch l₀))
      Esame hEsame_pre hEsame_del (nextStepState (uOf l₀) (bktOf (uOf l₀)))
      (by simpa only [Nat.sub_self, ← nextU_uOf l₀] using offDom_reset_c2 (uOf l₀))
      (fun rest b => G (Fin.cons (false, false) rest) b) (monoG_cons hG false false)
    have heqv : ∀ a : PathID, (Esame a ∧ alivePath p r (l₀ + 1) (l₀ + 1 - (l₀ + 1)) u₁ a) ↔ Esame a := by
      intro a
      simp only [Nat.sub_self, and_iff_left_iff_imp]
      intro _ j hj
      exact (Nat.not_lt_zero j hj).elim
    rw [pSum_ext _ heqv, pCard_ext heqv, ← nextU_uOf l₀] at hdom
    exact hdom
  rw [hpart]
  calc pSum Esame (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) +
          pSum Ediff (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a))
      ≤ (pCard Esame : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (bktOf (uOf l₀)))
            (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) +
        (pCard Ediff : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (.ofR .ON_0))
            (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) :=
        add_le_add hsame_le hdiff_le
    _ = (pCard E : ℚ) *
          ((1 / 2 : ℚ) *
            chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (.ofR .ON_0))
              (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) +
           (1 / 2 : ℚ) *
            chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (bktOf (uOf l₀)))
              (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF))) := by
        rw [hcard_same, hcard_diff]; ring

/-- Exact single-donor future domination from the sibling side `delta = pJoin (bit (!r.branch l₀)) % RING_M`. -/
theorem single_layer_dom_other (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + (rem + 1) = 49)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = GateA.PrimeRing.pJoin (bit (!r.branch l₀)) % (RING_M : ℤ))
    (G : (Fin (rem + 1) → Bool × Bool) → Bool → ℚ) (hG : MonoG (rem + 1) G) :
    pSum E (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
      (pCard E : ℚ) *
        ((1 / 2 : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (bktOf (uOf l₀)))
            (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) +
         (1 / 2 : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) .C4_0)
            (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF))) := by
  have hl49 : l₀ < 49 := by omega
  have hrem : (l₀ + 1) + rem = 49 := by omega
  let Ediff : PathID → Prop := fun a => E a ∧ (pathOf p a).branch l₀ = !(r.branch l₀)
  let Esame : PathID → Prop := fun a => E a ∧ (pathOf p a).branch l₀ = r.branch l₀
  have hpart : pSum E (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) =
      pSum Esame (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) +
      pSum Ediff (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) := by
    have hd := pSum_disj2 E (fun a => (pathOf p a).branch l₀ = r.branch l₀)
      (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a))
    rw [hd]
    congr 1
    exact pSum_ext _ fun a => and_congr_right fun _ => by
      cases (pathOf p a).branch l₀ <;> cases r.branch l₀ <;> simp
  have hcard_same : (pCard Esame : ℚ) = (1 / 2 : ℚ) * (pCard E : ℚ) :=
    split_half_branch_pCard p hl49 (r.branch l₀) E hEpre
  have hcard_diff : (pCard Ediff : ℚ) = (1 / 2 : ℚ) * (pCard E : ℚ) :=
    split_half_branch_pCard p hl49 (!(r.branch l₀)) E hEpre
  have hEpre2 := prefix_mono_succ (by omega : l₀ + 2 ≤ 50) E hEpre
  have hEdiff_pre : ∀ a b, (splitPath (l₀ + 2) (by omega) a).1 = (splitPath (l₀ + 2) (by omega) b).1 →
      (Ediff a ↔ Ediff b) := fun a b hab =>
    and_congr (hEpre2 a b hab) (by rw [branch_depends_prefix_succ p hl49 hab])
  have hEsame_pre : ∀ a b, (splitPath (l₀ + 2) (by omega) a).1 = (splitPath (l₀ + 2) (by omega) b).1 →
      (Esame a ↔ Esame b) := fun a b hab =>
    and_congr (hEpre2 a b hab) (by rw [branch_depends_prefix_succ p hl49 hab])
  have hsame_le :
      pSum Esame (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
        (pCard Esame : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (bktOf (uOf l₀)))
            (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) := by
    have hstep : ∀ a, Esame a → stepMask p r a l₀ = (true, false) := by
      intro a ⟨hEa, hba⟩
      have hoth := off_step_other_same (pathOf p a) r l₀ (hEdel a hEa) hba
      simp [stepMask, hoth.1, hoth.2.2.1]
    have hcongr : pSum Esame (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) =
        pSum Esame (fun a => G (Fin.cons (true, false) (remTrace p r a (l₀ + 1) rem))
          (termOn p r a)) :=
      pSum_congr fun a ha => by rw [remTrace_succ, hstep a ha]
    rw [hcongr]
    let u₁ : ℤ := if r.branch l₀ then -2 else 2
    have hEsame_del : ∀ a, Esame a → delta (pathOf p a) r (l₀ + 1) = u₁ % (RING_M : ℤ) :=
      fun a ⟨hEa, hba⟩ => other_same_delta_loc (pathOf p a) r l₀ (hEdel a hEa) hba
    have hdom := single_layer_dom_off_pSum p r (l₀ := l₀ + 1) (l := l₀ + 1) (rem := rem)
      le_rfl hrem (wide := false) (u₀ := u₁) (reset_ite_pm2_loc (r.branch l₀))
      Esame hEsame_pre hEsame_del (nextStepState (uOf l₀) (bktOf (uOf l₀)))
      (by simpa only [Nat.sub_self, ← nextU_uOf l₀] using offDom_reset_c2 (uOf l₀))
      (fun rest b => G (Fin.cons (true, false) rest) b) (monoG_cons hG true false)
    have heqv : ∀ a : PathID, (Esame a ∧ alivePath p r (l₀ + 1) (l₀ + 1 - (l₀ + 1)) u₁ a) ↔ Esame a := by
      intro a
      simp only [Nat.sub_self, and_iff_left_iff_imp]
      intro _ j hj
      exact (Nat.not_lt_zero j hj).elim
    rw [pSum_ext _ heqv, pCard_ext heqv, ← nextU_uOf l₀] at hdom
    exact hdom
  have hdiff_le :
      pSum Ediff (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
        (pCard Ediff : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) .C4_0)
            (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) := by
    have hstep : ∀ a, Ediff a → stepMask p r a l₀ = (false, true) := by
      intro a ⟨hEa, hba⟩
      have hne : (pathOf p a).branch l₀ ≠ r.branch l₀ := by
        rw [hba]; cases r.branch l₀ <;> decide
      have hoth := off_step_other_diff (pathOf p a) r l₀ (hEdel a hEa) hne
      simp [stepMask, hoth.1, hoth.2.2.1]
    have hcongr : pSum Ediff (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) =
        pSum Ediff (fun a => G (Fin.cons (false, true) (remTrace p r a (l₀ + 1) rem))
          (termOn p r a)) :=
      pSum_congr fun a ha => by rw [remTrace_succ, hstep a ha]
    rw [hcongr]
    let u₁ : ℤ := if r.branch l₀ then -4 else 4
    have hEdiff_del : ∀ a, Ediff a → delta (pathOf p a) r (l₀ + 1) = u₁ % (RING_M : ℤ) :=
      fun a ⟨hEa, hba⟩ =>
        other_diff_delta_loc (pathOf p a) r l₀ (hEdel a hEa) (by rw [hba]; cases r.branch l₀ <;> decide)
    have hdom := single_layer_dom_off_pSum p r (l₀ := l₀ + 1) (l := l₀ + 1) (rem := rem)
      le_rfl hrem (wide := true) (u₀ := u₁) (reset_ite_pm4_loc (r.branch l₀))
      Ediff hEdiff_pre hEdiff_del (nextStepState (uOf l₀) .C4_0)
      (by simpa only [Nat.sub_self, ← nextU_uOf l₀] using offDom_reset_c4 (uOf l₀))
      (fun rest b => G (Fin.cons (false, true) rest) b) (monoG_cons hG false true)
    have heqv : ∀ a : PathID, (Ediff a ∧ alivePath p r (l₀ + 1) (l₀ + 1 - (l₀ + 1)) u₁ a) ↔ Ediff a := by
      intro a
      simp only [Nat.sub_self, and_iff_left_iff_imp]
      intro _ j hj
      exact (Nat.not_lt_zero j hj).elim
    rw [pSum_ext _ heqv, pCard_ext heqv, ← nextU_uOf l₀] at hdom
    exact hdom
  rw [hpart]
  calc pSum Esame (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) +
          pSum Ediff (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a))
      ≤ (pCard Esame : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (bktOf (uOf l₀)))
            (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) +
        (pCard Ediff : ℚ) *
          chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) .C4_0)
            (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) :=
        add_le_add hsame_le hdiff_le
    _ = (pCard E : ℚ) *
          ((1 / 2 : ℚ) *
            chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) (bktOf (uOf l₀)))
              (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) +
           (1 / 2 : ℚ) *
            chainEval rem (nextU (uOf l₀)) (nextStepState (uOf l₀) .C4_0)
              (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF))) := by
        rw [hcard_same, hcard_diff]; ring

private theorem chainEval_step_le_onP (rem : ℕ) (u : Fin 5)
    {s1 s2 : StepState} (hs1 : StepLe s1 (.ofR .ON_P)) (hs2 : StepLe s2 (.ofR .MAX))
    {p1 p2 : Bool × Bool} (hp1 : maskPairLe p1 (false, true)) (hp2 : maskPairLe p2 (true, false))
    (G : (Fin (rem + 1) → Bool × Bool) → Bool → ℚ) (hG : MonoG (rem + 1) G) :
    (1 / 2 : ℚ) *
        chainEval rem (nextU u) (nextStepState u s1) (fun rest stF => G (Fin.cons p1 rest) (isOn stF)) +
    (1 / 2 : ℚ) *
        chainEval rem (nextU u) (nextStepState u s2) (fun rest stF => G (Fin.cons p2 rest) (isOn stF)) ≤
      chainEval (rem + 1) u (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by
  have h1 :
      chainEval rem (nextU u) (nextStepState u s1) (fun rest stF => G (Fin.cons p1 rest) (isOn stF)) ≤
      chainEval rem (nextU u) (nextStepState u (.ofR .ON_P))
        (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) := by
    have ha :
        chainEval rem (nextU u) (nextStepState u s1) (fun rest stF => G (Fin.cons p1 rest) (isOn stF)) ≤
        chainEval rem (nextU u) (nextStepState u s1)
          (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) :=
      chainEval_mono_fun rem (nextU u) (nextStepState u s1) fun rest stF =>
        hG.2 _ _ _ _ (traceLe_cons hp1 (traceLe_refl rest)) id
    have hb :
        chainEval rem (nextU u) (nextStepState u s1)
          (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) ≤
        chainEval rem (nextU u) (nextStepState u (.ofR .ON_P))
          (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) :=
      chainEval_mono rem (nextU u) _ (nextStepState_mono u hs1) fun t1 t2 st1 st2 ht hst =>
        hG.2 _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) (isOn_mono hst)
    exact ha.trans hb
  have h2 :
      chainEval rem (nextU u) (nextStepState u s2) (fun rest stF => G (Fin.cons p2 rest) (isOn stF)) ≤
      chainEval rem (nextU u) (nextStepState u (.ofR .MAX))
        (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) := by
    have ha :
        chainEval rem (nextU u) (nextStepState u s2) (fun rest stF => G (Fin.cons p2 rest) (isOn stF)) ≤
        chainEval rem (nextU u) (nextStepState u s2)
          (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) :=
      chainEval_mono_fun rem (nextU u) (nextStepState u s2) fun rest stF =>
        hG.2 _ _ _ _ (traceLe_cons hp2 (traceLe_refl rest)) id
    have hb :
        chainEval rem (nextU u) (nextStepState u s2)
          (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) ≤
        chainEval rem (nextU u) (nextStepState u (.ofR .MAX))
          (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) :=
      chainEval_mono rem (nextU u) _ (nextStepState_mono u hs2) fun t1 t2 st1 st2 ht hst =>
        hG.2 _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) (isOn_mono hst)
    exact ha.trans hb
  have honP :
      chainEval (rem + 1) u (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) =
        (1 / 2 : ℚ) *
          chainEval rem (nextU u) (nextStepState u (.ofR .ON_P))
            (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) +
        (1 / 2 : ℚ) *
          chainEval rem (nextU u) (nextStepState u (.ofR .MAX))
            (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) := by
    simp only [chainEval, stepEval]
  rw [honP]
  linarith

/-- Coarse `.ofR .ON_P` upper bound from the rejoin side `delta = pJoin (bits r l₀) % RING_M`. -/
theorem single_layer_dom_pJoin_le_onP (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + (rem + 1) = 49)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = GateA.PrimeRing.pJoin (bits r l₀) % (RING_M : ℤ))
    (G : (Fin (rem + 1) → Bool × Bool) → Bool → ℚ) (hG : MonoG (rem + 1) G) :
    pSum E (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval (rem + 1) (uOf l₀) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by
  refine (single_layer_dom_pJoin p r hl E hEpre hEdel G hG).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact chainEval_step_le_onP rem (uOf l₀)
    rstateLe_on0_onP (stepLe_bktOf_max (uOf l₀))
    ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    G hG

/-- Coarse `.ofR .ON_P` upper bound from the sibling side `delta = pJoin (bit (!r.branch l₀)) % RING_M`. -/
theorem single_layer_dom_other_le_onP (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + (rem + 1) = 49)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = GateA.PrimeRing.pJoin (bit (!r.branch l₀)) % (RING_M : ℤ))
    (G : (Fin (rem + 1) → Bool × Bool) → Bool → ℚ) (hG : MonoG (rem + 1) G) :
    pSum E (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval (rem + 1) (uOf l₀) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by
  refine (single_layer_dom_other p r hl E hEpre hEdel G hG).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h := chainEval_step_le_onP rem (uOf l₀)
    stepLe_c40_onP (stepLe_bktOf_max (uOf l₀))
    (maskPairLe_refl (false, true))
    (maskPairLe_refl (true, false))
    G hG
  linarith

/-- Unified coarse `.ofR .ON_P` upper bound for ANY `δ = ±1` (`targets y`) at layer `l₀ < 49`. -/
theorem single_layer_dom_target1_le_onP (p : Pos) (r : Route) {l₀ rem : ℕ} (hl : l₀ + (rem + 1) = 49)
    {y : ℤ} (hy : targets y)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = y % (RING_M : ℤ))
    (G : (Fin (rem + 1) → Bool × Bool) → Bool → ℚ) (hG : MonoG (rem + 1) G) :
    pSum E (fun a => G (remTrace p r a l₀ (rem + 1)) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval (rem + 1) (uOf l₀) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by
  have hsplit : y = GateA.PrimeRing.pJoin (bits r l₀) ∨
      y = GateA.PrimeRing.pJoin (bit (!r.branch l₀)) := by
    unfold bits bit GateA.PrimeRing.pJoin
    cases r.branch l₀ <;> rcases hy with rfl | rfl <;> simp
  rcases hsplit with rfl | rfl
  · exact single_layer_dom_pJoin_le_onP p r hl E hEpre hEdel G hG
  · exact single_layer_dom_other_le_onP p r hl E hEpre hEdel G hG

/-! ### 4. Pointwise & Expectation Combiner Decomposition and Ring Block Telescoping -/

/-- Layer 49 has no combiner-derived nodes (`known S 49 v = onPath S 49 v`). -/
theorem not_extra_49 (S : Set Route) (v : ℕ) : ¬ extra S 49 v := by
  rintro ⟨hk, hn⟩
  have heq : known S 49 v = onPath S 49 v := by
    simp only [known, Nat.sub_self, knownRev]
  exact hn (heq ▸ hk)

open Classical in
/-- Exact per-coordinate combiner indicator bit at block `b : Fin 10`, offset `u : Fin 5`. -/
noncomputable def combMaskAt {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) : Bool :=
  let i := 5 * b.val + u.val
  decide (i < 49 ∧ extra (pathSet p ps) (i + 1) ((pathOf p pid).sibling i))

theorem mcOf_eq_mcDirect_or_combMaskAt {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) :
    mcOf p pid ps b u = (mcDirect p pid ps b u || combMaskAt p pid ps b u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, mcOf, mcDirect, combMaskAt, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hk⟩
    by_cases hon : onPath (pathSet p ps) (5 * b.val + u.val + 1) ((pathOf p pid).sibling (5 * b.val + u.val))
    · exact Or.inl ⟨hlt, hon⟩
    · exact Or.inr ⟨hlt, hk, hon⟩
  · rintro (⟨hlt, hon⟩ | ⟨hlt, hk, _⟩)
    · exact ⟨hlt, onPath_imp_known (by omega) hon⟩
    · exact ⟨hlt, hk⟩

theorem combMaskAt_eq_false_at_48 {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    combMaskAt p pid ps ⟨9, by decide⟩ ⟨3, by decide⟩ = false := by
  unfold combMaskAt
  simp only [decide_eq_false_iff_not]
  rintro ⟨_, he⟩
  exact not_extra_49 (pathSet p ps) ((pathOf p pid).sibling 48) he

theorem combMaskAt_eq_false_at_49 {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    combMaskAt p pid ps ⟨9, by decide⟩ ⟨4, by decide⟩ = false := by
  unfold combMaskAt
  simp only [decide_eq_false_iff_not]
  rintro ⟨hlt, _⟩
  omega

theorem blockPayoff_eq_direct_of_no_combMask {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (hno : ∀ u : Fin 5, combMaskAt p pid ps b u = false) :
    blockPayoff p pid ps b = blockPayoffDirect p pid ps b := by
  have hmc : mcOf p pid ps b = mcDirect p pid ps b := by
    funext u
    rw [mcOf_eq_mcDirect_or_combMaskAt, hno u, Bool.or_false]
  unfold blockPayoff blockPayoffDirect
  rw [hmc]

/-- Prefix + seam combiner event (`i = 0..9`, i.e., `l = 1..10`, covering blocks `b = 0, 1`). -/
def hasPrefixComb {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) : Prop :=
  ∃ i : Fin 10, extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)

/-- Pure ring combiner event (`i = 10..47`, i.e., `l = 11..48`, covering blocks `b = 2..9`). -/
def hasRingComb {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) : Prop :=
  ∃ t : Fin 38, extra (pathSet p ps) (11 + t.val) ((pathOf p pid).sibling (10 + t.val))

theorem hasComb_iff_prefix_or_ring {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    hasComb p pid ps ↔ hasPrefixComb p pid ps ∨ hasRingComb p pid ps := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h10 : i.val < 10
    · exact Or.inl ⟨⟨i.val, h10⟩, hi⟩
    · by_cases h48 : i.val < 48
      · refine Or.inr ⟨⟨i.val - 10, by omega⟩, ?_⟩
        simpa only [show 11 + (i.val - 10) = i.val + 1 by omega,
          show 10 + (i.val - 10) = i.val by omega] using hi
      · have h48eq : i.val = 48 := by have := i.isLt; omega
        rw [h48eq] at hi
        exact (not_extra_49 (pathSet p ps) ((pathOf p pid).sibling 48) hi).elim
  · rintro (⟨i, hi⟩ | ⟨t, ht⟩)
    · exact ⟨⟨i.val, by omega⟩, hi⟩
    · exact ⟨⟨10 + t.val, by omega⟩, by simpa only [show 10 + t.val + 1 = 11 + t.val by omega] using ht⟩

theorem blockPayoff_eq_direct_of_not_hasPrefixComb {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) (hno : ¬ hasPrefixComb p pid ps) {b : Fin 10} (hb : b.val < 2) :
    blockPayoff p pid ps b = blockPayoffDirect p pid ps b := by
  apply blockPayoff_eq_direct_of_no_combMask
  intro u
  unfold combMaskAt
  simp only [decide_eq_false_iff_not]
  rintro ⟨_, he⟩
  exact hno ⟨⟨5 * b.val + u.val, by have := u.isLt; omega⟩, he⟩

theorem prod_blockPayoff_eq_direct_of_not_comb {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) (hp : ¬ hasPrefixComb p pid ps) (hr : ¬ hasRingComb p pid ps) :
    (∏ b : Fin 10, blockPayoff p pid ps b) = ∏ b : Fin 10, blockPayoffDirect p pid ps b := by
  have hnc : ¬ hasComb p pid ps := by
    rw [hasComb_iff_prefix_or_ring]
    tauto
  refine Finset.prod_congr rfl fun b _ => blockPayoff_eq_direct_of_not_hasComb p pid ps hnc b

/-- Block payoff using `blockPayoffDirect` on `b = 0, 1` and `blockPayoff` on ring blocks `b = 2..9`. -/
noncomputable def blockPayoffRingOnly {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) : ℚ :=
  if b.val < 2 then blockPayoffDirect p pid ps b else blockPayoff p pid ps b

theorem blockPayoffRingOnly_nonneg {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) : 0 ≤ blockPayoffRingOnly p pid ps b := by
  unfold blockPayoffRingOnly
  split_ifs
  · exact blockPayoffDirect_nonneg p pid ps b
  · exact blockPayoff_nonneg p pid ps b

theorem blockPayoffRingOnly_le_one {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) : blockPayoffRingOnly p pid ps b ≤ 1 := by
  unfold blockPayoffRingOnly
  split_ifs
  · exact blockPayoffDirect_le_one p pid ps b
  · exact blockPayoff_le_one p pid ps b

theorem prod_blockPayoff_eq_ringOnly_of_not_hasPrefixComb {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) (hno : ¬ hasPrefixComb p pid ps) :
    (∏ b : Fin 10, blockPayoff p pid ps b) = ∏ b : Fin 10, blockPayoffRingOnly p pid ps b := by
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold blockPayoffRingOnly
  split_ifs with hb
  · exact blockPayoff_eq_direct_of_not_hasPrefixComb p pid ps hno hb
  · rfl

open Classical in
/-- Pointwise combiner decomposition splitting prefix/seam (`b = 0, 1`, `i : Fin 10`) from
ring (`b = 2..9`, `t : Fin 38`). -/
theorem prod_blockPayoff_split_le {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    (∏ b : Fin 10, blockPayoff p pid ps b) ≤
      (∏ b : Fin 10, blockPayoffDirect p pid ps b) +
      (if hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      (if ¬ hasPrefixComb p pid ps ∧ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
  have hd_nn : 0 ≤ ∏ b : Fin 10, blockPayoffDirect p pid ps b :=
    prod_blockPayoffDirect_nonneg p pid ps
  by_cases hp : hasPrefixComb p pid ps
  · simp only [hp, ↓reduceIte, not_true_eq_false, false_and, add_zero]
    linarith
  · by_cases hr : hasRingComb p pid ps
    · simp only [hp, ↓reduceIte, not_false_eq_true, hr, and_self, add_zero]
      linarith
    · simp only [hp, ↓reduceIte, not_false_eq_true, hr, and_false, add_zero]
      rw [prod_blockPayoff_eq_direct_of_not_comb p pid ps hp hr]

open Classical in
/-- Expectation combiner decomposition splitting direct, prefix/seam (`i : Fin 10`), and ring (`t : Fin 38`). -/
theorem avgPaths_blockPayoff_split {q : ℕ} (p : Pos) (pid : PathID) :
    avgPaths q (fun ps => ∏ b : Fin 10, blockPayoff p pid ps b) ≤
      avgPaths q (fun ps => ∏ b : Fin 10, blockPayoffDirect p pid ps b) +
      avgPaths q (fun ps =>
        if hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      avgPaths q (fun ps =>
        if ¬ hasPrefixComb p pid ps ∧ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
  rw [← avgPaths_add, ← avgPaths_add]
  exact avgPaths_mono q fun ps => prod_blockPayoff_split_le p pid ps

open Classical in
/-- Pointwise combiner decomposition variant split at `i : Fin 9` (`l = 1..9`) vs `t : Fin 39` (`l = 10..48`). -/
theorem prod_blockPayoff_split_le_9_39 {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    (∏ b : Fin 10, blockPayoff p pid ps b) ≤
      (∏ b : Fin 10, blockPayoffDirect p pid ps b) +
      (if (∃ i : Fin 9, extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val))
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      (if (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)) ∧
          (∃ t : Fin 39, extra (pathSet p ps) (10 + t.val) ((pathOf p pid).sibling (9 + t.val)))
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
  have hd_nn : 0 ≤ ∏ b : Fin 10, blockPayoffDirect p pid ps b :=
    prod_blockPayoffDirect_nonneg p pid ps
  by_cases h9 : ∃ i : Fin 9, extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)
  · have hnot : ¬ ((∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)) ∧
        (∃ t : Fin 39, extra (pathSet p ps) (10 + t.val) ((pathOf p pid).sibling (9 + t.val)))) := by
      rintro ⟨hall, _⟩
      obtain ⟨i, hi⟩ := h9
      exact hall i hi
    rw [if_pos h9, if_neg hnot, add_zero]
    linarith
  · have hall : ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val) := by
      intro i hi; exact h9 ⟨i, hi⟩
    by_cases h39 : ∃ t : Fin 39, extra (pathSet p ps) (10 + t.val) ((pathOf p pid).sibling (9 + t.val))
    · rw [if_neg h9, if_pos ⟨hall, h39⟩, add_zero]
      linarith
    · have hnot39 : ¬ ((∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)) ∧
          (∃ t : Fin 39, extra (pathSet p ps) (10 + t.val) ((pathOf p pid).sibling (9 + t.val)))) :=
        fun ⟨_, ht⟩ => h39 ht
      rw [if_neg h9, if_neg hnot39, add_zero, add_zero]
      have hnc : ¬ hasComb p pid ps := by
        rintro ⟨i, hi⟩
        by_cases hlt9 : i.val < 9
        · exact hall ⟨i.val, hlt9⟩ hi
        · by_cases hlt48 : i.val < 48
          · refine h39 ⟨⟨i.val - 9, by omega⟩, ?_⟩
            simpa only [show 10 + (i.val - 9) = i.val + 1 by omega,
              show 9 + (i.val - 9) = i.val by omega] using hi
          · have h48 : i.val = 48 := by have := i.isLt; omega
            rw [h48] at hi
            exact not_extra_49 (pathSet p ps) ((pathOf p pid).sibling 48) hi
      exact le_of_eq (Finset.prod_congr rfl fun b _ =>
        blockPayoff_eq_direct_of_not_hasComb p pid ps hnc b)

open Classical in
theorem avgPaths_blockPayoff_split_9_39 {q : ℕ} (p : Pos) (pid : PathID) :
    avgPaths q (fun ps => ∏ b : Fin 10, blockPayoff p pid ps b) ≤
      avgPaths q (fun ps => ∏ b : Fin 10, blockPayoffDirect p pid ps b) +
      avgPaths q (fun ps =>
        if (∃ i : Fin 9, extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val))
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      avgPaths q (fun ps =>
        if (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)) ∧
           (∃ t : Fin 39, extra (pathSet p ps) (10 + t.val) ((pathOf p pid).sibling (9 + t.val)))
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
  rw [← avgPaths_add, ← avgPaths_add]
  exact avgPaths_mono q fun ps => prod_blockPayoff_split_le_9_39 p pid ps

/-! #### Per-block single-step telescoping identity for ring combiners (`b ∈ 2..9`) -/

/-- Partial ring-combiner product activating `blockPayoff` on ring blocks `2 ≤ b < k` and keeping
`blockPayoffDirect` on `b < 2` and all future blocks `b ≥ k`. -/
noncomputable def payoffRingUpTo {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (k : ℕ) : ℚ :=
  ∏ b : Fin 10, if b.val < k then blockPayoffRingOnly p pid ps b else blockPayoffDirect p pid ps b

theorem payoffRingUpTo_two {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    payoffRingUpTo p pid ps 2 = ∏ b : Fin 10, blockPayoffDirect p pid ps b := by
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold blockPayoffRingOnly
  split_ifs <;> rfl

theorem payoffRingUpTo_ten {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    payoffRingUpTo p pid ps 10 = ∏ b : Fin 10, blockPayoffRingOnly p pid ps b := by
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [if_pos b.isLt]

/-- Exact per-block telescoping identity across the 8 ring blocks `b = 2..9`. -/
theorem ringComb_block_telescope {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    (∏ b : Fin 10, blockPayoffRingOnly p pid ps b) - (∏ b : Fin 10, blockPayoffDirect p pid ps b) =
      ∑ k ∈ Finset.Ico 2 10, (payoffRingUpTo p pid ps (k + 1) - payoffRingUpTo p pid ps k) := by
  rw [← payoffRingUpTo_ten, ← payoffRingUpTo_two]
  have htel : ∀ m : ℕ, 2 ≤ m →
      payoffRingUpTo p pid ps m - payoffRingUpTo p pid ps 2 =
        ∑ k ∈ Finset.Ico 2 m, (payoffRingUpTo p pid ps (k + 1) - payoffRingUpTo p pid ps k) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ← ih]
      ring
  exact htel 10 (by decide)

/-- Exact single-block increment formula for ring block `b : Fin 10` (`2 ≤ b.val`). -/
theorem payoffRingUpTo_step_eq {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    {b : Fin 10} (hb : 2 ≤ b.val) :
    payoffRingUpTo p pid ps (b.val + 1) - payoffRingUpTo p pid ps b.val =
      (blockPayoff p pid ps b - blockPayoffDirect p pid ps b) *
        ∏ c ∈ Finset.univ.erase b,
          if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c := by
  unfold payoffRingUpTo
  have hmem : b ∈ (Finset.univ : Finset (Fin 10)) := Finset.mem_univ b
  rw [← Finset.mul_prod_erase Finset.univ _ hmem, ← Finset.mul_prod_erase Finset.univ _ hmem]
  have hb1 : (if b.val < b.val + 1 then blockPayoffRingOnly p pid ps b
      else blockPayoffDirect p pid ps b) = blockPayoff p pid ps b := by
    rw [if_pos (Nat.lt_succ_self _)]
    unfold blockPayoffRingOnly
    rw [if_neg (by omega)]
  have hb0 : (if b.val < b.val then blockPayoffRingOnly p pid ps b
      else blockPayoffDirect p pid ps b) = blockPayoffDirect p pid ps b := by
    rw [if_neg (lt_irrefl _)]
  have hrest :
      (∏ c ∈ Finset.univ.erase b,
        if c.val < b.val + 1 then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c) =
      (∏ c ∈ Finset.univ.erase b,
        if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c) := by
    refine Finset.prod_congr rfl fun c hc => ?_
    have hne : c.val ≠ b.val := fun he => (Finset.mem_erase.mp hc).1 (Fin.ext he)
    have hiff : c.val < b.val + 1 ↔ c.val < b.val := by omega
    simp only [hiff]
  rw [hb1, hb0, hrest, sub_mul]

theorem payoffRingUpTo_step_nonneg {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    {b : Fin 10} (hb : 2 ≤ b.val) :
    0 ≤ payoffRingUpTo p pid ps (b.val + 1) - payoffRingUpTo p pid ps b.val := by
  rw [payoffRingUpTo_step_eq p pid ps hb]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun c _ => ?_)
  · linarith [blockPayoffDirect_le_blockPayoff p pid ps b]
  · split_ifs
    · exact blockPayoffRingOnly_nonneg p pid ps c
    · exact blockPayoffDirect_nonneg p pid ps c

theorem payoffRingUpTo_step_eq_zero_of_no_comb {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) {b : Fin 10} (hb : 2 ≤ b.val)
    (hno : ∀ u : Fin 5, combMaskAt p pid ps b u = false) :
    payoffRingUpTo p pid ps (b.val + 1) - payoffRingUpTo p pid ps b.val = 0 := by
  rw [payoffRingUpTo_step_eq p pid ps hb,
    blockPayoff_eq_direct_of_no_combMask p pid ps b hno, sub_self, zero_mul]

theorem payoffRingUpTo_step_eq_ite {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) {b : Fin 10} (hb : 2 ≤ b.val) :
    payoffRingUpTo p pid ps (b.val + 1) - payoffRingUpTo p pid ps b.val =
      if (∃ u : Fin 5, combMaskAt p pid ps b u = true) then
        (blockPayoff p pid ps b - blockPayoffDirect p pid ps b) *
          ∏ c ∈ Finset.univ.erase b,
            if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c
      else 0 := by
  by_cases hc : ∃ u : Fin 5, combMaskAt p pid ps b u = true
  · rw [if_pos hc, payoffRingUpTo_step_eq p pid ps hb]
  · rw [if_neg hc]
    refine payoffRingUpTo_step_eq_zero_of_no_comb p pid ps hb fun u => ?_
    cases hbu : combMaskAt p pid ps b u
    · rfl
    · exact (hc ⟨u, hbu⟩).elim

/-- Upper bound on the `b`-th ring telescoping step using purely `blockPayoffDirect` on `c < 2`
and ALL future blocks `c > b` (dropping intermediate ring blocks `2 ≤ c < b` via `≤ 1`). -/
theorem payoffRingUpTo_step_le_direct_outer {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) {b : Fin 10} (hb : 2 ≤ b.val) :
    payoffRingUpTo p pid ps (b.val + 1) - payoffRingUpTo p pid ps b.val ≤
      if (∃ u : Fin 5, combMaskAt p pid ps b u = true) then
        (∏ c ∈ Finset.univ.filter (fun c : Fin 10 => c.val < 2 ∨ b.val < c.val),
          blockPayoffDirect p pid ps c)
      else 0 := by
  rw [payoffRingUpTo_step_eq_ite p pid ps hb]
  split_ifs with hc
  · have hdiff : blockPayoff p pid ps b - blockPayoffDirect p pid ps b ≤ 1 := by
      linarith [blockPayoff_le_one p pid ps b, blockPayoffDirect_nonneg p pid ps b]
    have hprod_nn : 0 ≤ ∏ c ∈ Finset.univ.erase b,
        if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c :=
      Finset.prod_nonneg fun c _ => by
        split_ifs
        · exact blockPayoffRingOnly_nonneg p pid ps c
        · exact blockPayoffDirect_nonneg p pid ps c
    have h1 :
        (blockPayoff p pid ps b - blockPayoffDirect p pid ps b) *
          ∏ c ∈ Finset.univ.erase b,
            (if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c) ≤
        ∏ c ∈ Finset.univ.erase b,
          (if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff hprod_nn
    refine h1.trans ?_
    let S : Finset (Fin 10) := Finset.univ.filter (fun c : Fin 10 => c.val < 2 ∨ b.val < c.val)
    have hsub : S ⊆ Finset.univ.erase b := by
      intro c hcS
      have hcb : c.val < 2 ∨ b.val < c.val := (Finset.mem_filter.mp hcS).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ c⟩
      intro he; subst he; omega
    have hle1 :
        ∏ c ∈ Finset.univ.erase b,
          (if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c) ≤
        ∏ c ∈ S,
          (if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c) := by
      have hsplit := Finset.prod_sdiff hsub
        (f := fun c : Fin 10 =>
          if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c)
      rw [← hsplit]
      have hrem_le :
          ∏ c ∈ Finset.univ.erase b \ S,
            (if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c) ≤ 1 :=
        Finset.prod_le_one (fun c _ => by
          split_ifs
          · exact blockPayoffRingOnly_nonneg p pid ps c
          · exact blockPayoffDirect_nonneg p pid ps c)
          (fun c _ => by
            split_ifs
            · exact blockPayoffRingOnly_le_one p pid ps c
            · exact blockPayoffDirect_le_one p pid ps c)
      have hS_nn :
          0 ≤ ∏ c ∈ S,
            (if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c) :=
        Finset.prod_nonneg fun c _ => by
          split_ifs
          · exact blockPayoffRingOnly_nonneg p pid ps c
          · exact blockPayoffDirect_nonneg p pid ps c
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hrem_le hS_nn
    refine hle1.trans (le_of_eq (Finset.prod_congr rfl fun c hcS => ?_))
    rcases (Finset.mem_filter.mp hcS).2 with hc2 | hcb
    · rw [if_pos (by omega)]
      unfold blockPayoffRingOnly
      rw [if_pos hc2]
    · rw [if_neg (by omega)]
  · exact le_rfl

open Classical in
/-- Full expectation telescoping bound: `direct + prefix/seam (b=0,1) + ∑_{b=2..9} block-b ring increment`. -/
theorem avgPaths_blockPayoff_telescope_le {q : ℕ} (p : Pos) (pid : PathID) :
    avgPaths q (fun ps => ∏ b : Fin 10, blockPayoff p pid ps b) ≤
      avgPaths q (fun ps => ∏ b : Fin 10, blockPayoffDirect p pid ps b) +
      avgPaths q (fun ps =>
        if hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      ∑ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => 2 ≤ b.val),
        avgPaths q (fun ps =>
          if (∃ u : Fin 5, combMaskAt p pid ps b u = true) then
            (blockPayoff p pid ps b - blockPayoffDirect p pid ps b) *
              ∏ c ∈ Finset.univ.erase b,
                if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c
          else 0) := by
  rw [← avgPaths_sum, ← avgPaths_add, ← avgPaths_add]
  refine avgPaths_mono q fun ps => ?_
  have hsum_eq :
      (∑ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => 2 ≤ b.val),
        if (∃ u : Fin 5, combMaskAt p pid ps b u = true) then
          (blockPayoff p pid ps b - blockPayoffDirect p pid ps b) *
            ∏ c ∈ Finset.univ.erase b,
              if c.val < b.val then blockPayoffRingOnly p pid ps c else blockPayoffDirect p pid ps c
        else 0) =
      ∑ k ∈ Finset.Ico 2 10, (payoffRingUpTo p pid ps (k + 1) - payoffRingUpTo p pid ps k) := by
    refine Finset.sum_bij (fun b _ => b.val) ?_ ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩
    · intro a _ b _ he
      exact Fin.ext he
    · intro k hk
      obtain ⟨h2, h10⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, h10⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
    · intro b hb
      exact (payoffRingUpTo_step_eq_ite p pid ps (Finset.mem_filter.mp hb).2).symm
  rw [hsum_eq, ← ringComb_block_telescope p pid ps]
  by_cases hp : hasPrefixComb p pid ps
  · simp only [hp, ↓reduceIte]
    have htel_nn : 0 ≤ (∏ b : Fin 10, blockPayoffRingOnly p pid ps b) -
        (∏ b : Fin 10, blockPayoffDirect p pid ps b) := by
      rw [ringComb_block_telescope]
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨h2, h10⟩ := Finset.mem_Ico.mp hk
      exact payoffRingUpTo_step_nonneg p pid ps (b := ⟨k, h10⟩) h2
    linarith [prod_blockPayoffDirect_nonneg p pid ps]
  · simp only [hp, ↓reduceIte, add_zero]
    rw [prod_blockPayoff_eq_ringOnly_of_not_hasPrefixComb p pid ps hp]
    linarith

open Classical in
/-- Per-layer (`t : Fin 38`, `l = 11..48`) union bound on the ring-combiner term. -/
theorem avgPaths_ringComb_union_le {q : ℕ} (p : Pos) (pid : PathID) :
    avgPaths q (fun ps =>
        if ¬ hasPrefixComb p pid ps ∧ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      ∑ t : Fin 38,
        avgPaths q (fun ps =>
          if extra (pathSet p ps) (11 + t.val) ((pathOf p pid).sibling (10 + t.val))
          then ∏ b : Fin 10, blockPayoffRingOnly p pid ps b else 0) := by
  rw [← avgPaths_sum]
  refine avgPaths_mono q fun ps => ?_
  by_cases h : ¬ hasPrefixComb p pid ps ∧ hasRingComb p pid ps
  · rw [if_pos h, prod_blockPayoff_eq_ringOnly_of_not_hasPrefixComb p pid ps h.1]
    obtain ⟨t₀, ht₀⟩ := h.2
    have hnn : ∀ t : Fin 38, 0 ≤
        (if extra (pathSet p ps) (11 + t.val) ((pathOf p pid).sibling (10 + t.val))
         then ∏ b : Fin 10, blockPayoffRingOnly p pid ps b else 0) := fun t => by
      split_ifs
      · exact Finset.prod_nonneg fun b _ => blockPayoffRingOnly_nonneg p pid ps b
      · exact le_rfl
    have hle := Finset.single_le_sum (f := fun t : Fin 38 =>
        if extra (pathSet p ps) (11 + t.val) ((pathOf p pid).sibling (10 + t.val))
        then ∏ b : Fin 10, blockPayoffRingOnly p pid ps b else 0)
      (fun t _ => hnn t) (Finset.mem_univ t₀)
    simpa only [ht₀, ↓reduceIte] using hle
  · rw [if_neg h]
    refine Finset.sum_nonneg fun t _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun b _ => blockPayoffRingOnly_nonneg p pid ps b
    · exact le_rfl

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanRingComb
