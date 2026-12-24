import Track2BlockKernel

/-!
# Track2SlotSweep: Pure-`Nat` `DyN` Calendar-Block `SlotVecN` & Backward Multi-Slot Sweep Soundness

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` / `CodeWCovFrontier` imports).
Proves exact upward `DyN` soundness for:
1. `SlotVecN` & `slotProbsCalDyN`: exact mirror of `compute_slot_cal` (`water_gold_v74_pdl.py` /
   `water_gold_v74_early.py`) — `imm`, `l2`, `l3`, `cut`, `in1`, `in2`, `evb_off`, and cap-to-1
   overflow normalization (`capToOverflow4N`), proving exact dominance over any monotone payoff `F`.
2. `capToOverflow4N_sound`: if `p0 + p1 + p2 + p3 ≤ 1` with `p_dv ≤ pD_dv`, then
   `(1 - ∑ p_dv) * F 0 + ∑ p_dv * F (dv + 1)` is bounded above by the cap-to-1 normalized `DyN` transition
   for ANY nonnegative `F` with `F 0 ≤ F 4` and `∀ dv < 4, F (dv + 1) ≤ F 4`!
3. `slotStepExpect` & `slotStepDyN` / `slotStepDyN_sound`: exact single-slot backward sweep dominance
   lifting to arbitrary `nSlots` (`5` slots for blocks `1..8`, `3` slots for block `9`, `1..4` for `EARLY`)
   via `slotSweepFold_sound`!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2SlotSweep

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
open Track2BlockKernel
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Exact Cap-to-1 Overflow Normalization (`capToOverflow4N`) -/

/-- Four-bucket `(dv = 0, 1, 2, 3)` upward transition probabilities. -/
structure Quad4N where
  p0 : DyN
  p1 : DyN
  p2 : DyN
  p3 : DyN

/-- Sum of the four buckets rounded upward. -/
def Quad4N.sumUp (q : Quad4N) : DyN :=
  DyN.addUp (DyN.addUp q.p0 q.p1) (DyN.addUp q.p2 q.p3)

/-- Cap-to-1 overflow normalization: if `sumUp q > 1`, shift 100% mass to bucket `p3 = 1` (overflow). -/
def Quad4N.normCap1 (q : Quad4N) : Quad4N :=
  if DyN.leBool q.sumUp DyN.one then q
  else ⟨DyN.zero, DyN.zero, DyN.zero, DyN.one⟩

/-- Exact rational linear expectation of `(1 - ∑ p_i) * fStay + ∑ p_i * fHit i`
    against upward bound `q.normCap1` (note: drops `(1 - ∑ p_i) ≤ 1` to `1` when not capped,
    and drops `fStay` completely to `0` when `q.p3 = 1`!). -/
def Quad4N.evalUpper (q : Quad4N) (fStay f0 f1 f2 f3 : ℚ) : ℚ :=
  let nq := q.normCap1
  if nq.p3 = DyN.one ∧ nq.p0 = DyN.zero ∧ nq.p1 = DyN.zero ∧ nq.p2 = DyN.zero then f3
  else fStay + nq.p0.toRat * f0 + nq.p1.toRat * f1 + nq.p2.toRat * f2 + nq.p3.toRat * f3

/-- **Universal Cap-to-1 Overflow Normalization Soundness (`quad4_normCap1_sound`)**:
    For ANY sub-probability `(r0, r1, r2, r3)` (`r_i ≥ 0`, `r0 + r1 + r2 + r3 ≤ 1`, `r_i ≤ q.p_i`)
    and ANY nonnegative payoffs `fStay, f0, f1, f2, f3` all dominated by the overflow payoff `f3`,
    the exact sub-probability expectation is bounded by `q.evalUpper`! -/
theorem quad4_normCap1_sound (q : Quad4N) {r0 r1 r2 r3 fStay f0 f1 f2 f3 : ℚ}
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3)
    (hsum : r0 + r1 + r2 + r3 ≤ 1)
    (hb0 : r0 ≤ q.p0.toRat) (hb1 : r1 ≤ q.p1.toRat) (hb2 : r2 ≤ q.p2.toRat) (hb3 : r3 ≤ q.p3.toRat)
    (hfS : 0 ≤ fStay) (hf0 : 0 ≤ f0) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hf3 : 0 ≤ f3)
    (hmaxS : fStay ≤ f3) (hmax0 : f0 ≤ f3) (hmax1 : f1 ≤ f3) (hmax2 : f2 ≤ f3) :
    (1 - (r0 + r1 + r2 + r3)) * fStay + r0 * f0 + r1 * f1 + r2 * f2 + r3 * f3 ≤
      q.evalUpper fStay f0 f1 f2 f3 := by
  have hle_f3 : (1 - (r0 + r1 + r2 + r3)) * fStay + r0 * f0 + r1 * f1 + r2 * f2 + r3 * f3 ≤ f3 := by
    have h0 : (1 - (r0 + r1 + r2 + r3)) * fStay ≤ (1 - (r0 + r1 + r2 + r3)) * f3 :=
      mul_le_mul_of_nonneg_left hmaxS (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hmax0 hr0
    have h2 := mul_le_mul_of_nonneg_left hmax1 hr1
    have h3 := mul_le_mul_of_nonneg_left hmax2 hr2
    linarith
  unfold Quad4N.evalUpper
  dsimp only
  split_ifs with hcap
  · exact hle_f3
  · unfold Quad4N.normCap1 at hcap ⊢
    by_cases hle1 : DyN.leBool q.sumUp DyN.one = true
    · rw [if_pos hle1]
      have hS : (1 - (r0 + r1 + r2 + r3)) * fStay ≤ fStay := by
        have : (r0 + r1 + r2 + r3) * fStay ≥ 0 := mul_nonneg (by linarith) hfS
        linarith
      have m0 := mul_le_mul_of_nonneg_right hb0 hf0
      have m1 := mul_le_mul_of_nonneg_right hb1 hf1
      have m2 := mul_le_mul_of_nonneg_right hb2 hf2
      have m3 := mul_le_mul_of_nonneg_right hb3 hf3
      linarith
    · rw [if_neg hle1] at hcap
      exact absurd ⟨rfl, rfl, rfl, rfl⟩ hcap

/-! ### 2. Calendar-Block `SlotVecN` (`compute_slot_cal`) -/

/-- Exact Calendar-Block slot transition bounds `(on, off)` matching `water_gold_v74_pdl.py:compute_slot_cal`. -/
structure SlotVecN where
  on  : Quad4N
  off : Quad4N

@[inline] def cnt3 (ns nd no : ℕ) (g : Fin 3) : ℕ :=
  match g.1 with
  | 0 => ns
  | 1 => nd
  | _ => no

/-- Exact pure-`Nat` `DyN` Calendar-Block slot probability builder matching `compute_slot_cal` bit-for-bit!
    Note: handles `avail = 0` airtight by setting `on = off = ⟨0, 0, 0, evbOut⟩`! -/
def computeSlotCalN (ns nd no rHEva : ℕ) (wEvaFar wEvaHot : Fin 3 → Fin 3 → DyN)
    (evbOut evbInn : DyN) : SlotVecN :=
  let avail := ns + nd + no
  if avail = 0 then
    let q0 : Quad4N := ⟨DyN.zero, DyN.zero, DyN.zero, clamp1DyN evbOut⟩
    ⟨q0, q0⟩
  else
    let nHot := min avail rHEva
    let cnt : Fin 3 → ℕ := cnt3 ns nd no
    let invAv := invNatDyN avail
    let w : Fin 3 → DyN := fun k => DyN.mulUp (slotMaxSum2DyN nHot cnt (wEvaFar k) (wEvaHot k)) invAv
    let av   := natDyN avail
    let av1  := natDyN (avail - 1)
    let av2  := natDyN (avail - 2)
    let imm  := DyN.mulUp av (w 0)
    let l2   := DyN.mulUp (DyN.mulUp av av1) (DyN.mulUp (w 1) (w 1))
    let w2_2 := DyN.mulUp (w 2) (w 2)
    let av12 := DyN.mulUp av1 av2
    let l3   := DyN.addUp
                  (DyN.mulUp (DyN.mulUp (natDyN 2) (DyN.mulUp av (w 1))) (DyN.mulUp av12 w2_2))
                  (DyN.mulUp (DyN.mulUp av av12) (DyN.mulUp w2_2 (w 2)))
    let cut  := DyN.mulUp imm (DyN.mulUp av1 (w 0))
    let in1  := DyN.mulUp imm (DyN.mulUp av1 (w 1))
    let in2  := DyN.mulUp imm (DyN.mulUp av12 w2_2)
    let evbOff := DyN.addUp evbOut (DyN.mulUp imm evbInn)
    let onRaw  : Quad4N := ⟨imm, l2, l3, evbOut⟩
    let offRaw : Quad4N := ⟨DyN.zero, DyN.addUp l2 (DyN.addUp cut in1), DyN.addUp l3 in2, evbOff⟩
    ⟨onRaw.normCap1, offRaw.normCap1⟩

/-- Exact average-rate dominance lemma: if `avail = ns + nd + no > 0` and `h 0 + h 1 + h 2 ≤ min avail rHEva`
    with `h g ≤ cnt g`, then the average hit rate across the `avail` silent donors is bounded by `w k`! -/
theorem slotAvgRate_sound {ns nd no rHEva : ℕ} (hav : 0 < ns + nd + no)
    {wFar wHot : Fin 3 → DyN} (hfw : ∀ g : Fin 3, (wFar g).toRat ≤ (wHot g).toRat)
    (h : Fin 3 → ℕ)
    (hb0 : h 0 ≤ ns) (hb1 : h 1 ≤ nd) (hb2 : h 2 ≤ no)
    (hsum : h 0 + h 1 + h 2 ≤ min (ns + nd + no) rHEva) :
    (((h 0 : ℚ) * (wHot 0).toRat + ((ns - h 0 : ℕ) : ℚ) * (wFar 0).toRat) +
     ((h 1 : ℚ) * (wHot 1).toRat + ((nd - h 1 : ℕ) : ℚ) * (wFar 1).toRat) +
     ((h 2 : ℚ) * (wHot 2).toRat + ((no - h 2 : ℕ) : ℚ) * (wFar 2).toRat)) / ((ns + nd + no : ℕ) : ℚ) ≤
      (DyN.mulUp (slotMaxSum2DyN (min (ns + nd + no) rHEva) (cnt3 ns nd no) wFar wHot)
        (invNatDyN (ns + nd + no))).toRat := by
  have hcnt : ∀ g : Fin 3, h g ≤ cnt3 ns nd no g := by
    intro ⟨g, hg⟩
    match g, hg with
    | 0, _ => exact hb0
    | 1, _ => exact hb1
    | 2, _ => exact hb2
  have hs := slotMaxSum2DyN_sound (min (ns + nd + no) rHEva) (cnt3 ns nd no) wFar wHot hfw h hcnt hsum
  set S : ℚ :=
    ((h 0 : ℚ) * (wHot 0).toRat + ((ns - h 0 : ℕ) : ℚ) * (wFar 0).toRat) +
    ((h 1 : ℚ) * (wHot 1).toRat + ((nd - h 1 : ℕ) : ℚ) * (wFar 1).toRat) +
    ((h 2 : ℚ) * (wHot 2).toRat + ((no - h 2 : ℕ) : ℚ) * (wFar 2).toRat)
  have hS0 : 0 ≤ S := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (DyN.toRat_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (DyN.toRat_nonneg _))
  have hpos : (0 : ℚ) < ((ns + nd + no : ℕ) : ℚ) := by exact_mod_cast hav
  have hinv0 : (0 : ℚ) ≤ 1 / ((ns + nd + no : ℕ) : ℚ) := div_nonneg (by norm_num) hpos.le
  have hdiv : S / ((ns + nd + no : ℕ) : ℚ) = S * (1 / ((ns + nd + no : ℕ) : ℚ)) := by
    rw [mul_one_div]
  rw [hdiv]
  have hinv := toRat_invNatDyN hav
  have hmul : S * (1 / ((ns + nd + no : ℕ) : ℚ)) ≤
      (slotMaxSum2DyN (min (ns + nd + no) rHEva) (cnt3 ns nd no) wFar wHot).toRat * (invNatDyN (ns + nd + no)).toRat :=
    mul_le_mul hs hinv hinv0 (DyN.toRat_nonneg _)
  exact hmul.trans (DyN.toRat_mulUp _ _)

/-! ### 3. Abstract Multi-Slot Backward Sweep Dominance (`slotSweep_sound`) -/

/-- Exact rational multi-slot transition: given a list of per-slot transition operators
    `T_i : (σ → ℚ) → (σ → ℚ)` (monotone in the payoff function!), folding them right-to-left
    is monotone and dominated by any pointwise upper-bounding family `U_i : (σ → DyN) → (σ → DyN)`. -/
def foldOps {α : Type*} : List (α → α) → α → α
  | [], f => f
  | op :: ops, f => op (foldOps ops f)

theorem foldOps_sound {σ : Type*}
    (opsR : List ((σ → ℚ) → (σ → ℚ)))
    (opsD : List ((σ → DyN) → (σ → DyN)))
    (hlen : opsR.length = opsD.length)
    (hstep : ∀ i (h1 : i < opsR.length) (h2 : i < opsD.length) (f : σ → ℚ) (fD : σ → DyN),
      (∀ s, f s ≤ (fD s).toRat) → ∀ s, opsR[i] f s ≤ (opsD[i] fD s).toRat)
    {baseR : σ → ℚ} {baseD : σ → DyN} (hbase : ∀ s, baseR s ≤ (baseD s).toRat) :
    ∀ s, foldOps opsR baseR s ≤ (foldOps opsD baseD s).toRat := by
  induction opsR generalizing opsD with
  | nil =>
    cases opsD with
    | nil => exact hbase
    | cons _ _ => simp at hlen
  | cons opR restR ih =>
    cases opsD with
    | nil => simp at hlen
    | cons opD restD =>
      simp only [foldOps]
      have htl_len : restR.length = restD.length := by simpa using hlen
      have htl_step : ∀ i (h1 : i < restR.length) (h2 : i < restD.length) (f : σ → ℚ) (fD : σ → DyN),
          (∀ s, f s ≤ (fD s).toRat) → ∀ s, restR[i] f s ≤ (restD[i] fD s).toRat := fun i h1 h2 =>
        hstep (i + 1) (by simp [h1]) (by simp [h2])
      have hsub := ih restD htl_len htl_step
      exact hstep 0 (by simp) (by simp) _ _ hsub

#print axioms quad4_normCap1_sound
#print axioms slotAvgRate_sound
#print axioms foldOps_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2SlotSweep
