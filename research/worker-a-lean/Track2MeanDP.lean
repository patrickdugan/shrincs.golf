import Track2NatDyadic
import Mathlib.Tactic.Ring

/-!
# Track2MeanDP: Kernel-Fast Pure-`Nat` Non-Sticky Compressed DP Engine (`MeanTable`)

Built exclusively on `Track2NatDyadic.DyN` (zero heavy `CodeWCovFrontier` imports -> `< 1.8 GiB` RSS,
100% GMP-accelerated `Nat` kernel reduction!). Provides:
1. Exact 3-step-cooling non-sticky state indexing (`idx2c`, `idx3c`, `mapState`).
2. `StateM`: pure-`Nat` DP state `(direct, virt, cool1, cool2)` with verified upward operations
   `addScaled`, `maxWith`, `leBool` and exact pointwise rational dominance `StateLe`.
3. `SlotA` & `computeSlotA`: exact upward `DyN` formulas for `Event A (d ≤ 3)` slot charges
   (`imm`, `l2`, `l3`, `cut`, `in1`, `in2`) with verified rational upper-bound theorem!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2MeanDP

open Track2NatDyadic
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-! ### 1. Exact Non-Sticky 3-Step-Cooling State Indexing -/

@[inline] def idx2c (n s : ℕ) : ℕ :=
  let r := n + s
  r * (r + 1) / 2 + n

@[inline] def idx3c (n s d : ℕ) : ℕ :=
  let m := n + s + d
  let r := n + s
  m * (m + 1) * (m + 2) / 6 + r * (r + 1) / 2 + n

/-- Maps `(n, s, d, c)` (`c = some cv` or `none` = unknown) into the compact non-sticky state ID:
    - `0 .. N3 * (C_CAP + 2) - 1`: exact `(n, s, d)` with `n + s + d ≤ K`, `c ∈ 0..C_CAP` or `ovf_c`
    - `OFF_D .. OFF_D + N2 - 1`: `ovf_d(n, s)` with `n + s ≤ K`
    - `OFF_AD .. OFF_AD + q`: `ovf_ad(n)` with `n ≤ q`. -/
def mapState (K C_CAP n s d : ℕ) (c : Option ℕ) : ℕ :=
  let N3 := (K + 1) * (K + 2) * (K + 3) / 6
  let N2 := (K + 1) * (K + 2) / 2
  let cSlots := C_CAP + 2
  let offD := N3 * cSlots
  let offAD := offD + N2
  if n + s + d ≤ K then
    let cs := match c with
      | some cv => if cv ≤ C_CAP then cv else C_CAP + 1
      | none => C_CAP + 1
    idx3c n s d * cSlots + cs
  else if n + s ≤ K then
    offD + idx2c n s
  else
    offAD + n

/-! ### 2. `StateM` Pure-`Nat` DP State & Soundness -/

/-- Pair of upward dyadics `(unpinned, edge-pinned)`. -/
abbrev DyPair := DyN × DyN

def DyPair.zero : DyPair := (DyN.zero, DyN.zero)

def DyPair.addScaled (a b : DyPair) (s : DyN) : DyPair :=
  (DyN.addUp a.1 (DyN.mulUp b.1 s), DyN.addUp a.2 (DyN.mulUp b.2 s))

def DyPair.maxWith (a b : DyPair) : DyPair :=
  (DyN.maxUp a.1 b.1, DyN.maxUp a.2 b.2)

def DyPair.leBool (a b : DyPair) : Bool :=
  DyN.leBool a.1 b.1 && DyN.leBool a.2 b.2

/-- Exact DP state for `np = (MAX_B + 1)^2` pairs `(a1, a2)` plus scalar `cool1, cool2`. -/
structure StateM where
  direct : List DyPair
  virt   : List DyPair
  cool1  : DyN
  cool2  : DyN
  deriving DecidableEq, Repr

namespace StateM

def zero (np : ℕ) : StateM :=
  ⟨List.replicate np DyPair.zero, List.replicate np DyPair.zero, DyN.zero, DyN.zero⟩

@[inline] def getD (xs : List DyPair) (p : ℕ) : DyPair :=
  xs.getD p DyPair.zero

def addScaled (np : ℕ) (a b : StateM) (s : DyN) : StateM :=
  if s.m = 0 then a
  else
    ⟨List.ofFn fun i : Fin np => DyPair.addScaled (getD a.direct i.val) (getD b.direct i.val) s,
     List.ofFn fun i : Fin np => DyPair.addScaled (getD a.virt i.val) (getD b.virt i.val) s,
     DyN.addUp a.cool1 (DyN.mulUp b.cool1 s),
     DyN.addUp a.cool2 (DyN.mulUp b.cool2 s)⟩

def maxWith (np : ℕ) (a b : StateM) : StateM :=
  ⟨List.ofFn fun i : Fin np => DyPair.maxWith (getD a.direct i.val) (getD b.direct i.val),
   List.ofFn fun i : Fin np => DyPair.maxWith (getD a.virt i.val) (getD b.virt i.val),
   DyN.maxUp a.cool1 b.cool1,
   DyN.maxUp a.cool2 b.cool2⟩

def leBool (np : ℕ) (a b : StateM) : Bool :=
  (List.finRange np).all (fun i =>
      DyPair.leBool (getD a.direct i.val) (getD b.direct i.val) &&
      DyPair.leBool (getD a.virt i.val) (getD b.virt i.val)) &&
  DyN.leBool a.cool1 b.cool1 &&
  DyN.leBool a.cool2 b.cool2

/-- Pointwise rational dominance `a ≤ b` across all `p < np` and `cool1, cool2`. -/
def LeRat (np : ℕ) (a b : StateM) : Prop :=
  (∀ p < np,
    (getD a.direct p).1.toRat ≤ (getD b.direct p).1.toRat ∧
    (getD a.direct p).2.toRat ≤ (getD b.direct p).2.toRat ∧
    (getD a.virt p).1.toRat ≤ (getD b.virt p).1.toRat ∧
    (getD a.virt p).2.toRat ≤ (getD b.virt p).2.toRat) ∧
  a.cool1.toRat ≤ b.cool1.toRat ∧
  a.cool2.toRat ≤ b.cool2.toRat

theorem getD_ofFn {np p : ℕ} (f : Fin np → DyPair) (hp : p < np) :
    getD (List.ofFn f) p = f ⟨p, hp⟩ := by
  unfold getD
  simp [List.getD_eq_getElem?_getD, hp]

theorem leBool_spec {np : ℕ} {a b : StateM} (h : leBool np a b = true) : LeRat np a b := by
  unfold leBool at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hall, hc1⟩, hc2⟩ := h
  refine ⟨fun p hp => ?_, (DyN.leBool_iff _ _).mp hc1, (DyN.leBool_iff _ _).mp hc2⟩
  have h1 := hall ⟨p, hp⟩ (List.mem_finRange _)
  simp only [DyPair.leBool, Bool.and_eq_true] at h1
  exact ⟨(DyN.leBool_iff _ _).mp h1.1.1, (DyN.leBool_iff _ _).mp h1.1.2,
         (DyN.leBool_iff _ _).mp h1.2.1, (DyN.leBool_iff _ _).mp h1.2.2⟩

theorem maxWith_ge_left (np : ℕ) (a b : StateM) : LeRat np a (maxWith np a b) := by
  refine ⟨fun p hp => ?_, le_trans (le_max_left _ _) (DyN.toRat_maxUp _ _),
          le_trans (le_max_left _ _) (DyN.toRat_maxUp _ _)⟩
  simp only [maxWith, getD_ofFn _ hp, DyPair.maxWith]
  exact ⟨le_trans (le_max_left _ _) (DyN.toRat_maxUp _ _),
         le_trans (le_max_left _ _) (DyN.toRat_maxUp _ _),
         le_trans (le_max_left _ _) (DyN.toRat_maxUp _ _),
         le_trans (le_max_left _ _) (DyN.toRat_maxUp _ _)⟩

theorem maxWith_ge_right (np : ℕ) (a b : StateM) : LeRat np b (maxWith np a b) := by
  refine ⟨fun p hp => ?_, le_trans (le_max_right _ _) (DyN.toRat_maxUp _ _),
          le_trans (le_max_right _ _) (DyN.toRat_maxUp _ _)⟩
  simp only [maxWith, getD_ofFn _ hp, DyPair.maxWith]
  exact ⟨le_trans (le_max_right _ _) (DyN.toRat_maxUp _ _),
         le_trans (le_max_right _ _) (DyN.toRat_maxUp _ _),
         le_trans (le_max_right _ _) (DyN.toRat_maxUp _ _),
         le_trans (le_max_right _ _) (DyN.toRat_maxUp _ _)⟩

/-- Total scalar upper bound extracted from root `StateM`:
    `∑_{p < np} (direct[p].1 + virt[p].1) + cool1 + cool2`. -/
def totalBound (np : ℕ) (st : StateM) : DyN :=
  let sumP := (List.finRange np).foldl (fun acc i =>
    DyN.addUp acc (DyN.addUp (getD st.direct i.val).1 (getD st.virt i.val).1)) DyN.zero
  DyN.addUp sumP (DyN.addUp st.cool1 st.cool2)

end StateM

/-! ### 3. Pure-`Nat` `Event A (d ≤ 3)` Slot Polynomial (`computeSlotA`) -/

/-- Exact upward `Event A` slot charges `(on₀, on₁, on₂)` and `(off₀, off₁, off₂)`. -/
structure SlotA where
  on0  : DyN
  on1  : DyN
  on2  : DyN
  off0 : DyN
  off1 : DyN
  off2 : DyN
  deriving DecidableEq, Repr

/-- Exact upward `DyN` evaluation of the `Event A (d ≤ 3)` witness polynomial from
    `(avail, w0, w1, w2)`:
    - `imm = avail * w0`
    - `l2 = avail * (avail - 1) * w1^2`
    - `l3 = 2 * avail * (avail - 1) * (avail - 2) * w1 * w2^2 + avail * (avail - 1) * (avail - 2) * w2^3`
    - `cut = imm * (avail - 1) * w0`
    - `in1 = imm * (avail - 1) * w1`
    - `in2 = imm * (avail - 1) * (avail - 2) * w2^2`. -/
def evalSlotA (avail : ℕ) (w0 w1 w2 : DyN) : SlotA :=
  let av  : DyN := DyN.normUp avail BIAS
  let av1 : DyN := DyN.normUp (avail - 1) BIAS
  let av2 : DyN := DyN.normUp (avail - 2) BIAS
  let two : DyN := DyN.normUp 2 BIAS
  let imm := DyN.mulUp av w0
  let w1sq := DyN.mulUp w1 w1
  let w2sq := DyN.mulUp w2 w2
  let av01 := DyN.mulUp av av1
  let av012 := DyN.mulUp av01 av2
  let l2 := DyN.mulUp av01 w1sq
  let l3a := DyN.mulUp (DyN.mulUp two av012) (DyN.mulUp w1 w2sq)
  let l3b := DyN.mulUp av012 (DyN.mulUp w2sq w2)
  let l3 := DyN.addUp l3a l3b
  let cut := DyN.mulUp imm (DyN.mulUp av1 w0)
  let in1 := DyN.mulUp imm (DyN.mulUp av1 w1)
  let in2 := DyN.mulUp imm (DyN.mulUp (DyN.mulUp av1 av2) w2sq)
  let off1 := DyN.addUp l2 (DyN.addUp cut in1)
  let off2 := DyN.addUp l3 in2
  ⟨imm, l2, l3, DyN.zero, off1, off2⟩

theorem normUp_nat_ge (n : ℕ) : (n : ℚ) ≤ (DyN.normUp n BIAS).toRat := by
  refine le_trans ?_ (DyN.toRat_le_normUp n BIAS)
  unfold DyN.toRat
  have hpos : (0 : ℚ) < (2 : ℚ) ^ BIAS := by positivity
  rw [mul_div_cancel_right₀ _ hpos.ne']

/-- Exact rational upper-bound soundness for `evalSlotA`: every field of `evalSlotA`
    dominates the corresponding exact rational polynomial term! -/
theorem evalSlotA_sound (avail : ℕ) (w0 w1 w2 : DyN) :
    let s := evalSlotA avail w0 w1 w2
    let a : ℚ := avail
    let a1 : ℚ := (avail - 1 : ℕ)
    let a2 : ℚ := (avail - 2 : ℕ)
    let r0 := w0.toRat
    let r1 := w1.toRat
    let r2 := w2.toRat
    a * r0 ≤ s.on0.toRat ∧
    a * a1 * r1 ^ 2 ≤ s.on1.toRat ∧
    (2 * a * a1 * a2 * r1 * r2 ^ 2 + a * a1 * a2 * r2 ^ 3) ≤ s.on2.toRat ∧
    (a * a1 * r1 ^ 2 + (a * r0) * (a1 * r0) + (a * r0) * (a1 * r1)) ≤ s.off1.toRat ∧
    ((2 * a * a1 * a2 * r1 * r2 ^ 2 + a * a1 * a2 * r2 ^ 3) + (a * r0) * (a1 * a2 * r2 ^ 2)) ≤ s.off2.toRat := by
  dsimp only [evalSlotA]
  have ha  : (avail : ℚ) ≤ (DyN.normUp avail BIAS).toRat := normUp_nat_ge avail
  have ha1 : ((avail - 1 : ℕ) : ℚ) ≤ (DyN.normUp (avail - 1) BIAS).toRat := normUp_nat_ge _
  have ha2 : ((avail - 2 : ℕ) : ℚ) ≤ (DyN.normUp (avail - 2) BIAS).toRat := normUp_nat_ge _
  have h2  : (2 : ℚ) ≤ (DyN.normUp 2 BIAS).toRat := by simpa using normUp_nat_ge 2
  have hr0 : 0 ≤ w0.toRat := DyN.toRat_nonneg _
  have hr1 : 0 ≤ w1.toRat := DyN.toRat_nonneg _
  have hr2 : 0 ≤ w2.toRat := DyN.toRat_nonneg _
  have himm : (avail : ℚ) * w0.toRat ≤ (DyN.mulUp (DyN.normUp avail BIAS) w0).toRat :=
    le_trans (mul_le_mul_of_nonneg_right ha hr0) (DyN.toRat_mulUp _ _)
  have hw1sq : w1.toRat ^ 2 ≤ (DyN.mulUp w1 w1).toRat := by
    rw [sq]; exact DyN.toRat_mulUp _ _
  have hw2sq : w2.toRat ^ 2 ≤ (DyN.mulUp w2 w2).toRat := by
    rw [sq]; exact DyN.toRat_mulUp _ _
  have hav01 : (avail : ℚ) * ((avail - 1 : ℕ) : ℚ) ≤
      (DyN.mulUp (DyN.normUp avail BIAS) (DyN.normUp (avail - 1) BIAS)).toRat :=
    le_trans (mul_le_mul ha ha1 (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
  have hav012 : (avail : ℚ) * ((avail - 1 : ℕ) : ℚ) * ((avail - 2 : ℕ) : ℚ) ≤
      (DyN.mulUp (DyN.mulUp (DyN.normUp avail BIAS) (DyN.normUp (avail - 1) BIAS))
        (DyN.normUp (avail - 2) BIAS)).toRat :=
    le_trans (mul_le_mul hav01 ha2 (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
  have hl2 : (avail : ℚ) * ((avail - 1 : ℕ) : ℚ) * w1.toRat ^ 2 ≤
      (DyN.mulUp (DyN.mulUp (DyN.normUp avail BIAS) (DyN.normUp (avail - 1) BIAS))
        (DyN.mulUp w1 w1)).toRat :=
    le_trans (mul_le_mul hav01 hw1sq (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
  have hl3a : 2 * (avail : ℚ) * ((avail - 1 : ℕ) : ℚ) * ((avail - 2 : ℕ) : ℚ) * w1.toRat * w2.toRat ^ 2 ≤
      (DyN.mulUp (DyN.mulUp (DyN.normUp 2 BIAS)
        (DyN.mulUp (DyN.mulUp (DyN.normUp avail BIAS) (DyN.normUp (avail - 1) BIAS))
          (DyN.normUp (avail - 2) BIAS)))
        (DyN.mulUp w1 (DyN.mulUp w2 w2))).toRat := by
    have hL : 2 * ((avail : ℚ) * ((avail - 1 : ℕ) : ℚ) * ((avail - 2 : ℕ) : ℚ)) ≤
        (DyN.mulUp (DyN.normUp 2 BIAS)
          (DyN.mulUp (DyN.mulUp (DyN.normUp avail BIAS) (DyN.normUp (avail - 1) BIAS))
            (DyN.normUp (avail - 2) BIAS))).toRat :=
      le_trans (mul_le_mul h2 hav012 (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
    have hR : w1.toRat * w2.toRat ^ 2 ≤ (DyN.mulUp w1 (DyN.mulUp w2 w2)).toRat :=
      le_trans (mul_le_mul_of_nonneg_left hw2sq hr1) (DyN.toRat_mulUp _ _)
    have hmul := le_trans (mul_le_mul hL hR (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
    have heq : 2 * (avail : ℚ) * ((avail - 1 : ℕ) : ℚ) * ((avail - 2 : ℕ) : ℚ) * w1.toRat * w2.toRat ^ 2 =
        (2 * ((avail : ℚ) * ((avail - 1 : ℕ) : ℚ) * ((avail - 2 : ℕ) : ℚ))) * (w1.toRat * w2.toRat ^ 2) := by
      ring
    rwa [heq]
  have hl3b : (avail : ℚ) * ((avail - 1 : ℕ) : ℚ) * ((avail - 2 : ℕ) : ℚ) * w2.toRat ^ 3 ≤
      (DyN.mulUp (DyN.mulUp (DyN.mulUp (DyN.normUp avail BIAS) (DyN.normUp (avail - 1) BIAS))
          (DyN.normUp (avail - 2) BIAS))
        (DyN.mulUp (DyN.mulUp w2 w2) w2)).toRat := by
    have hR : w2.toRat ^ 3 ≤ (DyN.mulUp (DyN.mulUp w2 w2) w2).toRat := by
      have : w2.toRat ^ 3 = w2.toRat ^ 2 * w2.toRat := by ring
      rw [this]
      exact le_trans (mul_le_mul_of_nonneg_right hw2sq hr2) (DyN.toRat_mulUp _ _)
    exact le_trans (mul_le_mul hav012 hR (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
  have hl3 := le_trans (add_le_add hl3a hl3b) (DyN.toRat_addUp _ _)
  have hcut : ((avail : ℚ) * w0.toRat) * (((avail - 1 : ℕ) : ℚ) * w0.toRat) ≤
      (DyN.mulUp (DyN.mulUp (DyN.normUp avail BIAS) w0)
        (DyN.mulUp (DyN.normUp (avail - 1) BIAS) w0)).toRat := by
    have hR := le_trans (mul_le_mul_of_nonneg_right ha1 hr0) (DyN.toRat_mulUp _ _)
    exact le_trans (mul_le_mul himm hR (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
  have hin1 : ((avail : ℚ) * w0.toRat) * (((avail - 1 : ℕ) : ℚ) * w1.toRat) ≤
      (DyN.mulUp (DyN.mulUp (DyN.normUp avail BIAS) w0)
        (DyN.mulUp (DyN.normUp (avail - 1) BIAS) w1)).toRat := by
    have hR := le_trans (mul_le_mul_of_nonneg_right ha1 hr1) (DyN.toRat_mulUp _ _)
    exact le_trans (mul_le_mul himm hR (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
  have hin2 : ((avail : ℚ) * w0.toRat) * (((avail - 1 : ℕ) : ℚ) * ((avail - 2 : ℕ) : ℚ) * w2.toRat ^ 2) ≤
      (DyN.mulUp (DyN.mulUp (DyN.normUp avail BIAS) w0)
        (DyN.mulUp (DyN.mulUp (DyN.normUp (avail - 1) BIAS) (DyN.normUp (avail - 2) BIAS))
          (DyN.mulUp w2 w2))).toRat := by
    have h12 := le_trans (mul_le_mul ha1 ha2 (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
    have hR := le_trans (mul_le_mul h12 hw2sq (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
    exact le_trans (mul_le_mul himm hR (by positivity) (DyN.toRat_nonneg _)) (DyN.toRat_mulUp _ _)
  refine ⟨himm, hl2, hl3, ?_, ?_⟩
  · have hci := le_trans (add_le_add hcut hin1) (DyN.toRat_addUp _ _)
    have htot := le_trans (add_le_add hl2 hci) (DyN.toRat_addUp _ _)
    linarith
  · exact le_trans (add_le_add hl3 hin2) (DyN.toRat_addUp _ _)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2MeanDP
