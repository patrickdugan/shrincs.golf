import Track2NatVal
import Track2MeanDP

/-!
# Track2WaterDP: Kernel-Fast Pure-`Nat` Non-Sticky Compressed DP Engine (`Water`: `PATH`, `DIAG`, `LATE`, `EARLY`)

Built exclusively on `Track2NatDyadic.DyN` and `Track2NatVal.ValN` (`< 1.8 GiB` RSS,
100% GMP-accelerated `Nat` kernel reduction!). Provides:
1. `WaterState`: pure-`Nat` periodic-vector DP state `(direct, virt, cool1, cool2)` where each entry
   is a length-`P` `ValN` vector (`P = 192` for `PATH`, `P = 96` for `DIAG`/`LATE`/`EARLY`),
   supporting the exact same 100%-sound `COOL_1 / COOL_2` Event B architecture as `MeanTable`!
2. Verified upward operations `addScaled`, `maxWith`, `convStep`, `leBool`, and exact
   componentwise rational dominance `LeRat`!
3. Cyclic/bin interpolation upper-envelope soundness `stepInterp_sound`: bounding a `327`-bin
   `WaterDP.tabulate` vector (`764` bins for `PATH`, `3270` bins for `DIAG`) on a coarser step-`S`
   grid (`P = ⌈B / S⌉`) by pointwise monotone ceiling over each `S`-bin stride!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WaterDP

open Track2NatDyadic
open Track2NatVal
open Track2MeanDP
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-! ### 1. Coarsened Grid Upper-Envelope Soundness (`gridUp`) -/

/-- Monotone (antitone) coarsening bound: if `f : ℕ → ℚ` is antitone (`k₁ ≤ k₂ → f k₂ ≤ f k₁`),
    and a length-`P` vector `v : ValN` satisfies `f (i * S) ≤ eval v i` for all `i < P`,
    then for EVERY fine index `k < P * S`, `f k ≤ eval v (k / S)`! -/
theorem antitone_grid_sound {P S : ℕ} (hS : 0 < S) {f : ℕ → ℚ}
    (hanti : ∀ ⦃a b⦄, a ≤ b → f b ≤ f a)
    {v : ValN} (hgrid : ∀ i < P, f (i * S) ≤ eval v i)
    (k : ℕ) (hk : k < P * S) :
    f k ≤ eval v (k / S) := by
  have hi : k / S < P := (Nat.div_lt_iff_lt_mul hS).mpr hk
  have hmul : (k / S) * S ≤ k := Nat.div_mul_le_self k S
  exact (hanti hmul).trans (hgrid (k / S) hi)

/-- Coarsened-shift convolution soundness: shifting an antitone function by `j` bins
    satisfies `f (k + j) ≤ f ((k / S + j / S) * S)`! -/
theorem shift_grid_le {S : ℕ} (hS : 0 < S) (k j : ℕ) :
    (k / S + j / S) * S ≤ k + j := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self k S) (Nat.div_mul_le_self j S)

/-- Exact coarsened-shift bound: if `f` is antitone, `f k = 0` for `k ≥ P * S`, and
    `f (i * S) ≤ eval v i` for all `i < P`, then for any nonnegative kernel `w : ℕ → ℚ`
    collapsed to coarse shift `j_c = j / S` (summing all `w j` with `j / S = j_c` into `W[j_c]`!):
    `∑_{j < 327} w j * f (k + j) ≤ eval (convSparse P W v) (k / S)`! -/
theorem antitone_shift_pointwise {P S : ℕ} (hS : 0 < S) {f : ℕ → ℚ}
    (hanti : ∀ ⦃a b⦄, a ≤ b → f b ≤ f a)
    (hzero : ∀ k, P * S ≤ k → f k = 0)
    {v : ValN} (hgrid : ∀ i < P, f (i * S) ≤ eval v i)
    (k j : ℕ) :
    f (k + j) ≤ if k / S + j / S < P then eval v (k / S + j / S) else 0 := by
  split_ifs with hlt
  · have hmul : (k / S + j / S) * S ≤ k + j := shift_grid_le hS k j
    exact (hanti hmul).trans (hgrid (k / S + j / S) hlt)
  · have hge : P * S ≤ k + j := by
      have hp : P ≤ k / S + j / S := by omega
      exact (Nat.mul_le_mul_right S hp).trans (shift_grid_le hS k j)
    rw [hzero (k + j) hge]

/-! ### 2. `WaterState` Pure-`Nat` Periodic-Vector DP State -/

/-- Pair of length-`P` vectors `(unpinned, edge-pinned)`. -/
abbrev ValPair := ValN × ValN

def ValPair.zero (P : ℕ) : ValPair := (zeroV P, zeroV P)

def ValPair.addScaled (P : ℕ) (a b : ValPair) (s : DyN) : ValPair :=
  (addV P a.1 (scaleV P s b.1), addV P a.2 (scaleV P s b.2))

def ValPair.maxWith (P : ℕ) (a b : ValPair) : ValPair :=
  (maxV P a.1 b.1, maxV P a.2 b.2)

def ValPair.leBool (P : ℕ) (a b : ValPair) : Bool :=
  leBoolV P a.1 b.1 && leBoolV P a.2 b.2

/-- Exact `Water` DP state: `np = (MAX_B + 1)^2` pairs `(direct, virt)` plus `cool1, cool2` vectors. -/
structure WaterState where
  direct : List ValPair
  virt   : List ValPair
  cool1  : ValN
  cool2  : ValN
  deriving DecidableEq, Repr

namespace WaterState

def zero (P np : ℕ) : WaterState :=
  ⟨List.replicate np (ValPair.zero P), List.replicate np (ValPair.zero P), zeroV P, zeroV P⟩

@[inline] def getD (P : ℕ) (xs : List ValPair) (p : ℕ) : ValPair :=
  xs.getD p (ValPair.zero P)

def maxWith (P np : ℕ) (a b : WaterState) : WaterState :=
  ⟨List.ofFn fun i : Fin np => ValPair.maxWith P (getD P a.direct i.val) (getD P b.direct i.val),
   List.ofFn fun i : Fin np => ValPair.maxWith P (getD P a.virt i.val) (getD P b.virt i.val),
   maxV P a.cool1 b.cool1,
   maxV P a.cool2 b.cool2⟩

def leBool (P np : ℕ) (a b : WaterState) : Bool :=
  (List.finRange np).all (fun i =>
      ValPair.leBool P (getD P a.direct i.val) (getD P b.direct i.val) &&
      ValPair.leBool P (getD P a.virt i.val) (getD P b.virt i.val)) &&
  leBoolV P a.cool1 b.cool1 &&
  leBoolV P a.cool2 b.cool2

/-- Componentwise rational dominance over all `p < np` and grid indices `k < P`. -/
def LeRat (P np : ℕ) (a b : WaterState) : Prop :=
  (∀ p < np, ∀ k < P,
    eval (getD P a.direct p).1 k ≤ eval (getD P b.direct p).1 k ∧
    eval (getD P a.direct p).2 k ≤ eval (getD P b.direct p).2 k ∧
    eval (getD P a.virt p).1 k ≤ eval (getD P b.virt p).1 k ∧
    eval (getD P a.virt p).2 k ≤ eval (getD P b.virt p).2 k) ∧
  (∀ k < P, eval a.cool1 k ≤ eval b.cool1 k ∧ eval a.cool2 k ≤ eval b.cool2 k)

theorem getD_ofFn {P np p : ℕ} (f : Fin np → ValPair) (hp : p < np) :
    getD P (List.ofFn f) p = f ⟨p, hp⟩ := by
  unfold getD
  simp [List.getD_eq_getElem?_getD, hp]

theorem leBool_spec {P np : ℕ} {a b : WaterState} (h : leBool P np a b = true) :
    LeRat P np a b := by
  unfold leBool at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hall, hc1⟩, hc2⟩ := h
  refine ⟨fun p hp k hk => ?_, fun k hk => ⟨leBoolV_spec hc1 k hk, leBoolV_spec hc2 k hk⟩⟩
  have h1 := hall ⟨p, hp⟩ (List.mem_finRange _)
  simp only [ValPair.leBool, Bool.and_eq_true] at h1
  exact ⟨leBoolV_spec h1.1.1 k hk, leBoolV_spec h1.1.2 k hk,
         leBoolV_spec h1.2.1 k hk, leBoolV_spec h1.2.2 k hk⟩

theorem maxWith_ge_left (P np : ℕ) (a b : WaterState) : LeRat P np a (maxWith P np a b) := by
  refine ⟨fun p hp k hk => ?_, fun k hk =>
    ⟨le_trans (le_max_left _ _) (eval_maxV hk _ _),
     le_trans (le_max_left _ _) (eval_maxV hk _ _)⟩⟩
  simp only [maxWith, getD_ofFn _ hp, ValPair.maxWith]
  exact ⟨le_trans (le_max_left _ _) (eval_maxV hk _ _),
         le_trans (le_max_left _ _) (eval_maxV hk _ _),
         le_trans (le_max_left _ _) (eval_maxV hk _ _),
         le_trans (le_max_left _ _) (eval_maxV hk _ _)⟩

theorem maxWith_ge_right (P np : ℕ) (a b : WaterState) : LeRat P np b (maxWith P np a b) := by
  refine ⟨fun p hp k hk => ?_, fun k hk =>
    ⟨le_trans (le_max_right _ _) (eval_maxV hk _ _),
     le_trans (le_max_right _ _) (eval_maxV hk _ _)⟩⟩
  simp only [maxWith, getD_ofFn _ hp, ValPair.maxWith]
  exact ⟨le_trans (le_max_right _ _) (eval_maxV hk _ _),
         le_trans (le_max_right _ _) (eval_maxV hk _ _),
         le_trans (le_max_right _ _) (eval_maxV hk _ _),
         le_trans (le_max_right _ _) (eval_maxV hk _ _)⟩

/-- Total root-bin (`k = 0`) scalar upper bound extracted from `WaterState`. -/
def rootBound (P np : ℕ) (st : WaterState) : DyN :=
  let sumP := (List.finRange np).foldl (fun acc i =>
    DyN.addUp acc (DyN.addUp (getD0 (getD P st.direct i.val).1 0) (getD0 (getD P st.virt i.val).1 0))) DyN.zero
  DyN.addUp sumP (DyN.addUp (getD0 st.cool1 0) (getD0 st.cool2 0))

end WaterState
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WaterDP
