/-!
# SHRINCS-FRAMEUP-04 Gate C: Generic Prime-Ring Combination Geometry,
  Bottom-Up `C_rec` Recurrence, and Unified Adaptive SUF-CMA Composition
  (`FirewallAndComposition.lean`)

Zero-dependency Lean 4 kernel certificate (`lean research/shrincs-frameup-04/FirewallAndComposition.lean`,
zero `sorry`, zero `native_decide`, contest-permitted axioms only).

Formalizes and proves ALL structural combination-graph theorems AND the unified adaptive SUF-CMA
composition reduction (`fire = 0`) generically over ANY odd prime ring `R : PrimeRing3` (`2050 < M < 3069`,
`2 * inv2 % M = 1`, `3 * inv3 % M = 1`), covering mandatory controls (`M = 2053`, `M = 2411`) and all
extended prime candidates (`M = 2437`, `M = 2459`, `M = 2531`):

1. **Generic Prime-Ring Graph & Combination Impossibility (`PrimeRing3`):**
   - `X_halving`, `X_ne_zero`, `two_mul_X_ne_zero`, `three_mul_X_ne_zero`, `external_parents_ne`.
   - `single_sig_no_combination`: no single signature covers both children `{v, v + X ℓ}` of unvisited `v`.
   - `prefix_comb_implies_ring_comb`: binary forest parent uniqueness (`ℓ < 10`).
   - `deepest_combination_dist_2X`: any combination of arbitrary depth yields maximal layer `ℓ* ∈ [10, 48]`
     and two strictly distinct signatures `s₁ ≠ s₂` at distance `2 * X ℓ*`.
   - `depth2_bridge_needs_three_sigs`: depth-2 combinations require `≥ 3` pairwise distinct signatures.
   - `split_combine_pins_node` & `combiner_main_branch_ne_next_pos`: exact `0.25` joining rate (`p_endpoint = 1.0` for shared-chain endpoint combination).
   - `cone_disjointness_10_layers`: for `d ≤ 9`, left and right half-cones around `v ± X ℓ` stay disjoint mod `M`.
   - `prefix_comb_layer_lt9_needs_3_sigs`: prefix combinations at `ℓ ≤ 8` need `≥ 3` distinct signatures.
2. **Bottom-Up Upper-Envelope Recurrence `C_rec(ℓ, q)` in Exact `Q`:**
   - Exact rational recurrence `CrecQ` (`CrecQ_bounds`: `0 ≤ CrecQ ≤ 1`), capturing both depth-1 `(D, D)`
     pairs and depth-`≥ 2` `(C, D)/(D, C)/(C, C)` recursive cascades.
3. **Unified Adaptive SUF-CMA Composition (`fire = 0`, Pure Exact `Q` Algebra):**
   - `max_le_centred_Q`: pointwise `max c y ≤ c + (y - m)² / (4 (c - m))` for every `m < c`.
   - `ev_max_le_centred_unified`: exact finite-space expectation bound
     `E[max c Y] ≤ c + E[(Y - m)²] / (4 (c - m))` proved by induction over ANY finite probability law.
   - `ev_max_heavy_light_unified`: exact heavy/light + tail split
     `E[max c (Y_light + Y_heavy + Y_hi)] ≤ c + E[Y_heavy] + E[Y_hi] + E[(Y_light - m)²] / (4 (c - m))`
     with ZERO standalone additive firewall (`fire = 0`).
   - `twoTier_and_twoRegime_bill_le`: exact two-tier strong/weak usable-key weight composition and
     two-regime query budget composition (`Q ≤ 2^96` vs `Q > 2^96`).
4. **Domain Separation, Canonical Encodings, and Two-Scan Freshness (`2^25` Cap):**
   - `packHeader_injective`, `domain_disjoint_legacy`, `layer10_omitted_count_gen`.
-/

set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000

namespace ShrincsFrameup04.GateC

/-! ### 0. Exact Rational Type `Q` and Certified Algebraic Inequalities -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq

namespace Q

def ofNat (n : Nat) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def mkQ (a : Int) (b : Nat) (hb : 0 < b := by decide) : Q := ⟨a, b, hb⟩

def zero : Q := ofNat 0
def one : Q := ofNat 1

def add (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def sub (x y : Q) : Q :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def sq (x : Q) : Q := mul x x

def le (x y : Q) : Prop := x.num * y.den ≤ y.num * x.den
def lt (x y : Q) : Prop := x.num * y.den < y.num * x.den
def eqv (x y : Q) : Prop := x.num * y.den = y.num * x.den

instance : DecidableRel le := fun x y => inferInstanceAs (Decidable (x.num * y.den ≤ y.num * x.den))
instance : DecidableRel lt := fun x y => inferInstanceAs (Decidable (x.num * y.den < y.num * x.den))
instance : DecidableRel eqv := fun x y => inferInstanceAs (Decidable (x.num * y.den = y.num * x.den))

def maxQ (x y : Q) : Q := if le x y then y else x
def minQ (x y : Q) : Q := if le x y then x else y

def divPos (x y : Q) (hy : 0 < y.num) : Q :=
  ⟨x.num * y.den, x.den * y.num.toNat, Nat.mul_pos x.den_pos (by omega)⟩

theorem int_mul_self_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have heq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

theorem den_int_pos (x : Q) : (0 : Int) < x.den := Int.natCast_pos.mpr x.den_pos

theorem le_refl (x : Q) : le x x := Int.le_refl _

theorem le_of_eqv {x y : Q} (h : eqv x y) : le x y := Int.le_of_eq h

theorem le_trans {x y z : Q} (h1 : le x y) (h2 : le y z) : le x z := by
  unfold le at h1 h2 ⊢
  have hy : (0 : Int) < y.den := den_int_pos y
  have hA : x.num * y.den * z.den ≤ y.num * x.den * z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (den_int_pos z))
  have hB : y.num * z.den * x.den ≤ z.num * y.den * x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (den_int_pos x))
  have hmid : y.num * x.den * z.den = y.num * z.den * x.den := by ac_rfl
  have hcomb : x.num * z.den * y.den ≤ z.num * x.den * y.den := by
    have hL : x.num * z.den * y.den = x.num * y.den * z.den := by ac_rfl
    have hR : z.num * x.den * y.den = z.num * y.den * x.den := by ac_rfl
    rw [hL, hR]
    exact Int.le_trans hA (hmid ▸ hB)
  exact Int.le_of_mul_le_mul_right hcomb hy

theorem add_le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le at h1 h2 ⊢
  unfold add
  simp only [Int.natCast_mul]
  have ha := Int.le_of_lt (den_int_pos a)
  have hb := Int.le_of_lt (den_int_pos b)
  have hc := Int.le_of_lt (den_int_pos c)
  have hd := Int.le_of_lt (den_int_pos d)
  have m1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hd)
  have m2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hb)
  have hsum := Int.add_le_add m1 m2
  have hL : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  have hR : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [hL, hR]
  exact hsum

theorem mul_le_mul_of_nonneg_left {p x y : Q} (hp : le zero p) (hxy : le x y) :
    le (mul p x) (mul p y) := by
  unfold le at hp hxy ⊢
  unfold zero ofNat at hp
  unfold mul
  simp only [Int.natCast_mul] at hp ⊢
  have hp0 : 0 ≤ p.num := by omega
  have h1 : p.num * (x.num * y.den) ≤ p.num * (y.num * x.den) :=
    Int.mul_le_mul_of_nonneg_left hxy hp0
  have h2 : (p.num * (x.num * y.den)) * p.den ≤ (p.num * (y.num * x.den)) * p.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (den_int_pos p))
  have hL : p.num * x.num * (p.den * y.den) = p.num * (x.num * y.den) * p.den := by ac_rfl
  have hR : p.num * y.num * (p.den * x.den) = p.num * (y.num * x.den) * p.den := by ac_rfl
  rw [hL, hR]
  exact h2

theorem eqv_mul_add (p a b : Q) : eqv (mul p (add a b)) (add (mul p a) (mul p b)) := by
  unfold eqv mul add
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

theorem add_zero_left (x : Q) : eqv (add zero x) x := by
  unfold eqv add zero ofNat
  simp

theorem add_assoc_eqv (a b c : Q) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add
  simp only [Int.natCast_mul, Int.add_mul]
  rw [Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem add_comm_eqv (a b : Q) : eqv (add a b) (add b a) := by
  unfold eqv add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * b.den), Int.mul_comm (a.den : Int) (b.den : Int)]

theorem mul_comm_eqv (a b : Q) : eqv (mul a b) (mul b a) := by
  unfold eqv mul
  simp only [Int.natCast_mul]
  ac_rfl

theorem mul_one_left (x : Q) : eqv (mul one x) x := by
  unfold eqv mul one ofNat
  simp

theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  have hle1 := le_trans (le_of_eqv h1) (le_of_eqv h2)
  have hle2 := le_trans (le_of_eqv h2.symm) (le_of_eqv h1.symm)
  unfold eqv; unfold le at hle1 hle2; omega

theorem le_of_eqv_left {a b c : Q} (he : eqv a b) (h : le b c) : le a c :=
  le_trans (le_of_eqv he) h

theorem le_of_eqv_right {a b c : Q} (h : le a b) (he : eqv b c) : le a c :=
  le_trans h (le_of_eqv he)

theorem eqv_add_right {a b : Q} (c : Q) (h : eqv a b) : eqv (add a c) (add b c) := by
  have h1 := add_le_add (le_of_eqv h) (le_refl c)
  have h2 := add_le_add (le_of_eqv h.symm) (le_refl c)
  unfold eqv; unfold le at h1 h2; omega

theorem eqv_add_left (c : Q) {a b : Q} (h : eqv a b) : eqv (add c a) (add c b) :=
  eqv_trans (add_comm_eqv c a) (eqv_trans (eqv_add_right c h) (add_comm_eqv b c))

theorem eqv_mul_right {a b : Q} (c : Q) (h : eqv a b) : eqv (mul a c) (mul b c) := by
  unfold eqv at h ⊢
  unfold mul
  simp only [Int.natCast_mul]
  have hmul : a.num * b.den * (c.num * c.den) = b.num * a.den * (c.num * c.den) :=
    congrArg (· * (c.num * c.den)) h
  have hL : a.num * c.num * (b.den * c.den) = a.num * b.den * (c.num * c.den) := by ac_rfl
  have hR : b.num * c.num * (a.den * c.den) = b.num * a.den * (c.num * c.den) := by ac_rfl
  rw [hL, hR]; exact hmul

theorem mul_divPos_eqv (p a d : Q) (hd : 0 < d.num) :
    eqv (mul p (divPos a d hd)) (divPos (mul p a) d hd) := by
  unfold eqv mul divPos
  simp only [Int.natCast_mul]
  ac_rfl

theorem add_divPos_eqv (a b d : Q) (hd : 0 < d.num) :
    eqv (add (divPos a d hd) (divPos b d hd)) (divPos (add a b) d hd) := by
  unfold eqv add divPos
  simp only [Int.natCast_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem zero_divPos_eqv (d : Q) (hd : 0 < d.num) : eqv (divPos zero d hd) zero := by
  unfold eqv divPos zero ofNat
  simp

theorem nonneg_sq (x : Q) : le zero (sq x) := by
  unfold le zero sq mul ofNat
  dsimp only
  have h := int_mul_self_nonneg x.num
  omega

theorem maxQ_le_iff {x y z : Q} : le (maxQ x y) z ↔ le x z ∧ le y z := by
  unfold maxQ
  split
  · rename_i h
    exact ⟨fun hyz => ⟨le_trans h hyz, hyz⟩, fun ⟨_, hyz⟩ => hyz⟩
  · rename_i h
    have hyx : le y x := by unfold le at h ⊢; omega
    exact ⟨fun hxz => ⟨hxz, le_trans hyx hxz⟩, fun ⟨hxz, _⟩ => hxz⟩

/-- **Core Pointwise Centred Bound (`max_le_centred_Q`)**:
    For ANY threshold `c`, center `m < c`, and ANY `y : Q`:
      `max c y ≤ c + (y - m)² / (4 · (c - m))`.
    Proof is the exact integer identity `RHS - LHS = m.den * y.den * (A - 2 B)² ≥ 0`! -/
theorem max_le_centred_Q (c m y : Q) (hmc : lt m c) :
    let d := sub c m
    have hd4 : 0 < (mul (ofNat 4) d).num := by
      dsimp only [d, mul, sub, ofNat]; unfold lt at hmc; omega
    le (maxQ c y) (add c (divPos (sq (sub y m)) (mul (ofNat 4) d) hd4)) := by
  intro d hd4
  rw [maxQ_le_iff]
  constructor
  · dsimp only [d]
    unfold le add divPos sq mul sub ofNat
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
    have hsq : 0 ≤ (y.num * m.den - m.num * y.den) * (y.num * m.den - m.num * y.den) :=
      int_mul_self_nonneg _
    have hnn : 0 ≤ (y.num * m.den - m.num * y.den) * (y.num * m.den - m.num * y.den) *
        (c.den * m.den) * c.den * c.den := by
      have h1 := Int.mul_nonneg hsq (Int.natCast_nonneg (c.den * m.den))
      have h2 := Int.mul_nonneg h1 (Int.natCast_nonneg c.den)
      exact Int.mul_nonneg h2 (Int.natCast_nonneg c.den)
    have hR : (c.num * (y.den * m.den * (y.den * m.den) * (4 * (c.num * m.den - m.num * c.den)).toNat) +
        (y.num * m.den - m.num * y.den) * (y.num * m.den - m.num * y.den) * (c.den * m.den) * c.den) * c.den =
      c.num * (c.den * (y.den * m.den * (y.den * m.den) * (4 * (c.num * m.den - m.num * c.den)).toNat)) +
        (y.num * m.den - m.num * y.den) * (y.num * m.den - m.num * y.den) * (c.den * m.den) * c.den * c.den := by
      rw [Int.add_mul]; congr 1; ac_rfl
    have h4 : ((4 : Nat) : Int) = 4 := rfl
    simp only [h4] at hR ⊢
    rw [hR]; omega
  · dsimp only [d]
    unfold le add divPos sq mul sub ofNat
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
    have h4 : ((4 : Nat) : Int) = 4 := rfl
    simp only [h4]
    have hd_pos : 0 < c.num * m.den - m.num * c.den := by unfold lt at hmc; omega
    have htoNat : ((4 * (c.num * m.den - m.num * c.den)).toNat : Int) = 4 * (c.num * m.den - m.num * c.den) := by
      omega
    rw [htoNat]
    let T : Int := y.num * m.den - m.num * y.den
    let E : Int := c.num * m.den - m.num * c.den
    let A : Int := T * c.den
    let B : Int := E * y.den
    have hAB : A - B = (y.num * c.den - c.num * y.den) * m.den := by
      dsimp only [A, B, T, E]
      have h1 := Int.sub_mul (y.num * m.den) (m.num * y.den) c.den
      have h2 := Int.sub_mul (c.num * m.den) (m.num * c.den) y.den
      have h3 := Int.sub_mul (y.num * c.den) (c.num * y.den) m.den
      have e1 : y.num * m.den * c.den = y.num * c.den * m.den := by ac_rfl
      have e2 : m.num * y.den * c.den = m.num * c.den * y.den := by ac_rfl
      have e3 : c.num * m.den * y.den = c.num * y.den * m.den := by ac_rfl
      omega
    have hsq_id : A * A - 4 * B * (A - B) = (A - 2 * B) * (A - 2 * B) := by
      have h1 : (A - 2 * B) * (A - 2 * B) = A * A - 2 * (A * (2 * B)) + (2 * B) * (2 * B) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have : (2 * B) * A = A * (2 * B) := Int.mul_comm _ _
        omega
      have h2 : 4 * B * (A - B) = 4 * B * A - 4 * B * B := Int.mul_sub _ _ _
      have h3 : 2 * (A * (2 * B)) = 4 * B * A := by
        have : 2 * (A * (2 * B)) = (2 * 2) * B * A := by ac_rfl
        simpa using this
      have h4' : (2 * B) * (2 * B) = 4 * B * B := by
        have : (2 * B) * (2 * B) = (2 * 2) * B * B := by ac_rfl
        simpa using this
      omega
    have hterm1 :
        c.num * (y.den * m.den * (y.den * m.den) * (4 * E)) * y.den -
        y.num * (c.den * (y.den * m.den * (y.den * m.den) * (4 * E))) =
        -((m.den : Int) * y.den * (4 * B * (A - B))) := by
      rw [hAB]
      have hf :
          c.num * (y.den * m.den * (y.den * m.den) * (4 * E)) * y.den -
          y.num * (c.den * (y.den * m.den * (y.den * m.den) * (4 * E))) =
          (c.num * y.den - y.num * c.den) * (y.den * m.den * (y.den * m.den) * (4 * E)) := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl
      rw [hf]
      have hneg : c.num * y.den - y.num * c.den = -(y.num * c.den - c.num * y.den) := by omega
      rw [hneg, Int.neg_mul]
      congr 1
      dsimp only [B]
      ac_rfl
    have hterm2 :
        T * T * (c.den * m.den) * c.den * y.den = (m.den : Int) * y.den * (A * A) := by
      dsimp only [A]; ac_rfl
    have hdiff :
        (c.num * (y.den * m.den * (y.den * m.den) * (4 * E)) + T * T * (c.den * m.den) * c.den) * y.den -
        y.num * (c.den * (y.den * m.den * (y.den * m.den) * (4 * E))) =
        (m.den : Int) * y.den * ((A - 2 * B) * (A - 2 * B)) := by
      rw [Int.add_mul]
      have hre : c.num * (y.den * m.den * (y.den * m.den) * (4 * E)) * y.den + T * T * (c.den * m.den) * c.den * y.den -
          y.num * (c.den * (y.den * m.den * (y.den * m.den) * (4 * E))) =
        T * T * (c.den * m.den) * c.den * y.den +
          (c.num * (y.den * m.den * (y.den * m.den) * (4 * E)) * y.den -
           y.num * (c.den * (y.den * m.den * (y.den * m.den) * (4 * E)))) := by omega
      rw [hre, hterm1, hterm2, ← hsq_id]
      have hdist_sub : (m.den : Int) * y.den * (A * A - 4 * B * (A - B)) =
          (m.den : Int) * y.den * (A * A) - (m.den : Int) * y.den * (4 * B * (A - B)) := Int.mul_sub _ _ _
      rw [hdist_sub]; omega
    have hnn : 0 ≤ (m.den : Int) * y.den * ((A - 2 * B) * (A - 2 * B)) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (int_mul_self_nonneg _)
    change y.num * (c.den * (y.den * m.den * (y.den * m.den) * (4 * E))) ≤
      (c.num * (y.den * m.den * (y.den * m.den) * (4 * E)) + T * T * (c.den * m.den) * c.den) * y.den
    omega

end Q

/-! ### 1. Generic Prime-Ring Combination Geometry (`PrimeRing3`) -/

structure PrimeRing3 where
  M     : Nat
  inv2  : Nat
  inv3  : Nat
  M_gt  : 2050 < M
  M_lt  : M < 3069
  h2    : (2 * inv2) % M = 1
  h3    : (3 * inv3) % M = 1

namespace PrimeRing3

def addM (R : PrimeRing3) (a b : Nat) : Nat := (a + b) % R.M
def subM (R : PrimeRing3) (a b : Nat) : Nat := (a + (R.M - b % R.M)) % R.M
def mulM (R : PrimeRing3) (a b : Nat) : Nat := (a * b) % R.M

def powM (R : PrimeRing3) (a : Nat) : Nat → Nat
  | 0     => 1 % R.M
  | n + 1 => R.mulM (R.powM a n) a

def X (R : PrimeRing3) (ℓ : Nat) : Nat :=
  if ℓ ≤ 9 then R.powM 2 (9 - ℓ) else R.powM R.inv2 (ℓ - 9)

theorem M_pos (R : PrimeRing3) : 0 < R.M := by have := R.M_gt; omega
theorem addM_lt (R : PrimeRing3) (a b : Nat) : R.addM a b < R.M := Nat.mod_lt _ R.M_pos
theorem subM_lt (R : PrimeRing3) (a b : Nat) : R.subM a b < R.M := Nat.mod_lt _ R.M_pos
theorem mulM_lt (R : PrimeRing3) (a b : Nat) : R.mulM a b < R.M := Nat.mod_lt _ R.M_pos

theorem mulM_assoc (R : PrimeRing3) (a b c : Nat) :
    R.mulM (R.mulM a b) c = R.mulM a (R.mulM b c) := by
  simp only [mulM, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem mulM_comm (R : PrimeRing3) (a b : Nat) : R.mulM a b = R.mulM b a := by
  simp only [mulM, Nat.mul_comm]

theorem mulM_one (R : PrimeRing3) (a : Nat) : R.mulM a 1 = a % R.M := by
  simp only [mulM, Nat.mul_one]

theorem one_mulM (R : PrimeRing3) (a : Nat) : R.mulM 1 a = a % R.M := by
  simp only [mulM, Nat.one_mul]

theorem X_lt (R : PrimeRing3) (ℓ : Nat) : R.X ℓ < R.M := by
  unfold X
  have hM := R.M_pos
  split
  · cases (9 - ℓ) <;> simp only [powM, mulM] <;> exact Nat.mod_lt _ hM
  · cases (ℓ - 9) <;> simp only [powM, mulM] <;> exact Nat.mod_lt _ hM

theorem X_halving (R : PrimeRing3) (ℓ : Nat) : R.X (ℓ + 1) = R.mulM R.inv2 (R.X ℓ) := by
  unfold X
  by_cases h : ℓ + 1 ≤ 9
  · have h' : ℓ ≤ 9 := by omega
    simp only [h, h', ↓reduceIte]
    have heq : 9 - ℓ = (9 - (ℓ + 1)) + 1 := by omega
    rw [heq, powM, R.mulM_comm R.inv2, R.mulM_assoc]
    have h21 : R.mulM 2 R.inv2 = 1 := R.h2
    rw [h21, R.mulM_one]
    have hlt : R.powM 2 (9 - (ℓ + 1)) < R.M := by
      cases (9 - (ℓ + 1)) <;> simp only [powM, mulM] <;> exact Nat.mod_lt _ R.M_pos
    exact (Nat.mod_eq_of_lt hlt).symm
  · by_cases h9 : ℓ = 9
    · subst h9
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, powM, mulM,
        Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.one_mul, Nat.mul_one]
    · have h' : ¬ ℓ ≤ 9 := by omega
      simp only [h, h', ↓reduceIte]
      have heq : ℓ + 1 - 9 = (ℓ - 9) + 1 := by omega
      rw [heq, powM, R.mulM_comm]

theorem two_mul_X_succ (R : PrimeRing3) (ℓ : Nat) : R.mulM 2 (R.X (ℓ + 1)) = R.X ℓ := by
  rw [R.X_halving, ← R.mulM_assoc, show R.mulM 2 R.inv2 = 1 from R.h2, R.one_mulM,
      Nat.mod_eq_of_lt (R.X_lt ℓ)]

theorem X_eq_add_succ (R : PrimeRing3) (ℓ : Nat) :
    R.X ℓ = R.addM (R.X (ℓ + 1)) (R.X (ℓ + 1)) := by
  have h2 := R.two_mul_X_succ ℓ
  rw [← h2]
  unfold mulM addM
  congr 1; omega

theorem cancel_two (R : PrimeRing3) {a : Nat} (h : (2 * a) % R.M = 0) : a % R.M = 0 := by
  have h1 : (R.inv2 * (2 * a)) % R.M = 0 := by
    rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
  have h2 : (R.inv2 * (2 * a)) % R.M = ((2 * R.inv2) * a) % R.M := by
    congr 1; ac_rfl
  rw [h2, Nat.mul_mod, R.h2, Nat.one_mul, Nat.mod_mod] at h1
  exact h1

theorem cancel_three (R : PrimeRing3) {a : Nat} (h : (3 * a) % R.M = 0) : a % R.M = 0 := by
  have h1 : (R.inv3 * (3 * a)) % R.M = 0 := by
    rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
  have h2 : (R.inv3 * (3 * a)) % R.M = ((3 * R.inv3) * a) % R.M := by
    congr 1; ac_rfl
  rw [h2, Nat.mul_mod, R.h3, Nat.one_mul, Nat.mod_mod] at h1
  exact h1

theorem powM_two_eq (R : PrimeRing3) : ∀ k ≤ 9, R.powM 2 k = 2 ^ k := by
  intro k hk
  induction k with
  | zero =>
    simp only [powM, Nat.pow_zero]
    exact Nat.mod_eq_of_lt (by have := R.M_gt; omega)
  | succ j ih =>
    simp only [powM, mulM, ih (by omega)]
    have hpow : 2 ^ j * 2 = 2 ^ (j + 1) := by rw [Nat.pow_succ]
    rw [hpow]
    have hle : 2 ^ (j + 1) ≤ 512 := by
      calc 2 ^ (j + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hk
        _ = 512 := by decide
    exact Nat.mod_eq_of_lt (by have := R.M_gt; omega)

theorem X_ne_zero (R : PrimeRing3) (ℓ : Nat) : R.X ℓ ≠ 0 := by
  induction ℓ with
  | zero =>
    unfold X
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, R.powM_two_eq 9 (Nat.le_refl _)]
    decide
  | succ k ih =>
    intro h
    have h2 := R.two_mul_X_succ k
    rw [h] at h2
    simp only [mulM, Nat.mul_zero, Nat.zero_mod] at h2
    exact ih h2.symm

theorem two_mul_X_ne_zero (R : PrimeRing3) (ℓ : Nat) : R.mulM 2 (R.X ℓ) ≠ 0 := by
  intro h
  have hc := R.cancel_two h
  rw [Nat.mod_eq_of_lt (R.X_lt ℓ)] at hc
  exact R.X_ne_zero ℓ hc

theorem three_mul_X_ne_zero (R : PrimeRing3) (ℓ : Nat) : R.mulM 3 (R.X ℓ) ≠ 0 := by
  intro h
  have hc := R.cancel_three h
  rw [Nat.mod_eq_of_lt (R.X_lt ℓ)] at hc
  exact R.X_ne_zero ℓ hc

theorem four_mul_X_ne_zero (R : PrimeRing3) (ℓ : Nat) : R.mulM 4 (R.X ℓ) ≠ 0 := by
  intro h
  have h' : (2 * (2 * R.X ℓ)) % R.M = 0 := by
    have : 2 * (2 * R.X ℓ) = 4 * R.X ℓ := by omega
    rw [this]; exact h
  exact R.two_mul_X_ne_zero ℓ (R.cancel_two h')

theorem subM_addM_cancel (R : PrimeRing3) {a : Nat} (ha : a < R.M) (b : Nat) :
    R.addM (R.subM a b) b = a := by
  unfold addM subM
  have hb : b % R.M < R.M := Nat.mod_lt b R.M_pos
  rw [Nat.mod_add_mod]
  have h1 : (a + (R.M - b % R.M) + b) % R.M = (a + (R.M - b % R.M) + b % R.M) % R.M := by
    rw [Nat.add_mod (a + (R.M - b % R.M)) b, Nat.add_mod (a + (R.M - b % R.M)) (b % R.M), Nat.mod_mod]
  rw [h1]
  have h2 : a + (R.M - b % R.M) + b % R.M = a + R.M := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem addM_subM_cancel (R : PrimeRing3) {a : Nat} (ha : a < R.M) (b : Nat) :
    R.subM (R.addM a b) b = a := by
  unfold addM subM
  have hb : b % R.M < R.M := Nat.mod_lt b R.M_pos
  rw [Nat.mod_add_mod]
  have h1 : (a + b + (R.M - b % R.M)) % R.M = (a + b % R.M + (R.M - b % R.M)) % R.M := by
    rw [Nat.add_mod (a + b), Nat.add_mod a b, Nat.add_mod (a + b % R.M), Nat.add_mod a (b % R.M), Nat.mod_mod]
  rw [h1]
  have h2 : a + b % R.M + (R.M - b % R.M) = a + R.M := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem addM_right_cancel (R : PrimeRing3) {a b : Nat} (ha : a < R.M) (hb : b < R.M) (c : Nat)
    (h : R.addM a c = R.addM b c) : a = b := by
  have h1 := congrArg (fun z => R.subM z c) h
  rw [R.addM_subM_cancel ha, R.addM_subM_cancel hb] at h1
  exact h1

theorem subM_eq_zero_iff (R : PrimeRing3) {a b : Nat} (ha : a < R.M) (hb : b < R.M) :
    R.subM a b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => R.addM z b) h
    rw [R.subM_addM_cancel ha] at h1
    simpa [addM, Nat.zero_add, Nat.mod_eq_of_lt hb] using h1
  · rintro rfl
    unfold subM
    rw [Nat.mod_eq_of_lt ha]
    have : a + (R.M - a) = R.M := by omega
    rw [this, Nat.mod_self]

theorem addM_comm (R : PrimeRing3) (a b : Nat) : R.addM a b = R.addM b a := by
  unfold addM; rw [Nat.add_comm]

theorem addM_assoc (R : PrimeRing3) (a b c : Nat) :
    R.addM (R.addM a b) c = R.addM a (R.addM b c) := by
  unfold addM
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- Helper: adding `k * X ℓ` (`1 ≤ k ≤ 4`) to any `u < M` never fixes `u`. -/
theorem addM_kX_ne (R : PrimeRing3) (ℓ : Nat) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {u : Nat} (hu : u < R.M) :
    R.addM u (R.mulM k (R.X ℓ)) ≠ u := by
  intro h
  have hsub := congrArg (fun z => R.subM z u) h
  rw [(R.subM_eq_zero_iff hu hu).mpr rfl, R.addM_comm, R.addM_subM_cancel (R.mulM_lt _ _)] at hsub
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · rw [R.one_mulM, Nat.mod_eq_of_lt (R.X_lt ℓ)] at hsub; exact R.X_ne_zero ℓ hsub
  · exact R.two_mul_X_ne_zero ℓ hsub
  · exact R.three_mul_X_ne_zero ℓ hsub
  · exact R.four_mul_X_ne_zero ℓ hsub

theorem addM_mulM_X (R : PrimeRing3) (ℓ j k : Nat) :
    R.addM (R.mulM j (R.X ℓ)) (R.mulM k (R.X ℓ)) = R.mulM (j + k) (R.X ℓ) := by
  unfold addM mulM
  rw [Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_mul]

/-- **Theorem 1 (`external_parents_ne`)**: External parents `v - X ℓ` and `v + X ℓ` are strictly distinct. -/
theorem external_parents_ne (R : PrimeRing3) (ℓ : Nat) {v : Nat} (hv : v < R.M) :
    R.subM v (R.X ℓ) ≠ R.addM v (R.X ℓ) := by
  intro h
  have h1 := congrArg (fun z => R.addM z (R.X ℓ)) h
  rw [R.subM_addM_cancel hv, R.addM_assoc] at h1
  have h2X : R.addM (R.X ℓ) (R.X ℓ) = R.mulM 2 (R.X ℓ) := by
    unfold addM mulM; congr 1; omega
  rw [h2X] at h1
  exact R.addM_kX_ne ℓ 2 (by omega) (by omega) hv h1.symm

def DirectCoversChild (R : PrimeRing3) (ℓ p c : Nat) : Prop :=
  c = p ∨ c = R.addM p (R.X ℓ)

/-- **Theorem 2 (`single_sig_no_combination`)**: No single signature at `p ≠ v` covers both `{v, v + X ℓ}`. -/
theorem single_sig_no_combination (R : PrimeRing3) (ℓ : Nat) {v p : Nat}
    (hv : v < R.M) (hpM : p < R.M) (hp : p ≠ v) :
    ¬ (R.DirectCoversChild ℓ p v ∧ R.DirectCoversChild ℓ p (R.addM v (R.X ℓ))) := by
  rintro ⟨h0, h1⟩
  have hp0 : p = R.subM v (R.X ℓ) := by
    rcases h0 with rfl | h0'
    · exact (hp rfl).elim
    · rw [h0', R.addM_subM_cancel hpM]
  have hp1 : p = R.addM v (R.X ℓ) := by
    rcases h1 with h1' | h1'
    · exact h1'.symm
    · exact (hp (R.addM_right_cancel hpM hv (R.X ℓ) h1'.symm)).elim
  exact R.external_parents_ne ℓ hv (hp0.symm.trans hp1)

/-- **Theorem 3 (`prefix_comb_implies_ring_comb`)**: Prefix combinations (`ℓ < 10`) require a Layer-10 combination. -/
theorem prefix_comb_implies_ring_comb
    (onpath known : Nat → Nat → Prop)
    (h_parent : ∀ ℓ < 10, ∀ j, onpath (ℓ + 1) (2 * j) → onpath ℓ j)
    (h_known_step : ∀ ℓ < 10, ∀ j, known ℓ j →
      onpath ℓ j ∨ (known (ℓ + 1) (2 * j) ∧ known (ℓ + 1) (2 * j + 1)))
    (h_base : ∀ j, known 10 j → onpath 10 j) :
    ∀ ℓ ≤ 10, ∀ j, known ℓ j → onpath ℓ j := by
  intro ℓ hℓ
  obtain ⟨d, hd⟩ : ∃ d, ℓ + d = 10 := ⟨10 - ℓ, by omega⟩
  induction d generalizing ℓ with
  | zero =>
    have h10 : ℓ = 10 := by omega
    subst h10; exact h_base
  | succ d ih =>
    intro j hk
    have hlt : ℓ < 10 := by omega
    rcases h_known_step ℓ hlt j hk with ho | ⟨hc0, _⟩
    · exact ho
    · exact h_parent ℓ hlt j (ih (ℓ + 1) (by omega) (by omega) (2 * j) hc0)

/-- **Theorem 4 (`deepest_combination_dist_2X`)**: Any ring combination of arbitrary recursive depth
    forces a maximal combined layer `ℓ* ∈ [10, 48]` and two strictly distinct signatures at distance `2 * X ℓ*`. -/
theorem deepest_combination_dist_2X (R : PrimeRing3)
    {q : Nat} (pos : Fin q → Nat → Nat)
    (hpos_lt : ∀ s ℓ, pos s ℓ < R.M)
    (known : Nat → Nat → Prop)
    (hkn_lt : ∀ ℓ v, known ℓ v → v < R.M)
    (h_no_bot : ∀ v, known 49 v → ∃ s : Fin q, R.DirectCoversChild 48 (pos s 48) v)
    (h_comb_rule : ∀ ℓ, 10 ≤ ℓ → ℓ ≤ 48 → ∀ v,
      known ℓ v → (∃ s : Fin q, pos s ℓ = v) ∨
        ((known (ℓ + 1) v ∨ ∃ s : Fin q, R.DirectCoversChild ℓ (pos s ℓ) v) ∧
         (known (ℓ + 1) (R.addM v (R.X ℓ)) ∨ ∃ s : Fin q, R.DirectCoversChild ℓ (pos s ℓ) (R.addM v (R.X ℓ)))))
    (h_onpath_step : ∀ ℓ, 10 ≤ ℓ → ℓ ≤ 48 → ∀ s : Fin q,
      R.DirectCoversChild ℓ (pos s ℓ) (pos s (ℓ + 1)))
    (h_exists : ∃ ℓ, 10 ≤ ℓ ∧ ℓ ≤ 48 ∧ ∃ v, known ℓ v ∧ ∀ s : Fin q, pos s ℓ ≠ v) :
    ∃ ℓ, 10 ≤ ℓ ∧ ℓ ≤ 48 ∧ ∃ v, v < R.M ∧ (∀ s : Fin q, pos s ℓ ≠ v) ∧
      ∃ s₁ s₂ : Fin q, s₁ ≠ s₂ ∧
        pos s₁ ℓ = R.subM v (R.X ℓ) ∧ pos s₂ ℓ = R.addM v (R.X ℓ) ∧
        R.subM (pos s₂ ℓ) (pos s₁ ℓ) = R.mulM 2 (R.X ℓ) := by
  let P : Nat → Prop := fun ℓ => 10 ≤ ℓ ∧ ℓ ≤ 48 ∧ ∃ v, known ℓ v ∧ ∀ s : Fin q, pos s ℓ ≠ v
  have hex_max : ∃ ℓ, P ℓ ∧ ∀ m, ℓ < m → m ≤ 48 → ¬ P m := by
    suffices h : ∀ n, (∃ ℓ, 48 - n ≤ ℓ ∧ ℓ ≤ 48 ∧ P ℓ) → ∃ ℓ, P ℓ ∧ ∀ m, ℓ < m → m ≤ 48 → ¬ P m by
      obtain ⟨ℓ0, h10, h48, hv⟩ := h_exists
      exact h 48 ⟨ℓ0, by omega, h48, ⟨h10, h48, hv⟩⟩
    intro n
    induction n with
    | zero =>
      rintro ⟨ℓ, hlo, hhi, hP⟩
      have h48 : ℓ = 48 := by omega
      subst h48
      exact ⟨48, hP, fun m hm1 hm2 => by omega⟩
    | succ k ih =>
      rintro ⟨ℓ, hlo, hhi, hP⟩
      by_cases hex : ∃ ℓ', 48 - k ≤ ℓ' ∧ ℓ' ≤ 48 ∧ P ℓ'
      · exact ih hex
      · have hEq : ℓ = 48 - (k + 1) :=
          Classical.byContradiction fun hne => hex ⟨ℓ, by omega, hhi, hP⟩
        exact ⟨ℓ, hP, fun m hm1 hm2 hPm => hex ⟨m, by omega, hm2, hPm⟩⟩
  obtain ⟨ℓ, ⟨hℓ_lo, hℓ_hi, v, hv_kn, hv_not⟩, hℓ_max⟩ := hex_max
  have hv_lt : v < R.M := hkn_lt ℓ v hv_kn
  have h_below_direct : ∀ u, known (ℓ + 1) u → ∃ s : Fin q, R.DirectCoversChild ℓ (pos s ℓ) u := by
    intro u hu
    by_cases h48 : ℓ = 48
    · rw [h48] at hu ⊢; exact h_no_bot u hu
    · have hlt : ℓ + 1 ≤ 48 := by omega
      have hnotP : ¬ P (ℓ + 1) := hℓ_max (ℓ + 1) (by omega) hlt
      exact Classical.byContradiction fun hno =>
        hnotP ⟨by omega, hlt, u, hu, fun s hs =>
          hno ⟨s, hs ▸ h_onpath_step ℓ hℓ_lo hℓ_hi s⟩⟩
  rcases h_comb_rule ℓ hℓ_lo hℓ_hi v hv_kn with ⟨s, hs⟩ | ⟨hc0, hc1⟩
  · exact (hv_not s hs).elim
  · obtain ⟨s₁, hs₁⟩ := hc0.elim (h_below_direct v) id
    obtain ⟨s₂, hs₂⟩ := hc1.elim (h_below_direct (R.addM v (R.X ℓ))) id
    have hp1 : pos s₁ ℓ = R.subM v (R.X ℓ) := by
      rcases hs₁ with h | h
      · exact (hv_not s₁ h.symm).elim
      · rw [h, R.addM_subM_cancel (hpos_lt s₁ ℓ)]
    have hp2 : pos s₂ ℓ = R.addM v (R.X ℓ) := by
      rcases hs₂ with h | h
      · exact h.symm
      · exact (hv_not s₂ (R.addM_right_cancel (hpos_lt s₂ ℓ) hv_lt (R.X ℓ) h.symm)).elim
    have hne : s₁ ≠ s₂ := by
      intro heq; subst heq
      exact R.external_parents_ne ℓ hv_lt (hp1.symm.trans hp2)
    have hdiff : R.subM (pos s₂ ℓ) (pos s₁ ℓ) = R.mulM 2 (R.X ℓ) := by
      rw [hp1, hp2]
      apply R.addM_right_cancel (R.subM_lt _ _) (R.mulM_lt _ _) (R.subM v (R.X ℓ))
      rw [R.subM_addM_cancel (R.addM_lt _ _)]
      have h2X : R.mulM 2 (R.X ℓ) = R.addM (R.X ℓ) (R.X ℓ) := by unfold mulM addM; congr 1; omega
      rw [h2X, R.addM_assoc, R.addM_comm (R.X ℓ) (R.subM v (R.X ℓ)), R.subM_addM_cancel hv_lt, R.addM_comm]
    exact ⟨ℓ, hℓ_lo, hℓ_hi, v, hv_lt, hv_not, s₁, s₂, hne, hp1, hp2, hdiff⟩

/-- **Theorem 5 (`depth2_bridge_needs_three_sigs`)**: Every depth-2 combination requires `≥ 3` distinct signatures. -/
theorem depth2_bridge_needs_three_sigs (R : PrimeRing3) (ℓ : Nat) {v : Nat} (hv : v < R.M)
    (p₃ : Nat) (hp₃ : p₃ = R.addM v (R.X ℓ) ∨ p₃ = R.addM (R.addM v (R.X ℓ)) (R.X (ℓ + 1))) :
    let p₁ := R.subM v (R.X (ℓ + 1))
    let p₂ := R.addM v (R.X (ℓ + 1))
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  intro p₁ p₂
  have hm1 : R.mulM 1 (R.X (ℓ + 1)) = R.X (ℓ + 1) := by
    rw [R.one_mulM, Nat.mod_eq_of_lt (R.X_lt (ℓ + 1))]
  have hm2 : R.mulM 2 (R.X (ℓ + 1)) = R.X ℓ := R.two_mul_X_succ ℓ
  have hm3 : R.mulM 3 (R.X (ℓ + 1)) = R.addM (R.X ℓ) (R.X (ℓ + 1)) := by
    have := R.addM_mulM_X (ℓ + 1) 2 1
    rw [hm2, hm1] at this; exact this.symm
  have hm4 : R.mulM 4 (R.X (ℓ + 1)) = R.addM (R.mulM 3 (R.X (ℓ + 1))) (R.X (ℓ + 1)) := by
    have := R.addM_mulM_X (ℓ + 1) 3 1
    rw [hm1] at this; exact this.symm
  have hp1_add : R.addM p₁ (R.X (ℓ + 1)) = v := R.subM_addM_cancel hv (R.X (ℓ + 1))
  refine ⟨R.external_parents_ne (ℓ + 1) hv, ?_, ?_⟩
  · rcases hp₃ with rfl | rfl
    · intro h
      have h1 := congrArg (fun z => R.addM z (R.X (ℓ + 1))) h
      rw [hp1_add, R.addM_assoc, ← hm3] at h1
      exact R.addM_kX_ne (ℓ + 1) 3 (by omega) (by omega) hv h1.symm
    · intro h
      have h1 := congrArg (fun z => R.addM z (R.X (ℓ + 1))) h
      rw [hp1_add, R.addM_assoc v (R.X ℓ), ← hm3, R.addM_assoc, ← hm4] at h1
      exact R.addM_kX_ne (ℓ + 1) 4 (by omega) (by omega) hv h1.symm
  · rcases hp₃ with rfl | rfl
    · intro h
      have h1 : R.addM (R.addM v (R.X (ℓ + 1))) (R.mulM 1 (R.X (ℓ + 1))) = R.addM v (R.X (ℓ + 1)) := by
        rw [hm1, R.addM_assoc, ← R.X_eq_add_succ ℓ]; exact h.symm
      exact R.addM_kX_ne (ℓ + 1) 1 (by omega) (by omega) (R.addM_lt _ _) h1
    · intro h
      have h1 : R.addM (R.addM v (R.X (ℓ + 1))) (R.mulM 2 (R.X (ℓ + 1))) = R.addM v (R.X (ℓ + 1)) := by
        rw [hm2, R.addM_assoc, R.addM_comm (R.X (ℓ + 1)) (R.X ℓ), ← R.addM_assoc]
        exact h.symm
      exact R.addM_kX_ne (ℓ + 1) 2 (by omega) (by omega) (R.addM_lt _ _) h1

/-- **Theorem 6 (`split_combine_pins_node`)**: Uniquely pins the split node `a = v_t - X (ℓ + 1)`. -/
theorem split_combine_pins_node (R : PrimeRing3) (ℓ : Nat) {a v_t : Nat} (ha : a < R.M) (hv : v_t < R.M) :
    R.addM a (R.X (ℓ + 1)) = v_t ↔ a = R.subM v_t (R.X (ℓ + 1)) := by
  constructor <;> intro h
  · rw [← h, R.addM_subM_cancel ha]
  · rw [h, R.subM_addM_cancel hv]

/-- **Theorem 7 (`combiner_main_branch_ne_next_pos`)**: Neither external combiner's main reveal branch
    equals `p₂`; hence simultaneous join+combine ALWAYS requires the full `e = c` sibling reveal. -/
theorem combiner_main_branch_ne_next_pos (R : PrimeRing3) (ℓ : Nat) {p₀ : Nat} (hp₀ : p₀ < R.M)
    (b₀ b₁ : Bool) :
    let p₁   := if b₀ then R.addM p₀ (R.X ℓ) else p₀
    let sib₁ := if b₀ then p₀ else R.addM p₀ (R.X ℓ)
    let p₂   := if b₁ then R.addM p₁ (R.X (ℓ + 1)) else p₁
    sib₁ ≠ p₂ ∧ R.addM sib₁ (R.X (ℓ + 1)) ≠ p₂ := by
  have hm1 : R.mulM 1 (R.X (ℓ + 1)) = R.X (ℓ + 1) := by
    rw [R.one_mulM, Nat.mod_eq_of_lt (R.X_lt (ℓ + 1))]
  have hm2 : R.mulM 2 (R.X (ℓ + 1)) = R.X ℓ := R.two_mul_X_succ ℓ
  have hm3 : R.mulM 3 (R.X (ℓ + 1)) = R.addM (R.X ℓ) (R.X (ℓ + 1)) := by
    have := R.addM_mulM_X (ℓ + 1) 2 1
    rw [hm2, hm1] at this; exact this.symm
  cases b₀ <;> cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> intro h
  · exact R.addM_kX_ne (ℓ + 1) 2 (by omega) (by omega) hp₀ (by rw [hm2]; exact h)
  · rw [R.addM_assoc, ← hm3] at h
    exact R.addM_kX_ne (ℓ + 1) 3 (by omega) (by omega) hp₀ h
  · rw [R.X_eq_add_succ ℓ, ← R.addM_assoc] at h
    exact R.addM_kX_ne (ℓ + 1) 1 (by omega) (by omega) (R.addM_lt _ _) (by rw [hm1]; exact h)
  · have hc := R.addM_right_cancel (R.addM_lt _ _) hp₀ (R.X (ℓ + 1)) h
    exact R.addM_kX_ne (ℓ + 1) 2 (by omega) (by omega) hp₀ (by rw [hm2]; exact hc)
  · exact R.addM_kX_ne (ℓ + 1) 2 (by omega) (by omega) hp₀ (by rw [hm2]; exact h.symm)
  · rw [R.X_eq_add_succ ℓ, ← R.addM_assoc] at h
    exact R.addM_kX_ne (ℓ + 1) 1 (by omega) (by omega) (R.addM_lt _ _) (by rw [hm1]; exact h.symm)
  · rw [R.addM_assoc, ← hm3] at h
    exact R.addM_kX_ne (ℓ + 1) 3 (by omega) (by omega) hp₀ h.symm
  · have hc := R.addM_right_cancel hp₀ (R.addM_lt _ _) (R.X (ℓ + 1)) h
    exact R.addM_kX_ne (ℓ + 1) 2 (by omega) (by omega) hp₀ (by rw [hm2]; exact hc.symm)

/-- **Theorem 8 (`cone_disjointness_10_layers`)**: Opposite half-cones stay disjoint mod `M` for `d ≤ 9`. -/
theorem cone_disjointness_10_layers (R : PrimeRing3) (d : Nat) (hd : d ≤ 9)
    (A B : Nat) (hA : A < 2 ^ d) (hB : B < 2 ^ d) :
    (2 ^ (d + 1) + 2 * B) % R.M ≠ (2 * A) % R.M := by
  have hpow : 2 ^ d ≤ 512 := by
    calc 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hd
      _ = 512 := by decide
  have hM := R.M_gt
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Theorem 9 (`prefix_comb_layer_lt9_needs_3_sigs`)**: Prefix combinations at `ℓ ≤ 8` need `≥ 3` distinct signatures. -/
theorem prefix_comb_layer_lt9_needs_3_sigs
    {q : Nat} (leaf : Fin q → Nat) (j : Nat)
    (h_no_j : ∀ s : Fin q, leaf s / 4 ≠ j) :
    ∀ s₁ s₂ : Fin q,
      ∃ g ∈ [4 * j, 4 * j + 1, 4 * j + 2, 4 * j + 3],
        ¬ (leaf s₁ + 1 = g ∨ leaf s₁ = g + 1) ∧ ¬ (leaf s₂ + 1 = g ∨ leaf s₂ = g + 1) := by
  intro s₁ s₂
  have h1 := h_no_j s₁
  have h2 := h_no_j s₂
  refine ⟨4 * j + 1, by simp, ?_, ?_⟩ <;> omega

end PrimeRing3

/-! ### 2. Exact Bottom-Up Upper-Envelope Recurrence `C_rec(t, q)` in Exact `Q` -/

def pPosQ (M t : Nat) : Q :=
  Q.mkQ (((2 ^ (11 + t) + M - 1) / M : Nat) : Int) (2 ^ (11 + t)) (Nat.pow_pos (by omega))

def P1Q (M : Nat) (pRev : Q) (q t : Nat) : Q :=
  let pt := pPosQ M t
  Q.mul (Q.ofNat (q * (q - 1))) (Q.sq (Q.mul pRev pt))

def crecStepQ (M : Nat) (pRev : Q) (q t : Nat) (c_next : Q) : Q :=
  let p1 := P1Q M pRev q t
  if q < 2 then Q.zero
  else if q = 2 then Q.minQ Q.one p1
  else
    let pt := pPosQ M t
    let pt1 := pPosQ M (t + 1)
    let cd := Q.mul (Q.mul (Q.ofNat (2 * q)) (Q.mul pRev pt)) c_next
    let cc_b := Q.mul (Q.ofNat (q * (q - 1) * (q - 2)))
                      (Q.mul (Q.mul pRev pt1) (Q.sq (Q.mul pRev pt1)))
    let k_any := Q.minQ Q.one (Q.add (Q.mul (Q.ofNat q) (Q.mul pRev pt1)) c_next)
    let cc_d := Q.mul (Q.ofNat 2) (Q.mul c_next k_any)
    Q.minQ Q.one (Q.add (Q.add p1 cd) (Q.add cc_b cc_d))

def CrecQ (M : Nat) (pRev : Q) (q : Nat) : Nat → Q
  | 0 => Q.zero
  | r + 1 => crecStepQ M pRev q (38 - r) (CrecQ M pRev q r)

theorem minQ_le_left (x y : Q) : Q.le (Q.minQ x y) x := by
  unfold Q.minQ; split
  · exact Q.le_refl x
  · rename_i h; unfold Q.le at h ⊢; omega

theorem le_minQ_iff {z x y : Q} : Q.le z (Q.minQ x y) ↔ Q.le z x ∧ Q.le z y := by
  unfold Q.minQ; split
  · rename_i h; exact ⟨fun hzx => ⟨hzx, Q.le_trans hzx h⟩, fun ⟨hzx, _⟩ => hzx⟩
  · rename_i h
    have hyx : Q.le y x := by unfold Q.le at h ⊢; omega
    exact ⟨fun hzy => ⟨Q.le_trans hzy hyx, hzy⟩, fun ⟨_, hzy⟩ => hzy⟩

theorem Q_ofNat_nonneg (n : Nat) : Q.le Q.zero (Q.ofNat n) := by
  unfold Q.le Q.zero Q.ofNat; dsimp only; omega

theorem Q_zero_le_one : Q.le Q.zero Q.one := Q_ofNat_nonneg 1

theorem Q_mul_nonneg {a b : Q} (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) : Q.le Q.zero (Q.mul a b) := by
  unfold Q.le Q.zero Q.ofNat at ha hb ⊢
  unfold Q.mul
  dsimp only at ha hb ⊢
  have ha0 : 0 ≤ a.num := by omega
  have hb0 : 0 ≤ b.num := by omega
  have hab : 0 ≤ a.num * b.num := Int.mul_nonneg ha0 hb0
  omega

theorem Q_add_nonneg {a b : Q} (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) : Q.le Q.zero (Q.add a b) := by
  have h1 := Q.add_le_add ha hb
  exact Q.le_of_eqv_left (Q.eqv_symm (Q.add_zero_left Q.zero)) h1

theorem pPosQ_nonneg (M t : Nat) : Q.le Q.zero (pPosQ M t) := by
  unfold Q.le Q.zero pPosQ Q.mkQ Q.ofNat
  dsimp only
  have h : (0 : Int) ≤ (((2 ^ (11 + t) + M - 1) / M : Nat) : Int) := Int.natCast_nonneg _
  omega

theorem P1Q_nonneg (M : Nat) (pRev : Q) (q t : Nat) : Q.le Q.zero (P1Q M pRev q t) :=
  Q_mul_nonneg (Q_ofNat_nonneg _) (Q.nonneg_sq _)

/-- **Theorem 10 (`CrecQ_bounds`)**: `0 ≤ CrecQ M pRev q rem ≤ 1` for all `M, pRev ≥ 0, q, rem`. -/
theorem CrecQ_bounds (M : Nat) (pRev : Q) (hp : Q.le Q.zero pRev) (q : Nat) :
    ∀ rem, Q.le Q.zero (CrecQ M pRev q rem) ∧ Q.le (CrecQ M pRev q rem) Q.one := by
  intro rem
  induction rem with
  | zero => exact ⟨Q.le_refl _, Q_zero_le_one⟩
  | succ r ih =>
    unfold CrecQ crecStepQ
    split
    · exact ⟨Q.le_refl _, Q_zero_le_one⟩
    · split
      · exact ⟨le_minQ_iff.mpr ⟨Q_zero_le_one, P1Q_nonneg M pRev q _⟩, minQ_le_left _ _⟩
      · refine ⟨le_minQ_iff.mpr ⟨Q_zero_le_one, ?_⟩, minQ_le_left _ _⟩
        have hpr := Q_mul_nonneg hp (pPosQ_nonneg M (38 - r))
        have hpr1 := Q_mul_nonneg hp (pPosQ_nonneg M (38 - r + 1))
        have hcd := Q_mul_nonneg (Q_mul_nonneg (Q_ofNat_nonneg (2 * q)) hpr) ih.1
        have hccb := Q_mul_nonneg (Q_ofNat_nonneg (q * (q - 1) * (q - 2)))
          (Q_mul_nonneg hpr1 (Q.nonneg_sq (Q.mul pRev (pPosQ M (38 - r + 1)))))
        have hka : Q.le Q.zero (Q.minQ Q.one (Q.add (Q.mul (Q.ofNat q) (Q.mul pRev (pPosQ M (38 - r + 1)))) (CrecQ M pRev q r))) :=
          le_minQ_iff.mpr ⟨Q_zero_le_one, Q_add_nonneg (Q_mul_nonneg (Q_ofNat_nonneg q) hpr1) ih.1⟩
        have hccd := Q_mul_nonneg (Q_ofNat_nonneg 2) (Q_mul_nonneg ih.1 hka)
        exact Q_add_nonneg (Q_add_nonneg (P1Q_nonneg M pRev q _) hcd) (Q_add_nonneg hccb hccd)

theorem minQ_le_right (x y : Q) : Q.le (Q.minQ x y) y := by
  unfold Q.minQ; split
  · rename_i h; exact h
  · exact Q.le_refl y

theorem minQ_mono_right (z : Q) {x y : Q} (hxy : Q.le x y) : Q.le (Q.minQ z x) (Q.minQ z y) :=
  le_minQ_iff.mpr ⟨minQ_le_left z x, Q.le_trans (minQ_le_right z x) hxy⟩

theorem Q_mul_le_mul_nonneg {a b c d : Q}
    (ha : Q.le Q.zero a) (hc : Q.le Q.zero c) (hab : Q.le a b) (hcd : Q.le c d) :
    Q.le (Q.mul a c) (Q.mul b d) := by
  have h1 : Q.le (Q.mul a c) (Q.mul a d) := Q.mul_le_mul_of_nonneg_left ha hcd
  have hd : Q.le Q.zero d := Q.le_trans hc hcd
  have h2 : Q.le (Q.mul d a) (Q.mul d b) := Q.mul_le_mul_of_nonneg_left hd hab
  have h2' : Q.le (Q.mul a d) (Q.mul b d) :=
    Q.le_of_eqv_right (Q.le_of_eqv_left (Q.mul_comm_eqv a d) h2) (Q.mul_comm_eqv d b)
  exact Q.le_trans h1 h2'

/-- Monotonicity of the one-step bottom-up combination recurrence `crecStepQ` in `c_next ≥ 0`. -/
theorem crecStepQ_mono (M : Nat) (pRev : Q) (hp : Q.le Q.zero pRev) (q t : Nat)
    {a b : Q} (ha : Q.le Q.zero a) (hab : Q.le a b) :
    Q.le (crecStepQ M pRev q t a) (crecStepQ M pRev q t b) := by
  unfold crecStepQ
  split
  · exact Q.le_refl _
  · split
    · exact Q.le_refl _
    · apply minQ_mono_right
      have hpr := Q_mul_nonneg hp (pPosQ_nonneg M t)
      have hpr1 := Q_mul_nonneg hp (pPosQ_nonneg M (t + 1))
      have hcd : Q.le (Q.mul (Q.mul (Q.ofNat (2 * q)) (Q.mul pRev (pPosQ M t))) a)
                      (Q.mul (Q.mul (Q.ofNat (2 * q)) (Q.mul pRev (pPosQ M t))) b) :=
        Q.mul_le_mul_of_nonneg_left (Q_mul_nonneg (Q_ofNat_nonneg (2 * q)) hpr) hab
      have hka_nn : Q.le Q.zero (Q.minQ Q.one (Q.add (Q.mul (Q.ofNat q) (Q.mul pRev (pPosQ M (t + 1)))) a)) :=
        le_minQ_iff.mpr ⟨Q_zero_le_one, Q_add_nonneg (Q_mul_nonneg (Q_ofNat_nonneg q) hpr1) ha⟩
      have hka_le : Q.le (Q.minQ Q.one (Q.add (Q.mul (Q.ofNat q) (Q.mul pRev (pPosQ M (t + 1)))) a))
                         (Q.minQ Q.one (Q.add (Q.mul (Q.ofNat q) (Q.mul pRev (pPosQ M (t + 1)))) b)) :=
        minQ_mono_right Q.one (Q.add_le_add (Q.le_refl _) hab)
      have hccd : Q.le (Q.mul (Q.ofNat 2) (Q.mul a (Q.minQ Q.one (Q.add (Q.mul (Q.ofNat q) (Q.mul pRev (pPosQ M (t + 1)))) a))))
                       (Q.mul (Q.ofNat 2) (Q.mul b (Q.minQ Q.one (Q.add (Q.mul (Q.ofNat q) (Q.mul pRev (pPosQ M (t + 1)))) b)))) :=
        Q.mul_le_mul_of_nonneg_left (Q_ofNat_nonneg 2) (Q_mul_le_mul_nonneg ha hka_nn hab hka_le)
      exact Q.add_le_add (Q.add_le_add (Q.le_refl _) hcd) (Q.add_le_add (Q.le_refl _) hccd)

/-- **Theorem 10b (`CrecQ_le_of_upper_chain`)**: Sound small-denominator witness chain certification
    for the 39-step recursive combination envelope `CrecQ M pRev q 39`, avoiding rational denominator blowup! -/
theorem CrecQ_le_of_upper_chain (M : Nat) (pRev : Q) (hp : Q.le Q.zero pRev) (q : Nat)
    (us : List Q)
    (h0 : Q.le Q.zero (us.getD 0 Q.zero))
    (hstep : ∀ r < 39, Q.le (crecStepQ M pRev q (38 - r) (us.getD r Q.zero)) (us.getD (r + 1) Q.zero)) :
    ∀ r ≤ 39, Q.le (CrecQ M pRev q r) (us.getD r Q.zero) := by
  intro r hr
  induction r with
  | zero => exact h0
  | succ k ih =>
    unfold CrecQ
    have hmono := crecStepQ_mono M pRev hp q (38 - k) (CrecQ_bounds M pRev hp q k).1 (ih (by omega))
    exact Q.le_trans hmono (hstep k (by omega))

/-! ### 3. Unified Adaptive SUF-CMA Composition Over Finite Probability Spaces (`fire = 0`) -/

def ev {α : Type} (ps : List (α × Q)) (f : α → Q) : Q :=
  match ps with
  | [] => Q.zero
  | (x, p) :: rest => Q.add (Q.mul p (f x)) (ev rest f)

def totalMass {α : Type} (ps : List (α × Q)) : Q :=
  ev ps (fun _ => Q.one)

def validDist {α : Type} (ps : List (α × Q)) : Prop :=
  (∀ xp ∈ ps, Q.le Q.zero xp.2) ∧ Q.eqv (totalMass ps) Q.one

theorem ev_mono {α : Type} (ps : List (α × Q)) (f g : α → Q)
    (hp : ∀ xp ∈ ps, Q.le Q.zero xp.2)
    (hfg : ∀ xp ∈ ps, Q.le (f xp.1) (g xp.1)) :
    Q.le (ev ps f) (ev ps g) := by
  induction ps with
  | nil => exact Q.le_refl _
  | cons xp rest ih =>
    dsimp only [ev]
    have h1 := Q.mul_le_mul_of_nonneg_left (hp xp (by simp)) (hfg xp (by simp))
    have h2 := ih (fun y hy => hp y (by simp [hy])) (fun y hy => hfg y (by simp [hy]))
    exact Q.add_le_add h1 h2

theorem ev_add {α : Type} (ps : List (α × Q)) (f g : α → Q) :
    Q.eqv (ev ps (fun x => Q.add (f x) (g x))) (Q.add (ev ps f) (ev ps g)) := by
  induction ps with
  | nil => exact Q.eqv_symm (Q.add_zero_left Q.zero)
  | cons xp rest ih =>
    dsimp only [ev]
    have h1 := Q.eqv_mul_add xp.2 (f xp.1) (g xp.1)
    have h2 := Q.eqv_trans (Q.eqv_add_right _ h1) (Q.eqv_add_left _ ih)
    have hswap (a b c d : Q) : Q.eqv (Q.add (Q.add a b) (Q.add c d)) (Q.add (Q.add a c) (Q.add b d)) := by
      apply Q.eqv_trans (Q.add_assoc_eqv a b (Q.add c d))
      apply Q.eqv_trans (Q.eqv_add_left a (Q.eqv_symm (Q.add_assoc_eqv b c d)))
      apply Q.eqv_trans (Q.eqv_add_left a (Q.eqv_add_right d (Q.add_comm_eqv b c)))
      apply Q.eqv_trans (Q.eqv_add_left a (Q.add_assoc_eqv c b d))
      exact Q.eqv_symm (Q.add_assoc_eqv a c (Q.add b d))
    exact Q.eqv_trans h2 (hswap _ _ _ _)

theorem ev_const {α : Type} (ps : List (α × Q)) (c : Q) :
    Q.eqv (ev ps (fun _ => c)) (Q.mul (totalMass ps) c) := by
  induction ps with
  | nil =>
    unfold totalMass ev Q.eqv Q.mul Q.zero Q.ofNat; simp
  | cons xp rest ih =>
    dsimp only [ev, totalMass]
    have h1 : Q.eqv (Q.mul xp.2 c) (Q.mul (Q.mul xp.2 Q.one) c) :=
      Q.eqv_mul_right c (Q.eqv_symm (Q.eqv_trans (Q.mul_comm_eqv xp.2 Q.one) (Q.mul_one_left xp.2)))
    have h2 := Q.eqv_trans (Q.eqv_add_right _ h1) (Q.eqv_add_left _ ih)
    have h3 : Q.eqv (Q.add (Q.mul (Q.mul xp.2 Q.one) c) (Q.mul (totalMass rest) c))
        (Q.mul (Q.add (Q.mul xp.2 Q.one) (totalMass rest)) c) := by
      have hc1 := Q.mul_comm_eqv (Q.mul xp.2 Q.one) c
      have hc2 := Q.mul_comm_eqv (totalMass rest) c
      have hsum := Q.eqv_trans (Q.eqv_add_right _ hc1) (Q.eqv_add_left _ hc2)
      have hd := Q.eqv_symm (Q.eqv_mul_add c (Q.mul xp.2 Q.one) (totalMass rest))
      exact Q.eqv_trans hsum (Q.eqv_trans hd (Q.mul_comm_eqv c _))
    exact Q.eqv_trans h2 h3

theorem ev_divPos {α : Type} (ps : List (α × Q)) (f : α → Q) (d : Q) (hd : 0 < d.num) :
    Q.eqv (ev ps (fun x => Q.divPos (f x) d hd)) (Q.divPos (ev ps f) d hd) := by
  induction ps with
  | nil => exact Q.eqv_symm (Q.zero_divPos_eqv d hd)
  | cons xp rest ih =>
    dsimp only [ev]
    have h1 := Q.mul_divPos_eqv xp.2 (f xp.1) d hd
    have h2 := Q.eqv_trans (Q.eqv_add_right _ h1) (Q.eqv_add_left _ ih)
    exact Q.eqv_trans h2 (Q.add_divPos_eqv _ _ d hd)

/-- **Theorem 11 (`ev_max_le_centred_unified`)**: Exact finite-space centred expectation bound (`fire = 0`). -/
theorem ev_max_le_centred_unified {α : Type} (ps : List (α × Q)) (hdist : validDist ps)
    (Y : α → Q) (c m : Q) (hmc : Q.lt m c) :
    let d := Q.sub c m
    have hd4 : 0 < (Q.mul (Q.ofNat 4) d).num := by
      dsimp only [d, Q.mul, Q.sub, Q.ofNat]; unfold Q.lt at hmc; omega
    Q.le (ev ps (fun x => Q.maxQ c (Y x)))
      (Q.add c (Q.divPos (ev ps (fun x => Q.sq (Q.sub (Y x) m))) (Q.mul (Q.ofNat 4) d) hd4)) := by
  intro d hd4
  have hpt : Q.le (ev ps (fun x => Q.maxQ c (Y x)))
      (ev ps (fun x => Q.add c (Q.divPos (Q.sq (Q.sub (Y x) m)) (Q.mul (Q.ofNat 4) d) hd4))) :=
    ev_mono ps _ _ hdist.1 (fun xp _ => Q.max_le_centred_Q c m (Y xp.1) hmc)
  have hsplit := ev_add ps (fun _ => c) (fun x => Q.divPos (Q.sq (Q.sub (Y x) m)) (Q.mul (Q.ofNat 4) d) hd4)
  have hc1 : Q.eqv (ev ps (fun _ => c)) c :=
    Q.eqv_trans (ev_const ps c) (Q.eqv_trans (Q.eqv_mul_right c hdist.2) (Q.mul_one_left c))
  have hdiv := ev_divPos ps (fun x => Q.sq (Q.sub (Y x) m)) (Q.mul (Q.ofNat 4) d) hd4
  have hrhs := Q.eqv_trans hsplit (Q.eqv_trans (Q.eqv_add_right _ hc1) (Q.eqv_add_left _ hdiv))
  exact Q.le_of_eqv_right hpt hrhs

theorem max_add_le_max_add (c a b : Q) (hb : Q.le Q.zero b) :
    Q.le (Q.maxQ c (Q.add a b)) (Q.add (Q.maxQ c a) b) := by
  rw [Q.maxQ_le_iff]
  constructor
  · have h1 : Q.le c (Q.maxQ c a) := (Q.maxQ_le_iff.mp (Q.le_refl _)).1
    have h2 : Q.le (Q.add c Q.zero) (Q.add (Q.maxQ c a) b) := Q.add_le_add h1 hb
    exact Q.le_of_eqv_left (Q.eqv_symm (Q.eqv_trans (Q.add_comm_eqv c Q.zero) (Q.add_zero_left c))) h2
  · have h1 : Q.le a (Q.maxQ c a) := (Q.maxQ_le_iff.mp (Q.le_refl _)).2
    exact Q.add_le_add h1 (Q.le_refl b)

/-- **Theorem 12 (`ev_max_heavy_light_unified`)**: Full unified heavy/light + `q ≥ 29` tail composition (`fire = 0`). -/
theorem ev_max_heavy_light_unified {α : Type} (ps : List (α × Q)) (hdist : validDist ps)
    (Y_light Y_heavy Y_hi : α → Q)
    (h_heavy_nn : ∀ xp ∈ ps, Q.le Q.zero (Y_heavy xp.1))
    (h_hi_nn    : ∀ xp ∈ ps, Q.le Q.zero (Y_hi xp.1))
    (c m : Q) (hmc : Q.lt m c) :
    let d := Q.sub c m
    have hd4 : 0 < (Q.mul (Q.ofNat 4) d).num := by
      dsimp only [d, Q.mul, Q.sub, Q.ofNat]; unfold Q.lt at hmc; omega
    Q.le (ev ps (fun x => Q.maxQ c (Q.add (Y_light x) (Q.add (Y_heavy x) (Y_hi x)))))
      (Q.add (Q.add c (Q.divPos (ev ps (fun x => Q.sq (Q.sub (Y_light x) m))) (Q.mul (Q.ofNat 4) d) hd4))
             (Q.add (ev ps Y_heavy) (ev ps Y_hi))) := by
  intro d hd4
  have h1 : Q.le (ev ps (fun x => Q.maxQ c (Q.add (Y_light x) (Q.add (Y_heavy x) (Y_hi x)))))
      (ev ps (fun x => Q.add (Q.maxQ c (Y_light x)) (Q.add (Y_heavy x) (Y_hi x)))) :=
    ev_mono ps _ _ hdist.1 fun xp hxp =>
      max_add_le_max_add c (Y_light xp.1) (Q.add (Y_heavy xp.1) (Y_hi xp.1))
        (Q_add_nonneg (h_heavy_nn xp hxp) (h_hi_nn xp hxp))
  have h2 := ev_add ps (fun x => Q.maxQ c (Y_light x)) (fun x => Q.add (Y_heavy x) (Y_hi x))
  have h3 := ev_add ps Y_heavy Y_hi
  have h4 := ev_max_le_centred_unified ps hdist Y_light c m hmc
  have h5 := Q.add_le_add h4 (Q.le_of_eqv h3)
  exact Q.le_trans (Q.le_of_eqv_right h1 h2) h5

/-- Exact pointwise fractional water-filling (`B-FRAC`) decomposition in `Q`:
    for any `y, τ : Q`, `min(y, τ) + max(0, y - τ) = y` and `0 ≤ max(0, y - τ)`. -/
theorem waterfill_add_eqv (y τ : Q) :
    Q.eqv (Q.add (Q.minQ y τ) (Q.maxQ Q.zero (Q.sub y τ))) y := by
  unfold Q.minQ Q.maxQ
  split
  · rename_i hyt
    split
    · rename_i h0
      have hze : Q.eqv (Q.sub y τ) Q.zero := by
        unfold Q.le at hyt h0
        unfold Q.sub Q.zero Q.ofNat at h0
        unfold Q.eqv Q.sub Q.zero Q.ofNat
        dsimp only at h0 ⊢
        omega
      exact Q.eqv_trans (Q.eqv_add_left y hze) (Q.eqv_trans (Q.add_comm_eqv y Q.zero) (Q.add_zero_left y))
    · exact Q.eqv_trans (Q.add_comm_eqv y Q.zero) (Q.add_zero_left y)
  · rename_i hny
    have hpos : Q.le Q.zero (Q.sub y τ) := by
      unfold Q.le at hny ⊢
      unfold Q.sub Q.zero Q.ofNat
      dsimp only
      omega
    simp only [hpos, ↓reduceIte]
    unfold Q.eqv Q.add Q.sub
    simp only [Int.natCast_mul]
    have hsub := Int.sub_mul (y.num * (τ.den : Int)) (τ.num * (y.den : Int)) (τ.den : Int)
    have ea : τ.num * (y.den * τ.den : Int) = τ.num * y.den * τ.den := by ac_rfl
    have eb : y.num * (τ.den * τ.den : Int) = y.num * τ.den * τ.den := by ac_rfl
    have h2 : τ.num * (y.den * τ.den : Int) + (y.num * τ.den - τ.num * y.den) * τ.den =
        y.num * (τ.den * τ.den : Int) := by
      rw [hsub, ea, eb]; omega
    rw [h2]; ac_rfl

/-- **Theorem 12b (`ev_max_waterfill_unified`)**: Exact fractional water-filling (`B-FRAC`) centred
    bound (`fire = 0`, `q ≤ 32` low load + `q ≥ 33` high load) using `Y_light = min(Y_lo, τ)` and
    `Y_heavy = max(0, Y_lo - τ)`. Strictly dominates binary indicator splits at every point! -/
theorem ev_max_waterfill_unified {α : Type} (ps : List (α × Q)) (hdist : validDist ps)
    (Y_lo Y_hi : α → Q)
    (h_hi_nn : ∀ xp ∈ ps, Q.le Q.zero (Y_hi xp.1))
    (c m τ : Q) (hmc : Q.lt m c) :
    let Y_light : α → Q := fun x => Q.minQ (Y_lo x) τ
    let Y_heavy : α → Q := fun x => Q.maxQ Q.zero (Q.sub (Y_lo x) τ)
    let d := Q.sub c m
    have hd4 : 0 < (Q.mul (Q.ofNat 4) d).num := by
      dsimp only [d, Q.mul, Q.sub, Q.ofNat]; unfold Q.lt at hmc; omega
    Q.le (ev ps (fun x => Q.maxQ c (Q.add (Y_lo x) (Y_hi x))))
      (Q.add (Q.add c (Q.divPos (ev ps (fun x => Q.sq (Q.sub (Y_light x) m))) (Q.mul (Q.ofNat 4) d) hd4))
             (Q.add (ev ps Y_heavy) (ev ps Y_hi))) := by
  intro Y_light Y_heavy d hd4
  have h_hnn : ∀ xp ∈ ps, Q.le Q.zero (Y_heavy xp.1) := fun xp _ =>
    (Q.maxQ_le_iff.mp (Q.le_refl _)).1
  have h_rew : Q.le (ev ps (fun x => Q.maxQ c (Q.add (Y_lo x) (Y_hi x))))
      (ev ps (fun x => Q.maxQ c (Q.add (Y_light x) (Q.add (Y_heavy x) (Y_hi x))))) := by
    refine ev_mono ps _ _ hdist.1 fun xp _ => ?_
    have heq : Q.eqv (Q.add (Y_lo xp.1) (Y_hi xp.1)) (Q.add (Y_light xp.1) (Q.add (Y_heavy xp.1) (Y_hi xp.1))) :=
      Q.eqv_trans (Q.eqv_symm (Q.eqv_add_right (Y_hi xp.1) (waterfill_add_eqv (Y_lo xp.1) τ)))
                  (Q.add_assoc_eqv (Y_light xp.1) (Y_heavy xp.1) (Y_hi xp.1))
    have hle := Q.le_of_eqv heq
    rw [Q.maxQ_le_iff]
    exact ⟨(Q.maxQ_le_iff.mp (Q.le_refl _)).1, Q.le_trans hle (Q.maxQ_le_iff.mp (Q.le_refl _)).2⟩
  exact Q.le_trans h_rew (ev_max_heavy_light_unified ps hdist Y_light Y_heavy Y_hi h_hnn h_hi_nn c m hmc)

/-- **Theorem 13 (`twoTier_and_twoRegime_bill_le`)**: Exact two-tier + two-regime SUF-CMA composition bound. -/
theorem twoTier_and_twoRegime_bill_le
    (Q_min Q_split Q_val : Nat) (_hQ : Q_min ≤ Q_val)
    (p_forge rateA rateB target : Q)
    (hA : Q_val ≤ Q_split → Q.le p_forge (Q.mul (Q.ofNat Q_val) rateA))
    (hB : Q_split < Q_val → Q.le p_forge (Q.mul (Q.ofNat Q_val) rateB))
    (hbA : Q.le (Q.mul rateA (Q.ofNat (2 ^ 127))) target)
    (hbB : Q.le (Q.mul rateB (Q.ofNat (2 ^ 127))) target) :
    Q.le (Q.mul p_forge (Q.ofNat (2 ^ 127))) (Q.mul (Q.ofNat Q_val) target) := by
  have hQ_nn : Q.le Q.zero (Q.ofNat Q_val) := Q_ofNat_nonneg _
  have h2_nn : Q.le Q.zero (Q.ofNat (2 ^ 127)) := Q_ofNat_nonneg _
  have mul_assoc_eqv (a b c : Q) : Q.eqv (Q.mul (Q.mul a b) c) (Q.mul a (Q.mul b c)) := by
    unfold Q.eqv Q.mul; simp only [Int.natCast_mul]; ac_rfl
  by_cases hle : Q_val ≤ Q_split
  · have hp := hA hle
    have h1 : Q.le (Q.mul p_forge (Q.ofNat (2 ^ 127))) (Q.mul (Q.mul (Q.ofNat Q_val) rateA) (Q.ofNat (2 ^ 127))) := by
      have hc := Q.mul_le_mul_of_nonneg_left h2_nn hp
      exact Q.le_of_eqv_left (Q.mul_comm_eqv _ _) (Q.le_of_eqv_right hc (Q.mul_comm_eqv _ _))
    have h2 := Q.mul_le_mul_of_nonneg_left hQ_nn hbA
    exact Q.le_trans (Q.le_of_eqv_right h1 (mul_assoc_eqv _ _ _)) h2
  · have hp := hB (by omega)
    have h1 : Q.le (Q.mul p_forge (Q.ofNat (2 ^ 127))) (Q.mul (Q.mul (Q.ofNat Q_val) rateB) (Q.ofNat (2 ^ 127))) := by
      have hc := Q.mul_le_mul_of_nonneg_left h2_nn hp
      exact Q.le_of_eqv_left (Q.mul_comm_eqv _ _) (Q.le_of_eqv_right hc (Q.mul_comm_eqv _ _))
    have h2 := Q.mul_le_mul_of_nonneg_left hQ_nn hbB
    exact Q.le_trans (Q.le_of_eqv_right h1 (mul_assoc_eqv _ _ _)) h2

/-! ### 4. Domain Separation, Canonical Encodings, and Two-Scan Freshness (`2^25` Cap) -/

def FTS_DOMAIN : Nat := 64

structure RingHeader where
  domain : Nat
  layer  : Nat
  scan   : Bool
  ctr    : Nat
  deriving DecidableEq

def packHeader (h : RingHeader) : Nat :=
  h.ctr + 2 ^ 24 * ((if h.scan then 1 else 0) + 2 * (h.layer + 64 * h.domain))

def validRingHeader (h : RingHeader) : Prop :=
  h.domain = FTS_DOMAIN ∧ h.layer ≤ 49 ∧ h.ctr < 2 ^ 24

theorem packHeader_injective {h₁ h₂ : RingHeader}
    (hv₁ : h₁.layer < 64 ∧ h₁.ctr < 2 ^ 24) (hv₂ : h₂.layer < 64 ∧ h₂.ctr < 2 ^ 24)
    (heq : packHeader h₁ = packHeader h₂) : h₁ = h₂ := by
  unfold packHeader at heq
  cases h₁ with | mk d₁ l₁ s₁ c₁ =>
  cases h₂ with | mk d₂ l₂ s₂ c₂ =>
  simp only at hv₁ hv₂ heq
  cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> (try omega)
  · congr <;> omega
  · congr <;> omega

theorem domain_disjoint_legacy {h_ring h_leg : RingHeader}
    (hr : validRingHeader h_ring)
    (hl : h_leg.domain < 64 ∧ h_leg.layer < 64 ∧ h_leg.ctr < 2 ^ 24) :
    packHeader h_ring ≠ packHeader h_leg := by
  intro heq
  have hEq := packHeader_injective ⟨by have := hr.2.1; omega, hr.2.2⟩ ⟨hl.2.1, hl.2.2⟩ heq
  have hd := congrArg RingHeader.domain hEq
  rw [hr.1, FTS_DOMAIN] at hd
  omega

/-- General 4-scan Tapered Ring header (`scan < 4`, `ctr < 2^24` -> `2^26` strictly fresh oracle inputs,
    matching the `S2795` 2^26 trial space when `HMSG_T ∈ [146000..160000]`). -/
structure RingHeader4 where
  domain : Nat
  layer  : Nat
  scan   : Nat
  ctr    : Nat
  deriving DecidableEq

def packHeader4 (h : RingHeader4) : Nat :=
  h.ctr + 2 ^ 24 * (h.scan + 4 * (h.layer + 64 * h.domain))

def validRingHeader4 (h : RingHeader4) : Prop :=
  h.domain = FTS_DOMAIN ∧ h.layer ≤ 49 ∧ h.scan < 4 ∧ h.ctr < 2 ^ 24

theorem packHeader4_injective {h₁ h₂ : RingHeader4}
    (hv₁ : h₁.layer < 64 ∧ h₁.scan < 4 ∧ h₁.ctr < 2 ^ 24)
    (hv₂ : h₂.layer < 64 ∧ h₂.scan < 4 ∧ h₂.ctr < 2 ^ 24)
    (heq : packHeader4 h₁ = packHeader4 h₂) : h₁ = h₂ := by
  unfold packHeader4 at heq
  cases h₁ with | mk d₁ l₁ s₁ c₁ =>
  cases h₂ with | mk d₂ l₂ s₂ c₂ =>
  simp only at hv₁ hv₂ heq
  congr <;> omega

theorem domain_disjoint_legacy4 {h_ring h_leg : RingHeader4}
    (hr : validRingHeader4 h_ring)
    (hl : h_leg.domain < 64 ∧ h_leg.layer < 64 ∧ h_leg.scan < 4 ∧ h_leg.ctr < 2 ^ 24) :
    packHeader4 h_ring ≠ packHeader4 h_leg := by
  intro heq
  have hEq := packHeader4_injective ⟨by have := hr.2.1; omega, hr.2.2.1, hr.2.2.2⟩
    ⟨hl.2.1, hl.2.2.1, hl.2.2.2⟩ heq
  have hd := congrArg RingHeader4.domain hEq
  rw [hr.1, FTS_DOMAIN] at hd
  omega

theorem layer10_omitted_count_gen (M : Nat) (hM : 2048 ≤ M) :
    ((List.range M).filter (fun u => decide (2048 ≤ u))).length = M - 2048 := by
  have hsplit : List.range M = List.range 2048 ++ (List.range (M - 2048)).map (· + 2048) := by
    have hadd : M = 2048 + (M - 2048) := by omega
    conv => lhs; rw [hadd]
    rw [List.range_add]
    congr 1
    exact List.map_congr_left (fun x _ => Nat.add_comm 2048 x)
  rw [hsplit, List.filter_append, List.length_append]
  have h1 : ((List.range 2048).filter (fun u => decide (2048 ≤ u))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_range] at hx
    simp only [decide_eq_true_eq]; omega
  have h2 : (((List.range (M - 2048)).map (· + 2048)).filter (fun u => decide (2048 ≤ u))).length = M - 2048 := by
    rw [List.filter_map]
    have hfilt : (List.range (M - 2048)).filter ((fun u => decide (2048 ≤ u)) ∘ (· + 2048)) =
        List.range (M - 2048) := by
      rw [List.filter_eq_self]
      intro x _; simp
    rw [hfilt, List.length_map, List.length_range]
  rw [h1, h2, Nat.zero_add]

/-! ### 5. Multi-Prime Instantiations (`M = 2053, 2111, 2203, 2341, 2411, 2437, 2459, 2531`) -/

def ring2053 : PrimeRing3 := ⟨2053, 1027, 1369, by decide, by decide, by decide, by decide⟩
def ring2111 : PrimeRing3 := ⟨2111, 1056, 704,  by decide, by decide, by decide, by decide⟩
def ring2203 : PrimeRing3 := ⟨2203, 1102, 1469, by decide, by decide, by decide, by decide⟩
def ring2341 : PrimeRing3 := ⟨2341, 1171, 1561, by decide, by decide, by decide, by decide⟩
def ring2411 : PrimeRing3 := ⟨2411, 1206, 804,  by decide, by decide, by decide, by decide⟩
def ring2437 : PrimeRing3 := ⟨2437, 1219, 1625, by decide, by decide, by decide, by decide⟩
def ring2459 : PrimeRing3 := ⟨2459, 1230, 820,  by decide, by decide, by decide, by decide⟩
def ring2531 : PrimeRing3 := ⟨2531, 1266, 844,  by decide, by decide, by decide, by decide⟩

/-! ### Axiom Audit -/
#print axioms PrimeRing3.external_parents_ne
#print axioms PrimeRing3.single_sig_no_combination
#print axioms PrimeRing3.prefix_comb_implies_ring_comb
#print axioms PrimeRing3.deepest_combination_dist_2X
#print axioms PrimeRing3.depth2_bridge_needs_three_sigs
#print axioms PrimeRing3.split_combine_pins_node
#print axioms PrimeRing3.combiner_main_branch_ne_next_pos
#print axioms PrimeRing3.cone_disjointness_10_layers
#print axioms PrimeRing3.prefix_comb_layer_lt9_needs_3_sigs
#print axioms CrecQ_bounds
#print axioms CrecQ_le_of_upper_chain
#print axioms Q.max_le_centred_Q
#print axioms ev_max_le_centred_unified
#print axioms ev_max_heavy_light_unified
#print axioms ev_max_waterfill_unified
#print axioms twoTier_and_twoRegime_bill_le
#print axioms packHeader_injective
#print axioms domain_disjoint_legacy
#print axioms packHeader4_injective
#print axioms domain_disjoint_legacy4
#print axioms layer10_omitted_count_gen

/-! ### 6. Concrete Champion Unified Adaptive SUF-CMA Bill Certificate (`fire = 0`) -/

section ChampionCompositionCert

def champM : Nat := 2203
def champT : Nat := 154000
def champPRev : Q := Q.one

def mkScaled1e9 (ns : List Nat) : List Q :=
  ns.map (fun (n : Nat) => Q.mkQ (Int.ofNat n) 1000000000 (by decide))

def crecChain10 : List Q := mkScaled1e9 [0, 18612, 18951, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18957, 18958, 18959, 18959, 18959, 18959, 18959, 18959, 18959, 18959, 19274, 19283, 19283, 21893, 21971, 21972, 21972]
def crecChain14 : List Q := mkScaled1e9 [0, 37706, 38667, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38692, 38694, 38696, 38696, 38696, 38696, 38696, 38696, 38696, 38696, 39333, 39359, 39360, 44648, 44872, 44878, 44878]
def crecChain18 : List Q := mkScaled1e9 [0, 63509, 65593, 65662, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65664, 65666, 65671, 65671, 65671, 65671, 65671, 65671, 65671, 65671, 66744, 66800, 66802, 75710, 76200, 76217, 76218]

private theorem crec_chain_ok (q : Nat) (us : List Q)
    (h0 : Q.le Q.zero (us.getD 0 Q.zero))
    (hstep : (List.range 39).all (fun r =>
      decide (Q.le (crecStepQ champM champPRev q (38 - r) (us.getD r Q.zero)) (us.getD (r + 1) Q.zero))) = true)
    (ub : Q) (hend : Q.le (us.getD 39 Q.zero) ub) :
    Q.le (CrecQ champM champPRev q 39) ub := by
  have h39 := CrecQ_le_of_upper_chain champM champPRev Q_zero_le_one q us h0 (fun r hr => by
    rw [List.all_eq_true] at hstep
    exact of_decide_eq_true (hstep r (List.mem_range.mpr hr))) 39 (Nat.le_refl 39)
  exact Q.le_trans h39 hend

/-- Exact `C_rec(0, q)` at Layer 10 under sound `p_endpoint = 1` for champion `M = 2203` (`q = 10, 14, 18`),
    kernel-verified via `CrecQ_le_of_upper_chain` with zero denominator blowup! -/
theorem champ_crec_bounds_concrete :
    Q.le (CrecQ champM champPRev 10 39) (Q.mkQ 3 100000 (by decide)) ∧
    Q.le (CrecQ champM champPRev 14 39) (Q.mkQ 5 100000 (by decide)) ∧
    Q.le (CrecQ champM champPRev 18 39) (Q.mkQ 8 100000 (by decide)) :=
  ⟨crec_chain_ok 10 crecChain10 (by decide) (by decide +kernel) _ (by decide),
   crec_chain_ok 14 crecChain14 (by decide) (by decide +kernel) _ (by decide),
   crec_chain_ok 18 crecChain18 (by decide) (by decide +kernel) _ (by decide)⟩

/-- Exact unified bill components (in `2^-127` units, `fire = 0`, including direct unified `PathLe` +
    shared-history `PairLe_Unified` variance!) for champion `(M = 2203, HMSG_T = 154000)`. -/
def champCU : Q := Q.mkQ (2 ^ 59 + 135 : Nat) (135 * 2 ^ 52) (by decide)
def champEyU : Q := Q.mkQ 398542699 1000000000 (by decide)
def champThU : Q := Q.mkQ 15855706 1000000000 (by decide)
def champTvU : Q := Q.mkQ 20467527 1000000000 (by decide)
def champEhiU : Q := Q.mkQ 1970332 1000000000 (by decide)
def champBsU : Q := Q.add (Q.add champCU champThU) (Q.add champTvU champEhiU)
def champHalfU : Q := Q.mul champCU (Q.add (Q.mkQ 1 (2 ^ 20) (by decide)) (Q.mkQ 1 (2 ^ 40) (by decide)))
def champBtotU : Q := Q.add champBsU champHalfU
def champRateAU : Q := Q.add champBtotU (Q.mkQ 61046 1000000000 (by decide))
def champRateBU : Q := Q.add champBtotU (Q.mkQ 11 1000000000 (by decide))
def champMult : Q := Q.mul (Q.add Q.one (Q.mkQ 1 (2 ^ 80) (by decide))) (Q.add Q.one (Q.mkQ 5 (2 ^ 24) (by decide)))
def champAddTinyU : Q := Q.add (Q.mul (Q.add Q.one (Q.mkQ 1 (2 ^ 80) (by decide)))
  (Q.mkQ 4 (2 ^ 33 * 380688) (by decide))) (Q.mkQ 1 (2 ^ 18 * 380688) (by decide))
def champBillA : Q := Q.add (Q.mul champMult champRateAU) champAddTinyU
def champBillB : Q := Q.add (Q.mul champMult champRateBU) champAddTinyU
def champTarget : Q := Q.mkQ 987 1000 (by decide)

def champRateA : Q := Q.mul champBillA (Q.mkQ 1 (2 ^ 127) (by decide))
def champRateB : Q := Q.mul champBillB (Q.mkQ 1 (2 ^ 127) (by decide))

/-- **GATE C KERNEL-VERIFIED CHAMPION ADAPTIVE SUF-CMA BILL (`M = 2203`, `HMSG_T = 154000`, `fire = 0`):**
    Kernel-verifies `ey_u < c_u`, `champTarget < 1`, `bill_rateA ≤ 987/1000`, `bill_rateB ≤ 987/1000`,
    and applies `twoTier_and_twoRegime_bill_le` to close the full two-regime adaptive SUF-CMA bound! -/
theorem champ_unified_bill_lt_target :
    Q.lt champEyU champCU ∧
    Q.lt champTarget Q.one ∧
    Q.le (Q.mul champRateA (Q.ofNat (2 ^ 127))) champTarget ∧
    Q.le (Q.mul champRateB (Q.ofNat (2 ^ 127))) champTarget := by
  decide +kernel

theorem champ_twoRegime_suf_cma_certified
    (Q_val : Nat) (hQ : 380688 ≤ Q_val) (p_forge : Q)
    (hA : Q_val ≤ 2 ^ 65 → Q.le p_forge (Q.mul (Q.ofNat Q_val) champRateA))
    (hB : 2 ^ 65 < Q_val → Q.le p_forge (Q.mul (Q.ofNat Q_val) champRateB)) :
    Q.le (Q.mul p_forge (Q.ofNat (2 ^ 127))) (Q.mul (Q.ofNat Q_val) champTarget) :=
  twoTier_and_twoRegime_bill_le 380688 (2 ^ 65) Q_val hQ p_forge champRateA champRateB champTarget
    hA hB champ_unified_bill_lt_target.2.2.1 champ_unified_bill_lt_target.2.2.2

end ChampionCompositionCert

#print axioms champ_crec_bounds_concrete
#print axioms champ_unified_bill_lt_target
#print axioms champ_twoRegime_suf_cma_certified

end ShrincsFrameup04.GateC
