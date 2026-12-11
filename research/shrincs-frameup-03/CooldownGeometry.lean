import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# SHRINCS-FRAMEUP-03 Gate A: Exact Cooldown Geometry of the Continuous-Halving Tapered Ring

Formalizes the unified offset schedule `X ℓ = 2^(9 - ℓ) mod 2053` across the binary prefix
(`ℓ = 0..9`), the Layer 9 → 10 seam (`X 9 = 1`, `X 10 = 1027 = 2⁻¹ mod 2053`), and the
39-layer ring (`ℓ = 10..48`).

Proves (using only contest-permitted Lean axioms `propext`, `Classical.choice`, `Quot.sound`):
1. Unified halving recurrence `2 * X (ℓ + 1) = X ℓ` in `ZMod 2053` and exact normalized
   relative-offset dynamics `u_{t+1} = 2 u_t + 2(b_h(t) - b_r(t))`.
2. Exact characterization of direct target interactions (`u_t ∈ {-1, 0, +1}`), unique
   re-entry through `p_join`, and exact post-event departure states (`u ∈ {±2}` for exit,
   top-root split, join-miss, side-hit; `u ∈ {±4}` for shared-chain sibling reveal).
3. Closed-form finite-group subset-sum `iterU u₀ b_h b_r d = 2^d u₀ + 2(A - B)` with
   bijective bit-vector encoding `bitsEquiv : (Fin d → Fin 2) ≃ Fin (2^d)`.
4. Exact finite-group counting theorems for EVERY fixed target bitstring `B < 2^d`:
   - `u₀ ∈ {±2}`: `0` hits to `{-1, 0, +1}` for `d ≤ 9` (ages `1..10`); first wraparound
     at `d = 10` (age `11`) with `0` hits to `0` and `≤ 1` (`≤ 1/1024`) to each of `±1`
     (with attainability witness).
   - `u₀ ∈ {±4}`: `0` hits to `{-1, 0, +1}` for `d ≤ 8` (departure ages `1..9`); first
     wraparound at `d = 9` (age `10`) with `0` hits to `0` and `≤ 1` (`≤ 1/512`) to each of
     `±1` (with attainability witness); `≤ 1` (`≤ 1/1024`) at `d = 10`.
   - Universal tail bound for ALL `d ≥ 11`, ALL `u₀ : ZMod 2053`, ALL `B`, ALL `y`:
     `hitCount d u₀ B y ≤ 2^(d - 11)` (probability `≤ 1/2048`).
5. Explicit counterexample for the naive `X₀ = 1` (`s = 0`) seam diamond (`1/4` immediate
   Layer-10 rejoin over `(bh₁₀, br₁₀)`).
6. Explicit bridge distinguishing unconditional route probabilities from conditional hazards
   given non-reunion survival, proving exact uniform survival-conditioned upper bounds
   `hSoundPm2(d) ≤ 1/1990` and `hSoundPm4(d) ≤ 1/1982` across the entire 39-layer ring (`d ≤ 38`).
-/

namespace ShrincsFrameup03.GateA

/-- Ring prime width `m = 2053`. -/
def M : Nat := 2053

theorem M_prime : Nat.Prime M := by
  unfold M
  norm_num

/-- Modular inverse of `2` modulo `2053`: `X₀ = 1027`. -/
def inv2 : ZMod M := (1027 : ZMod M)

theorem two_mul_inv2 : (2 : ZMod M) * inv2 = 1 := by
  decide

theorem inv2_mul_two : inv2 * (2 : ZMod M) = 1 := by
  decide

/-- Cancellation of `2` in `ZMod 2053` via multiplication by `inv2`. -/
theorem cancel_two {z : ZMod M} (h : (2 : ZMod M) * z = 0) : z = 0 := by
  calc z = 1 * z := (one_mul z).symm
    _ = (inv2 * (2 : ZMod M)) * z := by rw [inv2_mul_two]
    _ = inv2 * ((2 : ZMod M) * z) := by rw [mul_assoc]
    _ = inv2 * 0 := by rw [h]
    _ = 0 := mul_zero inv2

/-- Unified continuous-halving offset schedule `X ℓ = 2^(9 - ℓ) mod 2053`:
    - `ℓ = 0..9`: prefix transitions (`2^9 = 512` down to `2^0 = 1`)
    - `ℓ = 10..48`: ring transitions (`2⁻¹ = 1027`, `2⁻² = 1540`, ...). -/
def X (ℓ : Nat) : ZMod M :=
  if ℓ ≤ 9 then (2 : ZMod M) ^ (9 - ℓ) else inv2 ^ (ℓ - 9)

/-- Modular inverse of `X ℓ` in `ZMod 2053`. -/
def Xinv (ℓ : Nat) : ZMod M :=
  if ℓ ≤ 9 then inv2 ^ (9 - ℓ) else (2 : ZMod M) ^ (ℓ - 9)

theorem X_mul_Xinv (ℓ : Nat) : X ℓ * Xinv ℓ = 1 := by
  unfold X Xinv
  split_ifs with h
  · rw [← mul_pow, two_mul_inv2, one_pow]
  · rw [← mul_pow, inv2_mul_two, one_pow]

theorem Xinv_mul_X (ℓ : Nat) : Xinv ℓ * X ℓ = 1 := by
  rw [mul_comm, X_mul_Xinv]

theorem X_ne_zero (ℓ : Nat) : X ℓ ≠ 0 := by
  intro h
  have h1 := X_mul_Xinv ℓ
  rw [h, zero_mul] at h1
  have hne : (0 : ZMod M) ≠ 1 := by decide
  exact hne h1

/-- Exact seam values: `X 9 = 1` (Layer 9 → 10) and `X 10 = 1027 = 2⁻¹ mod 2053`. -/
theorem X_seam : X 9 = 1 ∧ X 10 = inv2 ∧ (X 10).val = 1027 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Unified halving identity across prefix, seam (`ℓ = 9`), and ring (`ℓ ≥ 10`). -/
theorem X_halving (ℓ : Nat) : (2 : ZMod M) * X (ℓ + 1) = X ℓ := by
  unfold X
  by_cases h1 : ℓ + 1 ≤ 9
  · have h0 : ℓ ≤ 9 := by omega
    rw [if_pos h1, if_pos h0]
    have hexp : 9 - ℓ = (9 - (ℓ + 1)) + 1 := by omega
    rw [hexp, pow_succ']
  · by_cases h0 : ℓ ≤ 9
    · have hℓ : ℓ = 9 := by omega
      subst hℓ
      simp only [show ¬(10 ≤ 9) by omega, ↓reduceIte, le_refl, Nat.sub_self, pow_zero,
        show 10 - 9 = 1 by omega, pow_one, two_mul_inv2]
    · rw [if_neg h1, if_neg h0]
      have hexp : ℓ + 1 - 9 = (ℓ - 9) + 1 := by omega
      rw [hexp, pow_succ', ← mul_assoc, two_mul_inv2, one_mul]

/-- Inverse halving identity: `Xinv (ℓ + 1) = 2 * Xinv ℓ`. -/
theorem Xinv_step (ℓ : Nat) : Xinv (ℓ + 1) = (2 : ZMod M) * Xinv ℓ := by
  calc
    Xinv (ℓ + 1) = 1 * Xinv (ℓ + 1) := (one_mul _).symm
    _ = (Xinv ℓ * X ℓ) * Xinv (ℓ + 1) := by rw [Xinv_mul_X]
    _ = Xinv ℓ * ((2 : ZMod M) * X (ℓ + 1)) * Xinv (ℓ + 1) := by rw [← X_halving ℓ]
    _ = (2 : ZMod M) * Xinv ℓ * (X (ℓ + 1) * Xinv (ℓ + 1)) := by ring
    _ = (2 : ZMod M) * Xinv ℓ := by rw [X_mul_Xinv, mul_one]

/-! ### Exact relative-offset dynamics and direct-interaction geometry -/

/-- Position walk in `ZMod 2053` starting from top root `n0 : Fin 2` (weighted `2^10 = 2 * X 0`). -/
def walkPos (n0 : Fin 2) (b : Nat → Fin 2) : Nat → ZMod M
  | 0 => (n0.val : ZMod M) * ((2 : ZMod M) * X 0)
  | t + 1 => walkPos n0 b t + ((b t).val : ZMod M) * X t

/-- Normalized relative offset `u t = (pos_h t - pos_r t) * Xinv t`. -/
def relU (n0h n0r : Fin 2) (bh br : Nat → Fin 2) (t : Nat) : ZMod M :=
  (walkPos n0h bh t - walkPos n0r br t) * Xinv t

/-- Initial normalized offset at Layer 0: `0` if same top root, `±2` if distinct top roots. -/
theorem relU_zero (n0h n0r : Fin 2) (bh br : Nat → Fin 2) :
    relU n0h n0r bh br 0 = (2 : ZMod M) * ((n0h.val : ZMod M) - (n0r.val : ZMod M)) := by
  unfold relU walkPos
  calc
    ((n0h.val : ZMod M) * ((2 : ZMod M) * X 0) - (n0r.val : ZMod M) * ((2 : ZMod M) * X 0)) * Xinv 0
      = (2 : ZMod M) * ((n0h.val : ZMod M) - (n0r.val : ZMod M)) * (X 0 * Xinv 0) := by ring
    _ = (2 : ZMod M) * ((n0h.val : ZMod M) - (n0r.val : ZMod M)) := by rw [X_mul_Xinv, mul_one]

theorem relU_zero_distinct (n0h n0r : Fin 2) (bh br : Nat → Fin 2) (hne : n0h ≠ n0r) :
    relU n0h n0r bh br 0 = 2 ∨ relU n0h n0r bh br 0 = -2 := by
  rw [relU_zero]
  fin_cases n0h <;> fin_cases n0r <;> simp_all

/-- Exact affine recurrence `u_{t+1} = 2 u_t + 2 (b_h(t) - b_r(t))` at every layer `t`. -/
theorem relU_step (n0h n0r : Fin 2) (bh br : Nat → Fin 2) (t : Nat) :
    relU n0h n0r bh br (t + 1) =
      (2 : ZMod M) * relU n0h n0r bh br t +
      (2 : ZMod M) * (((bh t).val : ZMod M) - ((br t).val : ZMod M)) := by
  simp only [relU, walkPos, Xinv_step t]
  calc
    (walkPos n0h bh t + ((bh t).val : ZMod M) * X t -
      (walkPos n0r br t + ((br t).val : ZMod M) * X t)) * ((2 : ZMod M) * Xinv t)
      = (2 : ZMod M) * ((walkPos n0h bh t - walkPos n0r br t) * Xinv t) +
        (2 : ZMod M) * (((bh t).val : ZMod M) - ((br t).val : ZMod M)) * (X t * Xinv t) := by ring
    _ = (2 : ZMod M) * ((walkPos n0h bh t - walkPos n0r br t) * Xinv t) +
        (2 : ZMod M) * (((bh t).val : ZMod M) - ((br t).val : ZMod M)) := by rw [X_mul_Xinv, mul_one]

/-- Target child's other parent (`p_join`) and target sibling's other parent (`p_sib`) in `u`-coordinates. -/
def pJoin (br : Fin 2) : ZMod M := if br.val = 0 then -1 else 1
def pSib (br : Fin 2) : ZMod M := if br.val = 0 then 1 else -1

theorem pJoin_ne_pSib (br : Fin 2) : pJoin br ≠ pSib br := by
  fin_cases br <;> decide

/-- Direct child-set intersection iff `u_t ∈ {-1, 0, 1}`:
    Children of `pos` at layer `t` are `{pos, pos + X t}`. Thus
    `{pos_h, pos_h + X t} ∩ {pos_r, pos_r + X t} ≠ ∅` iff `u_t ∈ {-1, 0, 1}`. -/
theorem direct_interaction_iff (pos_h pos_r : ZMod M) (t : Nat) :
    (pos_h = pos_r ∨ pos_h = pos_r + X t ∨ pos_h + X t = pos_r ∨ pos_h + X t = pos_r + X t) ↔
      ((pos_h - pos_r) * Xinv t = 0 ∨ (pos_h - pos_r) * Xinv t = 1 ∨
       (pos_h - pos_r) * Xinv t = -1) := by
  have hx := X_mul_Xinv t
  have hxi := Xinv_mul_X t
  constructor
  · rintro (h | h | h | h)
    · left; rw [h, sub_self, zero_mul]
    · right; left
      have : pos_h - pos_r = X t := by rw [h]; ring
      rw [this, hx]
    · right; right
      have : pos_h - pos_r = -X t := by
        have h' := congrArg (fun z => z - pos_r - X t) h
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'
      rw [this, neg_mul, hx]
    · left
      have : pos_h - pos_r = 0 := by
        have h' := congrArg (fun z => z - X t - pos_r) h
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'
      rw [this, zero_mul]
  · rintro (h | h | h)
    · left
      have h' := congrArg (fun z => z * X t) h
      rw [mul_assoc, hxi, mul_one, zero_mul] at h'
      exact sub_eq_zero.mp h'
    · right; left
      have h' := congrArg (fun z => z * X t) h
      rw [mul_assoc, hxi, mul_one, one_mul] at h'
      calc pos_h = (pos_h - pos_r) + pos_r := by ring
        _ = X t + pos_r := by rw [h']
        _ = pos_r + X t := by ring
    · right; right; left
      have h' := congrArg (fun z => z * X t) h
      rw [mul_assoc, hxi, mul_one, neg_one_mul] at h'
      calc pos_h + X t = (pos_h - pos_r) + pos_r + X t := by ring
        _ = (-X t) + pos_r + X t := by rw [h']
        _ = pos_r := by ring

/-- Exact one-step transition in normalized coordinates. -/
def stepU (u : ZMod M) (bh br : Fin 2) : ZMod M :=
  (2 : ZMod M) * u + (2 : ZMod M) * ((bh.val : ZMod M) - (br.val : ZMod M))

/-- Unique re-entry theorem: from any `u ≠ 0`, `stepU u bh br = 0` holds ONLY when
    `u = pJoin br` and `bh ≠ br`. Thus a first passage into `{-1, 0, +1}` can NEVER
    land directly on `0`. -/
theorem rejoin_only_via_pJoin (u : ZMod M) (bh br : Fin 2) (hne : u ≠ 0)
    (h0 : stepU u bh br = 0) : u = pJoin br ∧ bh ≠ br := by
  unfold stepU at h0
  have hfac : (2 : ZMod M) * (u + ((bh.val : ZMod M) - (br.val : ZMod M))) = 0 := by
    calc (2 : ZMod M) * (u + ((bh.val : ZMod M) - (br.val : ZMod M)))
        = (2 : ZMod M) * u + (2 : ZMod M) * ((bh.val : ZMod M) - (br.val : ZMod M)) := by ring
      _ = 0 := h0
  have hsum : u + ((bh.val : ZMod M) - (br.val : ZMod M)) = 0 := cancel_two hfac
  have hu : u = (br.val : ZMod M) - (bh.val : ZMod M) := by
    calc u = u + ((bh.val : ZMod M) - (br.val : ZMod M)) - ((bh.val : ZMod M) - (br.val : ZMod M)) := by ring
      _ = 0 - ((bh.val : ZMod M) - (br.val : ZMod M)) := by rw [hsum]
      _ = (br.val : ZMod M) - (bh.val : ZMod M) := by ring
  fin_cases bh <;> fin_cases br <;> simp_all [pJoin]

/-- Exact post-event departure states:
    1. On-route exit (`u = 0, bh ≠ br`) → `±2`
    2. Join-miss (`u = pJoin br, bh = br`) → `±2`
    3. Side-hit (`u = pSib br, bh = br`) → `±2`
    4. Shared-chain reveal (`u = pSib br, bh ≠ br`) → `±4`. -/
theorem exit_and_hit_destinations (bh br : Fin 2) :
    (bh ≠ br → stepU 0 bh br = 2 ∨ stepU 0 bh br = -2) ∧
    (bh = br → stepU (pJoin br) bh br = 2 ∨ stepU (pJoin br) bh br = -2) ∧
    (bh = br → stepU (pSib br) bh br = 2 ∨ stepU (pSib br) bh br = -2) ∧
    (bh ≠ br → stepU (pSib br) bh br = 4 ∨ stepU (pSib br) bh br = -4) := by
  fin_cases bh <;> fin_cases br <;> simp [stepU, pJoin, pSib] <;> decide

/-! ### Closed-form subset-sum and bijective bit-vector encoding -/

/-- `d`-step iteration of the normalized relative walk. -/
def iterU (u0 : ZMod M) : (d : Nat) → (Fin d → Fin 2) → (Fin d → Fin 2) → ZMod M
  | 0, _, _ => u0
  | d + 1, bh, br =>
      stepU (iterU u0 d (fun i => bh i.castSucc) (fun i => br i.castSucc))
            (bh (Fin.last d)) (br (Fin.last d))

/-- Big-endian integer value of a `d`-bit vector (`∈ [0, 2^d)`). -/
def bitsVal : (d : Nat) → (Fin d → Fin 2) → Nat
  | 0, _ => 0
  | d + 1, f => 2 * bitsVal d (fun i => f i.castSucc) + (f (Fin.last d)).val

theorem bitsVal_lt : ∀ (d : Nat) (f : Fin d → Fin 2), bitsVal d f < 2 ^ d
  | 0, _ => by simp [bitsVal]
  | d + 1, f => by
      simp only [bitsVal, pow_succ']
      have ih := bitsVal_lt d (fun i => f i.castSucc)
      have hb := (f (Fin.last d)).isLt
      omega

private theorem div_two_lt_pow {d k : Nat} (hk : k < 2 ^ (d + 1)) : k / 2 < 2 ^ d := by
  rw [pow_succ'] at hk
  omega

/-- Inverse map decoding `n < 2^d` into `Fin d → Fin 2`. -/
def valBits : (d : Nat) → Fin (2 ^ d) → (Fin d → Fin 2)
  | 0, _ => fun i => Fin.elim0 i
  | d + 1, n => fun i =>
      Fin.lastCases
        ⟨n.val % 2, Nat.mod_lt _ (by decide)⟩
        (fun j => valBits d ⟨n.val / 2, div_two_lt_pow n.isLt⟩ j)
        i

theorem bitsVal_valBits : ∀ (d : Nat) (n : Fin (2 ^ d)), bitsVal d (valBits d n) = n.val
  | 0, n => by have := n.isLt; simp [bitsVal]
  | d + 1, n => by
      simp only [bitsVal, valBits, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [bitsVal_valBits d ⟨n.val / 2, div_two_lt_pow n.isLt⟩]
      exact Nat.div_add_mod n.val 2

theorem valBits_bitsVal : ∀ (d : Nat) (f : Fin d → Fin 2),
    valBits d ⟨bitsVal d f, bitsVal_lt d f⟩ = f
  | 0, f => by funext i; exact Fin.elim0 i
  | d + 1, f => by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [valBits, bitsVal, Fin.lastCases_last]
        apply Fin.ext
        simp only []
        have hb := (f (Fin.last d)).isLt
        omega
      · intro j
        simp only [valBits, bitsVal, Fin.lastCases_castSucc]
        have hb := (f (Fin.last d)).isLt
        have hdiv : (2 * bitsVal d (fun k => f k.castSucc) + (f (Fin.last d)).val) / 2 =
            bitsVal d (fun k => f k.castSucc) := by omega
        have hfin : (⟨(2 * bitsVal d (fun k => f k.castSucc) + (f (Fin.last d)).val) / 2,
            div_two_lt_pow (bitsVal_lt (d + 1) f)⟩ : Fin (2 ^ d)) =
            ⟨bitsVal d (fun k => f k.castSucc), bitsVal_lt d _⟩ := Fin.ext hdiv
        rw [hfin]
        exact congrFun (valBits_bitsVal d (fun k => f k.castSucc)) j

/-- Bijection between `d`-step bitstrings `Fin d → Fin 2` and `Fin (2^d)`. -/
def bitsEquiv (d : Nat) : (Fin d → Fin 2) ≃ Fin (2 ^ d) where
  toFun f := ⟨bitsVal d f, bitsVal_lt d f⟩
  invFun n := valBits d n
  left_inv f := valBits_bitsVal d f
  right_inv n := Fin.ext (bitsVal_valBits d n)

/-- Closed-form finite-group subset-sum:
    `iterU u₀ bh br d = 2^d * u₀ + 2 * (bitsVal bh - bitsVal br)` in `ZMod 2053`. -/
theorem iterU_closed (u0 : ZMod M) : ∀ (d : Nat) (bh br : Fin d → Fin 2),
    iterU u0 d bh br =
      (2 : ZMod M) ^ d * u0 +
      (2 : ZMod M) * ((bitsVal d bh : ZMod M) - (bitsVal d br : ZMod M))
  | 0, _, _ => by simp [iterU, bitsVal]
  | d + 1, bh, br => by
      simp only [iterU, stepU, bitsVal]
      rw [iterU_closed u0 d (fun i => bh i.castSucc) (fun i => br i.castSucc)]
      push_cast
      rw [pow_succ']
      ring

/-! ### Exact finite-group hit counting -/

/-- Exact integer subset-sum expression in `ZMod 2053`. -/
def hitPred (d : Nat) (u0 : ZMod M) (B : Nat) (y : ZMod M) (A : Fin (2 ^ d)) : Prop :=
  (2 : ZMod M) ^ d * u0 + (2 : ZMod M) * ((A.val : ZMod M) - (B : ZMod M)) = y

instance (d : Nat) (u0 : ZMod M) (B : Nat) (y : ZMod M) :
    DecidablePred (hitPred d u0 B y) := fun _A =>
  inferInstanceAs (Decidable (_ = _))

/-- Number of `A ∈ [0, 2^d)` hitting residue `y` for fixed `u₀` and target `B`. -/
def hitCount (d : Nat) (u0 : ZMod M) (B : Nat) (y : ZMod M) : Nat :=
  (Finset.univ.filter (hitPred d u0 B y)).card

/-- Number of bitstrings `bh : Fin d → Fin 2` hitting residue `y` equals `hitCount`. -/
theorem bitstring_hitCount_eq (d : Nat) (u0 : ZMod M) (br : Fin d → Fin 2) (y : ZMod M) :
    (Finset.univ.filter (fun bh : Fin d → Fin 2 => iterU u0 d bh br = y)).card =
      hitCount d u0 (bitsVal d br) y := by
  unfold hitCount
  refine Finset.card_bij (fun bh _ => bitsEquiv d bh) ?_ ?_ ?_
  · intro bh hbh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbh ⊢
    unfold hitPred bitsEquiv
    simpa [iterU_closed] using hbh
  · intro a _ b _ hab
    exact (bitsEquiv d).injective hab
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    refine ⟨(bitsEquiv d).symm A, ?_, (bitsEquiv d).apply_symm_apply A⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [iterU_closed]
    have hval : bitsVal d ((bitsEquiv d).symm A) = A.val := bitsVal_valBits d A
    rw [hval]
    exact hA

/-- Key congruence helper: if `hitPred` holds for `A₁` and `A₂`, then `A₁ ≡ A₂ (mod 2053)`. -/
private theorem hitPred_mod_eq {d : Nat} {u0 : ZMod M} {B : Nat} {y : ZMod M}
    {A1 A2 : Fin (2 ^ d)} (h1 : hitPred d u0 B y A1) (h2 : hitPred d u0 B y A2) :
    A1.val % M = A2.val % M := by
  unfold hitPred at h1 h2
  have hdiff : (2 : ZMod M) * ((A1.val : ZMod M) - (A2.val : ZMod M)) = 0 := by
    calc (2 : ZMod M) * ((A1.val : ZMod M) - (A2.val : ZMod M))
        = ((2 : ZMod M) ^ d * u0 + (2 : ZMod M) * ((A1.val : ZMod M) - (B : ZMod M))) -
          ((2 : ZMod M) ^ d * u0 + (2 : ZMod M) * ((A2.val : ZMod M) - (B : ZMod M))) := by ring
      _ = y - y := by rw [h1, h2]
      _ = 0 := sub_self y
  have heq : (A1.val : ZMod M) = (A2.val : ZMod M) :=
    sub_eq_zero.mp (cancel_two hdiff)
  have hval := congrArg ZMod.val heq
  simpa [ZMod.val_natCast] using hval

/-- Injectivity bound for `d ≤ 10` (`2^d ≤ 1024 < 2053`): at most `1` solution to ANY residue `y`. -/
theorem hitCount_le_one_of_le_ten (d : Nat) (hd : d ≤ 10) (u0 : ZMod M) (B : Nat) (y : ZMod M) :
    hitCount d u0 B y ≤ 1 := by
  unfold hitCount
  refine Finset.card_le_one.mpr ?_
  intro A1 h1 A2 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hmod := hitPred_mod_eq h1 h2
  have hpow : 2 ^ d < M := by
    have h10 : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hd
    have hM : M = 2053 := rfl
    omega
  have h1lt : A1.val < M := lt_trans A1.isLt hpow
  have h2lt : A2.val < M := lt_trans A2.isLt hpow
  rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
  exact Fin.ext hmod

/-- Universal tail bound for ALL `d ≥ 11`, ALL `u₀`, ALL `B`, ALL `y`:
    `hitCount d u₀ B y ≤ 2^(d - 11)` (i.e. probability `≤ 1/2048`). -/
theorem tail_bound_all_d (d : Nat) (hd : 11 ≤ d) (u0 : ZMod M) (B : Nat) (y : ZMod M) :
    hitCount d u0 B y ≤ 2 ^ (d - 11) := by
  unfold hitCount
  have hMlt : 2 ^ d < 2 ^ (d - 11) * M := by
    have hsplit : 2 ^ d = 2 ^ (d - 11) * 2 ^ 11 := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hsplit]
    have hpos : 0 < 2 ^ (d - 11) := Nat.pos_of_ne_zero (by positivity)
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 11 < M) hpos
  let f : Fin (2 ^ d) → Fin (2 ^ (d - 11)) := fun A =>
    ⟨A.val / M, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_trans A.isLt hMlt)⟩
  have hcard : (Finset.univ.filter (hitPred d u0 B y)).card ≤
      (Finset.univ : Finset (Fin (2 ^ (d - 11)))).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
    intro A1 h1 A2 h2 hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hmod := hitPred_mod_eq h1 h2
    have hdiv : A1.val / M = A2.val / M := congrArg Fin.val hf
    apply Fin.ext
    calc A1.val = M * (A1.val / M) + A1.val % M := (Nat.div_add_mod A1.val M).symm
      _ = M * (A2.val / M) + A2.val % M := by rw [hdiv, hmod]
      _ = A2.val := Nat.div_add_mod A2.val M
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

theorem tail_prob_all_d (d : Nat) (hd : 11 ≤ d) (u0 : ZMod M) (B : Nat) (y : ZMod M) :
    2048 * hitCount d u0 B y ≤ 2 ^ d := by
  have h1 := tail_bound_all_d d hd u0 B y
  have hsplit : 2 ^ d = 2048 * 2 ^ (d - 11) := by
    have : 2048 = 2 ^ 11 := by decide
    rw [this, ← pow_add, Nat.add_sub_cancel' hd]
  rw [hsplit]
  exact Nat.mul_le_mul_left 2048 h1

/-! ### Exact integer-lift exclusion lemmas for `u₀ ∈ {±2}` and `u₀ ∈ {±4}` -/

/-- Helper: if an integer `z` satisfies `(z : ZMod M) = 0` and `-M < z < M`, then `z = 0`. -/
private theorem int_eq_zero_of_zmod_eq_zero {z : Int} (hz : (z : ZMod M) = 0)
    (hlo : -(M : Int) < z) (hhi : z < (M : Int)) : z = 0 := by
  have hdvd : (M : Int) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z M).mp hz
  rcases hdvd with ⟨k, rfl⟩
  have hMpos : (0 : Int) < M := by decide
  have hk0 : k = 0 := by nlinarith
  simp [hk0]

/-- Helper: if an even integer `z` satisfies `(z : ZMod M) = 0` and `-2*M < z < 2*M`, then `z = 0`. -/
private theorem even_int_eq_zero_of_zmod_eq_zero {z : Int} (heven : ∃ t : Int, z = 2 * t)
    (hz : (z : ZMod M) = 0) (hlo : -2 * (M : Int) < z) (hhi : z < 2 * (M : Int)) : z = 0 := by
  rcases heven with ⟨t, rfl⟩
  have hdvd : (M : Int) ∣ 2 * t := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * t) M).mp hz
  rcases hdvd with ⟨k, hk⟩
  have hM : (M : Int) = 2053 := rfl
  rw [hM] at hk hlo hhi
  -- Since `2 * t = 2053 * k`, `k` must be even (`k = 2 * q`), so `|2053 * k| < 2 * 2053` forces `k = 0`.
  have hkeven : k % 2 = 0 := by omega
  have hkl : -2 < k := by nlinarith
  have hku : k < 2 := by nlinarith
  have hk0 : k = 0 := by omega
  nlinarith

/-- General integer-lift exclusion: `hitPred d (uZ : ZMod M) B (yZ : ZMod M) A` implies
    `((2^d * uZ + 2*(A - B) - yZ : Int) : ZMod M) = 0`. -/
private theorem hitPred_int_lift {d : Nat} {uZ yZ : Int} {B : Nat} {A : Fin (2 ^ d)}
    (h : hitPred d (uZ : ZMod M) B (yZ : ZMod M) A) :
    (((2 : Int) ^ d * uZ + 2 * ((A.val : Int) - (B : Int)) - yZ : Int) : ZMod M) = 0 := by
  unfold hitPred at h
  have hsub : (2 : ZMod M) ^ d * (uZ : ZMod M) +
      (2 : ZMod M) * ((A.val : ZMod M) - (B : ZMod M)) - (yZ : ZMod M) = 0 := sub_eq_zero.mpr h
  push_cast
  exact hsub

/-- **Gate A Theorem 1 (`u₀ ∈ {+2, -2}`):**
    Exact deterministic zero-cooldown for `d ≤ 9` (ages `1..10`): ZERO solutions to
    `u ∈ {-1, 0, +1} mod 2053` for EVERY target bitstring `B < 2^d` and EVERY `A < 2^d`. -/
theorem zero_cooldown_pm2 (d : Nat) (hd : d ≤ 9) (uZ : Int) (hu : uZ = 2 ∨ uZ = -2)
    (B : Nat) (hB : B < 2 ^ d) (yZ : Int) (hy : yZ = -1 ∨ yZ = 0 ∨ yZ = 1) :
    hitCount d (uZ : ZMod M) B (yZ : ZMod M) = 0 := by
  unfold hitCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hhit
  have hzero := hitPred_int_lift hhit
  have hpow : (2 : Int) ^ d ≤ 512 := by
    have : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hd
    exact_mod_cast this
  have hA : (0 : Int) ≤ A.val ∧ (A.val : Int) < (2 : Int) ^ d := by
    refine ⟨Int.natCast_nonneg _, ?_⟩
    exact_mod_cast A.isLt
  have hBi : (0 : Int) ≤ B ∧ (B : Int) < (2 : Int) ^ d := by
    refine ⟨Int.natCast_nonneg _, ?_⟩
    exact_mod_cast hB
  set U : Int := (2 : Int) ^ d * uZ + 2 * ((A.val : Int) - (B : Int))
  have hU_abs : (2 ≤ U ∧ U ≤ 2046) ∨ (-2046 ≤ U ∧ U ≤ -2) := by
    rcases hu with rfl | rfl
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hM : (M : Int) = 2053 := rfl
  have hlo : -(M : Int) < U - yZ := by
    rcases hU_abs with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega
  have hhi : U - yZ < (M : Int) := by
    rcases hU_abs with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega
  have heq0 := int_eq_zero_of_zmod_eq_zero hzero hlo hhi
  rcases hU_abs with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega

/-- **Gate A Theorem 2 (`u₀ ∈ {+2, -2}`, first wraparound at `d = 10`, age `11`):**
    - `hitCount 10 (±2) B 0 = 0` (even parity still blocks direct `u = 0`!)
    - `hitCount 10 (±2) B (±1) ≤ 1` (`≤ 1/1024`) for EVERY target `B < 2^10`. -/
theorem wrap_d10_pm2 (uZ : Int) (hu : uZ = 2 ∨ uZ = -2) (B : Nat) (hB : B < 2 ^ 10) :
    hitCount 10 (uZ : ZMod M) B 0 = 0 ∧
    hitCount 10 (uZ : ZMod M) B 1 ≤ 1 ∧
    hitCount 10 (uZ : ZMod M) B (-1) ≤ 1 := by
  refine ⟨?_, hitCount_le_one_of_le_ten 10 le_rfl _ B 1,
          hitCount_le_one_of_le_ten 10 le_rfl _ B (-1)⟩
  unfold hitCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hhit
  have hzero := hitPred_int_lift (yZ := 0) (by simpa using hhit)
  have hA : (0 : Int) ≤ A.val ∧ (A.val : Int) < 1024 := ⟨Int.natCast_nonneg _, by exact_mod_cast A.isLt⟩
  have hBi : (0 : Int) ≤ B ∧ (B : Int) < 1024 := ⟨Int.natCast_nonneg _, by exact_mod_cast hB⟩
  set U : Int := (2 : Int) ^ 10 * uZ + 2 * ((A.val : Int) - (B : Int)) - 0
  have hev : ∃ t : Int, U = 2 * t := by
    refine ⟨(2 : Int) ^ 9 * uZ + ((A.val : Int) - (B : Int)), ?_⟩
    simp only [U]; ring
  have hM : (M : Int) = 2053 := rfl
  have hbounds : (2 ≤ U ∧ U ≤ 4094) ∨ (-4094 ≤ U ∧ U ≤ -2) := by
    rcases hu with rfl | rfl
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have heq0 := even_int_eq_zero_of_zmod_eq_zero hev hzero
    (by rcases hbounds with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (by rcases hbounds with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  rcases hbounds with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Exact attainability witness at `d = 10` (`u₀ = 2`): `B = 0, A = 2` hits `u = -1` (`2052`)
    and `B = 0, A = 3` hits `u = +1` (`2054`). -/
theorem wrap_d10_pm2_sharp :
    hitPred 10 2 0 (-1) ⟨2, by decide⟩ ∧ hitPred 10 2 0 1 ⟨3, by decide⟩ := by
  constructor <;> decide

/-- **Gate A Theorem 3 (`u₀ ∈ {+4, -4}`, shared-chain reveal departure):**
    Exact deterministic zero-cooldown for `d ≤ 8` (departure ages `1..9`): ZERO solutions
    to `u ∈ {-1, 0, +1} mod 2053` for EVERY target `B < 2^d`. -/
theorem zero_cooldown_pm4 (d : Nat) (hd : d ≤ 8) (uZ : Int) (hu : uZ = 4 ∨ uZ = -4)
    (B : Nat) (hB : B < 2 ^ d) (yZ : Int) (hy : yZ = -1 ∨ yZ = 0 ∨ yZ = 1) :
    hitCount d (uZ : ZMod M) B (yZ : ZMod M) = 0 := by
  unfold hitCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hhit
  have hzero := hitPred_int_lift hhit
  have hpow : (2 : Int) ^ d ≤ 256 := by
    have : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hd
    exact_mod_cast this
  have hpos : (1 : Int) ≤ (2 : Int) ^ d := by
    have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    exact_mod_cast this
  have hA : (0 : Int) ≤ A.val ∧ (A.val : Int) < (2 : Int) ^ d := ⟨Int.natCast_nonneg _, by exact_mod_cast A.isLt⟩
  have hBi : (0 : Int) ≤ B ∧ (B : Int) < (2 : Int) ^ d := ⟨Int.natCast_nonneg _, by exact_mod_cast hB⟩
  set U : Int := (2 : Int) ^ d * uZ + 2 * ((A.val : Int) - (B : Int))
  have hU_abs : (4 ≤ U ∧ U ≤ 1534) ∨ (-1534 ≤ U ∧ U ≤ -4) := by
    rcases hu with rfl | rfl
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hM : (M : Int) = 2053 := rfl
  have hlo : -(M : Int) < U - yZ := by
    rcases hU_abs with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega
  have hhi : U - yZ < (M : Int) := by
    rcases hU_abs with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega
  have heq0 := int_eq_zero_of_zmod_eq_zero hzero hlo hhi
  rcases hU_abs with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega

/-- **Gate A Theorem 4 (`u₀ ∈ {+4, -4}`, first wraparound at `d = 9`, departure age `10`):**
    - `hitCount 9 (±4) B 0 = 0` (even parity still blocks `u = 0`!)
    - `hitCount 9 (±4) B (±1) ≤ 1` (`≤ 1/512`) for EVERY target `B < 2^9`. -/
theorem wrap_d9_pm4 (uZ : Int) (hu : uZ = 4 ∨ uZ = -4) (B : Nat) (hB : B < 2 ^ 9) :
    hitCount 9 (uZ : ZMod M) B 0 = 0 ∧
    hitCount 9 (uZ : ZMod M) B 1 ≤ 1 ∧
    hitCount 9 (uZ : ZMod M) B (-1) ≤ 1 := by
  refine ⟨?_, hitCount_le_one_of_le_ten 9 (by decide) _ B 1,
          hitCount_le_one_of_le_ten 9 (by decide) _ B (-1)⟩
  unfold hitCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hhit
  have hzero := hitPred_int_lift (yZ := 0) (by simpa using hhit)
  have hA : (0 : Int) ≤ A.val ∧ (A.val : Int) < 512 := ⟨Int.natCast_nonneg _, by exact_mod_cast A.isLt⟩
  have hBi : (0 : Int) ≤ B ∧ (B : Int) < 512 := ⟨Int.natCast_nonneg _, by exact_mod_cast hB⟩
  set U : Int := (2 : Int) ^ 9 * uZ + 2 * ((A.val : Int) - (B : Int)) - 0
  have hev : ∃ t : Int, U = 2 * t := by
    refine ⟨(2 : Int) ^ 8 * uZ + ((A.val : Int) - (B : Int)), ?_⟩
    simp only [U]; ring
  have hM : (M : Int) = 2053 := rfl
  have hbounds : (1026 ≤ U ∧ U ≤ 3070) ∨ (-3070 ≤ U ∧ U ≤ -1026) := by
    rcases hu with rfl | rfl
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have heq0 := even_int_eq_zero_of_zmod_eq_zero hev hzero
    (by rcases hbounds with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (by rcases hbounds with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  rcases hbounds with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Exact attainability witness at `d = 9` (`u₀ = 4`): `B = 0, A = 2` hits `u = -1` (`2052`)
    and `B = 0, A = 3` hits `u = +1` (`2054`). -/
theorem wrap_d9_pm4_sharp :
    hitPred 9 4 0 (-1) ⟨2, by decide⟩ ∧ hitPred 9 4 0 1 ⟨3, by decide⟩ := by
  constructor <;> decide

/-! ### Explicit Counterexample: Naive `X₀ = 1` (`s = 0`) Seam Diamond -/

/-- Under naive `X₀ = 1` (`s = 0`), Layer 9 (`step = 1`) and Layer 10 (`step = 1`) repeat the
    same offset `1`: exiting at Layer 9 (`bh₉ ≠ br₉`) leaves `Δ₁₀ = ±1`, so `1` of the `4`
    pairs `(bh₁₀, br₁₀)` (probability `1/4`, or `1/2` given `br₁₀ = bh₉`) immediately rejoins
    at Layer 11 (`Δ₁₁ = 0`). -/
theorem naive_seam_diamond :
    let delta11 (bh9 br9 bh10 br10 : Fin 2) : ZMod M :=
      ((bh9.val : ZMod M) - (br9.val : ZMod M)) + ((bh10.val : ZMod M) - (br10.val : ZMod M))
    delta11 1 0 0 1 = 0 ∧
    delta11 0 1 1 0 = 0 ∧
    (Finset.univ.filter (fun p : Fin 2 × Fin 2 => delta11 1 0 p.1 p.2 = 0)).card = 1 := by
  decide

/-! ### Unconditional Route Probabilities vs Survival-Conditioned Hazards -/

/-- Finite uniform probability on finite type `α`: exact rational ratio `|S| / |α|`. -/
def uProb {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] : ℚ :=
  ((Finset.univ.filter P).card : ℚ) / (Fintype.card α : ℚ)

/-- **Conditional Hazard Bridge Theorem:**
    On ANY finite uniform sample space `α`, for ANY target event `H` and ANY list of prior
    bad events `E : Fin k → α → Prop`, if `uProb H ≤ p` and `∀ j, uProb (E j) ≤ q j` with
    `1 - ∑ j, q j > 0`, then:
    1. Survival probability `S = uProb (∀ j, ¬ E j) ≥ 1 - ∑ j, q j > 0`, and
    2. Survival-conditioned hazard `uProb (H ∧ ∀ j, ¬ E j) / uProb (∀ j, ¬ E j) ≤ p / (1 - ∑ j, q j)`.
    This formally separates unconditional route probabilities `p` from survival-conditioned
    hazards without using empirical mean hazards or independence assumptions. -/
theorem cond_hazard_bound {α : Type} [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α)
    (H : α → Prop) [DecidablePred H]
    {k : Nat} (E : Fin k → α → Prop) [∀ j, DecidablePred (E j)]
    (p : ℚ) (q : Fin k → ℚ)
    (hH : uProb H ≤ p)
    (hE : ∀ j, uProb (E j) ≤ q j)
    (hSpos : 0 < 1 - ∑ j : Fin k, q j) :
    let Surv : α → Prop := fun x => ∀ j : Fin k, ¬ E j x
    (1 - ∑ j : Fin k, q j ≤ uProb Surv) ∧
    (uProb (fun x => H x ∧ Surv x) / uProb Surv ≤ p / (1 - ∑ j : Fin k, q j)) := by
  intro Surv
  have hNpos : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast hα
  -- 1. Union bound on `¬ Surv`:
  have hsub : (Finset.univ.filter (fun x => ¬ Surv x)) ⊆
      Finset.univ.biUnion (fun j : Fin k => Finset.univ.filter (E j)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Surv, not_forall, not_not] at hx
    rcases hx with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj⟩⟩
  have hcard_union : ((Finset.univ.filter (fun x => ¬ Surv x)).card : ℚ) ≤
      ∑ j : Fin k, ((Finset.univ.filter (E j)).card : ℚ) := by
    have hnat : (Finset.univ.filter (fun x => ¬ Surv x)).card ≤
        ∑ j : Fin k, (Finset.univ.filter (E j)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hq : ((Finset.univ.filter (fun x => ¬ Surv x)).card : ℚ) ≤
        ((∑ j : Fin k, (Finset.univ.filter (E j)).card : Nat) : ℚ) := by exact_mod_cast hnat
    simpa [Nat.cast_sum] using hq
  have hcomp_nat : (Finset.univ.filter Surv).card +
      (Finset.univ.filter (fun x => ¬ Surv x)).card = Fintype.card α := by
    have hdisj : Disjoint (Finset.univ.filter Surv) (Finset.univ.filter (fun x => ¬ Surv x)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : Finset.univ.filter Surv ∪ Finset.univ.filter (fun x => ¬ Surv x) = Finset.univ := by
      ext x; simp [em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hcomp : ((Finset.univ.filter Surv).card : ℚ) +
      ((Finset.univ.filter (fun x => ¬ Surv x)).card : ℚ) = (Fintype.card α : ℚ) := by
    exact_mod_cast hcomp_nat
  have hSurv_lb : 1 - ∑ j : Fin k, q j ≤ uProb Surv := by
    unfold uProb at hE ⊢
    have hsum_div : ∑ j : Fin k, ((Finset.univ.filter (E j)).card : ℚ) / (Fintype.card α : ℚ) ≤
        ∑ j : Fin k, q j := Finset.sum_le_sum (fun j _ => hE j)
    rw [← Finset.sum_div] at hsum_div
    have hnot_le : ((Finset.univ.filter (fun x => ¬ Surv x)).card : ℚ) / (Fintype.card α : ℚ) ≤
        ∑ j : Fin k, q j := (div_le_div_of_nonneg_right hcard_union hNpos.le).trans hsum_div
    have hsum1 : ((Finset.univ.filter Surv).card : ℚ) / (Fintype.card α : ℚ) +
        ((Finset.univ.filter (fun x => ¬ Surv x)).card : ℚ) / (Fintype.card α : ℚ) = 1 := by
      rw [← add_div, hcomp, div_self hNpos.ne']
    linarith
  -- 2. Numerator monotonicity `uProb (H ∧ Surv) ≤ uProb H ≤ p`:
  have hNum_le : uProb (fun x => H x ∧ Surv x) ≤ p := by
    have hle : uProb (fun x => H x ∧ Surv x) ≤ uProb H := by
      unfold uProb
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      have hsubH : Finset.univ.filter (fun x => H x ∧ Surv x) ⊆ Finset.univ.filter H := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1
      exact_mod_cast Finset.card_le_card hsubH
    exact hle.trans hH
  have hNum_nn : 0 ≤ uProb (fun x => H x ∧ Surv x) := by
    unfold uProb
    exact div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hp_nn : 0 ≤ p := hNum_nn.trans hNum_le
  have hSurv_pos : 0 < uProb Surv := hSpos.trans_le hSurv_lb
  refine ⟨hSurv_lb, ?_⟩
  calc uProb (fun x => H x ∧ Surv x) / uProb Surv
      ≤ p / uProb Surv := div_le_div_of_nonneg_right hNum_le hSurv_pos.le
    _ ≤ p / (1 - ∑ j : Fin k, q j) := div_le_div_of_nonneg_left hp_nn hSpos hSurv_lb

/-- Unconditional single-target (`p_join` or `p_sib`) probability schedule `pUncond`. -/
def pUncondPm2 (d : Nat) : ℚ :=
  if d ≤ 9 then 0 else if d = 10 then 1 / 1024 else 1 / 2048

def pUncondPm4 (d : Nat) : ℚ :=
  if d ≤ 8 then 0 else if d = 9 then 1 / 512 else if d = 10 then 1 / 1024 else 1 / 2048

/-- Union-bound survival lower bound `1 - ∑_{j < d} 2 * pUncond(j)`. -/
def survLbPm2 (d : Nat) : ℚ :=
  1 - ((List.range d).map (fun j => 2 * pUncondPm2 j)).sum

def survLbPm4 (d : Nat) : ℚ :=
  1 - ((List.range d).map (fun j => 2 * pUncondPm4 j)).sum

/-- Exact survival-conditioned hazard schedule `hSound(d) = pUncond(d) / survLb(d)`. -/
def hSoundPm2 (d : Nat) : ℚ := pUncondPm2 d / survLbPm2 d
def hSoundPm4 (d : Nat) : ℚ := pUncondPm4 d / survLbPm4 d

/-- **Gate A Theorem 5 (Certified Conditional Hazards across ALL 39 Ring Layers `d ≤ 38`):**
    1. `u₀ = ±2`: `hSoundPm2(0..9) = 0`, `hSoundPm2(10) = 1/1024` (ZERO conditioning inflation!),
       and `∀ d ∈ [11, 38], 0 < survLbPm2 d ∧ hSoundPm2 d ≤ 1/1990` (`1.02915 × (1/2048)`).
    2. `u₀ = ±4`: `hSoundPm4(0..8) = 0`, `hSoundPm4(9) = 1/512` (ZERO inflation!),
       `hSoundPm4(10) = 1/1020`, and `∀ d ∈ [11, 38], 0 < survLbPm4 d ∧ hSoundPm4 d ≤ 1/1982`
       (`1.03330 × (1/2048)`). -/
theorem certified_ring_hazards :
    (∀ d < 10, survLbPm2 d = 1 ∧ hSoundPm2 d = 0) ∧
    (survLbPm2 10 = 1 ∧ hSoundPm2 10 = 1 / 1024) ∧
    (∀ d < 39, 11 ≤ d → 0 < survLbPm2 d ∧ hSoundPm2 d ≤ 1 / 1990) ∧
    (∀ d < 9, survLbPm4 d = 1 ∧ hSoundPm4 d = 0) ∧
    (survLbPm4 9 = 1 ∧ hSoundPm4 9 = 1 / 512) ∧
    (survLbPm4 10 = 255 / 256 ∧ hSoundPm4 10 = 1 / 1020) ∧
    (∀ d < 39, 11 ≤ d → 0 < survLbPm4 d ∧ hSoundPm4 d ≤ 1 / 1982) := by
  decide +kernel

/-! ### Axiom Audit -/
#print axioms M_prime
#print axioms X_halving
#print axioms direct_interaction_iff
#print axioms rejoin_only_via_pJoin
#print axioms exit_and_hit_destinations
#print axioms iterU_closed
#print axioms zero_cooldown_pm2
#print axioms wrap_d10_pm2
#print axioms wrap_d10_pm2_sharp
#print axioms zero_cooldown_pm4
#print axioms wrap_d9_pm4
#print axioms wrap_d9_pm4_sharp
#print axioms tail_bound_all_d
#print axioms naive_seam_diamond
#print axioms cond_hazard_bound
#print axioms certified_ring_hazards

end ShrincsFrameup03.GateA
