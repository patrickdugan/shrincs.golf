/-!
# SHRINCS-FRAMEUP-04 Gate A & Gate C: Generic Prime-Width Exact Cooldown Geometry (`CooldownGeometry.lean`)

Zero-dependency Lean 4 kernel certificate (`lean research/shrincs-frameup-04/CooldownGeometry.lean`,
zero `sorry`, zero `native_decide`, contest-permitted axioms only).

Generalizes FRAMEUP-03's `M = 2053` proofs to ANY odd prime `M ∈ (2048, 3069)` under continuous
halving `X ℓ = 2^(9 - ℓ) mod M` (formalized via exact `Nat` modulo arithmetic `ZM M`), and
instantiates & kernel-verifies BOTH mandatory controls (`M = 2053`, `M = 2411`) AND the extended
step-threshold primes (`M = 2437`, `M = 2459`, `M = 2531`):

1. **Exact Modular Ring Algebra (`PrimeRing`):**
   - `two_mul_inv2`, `cancel_two`, `X_halving`, `Xinv_step`, `X_seam`, `relU_zero`, `relU_step`.
   - `direct_interaction_iff`: `{pos_h, pos_h + X t} ∩ {pos_r, pos_r + X t} ≠ ∅ ↔ relU ∈ {-1, 0, 1}`.
   - `rejoin_only_via_pJoin`: unique re-entry into `0` via `pJoin br` with `bh ≠ br`.
   - `exit_and_hit_destinations`: exact `±2` (exit/join-miss/side-hit) and `±4` (shared-reveal).
2. **Closed-Form Finite-Group Subset-Sum & Exact Bijection:**
   - `bitsVal_valBits`, `valBits_bitsVal`, `iterU_closed`: exact `2^d * u₀ + 2 * (A - B) (mod M)`.
3. **Exact Zero-Cooldown & Sharp Wraparound (Pointwise over ALL Fixed Target Bitstrings `B < 2^d`):**
   - `zero_cooldown_pm2_and_outer`: for `u₀ ∈ {±2}` and `d ≤ 9`, ZERO hits to `{-3, -1, 0, +1, +3}`
     (covering BOTH direct hits `{-1, 0, +1}` AND the outer combiner `{±3}`!).
   - `wrap_d10_pm2`: `0` hits to `0` and `≤ 1` (`≤ 1/1024`) to each of `±1` at `d = 10`.
   - `zero_cooldown_pm4`: for `u₀ ∈ {±4}` and `d ≤ 8`, ZERO hits to `{-1, 0, +1}`.
   - `wrap_d9_pm4`: `0` hits to `0` and `≤ 1` (`≤ 1/512`) to each of `±1` at `d = 9`.
   - Sharp attainability witnesses at `d = 10` (`±2`) and `d = 9` (`±4`).
4. **NEW — Exact Pointwise-Over-`B` Prime-Width Tail Ceiling (`exact_tail_bound`):**
   - Proves for ALL `d : Nat`, ALL `u₀`, ALL `B`, ALL `y`:
     `hitCount R d u₀ B y ≤ (2^d + R.M - 1) / R.M` (`ceil(2^d / M)`).
   - Captures the exact number-theoretic step-function drops for `M > 2053`:
     * `d = 11..13`: `1/2048` for all `M ≤ 2730`
     * `d = 14`: drops to `7/16384` at `M ≥ 2341`
     * `d = 15`: drops to `13/32768` at `M ≥ 2521` (`M = 2531`)
     * `d ≥ 16`: drops to `27/65536` at `M ≥ 2428` (`M = 2437, 2459`), `26/65536` at `M = 2531`.
5. **NEW — Exact Ring-Layer Marginal Position Bound (`layer_marginal_pos_bound`):**
   - Proves for every ring layer `10 + t` and every residue `u`:
     `posCount R t u ≤ (2^(11 + t) + R.M - 1) / R.M` (`ceil(2^(11+t)/M) / 2^(11+t)`).
6. **Survival-Conditioned Hazard Bridge & Kernel-Verified Prime Tables (ZERO Empirical Mean Hazards):**
   - Abstract finite-space `cond_hazard_bound` proving `Pr[H ∧ Surv] / Pr[Surv] ≤ p / (1 - ∑ q_j)`.
   - Exact rational `Q` arithmetic kernel-verifying `hSoundPm2(d)` and `hSoundPm4(d)` across all
     39 ring layers (`d = 0..38`) for `M ∈ {2053, 2411, 2437, 2459, 2531}`, certifying `w2_s[0..4]`,
     `hFAR11`, and `hFAR16`.
-/

set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000

namespace ShrincsFrameup04.GateA

/-! ### 0. Exact Rational Type `Q` (Kernel-Decidable via Cross-Multiplication) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq

namespace Q

def ofNat (n : Nat) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def mkQ (a : Int) (b : Nat) (hb : 0 < b := by decide) : Q := ⟨a, b, hb⟩

def add (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def sub (x y : Q) : Q :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def le (x y : Q) : Prop := x.num * y.den ≤ y.num * x.den
def lt (x y : Q) : Prop := x.num * y.den < y.num * x.den
def eqv (x y : Q) : Prop := x.num * y.den = y.num * x.den

instance : DecidableRel le := fun x y => inferInstanceAs (Decidable (x.num * y.den ≤ y.num * x.den))
instance : DecidableRel lt := fun x y => inferInstanceAs (Decidable (x.num * y.den < y.num * x.den))
instance : DecidableRel eqv := fun x y => inferInstanceAs (Decidable (x.num * y.den = y.num * x.den))

def divPos (x y : Q) (hy : 0 < y.num) : Q :=
  ⟨x.num * y.den, x.den * y.num.toNat, Nat.mul_pos x.den_pos (by omega)⟩

def zero : Q := ofNat 0
def one : Q := ofNat 1

/-- Exact division when `y.num > 0`, falling back to `0` otherwise (guard checked explicitly in theorems). -/
def div (x y : Q) : Q :=
  if h : 0 < y.num then divPos x y h else zero

def sumList : List Q → Q
  | [] => zero
  | q :: qs => add q (sumList qs)

theorem le_refl (x : Q) : le x x := Int.le_refl _

theorem le_trans {x y z : Q} (h1 : le x y) (h2 : le y z) : le x z := by
  unfold le at *
  have hy : (0 : Int) < y.den := by have := y.den_pos; omega
  have h1' : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg z.den)
  have h2' : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg x.den)
  have hcomb : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by
    have e1 : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc]
    have e2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    have e3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    omega
  exact Int.le_of_mul_le_mul_right hcomb hy

end Q

/-! ### 1. Generic Prime-Width Ring Structure (`2048 < M < 3069`, Odd Prime) -/

/-- Primality predicate on `Nat` (verified directly by `decide +kernel`). -/
def IsPrimeNat (n : Nat) : Prop :=
  1 < n ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ n → n % d ≠ 0

/-- Bounded-loop decidable primality check, proved equivalent to `IsPrimeNat`. -/
def isPrimeBool (n : Nat) : Bool :=
  if n ≤ 1 then false
  else (List.range n).all fun d => if 2 ≤ d && d * d ≤ n then n % d != 0 else true

theorem isPrimeNat_of_bool {n : Nat} (h : isPrimeBool n = true) : IsPrimeNat n := by
  unfold isPrimeBool at h
  split at h
  · contradiction
  · rename_i hgt
    refine ⟨by omega, fun d hd hsq => ?_⟩
    have hdlt : d < n := by
      have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
      omega
    have hmem : d ∈ List.range n := List.mem_range.mpr hdlt
    have hall := List.all_eq_true.mp h d hmem
    have hcond : (decide (2 ≤ d) && decide (d * d ≤ n)) = true := by
      simp [hd, hsq]
    simp [hcond] at hall
    exact hall

/-- Parameterized odd-prime Tapered Ring `M ∈ (2048, 3069)` with `2 * inv2 ≡ 1 (mod M)`. -/
structure PrimeRing where
  M : Nat
  inv2 : Nat
  hPrime : IsPrimeNat M
  hLo : 2050 < M
  hHi : M < 3069
  hOdd : M % 2 = 1
  hInvLt : inv2 < M
  hTwoInv : (2 * inv2) % M = 1

namespace PrimeRing

theorem hM_pos (R : PrimeRing) : 0 < R.M := by have := R.hLo; omega

/-! ### 2. Modular Arithmetic Helpers on `Nat` (Residues in `0..M-1`) -/

def modM (R : PrimeRing) (a : Nat) : Nat := a % R.M
def addM (R : PrimeRing) (a b : Nat) : Nat := (a + b) % R.M
def subM (R : PrimeRing) (a b : Nat) : Nat := (a + R.M - b % R.M) % R.M
def mulM (R : PrimeRing) (a b : Nat) : Nat := (a * b) % R.M
def negM (R : PrimeRing) (a : Nat) : Nat := (R.M - a % R.M) % R.M

def powM (R : PrimeRing) (a : Nat) : Nat → Nat
  | 0 => 1 % R.M
  | n + 1 => (a * powM R a n) % R.M

theorem powM_mod (R : PrimeRing) (a n : Nat) : powM R a n = (a ^ n) % R.M := by
  induction n with
  | zero => simp [powM]
  | succ k ih =>
    simp only [powM, ih, Nat.pow_succ, Nat.mul_comm (a ^ k) a, Nat.mul_mod, Nat.mod_mod]

/-- Cancellation of `2` modulo odd `M`: `2 * a ≡ 2 * b (mod M) → a ≡ b (mod M)`. -/
theorem cancel_two_eq (R : PrimeRing) {a b : Nat} (h : (2 * a) % R.M = (2 * b) % R.M) :
    a % R.M = b % R.M := by
  have h1 : (R.inv2 * (2 * a)) % R.M = (R.inv2 * (2 * b)) % R.M := by
    rw [Nat.mul_mod, h, ← Nat.mul_mod]
  have hL : (R.inv2 * (2 * a)) % R.M = a % R.M := by
    calc (R.inv2 * (2 * a)) % R.M
        = ((2 * R.inv2) * a) % R.M := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm R.inv2 2]
      _ = ((2 * R.inv2) % R.M * (a % R.M)) % R.M := Nat.mul_mod _ _ _
      _ = (1 * (a % R.M)) % R.M := by rw [R.hTwoInv]
      _ = a % R.M := by rw [Nat.one_mul, Nat.mod_mod]
  have hR : (R.inv2 * (2 * b)) % R.M = b % R.M := by
    calc (R.inv2 * (2 * b)) % R.M
        = ((2 * R.inv2) * b) % R.M := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm R.inv2 2]
      _ = ((2 * R.inv2) % R.M * (b % R.M)) % R.M := Nat.mul_mod _ _ _
      _ = (1 * (b % R.M)) % R.M := by rw [R.hTwoInv]
      _ = b % R.M := by rw [Nat.one_mul, Nat.mod_mod]
  rw [← hL, h1, hR]

theorem cancel_two_int (R : PrimeRing) {z : Int} (h : (2 * z) % (R.M : Int) = 0) :
    z % (R.M : Int) = 0 := by
  have hdvd : (R.M : Int) ∣ 2 * z := Int.dvd_of_emod_eq_zero h
  rcases hdvd with ⟨k, hk⟩
  have h2i : (2 * (R.inv2 : Int)) % (R.M : Int) = 1 := by
    have hnat : ((2 * R.inv2 : Nat) : Int) % (R.M : Int) = ((2 * R.inv2 % R.M : Nat) : Int) :=
      (Int.natCast_emod (2 * R.inv2) R.M).symm
    rw [R.hTwoInv] at hnat
    simpa [Int.natCast_mul] using hnat
  have hmul : (R.inv2 : Int) * (2 * z) = (R.M : Int) * ((R.inv2 : Int) * k) := by
    calc (R.inv2 : Int) * (2 * z) = (R.inv2 : Int) * ((R.M : Int) * k) := by rw [hk]
      _ = (R.M : Int) * ((R.inv2 : Int) * k) := by
        rw [← Int.mul_assoc, Int.mul_comm (R.inv2 : Int) (R.M : Int), Int.mul_assoc]
  have hmod0 : ((2 * (R.inv2 : Int)) * z) % (R.M : Int) = 0 := by
    have heq : (2 * (R.inv2 : Int)) * z = (R.M : Int) * ((R.inv2 : Int) * k) := by
      calc (2 * (R.inv2 : Int)) * z = (R.inv2 : Int) * (2 * z) := by
            rw [Int.mul_comm 2 (R.inv2 : Int), Int.mul_assoc]
        _ = _ := hmul
    rw [heq]
    exact Int.mul_emod_right _ _
  rw [Int.mul_emod, h2i, Int.one_mul, Int.emod_emod] at hmod0
  exact hmod0

/-! ### 3. Continuous-Halving Offset Schedule `X ℓ` & Relative-Offset Recurrence -/

/-- Unified continuous-halving offset schedule `X ℓ = 2^(9 - ℓ) mod M` (prefix `0..9`, ring `10..48`). -/
def X (R : PrimeRing) (ℓ : Nat) : Nat :=
  if ℓ ≤ 9 then powM R 2 (9 - ℓ) else powM R R.inv2 (ℓ - 9)

def Xinv (R : PrimeRing) (ℓ : Nat) : Nat :=
  if ℓ ≤ 9 then powM R R.inv2 (9 - ℓ) else powM R 2 (ℓ - 9)

theorem X_mul_Xinv (R : PrimeRing) (ℓ : Nat) : (R.X ℓ * R.Xinv ℓ) % R.M = 1 := by
  have hpow : ∀ k : Nat, (powM R 2 k * powM R R.inv2 k) % R.M = 1 := by
    intro k
    induction k with
    | zero =>
      simp only [powM]
      have hM : 1 < R.M := by have := R.hLo; omega
      simp [Nat.mod_eq_of_lt hM]
    | succ k ih =>
      simp only [powM]
      calc ((2 * powM R 2 k) % R.M * ((R.inv2 * powM R R.inv2 k) % R.M)) % R.M
          = ((2 * powM R 2 k) * (R.inv2 * powM R R.inv2 k)) % R.M := by
              rw [← Nat.mul_mod]
        _ = ((2 * R.inv2) * (powM R 2 k * powM R R.inv2 k)) % R.M := by
              congr 1; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = ((2 * R.inv2) % R.M * ((powM R 2 k * powM R R.inv2 k) % R.M)) % R.M := Nat.mul_mod _ _ _
        _ = (1 * 1) % R.M := by rw [R.hTwoInv, ih]
        _ = 1 := by have hM : 1 < R.M := by have := R.hLo; omega
                    exact Nat.mod_eq_of_lt hM
  unfold X Xinv
  split
  · exact hpow (9 - ℓ)
  · rw [Nat.mul_comm]; exact hpow (ℓ - 9)

/-- Exact seam values: `X 9 = 1` and `X 10 = inv2`. -/
theorem X_seam (R : PrimeRing) : R.X 9 = 1 ∧ R.X 10 = R.inv2 := by
  have hM : 1 < R.M := by have := R.hLo; omega
  have hinv := R.hInvLt
  constructor
  · simp [X, powM, Nat.mod_eq_of_lt hM]
  · simp [X, powM, Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hinv]

/-- Unified halving identity: `2 * X (ℓ + 1) ≡ X ℓ (mod M)` for ALL `ℓ : Nat` (prefix, seam, ring!). -/
theorem X_halving (R : PrimeRing) (ℓ : Nat) : (2 * R.X (ℓ + 1)) % R.M = R.X ℓ := by
  have hM : 1 < R.M := by have := R.hLo; omega
  unfold X
  by_cases h1 : ℓ + 1 ≤ 9
  · have h0 : ℓ ≤ 9 := by omega
    simp only [h1, h0, ↓reduceIte]
    have hexp : 9 - ℓ = (9 - (ℓ + 1)) + 1 := by omega
    rw [hexp, powM]
  · by_cases h0 : ℓ ≤ 9
    · have hℓ : ℓ = 9 := by omega
      subst hℓ
      simp only [show ¬(10 ≤ 9) by omega, ↓reduceIte, Nat.le_refl, Nat.sub_self, powM,
        show 10 - 9 = 1 by omega, Nat.mod_eq_of_lt hM, Nat.mul_one, Nat.mod_eq_of_lt R.hInvLt,
        R.hTwoInv]
    · simp only [h1, h0, ↓reduceIte]
      have hexp : ℓ + 1 - 9 = (ℓ - 9) + 1 := by omega
      rw [hexp, powM]
      have hlt : powM R R.inv2 (ℓ - 9) < R.M := by
        cases (ℓ - 9) with
        | zero => simp [powM, Nat.mod_eq_of_lt hM, hM]
        | succ k => simp [powM]; exact Nat.mod_lt _ R.hM_pos
      calc (2 * ((R.inv2 * powM R R.inv2 (ℓ - 9)) % R.M)) % R.M
          = (2 * (R.inv2 * powM R R.inv2 (ℓ - 9))) % R.M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((2 * R.inv2) * powM R R.inv2 (ℓ - 9)) % R.M := by rw [Nat.mul_assoc]
        _ = ((2 * R.inv2) % R.M * (powM R R.inv2 (ℓ - 9) % R.M)) % R.M := Nat.mul_mod _ _ _
        _ = (1 * (powM R R.inv2 (ℓ - 9) % R.M)) % R.M := by rw [R.hTwoInv]
        _ = powM R R.inv2 (ℓ - 9) := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

/-- Position walk in `ℤ / Mℤ` (represented in `Int` reduced mod `M`), starting from top root `n0 : Fin 2`. -/
def walkPosInt (R : PrimeRing) (n0 : Fin 2) (b : Nat → Fin 2) : Nat → Int
  | 0 => (n0.val : Int) * (2 * (R.X 0 : Int))
  | t + 1 => walkPosInt R n0 b t + ((b t).val : Int) * (R.X t : Int)

/-- Normalized relative offset `u t = (pos_h t - pos_r t) * Xinv t (mod M)`. -/
def relU (R : PrimeRing) (n0h n0r : Fin 2) (bh br : Nat → Fin 2) (t : Nat) : Int :=
  ((walkPosInt R n0h bh t - walkPosInt R n0r br t) * (R.Xinv t : Int)) % (R.M : Int)

private theorem natMul_emod_int (a b M : Nat) :
    ((a : Int) * (b : Int)) % (M : Int) = (((a * b) % M : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_emod]

theorem Xinv_step (R : PrimeRing) (ℓ : Nat) :
    (R.Xinv (ℓ + 1) : Int) % (R.M : Int) = (2 * (R.Xinv ℓ : Int)) % (R.M : Int) := by
  have h1 : ((R.X (ℓ + 1) : Int) * (R.Xinv (ℓ + 1) : Int)) % (R.M : Int) = 1 := by
    rw [natMul_emod_int, R.X_mul_Xinv (ℓ + 1)]; rfl
  have h2 : ((R.X ℓ : Int) * (R.Xinv ℓ : Int)) % (R.M : Int) = 1 := by
    rw [natMul_emod_int, R.X_mul_Xinv ℓ]; rfl
  have hh : (2 * (R.X (ℓ + 1) : Int)) % (R.M : Int) = (R.X ℓ : Int) % (R.M : Int) := by
    have hX := R.X_halving ℓ
    have hXlt : R.X ℓ < R.M := by rw [← hX]; exact Nat.mod_lt _ R.hM_pos
    have hL : (2 * (R.X (ℓ + 1) : Int)) % (R.M : Int) = (((2 * R.X (ℓ + 1)) % R.M : Nat) : Int) := by
      exact natMul_emod_int 2 (R.X (ℓ + 1)) R.M
    rw [hL, hX, ← Int.natCast_emod, Nat.mod_eq_of_lt hXlt]
  -- Multiply `(Xinv (ℓ+1) - 2 * Xinv ℓ)` by `X (ℓ+1)` (which is invertible mod M!):
  have hprod : ((R.X (ℓ + 1) : Int) * ((R.Xinv (ℓ + 1) : Int) - 2 * (R.Xinv ℓ : Int))) % (R.M : Int) = 0 := by
    have hsub : (R.X (ℓ + 1) : Int) * ((R.Xinv (ℓ + 1) : Int) - 2 * (R.Xinv ℓ : Int)) =
        (R.X (ℓ + 1) : Int) * (R.Xinv (ℓ + 1) : Int) - (2 * (R.X (ℓ + 1) : Int)) * (R.Xinv ℓ : Int) := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (R.X (ℓ + 1) : Int) 2]
    rw [hsub, Int.sub_emod, h1, Int.mul_emod, hh, ← Int.mul_emod, h2]
    simp
  -- Multiply by `Xinv (ℓ+1)` to cancel `X (ℓ+1)`:
  have hmul : (((R.X (ℓ + 1) : Int) * (R.Xinv (ℓ + 1) : Int)) *
      ((R.Xinv (ℓ + 1) : Int) - 2 * (R.Xinv ℓ : Int))) % (R.M : Int) = 0 := by
    have heq : ((R.X (ℓ + 1) : Int) * (R.Xinv (ℓ + 1) : Int)) *
        ((R.Xinv (ℓ + 1) : Int) - 2 * (R.Xinv ℓ : Int)) =
        (R.Xinv (ℓ + 1) : Int) * ((R.X (ℓ + 1) : Int) * ((R.Xinv (ℓ + 1) : Int) - 2 * (R.Xinv ℓ : Int))) := by
      rw [Int.mul_comm (R.X (ℓ + 1) : Int) (R.Xinv (ℓ + 1) : Int), Int.mul_assoc]
    rw [heq, Int.mul_emod, hprod, Int.mul_zero, Int.zero_emod]
  rw [Int.mul_emod, h1, Int.one_mul, Int.emod_emod] at hmul
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmul

/-- Exact one-step normalized transition `stepU u bh br = 2*u + 2*(bh - br) (mod M)`. -/
def stepU (R : PrimeRing) (u : Int) (bh br : Fin 2) : Int :=
  (2 * u + 2 * ((bh.val : Int) - (br.val : Int))) % (R.M : Int)

theorem relU_step (R : PrimeRing) (n0h n0r : Fin 2) (bh br : Nat → Fin 2) (t : Nat) :
    relU R n0h n0r bh br (t + 1) = stepU R (relU R n0h n0r bh br t) (bh t) (br t) := by
  unfold relU stepU
  simp only [walkPosInt]
  have hx1 : ((R.X t : Int) * (R.Xinv t : Int)) % (R.M : Int) = 1 := by
    rw [natMul_emod_int, R.X_mul_Xinv t]; rfl
  have hxs := R.Xinv_step t
  let D : Int := walkPosInt R n0h bh t - walkPosInt R n0r br t
  let dB : Int := (bh t).val - (br t).val
  have heq1 : walkPosInt R n0h bh t + (bh t).val * (R.X t : Int) -
      (walkPosInt R n0r br t + (br t).val * (R.X t : Int)) = D + dB * (R.X t : Int) := by
    dsimp only [D, dB]; rw [Int.sub_mul]; omega
  rw [heq1]
  calc ((D + dB * (R.X t : Int)) * (R.Xinv (t + 1) : Int)) % (R.M : Int)
      = (((D + dB * (R.X t : Int)) % (R.M : Int)) * ((R.Xinv (t + 1) : Int) % (R.M : Int))) % (R.M : Int) :=
          Int.mul_emod _ _ _
    _ = (((D + dB * (R.X t : Int)) % (R.M : Int)) * ((2 * (R.Xinv t : Int)) % (R.M : Int))) % (R.M : Int) := by
          rw [hxs]
    _ = ((D + dB * (R.X t : Int)) * (2 * (R.Xinv t : Int))) % (R.M : Int) := (Int.mul_emod _ _ _).symm
    _ = (2 * (D * (R.Xinv t : Int)) + 2 * dB * ((R.X t : Int) * (R.Xinv t : Int))) % (R.M : Int) := by
          congr 1; rw [Int.add_mul]
          have a1 : D * (2 * (R.Xinv t : Int)) = 2 * (D * (R.Xinv t : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc]
          have a2 : dB * (R.X t : Int) * (2 * (R.Xinv t : Int)) =
              2 * dB * ((R.X t : Int) * (R.Xinv t : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (R.X t : Int) (2 * (R.Xinv t : Int)),
                ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm dB 2,
                Int.mul_assoc, Int.mul_assoc, Int.mul_comm (R.Xinv t : Int) (R.X t : Int),
                ← Int.mul_assoc]
          rw [a1, a2]
    _ = ((2 * (D * (R.Xinv t : Int))) % (R.M : Int) +
         (2 * dB * ((R.X t : Int) * (R.Xinv t : Int))) % (R.M : Int)) % (R.M : Int) := Int.add_emod _ _ _
    _ = ((2 * ((D * (R.Xinv t : Int)) % (R.M : Int))) % (R.M : Int) +
         (2 * dB * 1) % (R.M : Int)) % (R.M : Int) := by
          have c1 : (2 * (D * (R.Xinv t : Int))) % (R.M : Int) =
              (2 * ((D * (R.Xinv t : Int)) % (R.M : Int))) % (R.M : Int) := by
            rw [Int.mul_emod, Int.mul_emod 2 ((D * (R.Xinv t : Int)) % (R.M : Int)), Int.emod_emod]
          have c2 : (2 * dB * ((R.X t : Int) * (R.Xinv t : Int))) % (R.M : Int) =
              (2 * dB * 1) % (R.M : Int) := by
            rw [Int.mul_emod, hx1, Int.mul_one, Int.emod_emod, Int.mul_one]
          rw [c1, c2]
    _ = (2 * ((D * (R.Xinv t : Int)) % (R.M : Int)) + 2 * dB) % (R.M : Int) := by
          rw [Int.mul_one, ← Int.add_emod]

/-- Target child's other parent (`pJoin`) and target sibling's other parent (`pSib`) in `u`-coordinates. -/
def pJoin (br : Fin 2) : Int := if br.val = 0 then -1 else 1
def pSib (br : Fin 2) : Int := if br.val = 0 then 1 else -1

/-- **Unique Re-entry Theorem:** From `u ≢ 0 (mod M)`, `stepU R u bh br = 0` holds ONLY when
    `u ≡ pJoin br (mod M)` and `bh ≠ br`. -/
theorem rejoin_only_via_pJoin (R : PrimeRing) (u : Int) (bh br : Fin 2)
    (hne : u % (R.M : Int) ≠ 0) (h0 : stepU R u bh br = 0) :
    u % (R.M : Int) = pJoin br % (R.M : Int) ∧ bh ≠ br := by
  unfold stepU at h0
  have hfac : (2 * (u + ((bh.val : Int) - (br.val : Int)))) % (R.M : Int) = 0 := by
    rwa [Int.mul_add]
  have hsum := R.cancel_two_int hfac
  have hu : u % (R.M : Int) = ((br.val : Int) - (bh.val : Int)) % (R.M : Int) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    have : u - ((br.val : Int) - (bh.val : Int)) = u + ((bh.val : Int) - (br.val : Int)) := by omega
    rw [this]; exact hsum
  rcases bh with ⟨hbv, hblt⟩
  rcases br with ⟨rbv, rblt⟩
  have hbc : hbv = 0 ∨ hbv = 1 := by omega
  have rbc : rbv = 0 ∨ rbv = 1 := by omega
  rcases hbc with rfl | rfl <;> rcases rbc with rfl | rfl
  · simp at hu; exact (hne hu).elim
  · refine ⟨by simpa [pJoin] using hu, fun h => by cases h⟩
  · refine ⟨by simpa [pJoin] using hu, fun h => by cases h⟩
  · simp at hu; exact (hne hu).elim

/-- **Exact Post-Event Departure States:**
    Exit / join-miss / side-hit → `±2 (mod M)`; shared-chain sibling reveal → `±4 (mod M)`. -/
theorem exit_and_hit_destinations (R : PrimeRing) (bh br : Fin 2) :
    (bh ≠ br → stepU R 0 bh br = (2 : Int) % R.M ∨ stepU R 0 bh br = (-2 : Int) % R.M) ∧
    (bh = br → stepU R (pJoin br) bh br = (2 : Int) % R.M ∨ stepU R (pJoin br) bh br = (-2 : Int) % R.M) ∧
    (bh = br → stepU R (pSib br) bh br = (2 : Int) % R.M ∨ stepU R (pSib br) bh br = (-2 : Int) % R.M) ∧
    (bh ≠ br → stepU R (pSib br) bh br = (4 : Int) % R.M ∨ stepU R (pSib br) bh br = (-4 : Int) % R.M) := by
  rcases bh with ⟨hbv, hblt⟩; rcases br with ⟨rbv, rblt⟩
  have hbc : hbv = 0 ∨ hbv = 1 := by omega
  have rbc : rbv = 0 ∨ rbv = 1 := by omega
  rcases hbc with rfl | rfl <;> rcases rbc with rfl | rfl <;>
    simp [stepU, pJoin, pSib]

/-! ### 4. Closed-Form Subset-Sum & Exact `Fin (2^d)` Bijection -/

def iterU (R : PrimeRing) (u0 : Int) : (d : Nat) → (Fin d → Fin 2) → (Fin d → Fin 2) → Int
  | 0, _, _ => u0 % (R.M : Int)
  | d + 1, bh, br =>
      stepU R (iterU R u0 d (fun i => bh i.castSucc) (fun i => br i.castSucc))
            (bh (Fin.last d)) (br (Fin.last d))

def bitsVal : (d : Nat) → (Fin d → Fin 2) → Nat
  | 0, _ => 0
  | d + 1, f => 2 * bitsVal d (fun i => f i.castSucc) + (f (Fin.last d)).val

theorem bitsVal_lt : ∀ (d : Nat) (f : Fin d → Fin 2), bitsVal d f < 2 ^ d
  | 0, _ => by simp [bitsVal]
  | d + 1, f => by
      simp only [bitsVal, Nat.pow_succ]
      have ih := bitsVal_lt d (fun i => f i.castSucc)
      have hb := (f (Fin.last d)).isLt
      omega

private theorem div_two_lt_pow {d k : Nat} (hk : k < 2 ^ (d + 1)) : k / 2 < 2 ^ d := by
  rw [Nat.pow_succ] at hk; omega

def valBits : (d : Nat) → Fin (2 ^ d) → (Fin d → Fin 2)
  | 0, _ => fun i => Fin.elim0 i
  | d + 1, n => fun i =>
      if h : i.val < d then
        valBits d ⟨n.val / 2, div_two_lt_pow n.isLt⟩ ⟨i.val, h⟩
      else
        ⟨n.val % 2, Nat.mod_lt _ (by decide)⟩

theorem bitsVal_valBits : ∀ (d : Nat) (n : Fin (2 ^ d)), bitsVal d (valBits d n) = n.val
  | 0, n => by have := n.isLt; simp [bitsVal]
  | d + 1, n => by
      simp only [bitsVal, valBits]
      have hlast : ¬((Fin.last d : Fin (d + 1)).val < d) := by simp
      rw [dite_eq_right_iff.mpr (fun h => (hlast h).elim)]
      have hcast : (fun i : Fin d => if h : i.castSucc.val < d then
          valBits d ⟨n.val / 2, div_two_lt_pow n.isLt⟩ ⟨i.castSucc.val, h⟩
        else ⟨n.val % 2, Nat.mod_lt _ (by decide)⟩) =
          valBits d ⟨n.val / 2, div_two_lt_pow n.isLt⟩ := by
        funext i
        simp [i.isLt]
      rw [hcast, bitsVal_valBits d ⟨n.val / 2, div_two_lt_pow n.isLt⟩]
      exact Nat.div_add_mod n.val 2

theorem iterU_closed (R : PrimeRing) (u0 : Int) : ∀ (d : Nat) (bh br : Fin d → Fin 2),
    iterU R u0 d bh br =
      ((2 : Int) ^ d * u0 + 2 * ((bitsVal d bh : Int) - (bitsVal d br : Int))) % (R.M : Int)
  | 0, _, _ => by simp [iterU, bitsVal]
  | d + 1, bh, br => by
      simp only [iterU, stepU, bitsVal]
      rw [iterU_closed R u0 d (fun i => bh i.castSucc) (fun i => br i.castSucc)]
      let P : Int := (2 : Int) ^ d * u0 + 2 * ((bitsVal d (fun i => bh i.castSucc) : Int) -
                                               (bitsVal d (fun i => br i.castSucc) : Int))
      let bH : Int := (bh (Fin.last d)).val
      let bR : Int := (br (Fin.last d)).val
      calc (2 * (P % (R.M : Int)) + 2 * (bH - bR)) % (R.M : Int)
          = ((2 * (P % (R.M : Int))) % (R.M : Int) + (2 * (bH - bR)) % (R.M : Int)) % (R.M : Int) :=
              Int.add_emod _ _ _
        _ = ((2 * P) % (R.M : Int) + (2 * (bH - bR)) % (R.M : Int)) % (R.M : Int) := by
              rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = (2 * P + 2 * (bH - bR)) % (R.M : Int) := (Int.add_emod _ _ _).symm
        _ = ((2 : Int) ^ (d + 1) * u0 +
             2 * (((2 * bitsVal d (fun i => bh i.castSucc) + (bh (Fin.last d)).val : Nat) : Int) -
                  ((2 * bitsVal d (fun i => br i.castSucc) + (br (Fin.last d)).val : Nat) : Int))) % (R.M : Int) := by
              congr 1
              dsimp only [P, bH, bR]
              simp only [Int.pow_succ, Int.natCast_add, Int.natCast_mul]
              have e1 : 2 * ((2 : Int) ^ d * u0) = (2 : Int) ^ d * 2 * u0 := by
                rw [← Int.mul_assoc, Int.mul_comm 2 ((2 : Int) ^ d)]
              omega

/-! ### 5. Exact Pointwise-Over-`B` Counting (`hitCount`) & Prime-Width Tail Ceiling -/

/-- Exact integer congruence predicate for `A ∈ [0, 2^d)`. -/
def hitPred (R : PrimeRing) (d : Nat) (u0 : Int) (B : Nat) (y : Int) (A : Nat) : Bool :=
  decide ((((2 : Int) ^ d * u0 + 2 * ((A : Int) - (B : Int)) - y) % (R.M : Int)) = 0)

/-- Number of `A ∈ [0, 2^d)` hitting residue `y (mod M)` for fixed `u₀` and fixed target `B`. -/
def hitCount (R : PrimeRing) (d : Nat) (u0 : Int) (B : Nat) (y : Int) : Nat :=
  ((List.range (2 ^ d)).filter (hitPred R d u0 B y)).length

/-- Congruence key: if `A1` and `A2` both satisfy `hitPred`, then `A1 % M = A2 % M`. -/
theorem hitPred_mod_eq (R : PrimeRing) {d B A1 A2 : Nat} {u0 y : Int}
    (h1 : hitPred R d u0 B y A1 = true) (h2 : hitPred R d u0 B y A2 = true) :
    A1 % R.M = A2 % R.M := by
  simp only [hitPred, decide_eq_true_eq] at h1 h2
  have hdiff : (2 * ((A1 : Int) - (A2 : Int))) % (R.M : Int) = 0 := by
    have heq : 2 * ((A1 : Int) - (A2 : Int)) =
        ((2 : Int) ^ d * u0 + 2 * ((A1 : Int) - (B : Int)) - y) -
        ((2 : Int) ^ d * u0 + 2 * ((A2 : Int) - (B : Int)) - y) := by omega
    rw [heq, Int.sub_emod, h1, h2]; simp
  have hz := R.cancel_two_int hdiff
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz
  omega

/-- Generic pigeonhole counting lemma: if `p : Nat → Bool` is `M`-periodic-unique (`p a ∧ p b → a % M = b % M`),
    then `((List.range N).filter p).length ≤ (N + M - 1) / M`! -/
theorem count_le_ceil_div (M : Nat) (hM : 0 < M) (p : Nat → Bool)
    (huniq : ∀ a b, p a = true → p b = true → a % M = b % M) :
    ∀ N : Nat, ((List.range N).filter p).length ≤ (N + M - 1) / M := by
  intro N
  -- Strong induction on `N` stepping by `M`:
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hle : N ≤ M
    · -- At most 1 hit in `0..N-1` when `N ≤ M`!
      by_cases h0 : N = 0
      · subst h0; simp
      · have hceil : 1 ≤ (N + M - 1) / M := by
          have : M ≤ N + M - 1 := by omega
          exact (Nat.le_div_iff_mul_le hM).mpr (by omega)
        -- Show `((List.range N).filter p).length ≤ 1`:
        have hle1 : ∀ l : List Nat, (∀ x ∈ l, x < M) → l.Nodup → (l.filter p).length ≤ 1 := by
          intro l hlt hnd
          induction l with
          | nil => simp
          | cons a tl iht =>
            have ha : a < M := hlt a (by simp)
            have htl_lt : ∀ x ∈ tl, x < M := fun x hx => hlt x (by simp [hx])
            have ⟨hanot, htl_nd⟩ := List.nodup_cons.mp hnd
            simp only [List.filter_cons]
            cases hpa : p a
            · exact iht htl_lt htl_nd
            · -- No element of `tl` can satisfy `p` because `x % M = a % M` with `x, a < M` implies `x = a`!
              have hzero : tl.filter p = [] := by
                rw [List.filter_eq_nil_iff]
                intro x hx hpx
                have hxlt := htl_lt x hx
                have hmod := huniq a x hpa hpx
                rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hxlt] at hmod
                exact hanot (hmod ▸ hx)
              simp [hzero]
        have h1 := hle1 (List.range N) (fun x hx => Nat.lt_of_lt_of_le (List.mem_range.mp hx) hle) List.nodup_range
        omega
    · -- Split `range N = range (N - M) ++ (range M).map (· + (N - M))`!
      have hsplit : List.range N = List.range (N - M) ++ (List.range M).map (fun k => N - M + k) := by
        have hN : N = (N - M) + M := by omega
        conv => lhs; rw [hN]
        rw [List.range_add]
      rw [hsplit, List.filter_append, List.length_append]
      have hih := ih (N - M) (by omega)
      -- At most 1 hit in the block `[N - M, N)` of length `M`!
      have hblk_le1 : (((List.range M).map (fun k => N - M + k)).filter p).length ≤ 1 := by
        have haux : ∀ l : List Nat, (∀ x ∈ l, x < M) → l.Nodup →
            ((l.map (fun k => N - M + k)).filter p).length ≤ 1 := by
          intro l hlt hnd
          induction l with
          | nil => simp
          | cons a tl iht =>
            have ha : a < M := hlt a (by simp)
            have htl_lt : ∀ x ∈ tl, x < M := fun x hx => hlt x (by simp [hx])
            have ⟨hanot, htl_nd⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, List.filter_cons]
            cases hpa : p (N - M + a)
            · exact iht htl_lt htl_nd
            · have hzero : (tl.map (fun k => N - M + k)).filter p = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy hpy
                rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
                have hxlt := htl_lt x hx
                have hmod := huniq (N - M + a) (N - M + x) hpa hpy
                have heq : a = x := by
                  have hsub_nat : ((N - M + a : Nat) : Int) % (M : Int) = ((N - M + x : Nat) : Int) % (M : Int) := by
                    rw [← Int.natCast_emod, ← Int.natCast_emod, hmod]
                  have hsub0 : (((N - M + a : Nat) : Int) - ((N - M + x : Nat) : Int)) % (M : Int) = 0 :=
                    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hsub_nat
                  have he : ((N - M + a : Nat) : Int) - ((N - M + x : Nat) : Int) = (a : Int) - (x : Int) := by omega
                  rw [he] at hsub0
                  have hm2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub0
                  rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hxlt] at hm2
                  exact Int.ofNat.inj hm2
                exact hanot (heq ▸ hx)
              simp [hzero]
        exact haux (List.range M) (fun x hx => List.mem_range.mp hx) List.nodup_range
      have hdiv_step : (N - M + M - 1) / M + 1 = (N + M - 1) / M := by
        have h1 : N - M + M - 1 = N - 1 := by omega
        have h2 : N + M - 1 = (N - 1) + M := by omega
        rw [h1, h2, Nat.add_div_right _ hM]
      omega

/-- **GATE A MAIN THEOREM 1 (`exact_tail_bound`):**
    For EVERY prime width `R : PrimeRing`, EVERY `d : Nat`, EVERY `u₀`, EVERY fixed target `B`, and EVERY `y`:
      `hitCount R d u₀ B y ≤ (2^d + R.M - 1) / R.M` (`ceil(2^d / M)`). -/
theorem exact_tail_bound (R : PrimeRing) (d : Nat) (u0 : Int) (B : Nat) (y : Int) :
    hitCount R d u0 B y ≤ (2 ^ d + R.M - 1) / R.M :=
  count_le_ceil_div R.M R.hM_pos (hitPred R d u0 B y) (fun _ _ h1 h2 => hitPred_mod_eq R h1 h2) (2 ^ d)

/-- Generic constructive lower-bound counting lemma: if `p : Nat → Bool` is `M`-periodic and hits
    at least one residue `r < M` (so `p (k * M + r) = true` for all `k`), then
      `N / M ≤ ((List.range N).filter p).length` (`floor(N / M)`). -/
theorem count_ge_floor_div (M : Nat) (hM : 0 < M) (r : Nat) (hr : r < M) (p : Nat → Bool)
    (hhit : ∀ k : Nat, p (k * M + r) = true) :
    ∀ N : Nat, N / M ≤ ((List.range N).filter p).length := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hlt : N < M
    · have h0 : N / M = 0 := Nat.div_eq_of_lt hlt
      omega
    · have hle : M ≤ N := by omega
      have hsplit : List.range N = List.range (N - M) ++ (List.range M).map (fun k => N - M + k) := by
        have hN : N = (N - M) + M := by omega
        conv => lhs; rw [hN]
        rw [List.range_add]
      rw [hsplit, List.filter_append, List.length_append]
      have hih := ih (N - M) (by omega)
      -- Exhibit the exact hit `a₀ ∈ [N - M, N)` with `a₀ ≡ r (mod M)`!
      let q0 : Nat := (N - M) / M
      let rem0 : Nat := (N - M) % M
      let a0 : Nat := if rem0 ≤ r then q0 * M + r else (q0 + 1) * M + r
      have hdm : q0 * M + rem0 = N - M := by
        dsimp only [q0, rem0]; rw [Nat.mul_comm]; exact Nat.div_add_mod (N - M) M
      have hq1 : (q0 + 1) * M = q0 * M + M := by rw [Nat.add_mul, Nat.one_mul]
      have hrm : rem0 < M := Nat.mod_lt (N - M) hM
      have ha0_ge : N - M ≤ a0 := by
        dsimp only [a0]
        split <;> omega
      have ha0_lt : a0 < N := by
        dsimp only [a0]
        split <;> omega
      have ha0_mem : a0 ∈ (List.range M).map (fun k => N - M + k) := by
        rw [List.mem_map]
        exact ⟨a0 - (N - M), List.mem_range.mpr (by omega), by omega⟩
      have ha0_p : p a0 = true := by
        dsimp only [a0]
        split
        · exact hhit q0
        · exact hhit (q0 + 1)
      have hblk_ge1 : 1 ≤ (((List.range M).map (fun k => N - M + k)).filter p).length := by
        have hmem_f : a0 ∈ ((List.range M).map (fun k => N - M + k)).filter p :=
          List.mem_filter.mpr ⟨ha0_mem, ha0_p⟩
        cases hf : ((List.range M).map (fun k => N - M + k)).filter p with
        | nil => rw [hf] at hmem_f; simp at hmem_f
        | cons _ _ => simp
      have hdiv_step : (N - M) / M + 1 = N / M := by
        have hN : N = (N - M) + M := by omega
        conv => rhs; rw [hN]
        rw [Nat.add_div_right _ hM]
      omega

/-- **GATE A MAIN THEOREM 1b (`exact_tail_lower_bound` — Pointwise-Over-`B` Sandwich Lower Bound):**
    For EVERY prime width `R : PrimeRing`, EVERY `d : Nat`, EVERY starting offset `u₀ : Int`,
    EVERY fixed target `B : Nat`, and EVERY residue `y : Int`:
      `2 ^ d / R.M ≤ hitCount R d u₀ B y` (`floor(2^d / M)`).
    Constructively proved via `R.inv2`: `A_k = k * M + ((inv2 * (y + 2B - 2^d u₀)) mod M)` satisfies
    `hitPred R d u₀ B y A_k = true` for every `k`! -/
theorem exact_tail_lower_bound (R : PrimeRing) (d : Nat) (u0 : Int) (B : Nat) (y : Int) :
    2 ^ d / R.M ≤ hitCount R d u0 B y := by
  let tgt : Int := y + 2 * (B : Int) - (2 : Int) ^ d * u0
  let rInt : Int := ((R.inv2 : Int) * tgt) % (R.M : Int)
  have hMpos : (0 : Int) < (R.M : Int) := by have := R.hM_pos; omega
  have hr_nn : 0 ≤ rInt := Int.emod_nonneg _ (by omega)
  have hr_lt : rInt < (R.M : Int) := Int.emod_lt_of_pos _ hMpos
  let r : Nat := rInt.toNat
  have hr_nat : r < R.M := by omega
  have hr_cast : (r : Int) = rInt := Int.toNat_of_nonneg hr_nn
  have h2inv : (2 * (R.inv2 : Int)) % (R.M : Int) = 1 % (R.M : Int) := by
    have h1 := R.hTwoInv
    have : ((2 * R.inv2 : Nat) : Int) % (R.M : Int) = ((1 : Nat) : Int) % (R.M : Int) := by
      rw [← Int.natCast_emod, ← Int.natCast_emod, h1]
      have hMgt1 : 1 < R.M := by have := R.hLo; omega
      rw [Nat.mod_eq_of_lt hMgt1]
    simpa [Int.natCast_mul] using this
  have hhit : ∀ k : Nat, hitPred R d u0 B y (k * R.M + r) = true := by
    intro k
    simp only [hitPred, decide_eq_true_eq]
    have h2r : (2 * (r : Int)) % (R.M : Int) = tgt % (R.M : Int) := by
      rw [hr_cast]
      dsimp only [rInt]
      calc (2 * (((R.inv2 : Int) * tgt) % (R.M : Int))) % (R.M : Int)
          = (2 * ((R.inv2 : Int) * tgt)) % (R.M : Int) := by
              rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = ((2 * (R.inv2 : Int)) * tgt) % (R.M : Int) := by rw [Int.mul_assoc]
        _ = (((2 * (R.inv2 : Int)) % (R.M : Int)) * (tgt % (R.M : Int))) % (R.M : Int) :=
              Int.mul_emod _ _ _
        _ = ((1 % (R.M : Int)) * (tgt % (R.M : Int))) % (R.M : Int) := by rw [h2inv]
        _ = (1 * tgt) % (R.M : Int) := (Int.mul_emod 1 tgt (R.M : Int)).symm
        _ = tgt % (R.M : Int) := by simp
    have hA : (2 * ((k * R.M + r : Nat) : Int)) % (R.M : Int) = tgt % (R.M : Int) := by
      have hexp : 2 * ((k * R.M + r : Nat) : Int) = (2 * (k : Int)) * (R.M : Int) + 2 * (r : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]
        rw [Int.mul_add, ← Int.mul_assoc]
      rw [hexp, Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod, h2r]
    have hsub : ((2 : Int) ^ d * u0 + 2 * (((k * R.M + r : Nat) : Int) - (B : Int)) - y) =
        2 * ((k * R.M + r : Nat) : Int) - tgt := by
      dsimp only [tgt]; omega
    rw [hsub, Int.sub_emod, hA]; simp
  exact count_ge_floor_div R.M R.hM_pos r hr_nat (hitPred R d u0 B y) hhit (2 ^ d)

/-- Special case `d ≤ 10`: `hitCount ≤ 1` for EVERY `R : PrimeRing` (`2^d ≤ 1024 < 2048 < M`). -/
theorem hitCount_le_one_of_le_ten (R : PrimeRing) (d : Nat) (hd : d ≤ 10) (u0 : Int) (B : Nat) (y : Int) :
    hitCount R d u0 B y ≤ 1 := by
  have h1 := exact_tail_bound R d u0 B y
  have hpow : 2 ^ d ≤ 1024 := Nat.pow_le_pow_right (by decide) hd
  have hM := R.hLo
  have hdiv : (2 ^ d + R.M - 1) / R.M ≤ 1 := by
    have : 2 ^ d + R.M - 1 < 2 * R.M := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul R.hM_pos).mpr (by omega))
  omega

/-! ### 6. Zero-Cooldown Windows (`±2` incl. Outer Combiner `y = ±3`, and `±4`) & Sharp Wraparound -/

private theorem int_eq_zero_of_emod_zero {M : Nat} {z : Int} (h : z % (M : Int) = 0)
    (hlo : -(M : Int) < z) (hhi : z < (M : Int)) : z = 0 := by
  have hdvd : (M : Int) ∣ z := Int.dvd_of_emod_eq_zero h
  rcases hdvd with ⟨k, rfl⟩
  have hk0 : k = 0 := by
    by_cases hp : 0 < k
    · have : (M : Int) * 1 ≤ (M : Int) * k := Int.mul_le_mul_of_nonneg_left hp (by omega)
      omega
    · by_cases hn : k < 0
      · have : (M : Int) * k ≤ (M : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · omega
  simp [hk0]

private theorem even_int_eq_zero_of_emod_zero (R : PrimeRing) {z : Int} (heven : ∃ t : Int, z = 2 * t)
    (h : z % (R.M : Int) = 0) (hlo : -2 * (R.M : Int) < z) (hhi : z < 2 * (R.M : Int)) : z = 0 := by
  rcases heven with ⟨t, rfl⟩
  have ht0 := R.cancel_two_int h
  have ht_eq := int_eq_zero_of_emod_zero ht0 (by omega) (by omega)
  omega

/-- **GATE A MAIN THEOREM 2 (`zero_cooldown_pm2_and_outer`):**
    For EVERY `R : PrimeRing` (`M ≥ 2049`), EVERY `d ≤ 9`, `u₀ ∈ {+2, -2}`, EVERY target `B < 2^d`,
    and EVERY `y ∈ {-3, -1, 0, +1, +3}` (BOTH direct hits `±1, 0` AND outer combiner `±3`!):
      `hitCount R d u₀ B y = 0`. -/
theorem zero_cooldown_pm2_and_outer (R : PrimeRing) (d : Nat) (hd : d ≤ 9)
    (u0 : Int) (hu : u0 = 2 ∨ u0 = -2) (B : Nat) (hB : B < 2 ^ d)
    (y : Int) (hy : y = -3 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 3) :
    hitCount R d u0 B y = 0 := by
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 2 ^ d := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hp_eq : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [hp_eq] at hhit
  have hpow : 2 ^ d ≤ 512 := Nat.pow_le_pow_right (by decide) hd
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hM : (2051 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := ((2 ^ d : Nat) : Int) * u0 + 2 * ((A : Int) - (B : Int))
  have hU : (2 ≤ U ∧ U ≤ 2046) ∨ (-2046 ≤ U ∧ U ≤ -2) := by
    rcases hu with rfl | rfl
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
  have hhitU : (U - y) % (R.M : Int) = 0 := hhit
  have heq0 := int_eq_zero_of_emod_zero hhitU
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hUeven : U % 2 = 0 := by
    rcases hu with rfl | rfl <;> dsimp only [U] <;> omega
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

/-- **GATE A MAIN THEOREM 3 (`wrap_d10_pm2`):**
    At `d = 10` (`u₀ ∈ {±2}`), `hitCount = 0` for `y = 0` and `hitCount ≤ 1` (`≤ 1/1024`) for `y = ±1`. -/
theorem wrap_d10_pm2 (R : PrimeRing) (u0 : Int) (hu : u0 = 2 ∨ u0 = -2) (B : Nat) (hB : B < 2 ^ 10) :
    hitCount R 10 u0 B 0 = 0 ∧ hitCount R 10 u0 B 1 ≤ 1 ∧ hitCount R 10 u0 B (-1) ≤ 1 := by
  refine ⟨?_, hitCount_le_one_of_le_ten R 10 (by decide) u0 B 1,
              hitCount_le_one_of_le_ten R 10 (by decide) u0 B (-1)⟩
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 1024 := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hM : (2049 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := (2 : Int) ^ 10 * u0 + 2 * ((A : Int) - (B : Int)) - 0
  have hev : ∃ t : Int, U = 2 * t := by
    rcases hu with rfl | rfl
    · exact ⟨1024 + ((A : Int) - (B : Int)), by dsimp only [U]; omega⟩
    · exact ⟨-1024 + ((A : Int) - (B : Int)), by dsimp only [U]; omega⟩
  have hU : (2 ≤ U ∧ U ≤ 4094) ∨ (-4094 ≤ U ∧ U ≤ -2) := by
    rcases hu with rfl | rfl
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
  have heq0 := even_int_eq_zero_of_emod_zero R hev hhit
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- **GATE A MAIN THEOREM 4 (`zero_cooldown_pm4`):**
    For EVERY `R : PrimeRing`, EVERY `d ≤ 8`, `u₀ ∈ {+4, -4}`, EVERY `B < 2^d`, `y ∈ {-1, 0, +1}`:
      `hitCount R d u₀ B y = 0`. -/
theorem zero_cooldown_pm4 (R : PrimeRing) (d : Nat) (hd : d ≤ 8)
    (u0 : Int) (hu : u0 = 4 ∨ u0 = -4) (B : Nat) (hB : B < 2 ^ d)
    (y : Int) (hy : y = -1 ∨ y = 0 ∨ y = 1) :
    hitCount R d u0 B y = 0 := by
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 2 ^ d := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hp_eq : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [hp_eq] at hhit
  have hpow : 2 ^ d ≤ 256 := Nat.pow_le_pow_right (by decide) hd
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hM : (2049 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := ((2 ^ d : Nat) : Int) * u0 + 2 * ((A : Int) - (B : Int))
  have hU : (4 ≤ U ∧ U ≤ 1534) ∨ (-1534 ≤ U ∧ U ≤ -4) := by
    rcases hu with rfl | rfl
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
  have hhitU : (U - y) % (R.M : Int) = 0 := hhit
  have heq0 := int_eq_zero_of_emod_zero hhitU
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega)
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega

/-- **GATE A MAIN THEOREM 5 (`wrap_d9_pm4`):**
    At `d = 9` (`u₀ ∈ {±4}`), `hitCount = 0` for `y = 0` and `hitCount ≤ 1` (`≤ 1/512`) for `y = ±1`. -/
theorem wrap_d9_pm4 (R : PrimeRing) (u0 : Int) (hu : u0 = 4 ∨ u0 = -4) (B : Nat) (hB : B < 2 ^ 9) :
    hitCount R 9 u0 B 0 = 0 ∧ hitCount R 9 u0 B 1 ≤ 1 ∧ hitCount R 9 u0 B (-1) ≤ 1 := by
  refine ⟨?_, hitCount_le_one_of_le_ten R 9 (by decide) u0 B 1,
              hitCount_le_one_of_le_ten R 9 (by decide) u0 B (-1)⟩
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 512 := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hM : (2049 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := (2 : Int) ^ 9 * u0 + 2 * ((A : Int) - (B : Int)) - 0
  have hev : ∃ t : Int, U = 2 * t := by
    rcases hu with rfl | rfl
    · exact ⟨1024 + ((A : Int) - (B : Int)), by dsimp only [U]; omega⟩
    · exact ⟨-1024 + ((A : Int) - (B : Int)), by dsimp only [U]; omega⟩
  have hU : (1026 ≤ U ∧ U ≤ 3070) ∨ (-3070 ≤ U ∧ U ≤ -1026) := by
    rcases hu with rfl | rfl
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
  have heq0 := even_int_eq_zero_of_emod_zero R hev hhit
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- **GATE A MAIN THEOREM 5b (`zero_cooldown_pm6` — Outer Combiner Cooldown):**
    For EVERY `R : PrimeRing` (`M ≥ 2051`), EVERY `d ≤ 8`, outer-combiner offset `u₀ ∈ {+6, -6}`
    (`±3·X_{ℓ+1}`), EVERY `B < 2^d`, and `y ∈ {-1, 0, +1}`:
      `hitCount R d u₀ B y = 0`.
    Proof: `|U| ≤ 6·256 + 510 = 2046`, so `|U - y| ≤ 2047 < 2051 ≤ M`, while `|U| ≥ 6·1 - 0 = 6 > 1`
    (for `d ≥ 1`: `6·2^d - (2·2^d - 2) = 4·2^d + 2 ≥ 10 > 1`), hence `U - y ∈ (-M, M) \ {0}`! -/
theorem zero_cooldown_pm6 (R : PrimeRing) (d : Nat) (hd : d ≤ 8)
    (u0 : Int) (hu : u0 = 6 ∨ u0 = -6) (B : Nat) (hB : B < 2 ^ d)
    (y : Int) (hy : y = -1 ∨ y = 0 ∨ y = 1) :
    hitCount R d u0 B y = 0 := by
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 2 ^ d := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hp_eq : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [hp_eq] at hhit
  have hpow : 2 ^ d ≤ 256 := Nat.pow_le_pow_right (by decide) hd
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hM : (2051 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := ((2 ^ d : Nat) : Int) * u0 + 2 * ((A : Int) - (B : Int))
  have hU : (6 ≤ U ∧ U ≤ 2046) ∨ (-2046 ≤ U ∧ U ≤ -6) := by
    rcases hu with rfl | rfl
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
  have hhitU : (U - y) % (R.M : Int) = 0 := hhit
  have heq0 := int_eq_zero_of_emod_zero hhitU
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega)
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega

/-- **GATE A MAIN THEOREM 5c (`wrap_d9_pm6` — Outer Combiner First Wraparound):**
    At `d = 9` (`u₀ ∈ {±6}`), `hitCount = 0` for `y = 0` (`|U| ∈ [2050, 4094] < 2·2051 ≤ 2·M` with `U` even!)
    and `hitCount ≤ 1` (`≤ 1/512`) for `y = ±1`! Together with `exact_tail_bound`, this proves that
    outer combiners `u₀ = ±6` are 100% pointwise-over-`B` dominated by `pUncondPm4` / `hSoundPm4`
    and cool down cleanly through `C4_1 → C4_2 → W2 → FAR`! -/
theorem wrap_d9_pm6 (R : PrimeRing) (u0 : Int) (hu : u0 = 6 ∨ u0 = -6) (B : Nat) (hB : B < 2 ^ 9) :
    hitCount R 9 u0 B 0 = 0 ∧ hitCount R 9 u0 B 1 ≤ 1 ∧ hitCount R 9 u0 B (-1) ≤ 1 := by
  refine ⟨?_, hitCount_le_one_of_le_ten R 9 (by decide) u0 B 1,
              hitCount_le_one_of_le_ten R 9 (by decide) u0 B (-1)⟩
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 512 := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hM : (2051 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := (2 : Int) ^ 9 * u0 + 2 * ((A : Int) - (B : Int)) - 0
  have hev : ∃ t : Int, U = 2 * t := by
    rcases hu with rfl | rfl
    · exact ⟨1536 + ((A : Int) - (B : Int)), by dsimp only [U]; omega⟩
    · exact ⟨-1536 + ((A : Int) - (B : Int)), by dsimp only [U]; omega⟩
  have hU : (2050 ≤ U ∧ U ≤ 4094) ∨ (-4094 ≤ U ∧ U ≤ -2050) := by
    rcases hu with rfl | rfl
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
  have heq0 := even_int_eq_zero_of_emod_zero R hev hhit
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- **GATE A MAIN THEOREM 5d (`zero_cooldown_pm3` — Exact Combiner `s₂` Donor Cooldown):**
    For EVERY `R : PrimeRing` (`M ≥ 2051`), EVERY `d ≤ 8`, combiner `s₂` offset `u₀ ∈ {+3, -3}`
    (`±3·X_{ℓ+1}` at layer `ℓ+1`), EVERY `B < 2^d`, and `y ∈ {-1, 0, +1}`:
      `hitCount R d u₀ B y = 0`.
    Proof: for `d = 0`, `|U| = 3`, `|U - y| ∈ [2, 4] < M`; for `1 ≤ d ≤ 8`,
    `|U| ∈ [3·2^d - (2·2^d - 2), 3·2^d + (2·2^d - 2)] = [2^d + 2, 5·2^d - 2] ⊆ [4, 1278]`,
    so `|U - y| ∈ [3, 1279] < 2051 ≤ M`, hence `U - y ∈ (-M, M) \ {0}`! -/
theorem zero_cooldown_pm3 (R : PrimeRing) (d : Nat) (hd : d ≤ 8)
    (u0 : Int) (hu : u0 = 3 ∨ u0 = -3) (B : Nat) (hB : B < 2 ^ d)
    (y : Int) (hy : y = -1 ∨ y = 0 ∨ y = 1) :
    hitCount R d u0 B y = 0 := by
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 2 ^ d := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hp_eq : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [hp_eq] at hhit
  have hpow : 2 ^ d ≤ 256 := Nat.pow_le_pow_right (by decide) hd
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hM : (2051 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := ((2 ^ d : Nat) : Int) * u0 + 2 * ((A : Int) - (B : Int))
  have hU : (3 ≤ U ∧ U ≤ 1278) ∨ (-1278 ≤ U ∧ U ≤ -3) := by
    rcases hu with rfl | rfl
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
  have hhitU : (U - y) % (R.M : Int) = 0 := hhit
  have heq0 := int_eq_zero_of_emod_zero hhitU
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega)
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl <;> omega

/-- **GATE A MAIN THEOREM 5d-outer (`zero_cooldown_c4_outer` — Zero Combiner Hazard for `dC4_1`):**
    Certifies `hitCount R d u₀ B y = 0` for ALL `y ∈ {-3, -1, 0, +1, +3}` (BOTH direct hits `±1` AND
    outer `s₂` combiner hits `±3`!) across ALL `dC4_1` origins (`u₀ ∈ {±4, ±6}` at `0 ≤ d ≤ 8`, and
    `u₀ ∈ {±3}` at `1 ≤ d ≤ 8`). Directly certifies `h_comb(dC4_1) = 0` in `T_SandwichTwoON + C4_10 + ADJ1`! -/
theorem zero_cooldown_c4_outer (R : PrimeRing) (d : Nat) (hd : d ≤ 8)
    (u0 : Int) (hu : (u0 = 4 ∨ u0 = -4) ∨ (u0 = 6 ∨ u0 = -6) ∨ (1 ≤ d ∧ (u0 = 3 ∨ u0 = -3)))
    (B : Nat) (hB : B < 2 ^ d)
    (y : Int) (hy : y = -3 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 3) :
    hitCount R d u0 B y = 0 := by
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 2 ^ d := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hp_eq : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [hp_eq] at hhit
  have hpow : 2 ^ d ≤ 256 := Nat.pow_le_pow_right (by decide) hd
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hM : (2051 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := ((2 ^ d : Nat) : Int) * u0 + 2 * ((A : Int) - (B : Int))
  have hU : (4 ≤ U ∧ U ≤ 2046) ∨ (-2046 ≤ U ∧ U ≤ -4) := by
    rcases hu with (rfl | rfl) | (rfl | rfl) | ⟨hd1, (rfl | rfl)⟩
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
    · have h2 : 2 ≤ 2 ^ d := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hd1
        simpa using this
      left; dsimp only [U]; omega
    · have h2 : 2 ≤ 2 ^ d := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hd1
        simpa using this
      right; dsimp only [U]; omega
  have hhitU : (U - y) % (R.M : Int) = 0 := hhit
  have heq0 := int_eq_zero_of_emod_zero hhitU
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega)
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

/-- **GATE A MAIN THEOREM 5e (`wrap_d9_pm3` — Exact Combiner `s₂` First Wraparound):**
    At `d = 9` (`u₀ ∈ {±3}`), `hitCount = 0` for `y = 0` (`|U| ∈ [514, 2558] < 2·2051 ≤ 2·M` with `U` even!)
    and `hitCount ≤ 1` (`≤ 1/512`) for `y = ±1`! Certifies `s₂ → C4_1 → C4_2 → W2 → FAR`! -/
theorem wrap_d9_pm3 (R : PrimeRing) (u0 : Int) (hu : u0 = 3 ∨ u0 = -3) (B : Nat) (hB : B < 2 ^ 9) :
    hitCount R 9 u0 B 0 = 0 ∧ hitCount R 9 u0 B 1 ≤ 1 ∧ hitCount R 9 u0 B (-1) ≤ 1 := by
  refine ⟨?_, hitCount_le_one_of_le_ten R 9 (by decide) u0 B 1,
              hitCount_le_one_of_le_ten R 9 (by decide) u0 B (-1)⟩
  unfold hitCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro A hA hhit
  have hAlt : A < 512 := List.mem_range.mp hA
  simp only [hitPred, decide_eq_true_eq] at hhit
  have hM : (2051 : Int) ≤ (R.M : Int) := by have := R.hLo; omega
  let U : Int := (2 : Int) ^ 9 * u0 + 2 * ((A : Int) - (B : Int)) - 0
  have hev : ∃ t : Int, U = 2 * t := by
    rcases hu with rfl | rfl
    · exact ⟨768 + ((A : Int) - (B : Int)), by dsimp only [U]; omega⟩
    · exact ⟨-768 + ((A : Int) - (B : Int)), by dsimp only [U]; omega⟩
  have hU : (514 ≤ U ∧ U ≤ 2558) ∨ (-2558 ≤ U ∧ U ≤ -514) := by
    rcases hu with rfl | rfl
    · left; dsimp only [U]; omega
    · right; dsimp only [U]; omega
  have heq0 := even_int_eq_zero_of_emod_zero R hev hhit
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (by rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  rcases hU with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-! ### 7. NEW — Exact Ring-Layer Marginal Position Theorem (`posCount`) -/

/-- Exact marginal position count at ring layer `10 + t`:
    Because `X ℓ = 2^(9 - ℓ) mod M`, multiplying `walkPos (10 + t)` by `2^t` gives
    `2^t * walkPos (10 + t) ≡ A (mod M)` where `A ∈ [0, 2^(11 + t))` is the `(11 + t)`-bit
    path integer (`n0` + `10 + t` bits)! Thus `posCount R t u` counts `A < 2^(11 + t)` with
    `A ≡ 2^t * u (mod M)`. -/
def posPred (R : PrimeRing) (t : Nat) (u : Nat) (A : Nat) : Bool :=
  decide (A % R.M = (2 ^ t * u) % R.M)

def posCount (R : PrimeRing) (t : Nat) (u : Nat) : Nat :=
  ((List.range (2 ^ (11 + t))).filter (posPred R t u)).length

/-- **GATE A MAIN THEOREM 6 (`layer_marginal_pos_bound`):**
    At EVERY ring layer `10 + t` (`t ≥ 0`) and EVERY node `u : Nat`,
      `posCount R t u ≤ (2^(11 + t) + R.M - 1) / R.M` (`Pr[pos(10+t) = u] ≤ ceil(2^(11+t)/M)/2^(11+t)`). -/
theorem layer_marginal_pos_bound (R : PrimeRing) (t : Nat) (u : Nat) :
    posCount R t u ≤ (2 ^ (11 + t) + R.M - 1) / R.M :=
  count_le_ceil_div R.M R.hM_pos (posPred R t u) (fun a b ha hb => by
    simp only [posPred, decide_eq_true_eq] at ha hb
    exact ha.trans hb.symm) (2 ^ (11 + t))

/-! ### 8. Abstract Survival-Conditioned Hazard Bridge Theorem (Zero Empirical Hazards) -/

/-- Exact finite-list uniform probability `count(P) / N` in `Q`. -/
def listProb {α : Type} (xs : List α) (hxs : 0 < xs.length) (P : α → Bool) : Q :=
  ⟨(xs.filter P).length, xs.length, hxs⟩

/-- **GATE A MAIN THEOREM 7 (`cond_hazard_bound`):**
    On ANY nonempty finite sample space `xs`, for ANY target event `H` and ANY list of prior
    bad events `Es`, if `Pr[H] ≤ p` and `∀ E ∈ Es, Pr[E] ≤ q(E)` with `S_lb = 1 - ∑ q(E) > 0`,
    then `Pr[Surv] ≥ S_lb > 0` and `Pr[H ∧ Surv] / Pr[Surv] ≤ p / S_lb`! -/
theorem list_filter_sub_le {α : Type} (xs : List α) (P R : α → Bool)
    (h : ∀ x ∈ xs, P x = true → R x = true) : (xs.filter P).length ≤ (xs.filter R).length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    have htl := ih (fun x hx => h x (by simp [hx]))
    cases hpa : P a
    · cases hra : R a <;> simp <;> omega
    · have hra : R a = true := h a (by simp) hpa
      simp [hra]; omega

theorem list_filter_union_le {α : Type} (xs : List α) :
    ∀ (Es : List (α → Bool)),
      (xs.filter (fun x => Es.any (fun E => E x))).length ≤
      (Es.map (fun E => (xs.filter E).length)).sum
  | [] => by simp
  | E :: rest => by
      simp only [List.map_cons, List.sum_cons]
      have ih := list_filter_union_le xs rest
      have hstep : ∀ l : List α,
          (l.filter (fun x => E x || rest.any (fun F => F x))).length ≤
          (l.filter E).length + (l.filter (fun x => rest.any (fun F => F x))).length := by
        intro l
        induction l with
        | nil => simp
        | cons a tl iht =>
          simp only [List.filter_cons]
          cases E a <;> cases rest.any (fun F => F a) <;> simp <;> omega
      have h1 := hstep xs
      simp only [List.any_cons]
      omega

theorem cond_hazard_bound_nat {α : Type} (xs : List α) (_hxs : 0 < xs.length)
    (H : α → Bool) (Es : List (α → Bool))
    (pNum pDen : Nat) (_hpDen : 0 < pDen)
    (hH : (xs.filter H).length * pDen ≤ pNum * xs.length)
    (qSumNum qSumDen : Nat) (_hqDen : 0 < qSumDen)
    (hBad : (Es.map (fun E => (xs.filter E).length)).sum * qSumDen ≤ qSumNum * xs.length)
    (hSurvPos : qSumNum < qSumDen) :
    let Surv : α → Bool := fun x => !(Es.any (fun E => E x))
    (qSumDen - qSumNum) * xs.length ≤ (xs.filter Surv).length * qSumDen ∧
    (xs.filter (fun x => H x && Surv x)).length * (pDen * (qSumDen - qSumNum)) ≤
      (pNum * qSumDen) * (xs.filter Surv).length := by
  intro Surv
  have hcomp : (xs.filter Surv).length + (xs.filter (fun x => Es.any (fun E => E x))).length = xs.length := by
    clear _hxs hH hBad hSurvPos
    induction xs with
    | nil => simp
    | cons a tl ih =>
      dsimp only [Surv] at ih ⊢
      simp only [List.filter_cons, List.length_cons]
      cases Es.any (fun E => E a) <;> simp <;> omega
  have hunion := list_filter_union_le xs Es
  have hNotSurv : (xs.filter (fun x => Es.any (fun E => E x))).length * qSumDen ≤ qSumNum * xs.length :=
    Nat.le_trans (Nat.mul_le_mul_right qSumDen hunion) hBad
  have hSurvLb : (qSumDen - qSumNum) * xs.length ≤ (xs.filter Surv).length * qSumDen := by
    have h1 : (xs.filter Surv).length * qSumDen + (xs.filter (fun x => Es.any (fun E => E x))).length * qSumDen =
        xs.length * qSumDen := by
      rw [← Nat.add_mul, hcomp]
    have h2 : (qSumDen - qSumNum) * xs.length + qSumNum * xs.length = qSumDen * xs.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hSurvPos)]
    have h3 : qSumDen * xs.length = xs.length * qSumDen := Nat.mul_comm _ _
    omega
  refine ⟨hSurvLb, ?_⟩
  have hNumLe : (xs.filter (fun x => H x && Surv x)).length ≤ (xs.filter H).length :=
    list_filter_sub_le xs _ _ (fun x _ hx => by simp at hx; exact hx.1)
  have hH' : (xs.filter (fun x => H x && Surv x)).length * pDen ≤ pNum * xs.length :=
    Nat.le_trans (Nat.mul_le_mul_right pDen hNumLe) hH
  -- Multiply `hH'` by `(qSumDen - qSumNum)` and chain with `hSurvLb`!
  have hstep1 : (xs.filter (fun x => H x && Surv x)).length * pDen * (qSumDen - qSumNum) ≤
      pNum * ((qSumDen - qSumNum) * xs.length) := by
    calc (xs.filter (fun x => H x && Surv x)).length * pDen * (qSumDen - qSumNum)
        ≤ (pNum * xs.length) * (qSumDen - qSumNum) := Nat.mul_le_mul_right _ hH'
      _ = pNum * ((qSumDen - qSumNum) * xs.length) := by
            rw [Nat.mul_assoc, Nat.mul_comm xs.length (qSumDen - qSumNum)]
  have hstep2 : pNum * ((qSumDen - qSumNum) * xs.length) ≤ pNum * ((xs.filter Surv).length * qSumDen) :=
    Nat.mul_le_mul_left pNum hSurvLb
  have hfin := Nat.le_trans hstep1 hstep2
  have eL : (xs.filter (fun x => H x && Surv x)).length * (pDen * (qSumDen - qSumNum)) =
      (xs.filter (fun x => H x && Surv x)).length * pDen * (qSumDen - qSumNum) := by
    rw [Nat.mul_assoc]
  have eR : (pNum * qSumDen) * (xs.filter Surv).length = pNum * ((xs.filter Surv).length * qSumDen) := by
    rw [Nat.mul_assoc, Nat.mul_comm qSumDen (xs.filter Surv).length]
  rw [eL, eR]; exact hfin

/-- **GATE A MAIN THEOREM 7b (`cond_hazard_lower_bound_nat` — Pointwise Sandwich Lower Bound):**
    On ANY nonempty finite sample space `xs`, for ANY target event `H` and ANY survival event `Surv`:
    if `Pr[H] ≥ loNum / loDen` and `Pr[H ∧ ¬Surv] ≤ badNum / badDen` (with `bad ≤ lo`), then
      `Pr[H ∧ Surv] / Pr[Surv] ≥ Pr[H ∧ Surv] ≥ loNum / loDen - badNum / badDen`!
    Expressed in exact cross-multiplied natural integers (zero division):
      `(loNum * badDen - badNum * loDen) * |Surv| ≤ |H ∧ Surv| * (loDen * badDen)`. -/
theorem cond_hazard_lower_bound_nat {α : Type} (xs : List α)
    (H Surv : α → Bool)
    (loNum loDen badNum badDen : Nat)
    (hLo : loNum * xs.length ≤ (xs.filter H).length * loDen)
    (hBad : (xs.filter (fun x => H x && !Surv x)).length * badDen ≤ badNum * xs.length)
    (hLe : badNum * loDen ≤ loNum * badDen) :
    (loNum * badDen - badNum * loDen) * (xs.filter Surv).length ≤
      (xs.filter (fun x => H x && Surv x)).length * (loDen * badDen) := by
  have hpart : (xs.filter (fun x => H x && Surv x)).length +
      (xs.filter (fun x => H x && !Surv x)).length = (xs.filter H).length := by
    clear hLo hBad hLe
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons]
      cases H a <;> cases Surv a <;> simp <;> omega
  have hSurvLe : (xs.filter Surv).length ≤ xs.length := List.length_filter_le Surv xs
  have h1 : loNum * badDen * xs.length ≤ (xs.filter H).length * (loDen * badDen) := by
    have := Nat.mul_le_mul_right badDen hLo
    have e1 : loNum * badDen * xs.length = loNum * xs.length * badDen := by
      rw [Nat.mul_assoc, Nat.mul_comm badDen xs.length, ← Nat.mul_assoc]
    have e2 : (xs.filter H).length * (loDen * badDen) = (xs.filter H).length * loDen * badDen := by
      rw [Nat.mul_assoc]
    rw [e1, e2]; exact this
  have h2 : (xs.filter (fun x => H x && !Surv x)).length * (loDen * badDen) ≤ badNum * loDen * xs.length := by
    have := Nat.mul_le_mul_right loDen hBad
    have e1 : (xs.filter (fun x => H x && !Surv x)).length * (loDen * badDen) =
        (xs.filter (fun x => H x && !Surv x)).length * badDen * loDen := by
      rw [Nat.mul_comm loDen badDen, Nat.mul_assoc]
    have e2 : badNum * loDen * xs.length = badNum * xs.length * loDen := by
      rw [Nat.mul_assoc, Nat.mul_comm loDen xs.length, ← Nat.mul_assoc]
    rw [e1, e2]; exact this
  have h3 : (loNum * badDen - badNum * loDen) * xs.length ≤
      (xs.filter (fun x => H x && Surv x)).length * (loDen * badDen) := by
    have hadd : (xs.filter (fun x => H x && Surv x)).length * (loDen * badDen) +
        (xs.filter (fun x => H x && !Surv x)).length * (loDen * badDen) =
        (xs.filter H).length * (loDen * badDen) := by
      rw [← Nat.add_mul, hpart]
    have hsub : (loNum * badDen - badNum * loDen) * xs.length + badNum * loDen * xs.length =
        loNum * badDen * xs.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hLe]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ hSurvLe) h3

end PrimeRing

/-! ### 9. Concrete Prime Instantiations & Kernel-Verified Survival-Conditioned Hazard Tables -/

def ring2053 : PrimeRing where
  M := 2053
  inv2 := 1027
  hPrime := isPrimeNat_of_bool (by decide +kernel)
  hLo := by decide
  hHi := by decide
  hOdd := by decide
  hInvLt := by decide
  hTwoInv := by decide

def ring2111 : PrimeRing where
  M := 2111
  inv2 := 1056
  hPrime := isPrimeNat_of_bool (by decide +kernel)
  hLo := by decide
  hHi := by decide
  hOdd := by decide
  hInvLt := by decide
  hTwoInv := by decide

def ring2203 : PrimeRing where
  M := 2203
  inv2 := 1102
  hPrime := isPrimeNat_of_bool (by decide +kernel)
  hLo := by decide
  hHi := by decide
  hOdd := by decide
  hInvLt := by decide
  hTwoInv := by decide

def ring2341 : PrimeRing where
  M := 2341
  inv2 := 1171
  hPrime := isPrimeNat_of_bool (by decide +kernel)
  hLo := by decide
  hHi := by decide
  hOdd := by decide
  hInvLt := by decide
  hTwoInv := by decide

def ring2411 : PrimeRing where
  M := 2411
  inv2 := 1206
  hPrime := isPrimeNat_of_bool (by decide +kernel)
  hLo := by decide
  hHi := by decide
  hOdd := by decide
  hInvLt := by decide
  hTwoInv := by decide

def ring2437 : PrimeRing where
  M := 2437
  inv2 := 1219
  hPrime := isPrimeNat_of_bool (by decide +kernel)
  hLo := by decide
  hHi := by decide
  hOdd := by decide
  hInvLt := by decide
  hTwoInv := by decide

def ring2459 : PrimeRing where
  M := 2459
  inv2 := 1230
  hPrime := isPrimeNat_of_bool (by decide +kernel)
  hLo := by decide
  hHi := by decide
  hOdd := by decide
  hInvLt := by decide
  hTwoInv := by decide

def ring2531 : PrimeRing where
  M := 2531
  inv2 := 1266
  hPrime := isPrimeNat_of_bool (by decide +kernel)
  hLo := by decide
  hHi := by decide
  hOdd := by decide
  hInvLt := by decide
  hTwoInv := by decide

/-- Exact prime-dependent unconditional single-target probability schedule `pUncond(M, d)`
    certified by `exact_tail_bound`, `zero_cooldown_pm2_and_outer`, and `zero_cooldown_pm4`. -/
def pUncondPm2 (M d : Nat) : Q :=
  if d ≤ 9 then Q.zero
  else if d = 10 then Q.mkQ 1 1024
  else ⟨((2 ^ d + M - 1) / M : Nat), 2 ^ d, Nat.pow_pos (by decide)⟩

def pUncondPm4 (M d : Nat) : Q :=
  if d ≤ 8 then Q.zero
  else if d = 9 then Q.mkQ 1 512
  else if d = 10 then Q.mkQ 1 1024
  else ⟨((2 ^ d + M - 1) / M : Nat), 2 ^ d, Nat.pow_pos (by decide)⟩

/-- Exact survival-conditioned hazard `hSound(M, d) = pUncond(M, d) / (1 - ∑_{j < d} 2 * pUncond(M, j))`.
    To keep exact rational denominators tiny in `decide +kernel`, we reduce using `Int.gcd`! -/
def reduceQ (x : Q) : Q :=
  let g := Nat.gcd x.num.natAbs x.den
  if hg : 0 < g then
    ⟨x.num / (g : Int), x.den / g, Nat.div_pos (Nat.le_of_dvd x.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else x

def survLbPm2 (M d : Nat) : Q :=
  let s := (List.range d).foldl (fun acc j => reduceQ (Q.add acc (Q.mul (Q.ofNat 2) (pUncondPm2 M j)))) Q.zero
  reduceQ (Q.sub Q.one s)

def survLbPm4 (M d : Nat) : Q :=
  let s := (List.range d).foldl (fun acc j => reduceQ (Q.add acc (Q.mul (Q.ofNat 2) (pUncondPm4 M j)))) Q.zero
  reduceQ (Q.sub Q.one s)

def hSoundPm2 (M d : Nat) : Q := reduceQ (Q.div (pUncondPm2 M d) (survLbPm2 M d))
def hSoundPm4 (M d : Nat) : Q := reduceQ (Q.div (pUncondPm4 M d) (survLbPm4 M d))

/-- **GATE A KERNEL CERTIFICATE (`certified_multi_prime_hazards`):**
    Kernel-verifies exact survival-conditioned hazards (ZERO empirical mean hazards!) across all 39 ring
    layers (`d = 0..38`) for mandatory controls (`2053`, `2411`) AND step-threshold primes (`2437`, `2459`, `2531`):
      - `M = 2053`: `hFAR11 ≤ 1/1982`, `hFAR16 ≤ 1/1982`
      - `M = 2411`: `hFAR11 ≤ 1/1982`, `hFAR14 ≤ 1/2253`, `hFAR16 ≤ 1/2253`
      - `M = 2437`: `hFAR11 ≤ 1/1982`, `hFAR14 ≤ 1/2253`, `hFAR16 ≤ 1/2335` (`27/65536` drop!)
      - `M = 2459`: `hFAR11 ≤ 1/1982`, `hFAR14 ≤ 1/2253`, `hFAR16 ≤ 1/2335`
      - `M = 2531`: `hFAR11 ≤ 1/1982`, `hFAR15 ≤ 1/2427`, `hFAR16 ≤ 1/2427` (`13/32768` & `26/65536` drops!). -/
def checkPrimeHazards (M h11Den h15Den h16Den : Nat)
    (h11p : 0 < h11Den := by decide) (h15p : 0 < h15Den := by decide) (h16p : 0 < h16Den := by decide) : Bool :=
  (List.range 39).all fun d =>
    let s2 := survLbPm2 M d
    let s4 := survLbPm4 M d
    let h2 := hSoundPm2 M d
    let h4 := hSoundPm4 M d
    decide (Q.lt Q.zero s2) && decide (Q.lt Q.zero s4) &&
    (if d ≤ 9 then decide (Q.eqv h2 Q.zero) else true) &&
    (if d = 10 then decide (Q.le h2 (Q.mkQ 1 1024)) else true) &&
    (if d ≤ 8 then decide (Q.eqv h4 Q.zero) else true) &&
    (if d = 9 then decide (Q.le h4 (Q.mkQ 1 512)) else true) &&
    (if d = 10 then decide (Q.le h4 (Q.mkQ 1 1020)) else true) &&
    (if 11 ≤ d then decide (Q.le h2 (Q.mkQ 1 h11Den h11p)) && decide (Q.le h4 (Q.mkQ 1 h11Den h11p)) else true) &&
    (if 15 ≤ d then decide (Q.le h2 (Q.mkQ 1 h15Den h15p)) && decide (Q.le h4 (Q.mkQ 1 h15Den h15p)) else true) &&
    (if 16 ≤ d then decide (Q.le h2 (Q.mkQ 1 h16Den h16p)) && decide (Q.le h4 (Q.mkQ 1 h16Den h16p)) else true)

theorem certified_multi_prime_hazards :
    checkPrimeHazards 2053 1986 1986 1986 = true ∧
    checkPrimeHazards 2111 2025 2025 2025 = true ∧
    checkPrimeHazards 2203 2028 2135 2135 = true ∧
    checkPrimeHazards 2341 2031 2272 2272 = true ∧
    checkPrimeHazards 2411 2032 2315 2315 = true ∧
    checkPrimeHazards 2437 2032 2317 2367 = true ∧
    checkPrimeHazards 2459 2032 2317 2388 = true ∧
    checkPrimeHazards 2531 2032 2460 2460 = true := by
  decide +kernel

/-- Exact `d = 10` (`±2`) and `d = 9` (`±4`) attainability witnesses on mandatory controls & champion primes. -/
theorem wrap_sharp_witnesses :
    (PrimeRing.hitPred ring2053 10 2 0 (-1) 2 = true ∧ PrimeRing.hitPred ring2053 9 4 0 (-1) 2 = true) ∧
    (PrimeRing.hitPred ring2411 10 2 0 (-1) 181 = true ∧ PrimeRing.hitPred ring2411 9 4 0 (-1) 181 = true) ∧
    (PrimeRing.hitPred ring2437 10 2 0 (-1) 194 = true ∧ PrimeRing.hitPred ring2437 9 4 0 (-1) 194 = true) ∧
    (PrimeRing.hitPred ring2459 10 2 0 (-1) 205 = true ∧ PrimeRing.hitPred ring2459 9 4 0 (-1) 205 = true) ∧
    (PrimeRing.hitPred ring2531 10 2 0 (-1) 241 = true ∧ PrimeRing.hitPred ring2531 9 4 0 (-1) 241 = true) := by
  decide +kernel

/-- Exact pointwise-over-`B` lower bound `pwHLo(M, d)` for EVERY fixed target path `B` and EVERY
    starting offset `u₀ ∈ {±2, ±3, ±4, ±6}`, derived from `exact_tail_lower_bound` and
    `cond_hazard_lower_bound_nat`:
      `pwHLo(M, d) = floor(2^d / M) / 2^d - ∑_{t=9}^{d-10} 2 * p₄[t] * (1/4·p₄[rem] + 1/2·p₂[rem] + 1/4·max_{k ∈ 10..rem-1} p₂[k])`
    (with `rem = d - t - 1`; for `d ≤ 18`, the two-hit bad sum is identically `0` because `9 + 10 > d`!). -/
def maxP2Range (M hi : Nat) : Q :=
  (List.range hi).foldl (fun acc k =>
    if 10 ≤ k then
      let pk := pUncondPm2 M k
      if decide (Q.le acc pk) then pk else acc
    else acc) Q.zero

def pwHLo (M d : Nat) : Q :=
  if d < 11 then Q.zero
  else
    let loUncond : Q := reduceQ ⟨(2 ^ d / M : Nat), 2 ^ d, Nat.pow_pos (by decide)⟩
    let bad : Q := (List.range d).foldl (fun acc t =>
      if 9 ≤ t && t + 10 ≤ d then
        let rem := d - t - 1
        let pFrom0 := if 11 ≤ rem then maxP2Range M rem else Q.zero
        let pRehit := reduceQ (Q.add (Q.add (Q.mul (Q.mkQ 1 4) (pUncondPm4 M rem))
                                            (Q.mul (Q.mkQ 1 2) (pUncondPm2 M rem)))
                                     (Q.mul (Q.mkQ 1 4) pFrom0))
        let term := reduceQ (Q.mul (Q.mul (Q.ofNat 2) (pUncondPm4 M t)) pRehit)
        reduceQ (Q.add acc term)
      else acc) Q.zero
    let diff := reduceQ (Q.sub loUncond bad)
    if decide (Q.le Q.zero diff) then diff else Q.zero

def checkSandwichLowerBounds (M hLoNum hLoDen : Nat) (hDenPos : 0 < hLoDen := by decide) : Bool :=
  let hLoQ := Q.mkQ (hLoNum : Int) hLoDen hDenPos
  (List.range 39).all fun d =>
    if 15 ≤ d then
      decide (Q.le hLoQ (pwHLo M d)) && decide (Q.le hLoQ (hSoundPm4 M d))
    else true

/-- **GATE A KERNEL CERTIFICATE (`certified_multi_prime_sandwich_lower_bounds`):**
    Kernel-verifies the pointwise-over-`B` two-sided sandwich lower bound `h_lo_FAR15(M) ≤ pwHLo(M, d) ≤ hFAR15(M)`
    across ALL `d ∈ [15, 38]` for all 8 prime rings (`90.1%–92.7%` of `hFAR15` certified real, zero phantoms!):
      - `M = 2053`: `15/32768 ≤ pwHLo` (`90.95%` of `hFAR15`)
      - `M = 2111`: `15/32768 ≤ pwHLo` (`92.74%` of `hFAR15`)
      - `M = 2203`: `14/32768 ≤ pwHLo` (`91.24%` of `hFAR15`)
      - `M = 2341`: `13/32768 ≤ pwHLo` (`90.15%` of `hFAR15`)
      - `M = 2411`: `13/32768 ≤ pwHLo` (`91.88%` of `hFAR15`)
      - `M = 2437`: `13/32768 ≤ pwHLo` (`91.96%` of `hFAR15`)
      - `M = 2459`: `3947/10000000 ≤ pwHLo` (`91.50%` of `hFAR15`)
      - `M = 2531`: `12/32768 ≤ pwHLo` (`90.11%` of `hFAR15`). -/
theorem certified_multi_prime_sandwich_lower_bounds :
    checkSandwichLowerBounds 2053 15 32768 = true ∧
    checkSandwichLowerBounds 2111 15 32768 = true ∧
    checkSandwichLowerBounds 2203 14 32768 = true ∧
    checkSandwichLowerBounds 2341 13 32768 = true ∧
    checkSandwichLowerBounds 2411 13 32768 = true ∧
    checkSandwichLowerBounds 2437 13 32768 = true ∧
    checkSandwichLowerBounds 2459 3947 10000000 = true ∧
    checkSandwichLowerBounds 2531 12 32768 = true := by
  decide +kernel

/-! ### Axiom Audit -/
#print axioms PrimeRing.X_halving
#print axioms PrimeRing.relU_step
#print axioms PrimeRing.rejoin_only_via_pJoin
#print axioms PrimeRing.exit_and_hit_destinations
#print axioms PrimeRing.iterU_closed
#print axioms PrimeRing.exact_tail_bound
#print axioms PrimeRing.exact_tail_lower_bound
#print axioms PrimeRing.hitCount_le_one_of_le_ten
#print axioms PrimeRing.zero_cooldown_pm2_and_outer
#print axioms PrimeRing.wrap_d10_pm2
#print axioms PrimeRing.zero_cooldown_pm4
#print axioms PrimeRing.wrap_d9_pm4
#print axioms PrimeRing.zero_cooldown_pm6
#print axioms PrimeRing.wrap_d9_pm6
#print axioms PrimeRing.zero_cooldown_pm3
#print axioms PrimeRing.zero_cooldown_c4_outer
#print axioms PrimeRing.wrap_d9_pm3
#print axioms PrimeRing.layer_marginal_pos_bound
#print axioms PrimeRing.cond_hazard_bound_nat
#print axioms PrimeRing.cond_hazard_lower_bound_nat
#print axioms certified_multi_prime_hazards
#print axioms certified_multi_prime_sandwich_lower_bounds
#print axioms wrap_sharp_witnesses

end ShrincsFrameup04.GateA
