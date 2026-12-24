import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Track2PackedNat: SWAR GMP-Bitpacked `Nat` Vector Engine for `decide +kernel`

Provides O(1)-kernel-reduction SIMD-Within-A-Register (SWAR) operations on `n` unsigned `W`-bit
lanes packed into a single `Nat` (`V = ∑_{i < n} v_i * 2^(W * i)`):
1. `fn` / `fn_eq`: strict GMP literal forcing (eliminates lazy thunk blowup in Lean's kernel).
2. `lane_polyVal` & `eq_polyVal_lane`: exact bijection between `V < 2^(W*n)` and its `n` lanes.
3. `polyVal_add` & `polyVal_mul_scalar`: O(1) vector addition and scalar-vector multiplication.
4. `vecCycConv_sound`: O(1) periodic cyclic convolution `K * V` modulo `P` via a SINGLE GMP `Nat.mul`!
5. `vecSmallFast_sound`: O(1) all-lanes upper-bound check `∀ i < n, lane W V i < 2^K` via ONE `&&&`.
6. `vecLeFast_sound`: O(1) all-lanes inequality `∀ i < n, lane W A i ≤ lane W B i` via ONE `-` + `&&&`.
7. `vecDivUpFast_sound`: O(1) all-lanes upward right-shift `⌈lane W V i / 2^s⌉` via ONE `+` + `/` + `&&&`.

All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2PackedNat

open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-! ### 1. Strict Kernel Forcing (`fn`) -/

noncomputable def fn {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.add n 1)

theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := rfl

/-! ### 2. Packed `W`-Bit Lanes & `polyVal` Bijection -/

def lane (W V i : ℕ) : ℕ := (V / 2 ^ (W * i)) % 2 ^ W

def polyVal (W : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)

theorem lane_lt (W V i : ℕ) : lane W V i < 2 ^ W :=
  Nat.mod_lt _ (by positivity)

theorem polyVal_lt (W : ℕ) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ W) :
    polyVal W f n < 2 ^ (W * n) := by
  induction n with
  | zero => simp [polyVal]
  | succ m ih =>
    rw [polyVal, Finset.sum_range_succ, ← polyVal]
    have hm : polyVal W f m < 2 ^ (W * m) := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfm : f m + 1 ≤ 2 ^ W := hf m (Nat.lt_succ_self m)
    have h1 : polyVal W f m + f m * 2 ^ (W * m) < (f m + 1) * 2 ^ (W * m) := by
      rw [add_mul, one_mul]; omega
    have h2 : (f m + 1) * 2 ^ (W * m) ≤ 2 ^ W * 2 ^ (W * m) :=
      Nat.mul_le_mul_right _ hfm
    have h3 : 2 ^ W * 2 ^ (W * m) = 2 ^ (W * (m + 1)) := by
      rw [← pow_add, Nat.mul_succ, Nat.add_comm]
    omega

theorem lane_polyVal (W : ℕ) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ W) :
    ∀ i < n, lane W (polyVal W f n) i = f i := by
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    unfold lane
    rw [polyVal, Finset.sum_range_succ, ← polyVal]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have hpow : 2 ^ (W * m) = 2 ^ (W * i) * 2 ^ (W * (m - i)) := by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hlt.le]
      have hdiv : (polyVal W f m + f m * 2 ^ (W * m)) / 2 ^ (W * i) =
          polyVal W f m / 2 ^ (W * i) + f m * 2 ^ (W * (m - i)) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (f m) (2 ^ (W * i)), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (by positivity)]
      have hdvd : 2 ^ W ∣ 2 ^ (W * (m - i)) :=
        Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_right W (Nat.sub_pos_of_lt hlt))
      rcases hdvd with ⟨q, hq⟩
      rw [hdiv, hq, ← Nat.mul_assoc, Nat.mul_comm (f m) (2 ^ W), Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i hlt
    · have hm : polyVal W f i < 2 ^ (W * i) :=
        polyVal_lt W f i (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hm, zero_add,
        Nat.mod_eq_of_lt (hf i (Nat.lt_succ_self i))]

theorem eq_polyVal_lane (W n V : ℕ) (hV : V < 2 ^ (W * n)) :
    V = polyVal W (lane W V) n := by
  induction n generalizing V with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hV
    simp [polyVal]; omega
  | succ m ih =>
    rw [polyVal, Finset.sum_range_succ, ← polyVal]
    have hpow : 2 ^ (W * (m + 1)) = 2 ^ W * 2 ^ (W * m) := by
      rw [← pow_add, Nat.mul_succ, Nat.add_comm]
    have hdiv_lt : V / 2 ^ (W * m) < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hV
    have hmod_lt : V % 2 ^ (W * m) < 2 ^ (W * m) := Nat.mod_lt _ (by positivity)
    have hlane_m : lane W V m = V / 2 ^ (W * m) := by
      unfold lane; exact Nat.mod_eq_of_lt hdiv_lt
    have hlanes : ∀ i < m, lane W (V % 2 ^ (W * m)) i = lane W V i := by
      intro i hi
      unfold lane
      have hp : 2 ^ (W * m) = 2 ^ (W * i) * 2 ^ (W * (m - i)) := by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hi.le]
      have hdvd : 2 ^ W ∣ 2 ^ (W * (m - i)) :=
        Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_right W (Nat.sub_pos_of_lt hi))
      set r := V % 2 ^ (W * m)
      set q := V / 2 ^ (W * m)
      have hdecomp : V = r + 2 ^ (W * i) * (q * 2 ^ (W * (m - i))) := by
        calc
          V = r + q * 2 ^ (W * m) := by
            rw [Nat.add_comm, Nat.mul_comm]; exact (Nat.div_add_mod V (2 ^ (W * m))).symm
          _ = r + q * (2 ^ (W * i) * 2 ^ (W * (m - i))) := by rw [hp]
          _ = r + 2 ^ (W * i) * (q * 2 ^ (W * (m - i))) := by ring
      conv_rhs => rw [hdecomp, Nat.add_mul_div_left _ _ (by positivity)]
      rcases hdvd with ⟨t, ht⟩
      rw [ht, ← Nat.mul_assoc, Nat.mul_comm q (2 ^ W), Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hsum_eq : polyVal W (lane W V) m = polyVal W (lane W (V % 2 ^ (W * m))) m :=
      Finset.sum_congr rfl fun i hi => by rw [hlanes i (Finset.mem_range.mp hi)]
    rw [hsum_eq, ← ih (V % 2 ^ (W * m)) hmod_lt, hlane_m]
    have := Nat.div_add_mod V (2 ^ (W * m))
    rw [Nat.mul_comm] at this
    omega

theorem testBit_polyVal (W : ℕ) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ W)
    {i b : ℕ} (hi : i < n) (hb : b < W) :
    (polyVal W f n).testBit (W * i + b) = (f i).testBit b := by
  have hl := lane_polyVal W f n hf i hi
  unfold lane at hl
  rw [← hl, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and, Nat.testBit_div_two_pow,
    Nat.add_comm]

theorem testBit_lane (W n V : ℕ) (hV : V < 2 ^ (W * n)) {i b : ℕ} (hi : i < n) (hb : b < W) :
    V.testBit (W * i + b) = (lane W V i).testBit b := by
  conv_lhs => rw [eq_polyVal_lane W n V hV]
  exact testBit_polyVal W (lane W V) n (fun j _ => lane_lt W V j) hi hb

/-! ### 3. O(1) Vector Addition, Scalar Multiply, & Cyclic Convolution -/

theorem polyVal_add (W : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    polyVal W f n + polyVal W g n = polyVal W (fun i => f i + g i) n := by
  unfold polyVal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem polyVal_mul_scalar (W c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    c * polyVal W f n = polyVal W (fun i => c * f i) n := by
  unfold polyVal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem lane_vecAdd (W n A B : ℕ) (hA : A < 2 ^ (W * n)) (hB : B < 2 ^ (W * n))
    (hsum : ∀ i < n, lane W A i + lane W B i < 2 ^ W) :
    A + B < 2 ^ (W * n) ∧ ∀ i < n, lane W (A + B) i = lane W A i + lane W B i := by
  have heq : A + B = polyVal W (fun i => lane W A i + lane W B i) n := by
    conv_lhs => rw [eq_polyVal_lane W n A hA, eq_polyVal_lane W n B hB]
    exact polyVal_add W _ _ n
  rw [heq]
  exact ⟨polyVal_lt W _ n hsum, lane_polyVal W _ n hsum⟩

theorem lane_vecScale (W n c V : ℕ) (hV : V < 2 ^ (W * n))
    (hprod : ∀ i < n, c * lane W V i < 2 ^ W) :
    c * V < 2 ^ (W * n) ∧ ∀ i < n, lane W (c * V) i = c * lane W V i := by
  have heq : c * V = polyVal W (fun i => c * lane W V i) n := by
    conv_lhs => rw [eq_polyVal_lane W n V hV]
    exact polyVal_mul_scalar W c _ n
  rw [heq]
  exact ⟨polyVal_lt W _ n hprod, lane_polyVal W _ n hprod⟩

/-- Raw polynomial convolution coefficient at degree `k`. -/
def linConv (f g : ℕ → ℕ) (P k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P, if i + j = k then f i * g j else 0

/-- Exact cyclic convolution coefficient modulo `P`: `∑_{i < P} f(i) * g((k + P - i) % P)`. -/
def cycConv (f g : ℕ → ℕ) (P k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range P, f i * g ((k + P - i) % P)

theorem polyVal_mul_eq_linConv (W : ℕ) (f g : ℕ → ℕ) (P : ℕ) :
    polyVal W f P * polyVal W g P = polyVal W (linConv f g P) (2 * P) := by
  unfold polyVal linConv
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range P, ∀ j ∈ Finset.range P,
      f i * 2 ^ (W * i) * (g j * 2 ^ (W * j)) =
        ∑ k ∈ Finset.range (2 * P), if i + j = k then (f i * g j) * 2 ^ (W * k) else 0 := by
    intro i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [Finset.sum_ite_eq (Finset.range (2 * P)) (i + j),
      if_pos (Finset.mem_range.mpr (by omega)), Nat.mul_add, pow_add]
    ring
  calc
    ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P, f i * 2 ^ (W * i) * (g j * 2 ^ (W * j))
      = ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P,
          ∑ k ∈ Finset.range (2 * P), if i + j = k then (f i * g j) * 2 ^ (W * k) else 0 :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h1 i hi j hj
    _ = ∑ i ∈ Finset.range P, ∑ k ∈ Finset.range (2 * P),
          ∑ j ∈ Finset.range P, if i + j = k then (f i * g j) * 2 ^ (W * k) else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.range (2 * P), ∑ i ∈ Finset.range P,
          ∑ j ∈ Finset.range P, if i + j = k then (f i * g j) * 2 ^ (W * k) else 0 :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range (2 * P),
          (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P, if i + j = k then f i * g j else 0) * 2 ^ (W * k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring

theorem linConv_add_shift_eq_cycConv (f g : ℕ → ℕ) (P k : ℕ) (hk : k < P) :
    linConv f g P k + linConv f g P (k + P) = cycConv f g P k := by
  unfold linConv cycConv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  by_cases hik : i ≤ k
  · have h1 : (∑ j ∈ Finset.range P, if i + j = k then f i * g j else 0) = f i * g (k - i) := by
      have hc : (∑ j ∈ Finset.range P, if i + j = k then f i * g j else 0) =
          ∑ j ∈ Finset.range P, if k - i = j then f i * g j else 0 :=
        Finset.sum_congr rfl fun j _ => by by_cases h : i + j = k <;> simp [h, show (k - i = j) ↔ (i + j = k) by omega]
      rw [hc, Finset.sum_ite_eq (Finset.range P) (k - i), if_pos (Finset.mem_range.mpr (by omega))]
    have h2 : (∑ j ∈ Finset.range P, if i + j = k + P then f i * g j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
    have hmod : (k + P - i) % P = k - i := by
      have : k + P - i = (k - i) + P := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, add_zero, hmod]
  · have h1 : (∑ j ∈ Finset.range P, if i + j = k then f i * g j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (by omega)
    have h2 : (∑ j ∈ Finset.range P, if i + j = k + P then f i * g j else 0) = f i * g (k + P - i) := by
      have hc : (∑ j ∈ Finset.range P, if i + j = k + P then f i * g j else 0) =
          ∑ j ∈ Finset.range P, if k + P - i = j then f i * g j else 0 :=
        Finset.sum_congr rfl fun j _ => by by_cases h : i + j = k + P <;> simp [h, show (k + P - i = j) ↔ (i + j = k + P) by omega]
      rw [hc, Finset.sum_ite_eq (Finset.range P) (k + P - i), if_pos (Finset.mem_range.mpr (by omega))]
    have hmod : (k + P - i) % P = k + P - i := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, zero_add, hmod]

/-- **O(1) GMP Cyclic Convolution Theorem**:
    If `K, V < 2^(W*P)` and every cyclic sum `< 2^W`, then a SINGLE GMP `Nat.mul` followed by
    `% 2^(W*P)` and `/ 2^(W*P)` computes the exact `P`-bin cyclic convolution across ALL `P` lanes! -/
def vecCycConv (W P K V : ℕ) : ℕ :=
  let B := 2 ^ (W * P)
  let R := K * V
  R % B + R / B

theorem vecCycConv_sound (W P K V : ℕ) (hK : K < 2 ^ (W * P)) (hV : V < 2 ^ (W * P))
    (hcyc : ∀ k < P, cycConv (lane W K) (lane W V) P k < 2 ^ W) :
    vecCycConv W P K V < 2 ^ (W * P) ∧
      ∀ k < P, lane W (vecCycConv W P K V) k = cycConv (lane W K) (lane W V) P k := by
  unfold vecCycConv
  dsimp only
  have hprod : K * V = polyVal W (linConv (lane W K) (lane W V) P) (2 * P) := by
    conv_lhs => rw [eq_polyVal_lane W P K hK, eq_polyVal_lane W P V hV]
    exact polyVal_mul_eq_linConv W _ _ P
  have hsplit : polyVal W (linConv (lane W K) (lane W V) P) (2 * P) =
      polyVal W (linConv (lane W K) (lane W V) P) P +
        polyVal W (fun k => linConv (lane W K) (lane W V) P (k + P)) P * 2 ^ (W * P) := by
    unfold polyVal
    rw [show 2 * P = P + P by omega, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm P k, Nat.mul_add, pow_add]; ring
  have hlo_lt : polyVal W (linConv (lane W K) (lane W V) P) P < 2 ^ (W * P) := by
    refine polyVal_lt W _ P fun k hk => ?_
    have hcs := hcyc k hk
    rw [← linConv_add_shift_eq_cycConv _ _ P k hk] at hcs
    omega
  rw [hprod, hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add,
    polyVal_add]
  have heq : polyVal W (fun k => linConv (lane W K) (lane W V) P k +
      linConv (lane W K) (lane W V) P (k + P)) P =
      polyVal W (cycConv (lane W K) (lane W V) P) P := by
    unfold polyVal
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [linConv_add_shift_eq_cycConv _ _ P k (Finset.mem_range.mp hk)]
  rw [heq]
  exact ⟨polyVal_lt W _ P hcyc, lane_polyVal W _ P hcyc⟩

/-! ### 4. O(1) SWAR Bitmask Checks (`vecSmallFast`, `vecLeFast`) & Upward Shift (`vecDivUpFast`) -/

def onesMask (W n : ℕ) : ℕ := polyVal W (fun _ => 1) n
def topMask (W n : ℕ) : ℕ := polyVal W (fun _ => 2 ^ (W - 1)) n
def hiMask (W K n : ℕ) : ℕ := polyVal W (fun _ => 2 ^ W - 2 ^ K) n
def loMask (W s n : ℕ) : ℕ := polyVal W (fun _ => 2 ^ (W - s) - 1) n
def roundMask (W s n : ℕ) : ℕ := (2 ^ s - 1) * onesMask W n

theorem testBit_two_pow_sub_two_pow {W K b : ℕ} (hKW : K ≤ W) (hbW : b < W) (hKb : K ≤ b) :
    (2 ^ W - 2 ^ K).testBit b = true := by
  have h1 : 2 ^ W - 2 ^ K = 2 ^ K * (2 ^ (W - K) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_add, Nat.add_sub_of_le hKW]
  rw [h1, show b = K + (b - K) by omega, Nat.testBit_eq_decide_div_mod_eq, pow_add,
    Nat.mul_div_mul_left _ _ (by positivity), ← Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

theorem lt_two_pow_of_testBit_false {x W K : ℕ} (hx : x < 2 ^ W) (_hKW : K ≤ W)
    (h : ∀ b, K ≤ b → b < W → x.testBit b = false) : x < 2 ^ K := by
  have hmod : x = x % 2 ^ K := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow]
    by_cases hbK : b < K
    · simp [hbK]
    · simp only [decide_eq_false hbK, Bool.false_and]
      by_cases hbW : b < W
      · exact h b (by omega) hbW
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hmod]
  exact Nat.mod_lt _ (by positivity)

/-- **O(1) All-Lanes Bound Check**: checks `V < 2^(W*n)` and `∀ i < n, lane W V i < 2^K` in ONE `&&&`! -/
def vecSmallFast (W K n V : ℕ) : Bool :=
  Nat.ble (V + 1) (2 ^ (W * n)) && Nat.beq (V &&& hiMask W K n) 0

theorem vecSmallFast_sound {W K n V : ℕ} (hKW : K ≤ W) (h : vecSmallFast W K n V = true) :
    V < 2 ^ (W * n) ∧ ∀ i < n, lane W V i < 2 ^ K := by
  unfold vecSmallFast at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  have hV : V < 2 ^ (W * n) := by omega
  refine ⟨hV, fun i hi => ?_⟩
  refine lt_two_pow_of_testBit_false (lane_lt W V i) hKW fun b hKb hbW => ?_
  have hm_lt : ∀ j < n, 2 ^ W - 2 ^ K < 2 ^ W := fun _ _ => by
    have h1 : 2 ^ K ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hKW
    have h2 : 0 < 2 ^ K := by positivity
    omega
  have hbit_m : (hiMask W K n).testBit (W * i + b) = true := by
    unfold hiMask
    rw [testBit_polyVal W _ n hm_lt hi hbW]
    exact testBit_two_pow_sub_two_pow hKW hbW hKb
  have hbit_and : (V &&& hiMask W K n).testBit (W * i + b) = false := by
    rw [h.2]; simp
  rw [Nat.testBit_and, hbit_m, Bool.and_true, testBit_lane W n V hV hi hbW] at hbit_and
  exact hbit_and

/-- **O(1) All-Lanes Inequality Check**: checks `∀ i < n, lane W A i ≤ lane W B i` in ONE `-` + `&&&`! -/
def vecLeFast (W n A B : ℕ) : Bool :=
  let tm := topMask W n
  let lim := 2 ^ (W * n)
  Nat.ble (A + 1) lim && Nat.ble (B + 1) lim &&
    Nat.beq (A &&& tm) 0 && Nat.beq (B &&& tm) 0 &&
    Nat.beq ((B + tm - A) &&& tm) tm

theorem vecLeFast_sound {W n A B : ℕ} (hW : 1 ≤ W) (h : vecLeFast W n A B = true) :
    A < 2 ^ (W * n) ∧ B < 2 ^ (W * n) ∧ ∀ i < n, lane W A i ≤ lane W B i := by
  unfold vecLeFast at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hA1, hB1⟩, hAt⟩, hBt⟩, hDt⟩ := h
  have hA : A < 2 ^ (W * n) := by omega
  have hB : B < 2 ^ (W * n) := by omega
  have htm_eq : topMask W n = hiMask W (W - 1) n := by
    unfold topMask hiMask polyVal
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
      rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hW]
    rw [hp, Nat.add_sub_cancel]
  have hAl : ∀ i < n, lane W A i < 2 ^ (W - 1) := by
    have hsm : vecSmallFast W (W - 1) n A = true := by
      unfold vecSmallFast
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, ← htm_eq]
      exact ⟨hA1, hAt⟩
    exact (vecSmallFast_sound (by omega) hsm).2
  have hBl : ∀ i < n, lane W B i < 2 ^ (W - 1) := by
    have hsm : vecSmallFast W (W - 1) n B = true := by
      unfold vecSmallFast
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, ← htm_eq]
      exact ⟨hB1, hBt⟩
    exact (vecSmallFast_sound (by omega) hsm).2
  let d : ℕ → ℕ := fun i => lane W B i + 2 ^ (W - 1) - lane W A i
  have hd_lt : ∀ i < n, d i < 2 ^ W := fun i hi => by
    have ha := hAl i hi
    have hb := hBl i hi
    have hp : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
      rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hW]
    dsimp only [d]; omega
  have hsub_eq : B + topMask W n - A = polyVal W d n := by
    have hadd : polyVal W d n + A = B + topMask W n := by
      conv_lhs => arg 2; rw [eq_polyVal_lane W n A hA]
      conv_rhs => arg 1; rw [eq_polyVal_lane W n B hB]
      rw [topMask, polyVal_add, polyVal_add]
      unfold polyVal
      refine Finset.sum_congr rfl fun i hi => ?_
      have ha := hAl i (Finset.mem_range.mp hi)
      dsimp only [d]; congr 1; omega
    omega
  refine ⟨hA, hB, fun i hi => ?_⟩
  have htm_bit : (topMask W n).testBit (W * i + (W - 1)) = true := by
    unfold topMask
    rw [testBit_polyVal W _ n (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)) hi (by omega)]
    simp
  have hD_bit : (polyVal W d n).testBit (W * i + (W - 1)) = true := by
    have := congrArg (fun x => x.testBit (W * i + (W - 1))) hDt
    rw [hsub_eq, Nat.testBit_and, htm_bit, Bool.and_true] at this
    exact this
  rw [testBit_polyVal W d n hd_lt hi (by omega)] at hD_bit
  have hge : 2 ^ (W - 1) ≤ d i := Nat.ge_two_pow_of_testBit hD_bit
  have ha := hAl i hi
  dsimp only [d] at hge
  omega

/-- **O(1) All-Lanes Upward Right-Shift (`⌈lane / 2^s⌉`)**:
    Shifts every lane right by `s` bits rounding UP using ONE `+` + ONE `/` + ONE `&&&`! -/
def vecDivUpFast (W s n V : ℕ) : ℕ :=
  ((V + roundMask W s n) / 2 ^ s) &&& loMask W s n

theorem vecDivUpFast_sound {W s n V : ℕ} (hsW : s ≤ W) (hV : V < 2 ^ (W * n))
    (hfit : ∀ i < n, lane W V i + (2 ^ s - 1) < 2 ^ W) :
    vecDivUpFast W s n V < 2 ^ (W * n) ∧
      ∀ i < n, lane W (vecDivUpFast W s n V) i = (lane W V i + (2 ^ s - 1)) / 2 ^ s := by
  have hlo_lt : loMask W s n < 2 ^ (W * n) := by
    refine polyVal_lt W _ n fun _ _ => ?_
    have h1 : 2 ^ (W - s) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 0 < 2 ^ (W - s) := by positivity
    omega
  have hres_lt : vecDivUpFast W s n V < 2 ^ (W * n) :=
    lt_of_le_of_lt (Nat.and_le_right) hlo_lt
  have hVr : V + roundMask W s n = polyVal W (fun j => lane W V j + (2 ^ s - 1)) n := by
    conv_lhs => arg 1; rw [eq_polyVal_lane W n V hV]
    rw [roundMask, onesMask, polyVal_mul_scalar, polyVal_add]
    unfold polyVal
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨hres_lt, fun i hi => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hbW : b < W
  · rw [← testBit_lane W n _ hres_lt hi hbW]
    unfold vecDivUpFast
    rw [Nat.testBit_and, Nat.testBit_div_two_pow]
    have hlm_fit : ∀ j < n, 2 ^ (W - s) - 1 < 2 ^ W := fun _ _ => by
      have h1 : 2 ^ (W - s) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 0 < 2 ^ (W - s) := by positivity
      omega
    rw [loMask, testBit_polyVal W _ n hlm_fit hi hbW, Nat.testBit_two_pow_sub_one]
    by_cases hbs : b < W - s
    · rw [decide_eq_true hbs, Bool.and_true, hVr,
        show W * i + b + s = W * i + (b + s) by omega,
        testBit_polyVal W _ n hfit hi (by omega), Nat.testBit_div_two_pow, Nat.add_comm]
    · rw [decide_eq_false hbs, Bool.and_false]
      symm
      apply Nat.testBit_lt_two_pow
      have hdiv : (lane W V i + (2 ^ s - 1)) / 2 ^ s < 2 ^ (W - s) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hsW]
        exact hfit i hi
      exact lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by decide) (by omega))
  · have h1 : lane W (vecDivUpFast W s n V) i < 2 ^ b :=
      lt_of_lt_of_le (lane_lt W _ i) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (lane W V i + (2 ^ s - 1)) / 2 ^ s < 2 ^ b := by
      have hd : (lane W V i + (2 ^ s - 1)) / 2 ^ s < 2 ^ (W - s) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hsW]
        exact hfit i hi
      exact lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-! ### 5. Exact Rational Fixed-Point Interpretation (`laneRat`) -/

/-- Rational value of lane `i` at fixed-point shift `S`: `lane W V i / 2^S`. -/
def laneRat (W S V i : ℕ) : ℚ := (lane W V i : ℚ) / (2 ^ S : ℚ)

theorem laneRat_nonneg (W S V i : ℕ) : 0 ≤ laneRat W S V i := by
  unfold laneRat; positivity

theorem laneRat_vecDivUpFast_ge {W s n S V : ℕ} (hsW : s ≤ W) (hV : V < 2 ^ (W * n))
    (hfit : ∀ i < n, lane W V i + (2 ^ s - 1) < 2 ^ W) {i : ℕ} (hi : i < n) :
    (lane W V i : ℚ) / (2 ^ (S + s) : ℚ) ≤ laneRat W S (vecDivUpFast W s n V) i := by
  unfold laneRat
  rw [(vecDivUpFast_sound hsW hV hfit).2 i hi]
  have hceil : lane W V i ≤ ((lane W V i + (2 ^ s - 1)) / 2 ^ s) * 2 ^ s := by
    have hmod := Nat.div_add_mod (lane W V i + (2 ^ s - 1)) (2 ^ s)
    have hmlt := Nat.mod_lt (lane W V i + (2 ^ s - 1)) (show 0 < 2 ^ s by positivity)
    rw [Nat.mul_comm] at hmod
    omega
  have hceilQ : (lane W V i : ℚ) ≤ (((lane W V i + (2 ^ s - 1)) / 2 ^ s : ℕ) : ℚ) * (2 ^ s : ℚ) := by
    exact_mod_cast hceil
  rw [pow_add]
  have h2S : (0 : ℚ) < (2 ^ S : ℚ) := by positivity
  have h2s : (0 : ℚ) < (2 ^ s : ℚ) := by positivity
  rw [div_le_div_iff₀ (mul_pos h2S h2s) h2S]
  have hm := mul_le_mul_of_nonneg_right hceilQ (le_of_lt h2S)
  linarith

#print axioms lane_polyVal
#print axioms vecCycConv_sound
#print axioms vecSmallFast_sound
#print axioms vecLeFast_sound
#print axioms vecDivUpFast_sound
#print axioms laneRat_vecDivUpFast_ge

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2PackedNat
