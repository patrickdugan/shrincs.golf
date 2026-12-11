import Std

/-!
# Compact WOTS: finite antichains and decoder capacity

This file uses only Lean's standard library. It proves finite combinatorial
statements, with no random-oracle, signature-security, or quantum claim.
`sumN` and the counting functions use natural-number arithmetic throughout.
-/

namespace CompactWots

/-- The sum of a function over `0, ..., n - 1`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

@[simp] theorem sumN_zero (n : Nat) : sumN (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih]

theorem sumN_add (f g : Nat → Nat) (n : Nat) :
    sumN (fun i => f i + g i) n = sumN f n + sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

theorem sumN_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumN_bound (f : Nat → Nat) (n r : Nat)
    (h : ∀ i, i < n → f i ≤ r) : sumN f n ≤ n * r := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    have hpre := ih (fun i hi => h i (by omega))
    have hlast := h n (by omega)
    simp only [sumN, Nat.succ_mul]
    omega

/-- A valid index occurs exactly once in a finite natural interval. -/
theorem sumN_delta (n c : Nat) (hc : c < n) :
    sumN (fun i => if c = i then 1 else 0) n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : c = n
    · subst c
      have hz : sumN (fun i => if n = i then 1 else 0) n = 0 := by
        rw [sumN_congr _ (fun _ => 0) n (by
          intro i hi
          simp [show n ≠ i by omega])]
        exact sumN_zero n
      simp [sumN, hz]
    · have hlt : c < n := by omega
      simp [sumN, heq, ih hlt]

/-- Coordinatewise advancement of equally many hash-chain positions. -/
inductive Forward : List Nat → List Nat → Prop where
  | nil : Forward [] []
  | cons {x y : Nat} {xs ys : List Nat} :
      x ≤ y → Forward xs ys → Forward (x :: xs) (y :: ys)

/-- Pointwise forward movement can only increase the sum of chain positions. -/
theorem sum_le_of_forward {xs ys : List Nat}
    (h : Forward xs ys) : xs.sum ≤ ys.sum := by
  induction h with
  | nil => simp
  | cons hxy htail ih => simp only [List.sum_cons]; omega

/-- Distinct words of the same sum cannot be related by forward-only chains. -/
theorem constant_sum_antichain {xs ys : List Nat}
    (h : Forward xs ys)
    (hs : xs.sum = ys.sum) : xs = ys := by
  revert hs
  induction h with
  | nil => intro _; rfl
  | @cons x y xs ys hxy htail ih =>
    intro hs
    have hpre := sum_le_of_forward htail
    simp only [List.sum_cons] at hs
    have hxyEq : x = y := by omega
    have htailEq : xs.sum = ys.sum := by omega
    subst y
    exact congrArg (List.cons x) (ih htailEq)

/-- The number of accepted inputs among the first `d` input labels. -/
def accepted (decode : Nat → Option Nat) (d : Nat) : Nat :=
  sumN (fun x => if (decode x).isSome then 1 else 0) d

/-- The size of one decoder fiber in the same finite input space. -/
def fiber (decode : Nat → Option Nat) (c d : Nat) : Nat :=
  sumN (fun x => if decode x = some c then 1 else 0) d

/-- Every valid decoder output contributes one unit to exactly one codeword. -/
theorem one_input_partition (decode : Nat → Option Nat) (n x : Nat)
    (valid : ∀ c, decode x = some c → c < n) :
    sumN (fun c => if decode x = some c then 1 else 0) n =
      if (decode x).isSome then 1 else 0 := by
  cases hx : decode x with
  | none => simp
  | some c =>
    have hc := valid c hx
    simpa [hx] using sumN_delta n c hc

/-- Counting by inputs and by codeword fibers yields the same integer. -/
theorem decoder_partition (decode : Nat → Option Nat) (n d : Nat)
    (valid : ∀ x, x < d → ∀ c, decode x = some c → c < n) :
    accepted decode d = sumN (fun c => fiber decode c d) n := by
  induction d with
  | zero => simp [accepted, fiber, sumN]
  | succ d ih =>
    have hp := ih (fun x hx c hc => valid x (by omega) c hc)
    have hx := one_input_partition decode n d (valid d (by omega))
    simp only [accepted, sumN] at hp ⊢
    have hsplit :
        sumN (fun c => fiber decode c (d + 1)) n =
          sumN (fun c => fiber decode c d) n +
            sumN (fun c => if decode d = some c then 1 else 0) n := by
      simpa only [fiber, sumN] using
        sumN_add (fun c => fiber decode c d)
          (fun c => if decode d = some c then 1 else 0) n
    rw [hsplit, ← hp, hx]

/-- If every accepted codeword has at most `r` preimages, at most `n*r`
input labels are accepted. Dividing by the input-space size gives the
acceptance/target-multiplicity tradeoff used in the accompanying report. -/
theorem decoder_capacity (decode : Nat → Option Nat) (n d r : Nat)
    (valid : ∀ x, x < d → ∀ c, decode x = some c → c < n)
    (cap : ∀ c, c < n → fiber decode c d ≤ r) :
    accepted decode d ≤ n * r := by
  rw [decoder_partition decode n d valid]
  exact sumN_bound (fun c => fiber decode c d) n r cap

/-- Canonical rejection accepts the first `n` ranks, each with one preimage. -/
def thresholdDecode (n x : Nat) : Option Nat :=
  if x < n then some x else none

theorem threshold_valid (n x c : Nat)
    (h : thresholdDecode n x = some c) : c < n := by
  unfold thresholdDecode at h
  split at h
  · cases h; assumption
  · contradiction

theorem threshold_fiber (n d c : Nat) (hc : c < n) (hn : n ≤ d) :
    fiber (thresholdDecode n) c d = 1 := by
  have heq : ∀ x, x < d →
      (if thresholdDecode n x = some c then 1 else 0) =
      (if c = x then 1 else 0) := by
    intro x _
    by_cases hxc : x = c
    · subst x; simp [thresholdDecode, hc]
    · by_cases hxn : x < n <;> simp [thresholdDecode, hxn, hxc, Ne.symm hxc]
  rw [fiber, sumN_congr _ _ d heq]
  exact sumN_delta d c (by omega)

theorem sumN_one (n : Nat) : sumN (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih]

/-- The threshold construction attains capacity exactly whenever `n ≤ d`. -/
theorem threshold_capacity_exact (n d : Nat) (hn : n ≤ d) :
    accepted (thresholdDecode n) d = n := by
  rw [decoder_partition (thresholdDecode n) n d
    (fun x _ c h => threshold_valid n x c h)]
  rw [sumN_congr _ (fun _ => 1) n
    (fun c hc => threshold_fiber n d c hc hn)]
  exact sumN_one n

/-- A specified wire model: 16-byte chain nodes, 16-byte randomizer,
4-byte metadata, and a height-`h` path of 16-byte tree nodes. -/
def wireBytes (chains height : Nat) : Nat := 16 * chains + 20 + 16 * height

theorem wire_20_16_slots : wireBytes 20 4 = 404 := by decide
theorem wire_20_64_slots : wireBytes 20 6 = 436 := by decide
theorem wire_baseline_16_slots : wireBytes 32 4 = 596 := by decide

/-! ## Arithmetic evaluation of coefficient certificates

The next definitions evaluate the usual finite inclusion-exclusion expression.
This file checks that expression's integer values. The combinatorial identity
relating this expression to the number of bounded compositions is established
in the mathematical report and independently checked by Python dynamic
programming; it is not a theorem of this Lean module.
-/

/-- Multiplicative integer recurrence used to evaluate binomial coefficients.
Its equivalence to a library binomial function is outside this module. -/
def binomEval (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => binomEval n k * (n - k) / (k + 1)

def formulaPositive (chains radix total : Nat) : Nat :=
  sumN (fun j => if j % 2 = 0 then
    binomEval chains j * binomEval (total - j * radix + chains - 1) (chains - 1)
    else 0) (total / radix + 1)

def formulaNegative (chains radix total : Nat) : Nat :=
  sumN (fun j => if j % 2 = 1 then
    binomEval chains j * binomEval (total - j * radix + chains - 1) (chains - 1)
    else 0) (total / radix + 1)

def baselineCount : Nat := 5181241160064611531897369560287267312
def compactCount : Nat := 5182193840560693000439807710448615436

theorem baseline_formula_evaluation :
    formulaPositive 32 16 240 = formulaNegative 32 16 240 + baselineCount := by
  decide +kernel

theorem compact_formula_evaluation :
    formulaPositive 20 92 835 = formulaNegative 20 92 835 + compactCount := by
  decide +kernel

theorem golf_formula_evaluation :
    formulaPositive 20 66 512 = formulaNegative 20 66 512 +
      3148639499728924396265436476982465 := by
  decide +kernel

theorem radix64_formula_evaluation :
    formulaPositive 20 64 577 = formulaNegative 20 64 577 +
      5215408622483656050167983071332760 := by
  decide +kernel

theorem compact_capacity_at_least_baseline : baselineCount ≤ compactCount := by
  decide +kernel

/-- With a 128-bit uniform digest and an injective accepted-rank decoder,
this arithmetic inequality implies expected grind work at most 66 trials. -/
theorem compact_grinding_at_most_66 : 2 ^ 128 ≤ 66 * compactCount := by
  decide +kernel

#print axioms baseline_formula_evaluation
#print axioms compact_formula_evaluation
#print axioms golf_formula_evaluation
#print axioms radix64_formula_evaluation
#print axioms compact_capacity_at_least_baseline
#print axioms compact_grinding_at_most_66
#print axioms constant_sum_antichain
#print axioms decoder_partition
#print axioms decoder_capacity
#print axioms threshold_fiber
#print axioms threshold_capacity_exact
#print axioms wire_20_16_slots

end CompactWots
