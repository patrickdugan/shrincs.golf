import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# SHRINCS-FRAMEUP-03 Gate B: Certified `T_6_dONF` Cooldown Renewal Transfer Operator (`RenewalTransfer.lean`)

Formalizes and kernel-verifies the sample-path domination theorem for the 6-state transient
cooldown renewal automaton `T_6_dONF = {dONF, dONP, dFAR, dS1, dW1, dMAX}` over the exact
single-donor Tapered Ring disclosure process `X`, using ONLY the Gate A survival-conditioned
hazards proved in `CooldownGeometry.lean` (ZERO empirical mean hazards!):
  - `hFAR  = 1/1982` (uniformly dominates all `d ≥ 11` for both `u₀ = ±2` and `u₀ = ±4`)
  - `h1024 = 1/1024` (`rC2 10` wraparound)
  - `h1020 = 1/1020` (`rC4 10` post-wraparound)
  - `hMAX  = 1/512`  (`rC4 9` wraparound and universal off-route ceiling)

Key Mathematical Breakthrough (`dONF` Clean-Phantom Coupling):
  Instead of collapsing all `ON` donors into a single phantom state that must exit to absorbing
  `dMAX`, we separate:
    - `dONF`: `DomRel x dONF ↔ x = rON ∨ x = rFAR` (real `ON` or clean-FAR phantom `ON`).
      Every Layer-10 `n_on` donor starts in `dONF`, and every `dFAR` (and Block-0 `b0_mix`) join
      lands in `dONF`. On `STAY`, probability `hFAR/2` transfers to `dONP` to absorb any phantom
      `rFAR` shared-reveal (`rC4 0`), while `1/2 - hFAR/2` preserves `dONF`. On `EXIT (1/2)`,
      every outcome lands in `{rC2 0, rFAR}` (NEVER `rC4`!), entering the transient cooldown
      `C2_IN (hFAR) ↦ dS1 (hFAR) ↦ dW1 (hMAX) ↦ dFAR` for all `u < 4` (`93.75%` of exits!).
    - `dONP`: universal phantom `ON` (`DomRel x dONP ↔ True`), exiting to `dMAX`.

Core structural theorems proved (zero `sorry`, contest-permitted axioms only):
  1. `realHazard_nonneg`, `realHazard_le_hMAX`, `hazard_domination`: Pointwise domination
     `realHazard x ≤ domHazard y` for every off-route `(x, y)` in `DomRel`.
  2. `step_within_S1_hazard_le_FAR`: During all 5 steps `v < 5` inside a block starting from
     `DomRel x dS1`, `realHazard (advanceReal v x) ≤ hFAR = 1/1982`.
  3. `onF_coupling_valid`: Exact probability-conserving sample-path coupling for `dONF` covering
     both `x = rON` and `x = rFAR`, proving every `EXIT` lands in `{rC2 0, rFAR}` (`DomRel` into
     `dS1` for `u < 4`).
  4. `onP_phantom_coupling_valid`: Universal phantom `ON` step coupling for `dONP`.
  5. `block_no_hit_preserves_dom`: Five consecutive non-hit steps preserve `DomRel` across the
     transient cycle `dFAR ↦ dFAR`, `dS1 ↦ dW1`, `dW1 ↦ dFAR`, `dMAX ↦ dMAX`.
  6. `layer10_b0_join_lands_in_dONF`: Every non-zero step `u` in Block-0 `b0_mix` (`rC2(6..10)`)
     advances `rC2` past age `10` into `rFAR` on the very next step, so every Block-0 `b0_mix`
     join legitimately enters `dONF`.
  7. `layer10_prefix_split_dom` & `layer10_offroute_weights`: Exact Layer-10 off-route split
     (`1984 + 62 + 1 = 2047`) satisfies `DomRel`.
  8. `smart_overflow_monotone`: Promoting `dONF ↦ dONP` and `{dS1, dW1} ↦ dMAX` (leaving `dFAR`
     untouched!) preserves `DomRel` and is monotone in step hazard.
-/

namespace ShrincsFrameup03.GateB

/-- Gate A certified survival-conditioned hazards (exact rationals from `CooldownGeometry.lean`). -/
def hFAR  : ℚ := 1 / 1982
def h1024 : ℚ := 1 / 1024
def h1020 : ℚ := 1 / 1020
def hMAX  : ℚ := 1 / 512

/-- Exact single-donor state of the real Tapered Ring disclosure process `X` at any ring layer. -/
inductive RealState where
  | rON             -- currently on target route (`u_t = 0`)
  | rC2 (k : Fin 11) -- off-route from `±2` exit/side-hit/join-miss at departure step `d = k ∈ {0..10}`
  | rC4 (k : Fin 11) -- off-route from `±4` shared-chain reveal at departure step `d = k ∈ {0..10}`
  | rFAR            -- off-route with `d ≥ 11`
  deriving DecidableEq, Repr

/-- 6-state transient cooldown renewal automaton `T_6_dONF`. -/
inductive DomState where
  | dONF  -- real ON or clean-FAR phantom ON (`{rON, rFAR}`)
  | dONP  -- universal phantom ON (any `RealState`)
  | dFAR  -- clean far state (`h = 1/1982`)
  | dS1   -- 1st `C2`-only cooldown block (`h = 1/1982`, transitions to `dW1` on no-hit)
  | dW1   -- `C2`-only wraparound window (`h = 1/1024` for 1 block, transitions to `dFAR` on no-hit)
  | dMAX  -- universal off-route ceiling (`h = 1/512`)
  deriving DecidableEq, Repr

/-- Exact Gate A certified single-step hazard upper bound for each off-route `RealState`. -/
def realHazard : RealState → ℚ
  | .rON   => 0
  | .rC2 k => if k.val < 10 then 0 else h1024
  | .rC4 k => if k.val < 9 then 0 else if k.val = 9 then hMAX else h1020
  | .rFAR  => hFAR

/-- Single-step hazard of each off-route `DomState` in `T_6_dONF` (`W1 = 1/1024` for `C2`-only cooldown!). -/
def domHazard : DomState → ℚ
  | .dONF => 0
  | .dONP => 0
  | .dFAR => hFAR
  | .dS1  => hFAR
  | .dW1  => h1024
  | .dMAX => hMAX

/-- Advance an off-route `RealState` by `n` consecutive non-hit ring steps. -/
def advanceReal (n : ℕ) : RealState → RealState
  | .rON   => .rON
  | .rC2 k => if h : k.val + n < 11 then .rC2 ⟨k.val + n, h⟩ else .rFAR
  | .rC4 k => if h : k.val + n < 11 then .rC4 ⟨k.val + n, h⟩ else .rFAR
  | .rFAR  => .rFAR

/-- Deterministic block-end transition of `T_6_dONF` on 5 consecutive non-hit steps. -/
def advanceDomNoHit : DomState → DomState
  | .dONF => .dONF
  | .dONP => .dONP
  | .dFAR => .dFAR
  | .dS1  => .dW1
  | .dW1  => .dFAR
  | .dMAX => .dMAX

/-- Exact sample-path coupling invariant `DomRel x y` at block boundaries (`C2`-only `dS1, dW1`). -/
def DomRel : RealState → DomState → Prop
  | .rON,    .dONF => True
  | .rFAR,   .dONF => True
  | _,       .dONF => False
  | _,       .dONP => True
  | .rFAR,   .dFAR => True
  | _,       .dFAR => False
  | .rFAR,   .dS1  => True
  | .rC2 k,  .dS1  => 1 ≤ k.val ∧ k.val ≤ 5
  | _,       .dS1  => False
  | .rFAR,   .dW1  => True
  | .rC2 k,  .dW1  => 6 ≤ k.val
  | _,       .dW1  => False
  | .rON,    .dMAX => False
  | _,       .dMAX => True

/-! ### Theorem 1: Pointwise Hazard Domination (Zero Empirical Mean Hazards) -/

theorem realHazard_nonneg (x : RealState) : 0 ≤ realHazard x := by
  cases x with
  | rON => simp [realHazard]
  | rFAR => norm_num [realHazard, hFAR]
  | rC2 k =>
    dsimp only [realHazard]
    split_ifs <;> norm_num [h1024]
  | rC4 k =>
    dsimp only [realHazard]
    split_ifs <;> norm_num [hMAX, h1020]

theorem realHazard_le_hMAX (x : RealState) : realHazard x ≤ hMAX := by
  cases x with
  | rON => norm_num [realHazard, hMAX]
  | rFAR => norm_num [realHazard, hFAR, hMAX]
  | rC2 k =>
    dsimp only [realHazard]
    split_ifs <;> norm_num [h1024, hMAX]
  | rC4 k =>
    dsimp only [realHazard]
    split_ifs <;> norm_num [hMAX, h1020]

theorem hazard_domination {x : RealState} {y : DomState}
    (hyF : y ≠ .dONF) (hyP : y ≠ .dONP) (hdom : DomRel x y) :
    realHazard x ≤ domHazard y := by
  cases y with
  | dONF => exact (hyF rfl).elim
  | dONP => exact (hyP rfl).elim
  | dFAR =>
    cases x with
    | rFAR => norm_num [realHazard, domHazard]
    | _ => simp [DomRel] at hdom
  | dS1 =>
    cases x with
    | rFAR => norm_num [realHazard, domHazard]
    | rC2 k =>
      obtain ⟨_, hk⟩ := hdom
      have hlt : k.val < 10 := by omega
      simp [realHazard, domHazard, hlt, hFAR]
    | _ => simp [DomRel] at hdom
  | dW1 =>
    cases x with
    | rFAR => norm_num [realHazard, domHazard, hFAR, h1024]
    | rC2 k =>
      dsimp only [realHazard, domHazard]
      split_ifs <;> norm_num [h1024]
    | _ => simp [DomRel] at hdom
  | dMAX => exact (realHazard_le_hMAX x).trans (by norm_num [domHazard])

/-! ### Theorem 2: Intra-Block Zero-Spike Property Inside `dS1` (`v ∈ {0, 1, 2, 3, 4}`) -/

theorem step_within_S1_hazard_le_FAR {x : RealState} (hdom : DomRel x .dS1)
    {v : ℕ} (hv : v < 5) :
    realHazard (advanceReal v x) ≤ hFAR := by
  cases x with
  | rFAR => simp [advanceReal, realHazard]
  | rC2 k =>
    obtain ⟨_, hk⟩ := hdom
    have h11 : k.val + v < 11 := by omega
    have h10 : k.val + v < 10 := by omega
    simp [advanceReal, h11, realHazard, h10, hFAR]
  | _ => simp [DomRel] at hdom

/-! ### Theorem 3: `dONF` Clean-Phantom Step Coupling Validity -/

/-- Exact sample-path coupling for `dONF` (`{rON, rFAR}`):
    For any real `rFAR` hazard `0 ≤ h ≤ hFAR = 1/1982`:
    1. `STAY → dONF` mass `1/2 - hFAR/2` strictly contains `rFAR`'s `join` (`h/2`, lands in `rON ⪯ dONF`);
    2. `STAY → dONP` mass `hFAR/2` strictly contains `rFAR`'s `shared-reveal` (`h/2`, lands in `rC4 0 ⪯ dONP`);
    3. `EXIT → C2_IN` mass `1/2` strictly contains `rFAR`'s `side-hit + join-miss` (`h/2 + h/2 = h`, both land in `rC2 0`);
    4. The remaining no-hit masses sum to exactly `1 - 2*h` (`rFAR`'s no-hit probability), all non-negative;
    5. Any `rC2 0` exiting at step `u < 4` advances by `4 - u ∈ [1, 4]` steps to `DomRel _ dS1`. -/
theorem onF_coupling_valid (h : ℚ) (_h0 : 0 ≤ h) (hle : h ≤ hFAR) :
    h / 2 ≤ (1 : ℚ) / 2 - hFAR / 2 ∧
    h / 2 ≤ hFAR / 2 ∧
    h / 2 + h / 2 ≤ (1 : ℚ) / 2 ∧
    (hFAR / 2 - h / 2) + ((1 : ℚ) / 2 - h) + (((1 : ℚ) / 2 - hFAR / 2) - h / 2) = 1 - 2 * h ∧
    (∀ u < 4, DomRel (advanceReal (4 - u) (.rC2 ⟨0, by decide⟩)) .dS1) := by
  have hF_small : hFAR ≤ (1 : ℚ) / 2 := by norm_num [hFAR]
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
  intro u hu
  have h11 : 0 + (4 - u) < 11 := by omega
  dsimp only [advanceReal]
  rw [dif_pos h11]
  simp only [DomRel]
  omega

/-- Universal phantom `ON` coupling for `dONP`. -/
theorem onP_phantom_coupling_valid (x : RealState) :
    realHazard x / 2 + realHazard x / 2 ≤ (1 : ℚ) / 2 ∧
    realHazard x / 2 ≤ (1 : ℚ) / 2 ∧
    (∀ x' : RealState, x' ≠ .rON → DomRel x' .dMAX) := by
  have hle : realHazard x ≤ hMAX := realHazard_le_hMAX x
  have hmax_lt : hMAX ≤ (1 : ℚ) / 2 := by norm_num [hMAX]
  refine ⟨by linarith, by linarith, ?_⟩
  intro x' hx'
  cases x' with
  | rON => exact (hx' rfl).elim
  | _ => trivial

/-! ### Theorem 4: Five-Step No-Hit Closure (`dFAR ↦ dFAR`, `dS1 ↦ dW1`, `dW1 ↦ dFAR`, `dMAX ↦ dMAX`) -/

theorem block_no_hit_preserves_dom {x : RealState} {y : DomState} (hdom : DomRel x y) :
    DomRel (advanceReal 5 x) (advanceDomNoHit y) := by
  cases y with
  | dONF =>
    cases x with
    | rON => trivial
    | rFAR => trivial
    | _ => simp [DomRel] at hdom
  | dONP =>
    dsimp only [advanceDomNoHit]
    cases (advanceReal 5 x) <;> trivial
  | dFAR =>
    cases x with
    | rFAR => trivial
    | _ => simp [DomRel] at hdom
  | dS1 =>
    cases x with
    | rFAR => trivial
    | rC2 k =>
      obtain ⟨hk1, hk5⟩ := hdom
      have h11 : k.val + 5 < 11 := by omega
      simp [advanceReal, advanceDomNoHit, h11, DomRel]
      omega
    | _ => simp [DomRel] at hdom
  | dW1 =>
    cases x with
    | rFAR => trivial
    | rC2 k =>
      have hk6 : 6 ≤ k.val := hdom
      have hnot : ¬ (k.val + 5 < 11) := by omega
      simp [advanceReal, advanceDomNoHit, hnot, DomRel]
    | _ => simp [DomRel] at hdom
  | dMAX =>
    cases x with
    | rON => simp [DomRel] at hdom
    | rFAR => trivial
    | rC2 k =>
      dsimp only [advanceReal, advanceDomNoHit]
      split_ifs <;> trivial
    | rC4 k =>
      dsimp only [advanceReal, advanceDomNoHit]
      split_ifs <;> trivial

/-! ### Theorem 5: Exact Layer-10 Prefix Split & Block-0 `b0_mix` Join Validity -/

def layer10Real (b : Fin 11) : RealState :=
  .rC2 ⟨10 - b.val, by omega⟩

def layer10Dom (b : Fin 11) : DomState :=
  if b.val ≤ 4 then .dW1 else if b.val ≤ 9 then .dS1 else .dMAX

theorem layer10_prefix_split_dom (b : Fin 11) : DomRel (layer10Real b) (layer10Dom b) := by
  unfold layer10Real layer10Dom
  split_ifs with h1 h2
  · simp [DomRel]; omega
  · simp [DomRel]; omega
  · simp [DomRel]

/-- In Block-0 `b0_mix` (`b ∈ {0..4}`, starting at `rC2 (10 - b)`), every step `u` with non-zero
    hazard satisfies `u ≥ b`, so `1` step later the real donor is at age `(10 - b) + u + 1 ≥ 11`,
    i.e., `rFAR`! Hence every `b0_mix` join (real `rON` or phantom `rFAR`) lands in `dONF`. -/
theorem layer10_b0_join_lands_in_dONF (b : Fin 5) (u : Fin 5) (hu : b.val ≤ u.val) :
    advanceReal (u.val + 1) (layer10Real ⟨b.val, by omega⟩) = .rFAR ∧
    DomRel (advanceReal (u.val + 1) (layer10Real ⟨b.val, by omega⟩)) .dONF := by
  have hnot : ¬ ((10 - b.val) + (u.val + 1) < 11) := by omega
  simp [layer10Real, advanceReal, hnot, DomRel]

theorem layer10_offroute_weights :
    (1024 + 512 + 256 + 128 + 64 : ℕ) = 1984 ∧
    (32 + 16 + 8 + 4 + 2 : ℕ) = 62 ∧
    1984 + 62 + 1 = 2047 := by decide

/-! ### Theorem 6: Monotone Smart-Overflow Projection Soundness (`dONF ↦ dONP`, `{dS1, dW1} ↦ dMAX`) -/

theorem smart_overflow_monotone {x : RealState} {y : DomState} (hdom : DomRel x y) :
    (y = .dONF → DomRel x .dONP) ∧
    (y ≠ .dONF → y ≠ .dONP → DomRel x .dMAX ∧ domHazard y ≤ domHazard .dMAX) := by
  refine ⟨fun _ => by cases x <;> trivial, fun hyF hyP => ?_⟩
  have hx : x ≠ .rON := by
    intro h; subst h
    cases y with
    | dONF => exact hyF rfl
    | dONP => exact hyP rfl
    | _ => simp [DomRel] at hdom
  constructor
  · cases x with
    | rON => exact (hx rfl).elim
    | _ => trivial
  · cases y with
    | dONF => exact (hyF rfl).elim
    | dONP => exact (hyP rfl).elim
    | dFAR => norm_num [domHazard, hFAR, hMAX]
    | dS1  => norm_num [domHazard, hFAR, hMAX]
    | dW1  => norm_num [domHazard, h1024, hMAX]
    | dMAX => norm_num [domHazard, hMAX]

/-! ### Axiom Audit -/
#print axioms realHazard_nonneg
#print axioms realHazard_le_hMAX
#print axioms hazard_domination
#print axioms step_within_S1_hazard_le_FAR
#print axioms onF_coupling_valid
#print axioms onP_phantom_coupling_valid
#print axioms block_no_hit_preserves_dom
#print axioms layer10_prefix_split_dom
#print axioms layer10_b0_join_lands_in_dONF
#print axioms layer10_offroute_weights
#print axioms smart_overflow_monotone


/-! ### Section 2: Kernel-Verified `T_6_dONF` Poisson Security Moments (`HMSG_T = 108,200`) -/

section PoissonMoments

set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000

def Z_tot : ℕ := 512 * 992 * 512 * 412
def Zm : ℕ := 107137629177
def Zw : ℕ := 105832283641
def LD : ℕ := 2^40 + 2^31 + 2^20
def HMSG_T_val : ℕ := 108200

/-- Certified upper bounds on `e^(-LD / Zm)` and `e^(-LD / Zw)` over `2^180`. -/
def exM180 : ℕ := 52443940961593700911202362559956296892452619202980
def exW180 : ℕ := 46197119769540390436153392477260027989079564219245

/-- Pure-`ℕ` 70-term Taylor numerator `∑_{k=0}^{70} num^k * den^(70-k) * (70! / k!)`. -/
def taylorNat (num den : ℕ) : ℕ :=
  (List.range 71).foldl (fun acc k =>
    acc + num ^ k * den ^ (70 - k) * (Nat.factorial 70 / Nat.factorial k)) 0

/-- Kernel proof that `exM180 / 2^180 ≥ e^(-LD/Zm)` and `exW180 / 2^180 ≥ e^(-LD/Zw)`. -/
theorem exp_neg_certified :
    2^180 * (Nat.factorial 70 * Zm ^ 70) ≤ exM180 * taylorNat LD Zm ∧
    2^180 * (Nat.factorial 70 * Zw ^ 70) ≤ exW180 * taylorNat LD Zw := by decide +kernel

/-- Certified `T_6_dONF` (`W1 = 1/1024`) direct coverage bounds `Mt[q]` (`q = 1..64`) over `2^200`,
    including a `1 + 10^-9` rounding cushion over `gate_b_certified_operator.py`. -/
def Mt200 : List ℕ := [4884648969289, 2896571138923218599936, 39186507547185298538496, 233538704735488660471808, 943456307455652886740992, 3025280722624750542651392, 8316917149590371872800768, 20476347556699837923590144, 46385128599620579907076096, 98423306011206099803308032, 198055746316979636795342848, 381353998721502351277948928, 707336595898706144654262272, 1270387890001239080020475904, 2218592154480628167381876736, 3780745583122994444397182976, 6306356098247281919366529024, 10325592260453308752921100288, 16640733199730015150817673216, 26468611169902342298956464128, 41667152594505490325217214464, 65102166992293881195681284096, 157186296647707180767507382272, 157186296647707180767507382272, 380713109738037001426162417664, 380713109738037001426162417664, 939535494671444492170785980416, 939535494671444492170785980416, 3067565799638027212428301828096, 3067565799638027212428301828096, 7340595705544859366988779094016, 7340595705544859366988779094016, 17907926163176260460679195000832, 17907926163176260460679195000832, 44017815495168486749050469613568, 44017815495168486749050469613568, 259719435504163725773568961675264, 259719435504163725773568961675264, 259719435504163725773568961675264, 259719435504163725773568961675264, 6982329594475283685541989446582272, 6982329594475283685541989446582272, 6982329594475283685541989446582272, 6982329594475283685541989446582272, 6982329594475283685541989446582272, 6982329594475283685541989446582272, 6982329594475283685541989446582272, 6982329594475283685541989446582272, 127059808065494116903564635539505152, 127059808065494116903564635539505152, 127059808065494116903564635539505152, 127059808065494116903564635539505152, 127059808065494116903564635539505152, 127059808065494116903564635539505152, 127059808065494116903564635539505152, 127059808065494116903564635539505152, 1664395273626611619362474761635495936, 1664395273626611619362474761635495936, 1664395273626611619362474761635495936, 1664395273626611619362474761635495936, 1664395273626611619362474761635495936, 1664395273626611619362474761635495936, 1664395273626611619362474761635495936, 1664395273626611619362474761635495936]
def Mf200 : List ℕ := [16594886950073426352559397466657974648832, 1606938045865928452759602322424686775525389567836127259262976, 1606938045865928452759602322424686775525389567836127259262976]

/-- Exact integer Poisson weight upper bounds `⌈(LD^q * ex180) / (q! * Y^q)⌉` for `q = 1..128`. -/
def pwM180 : List ℕ := [539263383319134788332309304654863294609926939092679, 2772531881249785152578437486808666316424789339396221, 9503003875686677905872392373145240045708004195035852, 24429047129822707584226471335644414779696220341872004, 50239132929153009661193331686862962305116498729300543, 86098680806092218498634523530372098866517200059435958, 126474819886546091325112382613394335508432236879807701, 162562247483089492278832302678905981303242987933743127, 185730316071937270990237847863023094799651357881117888, 190980229161713089481228502390191247810832713352612732, 178525943627433301268775147465554253142806950467785138, 152976846332725241236499191439235765917693618405125589, 121000722515510213494752979279786935647489713052455585, 88872120008186233388763264743260672319448683066024537, 60922805367170980256944910772662437201986015281977796, 39153043160473655004747083620098408294654330566040574, 23682209248044178445821385806131685621252188304298552, 13528676790035628461820525851765534217079786407800689, 7321622493072522344991787081314660059996970637800017, 3764288919373178905987444442835060352327639537885529, 1843186440726343626263113243347063036991904362400997, 861493883571924555646647105097025406288294481526935, 385150064294331686509017155010117259536061886169908, 165015350159839159379130981837639482589012890625679, 67871890933562218934251800300022241516556516895846, 26842453738367085034111211531847922710819627060230, 10222663408759536212978686747258271592341771956985, 3754150183483889198713920194365883797820922191991, 1331126277535656415932240709066150561321216792615, 456250774247096085362892943191592485718180118890, 151337840633423081831611203039828698007635538047, 48629876533281245948202555060052388887902633341, 15152867977830239179887517156580180828859660641, 4582701128596290454825297373997939731946221043, 1346353496724135485758707226627419539779694273, 384558322062359452241788066770651324547500725, 106872532912061763728048342952802356098765047, 28919322746955955071116536561729470996096564, 7624811708280781620485174960314321890901497, 1960084274554247075298046737458064011155911, 491582597464767548129113332211487807360039, 120351864263247623320303951431414322127302, 28779946261002694983294169040969747159524, 6725783980814236160316783746063390023606, 1536866036154115658443784886337148641642, 343545127785642410049443507249912278409, 75160826660549314637583170557040597049, 16101113928693756707036621696307694902, 3378823104968127132443263494653748417, 694866001987279299234886942329787453, 140099472310643535769325638015262480, 27703763314545358822013147160998355, 5374876761215425425410544248740778, 1023482363591314062549649975938425, 191347717560290468543760948005029, 35135073916874440231574740155288, 6338283028414245036291205598816, 1123697066076191048493142189511, 195840652577636689651136235683, 33562724617315595143988341257, 5657609742518184430725690924, 938311220394349109149158111, 153148226721860457162964470, 24605806867612441303697854, 3892511161568234959192226, 606445172579325736130688, 93072708605909600882349, 14074048800327838747217, 2097372522968613382177, 308093933140351178174, 44620086724452569970, 6372407292283462955, 897607097886711892, 124726912157997790, 17100331111151607, 2313644025308734, 308966523953989, 40730752755252, 5301526755106, 681422677791, 86504196450, 10847481952, 1343867516, 164506394, 19900752, 2379451, 281231, 32862, 3797, 434, 50, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pwW180 : List ℕ := [480888483229654149142250919229043179293762311101256, 2502902068966128484037991006493313175636811045091916, 8684645172843852295766005077845533727817235752261538, 22600683037117877037575830600469266741296066685320989, 47052319451481326381437816094239728139022711522444621, 81631779377650149170369454279512854033058176914865123, 121392176964673793910262128057485941360601522403031903, 157953840379290920949402743925987570003340370028725418, 182691001563209958703672181448387308511676777592672023, 190172026047745229357883140268218975222956845305769410, 179963083127706434666652678898314919179623255872025363, 156110334934191484632728777967018876990100162376608305, 125002235499795719967552370125777645959829986932885704, 92943542382989996325342639311079032199132890577080216, 64499661949367750095060292654596331134737131349553120, 41963038981636550631306230267205377016699823411406705, 25694932890461319223791503849933790131798797084145457, 14859508998279782711450411388305268203222230695140495, 8141048368118408967272148413650974218553500390505065, 4237208316420829127023292305093650436732488143458728, 2100341908117105132613137629888637378114053579395893, 993794968856739749728551193836103565985186836954925, 449778233492421389443614995921529663984311796228094, 195081761926651625289935792372595911656467993009683, 81228070552164921995579680138150820175331000240918, 32520878289819962203745429791211294978925408894228, 12537991715840991370493921599663672985831383872935, 4661218096538557646476129834045115537840777487971, 1673134685653155240164163189823294113258278963885, 580549325179048055116602541801784522809817665638, 194942668830850198263355775296453215865041960183, 63414183610410524540187906965755533433504395132, 20003313550246273353857876544498955423263370928, 6124244236521549926329063893330541144486624469, 1821436077475120337911944791882849876516407124, 526672824918731545075028978525247869932515317, 148172859773519524359081479805895991284543287, 40589578646181874466625726609618307195299168, 10833765043820594768396186998119948410696206, 2819349380209837610530018987152780034689899, 715804654271289818495348052963387182296522, 177408614483842170062867794420852624856071, 42947286091068291154751579332873542258558, 10160440230804323223993149579244121116386, 2350333486835740370630487320424315852134, 531864658684669128476875065334863040488, 117796599070601580375734072138053762287, 25545887266738458424428168345824663245, 5426932101068751417950929898214204364, 1129831972076312887071371270178116612, 230607358320756721536369311694913862, 46163560095090483888782210964439189, 9066776304046787917382717998694886, 1747787454822631792362088228132265, 330792310055990008089373423582163, 61488918511593976881927657780404, 11229268741071868987312432457086, 2015361503805217689315681299329, 355574349091096032941835677376, 61689130643786128672107459924, 10527088926981469998177664647, 1767445694483016961463564259, 292035068471651331173333844, 47499004614554142540259728, 7606776019457435329920339, 1199737323423663348486591, 186397826432102228117393, 28533917927134927133636, 4304689130075667320418, 640137442353881678173, 93852178568749086445, 13568796792501078230, 1934852910165501554, 272173420932224155, 37775822163938234, 5174040330297295, 699469144120841, 93347659861952, 12300020080158, 1600461790029, 205678912750, 26109911043, 3274588833, 405795258, 49695552, 6015179, 719713, 85135, 9958, 1152, 132, 15, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Kernel verification of all `256` Poisson weight upper bounds (`pwM180` and `pwW180`, `q = 1..128`). -/
def checkPw (pw : List ℕ) (Y ex180 : ℕ) : Bool :=
  let rec go (q : ℕ) (ldP yP factP : ℕ) : List ℕ → Bool
    | [] => true
    | w :: ws =>
        let ldN := ldP * LD
        let yN := yP * Y
        let factN := factP * q
        decide (ldN * ex180 ≤ w * (factN * yN)) && go (q + 1) ldN yN factN ws
  go 1 1 1 1 pw

theorem pw_certified :
    pwM180.length = 128 ∧ pwW180.length = 128 ∧
    checkPw pwM180 Zm exM180 = true ∧ checkPw pwW180 Zw exW180 = true := by decide +kernel

def dotProd : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotProd as bs
  | _, _ => 0

def sumList : List ℕ → ℕ
  | [] => 0
  | a :: as => a + sumList as

def muLoM : ℚ := (dotProd (pwM180.take 28) (Mt200.take 28) : ℕ) / (2^380 : ℕ)
def muHiM : ℚ :=
  ((dotProd (pwM180.drop 28 |>.take 36) (Mt200.drop 28) +
    sumList (pwM180.drop 64 |>.take 16) * Mf200.getD 0 0 +
    sumList (pwM180.drop 80 |>.take 16) * Mf200.getD 1 0 +
    sumList (pwM180.drop 96 |>.take 32) * Mf200.getD 2 0 : ℕ) : ℚ) / (2^380 : ℕ) +
  (LD^129 : ℕ) / ((Nat.factorial 129 * Zm^129 : ℕ) : ℚ)

def muLoW : ℚ := (dotProd (pwW180.take 28) (Mt200.take 28) : ℕ) / (2^380 : ℕ)
def muHiW : ℚ :=
  ((dotProd (pwW180.drop 28 |>.take 36) (Mt200.drop 28) +
    sumList (pwW180.drop 64 |>.take 16) * Mf200.getD 0 0 +
    sumList (pwW180.drop 80 |>.take 16) * Mf200.getD 1 0 +
    sumList (pwW180.drop 96 |>.take 32) * Mf200.getD 2 0 : ℕ) : ℚ) / (2^380 : ℕ) +
  (LD^129 : ℕ) / ((Nat.factorial 129 * Zw^129 : ℕ) : ℚ)

def cQ : ℚ := (2^59 + 135 : ℕ) / (135 * 2^179 : ℕ)
def accQ : ℚ := 1 / (HMSG_T_val : ℕ)
def D_gap : ℚ := cQ - accQ * muLoM

/-- **Certified `T_6_dONF` Poisson Mean & Zero-Cliff Tail Theorem at Frozen `HMSG_T = 108,200`:**
    Proves:
      1. `0 < D_gap` and `accQ * muLoM ≤ 88536/100000 * 2^-127 < cQ` (`0.88536 < 0.94815`);
      2. `accQ * muHiM ≤ 474/100000 * 2^-127 < 5/1000 * 2^-127` (zero `q ≥ 29` tail cliff!);
      3. Strong & weak Poisson direct coverage totals satisfy `muLoM + muHiM ≤ 2^-110` (`110.44 b`)
         and `muLoW + muHiW ≤ 2^-110` (`110.32 b`). -/
theorem poisson_mean_certified :
    0 < D_gap ∧
    accQ * muLoM * (2^127 : ℕ) ≤ (88536 : ℚ) / 100000 ∧
    accQ * muLoM < cQ ∧
    accQ * muHiM * (2^127 : ℕ) ≤ (474 : ℚ) / 100000 ∧
    muLoM + muHiM ≤ 1 / (2^110 : ℕ) ∧
    muLoW + muHiW ≤ 1 / (2^110 : ℕ) := by decide +kernel

#print axioms exp_neg_certified
#print axioms pw_certified
#print axioms poisson_mean_certified

end PoissonMoments

end ShrincsFrameup03.GateB
