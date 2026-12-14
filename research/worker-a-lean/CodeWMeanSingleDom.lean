import ShrincsGolfCandidate.Match.Tapered.CodeWMeanSingle
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanChain
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanDP
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanFactor
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanComb

/-!
# Stage 4d: Exact 1-Donor Renewal Domination & `q`-Donor Direct Seam Reduction

This module bridges Stage 4b (`CodeWMeanSingle`), Stage 4c (`CodeWMeanChain`),
Stage 5a (`CodeWMeanDP`), Stage 4a (`CodeWMeanFactor`), and Stage 4e-core (`CodeWMeanComb`):

1. Direct 1-donor layer/block mask trace (`stepMask`, `termOn`, `remTrace`, `singleBlockMask`,
   `singleFullTrace`) and exact pointwise identity `blockPayoffDirect = blockCovExact`.
2. Full-horizon (`d < 49`) two-sided hazard sandwich (`pwLo_sandwich_card_all`,
   `conditional_pwLo_sandwich_card_all`) closing the `d = 39..48` tail for prefix-diverging
   donors (`OT`, `CA`, `CB`) via the exact first-hit lower bound on `atTarget ∧ ¬alive`.
3. Exact 12-state age-to-`StepState` domination predicate `offDom` and 1-step dominance
   `offDom_step_le` matching `MeanChain.stepEval` across zero-hazard, two-sided sandwich,
   and collapsed `C4_2` states.
4. Simultaneous backward induction (`single_layer_dom_on`, `single_layer_dom_off`) proving
   exact unnormalized finite-sum domination from `PathID` to `MeanChain.chainEval`.
5. Exact multi-block factorization (`ringTailProb`, `chainEval_eq_sum_ringTailProb`,
   `sum_ringTailProb_eq_ringMultiVal`) connecting `chainEval 39/34` to `MeanDP.ringMultiVal`.
6. Exact 11-bit prefix / 12-divergence-class seam classification (`SeamRole`, `xorClass`,
   `divClass`, `b0Mask`, `b1Mask`, `b2Prob`, exact counts `1, 512, 448, 1024, 32, 16, 15`),
   1-donor full-trace domination (`single_fullTrace_dom`), and main `q`-donor theorem
   `direct_avgPaths_le_seam`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingleDom
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanFactor
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanComb
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingle
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open ShrincsGolfCandidate.Match.Tapered.GateC.Renewal
open S2795.Budgets.SignV (qE qE_div qE_add qE_mul qE_mono qE_one)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000000

/-! ### 1. Direct 1-Donor Layer & Block Mask Trace -/

/-- Exact 1-donor `(mc, mw)` indicator at layer `l` (`h := pathOf p a` vs target `r`). -/
def stepMask (p : Pos) (r : Route) (a : PathID) (l : ℕ) : Bool × Bool :=
  (decide ((pathOf p a).index (l + 1) = r.sibling l),
   decide ((pathOf p a).sibling l = r.sibling l))

/-- Exact 1-donor terminal on-path indicator at layer 49. -/
def termOn (p : Pos) (r : Route) (a : PathID) : Bool :=
  decide ((pathOf p a).index 49 = r.index 49)

/-- Remaining `rem`-step `(mc, mw)` trace starting at layer `l`. -/
def remTrace (p : Pos) (r : Route) (a : PathID) (l rem : ℕ) : Fin rem → Bool × Bool :=
  fun i => stepMask p r a (l + i.val)

theorem remTrace_zero (p : Pos) (r : Route) (a : PathID) (l : ℕ) :
    remTrace p r a l 0 = Fin.elim0 :=
  funext fun i => Fin.elim0 i

theorem remTrace_succ (p : Pos) (r : Route) (a : PathID) (l rem : ℕ) :
    remTrace p r a l (rem + 1) =
      Fin.cons (stepMask p r a l) (remTrace p r a (l + 1) rem) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [remTrace]
  | succ j => simp [remTrace, Nat.add_assoc, Nat.add_comm 1 j.val]

/-- Exact packed `(mc, mw)` 5-bit masks for 1 donor `a` against target `pid` in block `b`. -/
def singleBlockMask (p : Pos) (pid a : PathID) (b : Fin 10) : Fin 32 × Fin 32 :=
  if b.val < 9 then
    packTrace5 (remTrace p (pathOf p pid) a (5 * b.val) 5)
  else
    packTraceLast (remTrace p (pathOf p pid) a 45 4) (termOn p (pathOf p pid) a)

def singleMcMask (p : Pos) (pid a : PathID) (b : Fin 10) : Fin 32 :=
  (singleBlockMask p pid a b).1

def singleMwMask (p : Pos) (pid a : PathID) (b : Fin 10) : Fin 32 :=
  (singleBlockMask p pid a b).2

/-- Full 10-block `(mc, mw)` mask tuple for 1 donor `a` against target `pid`. -/
abbrev FullTrace := Fin 10 → Fin 32 × Fin 32

def singleFullTrace (p : Pos) (pid a : PathID) : FullTrace :=
  fun b => singleBlockMask p pid a b

theorem bitAt_singleMcMask (p : Pos) (pid a : PathID) (b : Fin 10) (u : Fin 5) :
    bitAt (singleMcMask p pid a b).val u =
      decide (5 * b.val + u.val < 49 ∧
        (pathOf p a).index (5 * b.val + u.val + 1) = (pathOf p pid).sibling (5 * b.val + u.val)) := by
  unfold singleMcMask singleBlockMask
  split_ifs with hb
  · rw [packTrace5, bitAt_packBits5]
    have hlt : 5 * b.val + u.val < 49 := by omega
    simp [remTrace, stepMask, hlt]
  · have hb9 : b.val = 9 := by omega
    rw [packTraceLast, bitAt_packBits5]
    by_cases hu : u.val < 4
    · have h45 : 45 + u.val < 49 := by omega
      simp [hu, hb9, remTrace, stepMask, h45]
    · have hge : ¬ (5 * b.val + u.val < 49) := by omega
      simp [hu, hge]

theorem bitAt_singleMwMask (p : Pos) (pid a : PathID) (b : Fin 10) (u : Fin 5) :
    bitAt (singleMwMask p pid a b).val u =
      if 5 * b.val + u.val = 49 then
        decide ((pathOf p a).index 49 = (pathOf p pid).index 49)
      else
        decide ((pathOf p a).sibling (5 * b.val + u.val) =
          (pathOf p pid).sibling (5 * b.val + u.val)) := by
  unfold singleMwMask singleBlockMask
  split_ifs with hb h49
  · omega
  · rw [packTrace5, bitAt_packBits5]
    simp [remTrace, stepMask]
  · have hb9 : b.val = 9 := by omega
    have hu4 : ¬ u.val < 4 := by omega
    rw [packTraceLast, bitAt_packBits5]
    simp [hu4, termOn]
  · have hb9 : b.val = 9 := by omega
    have hu4 : u.val < 4 := by omega
    rw [packTraceLast, bitAt_packBits5]
    simp [hu4, hb9, remTrace, stepMask]

theorem donorsMc_eq_mcDirect {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) :
    donorsMc (fun d => singleMcMask p pid (ps d) b) = mcDirect p pid ps b := by
  funext u
  unfold donorsMc mcDirect
  apply decide_eq_decide.mpr
  simp only [bitAt_singleMcMask, decide_eq_true_eq, onPath, pathSet, Set.mem_range]
  constructor
  · rintro ⟨d, hlt, hi⟩
    exact ⟨hlt, pathOf p (ps d), ⟨d, rfl⟩, hi⟩
  · rintro ⟨hlt, _, ⟨d, rfl⟩, hi⟩
    exact ⟨d, hlt, hi⟩

theorem donorsD_eq_dOf {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) :
    donorsD (fun d => singleMwMask p pid (ps d) b) = dOf p pid ps b := by
  funext u
  ext d
  unfold donorsD dOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitAt_singleMwMask]
  split_ifs <;> simp

theorem blockPayoffDirect_eq_blockCovExact {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) (b : Fin 10) :
    blockPayoffDirect p pid ps b = blockCovExact (fun d => singleBlockMask p pid (ps d) b) := by
  unfold blockPayoffDirect blockCovExact
  have h1 : (fun d => (singleBlockMask p pid (ps d) b).1) = fun d => singleMcMask p pid (ps d) b := rfl
  have h2 : (fun d => (singleBlockMask p pid (ps d) b).2) = fun d => singleMwMask p pid (ps d) b := rfl
  rw [h1, h2, donorsMc_eq_mcDirect, donorsD_eq_dOf]
  rfl

/-! ### 2. Full-Horizon (`d < 49`) Two-Sided Hazard Sandwich on `PathID` -/

private theorem two_pow_ge_20 {d : ℕ} (hd : 20 ≤ d) : (2 ^ 20 : ℚ) ≤ (2 ^ d : ℚ) := by
  have h : 2 ^ 20 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  exact_mod_cast h

theorem cost_le_tail {wide : Bool} {d : ℕ} (hd : 20 ≤ d) :
    cost wide d ≤ 455 / 10 ^ 6 := by
  have h20 : (2 ^ 20 : ℕ) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  have hcap : hitCap wide d = (2 ^ d + RING_M - 1) / RING_M := by
    unfold hitCap
    have hnot : ¬ d ≤ (if wide then 8 else 9) := by cases wide <;> simp <;> omega
    rw [if_neg hnot]
  have hmul : RING_M * hitCap wide d ≤ 2 ^ d + RING_M - 1 := by
    rw [hcap]
    exact Nat.mul_div_le (2 ^ d + RING_M - 1) RING_M
  have hnat : hitCap wide d * 10 ^ 6 ≤ 455 * 2 ^ d := by
    unfold RING_M at hmul
    omega
  unfold cost
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.two_pow_pos d) (by norm_num)]
  exact_mod_cast hnat

private theorem cost_le_tail19 {wide : Bool} {d : ℕ} (hd : 19 ≤ d) :
    cost wide d ≤ 455 / 10 ^ 6 := by
  by_cases h20 : 20 ≤ d
  · exact cost_le_tail h20
  · have h19 : d = 19 := by omega
    subst h19
    cases wide <;> decide +kernel

theorem floorRate_ge_tail {d : ℕ} (hd : 20 ≤ d) :
    452 / 10 ^ 6 ≤ floorRate d := by
  have h20 : (2 ^ 20 : ℕ) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  have hdiv : 2 ^ d ≤ RING_M * (2 ^ d / RING_M) + (RING_M - 1) := by
    have hrem : 2 ^ d % RING_M ≤ RING_M - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))
    have heq := Nat.div_add_mod (2 ^ d) RING_M
    omega
  have hnat : 452 * 2 ^ d ≤ (2 ^ d / RING_M) * 10 ^ 6 := by
    unfold RING_M at hdiv ⊢
    omega
  unfold floorRate
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast Nat.two_pow_pos d)]
  exact_mod_cast hnat

theorem floorRate_ge_cLo {d : ℕ} (hd : 17 ≤ d) :
    (59 : ℚ) / 131072 ≤ floorRate d := by
  by_cases h20 : 20 ≤ d
  · exact (by norm_num : (59 : ℚ) / 131072 ≤ 452 / 10 ^ 6).trans (floorRate_ge_tail h20)
  · have hsmall : ∀ k < 20, 17 ≤ k → (59 : ℚ) / 131072 ≤ floorRate k := by decide +kernel
    exact hsmall d (by omega) hd

private theorem reserve_20_ge : ∀ w : Bool, (49 : ℚ) / 50 ≤ reserve w 20 := by
  decide +kernel

private theorem reserve_21_false_ge : (49 : ℚ) / 50 ≤ reserve false 21 := by
  decide +kernel

private theorem reserve_eq_one_sub_sum (wide : Bool) (n : ℕ) :
    reserve wide n + ∑ j ∈ Finset.range n, (cost wide j + cost wide j) = 1 := by
  induction n with
  | zero => simp [reserve]
  | succ n ih =>
    rw [Finset.sum_range_succ, reserve]
    linarith

private theorem sum_cost_20_le (wide : Bool) :
    ∑ j ∈ Finset.range 20, (cost wide j + cost wide j) ≤ 1 / 50 := by
  have h1 := reserve_eq_one_sub_sum wide 20
  have h2 := reserve_20_ge wide
  linarith

private theorem sum_cost_21_false_le :
    ∑ j ∈ Finset.range 21, (cost false j + cost false j) ≤ 1 / 50 := by
  have h1 := reserve_eq_one_sub_sum false 21
  have h2 := reserve_21_false_ge
  linarith

private theorem lost_eq_sum (wide : Bool) (d n : ℕ) :
    lost wide d n = ∑ j ∈ Finset.range n,
      (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j) := by
  induction n with
  | zero => simp [lost]
  | succ n ih =>
    rw [lost, Finset.sum_range_succ, ih]

theorem pwLo_numeric_all (wide : Bool) : ∀ d < 49,
    Closure.rate (pwLoQ d) + lost wide d d ≤ floorRate d := by
  intro d hD
  by_cases h39 : d < 39
  · exact pwLo_numeric wide d h39
  · have hpw : Closure.rate (pwLoQ d) = hLoFAR := by
      have hpwQ : pwLoQ d = champHazardParams.hLoFAR := by
        unfold pwLoQ
        have h1 : ¬ d ≤ 11 := by omega
        have h2 : d ≠ 12 := by omega
        have h3 : d ≠ 13 := by omega
        have h4 : d ≠ 14 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [hpwQ, ← hLoFAR_eq_champ]
    rw [hpw, lost_eq_sum]
    have hsplit :
        (∑ j ∈ Finset.range d,
          (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)) =
        (∑ j ∈ Finset.range 19,
          (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)) +
        (∑ j ∈ Finset.Ico 19 (d - 20),
          (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)) +
        (∑ j ∈ Finset.Ico (d - 20) d,
          (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)) := by
      have h1 := Finset.sum_range_add_sum_Ico
        (f := fun j => cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)
        (show 19 ≤ d - 20 by omega)
      have h2 := Finset.sum_range_add_sum_Ico
        (f := fun j => cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)
        (show d - 20 ≤ d by omega)
      rw [← h2, ← h1]
    have hpart1 :
        (∑ j ∈ Finset.range 19,
          (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)) ≤
          (455 / 10 ^ 6) * (1 / 50) := by
      calc _ ≤ ∑ j ∈ Finset.range 19, (455 / 10 ^ 6) * (cost wide j + cost wide j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj19 : j < 19 := Finset.mem_range.mp hj
            have hc1 : cost false (d - j) ≤ 455 / 10 ^ 6 := cost_le_tail (by omega)
            have hc2 : 0 ≤ cost wide j := cost_nn wide j
            nlinarith
        _ = (455 / 10 ^ 6) * ∑ j ∈ Finset.range 19, (cost wide j + cost wide j) := by
            rw [← Finset.mul_sum]
        _ ≤ (455 / 10 ^ 6) * ∑ j ∈ Finset.range 20, (cost wide j + cost wide j) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun _ _ _ => add_nonneg (cost_nn _ _) (cost_nn _ _))) (by norm_num)
        _ ≤ (455 / 10 ^ 6) * (1 / 50) :=
            mul_le_mul_of_nonneg_left (sum_cost_20_le wide) (by norm_num)
    have hpart2 :
        (∑ j ∈ Finset.Ico 19 (d - 20),
          (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)) ≤
          9 * (2 * ((455 : ℚ) / 10 ^ 6) ^ 2) := by
      calc _ ≤ ∑ _j ∈ Finset.Ico 19 (d - 20), (2 * ((455 : ℚ) / 10 ^ 6) ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
            have hc1 : cost false (d - j) ≤ 455 / 10 ^ 6 := cost_le_tail (by omega)
            have hc2 : cost wide j ≤ 455 / 10 ^ 6 := cost_le_tail19 (by omega)
            have hn1 : 0 ≤ cost false (d - j) := cost_nn false (d - j)
            have hn2 : 0 ≤ cost wide j := cost_nn wide j
            nlinarith
        _ = ((Finset.Ico 19 (d - 20)).card : ℚ) * (2 * ((455 : ℚ) / 10 ^ 6) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * (2 * ((455 : ℚ) / 10 ^ 6) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]
            have hle : d - 20 - 19 ≤ 9 := by omega
            exact_mod_cast hle
    have hpart3 :
        (∑ j ∈ Finset.Ico (d - 20) d,
          (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)) ≤
          (455 / 10 ^ 6) * (1 / 50) := by
      have hle_sum :
          (∑ j ∈ Finset.Ico (d - 20) d,
            (cost false (d - j) * cost wide j + cost false (d - j) * cost wide j)) ≤
          (455 / 10 ^ 6) * ∑ j ∈ Finset.Ico (d - 20) d, (cost false (d - j) + cost false (d - j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hlo, _⟩ := Finset.mem_Ico.mp hj
        have hc1 : cost wide j ≤ 455 / 10 ^ 6 := cost_le_tail19 (by omega)
        have hn1 : 0 ≤ cost false (d - j) := cost_nn false (d - j)
        nlinarith
      have hreidx :
          (∑ j ∈ Finset.Ico (d - 20) d, (cost false (d - j) + cost false (d - j))) ≤
            ∑ k ∈ Finset.range 21, (cost false k + cost false k) := by
        have hinj :
            (∑ j ∈ Finset.Ico (d - 20) d, (cost false (d - j) + cost false (d - j))) =
              ∑ k ∈ Finset.Ico 1 21, (cost false k + cost false k) := by
          refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
          · intro j hj
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a ha b hb heq
            obtain ⟨_, ha2⟩ := Finset.mem_Ico.mp ha
            obtain ⟨_, hb2⟩ := Finset.mem_Ico.mp hb
            omega
          · intro k hk
            obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
            exact ⟨d - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => add_nonneg (cost_nn _ _) (cost_nn _ _))
        intro k hk
        obtain ⟨_, hk2⟩ := Finset.mem_Ico.mp hk
        exact Finset.mem_range.mpr hk2
      exact hle_sum.trans ((mul_le_mul_of_nonneg_left hreidx (by norm_num)).trans
        (mul_le_mul_of_nonneg_left sum_cost_21_false_le (by norm_num)))
    have hfl : 452 / 10 ^ 6 ≤ floorRate d := floorRate_ge_tail (by omega)
    rw [hsplit]
    unfold hLoFAR at *
    linarith

theorem pwLo_lower_all (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 49) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y) :
    Pr[alive p r l d u | draws1] * qE (Closure.rate (pwLoQ d)) ≤
      Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | draws1] := by
  refine (mul_le_mul' probEvent_le_one le_rfl).trans ?_
  rw [one_mul]
  apply ENNReal.le_of_add_le_add_right (show qE (lost wide d d) ≠ ∞ from ENNReal.ofReal_ne_top)
  rw [← qE_add (pwLoQ_rate_nonneg d) (lost_nn wide d d)]
  have ha : qE (floorRate d) ≤ Pr[atTarget p r l d u y | draws1] := by
    rw [floorRate, qE_div _ (Nat.two_pow_pos _), Nat.cast_pow, Nat.cast_ofNat]
    exact (walk_sandwich p r l d hl u y).1
  refine ((qE_mono (pwLo_numeric_all wide d hD)).trans ha).trans ?_
  let E := fun a => alive p r l d u a ∧ atTarget p r l d u y a
  let F := fun a => atTarget p r l d u y a ∧ ¬ alive p r l d u a
  refine le_trans ?_ ((probEvent_or_le draws1 E F).trans
    (add_le_add le_rfl (lost_bound p r hl hu hy d le_rfl)))
  exact probEvent_mono fun a _ h => by
    by_cases he : alive p r l d u a
    · exact .inl ⟨he, h⟩
    · exact .inr ⟨h, he⟩

/-- Canonical classical filtered finset on `PathID` (avoids `DecidablePred` defeq clashes on `Fin (2^50)`). -/
noncomputable def pFinset (P : PathID → Prop) : Finset PathID :=
  @Finset.filter PathID P (Classical.decPred P) Finset.univ

noncomputable def pCard (P : PathID → Prop) : ℕ := (pFinset P).card

noncomputable def pSum (P : PathID → Prop) (f : PathID → ℚ) : ℚ := ∑ a ∈ pFinset P, f a

theorem mem_pFinset {P : PathID → Prop} {a : PathID} : a ∈ pFinset P ↔ P a := by
  unfold pFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem pFinset_ext {P Q : PathID → Prop} (h : ∀ a, P a ↔ Q a) : pFinset P = pFinset Q := by
  ext a; simp only [mem_pFinset, h]

theorem pCard_ext {P Q : PathID → Prop} (h : ∀ a, P a ↔ Q a) : pCard P = pCard Q :=
  congrArg Finset.card (pFinset_ext h)

theorem pSum_ext {P Q : PathID → Prop} (f : PathID → ℚ) (h : ∀ a, P a ↔ Q a) :
    pSum P f = pSum Q f := by
  unfold pSum; rw [pFinset_ext h]

theorem pSum_congr {P : PathID → Prop} {f g : PathID → ℚ} (h : ∀ a, P a → f a = g a) :
    pSum P f = pSum P g :=
  Finset.sum_congr rfl fun a ha => h a (mem_pFinset.mp ha)

theorem pSum_const (P : PathID → Prop) (c : ℚ) : pSum P (fun _ => c) = (pCard P : ℚ) * c := by
  unfold pSum pCard; rw [Finset.sum_const, nsmul_eq_mul]

theorem pSum_le_const {P : PathID → Prop} {f : PathID → ℚ} {c : ℚ}
    (h : ∀ a, P a → f a ≤ c) : pSum P f ≤ (pCard P : ℚ) * c := by
  rw [← pSum_const]
  exact Finset.sum_le_sum fun a ha => h a (mem_pFinset.mp ha)

theorem pCard_eq_card (P : PathID → Prop) [DecidablePred P] :
    pCard P = (Finset.univ.filter P).card :=
  congrArg Finset.card
    (by ext a; simp only [mem_pFinset, Finset.mem_filter, Finset.mem_univ, true_and])

theorem pSum_eq_sum (P : PathID → Prop) [DecidablePred P] (f : PathID → ℚ) :
    pSum P f = ∑ a ∈ Finset.univ.filter P, f a :=
  Finset.sum_congr
    (by ext a; simp only [mem_pFinset, Finset.mem_filter, Finset.mem_univ, true_and])
    (fun _ _ => rfl)

theorem pCard_disj2 (P Q : PathID → Prop) :
    pCard P = pCard (fun a => P a ∧ Q a) + pCard (fun a => P a ∧ ¬ Q a) := by
  have hunion : pFinset P = pFinset (fun a => P a ∧ Q a) ∪ pFinset (fun a => P a ∧ ¬ Q a) := by
    ext a; simp only [mem_pFinset, Finset.mem_union]; tauto
  have hdisj : Disjoint (pFinset (fun a => P a ∧ Q a)) (pFinset (fun a => P a ∧ ¬ Q a)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (mem_pFinset.mp h2).2 (mem_pFinset.mp h1).2
  unfold pCard
  rw [hunion, Finset.card_union_of_disjoint hdisj]

theorem pSum_disj2 (P Q : PathID → Prop) (f : PathID → ℚ) :
    pSum P f = pSum (fun a => P a ∧ Q a) f + pSum (fun a => P a ∧ ¬ Q a) f := by
  have hunion : pFinset P = pFinset (fun a => P a ∧ Q a) ∪ pFinset (fun a => P a ∧ ¬ Q a) := by
    ext a; simp only [mem_pFinset, Finset.mem_union]; tauto
  have hdisj : Disjoint (pFinset (fun a => P a ∧ Q a)) (pFinset (fun a => P a ∧ ¬ Q a)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (mem_pFinset.mp h2).2 (mem_pFinset.mp h1).2
  unfold pSum
  rw [hunion, Finset.sum_union hdisj]

theorem pCard_splitPath_mul (L : ℕ) (hL : L ≤ 50) (P Q : PathID → Prop)
    (hP : ∀ a b, (splitPath L hL a).1 = (splitPath L hL b).1 → (P a ↔ P b))
    (hQ : ∀ a b, (splitPath L hL a).2 = (splitPath L hL b).2 → (Q a ↔ Q b)) :
    pCard (fun a => P a ∧ Q a) * 2 ^ 50 = pCard P * pCard Q := by
  have : DecidablePred P := Classical.decPred P
  have : DecidablePred Q := Classical.decPred Q
  rw [pCard_eq_card (fun a => P a ∧ Q a), pCard_eq_card P, pCard_eq_card Q]
  exact splitPath_card_mul L hL P Q hP hQ

theorem pCard_def (P : PathID → Prop) : pCard P = (pFinset P).card := rfl

theorem pCard_univ {P : PathID → Prop} (h : ∀ a, P a) : pCard P = 2 ^ 50 := by
  have ht : pFinset P = Finset.univ := by
    ext a; simp only [mem_pFinset, Finset.mem_univ, iff_true]; exact h a
  rw [pCard_def, ht, Finset.card_univ, Fintype.card_fin]

theorem pCard_mono {P Q : PathID → Prop} (h : ∀ a, P a → Q a) : pCard P ≤ pCard Q :=
  Finset.card_le_card fun a ha => mem_pFinset.mpr (h a (mem_pFinset.mp ha))

attribute [irreducible] pFinset pCard pSum

private theorem probEvent_pathDraws_eq_pCard_qE (P : PathID → Prop) :
    Pr[P | pathDraws] = qE ((pCard P : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) := by
  have : DecidablePred P := Classical.decPred P
  rw [pCard_eq_card P]
  exact probEvent_pathDraws_eq_qE P

private theorem qE_le_qE_iff_rat {a b : ℚ} (hb : 0 ≤ b) : qE a ≤ qE b ↔ a ≤ b := by
  constructor
  · intro h
    have h' := (ENNReal.ofReal_le_ofReal_iff (p := (a : ℝ)) (q := (b : ℝ)) (by exact_mod_cast hb)).mp h
    exact_mod_cast h'
  · exact qE_mono

private theorem pCard_atTargetPath_le_cost (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets y) :
    (pCard (atTargetPath p r l d u y) : ℚ) ≤ cost wide d * ((2 ^ 50 : ℕ) : ℚ) := by
  have h1 : Pr[atTargetPath p r l d u y | pathDraws] ≤ qE (cost wide d) := by
    rw [← probEvent_atTarget_eq_path]
    exact raw_upper p r hl hu hy
  rw [probEvent_pathDraws_eq_pCard_qE] at h1
  have h2 := (qE_le_qE_iff_rat (cost_nn wide d)).mp h1
  have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  exact (div_le_iff₀ h250).mp h2

private theorem pCard_atTargetPath_ge_floor (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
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

private theorem reserve_ge_tail (wide : Bool) {d : ℕ} (hd : d < 49) :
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
    have h2 := reserve_20_ge wide
    have h3 : ((d - 20 : ℕ) : ℚ) ≤ 28 := by exact_mod_cast (show d - 20 ≤ 28 by omega)
    nlinarith

private theorem pCard_alivePath_step_sub (p : Pos) (r : Route) {l m d : ℕ}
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
    (pCard_atTargetPath_le_cost p r (by omega) hu (Or.inl rfl))
    (pCard_atTargetPath_le_cost p r (by omega) hu (Or.inr rfl))

private theorem pCard_alivePath_ge_reserve (p : Pos) (r : Route) {l d : ℕ}
    (hl : l + d ≤ 49) {u : ℤ} {wide : Bool} (hu : reset wide u) :
    reserve wide d * ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard (alivePath p r l d u) : ℚ) := by
  have h0 : pCard (alivePath p r l 0 u) = 2 ^ 50 :=
    pCard_univ fun _ j hj => (Nat.not_lt_zero j hj).elim
  have hsub := pCard_alivePath_step_sub p r (Nat.zero_le d) hl hu
  rw [h0, Nat.Ico_zero_eq_range] at hsub
  have hres : reserve wide d = 1 - ∑ j ∈ Finset.range d, (cost wide j + cost wide j) := by
    linarith [reserve_eq_one_sub_sum wide d]
  rw [hres, sub_mul, one_mul]
  linarith

private theorem atTargetPath_depends_prefix (p : Pos) (r : Route) {l j : ℕ} (hl : l + j < 50)
    (u x : ℤ) {a b : PathID}
    (he : (splitPath (l + j + 1) (by omega) a).1 = (splitPath (l + j + 1) (by omega) b).1) :
    atTargetPath p r l j u x a ↔ atTargetPath p r l j u x b := by
  have hw : window (l + 1) j (pathOf p a) = window (l + 1) j (pathOf p b) := by
    funext i
    exact pathBit_depends_prefix p (l + j + 1) (by omega) he (by omega)
  simp only [atTargetPath, advance, hw]

private theorem alivePath_depends_prefix (p : Pos) (r : Route) {l j : ℕ} (hl : l + j < 50)
    (u : ℤ) {a b : PathID}
    (he : (splitPath (l + j + 1) (by omega) a).1 = (splitPath (l + j + 1) (by omega) b).1) :
    alivePath p r l j u a ↔ alivePath p r l j u b := by
  refine forall_congr' fun k => forall_congr' fun hk => not_congr ?_
  have hw : window (l + 1) k (pathOf p a) = window (l + 1) k (pathOf p b) := by
    funext i
    exact pathBit_depends_prefix p (l + j + 1) (by omega) he (by omega)
  simp only [atTargetPath, advance, hw]

/-- Tightened upper conditional bound for `39 ≤ d < 49`, using the exact first-hit lower bound
on `atTarget ∧ ¬alive` over earlier steps `j < d - 17`. -/
theorem conditional_hit_tail_pCard (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (h39 : 39 ≤ d) (h49 : d < 49) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y) :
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
      classical
      let j0 : ℕ := Nat.find hna
      have hj0 : j0 < m ∧ (atTargetPath p r l j0 u (-1) a ∨ atTargetPath p r l j0 u 1 a) :=
        Nat.find_spec hna
      have hal : alivePath p r l j0 u a := by
        intro k hk hhit
        exact Nat.find_min hna hk ⟨by omega, hhit⟩
      rcases hj0.2 with hm1 | hp1
      · exact ⟨(⟨j0, hj0.1⟩, false), hal, hm1⟩
      · exact ⟨(⟨j0, hj0.1⟩, true), hal, hp1⟩
    · rintro ⟨⟨j, b⟩, _, hhit⟩ hal
      exact hal j.val j.isLt (by cases b <;> [exact Or.inl hhit; exact Or.inr hhit])
  have hcard_not_alive :
      pCard (fun a : PathID => ¬ alivePath p r l m u a) =
        ∑ jb : Fin m × Bool, pCard (F jb.1 jb.2) := by
    have heq : pFinset (fun a : PathID => ¬ alivePath p r l m u a) =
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
      pCard (fun a : PathID => ¬ alivePath p r l m u a ∧ atTargetPath p r l d u y a) =
        ∑ jb : Fin m × Bool, pCard (fun a : PathID => F jb.1 jb.2 a ∧ atTargetPath p r l d u y a) := by
    have heq :
        pFinset (fun a : PathID => ¬ alivePath p r l m u a ∧ atTargetPath p r l d u y a) =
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
        (alivePath_depends_prefix p r hj_lt u hab)
        (atTargetPath_depends_prefix p r hj_lt u x hab))
      (fun a1 a2 hab => atTargetPath_depends_suffix p r (l + j.val + 1) hL hab le_rfl x y)
    have hmul_q :
        (pCard (fun a : PathID => F j b a ∧ atTargetPath p r (l + j.val) (d - j.val) x y a) : ℚ) *
          ((2 ^ 50 : ℕ) : ℚ) =
        (pCard (F j b) : ℚ) * (pCard (atTargetPath p r (l + j.val) (d - j.val) x y) : ℚ) := by
      exact_mod_cast hmul_nat
    have hfl : ((59 : ℚ) / 131072) * ((2 ^ 50 : ℕ) : ℚ) ≤
        (pCard (atTargetPath p r (l + j.val) (d - j.val) x y) : ℚ) :=
      (mul_le_mul_of_nonneg_right (floorRate_ge_cLo hrem_ge) (Nat.cast_nonneg _)).trans
        (pCard_atTargetPath_ge_floor p r (l := l + j.val) (d := d - j.val)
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
    (pCard_atTargetPath_le_cost p r hl hu hy).trans
      (mul_le_mul_of_nonneg_right (cost_le_tail (by omega)) (by positivity))
  have hSm_le :
      (pCard (alivePath p r l m u) : ℚ) - (pCard (alivePath p r l d u) : ℚ) ≤
        (17 * (2 * (455 / 10 ^ 6))) * ((2 ^ 50 : ℕ) : ℚ) := by
    refine (pCard_alivePath_step_sub p r (by omega) hl hu).trans ?_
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
    (mul_le_mul_of_nonneg_right (reserve_ge_tail wide h49) (by positivity)).trans
      (pCard_alivePath_ge_reserve p r hl hu)
  have h250_nn : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
  unfold hFAR at *
  nlinarith

/-- Full-horizon (`d < 49`) two-sided hazard sandwich in pure `pCard` / `ℚ` form on `PathID`. -/
theorem pwLo_sandwich_pCard_all (p : Pos) (r : Route) {l d : ℕ} (hl : l + d ≤ 49)
    (hD : d < 49) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y) :
    ∃ z : ℚ,
      (pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) =
        (pCard (alivePath p r l d u) : ℚ) * z ∧
      Closure.rate (pwLoQ d) ≤ z ∧
      z ≤ Closure.rate (realHazard champHazardParams (age wide d)) := by
  by_cases h39 : d < 39
  · have : DecidablePred (alivePath p r l d u) := Classical.decPred _
    have : DecidablePred (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) := Classical.decPred _
    obtain ⟨zQ, heq, hlo, hhi⟩ := pwLo_sandwich_card p r hl h39 hu hy
    rw [pCard_eq_card (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a),
      pCard_eq_card (alivePath p r l d u)]
    exact ⟨Closure.rate zQ, heq, rate_mono hlo, rate_mono hhi⟩
  · have hSd_pos : (0 : ℚ) < (pCard (alivePath p r l d u) : ℚ) := by
      have hge := (mul_le_mul_of_nonneg_right (reserve_ge_tail wide hD) (Nat.cast_nonneg (2 ^ 50))).trans
        (pCard_alivePath_ge_reserve p r hl hu)
      have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
      linarith
    let z : ℚ :=
      (pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) /
        (pCard (alivePath p r l d u) : ℚ)
    refine ⟨z, ?_, ?_, ?_⟩
    · simp only [z, mul_div_cancel₀ _ hSd_pos.ne']
    · have hlo_enn := pwLo_lower_all p r hl hD hu hy
      rw [probEvent_alive_eq_path, probEvent_alive_and_atTarget_eq_path,
        probEvent_pathDraws_eq_pCard_qE (alivePath p r l d u),
        probEvent_pathDraws_eq_pCard_qE (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a),
        ← qE_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hlo_enn
      have hlo_q := (qE_le_qE_iff_rat (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp hlo_enn
      have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
      have hmul : (pCard (alivePath p r l d u) : ℚ) * Closure.rate (pwLoQ d) ≤
          (pCard (fun a => alivePath p r l d u a ∧ atTargetPath p r l d u y a) : ℚ) := by
        have h' := mul_le_mul_of_nonneg_right hlo_q h250.le
        rw [mul_right_comm, div_mul_cancel₀ _ h250.ne', div_mul_cancel₀ _ h250.ne'] at h'
        exact h'
      exact (le_div_iff₀ hSd_pos).mpr (by linarith)
    · have hrh : realHazard champHazardParams (age wide d) = champHazardParams.hFAR := by
        cases wide <;> simp only [age, Bool.false_eq_true, if_false, if_true, realHazard] <;>
          split_ifs <;> first | omega | rfl
      rw [hrh, ← hFAR_eq_champ]
      exact (div_le_iff₀ hSd_pos).mpr (by
        have h := conditional_hit_tail_pCard p r hl (by omega) hD hu hy
        linarith)

/-- Full-horizon (`d < 49`) conditioned hazard sandwich in pure `pCard` / `ℚ` form on `PathID`. -/
theorem conditional_pwLo_sandwich_pCard_all (p : Pos) (r : Route) {l₀ d : ℕ} (hl : l₀ + d ≤ 49)
    (hD : d < 49) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u % (RING_M : ℤ)) :
    ∃ z : ℚ,
      (pCard (fun a => E a ∧ alivePath p r l₀ d u a ∧
          delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) : ℚ) =
        (pCard (fun a => E a ∧ alivePath p r l₀ d u a) : ℚ) * z ∧
      Closure.rate (pwLoQ d) ≤ z ∧
      z ≤ Closure.rate (realHazard champHazardParams (age wide d)) := by
  obtain ⟨z, heq, hlo, hhi⟩ := pwLo_sandwich_pCard_all p r hl hD hu hy
  have h1 := pCard_splitPath_mul (l₀ + 1) (by omega) E (alivePath p r l₀ d u) hEpre
    (fun a b hab => alivePath_depends_suffix p r (l₀ + 1) (by omega) hab le_rfl u)
  have h2 := pCard_splitPath_mul (l₀ + 1) (by omega) E
    (fun a => alivePath p r l₀ d u a ∧ atTargetPath p r l₀ d u y a) hEpre
    (fun a b hab => and_congr
      (alivePath_depends_suffix p r (l₀ + 1) (by omega) hab le_rfl u)
      (atTargetPath_depends_suffix p r (l₀ + 1) (by omega) hab le_rfl u y))
  have heqv :
      pCard (fun a => E a ∧ alivePath p r l₀ d u a ∧
        delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) =
      pCard (fun a => E a ∧ alivePath p r l₀ d u a ∧ atTargetPath p r l₀ d u y a) := by
    refine pCard_ext fun a => and_congr_right fun hEa => and_congr_right fun _ => ?_
    have hadv : advance l₀ d u (pathOf p a) r = delta (pathOf p a) r (l₀ + d) := by
      rw [← advance_mod, ← hEdel a hEa, advance_eq]
    simp only [atTargetPath, hadv]
  have h1q : (pCard (fun a => E a ∧ alivePath p r l₀ d u a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
      (pCard E : ℚ) * (pCard (alivePath p r l₀ d u) : ℚ) := by
    exact_mod_cast h1
  have h2q : (pCard (fun a => E a ∧ alivePath p r l₀ d u a ∧ atTargetPath p r l₀ d u y a) : ℚ) *
      ((2 ^ 50 : ℕ) : ℚ) =
      (pCard E : ℚ) * (pCard (fun a => alivePath p r l₀ d u a ∧ atTargetPath p r l₀ d u y a) : ℚ) := by
    exact_mod_cast h2
  have h250 : ((2 ^ 50 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos 50).ne'
  refine ⟨z, ?_, hlo, hhi⟩
  rw [heqv]
  apply mul_right_cancel₀ h250
  calc (pCard (fun a => E a ∧ alivePath p r l₀ d u a ∧ atTargetPath p r l₀ d u y a) : ℚ) *
          ((2 ^ 50 : ℕ) : ℚ)
      = (pCard E : ℚ) * ((pCard (alivePath p r l₀ d u) : ℚ) * z) := by rw [h2q, heq]
    _ = ((pCard E : ℚ) * (pCard (alivePath p r l₀ d u) : ℚ)) * z := by ring
    _ = (pCard (fun a => E a ∧ alivePath p r l₀ d u a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) * z := by
          rw [← h1q]
    _ = (pCard (fun a => E a ∧ alivePath p r l₀ d u a) : ℚ) * z * ((2 ^ 50 : ℕ) : ℚ) := by ring

/-! ### 3. Age-to-`StepState` Schedule Domination (`offDom`) -/

/-- Exact relation certifying that abstract `StepState` `st` at intra-block offset `u : Fin 5`
dominates a real off-path donor of type `(wide, d)`. -/
def offDom (wide : Bool) (d : ℕ) (u : Fin 5) : StepState → Prop
  | .C2_0a      => wide = false ∧ d + 1 = u.val
  | .C2_0b      => wide = false ∧ d + 2 ≤ u.val
  | .ofR .S1_a  => wide = false ∧ d = u.val + 4
  | .ofR .S1_b  => wide = false ∧ u.val ≤ d ∧ d ≤ u.val + 3
  | .ofR .W1_a  => wide = false ∧ d = u.val + 9
  | .ofR .W1_b  => wide = false ∧ u.val + 5 ≤ d ∧ d ≤ u.val + 8
  | .ofR .W2L   => u.val + 11 ≤ d
  | .ofR .W2    => u.val + 10 ≤ d
  | .ofR .FAR   => 15 ≤ d
  | .C4_0       => wide = true ∧ d + 1 ≤ u.val
  | .ofR .C4_1  => wide = true ∧ u.val ≤ d ∧ d ≤ u.val + 4
  | .ofR .C4_2  => wide = true ∧ u.val + 5 ≤ d
  | _           => False

theorem offDom_reset_c2 (u : Fin 5) :
    offDom false 0 (nextU u) (nextStepState u (bktOf u)) := by
  fin_cases u <;> simp [offDom, nextU, nextStepState, bktOf, endState]

theorem offDom_reset_c4 (u : Fin 5) :
    offDom true 0 (nextU u) (nextStepState u .C4_0) := by
  fin_cases u <;> simp [offDom, nextU, nextStepState, endState]

theorem offDom_stay {wide : Bool} {d : ℕ} {u : Fin 5} {st : StepState}
    (h : offDom wide d u st) :
    offDom wide (d + 1) (nextU u) (nextStepState u st) := by
  cases st with
  | ofR r =>
    cases r with
    | S1_a | S1_b | W1_a | W1_b | W2L | W2 | FAR | C4_1 | C4_2 =>
      fin_cases u <;> simp_all [offDom, nextU, nextStepState, endState] <;> omega
    | ON_0 | ON_W | S1_W | W1_W | MAX | ON_P | ADJ1 | C4_1W =>
      exact False.elim h
  | C2_0a | C2_0b | C4_0 =>
    fin_cases u <;> simp_all [offDom, nextU, nextStepState, endState] <;> omega
  | C2_W | C4_IN => exact False.elim h

private theorem pwLoQ_rate_ge_12 {d : ℕ} (hd : 12 ≤ d) : pwLo12 ≤ Closure.rate (pwLoQ d) := by
  by_cases h14 : 14 ≤ d
  · exact (by norm_num [pwLo12, hLoFAR] : pwLo12 ≤ hLoFAR).trans
      (by rw [hLoFAR_eq_champ]; exact rate_mono (hLoFAR_le_pwLoQ h14))
  · have hcases : d = 12 ∨ d = 13 := by omega
    rcases hcases with rfl | rfl
    · exact pwLo12_le_dyadic.trans (by norm_num [pwLoQ, Closure.rate, GateC.Renewal.Q.mkQ])
    · exact (by norm_num [pwLo12, pwLo13] : pwLo12 ≤ pwLo13).trans
        (pwLo13_le_dyadic.trans (by norm_num [pwLoQ, Closure.rate, GateC.Renewal.Q.mkQ]))

private theorem pwLoQ_rate_ge_13 {d : ℕ} (hd : 13 ≤ d) : pwLo13 ≤ Closure.rate (pwLoQ d) := by
  by_cases h14 : 14 ≤ d
  · exact (by norm_num [pwLo13, hLoFAR] : pwLo13 ≤ hLoFAR).trans
      (by rw [hLoFAR_eq_champ]; exact rate_mono (hLoFAR_le_pwLoQ h14))
  · have hd13 : d = 13 := by omega
    subst hd13
    exact pwLo13_le_dyadic.trans (by norm_num [pwLoQ, Closure.rate, GateC.Renewal.Q.mkQ])

private theorem pwLoQ_rate_ge_14 {d : ℕ} (hd : 14 ≤ d) : pwLo14 ≤ Closure.rate (pwLoQ d) := by
  have h : pwLo14 = Closure.rate champHazardParams.hLoFAR := by
    norm_num [pwLo14, Closure.rate, champHazardParams, GateC.Renewal.Q.mkQ]
  rw [h]
  exact rate_mono (hLoFAR_le_pwLoQ hd)

private theorem realHazard_le_hW2 {wide : Bool} {d : ℕ} (hd : 11 ≤ d) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hW2 := by
  rw [hW2_eq_champ]
  apply rate_mono
  cases wide <;> simp only [age, Bool.false_eq_true, if_false, if_true, realHazard] <;>
    split_ifs <;> first | omega | decide

private theorem realHazard_le_hW10 {wide : Bool} {d : ℕ} (hd : 10 ≤ d) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hW10 := by
  rw [hW10_eq_champ]
  apply rate_mono
  cases wide <;> simp only [age, Bool.false_eq_true, if_false, if_true, realHazard] <;>
    split_ifs <;> first | omega | decide

private theorem realHazard_le_hW10_c2 (d : ℕ) :
    Closure.rate (realHazard champHazardParams (.rC2 d)) ≤ hW10 := by
  rw [hW10_eq_champ]
  exact rate_mono (realHazard_rC2_le_hW10 champHazardParams d)

private theorem realHazard_le_hFAR {wide : Bool} {d : ℕ} (hd : 15 ≤ d) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hFAR := by
  rw [hFAR_eq_champ]
  apply rate_mono
  cases wide <;> simp only [age, Bool.false_eq_true, if_false, if_true, realHazard] <;>
    split_ifs <;> first | omega | decide

private theorem realHazard_le_hMAX (wide : Bool) (d : ℕ) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hMAX := by
  rw [hMAX_eq_champ]
  exact rate_mono (realHazard_bounds champHazardParams (age wide d)).2

private theorem realHazard_zero_c2 {d : ℕ} (hd : d ≤ 9) :
    Closure.rate (realHazard champHazardParams (.rC2 d)) = 0 := by
  simp [realHazard, hd, Closure.rate, GateC.Renewal.Q.zero, GateC.Renewal.Q.ofNat]

private theorem realHazard_zero_c4 {d : ℕ} (hd : d ≤ 8) :
    Closure.rate (realHazard champHazardParams (.rC4 d)) = 0 := by
  simp [realHazard, hd, Closure.rate, GateC.Renewal.Q.zero, GateC.Renewal.Q.ofNat]

private theorem stepLe_far_s1W : StepLe (.ofR .FAR) (.ofR .S1_W) :=
  rstateLe_trans rstateLe_far_w2l (rstateLe_trans rstateLe_w2l_w2
    (rstateLe_trans rstateLe_w2_w1W rstateLe_w1W_s1W))

private theorem stepLe_w2l_s1W : StepLe (.ofR .W2L) (.ofR .S1_W) :=
  rstateLe_trans rstateLe_w2l_w2 (rstateLe_trans rstateLe_w2_w1W rstateLe_w1W_s1W)

private theorem stepLe_w2_s1W : StepLe (.ofR .W2) (.ofR .S1_W) :=
  rstateLe_trans rstateLe_w2_w1W rstateLe_w1W_s1W

private theorem stepLe_w1a_s1W : StepLe (.ofR .W1_a) (.ofR .S1_W) :=
  rstateLe_trans rstateLe_w1a_w1W rstateLe_w1W_s1W

private theorem stepLe_w1b_s1W : StepLe (.ofR .W1_b) (.ofR .S1_W) :=
  rstateLe_trans rstateLe_w1b_w1W rstateLe_w1W_s1W

/-- Core 1-step dominance lemma: for any `(wide, d, u, st)` satisfying `offDom`, any real
hazards `z₁, z₂ ∈ [pwLoQ d, realHazard (age wide d)]`, and any monotone continuation `F`,
the exact 5-branch real off-path step is bounded above by `stepEval u st F`. -/
theorem offDom_step_le {wide : Bool} {d : ℕ} {u : Fin 5} {st : StepState}
    (hdom : offDom wide d u st)
    (F : StepState → Bool → Bool → ℚ)
    (hF : ∀ s1 s2 mc1 mc2 mw1 mw2,
      StepLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      F s1 mc1 mw1 ≤ F s2 mc2 mw2)
    {z₁ z₂ : ℚ}
    (hz1_lo : Closure.rate (pwLoQ d) ≤ z₁)
    (hz1_hi : z₁ ≤ Closure.rate (realHazard champHazardParams (age wide d)))
    (hz2_lo : Closure.rate (pwLoQ d) ≤ z₂)
    (hz2_hi : z₂ ≤ Closure.rate (realHazard champHazardParams (age wide d))) :
    (z₁ / 2) * F (.ofR .ON_0) false false + (z₁ / 2) * F (bktOf u) false false +
    (z₂ / 2) * F (bktOf u) true false + (z₂ / 2) * F .C4_0 false true +
    (1 - z₁ - z₂) * F st false false ≤
    stepEval u st F := by
  have hnn : 0 ≤ Closure.rate (pwLoQ d) := pwLoQ_rate_nonneg d
  have hzero_case : Closure.rate (realHazard champHazardParams (age wide d)) = 0 →
      (z₁ / 2) * F (.ofR .ON_0) false false + (z₁ / 2) * F (bktOf u) false false +
      (z₂ / 2) * F (bktOf u) true false + (z₂ / 2) * F .C4_0 false true +
      (1 - z₁ - z₂) * F st false false = F st false false := by
    intro h0
    have h1 : z₁ = 0 := by linarith
    have h2 : z₂ = 0 := by linarith
    rw [h1, h2]
    ring
  have hsand : ∀ {s : RState} {hl hh : ℚ},
      StepLe (.ofR s) (.ofR .S1_W) →
      hl ≤ Closure.rate (pwLoQ d) → Closure.rate (realHazard champHazardParams (age wide d)) ≤ hh →
      (z₁ / 2) * F (.ofR .ON_0) false false + (z₁ / 2) * F (bktOf u) false false +
      (z₂ / 2) * F (bktOf u) true false + (z₂ / 2) * F .C4_0 false true +
      (1 - z₁ - z₂) * F (.ofR s) false false ≤
      sandwichEval u hl hh (.ofR s) F := by
    intro s hl hh hleS hlo hhi
    exact sandwich_step_le StepLe F hF
      rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W hleS) (stepLe_to_c2W_of_le_s1W hleS)
      (stepLe_to_c4IN_of_le_s1W hleS)
      (hlo.trans hz1_lo) (hz1_hi.trans hhi) (hlo.trans hz2_lo) (hz2_hi.trans hhi)
  cases st with
  | C2_0a =>
    obtain ⟨rfl, hd⟩ := hdom
    rw [stepEval, hzero_case (realHazard_zero_c2 (by omega))]
  | C2_0b =>
    obtain ⟨rfl, hd⟩ := hdom
    rw [stepEval, hzero_case (realHazard_zero_c2 (by omega))]
  | C4_0 =>
    obtain ⟨rfl, hd⟩ := hdom
    rw [stepEval, hzero_case (realHazard_zero_c4 (by omega))]
  | C2_W | C4_IN => exact False.elim hdom
  | ofR r =>
    cases r with
    | S1_a =>
      obtain ⟨rfl, hd⟩ := hdom
      rw [stepEval, hzero_case (realHazard_zero_c2 (by omega))]
    | S1_b =>
      obtain ⟨rfl, _, hd⟩ := hdom
      rw [stepEval, hzero_case (realHazard_zero_c2 (by omega))]
    | C4_1 =>
      obtain ⟨rfl, _, hd⟩ := hdom
      rw [stepEval, hzero_case (realHazard_zero_c4 (by omega))]
    | W1_a =>
      obtain ⟨rfl, hd⟩ := hdom
      rw [stepEval]
      refine hsand stepLe_w1a_s1W ?_ ?_
      · fin_cases u <;> simp only [w1aLo] at *
        · exact hnn
        · exact hnn
        · exact hnn
        · exact pwLoQ_rate_ge_12 (by omega)
        · exact pwLoQ_rate_ge_13 (by omega)
      · fin_cases u <;> simp only [w1aHi, age, Bool.false_eq_true, if_false] at *
        · rw [realHazard_zero_c2 (by omega)]
        · exact realHazard_le_hW10_c2 d
        · exact realHazard_le_hW2 (wide := false) (by omega)
        · exact realHazard_le_hW2 (wide := false) (by omega)
        · exact realHazard_le_hW2 (wide := false) (by omega)
    | W1_b =>
      obtain ⟨rfl, hd1, hd2⟩ := hdom
      rw [stepEval]
      refine hsand stepLe_w1b_s1W hnn ?_
      fin_cases u <;> simp only [w1bHi, age, Bool.false_eq_true, if_false] at *
      · rw [realHazard_zero_c2 (by omega)]
      · rw [realHazard_zero_c2 (by omega)]
      · exact realHazard_le_hW10_c2 d
      · exact realHazard_le_hW10_c2 d
      · exact realHazard_le_hW10_c2 d
    | W2L =>
      dsimp only [offDom] at hdom
      rw [stepEval]
      refine hsand stepLe_w2l_s1W ?_ ?_
      · fin_cases u <;> simp only [w2lLo] at *
        · exact hnn
        · exact pwLoQ_rate_ge_12 (by omega)
        · exact pwLoQ_rate_ge_13 (by omega)
        · exact pwLoQ_rate_ge_14 (by omega)
        · rw [hLoFAR_eq_champ]; exact rate_mono (hLoFAR_le_pwLoQ (by omega))
      · fin_cases u <;> simp only [w2lHi] at *
        · exact realHazard_le_hW2 (by omega)
        · exact realHazard_le_hW2 (by omega)
        · exact realHazard_le_hW2 (by omega)
        · exact realHazard_le_hW2 (by omega)
        · exact realHazard_le_hFAR (by omega)
    | W2 =>
      dsimp only [offDom] at hdom
      rw [stepEval]
      refine hsand stepLe_w2_s1W ?_ ?_
      · fin_cases u <;> simp only [w2Lo] at *
        · exact hnn
        · exact hnn
        · exact pwLoQ_rate_ge_12 (by omega)
        · exact pwLoQ_rate_ge_13 (by omega)
        · exact pwLoQ_rate_ge_14 (by omega)
      · fin_cases u <;> simp only [w2Hi] at *
        · exact realHazard_le_hW10 (by omega)
        · exact realHazard_le_hW2 (by omega)
        · exact realHazard_le_hW2 (by omega)
        · exact realHazard_le_hW2 (by omega)
        · exact realHazard_le_hW2 (by omega)
    | FAR =>
      dsimp only [offDom] at hdom
      rw [stepEval]
      refine hsand stepLe_far_s1W ?_ (realHazard_le_hFAR hdom)
      rw [hLoFAR_eq_champ]
      exact rate_mono (hLoFAR_le_pwLoQ (by omega))
    | C4_2 =>
      rw [stepEval, collapseEval]
      have hz1_max : z₁ ≤ hMAX := hz1_hi.trans (realHazard_le_hMAX wide d)
      have hz2_max : z₂ ≤ hMAX := hz2_hi.trans (realHazard_le_hMAX wide d)
      have hz1_nn : 0 ≤ z₁ := hnn.trans hz1_lo
      have hz2_nn : 0 ≤ z₂ := hnn.trans hz2_lo
      have gON0  : F (.ofR .ON_0) false false ≤ F (.ofR .ON_P) false false :=
        hF _ _ _ _ _ _ rstateLe_on0_onP id id
      have gC20a : F (bktOf u) false false ≤ F (.ofR .MAX) false false :=
        hF _ _ _ _ _ _ (stepLe_bktOf_max u) id id
      have gC20b : F (bktOf u) true false ≤ F (.ofR .MAX) true false :=
        hF _ _ _ _ _ _ (stepLe_bktOf_max u) id id
      have gC40  : F .C4_0 false true ≤ F (.ofR .MAX) false true :=
        hF _ _ _ _ _ _ stepLe_c40_max id id
      have gsP   : F (.ofR .C4_2) false false ≤ F (.ofR .ON_P) false false :=
        hF _ _ _ _ _ _ rstateLe_c42_onP id id
      have gsMa  : F (.ofR .C4_2) false false ≤ F (.ofR .MAX) false false :=
        hF _ _ _ _ _ _ rstateLe_c42_max id id
      have gsMb  : F (.ofR .C4_2) false false ≤ F (.ofR .MAX) true false :=
        hF _ _ _ _ _ _ rstateLe_c42_max (by simp) id
      have gsMc  : F (.ofR .C4_2) false false ≤ F (.ofR .MAX) false true :=
        hF _ _ _ _ _ _ rstateLe_c42_max id (by simp)
      nlinarith
    | ON_0 | ON_W | S1_W | W1_W | MAX | ON_P | ADJ1 | C4_1W =>
      exact False.elim hdom

/-! ### 4. Core Single-Donor Backward Induction (`single_layer_dom_on`, `single_layer_dom_off`) -/

/-- Intra-block offset `l % 5 : Fin 5`. -/
def uOf (l : ℕ) : Fin 5 :=
  ⟨l % 5, Nat.mod_lt l (by decide)⟩

theorem nextU_uOf (l : ℕ) : nextU (uOf l) = uOf (l + 1) := by
  apply Fin.ext
  simp only [nextU, uOf]
  omega

/-- Monotonicity and nonnegativity hypothesis on a remaining-trace payoff `G`. -/
def MonoG (rem : ℕ) (G : (Fin rem → Bool × Bool) → Bool → ℚ) : Prop :=
  (∀ tr b, 0 ≤ G tr b) ∧
  (∀ t1 t2 b1 b2, traceLe t1 t2 → (b1 = true → b2 = true) → G t1 b1 ≤ G t2 b2)

theorem monoG_cons {rem : ℕ} {G : (Fin (rem + 1) → Bool × Bool) → Bool → ℚ}
    (hG : MonoG (rem + 1) G) (mc mw : Bool) :
    MonoG rem (fun rest b => G (Fin.cons (mc, mw) rest) b) :=
  ⟨fun _ b => hG.1 _ b,
   fun _ _ _ _ ht hb => hG.2 _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) hb⟩

private theorem pCard_branch_eq (p : Pos) {l : ℕ} (hl : l < 49) (b : Bool) :
    pCard (fun a : PathID => (pathOf p a).branch l = b) = 2 ^ 49 := by
  have h1 := count_window_path p (n := l + 1) (d := 1) (by omega)
    (fun k => decide (k = b.toNat)) Finset.univ
  have heqv :
      pCard (fun a : PathID => (pathOf p a).branch l = b) =
      pCard (fun a : PathID =>
        decide ((code (l + 1) 1 (pathOf p a)).val = b.toNat) = true ∧
          (splitRankPath p (l + 1) 1 (by omega) a).2 ∈
            (Finset.univ : Finset (OutsidePath (l + 1) 1))) := by
    refine pCard_ext fun a => ?_
    simp only [Finset.mem_univ, and_true, decide_eq_true_eq]
    have hc : (code (l + 1) 1 (pathOf p a)).val = ((pathOf p a).branch l).toNat := by
      simp [code, GateA.PrimeRing.bitsVal, window, pathBit, bits, bit]
    rw [hc]
    cases (pathOf p a).branch l <;> cases b <;> decide
  rw [heqv, pCard_eq_card, h1]
  have hlen : ((List.range (2 ^ 1)).filter fun k => decide (k = b.toNat)).length = 1 := by
    cases b <;> decide
  rw [hlen, one_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- Exact 1/2 split of any `(l + 1)`-bit prefix event by the independent next bit `branch l` (`pCard`). -/
theorem split_half_branch_pCard (p : Pos) {l : ℕ} (hl : l < 49) (b : Bool) (A : PathID → Prop)
    (hApre : ∀ a1 a2, (splitPath (l + 1) (by omega) a1).1 = (splitPath (l + 1) (by omega) a2).1 →
      (A a1 ↔ A a2)) :
    (pCard (fun a : PathID => A a ∧ (pathOf p a).branch l = b) : ℚ) =
      (1 / 2) * (pCard A : ℚ) := by
  have hmul := pCard_splitPath_mul (l + 1) (by omega) A (fun a => (pathOf p a).branch l = b)
    hApre (fun a1 a2 hab => by
      rw [pathOf_branch_depends_suffix p (l + 1) (by omega) hab le_rfl])
  rw [pCard_branch_eq p hl b] at hmul
  have hq :
      (pCard (fun a : PathID => A a ∧ (pathOf p a).branch l = b) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
      (pCard A : ℚ) * ((2 ^ 49 : ℕ) : ℚ) := by
    exact_mod_cast hmul
  have hpow : ((2 ^ 50 : ℕ) : ℚ) = 2 * ((2 ^ 49 : ℕ) : ℚ) := by
    rw [show 2 ^ 50 = 2 * 2 ^ 49 by omega, Nat.cast_mul, Nat.cast_ofNat]
  have h49 : ((2 ^ 49 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos 49).ne'
  rw [hpow, mul_left_comm] at hq
  apply mul_right_cancel₀ h49
  rw [mul_assoc, ← hq]
  ring

/-- Exact 1/2 split of any `(l + 1)`-bit prefix event by the independent next bit `branch l`. -/
theorem split_half_branch (p : Pos) {l : ℕ} (hl : l < 49) (b : Bool)
    (A : PathID → Prop) [DecidablePred A]
    (hApre : ∀ a1 a2, (splitPath (l + 1) (by omega) a1).1 = (splitPath (l + 1) (by omega) a2).1 →
      (A a1 ↔ A a2))
    [DecidablePred (fun a => A a ∧ (pathOf p a).branch l = b)] :
    ((Finset.univ.filter fun a : PathID => A a ∧ (pathOf p a).branch l = b).card : ℚ) =
      (1 / 2) * ((Finset.univ.filter A).card : ℚ) := by
  rw [← pCard_eq_card (fun a : PathID => A a ∧ (pathOf p a).branch l = b), ← pCard_eq_card A]
  exact split_half_branch_pCard p hl b A hApre

/-- Exact deterministic reset-value formulas for the 4 non-miss transitions. -/
private theorem reset_ne_zero {wide : Bool} {u : ℤ} (hu : reset wide u) :
    u % (RING_M : ℤ) ≠ 0 := by
  cases wide
  · rcases hu with rfl | rfl <;> decide
  · rcases hu with (rfl | rfl) | (rfl | rfl) | rfl | rfl <;> decide

theorem alivePath_ne_zero (p : Pos) (r : Route) {l₀ d : ℕ} {u₀ : ℤ} {wide : Bool}
    (hu₀ : reset wide u₀) (a : PathID)
    (hdel : delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ))
    (hal : alivePath p r l₀ d u₀ a) :
    delta (pathOf p a) r (l₀ + d) ≠ 0 := by
  induction d with
  | zero =>
    rw [Nat.add_zero, hdel]
    exact reset_ne_zero hu₀
  | succ k ih =>
    have halk : alivePath p r l₀ k u₀ a := fun j hj => hal j (by omega)
    have hnek : delta (pathOf p a) r (l₀ + k) ≠ 0 := ih halk
    have hidx : (pathOf p a).index (l₀ + k) ≠ r.index (l₀ + k) :=
      mt (delta_zero (pathOf p a) r (l₀ + k)).mpr hnek
    have hnot := (alivePath_iff_delta p r l₀ (k + 1) u₀ a hdel).mp hal k (Nat.lt_succ_self k)
    have hmiss := off_step_miss (pathOf p a) r (l₀ + k) hidx hnot.1 hnot.2
    rw [← Nat.add_assoc]
    exact mt (delta_zero (pathOf p a) r (l₀ + k + 1)).mp hmiss.1

private theorem on_step_diff_delta (h r : Route) (l : ℕ)
    (hi : h.index l = r.index l) (hb : h.branch l ≠ r.branch l) :
    delta h r (l + 1) = (if r.branch l then (-2 : ℤ) else 2) % (RING_M : ℤ) := by
  rw [delta_step, (delta_zero h r l).mpr hi]
  cases ha : r.branch l <;> cases hc : h.branch l
  · exact (hb (hc.trans ha.symm)).elim
  · simp only [bits, ha, hc, Bool.false_eq_true, ↓reduceIte]
    exact (by decide +kernel : geom.stepU 0 (bit true) (bit false) = 2 % (RING_M : ℤ))
  · simp only [bits, ha, hc, ↓reduceIte]
    exact (by decide +kernel : geom.stepU 0 (bit false) (bit true) = (-2 : ℤ) % (RING_M : ℤ))
  · exact (hb (hc.trans ha.symm)).elim

private theorem off_step_pJoin_same_delta (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ))
    (hb : h.branch l = r.branch l) :
    delta h r (l + 1) = (if r.branch l then (2 : ℤ) else -2) % (RING_M : ℤ) := by
  rw [delta_step, hd, bits, bits, hb]
  cases ha : r.branch l
  · simp only [bit, Bool.toNat_false, GateA.PrimeRing.pJoin, Bool.false_eq_true, ↓reduceIte]
    decide +kernel
  · simp only [bit, Bool.toNat_true, GateA.PrimeRing.pJoin, ↓reduceIte]
    decide +kernel

private theorem off_step_other_same_delta (h r : Route) (l : ℕ)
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

private theorem off_step_other_diff_delta (h r : Route) (l : ℕ)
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

private theorem reset_ite_pm2 (b : Bool) : reset false (if b then (-2 : ℤ) else 2) := by
  cases b <;> simp [reset]

private theorem reset_ite_mp2 (b : Bool) : reset false (if b then (2 : ℤ) else -2) := by
  cases b <;> simp [reset]

private theorem reset_ite_pm4 (b : Bool) : reset true (if b then (-4 : ℤ) else 4) := by
  cases b <;> simp [reset]

private theorem pJoin_targets (b : Bool) : targets (GateA.PrimeRing.pJoin (bit b)) := by
  cases b <;> simp [targets, GateA.PrimeRing.pJoin, bit]

private theorem pJoin_ne_other (b : Bool) :
    GateA.PrimeRing.pJoin (bit b) % (RING_M : ℤ) ≠
      GateA.PrimeRing.pJoin (bit (!b)) % (RING_M : ℤ) := by
  cases b <;> decide

/-- Simultaneous backward induction proving exact unnormalized single-donor renewal domination
for both `ON` and `OFF` states at every remaining horizon `rem` (`l + rem = 49`). -/
theorem single_layer_dom (p : Pos) (r : Route) :
    ∀ (rem : ℕ) (l : ℕ) (_hl : l + rem = 49)
      (G : (Fin rem → Bool × Bool) → Bool → ℚ) (_hG : MonoG rem G),
      (∀ (E : PathID → Prop),
        (∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
          (E a ↔ E b)) →
        (∀ a, E a → delta (pathOf p a) r l = 0) →
        pSum E (fun a => G (remTrace p r a l rem) (termOn p r a)) ≤
          (pCard E : ℚ) *
            chainEval rem (uOf l) (.ofR .ON_0) (fun tr stF => G tr (isOn stF))) ∧
      (∀ (l₀ : ℕ) (_hl₀ : l₀ ≤ l) (wide : Bool) (u₀ : ℤ) (_hu₀ : reset wide u₀)
        (E : PathID → Prop),
        (∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
          (E a ↔ E b)) →
        (∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ)) →
        ∀ (st : StepState), offDom wide (l - l₀) (uOf l) st →
        pSum (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a)
          (fun a => G (remTrace p r a l rem) (termOn p r a)) ≤
          (pCard (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a) : ℚ) *
            chainEval rem (uOf l) st (fun tr stF => G tr (isOn stF))) := by
  intro rem
  induction rem with
  | zero =>
    intro l hl G hG
    have hl49 : l = 49 := by omega
    subst hl49
    constructor
    · intro E _ hEon
      simp only [chainEval, isOn]
      rw [pSum_congr (fun a hEa => by
        have hon : (pathOf p a).index 49 = r.index 49 :=
          (delta_zero (pathOf p a) r 49).mp (hEon a hEa)
        rw [remTrace_zero, termOn, decide_eq_true hon]), pSum_const]
    · intro l₀ hl₀ wide u₀ hu₀ E _ hEdel st _
      simp only [chainEval]
      refine pSum_le_const fun a ⟨hEa, hal⟩ => ?_
      have hne := alivePath_ne_zero p r hu₀ a (hEdel a hEa) hal
      rw [Nat.add_sub_of_le hl₀] at hne
      have hidx : (pathOf p a).index 49 ≠ r.index 49 :=
        mt (delta_zero (pathOf p a) r 49).mpr hne
      rw [remTrace_zero, termOn, decide_eq_false hidx]
      exact hG.2 _ _ false (isOn st) (traceLe_refl _) (by simp)
  | succ rem ih =>
    intro l hl G hG
    let F : StepState → Bool → Bool → ℚ := fun st' mc mw =>
      chainEval rem (uOf (l + 1)) (nextStepState (uOf l) st')
        (fun rest stF => G (Fin.cons (mc, mw) rest) (isOn stF))
    have hF_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
        StepLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
        F s1 mc1 mw1 ≤ F s2 mc2 mw2 := by
      intro s1 s2 mc1 mc2 mw1 mw2 hs hmc hmw
      have h1 : F s1 mc1 mw1 ≤ F s1 mc2 mw2 :=
        chainEval_mono_fun rem (uOf (l + 1)) (nextStepState (uOf l) s1) fun rest stF =>
          hG.2 _ _ _ _ (traceLe_cons ⟨hmc, hmw⟩ (traceLe_refl rest)) id
      have h2 : F s1 mc2 mw2 ≤ F s2 mc2 mw2 :=
        chainEval_mono rem (uOf (l + 1)) _ (nextStepState_mono (uOf l) hs)
          fun t1 t2 st1 st2 ht hst =>
            hG.2 _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) (isOn_mono hst)
      exact h1.trans h2
    have hchain_eq : ∀ st : StepState,
        chainEval (rem + 1) (uOf l) st (fun tr stF => G tr (isOn stF)) =
          stepEval (uOf l) st F := by
      intro st
      simp only [chainEval, nextU_uOf, F]
    have hih_on := fun mc mw => (ih (l + 1) (by omega) _ (monoG_cons hG mc mw)).1
    have hih_off := fun mc mw => (ih (l + 1) (by omega) _ (monoG_cons hG mc mw)).2
    have hprefix_ext : ∀ {m : ℕ} (hm : m ≤ l + 1) (P : PathID → Prop),
        (∀ a b, (splitPath m (by omega) a).1 = (splitPath m (by omega) b).1 → (P a ↔ P b)) →
        (∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
          (P a ↔ P b)) := by
      intro m hm P hP a b hab
      refine hP a b ?_
      apply Fin.ext
      have hval : a.val % 2 ^ (l + 1) = b.val % 2 ^ (l + 1) := congrArg Fin.val hab
      have hpow : 2 ^ m ∣ 2 ^ (l + 1) := Nat.pow_dvd_pow 2 hm
      calc a.val % 2 ^ m = (a.val % 2 ^ (l + 1)) % 2 ^ m := (Nat.mod_mod_of_dvd _ hpow).symm
        _ = (b.val % 2 ^ (l + 1)) % 2 ^ m := by rw [hval]
        _ = b.val % 2 ^ m := Nat.mod_mod_of_dvd _ hpow
    have hprefix_ext2 : ∀ (P : PathID → Prop),
        (∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
          (P a ↔ P b)) →
        ∀ (c : Bool),
        (∀ a b, (splitPath (l + 2) (by omega) a).1 = (splitPath (l + 2) (by omega) b).1 →
          ((P a ∧ (pathOf p a).branch l = c) ↔ (P b ∧ (pathOf p b).branch l = c))) := by
      intro P hP c a b hab
      have h1 : (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 := by
        apply Fin.ext
        have hval : a.val % 2 ^ (l + 2) = b.val % 2 ^ (l + 2) := congrArg Fin.val hab
        have hpow : 2 ^ (l + 1) ∣ 2 ^ (l + 2) := Nat.pow_dvd_pow 2 (by omega)
        calc a.val % 2 ^ (l + 1) = (a.val % 2 ^ (l + 2)) % 2 ^ (l + 1) :=
              (Nat.mod_mod_of_dvd _ hpow).symm
          _ = (b.val % 2 ^ (l + 2)) % 2 ^ (l + 1) := by rw [hval]
          _ = b.val % 2 ^ (l + 1) := Nat.mod_mod_of_dvd _ hpow
      have hbr := pathOf_branch_depends_prefix p (l + 2) (by omega) hab (l := l) (by omega)
      exact and_congr (hP a b h1) (by rw [hbr])
    constructor
    -- (1) ON step
    · intro E hEpre hEon
      rw [hchain_eq, stepEval]
      let Esame : PathID → Prop := fun a => E a ∧ (pathOf p a).branch l = r.branch l
      let Ediff : PathID → Prop := fun a => E a ∧ (pathOf p a).branch l = !r.branch l
      have hsplit_sum :
          pSum E (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
          pSum Esame (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
          pSum Ediff (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
        rw [pSum_disj2 E (fun a => (pathOf p a).branch l = r.branch l)]
        congr 1
        refine pSum_ext _ fun a => and_congr_right fun _ => ?_
        cases (pathOf p a).branch l <;> cases r.branch l <;> simp
      rw [hsplit_sum]
      have hsame_le :
          pSum Esame (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
            (pCard Esame : ℚ) * F (.ofR .ON_0) false true := by
        have htr : ∀ a, Esame a →
            G (remTrace p r a l (rem + 1)) (termOn p r a) =
              G (Fin.cons (false, true) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
          intro a ⟨hEa, hbr⟩
          have hi := (delta_zero (pathOf p a) r l).mp (hEon a hEa)
          obtain ⟨_, hsib, hne⟩ := on_step_same (pathOf p a) r l hi hbr
          rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hne, hsib]
        rw [pSum_congr htr]
        have hnext : nextStepState (uOf l) (.ofR .ON_0) = .ofR .ON_0 := by
          unfold nextStepState; split_ifs <;> rfl
        simpa only [F, hnext] using hih_on false true Esame (hprefix_ext2 E hEpre (r.branch l))
          (fun a ⟨hEa, hbr⟩ => (delta_zero (pathOf p a) r (l + 1)).mpr
            (on_step_same (pathOf p a) r l ((delta_zero _ _ _).mp (hEon a hEa)) hbr).1)
      have hdiff_le :
          pSum Ediff (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
            (pCard Ediff : ℚ) * F (bktOf (uOf l)) true false := by
        let u1 : ℤ := if r.branch l then -2 else 2
        have htr : ∀ a, Ediff a →
            G (remTrace p r a l (rem + 1)) (termOn p r a) =
              G (Fin.cons (true, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
          intro a ⟨hEa, hbr⟩
          have hi := (delta_zero (pathOf p a) r l).mp (hEon a hEa)
          have hne : (pathOf p a).branch l ≠ r.branch l := by
            rw [hbr]; cases r.branch l <;> decide
          obtain ⟨hcut, hsib, _⟩ := on_step_diff (pathOf p a) r l hi hne
          rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hcut, hsib]
        rw [pSum_congr htr]
        have hal0 : ∀ a, (Ediff a ∧ alivePath p r (l + 1) 0 u1 a) ↔ Ediff a := fun a => by
          simp [alivePath]
        have hdom1 : offDom false 0 (uOf (l + 1)) (nextStepState (uOf l) (bktOf (uOf l))) := by
          rw [← nextU_uOf]; exact offDom_reset_c2 (uOf l)
        have h0 := hih_off true false (l + 1) le_rfl false u1 (reset_ite_pm2 (r.branch l))
          Ediff (hprefix_ext2 E hEpre (!r.branch l))
          (fun a ⟨hEa, hbr⟩ => on_step_diff_delta (pathOf p a) r l
            ((delta_zero _ _ _).mp (hEon a hEa)) (by rw [hbr]; cases r.branch l <;> decide))
          (nextStepState (uOf l) (bktOf (uOf l))) (by simpa only [Nat.sub_self] using hdom1)
        simp only [Nat.sub_self, F] at h0 ⊢
        rw [pSum_ext _ hal0, pCard_ext hal0] at h0
        exact h0
      have hc1 := split_half_branch_pCard p (by omega) (r.branch l) E hEpre
      have hc2 := split_half_branch_pCard p (by omega) (!r.branch l) E hEpre
      have hsum_le := add_le_add hsame_le hdiff_le
      simp only [Esame, Ediff] at hsum_le
      rw [hc1, hc2] at hsum_le
      linarith
    -- (2) OFF step
    · intro l₀ hl₀ wide u₀ hu₀ E hEpre hEdel st hdom
      let d : ℕ := l - l₀
      have hd_eq : l₀ + d = l := Nat.add_sub_of_le hl₀
      have hd_lt : d < 49 := by omega
      let A : PathID → Prop := fun a => E a ∧ alivePath p r l₀ d u₀ a
      have hApre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
          (A a ↔ A b) := by
        intro a b hab
        refine and_congr (hprefix_ext (by omega) E hEpre a b hab) ?_
        have hab' : (splitPath (l₀ + d + 1) (by omega) a).1 =
            (splitPath (l₀ + d + 1) (by omega) b).1 := by
          apply Fin.ext
          simpa only [splitPath, Equiv.coe_fn_mk, hd_eq] using congrArg Fin.val hab
        exact alivePath_depends_prefix p r (l := l₀) (j := d) (by omega) u₀ hab'
      let y1 : ℤ := GateA.PrimeRing.pJoin (bits r l)
      let y2 : ℤ := GateA.PrimeRing.pJoin (bit (!r.branch l))
      let Ajoin : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = y1 % (RING_M : ℤ)
      let Aoth  : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = y2 % (RING_M : ℤ)
      let Amiss : PathID → Prop := fun a =>
        A a ∧ delta (pathOf p a) r l ≠ y1 % (RING_M : ℤ) ∧ delta (pathOf p a) r l ≠ y2 % (RING_M : ℤ)
      have hAjoin_pre : ∀ a b,
          (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
          (Ajoin a ↔ Ajoin b) := fun a b hab =>
        and_congr (hApre a b hab)
          (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (by omega)])
      have hAoth_pre : ∀ a b,
          (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
          (Aoth a ↔ Aoth b) := fun a b hab =>
        and_congr (hApre a b hab)
          (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (by omega)])
      have hy_ne : y1 % (RING_M : ℤ) ≠ y2 % (RING_M : ℤ) := pJoin_ne_other (r.branch l)
      have hoth_iff : ∀ a,
          ((A a ∧ delta (pathOf p a) r l ≠ y1 % (RING_M : ℤ)) ∧
            delta (pathOf p a) r l = y2 % (RING_M : ℤ)) ↔ Aoth a := fun a =>
        ⟨fun ⟨⟨hA, _⟩, h2⟩ => ⟨hA, h2⟩, fun ⟨hA, h2⟩ => ⟨⟨hA, h2.symm ▸ hy_ne.symm⟩, h2⟩⟩
      have hmiss_iff0 : ∀ a,
          ((A a ∧ delta (pathOf p a) r l ≠ y1 % (RING_M : ℤ)) ∧
            ¬ delta (pathOf p a) r l = y2 % (RING_M : ℤ)) ↔ Amiss a := fun a => by
        simp only [Amiss, and_assoc]
      have hpart_sum :
          pSum A (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
          pSum Ajoin (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
          pSum Aoth (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
          pSum Amiss (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
        rw [pSum_disj2 A (fun a => delta (pathOf p a) r l = y1 % (RING_M : ℤ)),
          pSum_disj2 (fun a => A a ∧ delta (pathOf p a) r l ≠ y1 % (RING_M : ℤ))
            (fun a => delta (pathOf p a) r l = y2 % (RING_M : ℤ)),
          ← add_assoc, pSum_ext _ hoth_iff, pSum_ext _ hmiss_iff0]
      have hpart_card :
          (pCard A : ℚ) = (pCard Ajoin : ℚ) + (pCard Aoth : ℚ) + (pCard Amiss : ℚ) := by
        have hnat : pCard A = pCard Ajoin + pCard Aoth + pCard Amiss := by
          rw [pCard_disj2 A (fun a => delta (pathOf p a) r l = y1 % (RING_M : ℤ)),
            pCard_disj2 (fun a => A a ∧ delta (pathOf p a) r l ≠ y1 % (RING_M : ℤ))
              (fun a => delta (pathOf p a) r l = y2 % (RING_M : ℤ)),
            ← add_assoc, pCard_ext hoth_iff, pCard_ext hmiss_iff0]
        exact_mod_cast hnat
      obtain ⟨z₁, hz1_eq, hz1_lo, hz1_hi⟩ :=
        conditional_pwLo_sandwich_pCard_all p r (l₀ := l₀) (d := d) (by omega) hd_lt hu₀
          (pJoin_targets (r.branch l)) E hEpre hEdel
      obtain ⟨z₂, hz2_eq, hz2_lo, hz2_hi⟩ :=
        conditional_pwLo_sandwich_pCard_all p r (l₀ := l₀) (d := d) (by omega) hd_lt hu₀
          (pJoin_targets (!r.branch l)) E hEpre hEdel
      have hc_join : (pCard Ajoin : ℚ) = (pCard A : ℚ) * z₁ := by
        have heq : pCard Ajoin = pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧
            delta (pathOf p a) r (l₀ + d) = y1 % (RING_M : ℤ)) :=
          pCard_ext fun a => by simp only [Ajoin, A, hd_eq, and_assoc]
        rw [heq]; exact hz1_eq
      have hc_oth : (pCard Aoth : ℚ) = (pCard A : ℚ) * z₂ := by
        have heq : pCard Aoth = pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧
            delta (pathOf p a) r (l₀ + d) = y2 % (RING_M : ℤ)) :=
          pCard_ext fun a => by simp only [Aoth, A, hd_eq, and_assoc]
        rw [heq]; exact hz2_eq
      have hc_miss : (pCard Amiss : ℚ) = (pCard A : ℚ) * (1 - z₁ - z₂) := by
        linarith
      -- Bound Ajoin
      have hjoin_le :
          pSum Ajoin (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
            (pCard Ajoin : ℚ) *
              ((1 / 2) * F (.ofR .ON_0) false false + (1 / 2) * F (bktOf (uOf l)) false false) := by
        let Jdiff : PathID → Prop := fun a => Ajoin a ∧ (pathOf p a).branch l = !r.branch l
        let Jsame : PathID → Prop := fun a => Ajoin a ∧ (pathOf p a).branch l = r.branch l
        have hjsplit :
            pSum Ajoin (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
            pSum Jdiff (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
            pSum Jsame (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
          rw [pSum_disj2 Ajoin (fun a => (pathOf p a).branch l = !r.branch l)]
          congr 1
          refine pSum_ext _ fun a => and_congr_right fun _ => ?_
          cases (pathOf p a).branch l <;> cases r.branch l <;> simp
        rw [hjsplit]
        have hj1 :
            pSum Jdiff (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
              (pCard Jdiff : ℚ) * F (.ofR .ON_0) false false := by
          have htr : ∀ a, Jdiff a →
              G (remTrace p r a l (rem + 1)) (termOn p r a) =
                G (Fin.cons (false, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
            intro a ⟨⟨_, hdel⟩, hbr⟩
            obtain ⟨_, hne1, hne2⟩ := off_step_pJoin_diff (pathOf p a) r l hdel
              (by rw [hbr]; cases r.branch l <;> decide)
            rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hne1, hne2]
          rw [pSum_congr htr]
          have hnext : nextStepState (uOf l) (.ofR .ON_0) = .ofR .ON_0 := by
            unfold nextStepState; split_ifs <;> rfl
          simpa only [F, hnext] using hih_on false false Jdiff (hprefix_ext2 Ajoin hAjoin_pre (!r.branch l))
            (fun a ⟨⟨_, hdel⟩, hbr⟩ => (delta_zero _ _ _).mpr
              (off_step_pJoin_diff (pathOf p a) r l hdel (by rw [hbr]; cases r.branch l <;> decide)).1)
        have hj2 :
            pSum Jsame (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
              (pCard Jsame : ℚ) * F (bktOf (uOf l)) false false := by
          let u1 : ℤ := if r.branch l then 2 else -2
          have htr : ∀ a, Jsame a →
              G (remTrace p r a l (rem + 1)) (termOn p r a) =
                G (Fin.cons (false, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
            intro a ⟨⟨_, hdel⟩, hbr⟩
            obtain ⟨_, hne1, hne2, _⟩ := off_step_pJoin_same (pathOf p a) r l hdel hbr
            rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hne1, hne2]
          rw [pSum_congr htr]
          have hal0 : ∀ a, (Jsame a ∧ alivePath p r (l + 1) 0 u1 a) ↔ Jsame a := fun a => by
            simp [alivePath]
          have hdom1 : offDom false 0 (uOf (l + 1)) (nextStepState (uOf l) (bktOf (uOf l))) := by
            rw [← nextU_uOf]; exact offDom_reset_c2 (uOf l)
          have h0 := hih_off false false (l + 1) le_rfl false u1 (reset_ite_mp2 (r.branch l))
            Jsame (hprefix_ext2 Ajoin hAjoin_pre (r.branch l))
            (fun a ⟨⟨_, hdel⟩, hbr⟩ => off_step_pJoin_same_delta (pathOf p a) r l hdel hbr)
            (nextStepState (uOf l) (bktOf (uOf l))) (by simpa only [Nat.sub_self] using hdom1)
          simp only [Nat.sub_self, F] at h0 ⊢
          rw [pSum_ext _ hal0, pCard_ext hal0] at h0
          exact h0
        have hc1 := split_half_branch_pCard p (by omega) (!r.branch l) Ajoin hAjoin_pre
        have hc2 := split_half_branch_pCard p (by omega) (r.branch l) Ajoin hAjoin_pre
        have hsum := add_le_add hj1 hj2
        simp only [Jdiff, Jsame] at hsum
        rw [hc1, hc2] at hsum
        linarith
      -- Bound Aoth
      have hoth_le :
          pSum Aoth (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
            (pCard Aoth : ℚ) *
              ((1 / 2) * F (bktOf (uOf l)) true false + (1 / 2) * F .C4_0 false true) := by
        let Osame : PathID → Prop := fun a => Aoth a ∧ (pathOf p a).branch l = r.branch l
        let Odiff : PathID → Prop := fun a => Aoth a ∧ (pathOf p a).branch l = !r.branch l
        have hosplit :
            pSum Aoth (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
            pSum Osame (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
            pSum Odiff (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
          rw [pSum_disj2 Aoth (fun a => (pathOf p a).branch l = r.branch l)]
          congr 1
          refine pSum_ext _ fun a => and_congr_right fun _ => ?_
          cases (pathOf p a).branch l <;> cases r.branch l <;> simp
        rw [hosplit]
        have ho1 :
            pSum Osame (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
              (pCard Osame : ℚ) * F (bktOf (uOf l)) true false := by
          let u1 : ℤ := if r.branch l then -2 else 2
          have htr : ∀ a, Osame a →
              G (remTrace p r a l (rem + 1)) (termOn p r a) =
                G (Fin.cons (true, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
            intro a ⟨⟨_, hdel⟩, hbr⟩
            obtain ⟨hcut, _, hne2, _⟩ := off_step_other_same (pathOf p a) r l hdel hbr
            rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hcut, hne2]
          rw [pSum_congr htr]
          have hal0 : ∀ a, (Osame a ∧ alivePath p r (l + 1) 0 u1 a) ↔ Osame a := fun a => by
            simp [alivePath]
          have hdom1 : offDom false 0 (uOf (l + 1)) (nextStepState (uOf l) (bktOf (uOf l))) := by
            rw [← nextU_uOf]; exact offDom_reset_c2 (uOf l)
          have h0 := hih_off true false (l + 1) le_rfl false u1 (reset_ite_pm2 (r.branch l))
            Osame (hprefix_ext2 Aoth hAoth_pre (r.branch l))
            (fun a ⟨⟨_, hdel⟩, hbr⟩ => off_step_other_same_delta (pathOf p a) r l hdel hbr)
            (nextStepState (uOf l) (bktOf (uOf l))) (by simpa only [Nat.sub_self] using hdom1)
          simp only [Nat.sub_self, F] at h0 ⊢
          rw [pSum_ext _ hal0, pCard_ext hal0] at h0
          exact h0
        have ho2 :
            pSum Odiff (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
              (pCard Odiff : ℚ) * F .C4_0 false true := by
          let u1 : ℤ := if r.branch l then -4 else 4
          have htr : ∀ a, Odiff a →
              G (remTrace p r a l (rem + 1)) (termOn p r a) =
                G (Fin.cons (false, true) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
            intro a ⟨⟨_, hdel⟩, hbr⟩
            obtain ⟨hsib, _, hne2, _⟩ := off_step_other_diff (pathOf p a) r l hdel
              (by rw [hbr]; cases r.branch l <;> decide)
            rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hne2, hsib]
          rw [pSum_congr htr]
          have hal0 : ∀ a, (Odiff a ∧ alivePath p r (l + 1) 0 u1 a) ↔ Odiff a := fun a => by
            simp [alivePath]
          have hdom1 : offDom true 0 (uOf (l + 1)) (nextStepState (uOf l) .C4_0) := by
            rw [← nextU_uOf]; exact offDom_reset_c4 (uOf l)
          have h0 := hih_off false true (l + 1) le_rfl true u1 (reset_ite_pm4 (r.branch l))
            Odiff (hprefix_ext2 Aoth hAoth_pre (!r.branch l))
            (fun a ⟨⟨_, hdel⟩, hbr⟩ => off_step_other_diff_delta (pathOf p a) r l hdel
              (by rw [hbr]; cases r.branch l <;> decide))
            (nextStepState (uOf l) .C4_0) (by simpa only [Nat.sub_self] using hdom1)
          simp only [Nat.sub_self, F] at h0 ⊢
          rw [pSum_ext _ hal0, pCard_ext hal0] at h0
          exact h0
        have hc1 := split_half_branch_pCard p (by omega) (r.branch l) Aoth hAoth_pre
        have hc2 := split_half_branch_pCard p (by omega) (!r.branch l) Aoth hAoth_pre
        have hsum := add_le_add ho1 ho2
        simp only [Osame, Odiff] at hsum
        rw [hc1, hc2] at hsum
        linarith
      -- Bound Amiss
      have hmiss_iff : ∀ a, Amiss a ↔ (E a ∧ alivePath p r l₀ (l + 1 - l₀) u₀ a) := by
        intro a
        have hsub1 : l + 1 - l₀ = d + 1 := by omega
        rw [hsub1]
        simp only [Amiss, A]
        constructor
        · rintro ⟨⟨hEa, hal⟩, h1, h2⟩
          refine ⟨hEa, (alivePath_iff_delta p r l₀ (d + 1) u₀ a (hEdel a hEa)).mpr fun j hj => ?_⟩
          by_cases hjd : j = d
          · subst hjd
            rw [hd_eq]
            cases hr : r.branch l <;>
              simp only [y1, y2, bits, bit, hr, Bool.not_false, Bool.not_true,
                Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at h1 h2
            · exact ⟨h1, h2⟩
            · exact ⟨h2, h1⟩
          · exact (alivePath_iff_delta p r l₀ d u₀ a (hEdel a hEa)).mp hal j (by omega)
        · rintro ⟨hEa, hal1⟩
          have hal : alivePath p r l₀ d u₀ a := fun j hj => hal1 j (by omega)
          have hnot := (alivePath_iff_delta p r l₀ (d + 1) u₀ a (hEdel a hEa)).mp hal1 d (Nat.lt_succ_self d)
          rw [hd_eq] at hnot
          refine ⟨⟨hEa, hal⟩, ?_, ?_⟩ <;>
            cases hr : r.branch l <;>
            simp only [y1, y2, bits, bit, hr, Bool.not_false, Bool.not_true,
              Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
          · exact hnot.1
          · exact hnot.2
          · exact hnot.2
          · exact hnot.1
      have hmiss_le :
          pSum Amiss (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
            (pCard Amiss : ℚ) * F st false false := by
        have htr : ∀ a, Amiss a →
            G (remTrace p r a l (rem + 1)) (termOn p r a) =
              G (Fin.cons (false, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
          intro a ⟨⟨hEa, hal⟩, h1, h2⟩
          have hne0 := alivePath_ne_zero p r hu₀ a (hEdel a hEa) hal
          rw [hd_eq] at hne0
          have hidx : (pathOf p a).index l ≠ r.index l := mt (delta_zero _ _ _).mpr hne0
          have hm1 : delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ) := by
            cases hr : r.branch l <;>
              simp only [y1, y2, bits, bit, hr, Bool.not_false, Bool.not_true,
                Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at h1 h2
            · exact h1
            · exact h2
          have hp1 : delta (pathOf p a) r l ≠ (1 : ℤ) % (RING_M : ℤ) := by
            cases hr : r.branch l <;>
              simp only [y1, y2, bits, bit, hr, Bool.not_false, Bool.not_true,
                Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at h1 h2
            · exact h2
            · exact h1
          obtain ⟨_, hne1, hne2⟩ := off_step_miss (pathOf p a) r l hidx hm1 hp1
          rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hne1, hne2]
        rw [pSum_congr htr, pSum_ext _ hmiss_iff, pCard_ext hmiss_iff]
        have hdom1 : offDom wide (l + 1 - l₀) (uOf (l + 1)) (nextStepState (uOf l) st) := by
          rw [show l + 1 - l₀ = d + 1 by omega, ← nextU_uOf]
          exact offDom_stay hdom
        simpa only [F] using hih_off false false l₀ (by omega) wide u₀ hu₀ E hEpre hEdel
          (nextStepState (uOf l) st) hdom1
      have hstep := offDom_step_le hdom F hF_mono hz1_lo hz1_hi hz2_lo hz2_hi
      rw [hchain_eq]
      have hcard_nn : (0 : ℚ) ≤ (pCard A : ℚ) := Nat.cast_nonneg _
      calc pSum A (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a))
          = pSum Ajoin (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
            pSum Aoth (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
            pSum Amiss (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := hpart_sum
        _ ≤ (pCard Ajoin : ℚ) *
              ((1 / 2) * F (.ofR .ON_0) false false + (1 / 2) * F (bktOf (uOf l)) false false) +
            (pCard Aoth : ℚ) *
              ((1 / 2) * F (bktOf (uOf l)) true false + (1 / 2) * F .C4_0 false true) +
            (pCard Amiss : ℚ) * F st false false := by linarith
        _ = (pCard A : ℚ) *
              ((z₁ / 2) * F (.ofR .ON_0) false false + (z₁ / 2) * F (bktOf (uOf l)) false false +
               (z₂ / 2) * F (bktOf (uOf l)) true false + (z₂ / 2) * F .C4_0 false true +
               (1 - z₁ - z₂) * F st false false) := by rw [hc_join, hc_oth, hc_miss]; ring
        _ ≤ (pCard A : ℚ) * stepEval (uOf l) st F :=
            mul_le_mul_of_nonneg_left hstep hcard_nn

theorem single_layer_dom_on_pSum (p : Pos) (r : Route) {l rem : ℕ} (hl : l + rem = 49)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEon : ∀ a, E a → delta (pathOf p a) r l = 0)
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a l rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval rem (uOf l) (.ofR .ON_0) (fun tr stF => G tr (isOn stF)) :=
  (single_layer_dom p r rem l hl G hG).1 E hEpre hEon

theorem single_layer_dom_off_pSum (p : Pos) (r : Route) {l₀ l rem : ℕ} (hl₀ : l₀ ≤ l)
    (hl : l + rem = 49) {wide : Bool} {u₀ : ℤ} (hu₀ : reset wide u₀)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ))
    (st : StepState) (hst : offDom wide (l - l₀) (uOf l) st)
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a)
      (fun a => G (remTrace p r a l rem) (termOn p r a)) ≤
      (pCard (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a) : ℚ) *
        chainEval rem (uOf l) st (fun tr stF => G tr (isOn stF)) :=
  (single_layer_dom p r rem l hl G hG).2 l₀ hl₀ wide u₀ hu₀ E hEpre hEdel st hst

theorem single_layer_dom_on (p : Pos) (r : Route) {l rem : ℕ} (hl : l + rem = 49)
    (E : PathID → Prop) [DecidablePred E]
    (hEpre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEon : ∀ a, E a → delta (pathOf p a) r l = 0)
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    (∑ a ∈ Finset.univ.filter E, G (remTrace p r a l rem) (termOn p r a)) ≤
      ((Finset.univ.filter E).card : ℚ) *
        chainEval rem (uOf l) (.ofR .ON_0) (fun tr stF => G tr (isOn stF)) := by
  rw [← pSum_eq_sum E, ← pCard_eq_card E]
  exact single_layer_dom_on_pSum p r hl E hEpre hEon G hG

theorem single_layer_dom_off (p : Pos) (r : Route) {l₀ l rem : ℕ} (hl₀ : l₀ ≤ l)
    (hl : l + rem = 49) {wide : Bool} {u₀ : ℤ} (hu₀ : reset wide u₀)
    (E : PathID → Prop) [DecidablePred E]
    (hEpre : ∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ))
    (st : StepState) (hst : offDom wide (l - l₀) (uOf l) st)
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G)
    [DecidablePred (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a)] :
    (∑ a ∈ Finset.univ.filter (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a),
        G (remTrace p r a l rem) (termOn p r a)) ≤
      ((Finset.univ.filter (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a)).card : ℚ) *
        chainEval rem (uOf l) st (fun tr stF => G tr (isOn stF)) := by
  rw [← pSum_eq_sum (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a),
      ← pCard_eq_card (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a)]
  exact single_layer_dom_off_pSum p r hl₀ hl hu₀ E hEpre hEdel st hst G hG

/-! ### 5. Chain-to-Block Factorization (`chainEval` ↔ `ringTailProb` ↔ `ringMultiVal`) -/

/-- Split the first 5 steps off a `(rem + 5)`-step trace. -/
def head5Trace {rem : ℕ} (tr : Fin (rem + 5) → Bool × Bool) : Fin 5 → Bool × Bool :=
  fun i => tr ⟨i.val, by omega⟩

/-- Remaining `rem` steps after dropping the first 5 steps of a `(rem + 5)`-step trace. -/
def tail5Trace {rem : ℕ} (tr : Fin (rem + 5) → Bool × Bool) : Fin rem → Bool × Bool :=
  fun i => tr i.succ.succ.succ.succ.succ

/-- Concatenate a 5-step trace and a `rem`-step trace. -/
def appendTrace5 {rem : ℕ} (t5 : Fin 5 → Bool × Bool) (tR : Fin rem → Bool × Bool) :
    Fin (rem + 5) → Bool × Bool :=
  Fin.cons (t5 0) (Fin.cons (t5 1) (Fin.cons (t5 2) (Fin.cons (t5 3) (Fin.cons (t5 4) tR))))

theorem head5Trace_append {rem : ℕ} (t5 : Fin 5 → Bool × Bool) (tR : Fin rem → Bool × Bool) :
    head5Trace (appendTrace5 t5 tR) = t5 := by
  funext i; fin_cases i <;> rfl

theorem tail5Trace_append {rem : ℕ} (t5 : Fin 5 → Bool × Bool) (tR : Fin rem → Bool × Bool) :
    tail5Trace (appendTrace5 t5 tR) = tR := by
  funext i; rfl

theorem chainEval_add5 (rem : ℕ) (s : RState)
    (G : (Fin (rem + 5) → Bool × Bool) → StepState → ℚ) :
    chainEval (rem + 5) 0 (.ofR s) G =
      blockEval s (fun t5 r' =>
        chainEval rem 0 (.ofR r') (fun tR stF => G (appendTrace5 t5 tR) stF)) := rfl

/-- Pack a `(5 * k + 4)`-step trace + terminal `on49` bit into `k + 1` packed 5-bit block masks. -/
def packRingTrace : (k : ℕ) → (Fin (5 * k + 4) → Bool × Bool) → Bool →
    (Fin (k + 1) → Fin 32 × Fin 32)
  | 0, tr, on49 => fun _ => packTraceLast tr on49
  | k + 1, tr, on49 =>
      let tr' : Fin ((5 * k + 4) + 5) → Bool × Bool :=
        fun i => tr ⟨i.val, by have := i.isLt; omega⟩
      Fin.cons (packTrace5 (head5Trace tr'))
        (packRingTrace k (tail5Trace tr') on49)

theorem packRingTrace_mono : ∀ (k : ℕ) {t1 t2 : Fin (5 * k + 4) → Bool × Bool} {b1 b2 : Bool},
    traceLe t1 t2 → (b1 = true → b2 = true) →
    ∀ j : Fin (k + 1), mask2Le (packRingTrace k t1 b1 j) (packRingTrace k t2 b2 j)
  | 0, _, _, _, _, ht, hb, _ => packTraceLast_mono ht hb
  | k + 1, t1, t2, b1, b2, ht, hb, j => by
    cases j using Fin.cases with
    | zero =>
      simp only [packRingTrace, Fin.cons_zero]
      exact packTrace5_mono fun i => ht ⟨i.val, by omega⟩
    | succ j' =>
      simp only [packRingTrace, Fin.cons_succ]
      exact packRingTrace_mono k (fun i => by
        simpa only [tail5Trace, Fin.val_succ] using ht ⟨i.val + 5, by omega⟩) hb j'

theorem packRingTrace_remTrace :
    ∀ (k : ℕ) (p : Pos) (pid a : PathID) (b0 : ℕ) (hb0 : b0 + (k + 1) = 10) (j : Fin (k + 1)),
      packRingTrace k (remTrace p (pathOf p pid) a (5 * b0) (5 * k + 4)) (termOn p (pathOf p pid) a) j =
        singleBlockMask p pid a ⟨b0 + j.val, by omega⟩
  | 0, p, pid, a, b0, hb0, j => by
    have hb9 : b0 = 9 := by omega
    have hj0 : j.val = 0 := by omega
    subst hb9
    simp only [packRingTrace, singleBlockMask, hj0, add_zero, lt_irrefl, ↓reduceIte]
  | k + 1, p, pid, a, b0, hb0, j => by
    cases j using Fin.cases with
    | zero =>
      have hlt : b0 < 9 := by omega
      simp only [packRingTrace, Fin.cons_zero, singleBlockMask, Fin.val_zero, add_zero, hlt,
        ↓reduceIte]
      rfl
    | succ j' =>
      have ih := packRingTrace_remTrace k p pid a (b0 + 1) (by omega) j'
      have htail :
          tail5Trace (fun i : Fin ((5 * k + 4) + 5) =>
            remTrace p (pathOf p pid) a (5 * b0) (5 * (k + 1) + 4) ⟨i.val, by have := i.isLt; omega⟩) =
          remTrace p (pathOf p pid) a (5 * (b0 + 1)) (5 * k + 4) := by
        funext i
        simp only [tail5Trace, remTrace, Fin.val_succ]
        congr 1
        omega
      simp only [packRingTrace, Fin.cons_succ, htail]
      rw [ih]
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

/-- Exact 1-donor `(k + 1)`-block PMF on `Fin (k + 1) → Fin 32 × Fin 32` starting from `s : RState`. -/
def ringTailProb : (k : ℕ) → RState → (Fin (k + 1) → Fin 32 × Fin 32) → ℚ
  | 0, s, M => lastBlockProb s (M 0)
  | k + 1, s, M =>
      ∑ s' : RState, blockProb s (s', M 0) * ringTailProb k s' (fun j => M j.succ)

theorem ringTailProb_nonneg : ∀ (k : ℕ) (s : RState) (M : Fin (k + 1) → Fin 32 × Fin 32),
    0 ≤ ringTailProb k s M
  | 0, s, M => lastBlockProb_nonneg s (M 0)
  | k + 1, s, M => Finset.sum_nonneg fun s' _ =>
      mul_nonneg (blockProb_nonneg s (s', M 0)) (ringTailProb_nonneg k s' _)

theorem chainEval_eq_sum_ringTailProb :
    ∀ (k : ℕ) (s : RState) (H : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ),
      chainEval (5 * k + 4) 0 (.ofR s) (fun tr stF => H (packRingTrace k tr (isOn stF))) =
        ∑ M : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k s M * H M
  | 0, s, H => by
    have h4 : chainEval 4 0 (.ofR s) (fun tr stF => H (packRingTrace 0 tr (isOn stF))) =
        lastBlockEval s (fun tr on49 => H (fun _ => packTraceLast tr on49)) := by
      simp only [chainEval, lastBlockEval, intraEval, nextU, nextStepState, packRingTrace]
      rfl
    rw [h4, lastBlockEval_eq_sum_lastBlockProb s (fun x => H (fun _ => x))]
    let e : (Fin 1 → Fin 32 × Fin 32) ≃ Fin 32 × Fin 32 := Equiv.funUnique (Fin 1) _
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun M _ => ?_
    have heq : (fun _ : Fin 1 => e M) = M := funext fun i => by fin_cases i; rfl
    rw [heq]; rfl
  | k + 1, s, H => by
    have heq_len : 5 * (k + 1) + 4 = (5 * k + 4) + 5 := by omega
    have hcast :
        chainEval (5 * (k + 1) + 4) 0 (.ofR s)
          (fun tr stF => H (packRingTrace (k + 1) tr (isOn stF))) =
        chainEval ((5 * k + 4) + 5) 0 (.ofR s)
          (fun tr stF => H (Fin.cons (packTrace5 (head5Trace tr))
            (packRingTrace k (tail5Trace tr) (isOn stF)))) := by
      have hsub : ∀ {n m : ℕ} (h : n = m) (st : StepState)
          (G1 : (Fin n → Bool × Bool) → StepState → ℚ)
          (G2 : (Fin m → Bool × Bool) → StepState → ℚ),
          (∀ (tr : Fin n → Bool × Bool) (stF : StepState),
            G1 tr stF = G2 (fun i => tr ⟨i.val, h ▸ i.isLt⟩) stF) →
          chainEval n 0 st G1 = chainEval m 0 st G2 := by
        intro n m h st G1 G2 hG
        subst h
        congr 1; funext tr stF; exact hG tr stF
      exact hsub heq_len (.ofR s) _ _ (fun _ _ => rfl)
    rw [hcast, chainEval_add5 (5 * k + 4) s]
    have hblock :
        blockEval s (fun t5 r' =>
          chainEval (5 * k + 4) 0 (.ofR r')
            (fun tR stF => H (Fin.cons (packTrace5 (head5Trace (appendTrace5 t5 tR)))
              (packRingTrace k (tail5Trace (appendTrace5 t5 tR)) (isOn stF))))) =
        blockEval s (fun t5 r' =>
          ∑ M' : Fin (k + 1) → Fin 32 × Fin 32,
            ringTailProb k r' M' * H (Fin.cons (packTrace5 t5) M')) := by
      congr 1; funext t5 r'
      simp only [head5Trace_append, tail5Trace_append]
      exact chainEval_eq_sum_ringTailProb k r' (fun M' => H (Fin.cons (packTrace5 t5) M'))
    rw [hblock,
      blockEval_eq_sum_blockProb s (fun x =>
        ∑ M' : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k x.1 M' * H (Fin.cons x.2 M'))]
    rw [Fintype.sum_prod_type]
    let e : (Fin 32 × Fin 32) × (Fin (k + 1) → Fin 32 × Fin 32) ≃
        (Fin (k + 2) → Fin 32 × Fin 32) :=
      Fin.consEquiv (fun _ : Fin (k + 2) => Fin 32 × Fin 32)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M' _ => ?_
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, ringTailProb, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_mul, mul_assoc]

theorem chainEval_39_eq_ringBlocks (s : RState) (H : (Fin 8 → Fin 32 × Fin 32) → ℚ) :
    chainEval 39 0 (.ofR s) (fun tr stF => H (packRingTrace 7 tr (isOn stF))) =
      ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 s M * H M :=
  chainEval_eq_sum_ringTailProb 7 s H

theorem chainEval_34_eq_ringBlocks (s : RState) (H : (Fin 7 → Fin 32 × Fin 32) → ℚ) :
    chainEval 34 0 (.ofR s) (fun tr stF => H (packRingTrace 6 tr (isOn stF))) =
      ∑ M : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 s M * H M :=
  chainEval_eq_sum_ringTailProb 6 s H

theorem sum_ringTailProb_eq_ringMultiVal :
    ∀ (k : ℕ) {q : ℕ} (sts : Fin q → RState),
      ∑ Ms : Fin q → (Fin (k + 1) → Fin 32 × Fin 32),
        (∏ d : Fin q, ringTailProb k (sts d) (Ms d)) *
        (∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j)) =
      ringMultiVal k sts
  | 0, q, sts => by
    unfold ringMultiVal
    let e : (Fin q → Fin 32 × Fin 32) ≃ (Fin q → Fin 1 → Fin 32 × Fin 32) :=
      Equiv.arrowCongr (Equiv.refl (Fin q)) (Equiv.funUnique (Fin 1) (Fin 32 × Fin 32)).symm
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun xs _ => ?_
    have hp : (∏ j : Fin 1, blockCovExact (fun d => e xs d j)) = blockCovExact xs := by
      simp [e, Equiv.arrowCongr]
    have hr : (∏ d : Fin q, ringTailProb 0 (sts d) (e xs d)) =
        ∏ d : Fin q, lastBlockProb (sts d) (xs d) := by
      refine Finset.prod_congr rfl fun d _ => ?_
      simp [ringTailProb, e, Equiv.arrowCongr]
    rw [hp, hr]
  | k + 1, q, sts => by
    unfold ringMultiVal
    let e1 : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin (k + 1) → Fin 32 × Fin 32)) ≃
        (Fin q → Fin (k + 2) → Fin 32 × Fin 32) :=
      { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
        invFun := fun Ms => (fun d => Ms d 0, fun d j => Ms d j.succ)
        left_inv := fun ⟨m0, Mr⟩ => by
          apply Prod.ext <;> funext d
          · simp
          · funext j; simp
        right_inv := fun Ms => by
          funext d i
          cases i using Fin.cases <;> simp }
    rw [← e1.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (m0 : Fin q → Fin 32 × Fin 32) (Mr : Fin q → Fin (k + 1) → Fin 32 × Fin 32),
        (∏ d : Fin q, ringTailProb (k + 1) (sts d) (e1 (m0, Mr) d)) *
        (∏ j : Fin (k + 2), blockCovExact (fun d => e1 (m0, Mr) d j)) =
        ∑ sts' : Fin q → RState,
          ((∏ d : Fin q, blockProb (sts d) (sts' d, m0 d)) * blockCovExact m0) *
          ((∏ d : Fin q, ringTailProb k (sts' d) (Mr d)) *
           (∏ j : Fin (k + 1), blockCovExact (fun d => Mr d j))) := by
      intro m0 Mr
      have hprod_sum :
          (∏ d : Fin q, ringTailProb (k + 1) (sts d) (e1 (m0, Mr) d)) =
          ∑ sts' : Fin q → RState,
            (∏ d : Fin q, blockProb (sts d) (sts' d, m0 d)) *
            (∏ d : Fin q, ringTailProb k (sts' d) (Mr d)) := by
        simp only [e1, Equiv.coe_fn_mk, ringTailProb, Fin.cons_zero, Fin.cons_succ]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun sts' _ => ?_
        rw [Finset.prod_mul_distrib]
      have hcov_prod :
          (∏ j : Fin (k + 2), blockCovExact (fun d => e1 (m0, Mr) d j)) =
          blockCovExact m0 * (∏ j : Fin (k + 1), blockCovExact (fun d => Mr d j)) := by
        rw [Fin.prod_univ_succ]
        simp [e1]
      rw [hprod_sum, hcov_prod, Finset.sum_mul]
      refine Finset.sum_congr rfl fun sts' _ => by ring
    simp_rw [hsplit]
    have hinner : ∀ m0 : Fin q → Fin 32 × Fin 32,
        (∑ Mr : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
          ∑ sts' : Fin q → RState,
            ((∏ d : Fin q, blockProb (sts d) (sts' d, m0 d)) * blockCovExact m0) *
            ((∏ d : Fin q, ringTailProb k (sts' d) (Mr d)) *
             (∏ j : Fin (k + 1), blockCovExact (fun d => Mr d j)))) =
        ∑ sts' : Fin q → RState,
          (∏ d : Fin q, blockProb (sts d) (sts' d, m0 d)) *
          (blockCovExact m0 * ringMultiVal k sts') := by
      intro m0
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sts' _ => ?_
      rw [← Finset.mul_sum, sum_ringTailProb_eq_ringMultiVal k sts', mul_assoc]
    simp_rw [hinner]
    let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
      { toFun := fun p d => (p.2 d, p.1 d)
        invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e2 _ _ fun ⟨m0, sts'⟩ => rfl

/-! ### 6. Exact Seam Prefix Classification (`SeamRole`, 12 Divergence Classes, 2048 Prefixes) -/

/-- The 7 seam roles classifying all 2048 11-bit prefixes relative to the target path. -/
inductive SeamRole where
  | ON_0
  | CA
  | CB
  | OT
  | W_b0
  | SA_b1
  | SB_b1
  deriving DecidableEq, Repr

/-- Map a divergence class `c : Fin 12` to its `SeamRole`. -/
def seamRoleOf : Fin 12 → SeamRole
  | ⟨0, _⟩  => .OT
  | ⟨1, _⟩  => .CA
  | ⟨2, _⟩  => .CB
  | ⟨3, _⟩  => .CB
  | ⟨4, _⟩  => .CB
  | ⟨5, _⟩  => .W_b0
  | ⟨6, _⟩  => .SA_b1
  | ⟨7, _⟩  => .SB_b1
  | ⟨8, _⟩  => .SB_b1
  | ⟨9, _⟩  => .SB_b1
  | ⟨10, _⟩ => .SB_b1
  | ⟨_, _⟩  => .ON_0

/-- Exact count of 11-bit prefixes in each of the 12 divergence classes (sums to 2048). -/
def divCount : Fin 12 → ℕ
  | ⟨0, _⟩  => 1024
  | ⟨1, _⟩  => 512
  | ⟨2, _⟩  => 256
  | ⟨3, _⟩  => 128
  | ⟨4, _⟩  => 64
  | ⟨5, _⟩  => 32
  | ⟨6, _⟩  => 16
  | ⟨7, _⟩  => 8
  | ⟨8, _⟩  => 4
  | ⟨9, _⟩  => 2
  | ⟨10, _⟩ => 1
  | ⟨_, _⟩  => 1

/-- Exact probability weight `divCount c / 2048` of divergence class `c : Fin 12`. -/
def divWeight (c : Fin 12) : ℚ := (divCount c : ℚ) / 2048

theorem divWeight_nonneg (c : Fin 12) : 0 ≤ divWeight c :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

/-- Exact deterministic block-0 `(mc, mw)` mask pair for divergence class `c : Fin 12`. -/
def b0Mask : Fin 12 → Fin 32 × Fin 32
  | ⟨0, _⟩  => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩  => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | ⟨2, _⟩  => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | ⟨3, _⟩  => (⟨4, by decide⟩, ⟨3, by decide⟩)
  | ⟨4, _⟩  => (⟨8, by decide⟩, ⟨7, by decide⟩)
  | ⟨5, _⟩  => (⟨16, by decide⟩, ⟨15, by decide⟩)
  | ⟨_, _⟩  => (⟨0, by decide⟩, ⟨31, by decide⟩)

/-- Exact deterministic block-1 `(mc, mw)` mask pair for divergence class `c : Fin 12`. -/
def b1Mask : Fin 12 → Fin 32 × Fin 32
  | ⟨6, _⟩  => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | ⟨7, _⟩  => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | ⟨8, _⟩  => (⟨4, by decide⟩, ⟨3, by decide⟩)
  | ⟨9, _⟩  => (⟨8, by decide⟩, ⟨7, by decide⟩)
  | ⟨10, _⟩ => (⟨16, by decide⟩, ⟨15, by decide⟩)
  | ⟨11, _⟩ => (⟨0, by decide⟩, ⟨31, by decide⟩)
  | ⟨_, _⟩  => (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Exact block-2 outcome distribution `b2Prob c : BlockOut → ℚ` for divergence class `c : Fin 12`:
active roles (`OT → W2`, `CA → W1_a`, `CB → W1_b`, `ON_0 → ON_0`) evolve through `blockProb`,
while zero-hazard roles (`W_b0 → W2`, `SA_b1 → W1_a`, `SB_b1 → W1_b`) deterministically emit
`(0, 0)` in block 2 and enter their exact block-3 `RState`. -/
def b2Prob (c : Fin 12) (x : BlockOut) : ℚ :=
  match seamRoleOf c with
  | .ON_0  => blockProb .ON_0 x
  | .CA    => blockProb .W1_a x
  | .CB    => blockProb .W1_b x
  | .OT    => blockProb .W2 x
  | .W_b0  => if x = (.W2, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
  | .SA_b1 => if x = (.W1_a, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
  | .SB_b1 => if x = (.W1_b, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0

theorem b2Prob_nonneg (c : Fin 12) (x : BlockOut) : 0 ≤ b2Prob c x := by
  unfold b2Prob
  cases seamRoleOf c with
  | ON_0  => exact blockProb_nonneg .ON_0 x
  | CA    => exact blockProb_nonneg .W1_a x
  | CB    => exact blockProb_nonneg .W1_b x
  | OT    => exact blockProb_nonneg .W2 x
  | W_b0  => split_ifs <;> norm_num
  | SA_b1 => split_ifs <;> norm_num
  | SB_b1 => split_ifs <;> norm_num

/-- First differing bit index `0..10` (or `11` if zero) of an 11-bit XOR difference `z : Fin 2048`. -/
def xorClass (z : Fin 2048) : Fin 12 :=
  if z.val.testBit 0 then ⟨0, by decide⟩
  else if z.val.testBit 1 then ⟨1, by decide⟩
  else if z.val.testBit 2 then ⟨2, by decide⟩
  else if z.val.testBit 3 then ⟨3, by decide⟩
  else if z.val.testBit 4 then ⟨4, by decide⟩
  else if z.val.testBit 5 then ⟨5, by decide⟩
  else if z.val.testBit 6 then ⟨6, by decide⟩
  else if z.val.testBit 7 then ⟨7, by decide⟩
  else if z.val.testBit 8 then ⟨8, by decide⟩
  else if z.val.testBit 9 then ⟨9, by decide⟩
  else if z.val.testBit 10 then ⟨10, by decide⟩
  else ⟨11, by decide⟩

/-- Exact XOR difference on `Fin 2048`. -/
def xorFin2048 (x y : Fin 2048) : Fin 2048 :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 11) x.isLt y.isLt⟩

theorem xorFin2048_invol (y : Fin 2048) : Function.Involutive (fun x => xorFin2048 x y) := by
  intro x
  apply Fin.ext
  change (x.val ^^^ y.val) ^^^ y.val = x.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Prefix classification relative to `prePid : Fin 2048`. -/
def prefixClass (prePid pre : Fin 2048) : Fin 12 :=
  xorClass (xorFin2048 pre prePid)

/-- Exact divergence class `Fin 12` of donor `a : PathID` relative to target `pid : PathID`. -/
def divClass (pid a : PathID) : Fin 12 :=
  prefixClass (splitPath 11 (by decide) pid).1 (splitPath 11 (by decide) a).1

private theorem xorClass_spec (z : Fin 2048) (c : Fin 12) :
    xorClass z = c ↔
      (∀ i < c.val, z.val.testBit i = false) ∧
      (c.val < 11 → z.val.testBit c.val = true) := by
  unfold xorClass
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  all_goals
    try simp only [Bool.not_eq_true] at *
    constructor
    · intro heq; subst heq
      dsimp only
      refine ⟨fun i hi => ?_, fun hlt => ?_⟩
      · interval_cases i <;> assumption
      · first | assumption | omega
    · rintro ⟨hlo, hhi⟩
      apply Fin.ext
      dsimp only
      have hc : c.val < 12 := c.isLt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · first | omega | (have h := hlo _ hlt; exact Bool.false_ne_true (h.symm.trans (by assumption)))
      · first | omega |
          (have h := hhi (by omega)
           interval_cases hcv : c.val <;>
             exact Bool.false_ne_true.symm (h.symm.trans (by assumption)))

theorem xorClass_card :
    ∀ c : Fin 12, (Finset.univ.filter fun z : Fin 2048 => xorClass z = c).card = divCount c := by
  intro c
  by_cases h11 : c.val = 11
  · have hc11 : c = ⟨11, by decide⟩ := Fin.ext h11
    subst hc11
    have hset : (Finset.univ.filter fun z : Fin 2048 => xorClass z = ⟨11, by decide⟩) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, xorClass_spec]
      constructor
      · intro ⟨hlo, _⟩
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Fin.val_zero, Nat.zero_testBit]
        by_cases hi : i < 11
        · exact hlo i hi
        · have hz2 : z.val < 2 ^ 11 := z.isLt
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz2
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      · intro hz
        subst hz
        exact ⟨fun i _ => by simp, fun h => (by omega : ¬ (11 < 11)) h |>.elim⟩
    rw [hset, Finset.card_singleton]
    rfl
  · have hc11 : c.val < 11 := by have := c.isLt; omega
    have hpow_eq : 2 ^ (10 - c.val) = divCount c := by
      fin_cases c <;> first | exact absurd rfl h11 | decide
    rw [← hpow_eq]
    have hcard_fin : (Finset.univ : Finset (Fin (2 ^ (10 - c.val)))).card = 2 ^ (10 - c.val) := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [← hcard_fin]
    refine (Finset.card_bij
      (fun (k : Fin (2 ^ (10 - c.val))) _ =>
        (⟨2 ^ c.val + k.val * 2 ^ (c.val + 1), by
          have hk : k.val + 1 ≤ 2 ^ (10 - c.val) := k.isLt
          have h1 : 2 ^ c.val < 2 ^ (c.val + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
          have hmul : (k.val + 1) * 2 ^ (c.val + 1) ≤ 2 ^ (10 - c.val) * 2 ^ (c.val + 1) :=
            Nat.mul_le_mul_right _ hk
          have h2048 : 2 ^ (10 - c.val) * 2 ^ (c.val + 1) = 2048 := by
            rw [← pow_add, show (10 - c.val) + (c.val + 1) = 11 by omega]; decide
          rw [Nat.add_mul, one_mul, h2048] at hmul
          omega⟩ : Fin 2048)) ?_ ?_ ?_).symm
    · intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (xorClass_spec _ c).mpr ?_⟩
      have hmod : (2 ^ c.val + k.val * 2 ^ (c.val + 1)) % 2 ^ (c.val + 1) = 2 ^ c.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      refine ⟨fun i hi => ?_, fun _ => ?_⟩
      · have hi1 : i < c.val + 1 := by omega
        have htb := congrArg (fun n => n.testBit i) hmod
        simp only [Nat.testBit_mod_two_pow, decide_eq_true hi1, Bool.true_and,
          Nat.testBit_two_pow] at htb
        rw [htb, decide_eq_false (by omega)]
      · have hi1 : c.val < c.val + 1 := by omega
        have htb := congrArg (fun n => n.testBit c.val) hmod
        simp only [Nat.testBit_mod_two_pow, decide_eq_true hi1, Bool.true_and,
          Nat.testBit_two_pow] at htb
        rw [htb]; rfl
    · intro a _ b _ heq
      have hv : 2 ^ c.val + a.val * 2 ^ (c.val + 1) = 2 ^ c.val + b.val * 2 ^ (c.val + 1) :=
        congrArg Fin.val heq
      have hpos : 0 < 2 ^ (c.val + 1) := Nat.two_pow_pos _
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel hv))
    · intro z hz
      obtain ⟨hlo, hhi⟩ := (xorClass_spec z c).mp (Finset.mem_filter.mp hz).2
      have hmod : z.val % 2 ^ (c.val + 1) = 2 ^ c.val := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
        by_cases hi : i < c.val + 1
        · rw [decide_eq_true hi, Bool.true_and]
          by_cases he : c.val = i
          · subst he; rw [decide_eq_true rfl]; exact hhi hc11
          · rw [decide_eq_false he]; exact hlo i (by omega)
        · rw [decide_eq_false hi, Bool.false_and, decide_eq_false (by omega)]
      have hk_lt : z.val / 2 ^ (c.val + 1) < 2 ^ (10 - c.val) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        have h2048 : 2 ^ (10 - c.val) * 2 ^ (c.val + 1) = 2048 := by
          rw [← pow_add, show (10 - c.val) + (c.val + 1) = 11 by omega]; decide
        rw [h2048]; exact z.isLt
      refine ⟨⟨z.val / 2 ^ (c.val + 1), hk_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hdm := Nat.mod_add_div z.val (2 ^ (c.val + 1))
      rw [hmod, mul_comm] at hdm
      exact hdm

theorem seamRole_card_eq (role : SeamRole) :
    (Finset.univ.filter fun z : Fin 2048 => seamRoleOf (xorClass z) = role).card =
      ∑ c ∈ Finset.univ.filter (fun c : Fin 12 => seamRoleOf c = role), divCount c := by
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := xorClass)
      (t := Finset.univ.filter (fun c : Fin 12 => seamRoleOf c = role))
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← xorClass_card c, Finset.card_eq_sum_ones]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_filter.mp hc).2, h⟩⟩

theorem seamRole_card :
    (Finset.univ.filter fun z : Fin 2048 => seamRoleOf (xorClass z) = .ON_0).card = 1 ∧
    (Finset.univ.filter fun z : Fin 2048 => seamRoleOf (xorClass z) = .CA).card = 512 ∧
    (Finset.univ.filter fun z : Fin 2048 => seamRoleOf (xorClass z) = .CB).card = 448 ∧
    (Finset.univ.filter fun z : Fin 2048 => seamRoleOf (xorClass z) = .OT).card = 1024 ∧
    (Finset.univ.filter fun z : Fin 2048 => seamRoleOf (xorClass z) = .W_b0).card = 32 ∧
    (Finset.univ.filter fun z : Fin 2048 => seamRoleOf (xorClass z) = .SA_b1).card = 16 ∧
    (Finset.univ.filter fun z : Fin 2048 => seamRoleOf (xorClass z) = .SB_b1).card = 15 := by
  simp only [seamRole_card_eq]
  decide

theorem prefixClass_card (prePid : Fin 2048) (c : Fin 12) :
    (Finset.univ.filter fun pre : Fin 2048 => prefixClass prePid pre = c).card = divCount c := by
  rw [← xorClass_card c]
  let e : Fin 2048 ≃ Fin 2048 := (xorFin2048_invol prePid).toPerm
  refine Finset.card_bij (fun pre _ => e pre) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro pre hpre
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpre).2⟩
  · intro z hz
    refine ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, xorFin2048_invol prePid z⟩
    change xorClass (xorFin2048 (xorFin2048 z prePid) prePid) = c
    have hinv : xorFin2048 (xorFin2048 z prePid) prePid = z := xorFin2048_invol prePid z
    rw [hinv]
    exact (Finset.mem_filter.mp hz).2

theorem divClass_card (pid : PathID) (c : Fin 12) :
    (Finset.univ.filter fun a : PathID => divClass pid a = c).card = divCount c * 2 ^ 39 := by
  rw [← prefixClass_card (splitPath 11 (by decide) pid).1 c, Finset.card_filter,
    ← (splitPath 11 (by decide)).symm.sum_comp, Fintype.sum_prod_type]
  have hstep : ∀ pre : Fin 2048,
      (∑ suf : Fin (2 ^ 39),
        if divClass pid ((splitPath 11 (by decide)).symm (pre, suf)) = c then (1 : ℕ) else 0) =
      (if prefixClass (splitPath 11 (by decide) pid).1 pre = c then 1 else 0) * 2 ^ 39 := by
    intro pre
    have heq : ∀ suf : Fin (2 ^ 39),
        divClass pid ((splitPath 11 (by decide)).symm (pre, suf)) =
          prefixClass (splitPath 11 (by decide) pid).1 pre := by
      intro suf
      simp [divClass]
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  simp only [hstep, ← Finset.sum_mul, ← Finset.card_filter]
  congr 1

theorem divClass_card_div (pid : PathID) (c : Fin 12) :
    ((Finset.univ.filter fun a : PathID => divClass pid a = c).card : ℚ) / ((2 ^ 50 : ℕ) : ℚ) =
      divWeight c := by
  rw [divClass_card, divWeight, Nat.cast_mul]
  have hpow : ((2 ^ 50 : ℕ) : ℚ) = 2048 * ((2 ^ 39 : ℕ) : ℚ) := by
    have : 2 ^ 50 = 2048 * 2 ^ 39 := by decide
    rw [this, Nat.cast_mul]; norm_num
  have h39 : ((2 ^ 39 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos 39).ne'
  rw [hpow, mul_div_mul_right _ _ h39]

theorem divClass_iff_bits (pid a : PathID) (c : Fin 12) :
    divClass pid a = c ↔
      (∀ i < c.val, a.val.testBit i = pid.val.testBit i) ∧
      (c.val < 11 → a.val.testBit c.val ≠ pid.val.testBit c.val) := by
  rw [divClass, prefixClass, xorClass_spec]
  have htb : ∀ i < 11,
      (xorFin2048 (splitPath 11 (by decide) a).1 (splitPath 11 (by decide) pid).1).val.testBit i =
        (a.val.testBit i != pid.val.testBit i) := by
    intro i hi
    change ((a.val % 2 ^ 11) ^^^ (pid.val % 2 ^ 11)).testBit i = _
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      decide_eq_true hi, Bool.true_and, Bool.true_and]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun i hi => ?_, fun hlt => ?_⟩
    · have h1 := hlo i hi
      rw [htb i (by have := c.isLt; omega)] at h1
      cases ha : a.val.testBit i <;> cases hp : pid.val.testBit i <;> simp_all
    · have h1 := hhi hlt
      rw [htb c.val hlt] at h1
      cases ha : a.val.testBit c.val <;> cases hp : pid.val.testBit c.val <;> simp_all
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun i hi => ?_, fun hlt => ?_⟩
    · rw [htb i (by have := c.isLt; omega), hlo i hi]; simp
    · rw [htb c.val hlt]
      have hne := hhi hlt
      cases ha : a.val.testBit c.val <;> cases hp : pid.val.testBit c.val <;> simp_all

theorem divClass_depends_prefix (pid : PathID) (c : Fin 12) {L : ℕ} (hL : L ≤ 50)
    (hcL : c.val + 1 ≤ L ∨ (c.val = 11 ∧ 11 ≤ L)) {a b : PathID}
    (he : (splitPath L hL a).1 = (splitPath L hL b).1) :
    divClass pid a = c ↔ divClass pid b = c := by
  have hbit : ∀ i < L, a.val.testBit i = b.val.testBit i := by
    intro i hi
    have hval : a.val % 2 ^ L = b.val % 2 ^ L := congrArg Fin.val he
    have h1 := congrArg (fun n => n.testBit i) hval
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] using h1
  rw [divClass_iff_bits, divClass_iff_bits]
  refine and_congr (forall_congr' fun i => forall_congr' fun hi => ?_)
    (imp_congr_right fun hlt => ?_)
  · have hiL : i < L := by rcases hcL with h | ⟨h1, h2⟩ <;> omega
    rw [hbit i hiL]
  · have hcL' : c.val < L := by rcases hcL with h | ⟨h1, h2⟩ <;> omega
    rw [hbit c.val hcL']

private theorem prefix_stepMask_false {p : Pos} {r : Route} {a : PathID} {l : ℕ} (hl : l < 10)
    (hne : (pathOf p a).index l ≠ r.index l) :
    stepMask p r a l = (false, false) ∧ (pathOf p a).index (l + 1) ≠ r.index (l + 1) := by
  have h1 : (pathOf p a).index (l + 1) ≠ r.sibling l := by
    intro heq
    have hdiv := congrArg (· / 2) heq
    rw [Route.index, Route.sibling, prefix_parent hl, prefix_parent hl] at hdiv
    exact hne hdiv
  have h2 : (pathOf p a).sibling l ≠ r.sibling l := by
    intro heq
    have hdiv := congrArg (· / 2) heq
    rw [Route.sibling, Route.sibling, prefix_parent hl, prefix_parent hl] at hdiv
    exact hne hdiv
  have h3 : (pathOf p a).index (l + 1) ≠ r.index (l + 1) := by
    intro heq
    have hdiv := congrArg (· / 2) heq
    rw [Route.index, Route.index, prefix_parent hl, prefix_parent hl] at hdiv
    exact hne hdiv
  exact ⟨by simp [stepMask, h1, h2], h3⟩

private theorem divClass_stepMask_prefix (p : Pos) (pid a : PathID) (c : Fin 12)
    (hc : divClass pid a = c) :
    (∀ l < 10, stepMask p (pathOf p pid) a l =
      (decide (l + 1 = c.val), decide (l + 1 < c.val))) ∧
    (c.val = 11 → delta (pathOf p a) (pathOf p pid) 10 = 0) ∧
    (c.val = 0 → delta (pathOf p a) (pathOf p pid) 0 =
      (if (pathOf p pid).root then (-2 : ℤ) else 2) % (RING_M : ℤ)) ∧
    (1 ≤ c.val → c.val < 11 →
      delta (pathOf p a) (pathOf p pid) c.val =
        (if (pathOf p pid).branch (c.val - 1) then (-2 : ℤ) else 2) % (RING_M : ℤ)) := by
  obtain ⟨hlo, hhi⟩ := (divClass_iff_bits pid a c).mp hc
  have hroot : 0 < c.val → (pathOf p a).root = (pathOf p pid).root := fun h0 => by
    have h1 := pathBit_pathOf p a (i := 0) (by decide)
    have h2 := pathBit_pathOf p pid (i := 0) (by decide)
    simp only [pathBit] at h1 h2
    exact bit_inj (h1.trans ((congrArg bit (hlo 0 h0)).trans h2.symm))
  have hbr_eq : ∀ j, j + 1 < c.val → (pathOf p a).branch j = (pathOf p pid).branch j := fun j hj =>
    bit_inj (by
      have hj50 : j + 1 < 50 := by have := c.isLt; omega
      have h1 := pathBit_pathOf p a hj50
      have h2 := pathBit_pathOf p pid hj50
      simp only [pathBit, bits] at h1 h2
      rw [h1, h2, hlo (j + 1) hj])
  have hidx_eq : ∀ l, l < c.val → (pathOf p a).index l = (pathOf p pid).index l := by
    intro l
    induction l with
    | zero => intro h0; rw [Route.index, Route.index, hroot h0]
    | succ j ih =>
      intro hj
      rw [Route.index, Route.index, ih (by omega), hbr_eq j hj]
  have hidx_ne : ∀ l ≤ 10, c.val ≤ l → (pathOf p a).index l ≠ (pathOf p pid).index l := by
    intro l hl hcl
    induction l, hcl using Nat.le_induction with
    | base =>
      cases hc0 : c.val with
      | zero =>
        have hne : (pathOf p a).root ≠ (pathOf p pid).root := by
          intro heq
          have h1 := pathBit_pathOf p a (i := 0) (by decide)
          have h2 := pathBit_pathOf p pid (i := 0) (by decide)
          simp only [pathBit] at h1 h2
          have hbit : a.val.testBit 0 = pid.val.testBit 0 :=
            bit_inj (h1.symm.trans ((congrArg bit heq).trans h2))
          exact (hhi (by omega)) (by simpa [hc0] using hbit)
        exact mt (index_zero_eq_iff (pathOf p a) (pathOf p pid)).mp hne
      | succ k =>
        have hidxk : (pathOf p a).index k = (pathOf p pid).index k := hidx_eq k (by omega)
        have hbr_ne : (pathOf p a).branch k ≠ (pathOf p pid).branch k := by
          intro heq
          have h1 := pathBit_pathOf p a (i := k + 1) (by omega)
          have h2 := pathBit_pathOf p pid (i := k + 1) (by omega)
          simp only [pathBit, bits] at h1 h2
          have hbit : a.val.testBit (k + 1) = pid.val.testBit (k + 1) :=
            bit_inj (h1.symm.trans ((congrArg bit heq).trans h2))
          exact (hhi (by omega)) (by simpa [hc0] using hbit)
        have hstep := on_step_diff (pathOf p a) (pathOf p pid) k hidxk hbr_ne
        rw [hstep.1]
        exact (sibling_ne (pathOf p pid) k).symm
    | succ m hm ih =>
      exact (prefix_stepMask_false (by omega) (ih (by omega))).2
  refine ⟨fun l hl => ?_, fun h11 => ?_, fun h0 => ?_, fun hk hk11 => ?_⟩
  · by_cases hlt : l + 1 < c.val
    · have h1 := on_step_same (pathOf p a) (pathOf p pid) l (hidx_eq l (by omega)) (hbr_eq l hlt)
      simp [stepMask, h1.2.2, h1.2.1, hlt, show l + 1 ≠ c.val by omega]
    · by_cases heq : l + 1 = c.val
      · have hbr_ne : (pathOf p a).branch l ≠ (pathOf p pid).branch l := by
          intro he
          have h1 := pathBit_pathOf p a (i := l + 1) (by omega)
          have h2 := pathBit_pathOf p pid (i := l + 1) (by omega)
          simp only [pathBit, bits] at h1 h2
          have hbit : a.val.testBit (l + 1) = pid.val.testBit (l + 1) :=
            bit_inj (h1.symm.trans ((congrArg bit he).trans h2))
          exact (hhi (by omega)) (by simpa [heq] using hbit)
        have h1 := on_step_diff (pathOf p a) (pathOf p pid) l (hidx_eq l (by omega)) hbr_ne
        rw [stepMask, decide_eq_true h1.1, decide_eq_false h1.2.1, decide_eq_true heq,
          decide_eq_false (by omega)]
      · have hge : c.val ≤ l := by omega
        have h1 := (prefix_stepMask_false hl (hidx_ne l (by omega) hge)).1
        rw [h1]
        simp [show l + 1 ≠ c.val by omega, show ¬ l + 1 < c.val by omega]
  · exact (delta_zero _ _ 10).mpr (hidx_eq 10 (by omega))
  · have hne : (pathOf p a).root ≠ (pathOf p pid).root := by
      intro heq
      have h1 := pathBit_pathOf p a (i := 0) (by decide)
      have h2 := pathBit_pathOf p pid (i := 0) (by decide)
      simp only [pathBit] at h1 h2
      exact (hhi (by omega)) (by simpa [h0] using bit_inj (h1.symm.trans ((congrArg bit heq).trans h2)))
    cases ha : (pathOf p a).root <;> cases hp : (pathOf p pid).root
    · exact (hne (ha.trans hp.symm)).elim
    · simp only [delta, GateA.PrimeRing.relU, GateA.PrimeRing.walkPosInt, ha, hp, ↓reduceIte]
      decide +kernel
    · simp only [delta, GateA.PrimeRing.relU, GateA.PrimeRing.walkPosInt, ha, hp,
        Bool.false_eq_true, ↓reduceIte]
      decide +kernel
    · exact (hne (ha.trans hp.symm)).elim
  · let k := c.val - 1
    have hck : k + 1 = c.val := by omega
    have hbr_ne : (pathOf p a).branch k ≠ (pathOf p pid).branch k := by
      intro he
      have h1 := pathBit_pathOf p a (i := k + 1) (by omega)
      have h2 := pathBit_pathOf p pid (i := k + 1) (by omega)
      simp only [pathBit, bits] at h1 h2
      have hbit : a.val.testBit (k + 1) = pid.val.testBit (k + 1) :=
        bit_inj (h1.symm.trans ((congrArg bit he).trans h2))
      exact (hhi hk11) (by simpa [hck] using hbit)
    rw [← hck]
    exact on_step_diff_delta (pathOf p a) (pathOf p pid) k (hidx_eq k (by omega)) hbr_ne

theorem divClass_b0_b1_masks (p : Pos) (pid a : PathID) (c : Fin 12) (hc : divClass pid a = c) :
    singleBlockMask p pid a ⟨0, by decide⟩ = b0Mask c ∧
    singleBlockMask p pid a ⟨1, by decide⟩ = b1Mask c := by
  have hsm := (divClass_stepMask_prefix p pid a c hc).1
  have hmask : ∀ (b : Fin 2) (c : Fin 12),
      packTrace5 (fun u : Fin 5 =>
        (decide (5 * b.val + u.val + 1 = c.val), decide (5 * b.val + u.val + 1 < c.val))) =
      if b.val = 0 then b0Mask c else b1Mask c := by
    decide +kernel
  constructor
  · have h0 := hmask ⟨0, by decide⟩ c
    simp only [mul_zero, zero_add, ↓reduceIte] at h0
    rw [← h0]
    unfold singleBlockMask
    simp only [show (0 : ℕ) < 9 by decide, ↓reduceIte]
    congr 1; funext u
    simpa [remTrace] using hsm u.val (by omega)
  · have h1 := hmask ⟨1, by decide⟩ c
    simp only [mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h1
    rw [← h1]
    unfold singleBlockMask
    simp only [show (1 : ℕ) < 9 by decide, ↓reduceIte]
    congr 1; funext u
    simpa [remTrace] using hsm (5 + u.val) (by omega)

/-- For `c ∈ 5..10` (`W_b0, SA_b1, SB_b1`), cooldown (`d ≤ 9`) forces block 2 (`l = 10..14`)
to emit `(0, 0)` deterministically and `alivePath` up to layer 15 to hold unconditionally. -/
theorem divClass_b2_zero_and_alive (p : Pos) (pid a : PathID) (c : Fin 12)
    (hc : divClass pid a = c) (h5 : 5 ≤ c.val) (h10 : c.val ≤ 10) :
    singleBlockMask p pid a ⟨2, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩) ∧
    alivePath p (pathOf p pid) c.val (15 - c.val)
      (if (pathOf p pid).branch (c.val - 1) then (-2 : ℤ) else 2) a := by
  let u₀ : ℤ := if (pathOf p pid).branch (c.val - 1) then -2 else 2
  have hu₀ : u₀ = 2 ∨ u₀ = -2 := by cases (pathOf p pid).branch (c.val - 1) <;> simp [u₀]
  have hdel : delta (pathOf p a) (pathOf p pid) c.val = u₀ % (RING_M : ℤ) :=
    (divClass_stepMask_prefix p pid a c hc).2.2.2 (by omega) (by omega)
  have hcd : ∀ j ≤ 9,
      delta (pathOf p a) (pathOf p pid) (c.val + j) ≠ 0 ∧
      delta (pathOf p a) (pathOf p pid) (c.val + j) ≠ (-1 : ℤ) % (RING_M : ℤ) ∧
      delta (pathOf p a) (pathOf p pid) (c.val + j) ≠ (1 : ℤ) % (RING_M : ℤ) := by
    intro j hj
    have hc1 := cooldown (pathOf p a) (pathOf p pid) c.val j hj u₀ hu₀ hdel
    refine ⟨?_, hc1 (-1) (by simp), hc1 1 (by simp)⟩
    simpa [Int.zero_emod] using hc1 0 (by simp)
  constructor
  · unfold singleBlockMask
    simp only [show (2 : ℕ) < 9 by decide, ↓reduceIte]
    have hz : remTrace p (pathOf p pid) a 10 5 = fun _ => (false, false) := by
      funext u
      simp only [remTrace]
      have hlt : 10 + u.val - c.val ≤ 9 := by omega
      have hsum : c.val + (10 + u.val - c.val) = 10 + u.val := by omega
      have hcu := hcd (10 + u.val - c.val) hlt
      rw [hsum] at hcu
      have hidx : (pathOf p a).index (10 + u.val) ≠ (pathOf p pid).index (10 + u.val) :=
        mt (delta_zero _ _ _).mpr hcu.1
      have hmiss := off_step_miss (pathOf p a) (pathOf p pid) (10 + u.val) hidx hcu.2.1 hcu.2.2
      simp [stepMask, hmiss.2.1, hmiss.2.2]
    rw [hz]
    decide
  · rw [alivePath_iff_delta p (pathOf p pid) c.val (15 - c.val) u₀ a hdel]
    intro j hj
    have hcu := hcd j (by omega)
    exact ⟨hcu.2.1, hcu.2.2⟩

/-- For `c ∈ 0..4` (`OT, CA, CB`), `cooldown` (`d < 10`) forces `alivePath` up to layer 10
to hold unconditionally. -/
theorem divClass_alive_to_10 (p : Pos) (pid a : PathID) (c : Fin 12)
    (hc : divClass pid a = c) (h4 : c.val ≤ 4) :
    let u₀ : ℤ := if c.val = 0 then (if (pathOf p pid).root then -2 else 2)
                  else (if (pathOf p pid).branch (c.val - 1) then -2 else 2)
    alivePath p (pathOf p pid) c.val (10 - c.val) u₀ a := by
  intro u₀
  have hu₀ : u₀ = 2 ∨ u₀ = -2 := by
    by_cases h0 : c.val = 0
    · simp only [u₀, h0, ↓reduceIte]; cases (pathOf p pid).root <;> simp
    · simp only [u₀, h0, ↓reduceIte]; cases (pathOf p pid).branch (c.val - 1) <;> simp
  have hdel : delta (pathOf p a) (pathOf p pid) c.val = u₀ % (RING_M : ℤ) := by
    by_cases h0 : c.val = 0
    · simpa [u₀, h0] using (divClass_stepMask_prefix p pid a c hc).2.2.1 h0
    · simpa [u₀, h0] using (divClass_stepMask_prefix p pid a c hc).2.2.2 (by omega) (by omega)
  rw [alivePath_iff_delta p (pathOf p pid) c.val (10 - c.val) u₀ a hdel]
  intro j hj
  have hc1 := cooldown (pathOf p a) (pathOf p pid) c.val j (by omega) u₀ hu₀ hdel
  exact ⟨hc1 (-1) (by simp), hc1 1 (by simp)⟩

/-! ### 7. 1-Donor Full-Trace Domination & Main `q`-Donor Theorem (`direct_avgPaths_le_seam`) -/

/-- Exact 1-donor 8-ring-block PMF for divergence class `c : Fin 12` (blocks `b = 2..9`). -/
def seamTailProb (c : Fin 12) (M : Fin 8 → Fin 32 × Fin 32) : ℚ :=
  ∑ s3 : RState, b2Prob c (s3, M 0) * ringTailProb 6 s3 (fun j => M j.succ)

theorem seamTailProb_nonneg (c : Fin 12) (M : Fin 8 → Fin 32 × Fin 32) :
    0 ≤ seamTailProb c M :=
  Finset.sum_nonneg fun s3 _ => mul_nonneg (b2Prob_nonneg c _) (ringTailProb_nonneg 6 s3 _)

/-- Real 1-donor full 10-block PMF on `FullTrace := Fin 10 → Fin 32 × Fin 32`. -/
def realFullProb (p : Pos) (pid : PathID) (T : FullTrace) : ℚ :=
  ((Finset.univ.filter fun a : PathID => singleFullTrace p pid a = T).card : ℚ) /
    ((2 ^ 50 : ℕ) : ℚ)

theorem realFullProb_nonneg (p : Pos) (pid : PathID) (T : FullTrace) :
    0 ≤ realFullProb p pid T :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Abstract `pid`-independent 1-donor full 10-block PMF on `FullTrace`. -/
def seamFullProb (T : FullTrace) : ℚ :=
  ∑ c : Fin 12,
    if T ⟨0, by decide⟩ = b0Mask c ∧ T ⟨1, by decide⟩ = b1Mask c then
      divWeight c * seamTailProb c (fun j : Fin 8 => T ⟨j.val + 2, by omega⟩)
    else 0

theorem seamFullProb_nonneg (T : FullTrace) : 0 ≤ seamFullProb T :=
  Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact mul_nonneg (divWeight_nonneg c) (seamTailProb_nonneg c _)
    · exact le_rfl

/-- Combine blocks 0, 1 with 8 ring blocks `Fin 8 → Fin 32 × Fin 32` into `FullTrace`. -/
def cons2Trace (m0 m1 : Fin 32 × Fin 32) (M : Fin 8 → Fin 32 × Fin 32) : FullTrace :=
  fun b =>
    if b.val = 0 then m0
    else if b.val = 1 then m1
    else M ⟨b.val - 2, by omega⟩

private theorem cons2Trace_zero (m0 m1 : Fin 32 × Fin 32) (M : Fin 8 → Fin 32 × Fin 32) :
    cons2Trace m0 m1 M ⟨0, by decide⟩ = m0 := rfl

private theorem cons2Trace_one (m0 m1 : Fin 32 × Fin 32) (M : Fin 8 → Fin 32 × Fin 32) :
    cons2Trace m0 m1 M ⟨1, by decide⟩ = m1 := rfl

private theorem cons2Trace_add2 (m0 m1 : Fin 32 × Fin 32) (M : Fin 8 → Fin 32 × Fin 32) (j : Fin 8) :
    cons2Trace m0 m1 M ⟨j.val + 2, by omega⟩ = M j := by
  simp [cons2Trace]

private def fullTraceEquiv :
    ((Fin 32 × Fin 32) × (Fin 32 × Fin 32) × (Fin 8 → Fin 32 × Fin 32)) ≃ FullTrace where
  toFun p := cons2Trace p.1 p.2.1 p.2.2
  invFun T := (T ⟨0, by decide⟩, T ⟨1, by decide⟩, fun j => T ⟨j.val + 2, by omega⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext j; simp [cons2Trace]
  right_inv T := by
    funext b
    simp only [cons2Trace]
    split_ifs with h0 h1
    · congr 1; exact Fin.ext h0.symm
    · congr 1; exact Fin.ext h1.symm
    · congr 1; apply Fin.ext; dsimp only; omega

theorem sum_realFullProb (p : Pos) (pid : PathID) (G : FullTrace → ℚ) :
    ∑ T : FullTrace, realFullProb p pid T * G T =
      (∑ a : PathID, G (singleFullTrace p pid a)) / ((2 ^ 50 : ℕ) : ℚ) := by
  unfold realFullProb
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  refine congrArg (· / ((2 ^ 50 : ℕ) : ℚ)) ?_
  have hfib : ∀ T : FullTrace,
      ((Finset.univ.filter fun a : PathID => singleFullTrace p pid a = T).card : ℚ) * G T =
      ∑ a ∈ Finset.univ.filter (fun a : PathID => singleFullTrace p pid a = T),
        G (singleFullTrace p pid a) := by
    intro T
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  simp_rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := singleFullTrace p pid) (f := fun a => G (singleFullTrace p pid a))
    (fun _ _ => Finset.mem_univ _)

theorem sum_seamFullProb (G : FullTrace → ℚ) :
    ∑ T : FullTrace, seamFullProb T * G T =
      ∑ c : Fin 12, divWeight c *
        ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M) := by
  unfold seamFullProb
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← fullTraceEquiv.sum_comp, Fintype.sum_prod_type]
  have h0 : ∀ m0 : Fin 32 × Fin 32,
      (∑ p : (Fin 32 × Fin 32) × (Fin 8 → Fin 32 × Fin 32),
        (if fullTraceEquiv (m0, p) ⟨0, by decide⟩ = b0Mask c ∧
            fullTraceEquiv (m0, p) ⟨1, by decide⟩ = b1Mask c then
          divWeight c * seamTailProb c (fun j : Fin 8 => fullTraceEquiv (m0, p) ⟨j.val + 2, by omega⟩)
        else 0) * G (fullTraceEquiv (m0, p))) =
      if m0 = b0Mask c then
        divWeight c * ∑ M : Fin 8 → Fin 32 × Fin 32,
          seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M)
      else 0 := by
    intro m0
    rw [Fintype.sum_prod_type]
    simp only [fullTraceEquiv, Equiv.coe_fn_mk, cons2Trace_zero, cons2Trace_one, cons2Trace_add2]
    by_cases hm0 : m0 = b0Mask c
    · subst hm0
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (b1Mask c)]
      · simp only [↓reduceIte, mul_assoc, Finset.mul_sum]
      · intro m1 _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hm0, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  trans (∑ m0 : Fin 32 × Fin 32,
    if m0 = b0Mask c then
      divWeight c * ∑ M : Fin 8 → Fin 32 × Fin 32,
        seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M)
    else 0)
  · exact Finset.sum_congr rfl fun m0 _ => h0 m0
  · rw [Finset.sum_eq_single (b0Mask c)]
    · simp
    · intro m0 _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Componentwise partial order on `FullTrace := Fin 10 → Fin 32 × Fin 32`. -/
def fullTraceLe (T1 T2 : FullTrace) : Prop :=
  ∀ b : Fin 10, mask2Le (T1 b) (T2 b)

theorem fullTraceLe_refl (T : FullTrace) : fullTraceLe T T :=
  fun _ => mask2Le_refl _

/-- **1-Donor Full-Trace Stochastic Domination (`single_fullTrace_dom`)**:
For any target `pid : PathID` and any nonneg monotone test function `G : FullTrace → ℚ`,
the real 1-donor expectation over `PathID` is bounded above by the `pid`-independent
seam-renewal expectation `seamFullProb`. -/
theorem single_fullTrace_dom (p : Pos) (pid : PathID)
    (G : FullTrace → ℚ) (hG_nn : ∀ T, 0 ≤ G T)
    (hG_mono : ∀ T1 T2, fullTraceLe T1 T2 → G T1 ≤ G T2) :
    ∑ T : FullTrace, realFullProb p pid T * G T ≤
      ∑ T : FullTrace, seamFullProb T * G T := by
  rw [sum_realFullProb, sum_seamFullProb]
  have hpart :
      (∑ a : PathID, G (singleFullTrace p pid a)) =
      ∑ c : Fin 12, ∑ a ∈ Finset.univ.filter (fun a : PathID => divClass pid a = c),
        G (singleFullTrace p pid a) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := divClass pid) (fun _ _ => Finset.mem_univ _)]
  rw [hpart, Finset.sum_div]
  refine Finset.sum_le_sum fun c _ => ?_
  have h250_pos : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  rw [← divClass_card_div pid c, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ h250_pos.le
  rw [← pSum_eq_sum (fun a : PathID => divClass pid a = c),
      ← pCard_eq_card (fun a : PathID => divClass pid a = c)]
  -- Bound class c using single_layer_dom_on_pSum / single_layer_dom_off_pSum
  let r := pathOf p pid
  have hmono8 : ∀ (c : Fin 12),
      MonoG 39 (fun tr on49 => G (cons2Trace (b0Mask c) (b1Mask c) (packRingTrace 7 tr on49))) := by
    intro c'
    refine ⟨fun _ _ => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun b => ?_⟩
    simp only [cons2Trace]
    split_ifs
    · exact mask2Le_refl _
    · exact mask2Le_refl _
    · exact packRingTrace_mono 7 ht hb _
  have hmono7 : ∀ (c : Fin 12),
      MonoG 34 (fun tr on49 =>
        G (cons2Trace (b0Mask c) (b1Mask c)
          (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) (packRingTrace 6 tr on49)))) := by
    intro c'
    refine ⟨fun _ _ => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun b => ?_⟩
    simp only [cons2Trace]
    split_ifs
    · exact mask2Le_refl _
    · exact mask2Le_refl _
    · by_cases h2 : b.val = 2
      · simp [h2, mask2Le_refl]
      · have hsucc : (⟨b.val - 2, by omega⟩ : Fin 8) = Fin.succ ⟨b.val - 3, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [hsucc, Fin.cons_succ, Fin.cons_succ]
        exact packRingTrace_mono 6 ht hb _
  have hft8 : ∀ (a : PathID), divClass pid a = c →
      singleFullTrace p pid a =
        cons2Trace (b0Mask c) (b1Mask c)
          (packRingTrace 7 (remTrace p r a 10 39) (termOn p r a)) := by
    intro a ha
    obtain ⟨hb0, hb1⟩ := divClass_b0_b1_masks p pid a c ha
    funext b
    simp only [singleFullTrace, cons2Trace]
    split_ifs with h0 h1
    · have hb : b = ⟨0, by decide⟩ := Fin.ext h0
      rw [hb, hb0]
    · have hb : b = ⟨1, by decide⟩ := Fin.ext h1
      rw [hb, hb1]
    · have hpack := packRingTrace_remTrace 7 p pid a 2 (by decide) ⟨b.val - 2, by omega⟩
      have hb : (⟨2 + (b.val - 2), by omega⟩ : Fin 10) = b := Fin.ext (by dsimp only; omega)
      rw [hb] at hpack
      exact hpack.symm
  have hft7 : ∀ (a : PathID), divClass pid a = c → 5 ≤ c.val → c.val ≤ 10 →
      singleFullTrace p pid a =
        cons2Trace (b0Mask c) (b1Mask c)
          (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩)
            (packRingTrace 6 (remTrace p r a 15 34) (termOn p r a))) := by
    intro a ha h5 h10
    obtain ⟨hb0, hb1⟩ := divClass_b0_b1_masks p pid a c ha
    have hb2 := (divClass_b2_zero_and_alive p pid a c ha h5 h10).1
    funext b
    simp only [singleFullTrace, cons2Trace]
    split_ifs with h0 h1
    · have hb : b = ⟨0, by decide⟩ := Fin.ext h0
      rw [hb, hb0]
    · have hb : b = ⟨1, by decide⟩ := Fin.ext h1
      rw [hb, hb1]
    · by_cases h2 : b.val = 2
      · have hidx : (⟨b.val - 2, by omega⟩ : Fin 8) = 0 := Fin.ext (by dsimp only; omega)
        have hb : b = ⟨2, by decide⟩ := Fin.ext h2
        rw [hidx, Fin.cons_zero, hb, hb2]
      · have hidx : (⟨b.val - 2, by omega⟩ : Fin 8) = Fin.succ ⟨b.val - 3, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hidx, Fin.cons_succ]
        have hpack := packRingTrace_remTrace 6 p pid a 3 (by decide) ⟨b.val - 3, by omega⟩
        have hb : (⟨3 + (b.val - 3), by omega⟩ : Fin 10) = b := Fin.ext (by dsimp only; omega)
        rw [hb] at hpack
        exact hpack.symm
  have hactive : ∀ (s0 : RState),
      (∀ x, b2Prob c x = blockProb s0 x) →
      chainEval 39 (uOf 10) (.ofR s0)
        (fun tr stF => G (cons2Trace (b0Mask c) (b1Mask c) (packRingTrace 7 tr (isOn stF)))) =
      ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M) := by
    intro s0 hb2eq
    have hu10 : uOf 10 = 0 := rfl
    rw [hu10, chainEval_39_eq_ringBlocks s0 (fun M => G (cons2Trace (b0Mask c) (b1Mask c) M))]
    refine Finset.sum_congr rfl fun M _ => ?_
    refine congrArg (· * G (cons2Trace (b0Mask c) (b1Mask c) M)) ?_
    simp only [ringTailProb, seamTailProb, hb2eq]
  have hzero2 : ∀ (s3 : RState),
      (∀ x, b2Prob c x = if x = (s3, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0) →
      chainEval 34 (uOf 15) (.ofR s3)
        (fun tr stF => G (cons2Trace (b0Mask c) (b1Mask c)
          (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) (packRingTrace 6 tr (isOn stF))))) =
      ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M) := by
    intro s3 hb2eq
    have hu15 : uOf 15 = 0 := rfl
    rw [hu15, chainEval_34_eq_ringBlocks s3
      (fun M' => G (cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) M')))]
    let e : (Fin 32 × Fin 32) × (Fin 7 → Fin 32 × Fin 32) ≃ (Fin 8 → Fin 32 × Fin 32) :=
      Fin.consEquiv (fun _ : Fin 8 => Fin 32 × Fin 32)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((⟨0, by decide⟩, ⟨0, by decide⟩) : Fin 32 × Fin 32)]
    · refine Finset.sum_congr rfl fun M' _ => ?_
      refine congrArg (· * _) ?_
      simp only [seamTailProb, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hb2eq]
      rw [Finset.sum_eq_single s3]
      · simp
      · intro s' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m2 _ hne
      refine Finset.sum_eq_zero fun M' _ => ?_
      have h0 : seamTailProb c (e (m2, M')) = 0 := by
        simp only [seamTailProb, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, hb2eq]
        refine Finset.sum_eq_zero fun s' _ => ?_
        have hne' : (s', m2) ≠ (s3, (⟨0, by decide⟩, ⟨0, by decide⟩)) :=
          fun h => hne (congrArg Prod.snd h)
        rw [if_neg hne', zero_mul]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Dispatch by exact divergence class c : Fin 12
  have hcase_act14 : ∀ (h1 : 1 ≤ c.val) (h4 : c.val ≤ 4) (s0 : RState)
      (hb2 : ∀ x, b2Prob c x = blockProb s0 x)
      (hdom0 : offDom false (10 - c.val) (uOf 10) (.ofR s0)),
      pSum (fun a => divClass pid a = c) (fun a => G (singleFullTrace p pid a)) ≤
        (pCard (fun a => divClass pid a = c) : ℚ) *
          ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M) := by
    intro h1 h4 s0 hb2 hdom0
    rw [pSum_congr (fun a ha => congrArg G (hft8 a ha)), ← hactive s0 hb2]
    let u₀ : ℤ := if r.branch (c.val - 1) then -2 else 2
    have hal : ∀ a, (divClass pid a = c ∧ alivePath p r c.val (10 - c.val) u₀ a) ↔
        divClass pid a = c := fun a => by
      refine ⟨And.left, fun ha => ⟨ha, ?_⟩⟩
      have h0 := divClass_alive_to_10 p pid a c ha h4
      have hne0 : c.val ≠ 0 := by omega
      simpa [u₀, hne0] using h0
    have hdom := single_layer_dom_off_pSum p r (l₀ := c.val) (l := 10) (rem := 39)
      (by omega) (by decide) (reset_ite_pm2 (r.branch (c.val - 1)))
      (fun a => divClass pid a = c)
      (fun a b hab => divClass_depends_prefix pid c (by omega) (Or.inl le_rfl) hab)
      (fun a ha => (divClass_stepMask_prefix p pid a c ha).2.2.2 h1 (by omega))
      (.ofR s0) hdom0 _ (hmono8 c)
    rw [pSum_ext _ hal, pCard_ext hal] at hdom
    exact hdom
  have hcase_z510 : ∀ (h5 : 5 ≤ c.val) (h10 : c.val ≤ 10) (s3 : RState)
      (hb2 : ∀ x, b2Prob c x = if x = (s3, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0)
      (hdom0 : offDom false (15 - c.val) (uOf 15) (.ofR s3)),
      pSum (fun a => divClass pid a = c) (fun a => G (singleFullTrace p pid a)) ≤
        (pCard (fun a => divClass pid a = c) : ℚ) *
          ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M) := by
    intro h5 h10 s3 hb2 hdom0
    rw [pSum_congr (fun a ha => congrArg G (hft7 a ha h5 h10)), ← hzero2 s3 hb2]
    let u₀ : ℤ := if r.branch (c.val - 1) then -2 else 2
    have hal : ∀ a, (divClass pid a = c ∧ alivePath p r c.val (15 - c.val) u₀ a) ↔
        divClass pid a = c := fun a =>
      ⟨And.left, fun ha => ⟨ha, (divClass_b2_zero_and_alive p pid a c ha h5 h10).2⟩⟩
    have hdom := single_layer_dom_off_pSum p r (l₀ := c.val) (l := 15) (rem := 34)
      (by omega) (by decide) (reset_ite_pm2 (r.branch (c.val - 1)))
      (fun a => divClass pid a = c)
      (fun a b hab => divClass_depends_prefix pid c (by omega) (Or.inl le_rfl) hab)
      (fun a ha => (divClass_stepMask_prefix p pid a c ha).2.2.2 (by omega) (by omega))
      (.ofR s3) hdom0 _ (hmono7 c)
    rw [pSum_ext _ hal, pCard_ext hal] at hdom
    exact hdom
  have hcase_0 : c.val = 0 →
      (∀ x, b2Prob c x = blockProb .W2 x) →
      pSum (fun a => divClass pid a = c) (fun a => G (singleFullTrace p pid a)) ≤
        (pCard (fun a => divClass pid a = c) : ℚ) *
          ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M) := by
    intro hc0 hb2
    rw [pSum_congr (fun a ha => congrArg G (hft8 a ha)), ← hactive .W2 hb2]
    let u₀ : ℤ := if r.root then -2 else 2
    have hal : ∀ a, (divClass pid a = c ∧ alivePath p r 0 (10 - 0) u₀ a) ↔
        divClass pid a = c := fun a => by
      refine ⟨And.left, fun ha => ⟨ha, ?_⟩⟩
      have h0 := divClass_alive_to_10 p pid a c ha (by omega)
      simpa only [hc0, ↓reduceIte] using h0
    have hdom := single_layer_dom_off_pSum p r (l₀ := 0) (l := 10) (rem := 39)
      (by decide) (by decide) (reset_ite_pm2 r.root)
      (fun a => divClass pid a = c)
      (fun a b hab => divClass_depends_prefix pid c (by decide) (Or.inl (by omega)) hab)
      (fun a ha => (divClass_stepMask_prefix p pid a c ha).2.2.1 hc0)
      (.ofR .W2) (by simp [offDom, uOf]) _ (hmono8 c)
    rw [pSum_ext _ hal, pCard_ext hal] at hdom
    exact hdom
  have hcase_11 : c.val = 11 →
      (∀ x, b2Prob c x = blockProb .ON_0 x) →
      pSum (fun a => divClass pid a = c) (fun a => G (singleFullTrace p pid a)) ≤
        (pCard (fun a => divClass pid a = c) : ℚ) *
          ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (cons2Trace (b0Mask c) (b1Mask c) M) := by
    intro hc11 hb2
    rw [pSum_congr (fun a ha => congrArg G (hft8 a ha)), ← hactive .ON_0 hb2]
    have hdom := single_layer_dom_on_pSum p r (l := 10) (rem := 39) (by decide)
      (fun a => divClass pid a = c)
      (fun a b hab => divClass_depends_prefix pid c (by decide) (Or.inr ⟨hc11, le_rfl⟩) hab)
      (fun a ha => (divClass_stepMask_prefix p pid a c ha).2.1 hc11)
      _ (hmono8 c)
    exact hdom
  fin_cases c
  · exact hcase_0 rfl (fun _ => rfl)
  · exact hcase_act14 (by decide) (by decide) .W1_a (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_act14 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_act14 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_act14 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W2 (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_a (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_11 rfl (fun _ => rfl)

/-- Exact `pid`-independent seam-renewal direct-coverage expectation for `q` i.i.d. donors
(compressed over the 12 prefix divergence classes with weights `divWeight`). -/
def seamDirectExact (q : ℕ) : ℚ :=
  ∑ cs : Fin q → Fin 12, (∏ d : Fin q, divWeight (cs d)) *
    (blockCovExact (fun d => b0Mask (cs d)) *
     blockCovExact (fun d => b1Mask (cs d)) *
     ∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (cs d) (xs2 d)) *
       (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1)))

/-- Equivalent uniform-average form over `q` i.i.d. 11-bit prefixes `Fin q → Fin 2048`. -/
def seamDirectExact2048 (q : ℕ) : ℚ :=
  (∑ pres : Fin q → Fin 2048,
    blockCovExact (fun d => b0Mask (xorClass (pres d))) *
    blockCovExact (fun d => b1Mask (xorClass (pres d))) *
    ∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (xorClass (pres d)) (xs2 d)) *
      (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1))) /
  ((2048 : ℚ) ^ q)

theorem seamDirectExact2048_eq (q : ℕ) : seamDirectExact2048 q = seamDirectExact q := by
  unfold seamDirectExact2048 seamDirectExact
  let inner : (Fin q → Fin 12) → ℚ := fun cs =>
    blockCovExact (fun d => b0Mask (cs d)) *
    blockCovExact (fun d => b1Mask (cs d)) *
    ∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (cs d) (xs2 d)) *
      (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1))
  have hfib :
      (∑ pres : Fin q → Fin 2048, inner (fun d => xorClass (pres d))) =
      ∑ cs : Fin q → Fin 12,
        ((Finset.univ.filter fun pres : Fin q → Fin 2048 =>
          (fun d => xorClass (pres d)) = cs).card : ℚ) * inner cs := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun pres : Fin q → Fin 2048 => fun d => xorClass (pres d))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun cs _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun pres hpres => ?_
    rw [(Finset.mem_filter.mp hpres).2]
  have hcard : ∀ cs : Fin q → Fin 12,
      (Finset.univ.filter fun pres : Fin q → Fin 2048 => (fun d => xorClass (pres d)) = cs).card =
        ∏ d : Fin q, divCount (cs d) := by
    intro cs
    have heq :
        (Finset.univ.filter fun pres : Fin q → Fin 2048 => (fun d => xorClass (pres d)) = cs) =
        Fintype.piFinset fun d : Fin q => Finset.univ.filter fun z : Fin 2048 => xorClass z = cs d := by
      ext pres
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    rw [heq, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun d _ => xorClass_card (cs d)
  rw [show (∑ pres : Fin q → Fin 2048,
      blockCovExact (fun d => b0Mask (xorClass (pres d))) *
      blockCovExact (fun d => b1Mask (xorClass (pres d))) *
      ∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (xorClass (pres d)) (xs2 d)) *
        (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1))) =
      ∑ pres : Fin q → Fin 2048, inner (fun d => xorClass (pres d)) from rfl,
    hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun cs _ => ?_
  rw [hcard cs, Nat.cast_prod, mul_div_right_comm]
  refine congrArg (· * inner cs) ?_
  simp only [divWeight, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sum_seamFullProb_prod_eq_seamDirectExact (q : ℕ) :
    ∑ Ts : Fin q → FullTrace,
      (∏ d : Fin q, seamFullProb (Ts d)) *
      (∏ b : Fin 10, blockCovExact (fun d => Ts d b)) =
    seamDirectExact q := by
  let e : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 32 × Fin 32) ×
      (Fin q → Fin 8 → Fin 32 × Fin 32)) ≃ (Fin q → FullTrace) :=
    { toFun := fun p d => cons2Trace (p.1 d) (p.2.1 d) (p.2.2 d)
      invFun := fun Ts =>
        (fun d => Ts d ⟨0, by decide⟩,
         fun d => Ts d ⟨1, by decide⟩,
         fun d j => Ts d ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨m0, m1, M⟩ => by
        apply Prod.ext
        · funext d; rfl
        · apply Prod.ext
          · funext d; rfl
          · funext d j; simp [cons2Trace]
      right_inv := fun Ts => by
        funext d b
        simp only [cons2Trace]
        split_ifs with h0 h1
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext h1.symm
        · congr 1; apply Fin.ext; dsimp only; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h10 : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (M : Fin q → Fin 8 → Fin 32 × Fin 32),
      (∏ b : Fin 10, blockCovExact (fun d => e (m0, m1, M) d b)) =
      blockCovExact m0 * blockCovExact m1 *
        (∏ j : Fin 8, blockCovExact (fun d => M d j)) := by
    intro m0 m1 M
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    rfl
  simp_rw [h10]
  have hprod_seam : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (M : Fin q → Fin 8 → Fin 32 × Fin 32),
      (∏ d : Fin q, seamFullProb (e (m0, m1, M) d)) =
      ∑ cs : Fin q → Fin 12,
        if (∀ d, m0 d = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d)) then
          (∏ d : Fin q, divWeight (cs d)) * (∏ d : Fin q, seamTailProb (cs d) (M d))
        else 0 := by
    intro m0 m1 M
    simp only [seamFullProb, e, Equiv.coe_fn_mk, cons2Trace_zero, cons2Trace_one, cons2Trace_add2]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun cs _ => ?_
    by_cases h : (∀ d, m0 d = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d))
    · rw [if_pos h, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [if_pos ⟨h.1 d, h.2 d⟩]
    · rw [if_neg h]
      have hex : ∃ d : Fin q, ¬ (m0 d = b0Mask (cs d) ∧ m1 d = b1Mask (cs d)) := by
        by_contra hall
        push Not at hall
        exact h ⟨fun d => (hall d).1, fun d => (hall d).2⟩
      obtain ⟨d0, hd0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ d0) (if_neg hd0)
  simp_rw [hprod_seam, Finset.sum_mul]
  -- Pull cs to the outside
  have hswap :
      (∑ m0 : Fin q → Fin 32 × Fin 32, ∑ m1 : Fin q → Fin 32 × Fin 32,
        ∑ M : Fin q → Fin 8 → Fin 32 × Fin 32, ∑ cs : Fin q → Fin 12,
          (if (∀ d, m0 d = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d)) then
            (∏ d : Fin q, divWeight (cs d)) * (∏ d : Fin q, seamTailProb (cs d) (M d))
          else 0) * (blockCovExact m0 * blockCovExact m1 *
            (∏ j : Fin 8, blockCovExact (fun d => M d j)))) =
      ∑ cs : Fin q → Fin 12, (∏ d : Fin q, divWeight (cs d)) *
        (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) *
          ∑ M : Fin q → Fin 8 → Fin 32 × Fin 32,
            (∏ d : Fin q, seamTailProb (cs d) (M d)) *
            (∏ j : Fin 8, blockCovExact (fun d => M d j))) := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 8 → Fin 32 × Fin 32)))]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 32 × Fin 32)))
      (t := (Finset.univ : Finset (Fin q → Fin 12)))]
    refine Finset.sum_congr rfl fun cs _ => ?_
    rw [Finset.sum_eq_single (fun d => b0Mask (cs d))]
    · rw [Finset.sum_eq_single (fun d => b1Mask (cs d))]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [if_pos ⟨fun _ => rfl, fun _ => rfl⟩]
        ring
      · intro m1 _ hne
        refine Finset.sum_eq_zero fun M _ => ?_
        have hnot : ¬ ((∀ d, b0Mask (cs d) = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d))) :=
          fun h => hne (funext h.2)
        rw [if_neg hnot, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m0 _ hne
      refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun M _ => ?_
      have hnot : ¬ ((∀ d, m0 d = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d))) :=
        fun h => hne (funext h.1)
      rw [if_neg hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hswap]
  unfold seamDirectExact
  refine Finset.sum_congr rfl fun cs _ => ?_
  refine congrArg (fun x => (∏ d : Fin q, divWeight (cs d)) *
    (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) * x)) ?_
  -- Expand M : Fin q → Fin 8 → ... into block 2 (m2) and tail blocks 3..9 (Mrest)
  let e8 : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 7 → Fin 32 × Fin 32)) ≃
      (Fin q → Fin 8 → Fin 32 × Fin 32) :=
    { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
      invFun := fun M => (fun d => M d 0, fun d j => M d j.succ)
      left_inv := fun ⟨m2, Mr⟩ => by
        apply Prod.ext <;> funext d
        · simp
        · funext j; simp
      right_inv := fun M => by
        funext d i; cases i using Fin.cases <;> simp }
  rw [← e8.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (m2 : Fin q → Fin 32 × Fin 32) (Mr : Fin q → Fin 7 → Fin 32 × Fin 32),
      (∏ d : Fin q, seamTailProb (cs d) (e8 (m2, Mr) d)) *
      (∏ j : Fin 8, blockCovExact (fun d => e8 (m2, Mr) d j)) =
      ∑ sts3 : Fin q → RState,
        ((∏ d : Fin q, b2Prob (cs d) (sts3 d, m2 d)) * blockCovExact m2) *
        ((∏ d : Fin q, ringTailProb 6 (sts3 d) (Mr d)) *
         (∏ j : Fin 7, blockCovExact (fun d => Mr d j))) := by
    intro m2 Mr
    have hps : (∏ d : Fin q, seamTailProb (cs d) (e8 (m2, Mr) d)) =
        ∑ sts3 : Fin q → RState,
          (∏ d : Fin q, b2Prob (cs d) (sts3 d, m2 d)) *
          (∏ d : Fin q, ringTailProb 6 (sts3 d) (Mr d)) := by
      simp only [e8, Equiv.coe_fn_mk, seamTailProb, Fin.cons_zero, Fin.cons_succ]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun sts3 _ => by rw [Finset.prod_mul_distrib]
    have hcp : (∏ j : Fin 8, blockCovExact (fun d => e8 (m2, Mr) d j)) =
        blockCovExact m2 * (∏ j : Fin 7, blockCovExact (fun d => Mr d j)) := by
      rw [Fin.prod_univ_succ]; simp [e8]
    rw [hps, hcp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun sts3 _ => by ring
  simp_rw [hsplit]
  have hinner : ∀ m2 : Fin q → Fin 32 × Fin 32,
      (∑ Mr : Fin q → Fin 7 → Fin 32 × Fin 32, ∑ sts3 : Fin q → RState,
        ((∏ d : Fin q, b2Prob (cs d) (sts3 d, m2 d)) * blockCovExact m2) *
        ((∏ d : Fin q, ringTailProb 6 (sts3 d) (Mr d)) *
         (∏ j : Fin 7, blockCovExact (fun d => Mr d j)))) =
      ∑ sts3 : Fin q → RState,
        (∏ d : Fin q, b2Prob (cs d) (sts3 d, m2 d)) *
        (blockCovExact m2 * ringMultiVal 6 sts3) := by
    intro m2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sts3 _ => ?_
    rw [← Finset.mul_sum, sum_ringTailProb_eq_ringMultiVal 6 sts3, mul_assoc]
  simp_rw [hinner]
  let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
    { toFun := fun p d => (p.2 d, p.1 d)
      invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e2 _ _ fun ⟨m2, sts3⟩ => rfl

/-- **Main `q`-Donor Direct Domination Theorem (`direct_avgPaths_le_seam`)**:
For any position `p`, target path `pid : PathID`, and number of donors `q : ℕ`,
the exact `q`-donor uniform expectation of the direct 10-block coverage payoff
is bounded above by the pure `pid`-independent seam-renewal expectation `seamDirectExact q`. -/
theorem direct_avgPaths_le_seam (p : Pos) (pid : PathID) (q : ℕ) :
    avgPaths q (fun ps => ∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤
      seamDirectExact q := by
  let Ψ : (Fin q → FullTrace) → ℚ := fun Ts => ∏ b : Fin 10, blockCovExact (fun d => Ts d b)
  have hΨ_nn : ∀ Ts, 0 ≤ Ψ Ts := fun Ts =>
    Finset.prod_nonneg fun b _ => blockCovExact_nonneg _
  have hΨ_mono : ∀ Ts1 Ts2, (∀ d, fullTraceLe (Ts1 d) (Ts2 d)) → Ψ Ts1 ≤ Ψ Ts2 := fun Ts1 Ts2 h =>
    Finset.prod_le_prod (fun b _ => blockCovExact_nonneg _)
      (fun b _ => blockCovExact_mono fun d => h d b)
  have hreal_eq :
      avgPaths q (fun ps => ∏ b : Fin 10, blockPayoffDirect p pid ps b) =
        ∑ Ts : Fin q → FullTrace, (∏ d : Fin q, realFullProb p pid (Ts d)) * Ψ Ts := by
    unfold avgPaths
    have hpt : ∀ ps : Fin q → PathID,
        (∏ b : Fin 10, blockPayoffDirect p pid ps b) =
          Ψ (fun d => singleFullTrace p pid (ps d)) := by
      intro ps
      refine Finset.prod_congr rfl fun b _ => blockPayoffDirect_eq_blockCovExact p pid ps b
    simp_rw [hpt]
    have hfib :
        (∑ ps : Fin q → PathID, Ψ (fun d => singleFullTrace p pid (ps d))) =
        ∑ Ts : Fin q → FullTrace,
          ((Finset.univ.filter fun ps : Fin q → PathID =>
            (fun d => singleFullTrace p pid (ps d)) = Ts).card : ℚ) * Ψ Ts := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun ps : Fin q → PathID => fun d => singleFullTrace p pid (ps d))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun Ts _ => ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun ps hps => ?_
      rw [(Finset.mem_filter.mp hps).2]
    have hcard : ∀ Ts : Fin q → FullTrace,
        (Finset.univ.filter fun ps : Fin q → PathID =>
          (fun d => singleFullTrace p pid (ps d)) = Ts).card =
        ∏ d : Fin q, (Finset.univ.filter fun a : PathID => singleFullTrace p pid a = Ts d).card := by
      intro Ts
      have heq :
          (Finset.univ.filter fun ps : Fin q → PathID =>
            (fun d => singleFullTrace p pid (ps d)) = Ts) =
          Fintype.piFinset fun d : Fin q =>
            Finset.univ.filter fun a : PathID => singleFullTrace p pid a = Ts d := by
        ext ps
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
      rw [heq, Fintype.card_piFinset]
    rw [hfib, Finset.sum_div]
    refine Finset.sum_congr rfl fun Ts _ => ?_
    rw [hcard Ts, Nat.cast_prod, mul_div_right_comm]
    refine congrArg (· * Ψ Ts) ?_
    simp only [realFullProb, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [hreal_eq, ← sum_seamFullProb_prod_eq_seamDirectExact q]
  exact hybrid_iid_dom fullTraceLe fullTraceLe_refl
    (realFullProb p pid) seamFullProb
    (realFullProb_nonneg p pid) seamFullProb_nonneg
    (single_fullTrace_dom p pid) q Ψ hΨ_nn hΨ_mono

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingleDom
