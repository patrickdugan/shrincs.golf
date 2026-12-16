import ComparisonSim
import ZeroDetached

/-!
# Generic Expectation & Pointwise Lemmas for Replay.Comparison (ComparisonProvedPt.lean)

Abstract pointwise and arithmetic lemmas independent of plantH / ComparisonPlant*:
- ev_mono_support, ev_mono, ev_le_const, ev_swap_average, ev_const_mul
- 	apeBill_plus_small_le, cmpRate_eq_rate, indP_eq_unitCost, denseFts_eq_dense,
  indP_denseFts_eq_unitCost, unitCost_le_one, orKey_eq_det, ill_eq_parts
- step_E_exp_pt, step_dense_pt, step_mul_elim_pt, step_win_pt,
  verage_congr, elim_average_congr
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure (covL)
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2795.Red.Gen (ev_swap)
open ShrincsGolfCandidate.S2795.Cost (detBadH)
open ShrincsGolfCandidate.S2795.Eager (erun)
open Bgs4.Ext2899.R97 (Adv emptyCore)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 2048

attribute [local irreducible] treeShape leafList srchCap encode decode
  attemptM ftsSignM HT.verifyPath makeTopM

noncomputable section

theorem ev_mono_support {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support m, f x ≤ g x) : expectedValue m f ≤ expectedValue m g := by
  rw [expectedValue_def, expectedValue_def]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support m
  · exact mul_le_mul' le_rfl (h x hx)
  · rw [(probOutput_eq_zero_iff m x).mpr hx, zero_mul, zero_mul]

theorem ev_mono {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x, f x ≤ g x) : expectedValue m f ≤ expectedValue m g :=
  ev_mono_support m fun x _ => h x

theorem ev_le_const {α : Type} (m : ProbComp α) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ x, f x ≤ c) : expectedValue m f ≤ c := by
  rw [← Bgs4.Ext2899.R97.ev_const m c]
  exact ev_mono m h

theorem ev_swap_average {α : Type} (m : ProbComp α) (h : Hash) (u : Contest.Top)
    (adv : Adversary sizes) (seed : Seed)
    (F : α → Fibers → Script → (Message → Answer) → Values → ℝ≥0∞) :
    expectedValue m (fun r => average h u adv seed (F r)) =
      average h u adv seed (fun f p a v => expectedValue m fun r => F r f p a v) := by
  unfold average
  rw [ev_swap]; refine expectedValue_congr_of_support fun f _ => ?_
  rw [ev_swap]; refine expectedValue_congr_of_support fun p _ => ?_
  rw [ev_swap]; refine expectedValue_congr_of_support fun a _ => ?_
  rw [ev_swap]

theorem ev_const_mul {α : Type} (m : ProbComp α) (k : ℝ≥0∞) (F : α → ℝ≥0∞) :
    k * expectedValue m F = expectedValue m (fun x => k * F x) := by
  simp [expectedValue_def, ← ENNReal.tsum_mul_left, mul_left_comm]

theorem tapeBill_plus_small_le (q : Nat) (hlo : 381547 ≤ q) :
    ZeroMerge.tapeBill + ENNReal.ofReal (1 / (2 : ℝ) ^ 160) ≤
      ENNReal.ofReal ((q : ℝ) / (20000 * 2 ^ 127)) := by
  unfold ZeroMerge.tapeBill
  refine le_trans (add_le_add (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal Bgs4.Ext2899.EarlyTail.exp_neg255_le)) le_rfl) ?_
  have htf : tierFrac 35 (10 ^ 39) = ENNReal.ofReal ((35 : ℝ) / (10 : ℝ) ^ 39) := by
    unfold tierFrac
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    · exact (ENNReal.ofReal_natCast 35).symm
    · rw [show ((10 : ℝ) ^ 39) = ((10 ^ 39 : Nat) : ℝ) by norm_num]
      exact (ENNReal.ofReal_natCast (10 ^ 39)).symm
  rw [htf, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlo) (by positivity)))
  norm_num

theorem cmpRate_eq_rate : cmpRate = Replay.rate := by
  unfold cmpRate Replay.rate queryCharge; rfl

theorem indP_eq_unitCost (P : Prop) : indP P = Replay.unitCost P := by
  unfold indP cif Replay.unitCost
  by_cases h : P <;> simp [h]

theorem denseFts_eq_dense (sd : List Digest) : denseFts sd = ZeroMerge.dense sd := by
  classical
  apply propext
  unfold denseFts ZeroMerge.dense ZeroMerge.heavy ZeroMerge.many
  refine exists_congr fun z => ?_
  have hf : (fun x : Digest => decide (ftsHit z.1 z.2 x)) =
      (fun x : Digest => @decide (ZeroMerge.hit z.1 z.2 x) (Classical.propDecidable _)) := by
    funext x
    by_cases h : x.1 = z.1 ∧ x.2.val.testBit 0 = z.2
    · rw [decide_eq_true (show ftsHit z.1 z.2 x from h),
          @decide_eq_true _ (Classical.propDecidable _) (show ZeroMerge.hit z.1 z.2 x from h)]
    · rw [decide_eq_false (show ¬ ftsHit z.1 z.2 x from h),
          @decide_eq_false _ (Classical.propDecidable _) (show ¬ ZeroMerge.hit z.1 z.2 x from h)]
  rw [hf]

theorem indP_denseFts_eq_unitCost (sd : List Digest) :
    indP (denseFts sd) = Replay.unitCost (ZeroMerge.dense sd) := by
  rw [denseFts_eq_dense]
  exact indP_eq_unitCost (ZeroMerge.dense sd)

theorem unitCost_le_one (P : Prop) : Replay.unitCost P ≤ 1 := by
  unfold Replay.unitCost
  by_cases h : P <;> simp [h]

theorem forKey_eq_det {B : Set KeyLeaf} {A : Finset Pos} (hA : usable B = A)
    (hp : A.Nonempty) (tgt : Pos → Carry) (other : ProbComp Bool) :
    forKey B tgt other = det hp tgt other := by
  unfold forKey
  cases hA
  exact dif_pos hp

theorem bill_eq_parts (y : CoreD × Nat) :
    Replay.unitCost (detBadH covL y.1) + Replay.rate * (y.2 : ℝ≥0∞) = bill y := by
  unfold bill Replay.unitCost Replay.rate
  by_cases h1 : detBadH covL y.1 <;> simp [h1]

/-! ### 2. Abstract Pointwise Lemmas (Opaque `h : Hash` and `T`) -/

theorem step_E_exp_pt (adv : Adversary sizes) (h : Hash) (seed : Seed)
    (T : Fibers → Script → Adv Counter Message Digest) (q : Nat) :
    ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
      if hp : (pool h seed u).Nonempty then
        average h u adv seed fun f p a v =>
          Replay.unitCost (detBadH covL
            (erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v (T f p) q LIFETIME emptyCore).1)
      else 0) +
    ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
      if hp : (pool h seed u).Nonempty then
        average h u adv seed fun f p a v =>
          Replay.rate *
            ((erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v (T f p) q LIFETIME emptyCore).2 : ℝ≥0∞)
      else 0) ≤
    (evalWithAnswerFn h (makeTopM seed)).elim (keyExpense (fixedParams h seed) .done q) fun u =>
      expectedValue (fiberDraw (pool h seed u) (topTarget u)) fun f =>
        expectedValue (strategies adv (rootPK h u)) fun p =>
          keyExpense (fixedParams h seed) (T f p) q := by
  cases hm : evalWithAnswerFn h (makeTopM seed) with
  | none => rw [Option.elim_none, Option.elim_none, Option.elim_none, zero_add]; exact zero_le
  | some u =>
    rw [Option.elim_some, Option.elim_some, Option.elim_some]
    by_cases hp : (pool h seed u).Nonempty
    · rw [dif_pos hp, dif_pos hp]
      have hfp : fixedParams h seed = det hp (topTarget u) (pure false) := by
        unfold fixedParams
        rw [hm, Option.elim_some]
        exact forKey_eq_det (actual_pool h seed u hm) hp (topTarget u) (pure false)
      rw [← average_add]
      unfold average
      refine ev_mono _ fun f => ev_mono _ fun p => ?_
      rw [hfp, bill_law]
      refine ev_mono _ fun a => ev_mono _ fun v => le_of_eq (bill_eq_parts _)
    · rw [dif_neg hp, dif_neg hp, zero_add]; exact zero_le

theorem step_dense_pt (adv : Adversary sizes) (h : Hash) (seed : Seed)
    (T : Fibers → Script → Adv Counter Message Digest) (q : Nat) (hhi : q ≤ 2 ^ 127) :
    ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
      if hp : (pool h seed u).Nonempty then
        average h u adv seed fun f p a v =>
          Replay.unitCost (ZeroMerge.dense
            (erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v (T f p) q LIFETIME emptyCore).1.sd)
      else tooSmall h seed) ≤
    ZeroMerge.tapeBill + tooSmall h seed := by
  cases hm : evalWithAnswerFn h (makeTopM seed) with
  | none => rw [Option.elim_none]; exact zero_le
  | some u =>
    rw [Option.elim_some]
    by_cases hp : (pool h seed u).Nonempty
    · rw [dif_pos hp]
      by_cases hc : GateC.Renewal.lamW_den ≤ (pool h seed u).card
      · refine le_trans ?_ le_self_add
        unfold average
        refine ev_le_const _ fun f => ev_le_const _ fun p => ?_
        exact ZeroMerge.dense_law (T f p) q hp (topTarget u) (pure false) hc hhi
      · refine le_trans ?_ le_add_self
        rw [tooSmall, actual_pool h seed u hm, Replay.unitCost,
            if_pos (show (pool h seed u).card < GateC.Renewal.poolSize true from lt_of_not_ge hc)]
        unfold average
        refine ev_le_const _ fun f => ev_le_const _ fun p =>
          ev_le_const _ fun a => ev_le_const _ fun v => unitCost_le_one _
    · rw [dif_neg hp]; exact le_add_self

theorem step_mul_elim_pt (adv : Adversary sizes) (h : Hash) (seed : Seed) (k : ℝ≥0∞)
    (F : (u : Contest.Top) → (pool h seed u).Nonempty →
      Fibers → Script → (Message → Answer) → Values → ℝ≥0∞) :
    k * ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
      if hp : (pool h seed u).Nonempty then
        average h u adv seed (F u hp)
      else 0) ≤
    (evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
      if hp : (pool h seed u).Nonempty then
        average h u adv seed fun f p a v => k * F u hp f p a v
      else 0 := by
  cases evalWithAnswerFn h (makeTopM seed) with
  | none => rw [Option.elim_none, Option.elim_none, mul_zero]
  | some u =>
    rw [Option.elim_some, Option.elim_some]
    by_cases hp : (pool h seed u).Nonempty
    · rw [dif_pos hp, dif_pos hp]
      unfold average
      rw [ev_const_mul]; refine ev_mono _ fun f => ?_
      rw [ev_const_mul]; refine ev_mono _ fun p => ?_
      rw [ev_const_mul]; refine ev_mono _ fun a => ?_
      rw [ev_const_mul]
    · rw [dif_neg hp, dif_neg hp, mul_zero]

theorem step_win_pt (adv : Adversary sizes) (h : Hash) (seed : Seed) (q : Nat)
    (T : Fibers → Script → Adv Counter Message Digest)
    (B : (u : Contest.Top) → (pool h seed u).Nonempty →
      Fibers → Script → (Message → Answer) → Values → Seed → Prop)
    (hpt : ∀ u (_hu : evalWithAnswerFn h (makeTopM seed) = some u)
      (hp : (pool h seed u).Nonempty)
      (f : Fibers) (_ : f ∈ support (fiberDraw (pool h seed u) (topTarget u)))
      (p : Script) (_ : p ∈ support (strategies adv (rootPK h u)))
      (a : Message → Answer)
      (v : Values) (_ : v ∈ support (valueDraw (pool h seed u) (topTarget u)))
      (r : Seed),
      let P := det hp (topTarget u) (pure false)
      let y := erun P (startCounter ∘ a) v (T f p) q LIFETIME emptyCore
      won q (play h u a f v seed P p r) →
        detBadH covL y.1 ∨ denseFts y.1.sd ∨ B u hp f p a v r) :
    keyWin h adv seed q ≤
      ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
        if hp : (pool h seed u).Nonempty then
          average h u adv seed fun f p a v =>
            Replay.unitCost (detBadH covL
              (erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v (T f p) q LIFETIME emptyCore).1)
        else 0) +
      ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
        if hp : (pool h seed u).Nonempty then
          average h u adv seed fun f p a v =>
            Replay.unitCost (ZeroMerge.dense
              (erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v (T f p) q LIFETIME emptyCore).1.sd)
        else tooSmall h seed) +
      ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
        if hp : (pool h seed u).Nonempty then
          average h u adv seed fun f p a v =>
            expectedValue ($ᵗ Seed : ProbComp Seed) fun r => indP (B u hp f p a v r)
        else 0) := by
  cases hm : evalWithAnswerFn h (makeTopM seed) with
  | none => rw [no_top h adv seed q hm]; exact zero_le
  | some u =>
    rw [Option.elim_some, Option.elim_some, Option.elim_some]
    by_cases hp : (pool h seed u).Nonempty
    · rw [dif_pos hp, dif_pos hp, dif_pos hp]
      rw [keywin_eq h u adv seed q hm hp, ← average_add, ← average_add]
      unfold average
      refine ev_mono_support _ fun f hf =>
        ev_mono_support _ fun p hpg =>
        ev_mono_support _ fun a _ =>
        ev_mono_support _ fun v hv => ?_
      unfold rawWin
      rw [probEvent_map, ← ev_indP_eq_prob]
      dsimp only
      set P := det hp (topTarget u) (pure false)
      set y := erun P (startCounter ∘ a) v (T f p) q LIFETIME emptyCore
      have hconst : Replay.unitCost (detBadH covL y.1) + Replay.unitCost (ZeroMerge.dense y.1.sd) =
          expectedValue ($ᵗ Seed : ProbComp Seed) fun _ =>
            Replay.unitCost (detBadH covL y.1) + Replay.unitCost (ZeroMerge.dense y.1.sd) :=
        (Bgs4.Ext2899.R97.ev_const _ _).symm
      rw [hconst, ← expectedValue_add]
      refine ev_mono _ fun r => ?_
      have hd := hpt u hm hp f hf p hpg a v hv r
      refine (indP_mono hd).trans ((indP_or_le _ _).trans ?_)
      refine (add_le_add le_rfl (indP_or_le _ _)).trans ?_
      rw [← add_assoc, indP_eq_unitCost, indP_denseFts_eq_unitCost]
    · rw [dif_neg hp, dif_neg hp, dif_neg hp]
      have hts1 : tooSmall h seed = 1 := by
        rw [tooSmall, actual_pool h seed u hm, Finset.not_nonempty_iff_eq_empty.mp hp,
            Finset.card_empty, Replay.unitCost,
            if_pos (show 0 < GateC.Renewal.poolSize true by
              unfold GateC.Renewal.poolSize GateC.Renewal.lamW_den; decide)]
      rw [hts1, zero_add, add_zero]
      unfold keyWin
      exact ev_le_const _ fun _ => probEvent_le_one

theorem average_congr (h : Hash) (u : Contest.Top) (adv : Adversary sizes) (seed : Seed)
    {F G : Fibers → Script → (Message → Answer) → Values → ℝ≥0∞}
    (heq : ∀ f p a v, F f p a v = G f p a v) :
    average h u adv seed F = average h u adv seed G := by
  unfold average
  refine expectedValue_congr_of_support fun f _ => ?_
  refine expectedValue_congr_of_support fun p _ => ?_
  refine expectedValue_congr_of_support fun a _ => ?_
  exact expectedValue_congr_of_support fun v _ => heq f p a v

theorem elim_average_congr (adv : Adversary sizes) (h : Hash) (seed : Seed)
    (F G : (u : Contest.Top) → (pool h seed u).Nonempty →
      Fibers → Script → (Message → Answer) → Values → ℝ≥0∞)
    (heq : ∀ u hp f p a v, F u hp f p a v = G u hp f p a v) :
    ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
      if hp : (pool h seed u).Nonempty then average h u adv seed (F u hp) else 0) =
    ((evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
      if hp : (pool h seed u).Nonempty then average h u adv seed (G u hp) else 0) := by
  cases evalWithAnswerFn h (makeTopM seed) with
  | none => rw [Option.elim_none, Option.elim_none]
  | some u =>
    rw [Option.elim_some, Option.elim_some]
    by_cases hp : (pool h seed u).Nonempty
    · rw [dif_pos hp, dif_pos hp]
      exact average_congr h u adv seed (heq u hp)
    · rw [dif_neg hp, dif_neg hp]

end

end ShrincsGolfCandidate.Match.Tapered.Comparison
