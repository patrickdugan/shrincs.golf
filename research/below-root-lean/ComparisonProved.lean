import ComparisonProvedCore
import ComparisonProvedPt

/-!
# Unconditional Proof of `Replay.Comparison` (`ComparisonProved.lean`)

Final thin glue assembly combining:
- Finite domain covering `exists_full_script_domain` (`ComparisonDom`)
- Planted bijection `plantEquiv` / `extend_plantEquiv` (`ComparisonPlantSpec`)
- Lazy detached oracle `plantLazyOracle` & `plant_agreesAll` (`ComparisonPlantBridge`)
- Per-query martingale billing `lazy_bill_htab` & deterministic coupling `lazy_coupled` (`ComparisonLazy`)
- Verification binding `plant_verifyPath_binding` & `K_BIAS_sq_le_one_plus` (`ComparisonPlantBind`)
- Pointwise dichotomy, `pScript`, and `simCoins`/`simAdv` (`ComparisonProvedCore`)
- Detached density bound `ZeroMerge.dense_law` & `CodeWReplay.small_keys` (`ZeroDetached` / `CodeWReplay`)

Proves `theorem comparison_proved : ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Comparison`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure (covL)
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open ShrincsGolfCandidate.S2795.Red.Gen (ev_swap)
open ShrincsGolfCandidate.S2795.Cost (detBadH)
open ShrincsGolfCandidate.S2795.Eager (erun tinv_empty)
open Bgs4.Ext2899.R97 (Adv emptyCore)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 2048

attribute [local irreducible] treeShape leafList srchCap srchVal encode decode packHT packFts
  attemptM ftsSignM HT.verifyPath makeTopM

noncomputable section

/-! ### 1. Generic Expectation & Arithmetic Helpers -/

private theorem onKeys_eq_plant (D : Finset Query) (hFD : FullDom D) (F : Hash → Seed → ℝ≥0∞) :
    onKeys D F =
      expectedValue ($ᵗ Seed : ProbComp Seed) fun seed =>
        expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
          expectedValue (tableDraw D) fun g => F (plantH seed c (extend D ∅ g)) seed := by
  unfold onKeys draw
  rw [expectedValue_bind, uniform_key]
  refine expectedValue_congr_of_support fun seed _ => ?_
  have hconst : ∀ r : Seed,
      expectedValue ((fun g => (joinKey seed r, extend D ∅ g)) <$> tableDraw D)
        (fun e => F e.2 (skSeedOf e.1)) =
      expectedValue (tableDraw D) (fun g => F (extend D ∅ g) seed) := by
    intro r; simp only [expectedValue_map, left_key]
  simp_rw [hconst]
  rw [Bgs4.Ext2899.R97.ev_const]
  exact ev_tableDraw_plant seed D hFD (fun h => F h seed)

/-! ### 3. Planted Expectation Terms & Four Assembly Steps -/

private def EBad (adv : Adversary sizes) (D : Finset Query) (q : Nat) : ℝ≥0∞ :=
  expectedValue ($ᵗ Seed : ProbComp Seed) fun seed =>
    expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
      expectedValue (tableDraw D) fun g =>
        (evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed)).elim 0 fun u =>
          if hp : (pool (plantH seed c (extend D ∅ g)) seed u).Nonempty then
            average (plantH seed c (extend D ∅ g)) u adv seed fun f p a v =>
              Replay.unitCost (detBadH covL
                (erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v
                  (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] [])
                  q LIFETIME emptyCore).1)
          else 0

private def EOth (adv : Adversary sizes) (D : Finset Query) (q : Nat) : ℝ≥0∞ :=
  expectedValue ($ᵗ Seed : ProbComp Seed) fun seed =>
    expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
      expectedValue (tableDraw D) fun g =>
        (evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed)).elim 0 fun u =>
          if hp : (pool (plantH seed c (extend D ∅ g)) seed u).Nonempty then
            average (plantH seed c (extend D ∅ g)) u adv seed fun f p a v =>
              Replay.rate *
                ((erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v
                  (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] [])
                  q LIFETIME emptyCore).2 : ℝ≥0∞)
          else 0

private def EDense (adv : Adversary sizes) (D : Finset Query) (q : Nat) : ℝ≥0∞ :=
  expectedValue ($ᵗ Seed : ProbComp Seed) fun seed =>
    expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
      expectedValue (tableDraw D) fun g =>
        (evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed)).elim 0 fun u =>
          if hp : (pool (plantH seed c (extend D ∅ g)) seed u).Nonempty then
            average (plantH seed c (extend D ∅ g)) u adv seed fun f p a v =>
              Replay.unitCost (ZeroMerge.dense
                (erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v
                  (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] [])
                  q LIFETIME emptyCore).1.sd)
          else tooSmall (plantH seed c (extend D ∅ g)) seed

private def ELazy (adv : Adversary sizes) (D : Finset Query) (q : Nat) : ℝ≥0∞ :=
  expectedValue ($ᵗ Seed : ProbComp Seed) fun seed =>
    expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
      expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
        expectedValue (tableDraw D) fun g =>
          expectedValue (pScript adv (seed, r, toIdeal c)) fun lp =>
            indP (¬ denseFts (lazyRun plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) lp [] [] q LIFETIME).2.1 ∧
                  lazyBad plantIdealSpec plantLazyOracle (seed, r, toIdeal c) (extend D ∅ g) lp [] [] q LIFETIME)

private theorem step_E_exp_ge (adv : Adversary sizes) (D : Finset Query) (hFD : FullDom D) (q : Nat) :
    EBad adv D q + EOth adv D q ≤
      expectedValue (draw D >>= fun e => (fun r => (e, r)) <$> simCoins adv D e)
        (fun er => keyExpense (params er.1 (pure false)) (simAdv er) q) := by
  have hE_eq :
      expectedValue (draw D >>= fun e => (fun r => (e, r)) <$> simCoins adv D e)
        (fun er => keyExpense (params er.1 (pure false)) (simAdv er) q) =
      expectedValue ($ᵗ Seed : ProbComp Seed) fun seed =>
        expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
          expectedValue (tableDraw D) fun g =>
            (evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed)).elim
              (keyExpense (fixedParams (plantH seed c (extend D ∅ g)) seed) .done q) fun u =>
              expectedValue (fiberDraw (pool (plantH seed c (extend D ∅ g)) seed u) (topTarget u)) fun f =>
                expectedValue (strategies adv (rootPK (plantH seed c (extend D ∅ g)) u)) fun p =>
                  keyExpense (fixedParams (plantH seed c (extend D ∅ g)) seed)
                    (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] []) q := by
    unfold draw
    rw [expectedValue_bind, expectedValue_bind, uniform_key]
    refine expectedValue_congr_of_support fun seed _ => ?_
    have h_indep_r : ∀ r : Seed,
        expectedValue ((fun g => (joinKey seed r, extend D ∅ g)) <$> tableDraw D) (fun e =>
          expectedValue ((fun y => (e, y)) <$> simCoins adv D e)
            (fun er => keyExpense (params er.1 (pure false)) (simAdv er) q)) =
        expectedValue (tableDraw D) fun h0 =>
          expectedValue ($ᵗ HTab : ProbComp HTab) fun c0 =>
            let h := extend D ∅ h0
            let cg := (plantEquiv seed D).symm (c0, h0)
            (evalWithAnswerFn h (makeTopM seed)).elim
              (keyExpense (fixedParams h seed) .done q) fun u =>
              expectedValue (fiberDraw (pool h seed u) (topTarget u)) fun f =>
                expectedValue (strategies adv (rootPK h u)) fun p =>
                  keyExpense (fixedParams h seed)
                    (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal cg.1) (extend D ∅ cg.2) f p [] []) q := by
      intro r
      rw [expectedValue_map]
      refine expectedValue_congr_of_support fun h0 _ => ?_
      rw [expectedValue_map]
      unfold simCoins
      simp only [left_key, fixed_eq, expectedValue_bind]
      refine expectedValue_congr_of_support fun c0 _ => ?_
      have hres : (fun x : {q // q ∈ D} => extend D ∅ h0 x.1) = h0 := by
        funext ⟨x, hx⟩; simp [S2795.Budgets.extend, hx]
      rw [hres]
      cases evalWithAnswerFn (extend D ∅ h0) (makeTopM seed) with
      | none => dsimp only [Option.elim_none]; rw [expectedValue_pure]; rfl
      | some u => simp only [Option.elim_some, expectedValue_bind, expectedValue_pure, simAdv]
    simp_rw [h_indep_r]
    rw [Bgs4.Ext2899.R97.ev_const]
    have hev := ev_plantEquiv seed D fun c g =>
      let h := extend D ∅ (plantEquiv seed D (c, g)).2
      (evalWithAnswerFn h (makeTopM seed)).elim
        (keyExpense (fixedParams h seed) .done q) fun u =>
        expectedValue (fiberDraw (pool h seed u) (topTarget u)) fun f =>
          expectedValue (strategies adv (rootPK h u)) fun p =>
            keyExpense (fixedParams h seed)
              (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] []) q
    refine (expectedValue_congr_of_support fun h0 _ =>
      expectedValue_congr_of_support fun c0 _ => ?_).trans (hev.trans ?_)
    · dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply]
    · refine expectedValue_congr_of_support fun c _ =>
        expectedValue_congr_of_support fun g _ => ?_
      dsimp only; rw [extend_plantEquiv seed D hFD c g]
  rw [hE_eq]
  simp only [EBad, EOth, ← expectedValue_add]
  refine ev_mono _ fun seed => ev_mono _ fun c => ev_mono _ fun g =>
    step_E_exp_pt adv (plantH seed c (extend D ∅ g)) seed
      (fun f p => lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] []) q

private theorem step_win_le (adv : Adversary sizes) (D : Finset Query) (hfull : Full D) (q : Nat) :
    Pr[won q | draw D >>= costedOnce adv] ≤ EBad adv D q + EDense adv D q + ELazy adv D q := by
  have hFD : FullDom D := hfull
  rw [← probEvent_evalSPMF (p := won q) (mx := draw D >>= costedOnce adv),
      projection_eq adv D hfull, probEvent_evalSPMF, projected_keys,
      onKeys_eq_plant D hFD (fun h seed => keyWin h adv seed q)]
  have hE_lazy_eq : ELazy adv D q =
      expectedValue ($ᵗ Seed : ProbComp Seed) fun seed =>
        expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
          expectedValue (tableDraw D) fun g =>
            (evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed)).elim 0 fun u =>
              if hp : (pool (plantH seed c (extend D ∅ g)) seed u).Nonempty then
                average (plantH seed c (extend D ∅ g)) u adv seed fun f p a v =>
                  expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
                    indP (¬ denseFts (lazyRun plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g)
                            (toLScript a v (det hp (topTarget u) (pure false)) f p) [] [] q LIFETIME).2.1 ∧
                          lazyBad plantIdealSpec plantLazyOracle (seed, r, toIdeal c) (extend D ∅ g)
                            (toLScript a v (det hp (topTarget u) (pure false)) f p) [] [] q LIFETIME)
              else 0 := by
    unfold ELazy
    refine expectedValue_congr_of_support fun seed _ => ?_
    rw [ev_swap]
    refine expectedValue_congr_of_support fun c _ => ?_
    rw [ev_swap]
    refine expectedValue_congr_of_support fun g _ => ?_
    have hr_eq : ∀ r : Seed,
        expectedValue (pScript adv (seed, r, toIdeal c)) (fun lp =>
          indP (¬ denseFts (lazyRun plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) lp [] [] q LIFETIME).2.1 ∧
                lazyBad plantIdealSpec plantLazyOracle (seed, r, toIdeal c) (extend D ∅ g) lp [] [] q LIFETIME)) =
        (evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed)).elim 0 fun u =>
          if hp : (pool (plantH seed c (extend D ∅ g)) seed u).Nonempty then
            average (plantH seed c (extend D ∅ g)) u adv seed fun f p a v =>
              indP (¬ denseFts (lazyRun plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g)
                      (toLScript a v (det hp (topTarget u) (pure false)) f p) [] [] q LIFETIME).2.1 ∧
                    lazyBad plantIdealSpec plantLazyOracle (seed, r, toIdeal c) (extend D ∅ g)
                      (toLScript a v (det hp (topTarget u) (pure false)) f p) [] [] q LIFETIME)
          else 0 := fun r =>
      pScript_toIdeal_eq adv _ (by rw [lazyBad, and_false, indP_false])
    refine (expectedValue_congr_of_support fun r _ => hr_eq r).trans ?_
    cases evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed) with
    | none =>
      rw [Option.elim_none]
      exact (expectedValue_congr_of_support fun _ _ => Option.elim_none _ _).trans
        (Bgs4.Ext2899.R97.ev_const _ _)
    | some u =>
      rw [Option.elim_some]
      by_cases hp : (pool (plantH seed c (extend D ∅ g)) seed u).Nonempty
      · rw [dif_pos hp]
        refine (expectedValue_congr_of_support fun r _ => by rw [Option.elim_some, dif_pos hp]).trans ?_
        exact ev_swap_average _ _ _ _ _ _
      · rw [dif_neg hp]
        exact (expectedValue_congr_of_support fun r _ => by rw [Option.elim_some, dif_neg hp]).trans
          (Bgs4.Ext2899.R97.ev_const _ _)
  rw [hE_lazy_eq]
  simp only [EBad, EDense, ← expectedValue_add]
  refine ev_mono _ fun seed => ev_mono _ fun c => ev_mono _ fun g => ?_
  exact step_win_pt adv (plantH seed c (extend D ∅ g)) seed q
    (fun f p => lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] [])
    (fun u hp f p a v r =>
      ¬ denseFts (lazyRun plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g)
          (toLScript a v (det hp (topTarget u) (pure false)) f p) [] [] q LIFETIME).2.1 ∧
        lazyBad plantIdealSpec plantLazyOracle (seed, r, toIdeal c) (extend D ∅ g)
          (toLScript a v (det hp (topTarget u) (pure false)) f p) [] [] q LIFETIME)
    (fun _ hu hp _ hf _ hpg a _ hv r => pointwise_win_dichotomy_fts (r := r) hu hp hf hpg a hv)

private theorem step_dense_le (adv : Adversary sizes) (D : Finset Query)
    (hcov : Covers adv D) (hFD : FullDom D) (q : Nat) (hhi : q ≤ 2 ^ 127) :
    EDense adv D q ≤ ZeroMerge.tapeBill + ENNReal.ofReal (1 / (2 : ℝ) ^ 160) := by
  have hpt : EDense adv D q ≤ ZeroMerge.tapeBill + onKeys D tooSmall := by
    have htb : ZeroMerge.tapeBill =
        expectedValue ($ᵗ Seed : ProbComp Seed) fun _ =>
          expectedValue ($ᵗ HTab : ProbComp HTab) fun _ =>
            expectedValue (tableDraw D) fun _ => ZeroMerge.tapeBill := by
      simp only [Bgs4.Ext2899.R97.ev_const]
    rw [htb, onKeys_eq_plant D hFD tooSmall]
    simp only [EDense, ← expectedValue_add]
    refine ev_mono _ fun seed => ev_mono _ fun c => ev_mono _ fun g =>
      step_dense_pt adv (plantH seed c (extend D ∅ g)) seed
        (fun f p => lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] []) q hhi
  exact hpt.trans (add_le_add le_rfl (small_keys adv D hcov))

private theorem step_lazy_le (adv : Adversary sizes) (D : Finset Query)
    (hdomS : ∀ pk s, s ∈ support (strategies adv pk) → ScriptInDom D s) (q : Nat) :
    ELazy adv D q ≤ K_BIAS * K_BIAS * EOth adv D q := by
  have hbill := lazy_bill_htab plantIdealSpec plantLazyOracle D (pScript adv)
    (pScript_seenEq adv) (pScript_inDom adv hdomS) q LIFETIME
  refine hbill.trans ?_
  rw [mul_assoc, cmpRate_eq_rate]
  refine mul_le_mul' le_rfl ?_
  have hR_eq :
      expectedValue ($ᵗ Seed : ProbComp Seed) (fun seed =>
        expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
          expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
            expectedValue (tableDraw D) fun g =>
              expectedValue (pScript adv (seed, r, toIdeal c)) fun lp =>
                ((lazyRun plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) lp [] [] q LIFETIME).2.2.1 : ℝ≥0∞)) =
      expectedValue ($ᵗ Seed : ProbComp Seed) (fun seed =>
        expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
          expectedValue (tableDraw D) fun g =>
            (evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed)).elim 0 fun u =>
              if hp : (pool (plantH seed c (extend D ∅ g)) seed u).Nonempty then
                average (plantH seed c (extend D ∅ g)) u adv seed fun f p a v =>
                  ((erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v
                    (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] [])
                    q LIFETIME emptyCore).2 : ℝ≥0∞)
              else 0) := by
    refine expectedValue_congr_of_support fun seed _ => ?_
    have h_indep : ∀ r : Seed,
        expectedValue ($ᵗ HTab : ProbComp HTab) (fun c =>
          expectedValue (tableDraw D) fun g =>
            expectedValue (pScript adv (seed, r, toIdeal c)) fun lp =>
              ((lazyRun plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) lp [] [] q LIFETIME).2.2.1 : ℝ≥0∞)) =
        expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
          expectedValue (tableDraw D) fun g =>
            (evalWithAnswerFn (plantH seed c (extend D ∅ g)) (makeTopM seed)).elim 0 fun u =>
              if hp : (pool (plantH seed c (extend D ∅ g)) seed u).Nonempty then
                average (plantH seed c (extend D ∅ g)) u adv seed fun f p a v =>
                  ((erun (det hp (topTarget u) (pure false)) (startCounter ∘ a) v
                    (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] [])
                    q LIFETIME emptyCore).2 : ℝ≥0∞)
              else 0 := by
      intro r
      refine expectedValue_congr_of_support fun c _ =>
        expectedValue_congr_of_support fun g _ => ?_
      rw [pScript_toIdeal_eq adv _ (by rw [lazyRun]; exact Nat.cast_zero)]
      refine elim_average_congr adv (plantH seed c (extend D ∅ g)) seed _ _ fun u hp f p a v => ?_
      have hsim := lazyTranslate_sim plantIdealSpec plantLazyOracle a v
        (det hp (topTarget u) (pure false)) (toIdeal c)
        (extend D ∅ g) f p q LIFETIME [] [] emptyCore
        (tinv_empty _ (startCounter ∘ a) v) (fun _ hd => by cases hd)
      exact congrArg (Nat.cast : Nat → ℝ≥0∞) hsim.1.symm
    simp_rw [h_indep]
    exact Bgs4.Ext2899.R97.ev_const _ _
  rw [hR_eq]
  unfold EOth
  rw [ev_const_mul]; refine ev_mono _ fun seed => ?_
  rw [ev_const_mul]; refine ev_mono _ fun c => ?_
  rw [ev_const_mul]; refine ev_mono _ fun g => ?_
  exact step_mul_elim_pt adv (plantH seed c (extend D ∅ g)) seed Replay.rate _

/-! ### 4. Main Unconditional Theorem -/

theorem comparison_proved :
    ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Comparison := by
  classical
  intro adv q hlo hhi
  obtain ⟨D, hcov, hfull, hdomS⟩ := exists_full_script_domain adv
  have hFD : FullDom D := hfull
  refine ⟨D, hcov, SimR D, simCoins adv D, fun _ => pure false, simAdv, ?_⟩
  let E_exp : ℝ≥0∞ :=
    expectedValue (draw D >>= fun e => (fun r => (e, r)) <$> simCoins adv D e)
      (fun er => keyExpense (params er.1 (pure false)) (simAdv er) q)
  have hE_le : EBad adv D q + EOth adv D q ≤ E_exp := step_E_exp_ge adv D hFD q
  have hWin_le : Pr[won q | draw D >>= costedOnce adv] ≤ EBad adv D q + EDense adv D q + ELazy adv D q :=
    step_win_le adv D hfull q
  have hDense_le : EDense adv D q ≤ ZeroMerge.tapeBill + ENNReal.ofReal (1 / (2 : ℝ) ^ 160) :=
    step_dense_le adv D hcov hFD q hhi
  have hLazy_le : ELazy adv D q ≤ K_BIAS * K_BIAS * EOth adv D q :=
    step_lazy_le adv D hdomS q
  calc Pr[won q | draw D >>= costedOnce adv]
      ≤ EBad adv D q + EDense adv D q + ELazy adv D q := hWin_le
    _ = (EBad adv D q + ELazy adv D q) + EDense adv D q := by ac_rfl
    _ ≤ (K_BIAS * K_BIAS * EBad adv D q + K_BIAS * K_BIAS * EOth adv D q) +
          ENNReal.ofReal ((q : ℝ) / (20000 * 2 ^ 127)) := by
        refine add_le_add (add_le_add ?_ hLazy_le) (hDense_le.trans (tapeBill_plus_small_le q hlo))
        calc EBad adv D q = 1 * EBad adv D q := (one_mul _).symm
          _ ≤ K_BIAS * K_BIAS * EBad adv D q := mul_le_mul' K_BIAS_ge_one le_rfl
    _ = K_BIAS * K_BIAS * (EBad adv D q + EOth adv D q) + ENNReal.ofReal ((q : ℝ) / (20000 * 2 ^ 127)) := by
        rw [← mul_add]
    _ ≤ ENNReal.ofReal (1 + 1 / (2 : ℝ) ^ 80) * E_exp +
          ENNReal.ofReal (1 + 1 / (2 : ℝ) ^ 80) * ENNReal.ofReal ((q : ℝ) / (20000 * 2 ^ 127)) := by
        refine add_le_add (mul_le_mul' K_BIAS_sq_le_one_plus hE_le) ?_
        calc ENNReal.ofReal ((q : ℝ) / (20000 * 2 ^ 127))
            = 1 * ENNReal.ofReal ((q : ℝ) / (20000 * 2 ^ 127)) := (one_mul _).symm
          _ ≤ ENNReal.ofReal (1 + 1 / (2 : ℝ) ^ 80) * ENNReal.ofReal ((q : ℝ) / (20000 * 2 ^ 127)) :=
              mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) le_rfl
    _ = Replay.residual q E_exp := by unfold Replay.residual; rw [← mul_add]

end

#print axioms comparison_proved

end ShrincsGolfCandidate.Match.Tapered.Comparison
