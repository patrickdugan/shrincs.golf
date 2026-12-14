import ShrincsGolfCandidate.Match.PkRootWeight
import ShrincsGolfCandidate.Match.J3Bill
import ShrincsGolfCandidate.Match.J4Guess
import ShrincsGolfCandidate.Match.J8LemmaS
import ShrincsGolfCandidate.Match.J8Guess
import ShrincsGolfCandidate.Match.J4RunY

section
/-! The three root domains on the detached player's concrete check list. -/
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Scheme S2769.Red S2769.SaltCore
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none)
open J3 (checkFlag)
open J4 (baseGuess)
open scoped ENNReal
open Classical

theorem pk_record_checks (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none) (y : BitVec 256) :
    (st.record (wordsOf w.sr raw) q y).checks =
      (st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks := by
  unfold DetSt.record
  rw [hmsg]
  dsimp only
  rw [if_neg (memo_none hmemo)]

/-- Projecting away checks from other domains leaves the full root history intact. -/
theorem chainStateOf_filter (keep : Check → Bool)
    (hk : ∀ ch k, rootStage ch.2.2.1 = some k → keep ch = true) (xs : List Check) :
    chainStateOf (xs.filter keep) = chainStateOf xs := by
  induction xs with
  | nil => rfl
  | cons ch xs ih =>
    cases hs : rootStage ch.2.2.1 with
    | none => cases he : keep ch <;> simp [he, chainStateOf, hs, ih]
    | some k => simp [hk ch k hs, chainStateOf, hs, ih]

theorem rootWeight_step_record (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (rootWeight w st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (RootHit w) st q y then 0
        else rootWeight w (st.record (wordsOf w.sr raw) q y).checks) := by
  rw [(rootStage_price w raw hs).1]
  have H := PkChain.pkWeight_step (rootSpec w) hh hc (chainStateOf st.checks)
    k (root_fresh hs (memo_none hmemo)) PkChain.zero_le_gCap sv hsv
  simpa only [pk_record_checks w raw st q hmsg hmemo, checkFlag, RootHit, rootWeight,
    chainStateOf, hs, PkChain.pkFlag, decide_eq_true_eq] using H

/-- All other factors may be carried unchanged through a root query. -/
theorem rootProduct_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    {g : ℝ≥0∞} (hg : g ≤ baseGuess w q)
    (W : List Check → ℝ≥0∞) (B : List Check → Prop)
    (hw : ∀ xs, W xs ≤ 1) (hz : ∀ xs, B xs → W xs = 0)
    (he : ∀ y, let xs := (st.record (wordsOf w.sr raw) q y).checks
               B xs = B st.checks ∧ W xs = W st.checks)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * ((W st.checks * rootWeight w st.checks) * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        let xs := (st.record (wordsOf w.sr raw) q y).checks
        if checkFlag w raw (fun cs => B cs ∨ RootHit w cs) st q y then 0
        else W xs * rootWeight w xs) := by
  have H := PkChain.prodWeight_step_pk W B hw hz (rootSpec w) hh hc st.checks
    (chainStateOf st.checks) k (root_fresh hs (memo_none hmemo))
    (hg.trans ((rootStage_price w raw hs).1.le.trans PkChain.zero_le_gCap)) sv hsv
  simp only [pk_record_checks w raw st q hmsg hmemo] at he
  simpa only [pk_record_checks w raw st q hmsg hmemo, checkFlag, RootHit, rootWeight,
    chainStateOf, hs, fun y => (he y).1, fun y => (he y).2, decide_eq_true_eq] using H

/-- The root branch of the J8 combined step needs no doubled-leaf step premise. -/
theorem repPkWeight_step_root (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (repPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outOrRepOrPkChecks w raw) st q y then 0
        else repPkWeight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
  refine rootProduct_step w raw hh hc st q hmsg hmemo hs le_rfl (repWeight w raw)
    (outOrRepChecks w raw) (repWeight_le_one w raw)
    (fun xs hx => by rw [repWeight, if_pos hx]) ?_ sv hsv
  intro y
  rw [pk_record_checks w raw st q hmsg hmemo]
  exact rootStage_stable w raw _ _ _ hs y

/-- Lift the non-root transition to the recorded product. The non-root proof
only needs to handle calls outside the three root domains. -/
theorem repPkWeight_step_record (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none)
    (other : rootStage q = none → ∀ sv ≤ 1,
      baseGuess w q + sv * (repWeight w raw st.checks * (1 - h)) ≤
        PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
          if checkFlag w raw (outOrRepChecks w raw) st q y then 0
          else repWeight w raw (st.record (wordsOf w.sr raw) q y).checks))
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (repPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outOrRepOrPkChecks w raw) st q y then 0
        else repPkWeight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
  cases hs : rootStage q with
  | some _ => exact repPkWeight_step_root w raw hh hc st q hmsg hmemo hs sv hsv
  | none =>
    have ho := other hs
    simp only [pk_record_checks w raw st q hmsg hmemo] at ho ⊢
    exact repPkWeight_step_cons w raw st.checks st.sd (st.sw (wordsOf w.sr raw)) q
      (memo_none hmemo) hh hc (J4.baseGuess_le_nS w q) ho sv hsv

end ShrincsGolfCandidate.J8

end

/-!
# Task J8: Multiplicative doubled-leaf state weight (`J8RepWeight.lean`)

Uses the doubled-leaf factor `repWeight w raw checks`:
- `0` once `outOrRepChecks w raw checks` (`outputChecks ∨ RepHit`) has occurred,
- `(1 - α)^u * (1 - β)^k` otherwise, where:
  - `u = (unextAll w checks).card` counts unextended doubled-leaf first-call answers,
  - `k = (hitMidAll w checks).card` counts hitting cached doubled-leaf second calls,
  - `α = PkE.nM` and `β = 1 / 2^60`.

Multiplies by the three-stage root factor and proves `repWeight_step` for every fresh table query `q` (covering doubled-leaf first calls,
pending and non-pending doubled-leaf second calls, and all non-doubled queries) with linear
floor `PkE.nS = 1 / 2^128` and any survival hazard `h` satisfying `cE ≤ PkE.nS + h`.
Lifts this through `playerY_goodW` into `lazy_J_le_rep`, putting `RepHit` completely inside
the per-query survival hazard `1 - (1 - h)^Q`.
-/

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open Bgs4.Security.WaveD.Kernel (fr fr_le_fr)
open PkJ (FibTab FSpec record_hMsg signDone_checks)
open S2795.Security.Proj (Tape)
open SpikeJ (play J pr_split pr_eq_ev)
open SpikeJ.Real (memo memo_none)
open J3 (AdvY lazyTree callStep playerY checkFlag CState)
open J4 (baseGuess baseGuess_le_nS outBound output_le_outBound baseGuess_add_outBound_le_cE
  pricedPlayer nS_ne_top cE_ne_top fr256_le_nS)
open scoped ENNReal

section Finsets

open Classical

/-! ### Probability helpers -/

theorem probEvent_uniform_mem_finset (S : Finset (BitVec 256)) :
    Pr[fun y : BitVec 256 => y ∈ S | ($ᵗ BitVec 256)] = (S.card : ℝ≥0∞) / 2 ^ 256 := by
  have h : (Finset.univ.filter (fun y : BitVec 256 => y ∈ S)) = S := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [probEvent_uniformSample, PkE.card256_cast, h]

theorem pr_split_prop {β : Type} (mx : ProbComp β) (P : β → Prop) :
    (expectedValue mx fun b => if P b then (0 : ℝ≥0∞) else 1) + Pr[P | mx] = 1 := by
  rw [← expectedValue_ite_one, ← expectedValue_add]
  have h1 : (fun b => (if P b then (0 : ℝ≥0∞) else 1) + if P b then 1 else 0) = fun _ => (1 : ℝ≥0∞) := by
    funext b; by_cases h : P b <;> simp [h]
  rw [h1, ev_const]

theorem mass_midSite (m : MidN) (g : Node) :
    Pr[fun z : BitVec 256 => siteRed m.site z = g | ($ᵗ BitVec 256)] ≤ 2 * alphaRep := by
  have h := PkE.mass_site m.site g
  obtain ⟨⟨l, hd⟩, tree, lf⟩ := m
  simp only [MidN.site, PkE.siteMass, if_pos hd] at h
  exact h.trans nL_le_two_alpha

theorem pow_le_pow_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) {a b : ℕ} (h : a ≤ b) :
    x ^ b ≤ x ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right' (pow_le_one₀ (by simp) hx)

/-! ### Case-by-case per-step transitions -/

private theorem record_checks_cons (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) (y : BitVec 256)
    (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none) :
    (st.record (wordsOf w.sr raw) q y).checks =
      (st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks := by
  unfold DetSt.record
  rw [hmsg]
  dsimp only
  rw [if_neg (memo_none hmemo)]

/-- Kind 1: fresh first call at a doubled leaf `m`. -/
private theorem repWeight_step_first (w : Plant) (raw : CtrTab) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query) (s : Site) (xs : List Node) (m : MidN)
    (hf : frame q = some (s, xs)) (hmid : MidN.ofSite s = some m)
    (hnot : ¬ outOrRepChecks w raw st.checks) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (repWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outOrRepChecks w raw) st q y then 0
        else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks)) := by
  obtain rfl := MidN.site_of hmid
  have hbg : baseGuess w q = PkE.nC * PkE.nC := by
    unfold baseGuess; rw [hf]; obtain ⟨⟨l, hd⟩, tree, lf⟩ := m; rfl
  have hl : leafFrame q = none := PkACD.leafFrame_of_frame (by rw [hf]; rfl)
  have hrepW : repWeight w raw st.checks = rawWeight w st.checks := by
    unfold repWeight; rw [if_neg hnot]
  rw [hbg, hrepW]
  by_cases hbig : 2 ^ 69 ≤ (hitMidAll w st.checks).card
  · -- High `hitMid`: `rawWeight ≤ (1 - β)^(2^69) ≤ 1 / 2^512`, paid directly inside `nS`.
    have hMsmall : rawWeight w st.checks ≤ fr 1 (2 ^ 512) := by
      unfold rawWeight
      calc (1 - alphaRep) ^ (unextAll w st.checks).card * (1 - betaRep) ^ (hitMidAll w st.checks).card
          ≤ 1 * (1 - betaRep) ^ (hitMidAll w st.checks).card :=
            mul_le_mul' (pow_le_one₀ (by simp) tsub_le_self) le_rfl
        _ = (1 - betaRep) ^ (hitMidAll w st.checks).card := one_mul _
        _ ≤ (1 - betaRep) ^ (2 ^ 69) := pow_le_pow_of_le_one tsub_le_self hbig
        _ ≤ fr 1 (2 ^ 512) := one_sub_beta_pow_le
    exact step_tiny_weight hsv ((add_le_add le_rfl hMsmall).trans nC_sq_add_tiny_le_nS)
  · -- Low `hitMid`: `< 2^69`, so collision chance with `w.mid m` or `hitMid` is `≤ 1 / 2^187`.
    have hlt : (hitMidAll w st.checks).card < 2 ^ 69 := Nat.lt_of_not_ge hbig
    let Bad1 : Finset (BitVec 256) := insert (w.mid m) ((hitMidAll w st.checks).image Prod.snd)
    have hBadCard : Bad1.card ≤ 2 ^ 69 := by
      have h1 : Bad1.card ≤ ((hitMidAll w st.checks).image Prod.snd).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : ((hitMidAll w st.checks).image Prod.snd).card ≤ (hitMidAll w st.checks).card :=
        Finset.card_image_le
      omega
    have hBadProb : Pr[fun y : BitVec 256 => y ∈ Bad1 | ($ᵗ BitVec 256)] ≤ fr 1 (2 ^ 187) := by
      rw [probEvent_uniform_mem_finset]
      have hle : (Bad1.card : ℝ≥0∞) / 2 ^ 256 ≤ fr (2 ^ 69) (2 ^ 256) := by
        unfold fr
        have hden : ((2 ^ 256 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
        rw [hden]
        refine ENNReal.div_le_div_right ?_ _
        exact_mod_cast hBadCard
      exact hle.trans (fr_le_fr (by norm_num) (by norm_num) (by norm_num))
    have hOutFalse : ∀ y, ¬ J3.Output w raw q y := by
      intro y ho
      unfold J3.Output at ho
      rw [hf] at ho
      dsimp only at ho
      have hdbl := m.dbl_site
      rw [hdbl] at ho
      exact absurd ho.1 (by decide)
    have hStepFirst : ∀ y, repFirstStep (st.sd, st.sw (wordsOf w.sr raw), q, y) = some (m, y) := by
      intro y; simp [repFirstStep, hf, hmid]
    have hNotBad : ∀ y, y ∉ Bad1 →
        checkFlag w raw (outOrRepChecks w raw) st q y = false ∧
        (1 - alphaRep) * rawWeight w st.checks ≤
          repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks) := by
      intro y hy
      have hne_mid : y ≠ w.mid m := fun e => hy (by rw [e]; exact Finset.mem_insert_self _ _)
      have hne_hit : (m, y) ∉ hitMidAll w st.checks := fun hm =>
        hy (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(m, y), hm, rfl⟩))
      let chNew : Check := (st.sd, st.sw (wordsOf w.sr raw), q, y)
      have hNotHit : ¬ outOrRepChecks w raw (chNew :: st.checks) := by
        rintro (⟨ch, hc, ho⟩ | ⟨m', ch, hc, h1, h2⟩)
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact hOutFalse y ho
          · exact hnot (.inl ⟨ch, hc, ho⟩)
        · rcases List.mem_cons.1 hc with rfl | hc
          · rw [hStepFirst y] at h1
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h1)
            rcases h2 with heq | ⟨ch', hc', hl', hred⟩
            · exact hne_mid heq
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · dsimp only [chNew] at hl'; rw [hl] at hl'; cases hl'
              · exact hne_hit (mem_hitMidAll.2 ⟨ch', hc', hl', hne_mid, hred⟩)
          · rcases h2 with heq | ⟨ch', hc', hl', hred⟩
            · exact hnot (.inr ⟨m', ch, hc, h1, .inl heq⟩)
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · dsimp only [chNew] at hl'; rw [hl] at hl'; cases hl'
              · exact hnot (.inr ⟨m', ch, hc, h1, .inr ⟨ch', hc', hl', hred⟩⟩)
      have hflag : checkFlag w raw (outOrRepChecks w raw) st q y = false := by
        unfold checkFlag
        exact decide_eq_false fun h => hNotHit h.2
      refine ⟨hflag, ?_⟩
      unfold repWeight
      rw [if_neg hNotHit]
      -- `hitMidAll` is unchanged because `leafFrame q = none`.
      have hHitEq : hitMidAll w (chNew :: st.checks) = hitMidAll w st.checks := by
        unfold hitMidAll
        simp only [List.filterMap_cons, chNew, hl]
      have hMidEq : midDomAll (chNew :: st.checks) = midDomAll st.checks := by
        unfold midDomAll
        simp only [List.filterMap_cons, chNew, hl]
      have hUnextSub : unextAll w (chNew :: st.checks) ⊆ insert (m, y) (unextAll w st.checks) := by
        intro p hp
        rw [mem_unextAll] at hp
        rw [Finset.mem_insert, mem_unextAll]
        obtain ⟨ch, hc, h1⟩ := mem_firstSetAll.1 hp.1
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [hStepFirst y] at h1; exact .inl (Option.some.inj h1).symm
        · exact .inr ⟨mem_firstSetAll.2 ⟨ch, hc, h1⟩, hp.2.1, hMidEq ▸ hp.2.2⟩
      have hCardLe : (unextAll w (chNew :: st.checks)).card ≤ (unextAll w st.checks).card + 1 :=
        (Finset.card_le_card hUnextSub).trans (Finset.card_insert_le _ _)
      unfold rawWeight
      rw [hHitEq, ← mul_assoc, ← pow_succ']
      exact mul_le_mul' (pow_le_pow_of_le_one tsub_le_self hCardLe) le_rfl
    set E := expectedValue ($ᵗ BitVec 256) (fun y =>
      if checkFlag w raw (outOrRepChecks w raw) st q y then 0
      else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks))
    have hE_ge : (expectedValue ($ᵗ BitVec 256) fun y => if y ∈ Bad1 then (0 : ℝ≥0∞) else 1) *
        ((1 - alphaRep) * rawWeight w st.checks) ≤ E := by
      rw [← expectedValue_mul_const]
      refine expectedValue_mono _ fun y => ?_
      by_cases hy : y ∈ Bad1
      · simp [hy]
      · obtain ⟨hfl, hwt⟩ := hNotBad y hy
        simp [hy, hfl, hwt]
    have hSplitBad : (expectedValue ($ᵗ BitVec 256) fun y => if y ∈ Bad1 then (0 : ℝ≥0∞) else 1) +
        Pr[fun y : BitVec 256 => y ∈ Bad1 | ($ᵗ BitVec 256)] = 1 := by
      simpa [decide_eq_true_eq] using pr_split ($ᵗ BitVec 256) (fun y : BitVec 256 => decide (y ∈ Bad1))
    set qBad := expectedValue ($ᵗ BitVec 256) fun y => if y ∈ Bad1 then (0 : ℝ≥0∞) else 1
    have hqBad_le : qBad ≤ 1 := by
      calc qBad ≤ qBad + Pr[fun y : BitVec 256 => y ∈ Bad1 | ($ᵗ BitVec 256)] := le_self_add
        _ = 1 := hSplitBad
    have h1_le : 1 ≤ qBad * (1 - alphaRep) + (alphaRep + fr 1 (2 ^ 187)) := by
      calc (1 : ℝ≥0∞)
          = qBad + Pr[fun y : BitVec 256 => y ∈ Bad1 | ($ᵗ BitVec 256)] := hSplitBad.symm
        _ ≤ qBad + fr 1 (2 ^ 187) := add_le_add le_rfl hBadProb
        _ = qBad * (1 - alphaRep) + qBad * alphaRep + fr 1 (2 ^ 187) := by
            rw [← mul_add, tsub_add_cancel_of_le alphaRep_le_one, mul_one]
        _ ≤ qBad * (1 - alphaRep) + 1 * alphaRep + fr 1 (2 ^ 187) :=
            add_le_add (add_le_add le_rfl (mul_le_mul' hqBad_le le_rfl)) le_rfl
        _ = qBad * (1 - alphaRep) + (alphaRep + fr 1 (2 ^ 187)) := by rw [one_mul, add_assoc]
    have hM_le : rawWeight w st.checks ≤ E + (alphaRep + fr 1 (2 ^ 187)) * rawWeight w st.checks := by
      calc rawWeight w st.checks
          = 1 * rawWeight w st.checks := (one_mul _).symm
        _ ≤ (qBad * (1 - alphaRep) + (alphaRep + fr 1 (2 ^ 187))) * rawWeight w st.checks :=
            mul_le_mul' h1_le le_rfl
        _ = qBad * ((1 - alphaRep) * rawWeight w st.checks) +
              (alphaRep + fr 1 (2 ^ 187)) * rawWeight w st.checks := by rw [add_mul, mul_assoc]
        _ ≤ E + (alphaRep + fr 1 (2 ^ 187)) * rawWeight w st.checks := add_le_add hE_ge le_rfl
    exact step_scaled (rawWeight_le_one w st.checks) hsv hh
      (J4.nC_sq_le_nS) (nC_sq_add_alpha_add_acc_le_cE.trans hc) hM_le

/-- Kind 2: fresh second call `leafFrame q = some (m, x)` at a doubled leaf. -/
private theorem repWeight_step_second (w : Plant) (raw : CtrTab) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query) (m : MidN) (x : BitVec 256)
    (hl : leafFrame q = some (m, x)) (hmemo : memo st q = none)
    (hnot : ¬ outOrRepChecks w raw st.checks) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (repWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun z =>
        if checkFlag w raw (outOrRepChecks w raw) st q z then 0
        else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks)) := by
  obtain ⟨hf, hnf, hrf, hwf, hpf, hpmf⟩ := PkACD.leafFrame_apart hl
  have hbg : baseGuess w q = fr 1 (2 ^ 256) := by
    unfold baseGuess; rw [hf, hnf, hrf, hpf, hpmf, hwf, hl]
  have hOutFalse : ∀ z, ¬ J3.Output w raw q z := by
    intro z ho; unfold J3.Output at ho; rw [hf, hnf, hrf, hpf, hpmf, hwf] at ho; exact ho
  have hStepFirstNone : ∀ z, repFirstStep (st.sd, st.sw (wordsOf w.sr raw), q, z) = none := by
    intro z; simp [repFirstStep, hf]
  have hNotInMid : (m, x) ∉ midDomAll st.checks := by
    intro hm
    obtain ⟨ch, hch, hl'⟩ := mem_midDomAll.1 hm
    have eq1 := PkACD.leafFrame_spec hl'
    have eq2 := PkACD.leafFrame_spec hl
    exact memo_none hmemo ⟨ch, hch, eq1.trans eq2.symm⟩
  have hFirstEq : ∀ z, firstSetAll ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) =
      firstSetAll st.checks := by
    intro z; unfold firstSetAll; simp [hStepFirstNone z]
  have hMidEq : ∀ z, midDomAll ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) =
      insert (m, x) (midDomAll st.checks) := by
    intro z; unfold midDomAll; simp [hl]
  have hUnextEq : ∀ z, unextAll w ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) =
      (unextAll w st.checks).erase (m, x) := by
    intro z
    ext p
    rw [Finset.mem_erase, mem_unextAll, mem_unextAll, hFirstEq z, hMidEq z, Finset.mem_insert]
    push Not
    tauto
  have hrepW : repWeight w raw st.checks = rawWeight w st.checks := by
    unfold repWeight; rw [if_neg hnot]
  rw [hbg, hrepW]
  let Hit2 : BitVec 256 → Prop := fun z => siteRed m.site z = labelNode w.vals (.inr m.site)
  have hHit2Prob : Pr[Hit2 | ($ᵗ BitVec 256)] ≤ 2 * alphaRep :=
    mass_midSite m (labelNode w.vals (.inr m.site))
  by_cases hpend : (m, x) ∈ unextAll w st.checks
  · -- Subcase 2a: pending first call `(m, x)` — consume credit `1 - α` against `Pr[Hit2] ≤ 2 α`.
    set M' : ℝ≥0∞ := (1 - alphaRep) ^ ((unextAll w st.checks).erase (m, x)).card *
      (1 - betaRep) ^ (hitMidAll w st.checks).card
    have hM'_le : M' ≤ 1 :=
      (mul_le_mul' (pow_le_one₀ (by simp) tsub_le_self) (pow_le_one₀ (by simp) tsub_le_self)).trans (by simp)
    have hCardSucc : (unextAll w st.checks).card = ((unextAll w st.checks).erase (m, x)).card + 1 := by
      have := Finset.card_erase_add_one hpend
      omega
    have hRawFactor : rawWeight w st.checks = (1 - alphaRep) * M' := by
      unfold rawWeight
      rw [hCardSucc, pow_succ', mul_assoc]
    have hMissBranch : ∀ z, ¬ Hit2 z →
        checkFlag w raw (outOrRepChecks w raw) st q z = false ∧
        repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) = M' := by
      intro z hz
      let chNew : Check := (st.sd, st.sw (wordsOf w.sr raw), q, z)
      have hNotHit : ¬ outOrRepChecks w raw (chNew :: st.checks) := by
        rintro (⟨ch, hc, ho⟩ | ⟨m', ch, hc, h1, h2⟩)
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact hOutFalse z ho
          · exact hnot (.inl ⟨ch, hc, ho⟩)
        · rcases List.mem_cons.1 hc with rfl | hc
          · rw [hStepFirstNone z] at h1; cases h1
          · rcases h2 with heq | ⟨ch', hc', hl', hred⟩
            · exact hnot (.inr ⟨m', ch, hc, h1, .inl heq⟩)
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · dsimp only [chNew] at hl' hred
                rw [hl] at hl'
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl')
                exact hz hred
              · exact hnot (.inr ⟨m', ch, hc, h1, .inr ⟨ch', hc', hl', hred⟩⟩)
      have hflag : checkFlag w raw (outOrRepChecks w raw) st q z = false := by
        unfold checkFlag; exact decide_eq_false fun h => hNotHit h.2
      refine ⟨hflag, ?_⟩
      unfold repWeight
      rw [if_neg hNotHit]
      have hHitEq : hitMidAll w (chNew :: st.checks) = hitMidAll w st.checks := by
        unfold hitMidAll
        simp only [List.filterMap_cons, chNew, hl]
        have hfalse : ¬ (x ≠ w.mid m ∧ siteRed m.site z = labelNode w.vals (.inr m.site)) :=
          fun h => hz h.2
        rw [if_neg hfalse]
      unfold rawWeight
      rw [hUnextEq z, hHitEq]
    set qMiss := expectedValue ($ᵗ BitVec 256) fun z => if Hit2 z then (0 : ℝ≥0∞) else 1
    have hSplitHit2 : qMiss + Pr[Hit2 | ($ᵗ BitVec 256)] = 1 := by
      convert pr_split_prop ($ᵗ BitVec 256) Hit2
    have hq_ge : 1 ≤ qMiss + 2 * alphaRep := by
      rw [← hSplitHit2]; exact add_le_add le_rfl hHit2Prob
    have hE_ge : qMiss * M' ≤ expectedValue ($ᵗ BitVec 256) (fun z =>
        if checkFlag w raw (outOrRepChecks w raw) st q z then 0
        else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks)) := by
      rw [← expectedValue_mul_const]
      refine expectedValue_mono _ fun z => ?_
      by_cases hz : Hit2 z
      · rw [if_pos hz, zero_mul]; exact bot_le
      · obtain ⟨hfl, hwt⟩ := hMissBranch z hz
        rw [if_neg hz, one_mul]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, hwt, le_rfl]
    have hga : fr 1 (2 ^ 256) + alphaRep ≤ PkE.nS + (1 - alphaRep) * h :=
      consume_room_of_cE alphaRep_le_one cE_ne_top fr256_add_alpha_add_mul_le_cE hc
    rw [hRawFactor]
    exact step_consume alphaRep_le_one hM'_le hsv fr256_le_nS hga hq_ge hE_ge
  · -- Subcase 2b: non-pending second call `(m, x) ∉ unextAll` — cannot trigger `RepHit`,
    -- and only adds to `hitMidAll` when `Hit2 z` (damping by `1 - β`, cost `≤ 2 α β`).
    have hNotFirst : (m, x) ∉ firstSetAll st.checks := by
      intro hmem
      by_cases hne : x = w.mid m
      · obtain ⟨ch, hch, h1⟩ := mem_firstSetAll.1 hmem
        have hch2 : ch.2.2.2 = x := by
          unfold repFirstStep at h1
          cases hf' : frame ch.2.2.1 with
          | none => rw [hf'] at h1; cases h1
          | some p =>
            rw [hf'] at h1
            obtain ⟨m', _, he⟩ := Option.map_eq_some_iff.1 h1
            exact (Prod.mk.inj he).2
        exact hnot (.inr ⟨m, ch, hch, by rw [hch2]; exact h1, .inl (hch2.trans hne)⟩)
      · exact hpend (mem_unextAll.2 ⟨hmem, hne, hNotInMid⟩)
    have hNoWin : ∀ z, checkFlag w raw (outOrRepChecks w raw) st q z = false ∧
        ¬ outOrRepChecks w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) := by
      intro z
      let chNew : Check := (st.sd, st.sw (wordsOf w.sr raw), q, z)
      have hNotHit : ¬ outOrRepChecks w raw (chNew :: st.checks) := by
        rintro (⟨ch, hc, ho⟩ | ⟨m', ch, hc, h1, h2⟩)
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact hOutFalse z ho
          · exact hnot (.inl ⟨ch, hc, ho⟩)
        · rcases List.mem_cons.1 hc with rfl | hc
          · rw [hStepFirstNone z] at h1; cases h1
          · rcases h2 with heq | ⟨ch', hc', hl', hred⟩
            · exact hnot (.inr ⟨m', ch, hc, h1, .inl heq⟩)
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · dsimp only [chNew] at hl'
                rw [hl] at hl'
                obtain ⟨rfl, hx_eq⟩ := Prod.mk.inj (Option.some.inj hl')
                rw [← hx_eq] at h1
                exact hNotFirst (mem_firstSetAll.2 ⟨ch, hc, h1⟩)
              · exact hnot (.inr ⟨m', ch, hc, h1, .inr ⟨ch', hc', hl', hred⟩⟩)
      exact ⟨by unfold checkFlag; exact decide_eq_false fun h => hNotHit h.2, hNotHit⟩
    have hPoint : ∀ z, rawWeight w st.checks ≤
        (if checkFlag w raw (outOrRepChecks w raw) st q z then 0
          else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks)) +
        (if Hit2 z then (1 : ℝ≥0∞) else 0) * (betaRep * rawWeight w st.checks) := by
      intro z
      obtain ⟨hfl, hnh⟩ := hNoWin z
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      unfold repWeight
      rw [if_neg hnh]
      have hUnextSame : unextAll w ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) =
          unextAll w st.checks := by
        rw [hUnextEq z, Finset.erase_eq_of_notMem hpend]
      by_cases hz : Hit2 z
      · rw [if_pos hz, one_mul]
        have hHitSub : hitMidAll w ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) ⊆
            insert (m, x) (hitMidAll w st.checks) := by
          intro p hp
          unfold hitMidAll at hp ⊢
          simp only [List.filterMap_cons, hl] at hp
          split_ifs at hp
          · simpa [List.mem_toFinset] using hp
          · exact Finset.mem_insert_of_mem hp
        have hCardLe : (hitMidAll w ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks)).card ≤
            (hitMidAll w st.checks).card + 1 :=
          (Finset.card_le_card hHitSub).trans (Finset.card_insert_le _ _)
        have hGe : (1 - betaRep) * rawWeight w st.checks ≤
            rawWeight w ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) := by
          unfold rawWeight
          rw [hUnextSame, mul_left_comm, ← pow_succ']
          exact mul_le_mul' le_rfl (pow_le_pow_of_le_one tsub_le_self hCardLe)
        calc rawWeight w st.checks
            = (1 - betaRep) * rawWeight w st.checks + betaRep * rawWeight w st.checks := by
                rw [← add_mul, tsub_add_cancel_of_le betaRep_le_one, one_mul]
          _ ≤ _ := add_le_add hGe le_rfl
      · rw [if_neg hz, zero_mul, add_zero]
        have hHitSame : hitMidAll w ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks) =
            hitMidAll w st.checks := by
          unfold hitMidAll
          simp only [List.filterMap_cons, hl]
          rw [if_neg (fun h => hz h.2)]
        unfold rawWeight
        rw [hUnextSame, hHitSame]
    have hE_le : rawWeight w st.checks ≤
        expectedValue ($ᵗ BitVec 256) (fun z =>
          if checkFlag w raw (outOrRepChecks w raw) st q z then 0
          else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks)) +
        (2 * alphaRep * betaRep) * rawWeight w st.checks := by
      calc rawWeight w st.checks
          = expectedValue ($ᵗ BitVec 256) (fun _ => rawWeight w st.checks) :=
              (ev_const ($ᵗ BitVec 256) _).symm
        _ ≤ expectedValue ($ᵗ BitVec 256) (fun z =>
              (if checkFlag w raw (outOrRepChecks w raw) st q z then 0
                else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks)) +
              (if Hit2 z then (1 : ℝ≥0∞) else 0) * (betaRep * rawWeight w st.checks)) :=
              expectedValue_mono _ hPoint
        _ = expectedValue ($ᵗ BitVec 256) (fun z =>
              if checkFlag w raw (outOrRepChecks w raw) st q z then 0
              else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks)) +
            Pr[Hit2 | ($ᵗ BitVec 256)] * (betaRep * rawWeight w st.checks) := by
              rw [expectedValue_add, expectedValue_mul_const, ← expectedValue_ite_one]
        _ ≤ expectedValue ($ᵗ BitVec 256) (fun z =>
              if checkFlag w raw (outOrRepChecks w raw) st q z then 0
              else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, z) :: st.checks)) +
            (2 * alphaRep * betaRep) * rawWeight w st.checks := by
              rw [mul_assoc (2 * alphaRep)]
              exact add_le_add le_rfl (mul_le_mul' hHit2Prob le_rfl)
    exact step_scaled (rawWeight_le_one w st.checks) hsv hh fr256_le_nS
      (fr256_add_two_alpha_beta_le_cE.trans hc) hE_le

/-- Kind 3: any non-doubled-leaf query (`repFirstStep = none` and `leafFrame = none`). -/
private theorem repWeight_step_other (w : Plant) (raw : CtrTab) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (h1none : ∀ y, repFirstStep (st.sd, st.sw (wordsOf w.sr raw), q, y) = none)
    (h2none : leafFrame q = none)
    (hnot : ¬ outOrRepChecks w raw st.checks) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (repWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outOrRepChecks w raw) st q y then 0
        else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks)) := by
  have hrepW : repWeight w raw st.checks = rawWeight w st.checks := by
    unfold repWeight; rw [if_neg hnot]
  rw [hrepW]
  have hFlagImpl : ∀ y, checkFlag w raw (outOrRepChecks w raw) st q y = true → J3.Output w raw q y := by
    intro y hy
    obtain ⟨_, hhit⟩ := of_decide_eq_true hy
    rcases hhit with ⟨ch, hc', ho⟩ | ⟨m', ch, hc', h1, h2⟩
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · exact ho
      · exact (hnot (.inl ⟨ch, hc', ho⟩)).elim
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · rw [h1none y] at h1; cases h1
      · rcases h2 with heq | ⟨ch', hc'', hl', hred⟩
        · exact (hnot (.inr ⟨m', ch, hc', h1, .inl heq⟩)).elim
        · rcases List.mem_cons.1 hc'' with rfl | hc''
          · dsimp only at hl'; rw [h2none] at hl'; cases hl'
          · exact (hnot (.inr ⟨m', ch, hc', h1, .inr ⟨ch', hc'', hl', hred⟩⟩)).elim
  have hProbFlag : Pr[fun y => checkFlag w raw (outOrRepChecks w raw) st q y = true | ($ᵗ BitVec 256)] ≤
      outBound w q :=
    (probEvent_mono fun y _ hy => hFlagImpl y hy).trans (output_le_outBound w raw q)
  have hWeightSame : ∀ y, checkFlag w raw (outOrRepChecks w raw) st q y = false →
      repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks) = rawWeight w st.checks := by
    intro y hy
    have hnh : ¬ outOrRepChecks w raw ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks) := by
      intro hb
      have : checkFlag w raw (outOrRepChecks w raw) st q y = true :=
        decide_eq_true ⟨hnot, hb⟩
      rw [hy] at this; cases this
    unfold repWeight
    rw [if_neg hnh]
    have hF : firstSetAll ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks) = firstSetAll st.checks := by
      unfold firstSetAll; simp [h1none y]
    have hM : midDomAll ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks) = midDomAll st.checks := by
      unfold midDomAll; simp [h2none]
    have hH : hitMidAll w ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks) = hitMidAll w st.checks := by
      unfold hitMidAll; simp [h2none]
    unfold rawWeight unextAll
    rw [hF, hM, hH]
  set E := expectedValue ($ᵗ BitVec 256) (fun y =>
    if checkFlag w raw (outOrRepChecks w raw) st q y then 0
    else repWeight w raw ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks))
  have hE_eq : E = (expectedValue ($ᵗ BitVec 256) fun y =>
      if checkFlag w raw (outOrRepChecks w raw) st q y then (0 : ℝ≥0∞) else 1) * rawWeight w st.checks := by
    dsimp only [E]
    rw [← expectedValue_mul_const]
    congr 1; funext y
    cases hfl : checkFlag w raw (outOrRepChecks w raw) st q y with
    | true => simp
    | false => simp [hWeightSame y hfl]
  have hM_le : rawWeight w st.checks ≤ E + outBound w q * rawWeight w st.checks := by
    rw [hE_eq, ← add_mul]
    calc rawWeight w st.checks = 1 * rawWeight w st.checks := (one_mul _).symm
      _ = ((expectedValue ($ᵗ BitVec 256) fun y =>
            if checkFlag w raw (outOrRepChecks w raw) st q y then (0 : ℝ≥0∞) else 1) +
            Pr[fun y => checkFlag w raw (outOrRepChecks w raw) st q y = true | ($ᵗ BitVec 256)]) *
            rawWeight w st.checks := by
          rw [pr_split]
      _ ≤ _ := mul_le_mul' (add_le_add le_rfl hProbFlag) le_rfl
  exact step_scaled (rawWeight_le_one w st.checks) hsv hh (baseGuess_le_nS w q)
    ((baseGuess_add_outBound_le_cE w q).trans hc) hM_le

theorem repOnly_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (st : DetSt) (q : Query) (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (repWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outOrRepChecks w raw) st q y then 0
        else repWeight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
  have hrec : ∀ y, (st.record (wordsOf w.sr raw) q y).checks =
      (st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks :=
    fun y => record_checks_cons w raw st q y hmsg hmemo
  simp_rw [hrec]
  by_cases hhit : outOrRepChecks w raw st.checks
  · have hzero : repWeight w raw st.checks = 0 := by unfold repWeight; rw [if_pos hhit]
    rw [hzero]
    exact step_zero (baseGuess_le_nS w q)
  · cases hf : frame q with
    | some p =>
      rcases p with ⟨site, xs⟩
      cases hmid : MidN.ofSite site with
      | some m =>
        exact repWeight_step_first w raw hh hc st q site xs m hf hmid hhit sv hsv
      | none =>
        exact repWeight_step_other w raw hh hc st q
          (fun y => by simp [repFirstStep, hf, hmid])
          (PkACD.leafFrame_of_frame (by rw [hf]; rfl)) hhit sv hsv
    | none =>
      cases hl : leafFrame q with
      | some mx =>
        rcases mx with ⟨m, x⟩
        exact repWeight_step_second w raw hh hc st q m x hl hmemo hhit sv hsv
      | none =>
        exact repWeight_step_other w raw hh hc st q
          (fun y => by simp [repFirstStep, hf]) hl hhit sv hsv

/-- **Master per-step theorem**: every fresh table query satisfies the `GoodW` weighted step
inequality for `outOrRepOrPkChecks` (`Output ∨ RepHit ∨ RootHit`) and `baseGuess` with linear floor
`PkE.nS = 1 / 2^128` and any survival hazard `h` with `cE ≤ PkE.nS + h`. -/
theorem repWeight_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (st : DetSt) (q : Query) (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (repPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outOrRepOrPkChecks w raw) st q y then 0
        else repPkWeight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
  exact repPkWeight_step_record w raw hh hc st q hmsg hmemo
    (fun _ => repOnly_step w raw hh hc st q hmsg hmemo) sv hsv

/-! ### Lifting `repWeight_step` to `playerY` and `lazyTree` -/

/-- Every lazy run of `playerY` for `outOrRepOrPkChecks` + `baseGuess` satisfies `GoodW PkE.nS h`
with weight `repPkWeight w raw st.checks`. -/
theorem playerY_goodW (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    (P : Prm Salt GoodDigest) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    {α : Type} (p : OracleComp FSpec α) :
    ∀ i st l s,
      GoodW PkE.nS h (repPkWeight w raw st.checks)
        (lazyTree P flagH
          (playerY w raw fib tp (checkFlag w raw (outOrRepOrPkChecks w raw)) (fun _ q => baseGuess w q) p i st)
          l s) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i st l s
    exact repPkWeight_le_one w raw st.checks
  | query_bind q k ih =>
    intro i st l s
    rcases q with (a | q) | m
    · exact ih _ (i + 1) st l s
    · change GoodW PkE.nS h (repPkWeight w raw st.checks)
        (lazyTree P flagH
          (J3.hashY w raw fib (checkFlag w raw (outOrRepOrPkChecks w raw)) (fun _ q => baseGuess w q) st q
            (fun y => playerY w raw fib tp _ _ (k y) i)) l s)
      unfold J3.hashY
      cases hd : hMsgFrameM q with
      | some rm =>
        obtain ⟨r, m⟩ := rm
        simp only [lazyTree, J3.tree]
        refine ⟨repPkWeight_le_one w raw st.checks, bot_le, fun _ => repPkWeight w raw st.checks,
          fun _ => repPkWeight_le_one w raw st.checks, fun sv hsv => ?_, fun res => ?_⟩
        · have hE_eq : expectedValue (hqStep P (ofR r) m s)
              (fun res => if flagH s res.2 then (0 : ℝ≥0∞) else repPkWeight w raw st.checks) =
              (expectedValue (hqStep P (ofR r) m s) fun res => if flagH s res.2 then (0 : ℝ≥0∞) else 1) *
              repPkWeight w raw st.checks := by
            rw [← expectedValue_mul_const]
            congr 1; funext res; cases flagH s res.2 <;> simp
          have hM_le : repPkWeight w raw st.checks ≤
              expectedValue (hqStep P (ofR r) m s)
                (fun res => if flagH s res.2 then (0 : ℝ≥0∞) else repPkWeight w raw st.checks) +
              (PkE.nS + h) * repPkWeight w raw st.checks := by
            rw [hE_eq, ← add_mul]
            calc repPkWeight w raw st.checks = 1 * repPkWeight w raw st.checks := (one_mul _).symm
              _ = ((expectedValue (hqStep P (ofR r) m s) fun res => if flagH s res.2 then (0 : ℝ≥0∞) else 1) +
                    Pr[fun res => flagH s res.2 = true | hqStep P (ofR r) m s]) * repPkWeight w raw st.checks := by
                  rw [pr_split]
              _ ≤ _ := mul_le_mul' (add_le_add le_rfl (hhq (ofR r) m s)) le_rfl
          exact step_scaled (repPkWeight_le_one w raw st.checks) hsv hh bot_le (by rw [zero_add]) hM_le
        · have hrec : (st.record (wordsOf w.sr raw) q (fib ((r, m), res.1))).checks = st.checks := by
            rw [record_hMsg _ st hd]
          rw [← hrec]
          exact ih _ i _ l res.2
      | none =>
        cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
        | some a =>
          simp only [lazyTree, J3.tree]
          refine ⟨repPkWeight_le_one w raw st.checks, bot_le, fun _ => repPkWeight w raw st.checks,
            fun _ => repPkWeight_le_one w raw st.checks, fun sv hsv => ?_, fun s' => ih a i st l s'⟩
          simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
          exact step_scaled (o := 0) (repPkWeight_le_one w raw st.checks) hsv hh bot_le (by simp) (by simp)
        | none =>
          cases hm : memo st q with
          | some y =>
            simp only [lazyTree, J3.tree]
            refine ⟨repPkWeight_le_one w raw st.checks, bot_le, fun _ => repPkWeight w raw st.checks,
              fun _ => repPkWeight_le_one w raw st.checks, fun sv hsv => ?_, fun s' => ih y i st l s'⟩
            simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
            exact step_scaled (o := 0) (repPkWeight_le_one w raw st.checks) hsv hh bot_le (by simp) (by simp)
          | none =>
            simp only [lazyTree, J3.tree]
            refine ⟨repPkWeight_le_one w raw st.checks, baseGuess_le_nS w q,
              fun res => repPkWeight w raw (st.record (wordsOf w.sr raw) q res.1).checks,
              fun res => repPkWeight_le_one w raw _, fun sv hsv => ?_, fun res => ih res.1 i _ l res.2⟩
            have hcall : expectedValue (callStep P s ($ᵗ BitVec 256))
                (fun res => if checkFlag w raw (outOrRepOrPkChecks w raw) st q res.1 then (0 : ℝ≥0∞)
                  else repPkWeight w raw (st.record (wordsOf w.sr raw) q res.1).checks) =
                expectedValue ($ᵗ BitVec 256)
                (fun y => if checkFlag w raw (outOrRepOrPkChecks w raw) st q y then (0 : ℝ≥0∞)
                  else repPkWeight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
              simp only [callStep, expectedValue_bind, expectedValue_pure, ev_const]
            rw [hcall]
            exact repWeight_step w raw hh hc st q hd hm sv hsv
    · cases l with
      | zero =>
        simp only [lazyTree]
        exact repPkWeight_le_one w raw st.checks
      | succ l =>
        simp only [lazyTree]
        refine ⟨repPkWeight_le_one w raw st.checks, bot_le, fun _ => repPkWeight w raw st.checks,
          fun _ => repPkWeight_le_one w raw st.checks, fun sv hsv => ?_, fun res => ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
          exact step_scaled (o := 0) (repPkWeight_le_one w raw st.checks) hsv hh bot_le (by simp) (by simp)
        · have hsc : (signDone w raw st m (res.1.map fun y => (toR y.1, y.2))).2.checks = st.checks :=
            signDone_checks w raw st m _
          rw [← hsc]
          exact ih _ i _ l res.2

/-- **Lazy survival bound with doubled-leaf repeats inside the hazard**:
`E[J] ≤ nS * n + (1 - (1 - h)^n)` for `outOrRepOrPkChecks` + `baseGuess`. -/
theorem lazy_J_le_rep (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    (P : Prm Salt GoodDigest) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    (adv : Adversary Sizes69) (l n : ℕ) (s : CState) :
    expectedValue (play (lazyTree P flagH
      (pricedPlayer outOrRepOrPkChecks baseGuess adv w raw fib tp) l s) n) J ≤
      PkE.nS * (n : ℝ≥0∞) + (1 - (1 - h) ^ n) := by
  have hg := playerY_goodW w raw fib tp P flagH hh hc hhq (PkJ.prog adv w) 0 ⟨[], [], []⟩ l s
  rw [repPkWeight_nil] at hg
  exact lemmaSW_one PkE.nS h nS_ne_top _ hg n

end Finsets

end ShrincsGolfCandidate.J8
