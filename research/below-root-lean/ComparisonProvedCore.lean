import ComparisonPlantBind
import ComparisonSim

/-!
# Planted Pointwise Dichotomy, `pScript`, and `plantEquiv` Transport (`ComparisonProvedCore.lean`)

Connects `ComparisonPlantBind` (`plant_agreesAll`, `plant_verifyPath_binding`, `makeTopM_plant_some`)
with `ComparisonSim` (`lazyTranslate_sim`, `lazyTranslate_eq_translate_of_noBad`, `realRun_eq_shadow`):
- `pool_iff_layerFailed`
- `pointwise_win_dichotomy_fts`
- `pScript`, `pScript_seenEq`, `pScript_inDom`, `pScript_toIdeal_eq`
- `ev_plantEquiv`, `ev_tableDraw_plant`
- `SimR`, `simCoins`, `simAdv`
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure (covL)
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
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

/-! ### 1. Planted Signing & Pool Characterization -/

private theorem reply_eq_plantReplyOpt {seed : Seed} {c : HTab} {gH : Hash} {u : Contest.Top}
    (hu : evalWithAnswerFn (plantH seed c gH) (makeTopM seed) = some u) (x : Counter) (d : Digest) :
    reply (treeHash (plantH seed c gH)) seed u x d = plantReplyOpt (toIdeal c) (counterNonce x) d := by
  rw [reply_tree, reply]
  exact eval_attemptM_plant_of_top seed c gH u hu (counterNonce x) d

private theorem tableSign_eq_plant {seed : Seed} {c : HTab} {gH : Hash} {u : Contest.Top}
    (hu : evalWithAnswerFn (plantH seed c gH) (makeTopM seed) = some u)
    (a : Message → Answer) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest) (m : Message) :
    tableSign (plantH seed c gH) u a v seed P m =
      (firstPair a v P m).bind fun y => plantReplyOpt (toIdeal c) (counterNonce y.1) y.2 :=
  congrArg (Option.bind (firstPair a v P m)) (funext fun y => reply_eq_plantReplyOpt hu y.1 y.2)

theorem pool_iff_layerFailed {seed : Seed} {c : HTab} {gH : Hash} {u : Contest.Top}
    (hu : evalWithAnswerFn (plantH seed c gH) (makeTopM seed) = some u) (p : Pos) :
    p ∈ pool (plantH seed c gH) seed u ↔ ∀ l : Fin 4, layerFailed (plantHtSpec c) p l = false := by
  obtain ⟨pair, hp, rfl⟩ := makeTopM_plant_some hu
  let d : Digest := (p, ⟨0, by decide⟩)
  rw [← reply_live (plantH seed c gH) seed ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair⟩ 0 d,
      reply, eval_attemptM_plant, ← attemptOf_isRight_iff (plantHtSpec c) pair (counterNonce 0) d]
  generalize attemptOf (plantHtSpec c) pair (counterNonce 0) d = res
  cases res <;> simp

/-! ### 2. Pointwise Win Dichotomy -/

theorem pointwise_win_dichotomy_fts {adv : Adversary sizes} {q : Nat}
    {seed r : Seed} {c : HTab} {gH : Hash} {u : Contest.Top}
    (hu : evalWithAnswerFn (plantH seed c gH) (makeTopM seed) = some u)
    (hp : (pool (plantH seed c gH) seed u).Nonempty)
    {f : Fibers} (hf : f ∈ support (fiberDraw (pool (plantH seed c gH) seed u) (topTarget u)))
    {p : Script} (hpg : p ∈ support (strategies adv (rootPK (plantH seed c gH) u)))
    (a : Message → Answer)
    {v : Values} (hv : v ∈ support (valueDraw (pool (plantH seed c gH) seed u) (topTarget u))) :
    let h := plantH seed c gH
    let P := det hp (topTarget u) (pure false)
    let lp := toLScript a v P f p
    let y := erun P (startCounter ∘ a) v
      (lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) gH f p [] []) q LIFETIME emptyCore
    let lz := lazyRun plantIdealSpec plantLazyOracle (toIdeal c) gH lp [] [] q LIFETIME
    won q (play h u a f v seed P p r) →
      detBadH covL y.1 ∨
      denseFts y.1.sd ∨
      (¬ denseFts lz.2.1 ∧ lazyBad plantIdealSpec plantLazyOracle (seed, r, toIdeal c) gH lp [] [] q LIFETIME) := by
  intro h P lp y lz hwin
  by_cases hdet : detBadH covL y.1
  · exact Or.inl hdet
  by_cases hden : denseFts y.1.sd
  · exact Or.inr (Or.inl hden)
  right; right
  have hsim := lazyTranslate_sim plantIdealSpec plantLazyOracle a v P (toIdeal c) gH f p q LIFETIME [] [] emptyCore
    (tinv_empty P (startCounter ∘ a) v) (fun _ hd => by cases hd)
  have hnd_lz : ¬ denseFts lz.2.1 := fun hd => hden (denseFts_mono hsim.2 hd)
  refine ⟨hnd_lz, ?_⟩
  by_contra hnoBad
  have hcpl := lazy_coupled plantIdealSpec plantLazyOracle (seed, r, toIdeal c) gH h
    (plant_agreesAll seed c gH) lp q LIFETIME hnoBad
  let rl := realRun plantIdealSpec plantLazyOracle (toIdeal c) h lp [] q LIFETIME
  let z := shadow h u a f v seed P p [] 0
  have hsh := realRun_eq_shadow plantIdealSpec plantLazyOracle a v P f (tableSign_eq_plant hu a v P)
    p q LIFETIME [] [] 0 (by simp [digests])
  have hnoSalt : ¬ SaltHit (externalQueries h u a f v seed P p q LIFETIME) r := by
    rintro ⟨q', hq', hm⟩
    have hq_rl : q' ∈ rl.2.2 := by rwa [hsh.1]
    exact (hcpl.2.2 q' hq_rl).1 hm
  have hsucc : Succeeds q z := shadow_win h u a f v seed P q p r hwin hnoSalt
  have hlife : z.log.length ≤ LIFETIME := success_life q z hsucc
  have hout : ∃ w, z.out = some w := by
    cases ho : z.out with
    | none => have h1 := hsucc.1; rw [finalAnswer, ho] at h1; cases h1
    | some w => exact ⟨w, rfl⟩
  obtain ⟨w, hw⟩ := hout
  have hsd_eq : ∀ d, d ∈ rl.2.1 ↔ d ∈ digests a v P z.log :=
    hsh.2 (by simpa only [Nat.zero_add] using hsucc.2) (by simpa only [List.length_nil, Nat.zero_add] using hlife)
  have hchk := checked_script (base h f v) adv (rootPK h u) p hpg (tableSign h u a v seed P) w hw
  obtain ⟨x, c_carry, d, hcp⟩ := verified_path (base h f v) (rootPK h u) w hchk
  have ⟨hx, _, u_top, hjt, hpad, hvp_base⟩ := hcp
  have hne3 : ∀ q' ∈ qAsked (base h f v) (HT.verifyPath ask (rootPK h u) x d.1 d.route u_top),
      q'.2.toNat % 256 ≠ 3 := qAsked_verifyPath_ne3 _ _ _ _ _ _
  have hbase_eq : ∀ q' ∈ qAsked (base h f v) (HT.verifyPath ask (rootPK h u) x d.1 d.route u_top),
      base h f v q' = h q' := fun q' hq' => base_none h f v (address_none_of_tag_ne3 (hne3 q' hq'))
  obtain ⟨hvp_h, hqa_eq⟩ := eval_and_qAsked_congr hbase_eq
  have hrpk : rootPK h u = rootPkVal c := eval_rootPK_plant seed c gH u hu
  rw [hrpk] at hvp_h hqa_eq hvp_base
  have hvp : evalWithAnswerFn h (HT.verifyPath ask (rootPkVal c) x d.1 d.route u_top) = true :=
    hvp_h.symm.trans hvp_base
  have hSafe : ∀ q' ∈ qAsked h (HT.verifyPath ask (rootPkVal c) x d.1 d.route u_top),
      QuerySafe plantIdealSpec (seed, r, toIdeal c) h rl.2.1 q' := by
    intro q' hq'
    have hq_base : q' ∈ qAsked (base h f v) (HT.verifyPath ask (rootPK h u) x d.1 d.route u_top) := by
      rw [hrpk, hqa_eq]; exact hq'
    have hq_asked : q' ∈ S2795.Red.asked (base h f v) (verifyF (rootPK h u) w) := by
      have hqb' : q' ∈ S2795.Red.asked (base h f v) (HT.verifyPath ask (rootPK h u) x d.1 d.route u_top) := by
        rwa [← qAsked_eq_asked]
      exact checked_path_query (base h f v) (rootPK h u) hcp hjt hqb'
    have hq_ext : q' ∈ externalQueries h u a f v seed P p q LIFETIME :=
      visit_of_asked h seed u adv q a f v P hpg hsucc hw (address_none_of_tag_ne3 (hne3 q' hq_base)) hq_asked
    exact hcpl.2.2 q' (by rwa [hsh.1])
  obtain ⟨pair3, hp3, rfl⟩ := makeTopM_plant_some hu
  have hLiveSd : ∀ d' ∈ rl.2.1, ∀ l : Fin 4, layerFailed (plantHtSpec c) d'.1 l = false := by
    intro d' hd'
    have hmem_dig := (hsd_eq d').mp hd'
    obtain ⟨e, _, hval⟩ := List.mem_filterMap.mp hmem_dig
    obtain ⟨⟨x', d''⟩, hfp', hdeq⟩ := Option.map_eq_some_iff.mp hval
    subst hdeq
    exact (pool_iff_layerFailed hu d''.1).mp (firstPair_mem_pool hv hfp')
  obtain ⟨hcarry, _, hatt, hcov_rl⟩ :=
    plant_verifyPath_binding rl.2.1 hLiveSd pair3 hp3 w.signature x hx c_carry d u_top hjt hpad hvp hSafe
  have hauth : Authentic h ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair3⟩ seed w c_carry d := by
    refine ⟨hcarry, ?_⟩
    rw [reply, point_of w x hx, nonce_back, eval_attemptM_plant, hatt]
  have hv_last : v (lastPoint w) = some d := auth_digest h _ f v seed w x c_carry d hv hf hcp hauth
  have hcon : Consistent (tableSign h _ a v seed P) z.log :=
    trace_consistent (base h f v) (tableSign h _ a v seed P) p [] 0 (fun _ he => by cases he)
  have hfresh := no_replay h _ a v seed P q z w c_carry d hw hsucc hcon hauth
  have hcov_dig : covL (digests a v P z.log) d :=
    ShrincsGolfCandidate.Match.Tapered.Closure.covL_mono rl.2.1 (digests a v P z.log) d
      (fun d' hd' => (hsd_eq d').mp hd') hcov_rl
  have hcovOut : CoveredOutput a v P z := ⟨w, d, hw, hv_last, hcov_dig, hfresh⟩
  have hy_eq : y = runTable h ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair3⟩ a f v seed P p q LIFETIME emptyCore :=
    lazyTranslate_eq_translate_of_noBad plantIdealSpec plantLazyOracle (ω := (seed, r, toIdeal c))
      (plant_agreesAll seed c gH) a v P f (tableSign_eq_plant hu a v P) p q LIFETIME [] [] emptyCore
      (tinv_empty P (startCounter ∘ a) v) (fun _ _ hl => by cases hl) hnoBad
  have hdet' := (simulation h _ a f v seed P p q LIFETIME emptyCore [] 0 (synced_empty a v P)).2
    (by simpa only [Nat.zero_add] using hsucc.2)
    (by simpa only [List.length_nil, Nat.zero_add] using hlife) hcovOut
  rw [← hy_eq] at hdet'
  exact hdet hdet'

/-! ### 3. `SeenEq`-Invariant Script Distribution & `plantEquiv` Expectation Bijection -/

private theorem isNone_eq_of_isSome_eq {α : Type} {x y : Option α}
    (h : x.isSome = y.isSome) : x.isNone = y.isNone := by
  cases x <;> cases y <;> simp_all

private def layerFailedIdeal (ic : IdealTab) (p : Pos) : Fin 4 → Bool :=
  layerFailed (plantIdealSpec.S ic) p

private theorem layerFailedIdeal_seenEq {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq plantIdealSpec sd askedG ω0 ω) (p : Pos) (l : Fin 4) :
    layerFailedIdeal ω.2.2 p l = layerFailedIdeal ω0.2.2 p l := by
  unfold layerFailedIdeal layerFailed
  fin_cases l <;> dsimp only
  · exact isNone_eq_of_isSome_eq (h.2.2.2.2.2.1 p)
  · exact isNone_eq_of_isSome_eq (h.2.2.2.2.2.2.2.2.1 ⟨0, by decide⟩ (by decide) _)
  · exact isNone_eq_of_isSome_eq (h.2.2.2.2.2.2.2.2.1 ⟨1, by decide⟩ (by decide) _)
  · exact isNone_eq_of_isSome_eq (h.2.2.2.2.2.2.2.2.1 ⟨2, by decide⟩ (by decide) _)

private def livePosIdeal (ic : IdealTab) : Finset Pos :=
  Finset.univ.filter fun p => ∀ l : Fin 4, layerFailedIdeal ic p l = false

private theorem livePosIdeal_seenEq {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq plantIdealSpec sd askedG ω0 ω) :
    livePosIdeal ω.2.2 = livePosIdeal ω0.2.2 := by
  ext p; simp only [livePosIdeal, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun l => by rw [layerFailedIdeal_seenEq h p l]

private theorem livePosIdeal_toIdeal {seed : Seed} {c : HTab} {gH : Hash} {u : Contest.Top}
    (hu : evalWithAnswerFn (plantH seed c gH) (makeTopM seed) = some u) :
    livePosIdeal (toIdeal c) = pool (plantH seed c gH) seed u := by
  ext p
  simp only [livePosIdeal, Finset.mem_filter, Finset.mem_univ, true_and, pool_iff_layerFailed hu]
  refine forall_congr' fun l => ?_
  unfold layerFailedIdeal layerFailed plantIdealSpec
  dsimp only [plantHtSpec]
  fin_cases l <;> dsimp only
  · rw [ctrRes_ofIdeal_toIdeal]
  · rw [srchVal_ofIdeal_toIdeal]
  · rw [srchVal_ofIdeal_toIdeal]
  · rw [srchVal_ofIdeal_toIdeal]

private def pScriptOf (adv : Adversary sizes) (ts : Option (Carry × Carry))
    (A : Finset Pos) (pk : PublicKey) : ProbComp (LScript OutputF) :=
  match ts with
  | none => pure (.finish none)
  | some cs =>
    let tgt := topTargetOfSummary cs
    if hp : A.Nonempty then
      fiberDraw A tgt >>= fun f =>
      strategies adv pk >>= fun p =>
      salts >>= fun a =>
      valueDraw A tgt >>= fun v =>
      pure (toLScript a v (det hp tgt (pure false)) f p)
    else pure (.finish none)

def pScript (adv : Adversary sizes) (ω : Ω) : ProbComp (LScript OutputF) :=
  pScriptOf adv (topSummaryOf ((plantIdealSpec.S ω.2.2).srchVal l3 tr3))
    (livePosIdeal ω.2.2) (rootPkVal (ofIdeal ω.2.2))

theorem pScript_seenEq (adv : Adversary sizes) (ω0 ω : Ω)
    (h : SeenEq plantIdealSpec [] ∅ ω0 ω) :
    pScript adv ω = pScript adv ω0 := by
  unfold pScript
  rw [h.2.2.2.2.2.2.2.2.2.1, livePosIdeal_seenEq h, h.2.2.2.2.2.2.2.2.2.2.1]

private theorem pScriptOf_inDom (adv : Adversary sizes) {D : Finset Query}
    (hdom : ∀ pk s, s ∈ support (strategies adv pk) → ScriptInDom D s)
    (ts : Option (Carry × Carry)) (A : Finset Pos) (pk : PublicKey)
    (lp : LScript OutputF) (hlp : lp ∈ support (pScriptOf adv ts A pk)) :
    InDom D lp := by
  unfold pScriptOf at hlp
  cases ts with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at hlp; subst hlp; trivial
  | some cs =>
    dsimp only at hlp
    by_cases hp : A.Nonempty
    · rw [dif_pos hp] at hlp
      rw [mem_support_bind_iff] at hlp; obtain ⟨f, _, hlp⟩ := hlp
      rw [mem_support_bind_iff] at hlp; obtain ⟨p, hpg, hlp⟩ := hlp
      rw [mem_support_bind_iff] at hlp; obtain ⟨a, _, hlp⟩ := hlp
      rw [mem_support_bind_iff] at hlp; obtain ⟨v, _, hlp⟩ := hlp
      rw [support_pure, Set.mem_singleton_iff] at hlp; subst hlp
      exact toLScript_inDom a v _ f (hdom _ p hpg)
    · rw [dif_neg hp, support_pure, Set.mem_singleton_iff] at hlp; subst hlp; trivial

theorem pScript_inDom (adv : Adversary sizes) {D : Finset Query}
    (hdom : ∀ pk s, s ∈ support (strategies adv pk) → ScriptInDom D s)
    (ω : Ω) (lp : LScript OutputF) (hlp : lp ∈ support (pScript adv ω)) :
    InDom D lp :=
  pScriptOf_inDom adv hdom _ _ _ lp hlp

private theorem pScriptOf_ev_some (adv : Adversary sizes) (cs : Carry × Carry)
    (h : Hash) (seed : Seed) (u : Contest.Top)
    (htgt : topTargetOfSummary cs = topTarget u)
    (F : LScript OutputF → ℝ≥0∞) (hF0 : F (.finish none) = 0) :
    expectedValue (pScriptOf adv (some cs) (pool h seed u) (rootPK h u)) F =
      if hp : (pool h seed u).Nonempty then
        average h u adv seed fun f p a v =>
          F (toLScript a v (det hp (topTarget u) (pure false)) f p)
      else 0 := by
  unfold pScriptOf; dsimp only
  rw [htgt]
  by_cases hp : (pool h seed u).Nonempty
  · rw [dif_pos hp, dif_pos hp]
    simp only [average, expectedValue_bind, expectedValue_pure]
  · rw [dif_neg hp, dif_neg hp, expectedValue_pure, hF0]

private theorem pScript_mk (adv : Adversary sizes) (seed r : Seed) (ic : IdealTab) :
    pScript adv (seed, r, ic) =
      pScriptOf adv (topSummaryOf ((plantIdealSpec.S ic).srchVal l3 tr3))
        (livePosIdeal ic) (rootPkVal (ofIdeal ic)) := rfl

theorem pScript_toIdeal_eq (adv : Adversary sizes) {seed r : Seed} {c : HTab} {gH : Hash}
    (F : LScript OutputF → ℝ≥0∞) (hF0 : F (.finish none) = 0) :
    let h := plantH seed c gH
    expectedValue (pScript adv (seed, r, toIdeal c)) F =
      (evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
        if hp : (pool h seed u).Nonempty then
          average h u adv seed fun f p a v =>
            F (toLScript a v (det hp (topTarget u) (pure false)) f p)
        else 0 := by
  intro h
  have hts_eq : topSummaryOf ((plantIdealSpec.S (toIdeal c)).srchVal l3 tr3) =
      topSummaryOf (srchVal c l3 tr3) := by
    dsimp only [plantIdealSpec, plantHtSpec]; rw [srchVal_ofIdeal_toIdeal]
  cases hm : evalWithAnswerFn h (makeTopM seed) with
  | none =>
    have hsn : srchVal c l3 tr3 = none := by
      have hi := makeTopM_plant_isSome_iff seed c gH
      rw [hm] at hi
      exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hi.symm)
    have hts_none : topSummaryOf ((plantIdealSpec.S (toIdeal c)).srchVal l3 tr3) = none := by
      rw [hts_eq, hsn]; rfl
    rw [pScript_mk, hts_none, Option.elim_none, pScriptOf, expectedValue_pure, hF0]
  | some u =>
    obtain ⟨pair, hp3, hu_eq⟩ := makeTopM_plant_some hm
    have hpool : livePosIdeal (toIdeal c) = pool h seed u :=
      livePosIdeal_toIdeal hm
    have htgt : topTargetOfSummary ((topStrip pair.1.val).2, (topStrip pair.2.val).2) =
        topTarget u := by
      rw [hu_eq]; exact funext fun p => (topTarget_eq_summary _ pair p).symm
    have hpk : rootPkVal (ofIdeal (toIdeal c)) = rootPK h u :=
      (eval_rootPK_plant seed c gH u hm).symm
    have hts_some : topSummaryOf ((plantIdealSpec.S (toIdeal c)).srchVal l3 tr3) =
        some ((topStrip pair.1.val).2, (topStrip pair.2.val).2) := by
      rw [hts_eq, hp3]; rfl
    rw [pScript_mk, hts_some, hpool, hpk, Option.elim_some]
    exact pScriptOf_ev_some adv _ h seed u htgt F hF0

theorem ev_plantEquiv (seed : Seed) (D : Finset Query)
    (F : HTab → ({q // q ∈ D} → Answer) → ℝ≥0∞) :
    expectedValue (tableDraw D) (fun h0 =>
      expectedValue ($ᵗ HTab : ProbComp HTab) fun c0 =>
        let cg := (plantEquiv seed D).symm (c0, h0)
        F cg.1 cg.2) =
    expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
      expectedValue (tableDraw D) fun g => F c g := by
  classical
  have : Fintype ({q // q ∈ D} → Answer) := Fintype.ofFinite _
  have : Fintype HTab := Fintype.ofFinite _
  have htd : tableDraw D = ($ᵗ ({q // q ∈ D} → Answer) : ProbComp ({q // q ∈ D} → Answer)) := rfl
  rw [htd]
  simp only [expectedValue_def, tsum_fintype, probOutput_uniformSample]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.prodComm _ _).trans (plantEquiv seed D).symm) _ _ ?_
  intro x
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap]
  congr 1
  exact mul_comm _ _

theorem ev_tableDraw_plant (seed : Seed) (D : Finset Query) (hFull : FullDom D)
    (F : Hash → ℝ≥0∞) :
    expectedValue (tableDraw D) (fun h0 => F (extend D ∅ h0)) =
    expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
      expectedValue (tableDraw D) fun g => F (plantH seed c (extend D ∅ g)) := by
  have h1 : expectedValue (tableDraw D) (fun h0 => F (extend D ∅ h0)) =
      expectedValue (tableDraw D) (fun h0 =>
        expectedValue ($ᵗ HTab : ProbComp HTab) fun c0 =>
          let cg := (plantEquiv seed D).symm (c0, h0)
          F (extend D ∅ (plantEquiv seed D (cg.1, cg.2)).2)) := by
    refine expectedValue_congr_of_support fun h0 _ => ?_
    have hconst : expectedValue ($ᵗ HTab : ProbComp HTab) (fun _ => F (extend D ∅ h0)) = F (extend D ∅ h0) :=
      Bgs4.Ext2899.R97.ev_const _ _
    rw [← hconst]
    refine expectedValue_congr_of_support fun c0 _ => ?_
    dsimp only
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  rw [h1, ev_plantEquiv seed D (fun c g => F (extend D ∅ (plantEquiv seed D (c, g)).2))]
  refine expectedValue_congr_of_support fun c _ =>
    expectedValue_congr_of_support fun g _ => ?_
  rw [extend_plantEquiv seed D hFull c g]

abbrev SimR (D : Finset Query) :=
  Option (HTab × ({q // q ∈ D} → Answer) × Contest.Top × Fibers × Script)

def simCoins (adv : Adversary sizes) (D : Finset Query) (e : Environment) : ProbComp (SimR D) := do
  let c0 ← ($ᵗ HTab : ProbComp HTab)
  let cg := (plantEquiv (skSeedOf e.1) D).symm (c0, fun x : {q // q ∈ D} => e.2 x.1)
  (evalWithAnswerFn e.2 (makeTopM (skSeedOf e.1))).elim (pure none) fun u =>
    fiberDraw (pool e.2 (skSeedOf e.1) u) (topTarget u) >>= fun f =>
    strategies adv (rootPK e.2 u) >>= fun p =>
    pure (some (cg.1, cg.2, u, f, p))

def simAdv {D : Finset Query} : Environment × SimR D → Adv Counter Message Digest
  | (_, none) => .done
  | (_, some (c, g, _, f, p)) =>
    lazyTranslate plantIdealSpec plantLazyOracle (toIdeal c) (extend D ∅ g) f p [] []

end

#print axioms pool_iff_layerFailed
#print axioms pointwise_win_dichotomy_fts
#print axioms pScript_seenEq
#print axioms pScript_inDom
#print axioms pScript_toIdeal_eq
#print axioms ev_plantEquiv
#print axioms ev_tableDraw_plant

end ShrincsGolfCandidate.Match.Tapered.Comparison
