import ShrincsGolfCandidate.S2795.BudVSign
import ShrincsGolfCandidate.S2795.BudF
import ShrincsGolfCandidate.S2795.Infra
import ShrincsGolfCandidate.S2795.Counts
import ShrincsGolfCandidate.S2795.CorrectProof
import ShrincsGolfCandidate.S2795.Scheme

/-! # Signatures of the ideal signer verify (`Correct.lean`). Lane `correct`. -/

namespace ShrincsGolfCandidate.S2795.Scheme

open ShrincsGolf OracleComp OracleSpec

/-- Every signature that the signer returns is accepted (`CorrectProof.lean`). -/
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig) (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true :=
  Correct.verify_sign_proof h sk msg sig hs

end ShrincsGolfCandidate.S2795.Scheme

/-!
# Completeness and the compression budgets (`Budgets.lean`)

For images that satisfy `OutputRefines` and `CompRefines`: `submission_completeness`, `submission_compressionBudgets`
and `submission_verificationCompressionLimit`. They rest on `sign_fail_le`, `V_signIdeal_le`, `Counts.lean` and `Correct.lean`.

The contest's completeness asks that one oracle serves all `2^256` messages at once, so `sign_fail_le` bounds the failure of
`signsAll`, not of one message.
-/

namespace ShrincsGolfCandidate.S2795.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Scheme
open scoped BigOperators ENNReal

/-- Sign every message under the same oracle: does each one get a signature? -/
noncomputable def signsAll (sk : SecretKey) : OracleComp HashSpec Bool :=
  (Finset.univ : Finset Message).toList.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

theorem eval_signsAll (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (signsAll sk) = true ↔ ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
  have key : ∀ ms : List Message,
      evalWithAnswerFn h (ms.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true) = true ↔
        ∀ msg ∈ ms, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih => rw [List.foldrM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_map, Bool.and_eq_true, ih, List.forall_mem_cons]
  rw [signsAll, key]
  simp only [Finset.mem_toList, Finset.mem_univ, true_implies]

/-- Every message can be signed (`BudF.lean`). -/
theorem sign_fail_le (sk : SecretKey) : Pr[= false | withRandomOracle (signsAll sk)] ≤ ((2 : ENNReal) ^ 128)⁻¹ :=
  BudF.sign_fail_le_proof sk (signsAll sk) fun h => eval_signsAll h sk

/-- The signing moment (`BudVSign.lean`). -/
theorem V_signIdeal_le (sk : SecretKey) (msg : Message) : V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16 := SignV.V_signIdeal_le_proof sk msg

/-! ### Completeness -/

theorem evalWithAnswerFn_honest_success_of_sign {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message)
    (hsign : (evalWithAnswerFn h (signIdeal sk msg)).isSome) :
    (evalWithAnswerFn h ((sub95 layout image).honest sk msg)).success = true := by
  have hkg : (evalWithAnswerFn h ((sub95 layout image).run .keygen sk)).output =
      some (evalWithAnswerFn h (keygenIdeal sk)) :=
    (href h .keygen sk).trans (by
      change evalWithAnswerFn h (some <$> keygenIdeal sk) = _
      rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, Function.comp_apply, evalWithAnswerFn_pure])
  have hsg : (evalWithAnswerFn h ((sub95 layout image).run .sign (sk, msg))).output =
      evalWithAnswerFn h (signIdeal sk msg) := href h .sign (sk, msg)
  cases hsig : evalWithAnswerFn h (signIdeal sk msg) with
  | none => simp [hsig] at hsign
  | some sig =>
    have hvr : (evalWithAnswerFn h ((sub95 layout image).run .verify
        (msg, evalWithAnswerFn h (keygenIdeal sk), sig))).output = some () :=
      (href h .verify (msg, evalWithAnswerFn h (keygenIdeal sk), sig)).trans (by
        change evalWithAnswerFn h ((fun ok => if ok then some () else none) <$>
          verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = some ()
        rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, Function.comp_apply, evalWithAnswerFn_pure,
          verify_sign h sk msg sig hsig, if_pos rfl])
    simp only [Submission.honest, evalWithAnswerFn_bind, hkg, hsg, hsig, evalWithAnswerFn_pure]
    change (evalWithAnswerFn h ((sub95 layout image).run .verify
      (msg, evalWithAnswerFn h (keygenIdeal sk), sig))).output.isSome = true
    exact congrArg Option.isSome hvr

theorem evalWithAnswerFn_everyMessageSucceeds_of_good {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (h : Hash) (sk : SecretKey)
    (hgood : ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome) :
    evalWithAnswerFn h ((sub95 layout image).everyMessageSucceeds sk) = true := by
  have hhon : ∀ msg : Message, (evalWithAnswerFn h ((sub95 layout image).honest sk msg)).success = true :=
    fun msg => evalWithAnswerFn_honest_success_of_sign href h sk msg (hgood msg)
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← (sub95 layout image).honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

/-- **Completeness.** -/
theorem submission_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (sub95 layout image).Completeness := by
  intro sk
  have hsum : Pr[= true | withRandomOracle ((sub95 layout image).everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle ((sub95 layout image).everyMessageSucceeds sk)] = 1 := by
    have hc := probEvent_compl (withRandomOracle ((sub95 layout image).everyMessageSucceeds sk)) (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle ((sub95 layout image).everyMessageSucceeds sk)] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  have hle : Pr[= false | withRandomOracle ((sub95 layout image).everyMessageSucceeds sk)] ≤ FAILURE := by
    rw [FAILURE, one_div]
    refine le_trans ?_ (sign_fail_le sk)
    rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput]
    refine withRandomOracle_event_le _ _ _ _ fun h hf => ?_
    by_contra hne
    have hgood := (eval_signsAll h sk).mp (Bool.eq_true_of_not_eq_false hne)
    rw [evalWithAnswerFn_everyMessageSucceeds_of_good href h sk hgood] at hf
    cases hf
  exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hle)

/-! ### Compression budgets -/

private theorem expectedValue_countBlocks_eq_V {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α) :
    expectedValue (withRandomOracle (Prod.snd <$> countBlocks oa)) (fun n => z ^ n) = V z oa ∅ := by
  rw [withRandomOracle, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, ev_map]
  rfl

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hk]
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | none => simp [hkgOut] at hkg
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsgRun : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    rw [hsgRun] at hsg
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hsg]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hsg]

private theorem compBlocks_idealProgram_keygen (h : Hash) (sk : SecretKey) :
    compBlocks h (idealProgram .keygen sk) = KEYGEN_COMPS :=
  (compBlocks_map h some (keygenIdeal sk)).trans (compBlocks_keygenIdeal h sk)

private theorem compBlocks_idealProgram_verify_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    compBlocks h (idealProgram .verify (msg, pk, sig)) ≤ VERIFY_COMPS :=
  (compBlocks_map h (fun ok : Bool => if ok then some () else none) (verifyIdeal pk msg sig)).trans_le
    (compBlocks_verifyIdeal_le h pk msg sig)

private theorem evalWithAnswerFn_honest_keygen_comp {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub95 layout image).honest sk msg)).compressions .keygen = KEYGEN_COMPS := by
  apply evalWithAnswerFn_honest_keygen_comp_aux (sub95 layout image) h sk msg KEYGEN_COMPS
  rw [hcomp h .keygen sk]
  exact compBlocks_idealProgram_keygen h sk

private theorem evalWithAnswerFn_honest_sign_comp {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub95 layout image).honest sk msg)).compressions .sign =
      compBlocks h (signIdeal sk msg) := by
  have hkg : (evalWithAnswerFn h ((sub95 layout image).run .keygen sk)).output.isSome := by
    rw [href h .keygen sk]
    change (evalWithAnswerFn h (some <$> keygenIdeal sk)).isSome = true
    rw [evalWithAnswerFn_map]
    rfl
  exact evalWithAnswerFn_honest_sign_comp_aux (sub95 layout image) h sk msg _ hkg (hcomp h .sign (sk, msg))

private theorem withRandomOracle_map' {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  simp only [withRandomOracle, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

private theorem moment_of_bound (lambda budget count : Nat) (hpos : 0 < budget) (hle : count ≤ budget) :
    (2 : ENNReal) ^ ((lambda : ℝ) * count / budget) ≤ (2 : ENNReal) ^ lambda := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg lambda)

/-- **Compression budgets** (`.keygen` deterministic `394,347 ≤ 395,263`; `.sign` moment `≤ 2^16`). -/
theorem submission_compressionBudgets {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image) :
    (sub95 layout image).CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    apply expectedValue_le_of_support
    intro result hr
    rw [withRandomOracle, StateT.run'_eq, support_map] at hr
    obtain ⟨⟨value, cache⟩, hc, heq⟩ := hr
    dsimp only at heq; subst heq
    obtain ⟨h, _, hh⟩ :=
      (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
        ((sub95 layout image).honest sk msg) ∅ value).mpr ⟨cache, hc⟩
    rw [← hh, evalWithAnswerFn_honest_keygen_comp hcomp h sk msg]
    exact moment_of_bound COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN KEYGEN_COMPS
      (by unfold BUDGET_KEYGEN; norm_num) keygen_comps_le_budget
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat,
        (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := by
      intro n; unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub95 layout image).honest sk msg))
          (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> (sub95 layout image).honest sk msg))
          (fun n => zSign ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash,
        evalWithAnswerFn h ((fun r => r.compressions .sign) <$> (sub95 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (signIdeal sk msg)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_sign_comp href hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq]
    rw [expectedValue_countBlocks_eq_V zSign (signIdeal sk msg)]
    exact V_signIdeal_le sk msg

/-- **Verification compression limit**: every run spends at most 2,288 blocks, and `5024 * 2288 ≤ 4121 * 2790`. -/
theorem submission_verificationCompressionLimit {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) : (sub95 layout image).VerificationCompressionLimit := by
  intro h input
  rw [hcomp h .verify input]
  rcases input with ⟨msg, pk, sig⟩
  refine le_trans (Nat.mul_le_mul_left _ (compBlocks_idealProgram_verify_le h msg pk sig)) ?_
  change 5024 * VERIFY_COMPS ≤ 4121 * S_BYTES
  decide

end ShrincsGolfCandidate.S2795.Budgets
