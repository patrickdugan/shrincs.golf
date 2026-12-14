import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.S2795.RedFail
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet9
import ShrincsGolfCandidate.Match.RedPkJProj

section
/-!
# The law of the failed leaves (`RedPkJFail.lean`)

On uniform secrets and a uniform counter table, leaves fail at most as often as independent leaves with probability `pLeaf`. Layer 0 reads the counter table, layers 1 to 3
the search in the tree below. The product law is `CapU.Places.fail_law`.
-/

set_option exponentiation.threshold 1000

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Security (FailLaw alive leafOf pLeaf ofQ)
open ShrincsGolfCandidate.S2795.BudF (pr pr_mono pr_equiv pr_prod sum_div_card_le)
open ShrincsGolfCandidate.S2795.Red (CtrN ctrN finite_bitVec256)
open ShrincsGolfCandidate.S2769.Red.PkACD (finite_sTree SiteTab StartTab MidTab finite_siteTab finite_startTab finite_midTab)
open ShrincsGolfCandidate.S2769.CapU (key key_inj pF Low Free joinS joinS_self joinS_free joinS_low Hi Qm placesOf wordsH pr_part)
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable

theorem finite_wotsLeaf : Finite WotsLeaf := CapU.finite_wotsLeaf

theorem key_at (l : Fin 4) (p : HTPos) : key (wotsLeafAt l p) = leafOf l p := CapU.key_at l p

/-- Leaves without a word, with the addresses of `Security.leafOf`. -/
def failsOf (W : CWords) : Set (Fin 4 × Nat) := {x | ∃ w, key w = x ∧ W w = none}

theorem mem_failsOf {W : CWords} {w : WotsLeaf} : key w ∈ failsOf W ↔ W w = none :=
  ⟨fun ⟨_, e, f⟩ => key_inj e ▸ f, fun f => ⟨_, rfl, f⟩⟩

/-- **A position is alive if its four leaves find a word.** -/
theorem mem_alive {W : CWords} {p : HTPos} : p ∈ alive (failsOf W) ↔ AliveAt W p := by
  unfold alive AliveAt
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  refine forall_congr' fun l => ?_
  rw [show leafOf l p = key (wotsLeafAt l p) from (key_at l p).symm, mem_failsOf, ← Option.ne_none_iff_isSome]

/-! ### Independence -/

/-- The secrets without the streams below the leaves of layers 1 to 3. -/
abbrev RestP : Type := SecretKey × StartTab × SiteTab × (Free → TimeN → BitVec 256) × RootTab × MidTab

/-- Secrets, counter table and unused digest answers: the rest, and the table that the leaves read. -/
noncomputable def splitHi : (Plant × CtrTab) × (Qm → BitVec 256) ≃ RestP × (Hi Qm → BitVec 256) where
  toFun x := ((x.1.1.key, (x.1.1.gs, x.1.1.co), x.1.1.av, fun y => x.1.1.sr y.1, x.1.1.rt, x.1.1.mid), Sum.elim (fun y => x.1.1.sr y.1.1 y.2) (Sum.elim (fun y => x.1.2 y.1 y.2) x.2))
  invFun x := ((⟨x.1.1, x.1.2.1.1, x.1.2.1.2, x.1.2.2.1, joinS x.1.2.2.2.1 fun y i => x.2 (.inl (y, i)), x.1.2.2.2.2.1, x.1.2.2.2.2.2⟩, fun w c => x.2 (.inr (.inl (w, c)))), fun d => x.2 (.inr (.inr d)))
  left_inv x := by
    obtain ⟨⟨⟨k, gs, co, av, sr, rt, md⟩, raw⟩, g⟩ := x
    exact congrArg (fun s => ((Plant.mk k gs co av s rt md, raw), g)) (joinS_self sr)
  right_inv x := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun y => joinS_free x.1.2.2.2.1 (fun y i => x.2 (.inl (y, i))) y.2) rfl)))) (by
    funext k
    rcases k with ⟨y, i⟩ | k | k
    · exact congrFun (joinS_low x.1.2.2.2.1 (fun y i => x.2 (.inl (y, i))) y.2) i
    · rfl
    · rfl)

theorem words_split (x : (Plant × CtrTab) × (Qm → BitVec 256)) : wordsH Qm (splitHi x).1.2.2.2.1 (splitHi x).2 = wordsOf x.1.1.sr x.1.2 :=
  congrArg (fun s => wordsOf s x.1.2) (joinS_self x.1.1.sr)

theorem words_fail [Fintype (Plant × CtrTab)] (F : Finset WotsLeaf) : pr (fun x : Plant × CtrTab => ∀ w ∈ F, wordsOf x.1.sr x.2 w = none) ≤ ∏ w ∈ F, pF w.l.val := by
  have := finite_siteTab; have := finite_startTab; have := finite_sTree; have := finite_bitVec256; have := finite_wotsLeaf; have := finite_midTab
  have := PkACD.finite_rootTab
  have : Finite SecretKey := finite_bitVec256
  have : Nonempty CoefTab := ⟨fun _ _ => ⟨0, pF_pos⟩⟩
  let _ : Fintype WotsLeaf := Fintype.ofFinite _
  let _ : Fintype Low := Fintype.ofFinite _
  let _ : Fintype RestP := Fintype.ofFinite _
  let R : RestP × (Hi Qm → BitVec 256) → Prop := fun y => ∀ w ∈ F, wordsH Qm y.1.2.2.2.1 y.2 w = none
  rw [← pr_part (Equiv.refl ((Plant × CtrTab) × (Qm → BitVec 256))) fun x : Plant × CtrTab => ∀ w ∈ F, wordsOf x.1.sr x.2 w = none]
  refine (pr_mono (Q := fun x => R (splitHi x)) fun x hx w hw => (congrFun (words_split x) w).trans (hx w hw)).trans ((pr_equiv splitHi R).le.trans ?_)
  rw [pr_prod]
  exact sum_div_card_le _ _ fun a => (placesOf Qm (Finset.Subset.refl _) a.2.2.2.1 fun _ => 0).fail_law F

theorem prob_pair {A B : Type} [SampleableType A] [SampleableType B] [Fintype A] [Fintype B] [Nonempty B] (P : A × B → Prop) :
    Pr[P | ($ᵗ A : ProbComp A) >>= fun a => ($ᵗ B : ProbComp B) >>= fun b => pure (a, b)] = pr P := by
  rw [pr_prod, probEvent_bind_eq_tsum, tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [probOutput_uniformSample, mul_comm]
  congr 1
  rw [← CapU.pr_unif (A := B)]
  rw [bind_pure_comp, probEvent_map]; rfl

/-- **Lemma 13.** Leaves fail independently, with the probability of the sheet. -/
theorem failLaw_raw : FailLaw (($ᵗ Plant : ProbComp Plant) >>= fun w => ($ᵗ CtrTab : ProbComp CtrTab) >>= fun raw => pure (w, raw)) fun x => failsOf (wordsOf x.1.sr x.2) := fun F => by
  have := finite_plant; have := finite_ctrTab; have := finite_wotsLeaf
  let _ : Fintype Plant := Fintype.ofFinite _
  let _ : Fintype CtrTab := Fintype.ofFinite _
  let _ : Fintype WotsLeaf := Fintype.ofFinite _
  by_cases hF : ∀ x ∈ F, ∃ w, key w = x
  · have e : F = (Finset.univ.filter fun w => key w ∈ F).image key := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => by obtain ⟨w, rfl⟩ := hF x hx; exact ⟨w, hx, rfl⟩, fun ⟨w, hw, e⟩ => e ▸ hw⟩
    rw [prob_pair]
    refine le_trans (pr_mono (Q := fun x : Plant × CtrTab => ∀ w ∈ Finset.univ.filter fun w => key w ∈ F, wordsOf x.1.sr x.2 w = none) fun x hg w hw => mem_failsOf.1 (hg (key w) (Finset.mem_filter.1 hw).2)) ((words_fail (Finset.univ.filter fun w => key w ∈ F)).trans (le_of_eq ?_))
    conv_rhs => rw [e]
    rw [Finset.prod_image fun x _ y _ h => key_inj h]
    exact Finset.prod_congr rfl fun w _ => congrArg ENNReal.ofReal (S2769.Tail.pR_eq w.l.val).symm
  · refine le_trans (le_of_eq (probEvent_eq_zero fun raw _ hg => hF fun x hx => ?_)) bot_le
    obtain ⟨w, e, -⟩ := hg x hx; exact ⟨w, e⟩

/-- Later draws that keep the failed leaves. -/
theorem FailLaw.next {α Env : Type} {σ : ProbComp α} {τ : α → ProbComp Env} {f : α → Set (Fin 4 × Nat)} {fails : Env → Set (Fin 4 × Nat)}
    (h : FailLaw σ f) (hf : ∀ a, ∀ e ∈ support (τ a), fails e = f a) : FailLaw (σ >>= τ) fails := fun F =>
  (probEvent_bind_le_probEvent fun a _ hn => probEvent_eq_zero fun e he hg => hn fun x hx => hf a e he ▸ hg x hx).trans (h F)

end ShrincsGolfCandidate.S2769.Red.PkJ

end

/-!
# Projection to the digest game (`PkJBill.lean`)

`S2795/RedProjHalf.lean`, `RedProjMain.lean` and the end of `RedProjSum.lean` at 2,769. `det_bill` is G3 of `BillDet.lean`.
-/

set_option exponentiation.threshold 1000
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2769.Security (cE covL IsKey keyCost halfCost FailLaw alive ofQ ofQ_add ofQ_mul ofQ_mono HalfBad RootBad histAt histAt_mono covL_mono tape)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm)
open ShrincsGolfCandidate.S2795.Eager
open ShrincsGolfCandidate.S2795.Security.Proj (evalSPMF_bind_congr_support sampleFnD sampleFnD_absorb tab tab_absorb mem_support_tab swap2 HashAbsorbs absorbs_unique absorbs_tableDraw unifFiber mem_support_unifFiber unif_fiber_split_bind probEvent_unifFiber finMsg cnt cnt_eq cnt_congr prob_unifFiber sum_fst Tape coinOf tapeList coinLaw TS TS_absorb coinOf_update fixed_hash exists_union ind_mono)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (finite_bitVec256)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv Core emptyCore ind ind_of ind_of_not ind_le_one probEvent_eq_ev_ind ev_congr_S ev_const ev_const_mul run initSt run_inv inv_init
  sampleList sampleList_length_of_mem detGame_eq_blind ev_cat)
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open ShrincsGolfCandidate.S2795.Security (ev_le_support)
open ShrincsGolfCandidate.S2769.Security (ofQ_nat numbers)

/-- `S2795.Security.someHalf_mono` and `someRoot_mono` for the weighted code (`CodeW.Choice`). -/
private theorem halfKnown_mono {U : Nat} {S T : Set CodeW.Choice} (h : S ⊆ T) {o b : Nat} (H : CodeW.halfKnown U S o b) : CodeW.halfKnown U T o b := fun x hx => by
  have hs : {c ∈ S | CodeW.owner U c 0 ≠ o} ⊆ {c ∈ T | CodeW.owner U c 0 ≠ o} := fun _ a => ⟨h a.1, a.2⟩
  exact CodeW.knownRev_mono hs _ _ (H x hx)
private theorem someHalf_mono {U : Nat} {S T : Set CodeW.Choice} (h : S ⊆ T) : CodeW.someHalf U S → CodeW.someHalf U T :=
  fun ⟨o, ho, b, hb, H⟩ => ⟨o, ho, b, hb, halfKnown_mono h H⟩
private theorem someRoot_mono {U : Nat} {S T : Set CodeW.Choice} (h : S ⊆ T) : CodeW.someRoot U S → CodeW.someRoot U T :=
  fun ⟨o, ho, H⟩ => ⟨o, ho, fun b hb => halfKnown_mono h (H b hb)⟩

theorem halfBad_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) : HalfBad a → HalfBad b := fun ⟨p, H⟩ => ⟨p, someHalf_mono (histAt_mono h p) H⟩
theorem rootBad_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) : RootBad a → RootBad b := fun ⟨p, H⟩ => ⟨p, someRoot_mono (histAt_mono h p) H⟩

theorem surcharge_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) : surcharge a ≤ surcharge b := by
  classical
  unfold surcharge
  refine add_le_add ?_ ?_
  · by_cases h1 : HalfBad a
    · rw [if_pos h1, if_pos (halfBad_mono h h1)]
    · rw [if_neg h1]; exact bot_le
  · by_cases h1 : RootBad a
    · rw [if_pos h1, if_pos (rootBad_mono h h1)]
    · rw [if_neg h1]; exact bot_le

theorem surcharge_eq (a : List GoodDigest) : surcharge a = 1 / 2 * ind (HalfBad a) + ind (RootBad a) := by
  classical
  unfold surcharge ind; split_ifs <;> simp

/-- **Signed digests against `tape`**, for any event that only grows with the signed digests. -/
theorem signed_le_tape {P : Prm Salt GoodDigest} (B : List GoodDigest → Prop) (hB : ∀ a b, (∀ y ∈ a, y ∈ b) → B a → B b)
    (A : Adv Salt Message GoodDigest) (Q : Nat) :
    Pr[fun c => B c.sd | R97.detGame P A Q LIFETIME] ≤ Pr[B | tape P] + Pr[fun c => EARLY_CAPM < c.early.length | R97.detGame P A Q LIFETIME] := by
  have hJ := detGame_eq_blind P A Q LIFETIME EARLY_CAPM
  have hPr : ∀ q : Core Salt Message GoodDigest → Prop, Pr[q | R97.detGame P A Q LIFETIME] =
      expectedValue (sampleList P.dist LIFETIME) fun b => expectedValue (sampleList P.dist EARLY_CAPM) fun e =>
        expectedValue (run P A Q LIFETIME (initSt b e)) fun s => ind (q s.core) := fun q => by
    rw [probEvent_eq_ev_ind, ev_congr_S hJ]
    simp only [expectedValue_bind, expectedValue_pure]
  rw [hPr, hPr, probEvent_eq_ev_ind, tape, ← ev_cat P LIFETIME EARLY_CAPM, ← expectedValue_add]
  refine ev_le_support _ fun b hb => ?_
  rw [← expectedValue_add]
  refine ev_le_support _ fun e he => ?_
  have hbl : b.length = LIFETIME := sampleList_length_of_mem _ _ b hb
  have hel : e.length = EARLY_CAPM := sampleList_length_of_mem _ _ e he
  rw [← ev_const (run P A Q LIFETIME (initSt b e)) (ind (B (b ++ e))), ← expectedValue_add]
  refine ev_le_support _ fun s hs => ?_
  by_cases h1 : B s.core.sd
  · by_cases hK : EARLY_CAPM < s.core.early.length
    · rw [ind_of hK]; exact (ind_le_one _).trans le_add_self
    · obtain ⟨_, hI⟩ := run_inv P b e A Q LIFETIME (initSt b e) (inv_init b e LIFETIME hbl.ge) s hs
      refine le_trans (le_of_eq ?_) le_self_add
      rw [ind_of h1, ind_of (hB _ _ (fun g hg => ?_) h1)]
      rcases hI.core.hsd g hg with hbp | ⟨k, x, m, hek, _⟩
      · refine List.mem_append_left _ ?_
        rw [← hI.hbase]; exact List.mem_append_left _ (List.mem_reverse.mpr hbp)
      · refine List.mem_append_right _ (List.mem_of_getElem? (hI.hval k x m g hek ?_))
        have hk : k < s.core.early.length := (List.getElem?_eq_some_iff.1 hek).1
        rw [hel]; exact lt_of_lt_of_le hk (Nat.le_of_not_lt hK)
  · rw [ind_of_not h1]; exact bot_le

/-- Too many early digests. -/
theorem early_tail {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    Pr[fun c => EARLY_CAPM < c.early.length | R97.detGame P A Q LIFETIME] ≤ ofQ (1 / 2 ^ 367) := by
  obtain ⟨hFM, hqt, -, hQq⟩ := ShrincsGolfCandidate.S2769.DetFMSalt.detFMHyp_salt P hP.line hP.r0 A Q LIFETIME hQ
  refine (ShrincsGolfCandidate.S2769.DetFMSalt.tail_cap_le_salt hFM hqt hQq).trans ?_
  unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le

/-- **Expected surcharge at the end of the digest game.** -/
theorem surcharge_game {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    expectedValue (R97.detGame P A Q LIFETIME) (fun c => surcharge c.sd) ≤ Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P] + ofQ (1 / 2 ^ 366) := by
  simp only [surcharge_eq]
  rw [expectedValue_add, ev_const_mul, ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  have h1 := (signed_le_tape HalfBad (fun _ _ => halfBad_mono) A Q).trans (add_le_add (le_refl (Pr[HalfBad | tape P])) (early_tail hP A hQ))
  have h2 := (signed_le_tape RootBad (fun _ _ => rootBad_mono) A Q).trans (add_le_add (le_refl (Pr[RootBad | tape P])) (early_tail hP A hQ))
  have h3 : (ofQ (1 / 2 ^ 366) : ℝ≥0∞) = ofQ (1 / 2 ^ 367) + ofQ (1 / 2 ^ 367) := by rw [← ofQ_add (by positivity) (by positivity)]; norm_num
  have h4 : (1 / 2 : ℝ≥0∞) ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
  calc _ ≤ 1 / 2 * (Pr[HalfBad | tape P] + ofQ (1 / 2 ^ 367)) + (Pr[RootBad | tape P] + ofQ (1 / 2 ^ 367)) := by gcongr
    _ = Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P] + (1 / 2 * ofQ (1 / 2 ^ 367) + ofQ (1 / 2 ^ 367)) := by
      generalize ofQ (1 / 2 ^ 367) = x; simp only [div_eq_mul_inv, one_mul]; ring
    _ ≤ _ := by rw [h3]; exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_left' h4) le_rfl)

/-- **Surcharge of `Q` calls**: `Q * halfCost`, and `2^-366` for too many early digests. -/
theorem surcharge_total {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    Q * (cE * expectedValue (R97.detGame P A Q LIFETIME) (fun c => surcharge c.sd)) ≤ Q * halfCost P + ofQ (1 / 2 ^ 366) := by
  obtain ⟨-, -, -, -, n5, n6, -⟩ := numbers
  have hc : (Q : ℝ≥0∞) * cE ≤ 1 := by
    have h1 : ofQ 1 = 1 := by unfold ofQ; simp
    rw [← ofQ_nat Q, ← h1]; unfold cE; rw [← ofQ_mul (by positivity)]
    refine ofQ_mono (le_trans ?_ n6)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQ) n5
  calc _ ≤ Q * (cE * (Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P] + ofQ (1 / 2 ^ 366))) := by gcongr; exact surcharge_game hP A hQ
    _ = Q * halfCost P + Q * cE * ofQ (1 / 2 ^ 366) := by unfold halfCost; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' hc)

structure PEnv where
  w : Plant
  raw : CtrTab
  g : Hash
  fib : FibTab
  tp : Tape

/-- The digest game of the key. -/
noncomputable def PEnv.P (e : PEnv) : Prm Salt GoodDigest := decPrm (dK e.w e.raw)
/-- The forger in it. -/
noncomputable def PEnv.A (adv : Adversary Sizes69) (e : PEnv) : Adv Salt Message GoodDigest := player e.w e.raw e.g e.fib e.tp (prog adv e.w) 0 ⟨[], [], []⟩

noncomputable def penv (D : Finset Query) (adv : Adversary Sizes69) : ProbComp PEnv := do
  let w ← $ᵗ Plant
  let raw ← $ᵗ CtrTab
  let g ← tableDraw D
  let fib ← SF (dK w raw)
  let tp ← TS (cb (prog adv w))
  return ⟨w, raw, extend D ∅ g, fib, tp⟩

/-- **Failed leaves of the key.** -/
theorem failLaw_penv (D : Finset Query) (adv : Adversary Sizes69) : FailLaw (penv D adv) fun e => failsOf (wordsOf e.w.sr e.raw) := by
  have h := FailLaw.next (τ := fun x : Plant × CtrTab => tableDraw D >>= fun g => SF (dK x.1 x.2) >>= fun fib => TS (cb (prog adv x.1)) >>= fun tp =>
    pure (PEnv.mk x.1 x.2 (extend D ∅ g) fib tp)) (fails := fun e => failsOf (wordsOf e.w.sr e.raw)) failLaw_raw fun x e he => by
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at he
      obtain ⟨g, -, fib, -, tp, -, rfl⟩ := he; rfl
  simp only [bind_assoc, pure_bind] at h
  exact h

/-- **`IsKey` for the real signer.** -/
theorem isKey_penv (e : PEnv) : IsKey (alive (failsOf (wordsOf e.w.sr e.raw))) e.P := isKey_decKey (fun _ => Nat.mod_lt _ (by decide)) fun _ => mem_alive

/-- One set of queries for all keys. -/
theorem exists_domain (Q : ℕ) (adv : Adversary Sizes69) : ∃ D : Finset Query, ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D := by
  have := finite_wotsLeaf; have := finite_bitVec256; have : Finite Message := finite_bitVec256
  obtain ⟨D, h⟩ := exists_union fun x : Plant × MsgTab × CtrTab => footprint (detGame x.1 x.2.1 x.2.2 Q adv)
  exact ⟨D, fun w pm raw => h (w, pm, raw)⟩

/-- **Projection.** If `F` of the detached game is at most `F'` of the digest game whenever the two runs are in step, then so are the means. -/
theorem proj {Q : ℕ} {adv : Adversary Sizes69} {D : Finset Query} (hD : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D)
    (F : Plant → CtrTab → DetSt → ℝ≥0∞) (F' : Core Salt Message GoodDigest × ℕ → ℝ≥0∞) (hF' : ∀ c b n, F' ({ c with otherBad := b }, n) = F' (c, n))
    (hF : ∀ w pm raw T st c n, J w pm raw T st c → st.checks.length ≤ n → F w raw st ≤ F' (c, n)) :
    expectedValue (detExp Q adv) (fun x => F x.1 x.2.1 x.2.2) ≤ expectedValue (penv D adv) fun e => expectedValue (detGameO e.P (e.A adv) Q LIFETIME) F' := by
  unfold detExp penv
  simp only [expectedValue_bind, expectedValue_pure]
  refine expectedValue_mono _ fun w => ?_
  rw [S2795.Red.Gen.ev_swap]
  refine expectedValue_mono _ fun raw => ?_
  simp only [fun pm => det_law w pm raw Q adv D (hD w pm raw)]
  rw [S2795.Red.Gen.ev_swap]
  refine expectedValue_mono _ fun g => ?_
  rw [S2795.Red.Gen.ev_swap]
  refine ev_le_support _ fun fib hfib => ?_
  simp only [PEnv.P, PEnv.A, game_law _ _ _ _ F' hF']
  simp only [S2795.Red.Gen.ev_swap (ST (dK w raw)) (TS _)]
  rw [S2795.Red.Gen.ev_swap]
  refine expectedValue_mono _ fun tp => expectedValue_mono _ fun pm => ev_le_support _ fun T hT => ?_
  have h1 := mergeH_hMsg (extend D ∅ g) fib T
  obtain ⟨j, hn⟩ := lock (pm := pm) (g := extend D ∅ g) tp (fun r m => by rw [h1]; exact dec_fib _ hfib hT r m) h1 (fun q hq => mergeH_other _ _ _ hq)
    (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩ emptyCore J.empty
  exact hF _ _ _ _ _ _ _ j (hn.trans_eq (Nat.zero_add _))

/-! ### The bill -/

/-- **The digest bill of the detached game.** -/
theorem digest_bill {Q : ℕ} (hQ : Q ≤ 2 ^ 127) {adv : Adversary Sizes69} {D : Finset Query} (hD : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D) :
    Pr[fun x => HWin x.1 x.2.1 x.2.2 | detExp Q adv] + cE * expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) +
        Q * (cE * expectedValue (detExp Q adv) fun x => surcharge x.2.2.sd) ≤
      expectedValue (penv D adv) (fun e => keyCost e.P (e.A adv) Q) + ofQ (1 / 2 ^ 366) := by
  have a1 := proj hD (fun w raw st => ind (HWin w raw st)) (fun p => ind (detBadH covL p.1)) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ j _ => ind_mono j.win
  have a2 := proj hD (fun _ _ st => (st.checks.length : ℝ≥0∞)) (fun p => (p.2 : ℝ≥0∞)) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ _ h => by exact_mod_cast h
  have a3 := proj hD (fun _ _ st => surcharge st.sd) (fun p => surcharge p.1.sd) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ j _ => surcharge_mono j.sd
  rw [probEvent_eq_ev_ind]
  refine (add_le_add (add_le_add a1 (mul_le_mul' le_rfl a2)) (mul_le_mul' le_rfl (mul_le_mul' le_rfl a3))).trans ?_
  rw [← R97.ev_const_mul, ← expectedValue_add, ← R97.ev_const_mul, ← R97.ev_const_mul, ← expectedValue_add,
    ← R97.ev_const (penv D adv) (ofQ (1 / 2 ^ 366)), ← expectedValue_add]
  refine expectedValue_mono _ fun e => ?_
  have hG : ∀ f : Core Salt Message GoodDigest → ℝ≥0∞, expectedValue (detGameO e.P (e.A adv) Q LIFETIME) (fun p => f p.1) =
      expectedValue (R97.detGame e.P (e.A adv) Q LIFETIME) f := fun f => by
    rw [detGame_eq_detGameO]; simp only [expectedValue_bind, expectedValue_pure]
  rw [hG fun c => ind (detBadH covL c), hG fun c => surcharge c.sd, ← probEvent_eq_ev_ind]
  unfold keyCost r97Cost
  rw [add_assoc _ ((Q : ℝ≥0∞) * halfCost e.P)]
  exact add_le_add le_rfl (surcharge_total (isKey_penv e) (e.A adv) hQ)

/-- **Calls are paid when they are made.** -/
theorem checks_le {Q : ℕ} {adv : Adversary Sizes69} {D : Finset Query} (hD : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D) :
    expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) ≤
      cE * expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) + Q * (cE * expectedValue (detExp Q adv) fun x => surcharge x.2.2.sd) := by
  rw [← R97.ev_const_mul, ← R97.ev_const_mul, ← R97.ev_const_mul, ← expectedValue_add]
  unfold detExp
  simp only [expectedValue_bind, expectedValue_pure]
  refine expectedValue_mono _ fun w => expectedValue_mono _ fun pm => expectedValue_mono _ fun raw => ?_
  rw [det_law w pm raw Q adv D (hD w pm raw), det_law w pm raw Q adv D (hD w pm raw)]
  refine expectedValue_mono _ fun g => expectedValue_mono _ fun fib => expectedValue_mono _ fun T => expectedValue_mono _ fun tp => ?_
  obtain ⟨h1, h2⟩ := Kept.run w pm raw (mergeH (extend D ∅ g) fib T) tp (prog adv w) 0 0 Q LIFETIME ⟨[], [], []⟩ ⟨Nat.le_refl _, fun _ h => by cases h⟩
  generalize runV w pm raw _ tp (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩ = st at h1 h2 ⊢
  have e := List.sum_le_card_nsmul (st.checks.map fun ch => cE + cE * surcharge ch.1) (cE + cE * surcharge st.sd) fun x hx => by
    obtain ⟨ch, hc, rfl⟩ := List.mem_map.1 hx
    exact add_le_add le_rfl (mul_le_mul' le_rfl (surcharge_mono (h2 ch hc)))
  refine e.trans ?_
  rw [List.length_map, nsmul_eq_mul, mul_add, mul_comm _ cE]
  refine add_le_add le_rfl (mul_le_mul' ?_ le_rfl)
  rw [Nat.zero_add] at h1; exact_mod_cast h1

/-- G3. **Projection to the digest game**: covered digests, and the sum of the charges. -/
theorem det_bill (adv : Adversary Sizes69) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
      (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest), FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun x => HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
          expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) ≤
        expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 366) := by
  obtain ⟨D, hD⟩ := exists_domain Q adv
  refine ⟨PEnv, penv D adv, fun e => failsOf (wordsOf e.w.sr e.raw), PEnv.P, PEnv.A adv, failLaw_penv D adv, isKey_penv, (add_le_add le_rfl (checks_le hD)).trans ?_⟩
  rw [← add_assoc]; exact digest_bill hQ hD

end ShrincsGolfCandidate.S2769.Red.PkJ
