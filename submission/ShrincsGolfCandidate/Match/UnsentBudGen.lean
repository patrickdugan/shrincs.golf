import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.Match.UnsentBudFail
import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.BudVNum
import ShrincsGolfCandidate.S2795.BudVSearch

section
/-! Counter search and keygen rate. The signing moment is in `BudNum.lean`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Match2769
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Sheet (FS slot ZR)
open ShrincsGolfCandidate.S2795.Budgets (zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mul qE_mono pow_grid)
open scoped ENNReal

def Sr (l : Nat) : ℚ := SrN l / 10^10
/-- `Sheet.Sr_ok`; `Sheet.ZR` and `BudVNum.zSign_le` hold for every design. -/
theorem Sr_ok : ∀ l < 4, let x : ℚ := (KH * NS l : Nat) / 2^144; 0 < 1 - ZR * (1 - x) ∧ ZR * x ≤ Sr l * (1 - ZR * (1 - x)) ∧ x ≤ 1 := by decide +kernel

/-- Rate of the keygen budget. -/
noncomputable def zKey : ℝ≥0∞ := (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_KEYGEN)
end Match2769
end

/-!
# Signing with unsent counters: what the budget assumes (`UnsentBudGen.lean`)

**2,762 model**, except `signAttemptS_flat` (the signer of 2,760); the budget of 2,760 is `UnsentBud60Gen.lean` and the files above it.
The signer is `Bud.signIdealS S U` (`BudGen.lean`): `S` searches the top tree and the few-time tops, `U` trees 0 to 2, joint with the message calls of the leaf above, and returns the answer
of the accepted pair. With `searchM` and `askU fullU` it is the scheme. **All hypotheses are here**: `Nums` holds the numbers of the cost tables, `Tables` what the tables prove, `SearchCosts`
what the signer needs of `S` and `U` (`costs_of`: from `Tables`, `LinkS` and `LinkU`), and `Sheet` the arithmetic of the signing moment.
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun
  roRun_preserves_fresh zSign one_le_zSign footprint tableDraw extend)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div zSign_le one_sub_pow_le pr_unif two256)
open ShrincsGolfCandidate.S2795.Sheet (FS slot ZR)
open Match2769 (tree npos Z Z1 Z3 acc)
open scoped BigOperators ENNReal

/-! ### The programs -/

/-- `Bud.signAttemptS`, written out: the sibling leaf of layer 0, the few-time top with its offers, then trees 0 to 2 and layer 3. -/
theorem signAttemptS_flat (S : SearchFn) (U : WordFn) (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : GoodDigest) : signAttemptS S U seed t3 r gd = (do
    let s0 ← sibM seed t3 gd.pos 0
    match ← ftsOfferU U seed gd s0.nd with
    | none => pure (.inl 0)
    | some (f, d0) => do
      let s1 ← sibM seed t3 gd.pos 1
      match ← signTreeS U seed gd.pos 0 0 s0 s1 d0 with
      | .inl c => pure (.inl c)
      | .inr (o0, d1) => do
        let s2 ← sibM seed t3 gd.pos 2
        match ← signTreeS U seed gd.pos 1 0 s1 s2 d1 with
        | .inl c => pure (.inl c)
        | .inr (o1, d2) => do
          let s3 ← sibM seed t3 gd.pos 3
          match ← signTreeS U seed gd.pos 2 0 s2 s3 d2 with
          | .inl c => pure (.inl c)
          | .inr (o2, d3) => do
            let o3 ← signTopM seed t3 gd.pos d3
            pure (.inr (encodeSig (mkSig r gd.pos f fun l => [o0, o1, o2, o3].getD l o3)))) := by
  simp only [signAttemptS, signRestS, bind_assoc, pure_bind]
  refine bind_congr fun s0 => bind_congr fun f => ?_
  rcases f with _ | ⟨f, d0⟩
  · rfl
  simp only [bind_assoc]
  refine bind_congr fun s1 => bind_congr fun x => ?_
  rcases x with c | ⟨o0, d1⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun s2 => bind_congr fun x => ?_
  rcases x with c | ⟨o1, d2⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun s3 => bind_congr fun x => ?_
  rcases x with c | ⟨o2, d3⟩
  · simp only [pure_bind]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun o3 => ?_
  congr 5

/-! ### Answers -/

/-- Share of message answers that the signer takes. -/
def hit (l : Nat) : ℚ := (K_HIT_144 * N_SKIP l : Nat) / 2 ^ 144
theorem hit_nn (l : Nat) : 0 ≤ hit l := by unfold hit; positivity
theorem hit_le {l : Nat} (hl : l < 4) : hit l ≤ 1 := by revert l; decide +kernel

theorem pr_good {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) :
    Pr[fun u => ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (hit l) := by
  classical
  rw [pr_unif, card_target hl ht (fun v => skipOK l v = true), ranks_skip hl, two256, hit]
  have h := qE_div (K_HIT_144 * N_SKIP l) (b := 2 ^ 144) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

theorem pr_miss {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) :
    Pr[fun u => ¬ ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (1 - hit l) := by
  classical
  rw [ShrincsGolfCandidate.S2795.Budgets.probEvent_not_uniform, pr_good hl ht]
  refine (ENNReal.eq_sub_of_add_eq (by unfold qE; exact ENNReal.ofReal_ne_top) ?_).symm
  rw [← qE_add (sub_nonneg.mpr (hit_le hl)) (hit_nn l), sub_add_cancel, qE_one]

theorem accU_iff (l t : Nat) (u : BitVec 256) : accU (skipOK l) l t u = true ↔ ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true := by
  change Option.any _ _ = true ↔ _; rw [Option.any_eq_true]
theorem rho_hit {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) : Red.Leak.rho (accU (skipOK l) l t) = qE (1 - hit l) := by
  rw [← pr_miss hl ht, Red.Leak.rho]
  refine probEvent_ext fun u _ => ?_
  rw [← accU_iff, Bool.not_eq_true]

/-! ### Hypotheses -/

/-- Numbers of the cost tables. `X`, `XK`, `F s`: calls of a first search of the top tree (signing and keygen rate) and of a few-time top with `2^(4+s)` owners, beyond one call per
node. `Y l`: the same for the joint search of tree `l`, with its message calls. `φ l`: chance that it finds nothing. -/
structure Nums where
  X : Nat
  XK : Nat
  F : Nat → Nat
  Y : Nat → Nat
  φ : Nat → ℚ

/-- Hard cap of the joint search in tree `l`, below `TIMES`: `times_ok`. -/
def capU (l : Nat) : Nat := mTop l + (htShape l).hard
theorem capU_le : ∀ l < 3, capU l ≤ Red.TIMES := Red.Leak.times_ok

/-- **Cost of a first search**: no call of the tree is known, and `E[z^calls] ≤ z^x`. -/
def SearchCostS {β : Type} (S : Ctx → Tr → Nat → OracleComp HashSpec β) (z : ℝ≥0∞) (c : Ctx) (t : Tr) (k x : Nat) : Prop :=
  ∀ ch : RCache, (∀ k' i n a b, ch (c.ask k' i n a b) = none) → V z (S c t k) ch ≤ z ^ x

/-- Moments of the searches of the signer. -/
structure Tables (S : SearchFn) (U : WordFn) (N : Nums) : Prop where
  top : ∀ nds, SearchCostS S zSign (htCtx 3 0 nds) (htShape 3) (htHeight 3) ((htN 3 - 2) + N.X)
  fts : ∀ s < 3, ∀ pos < 2 ^ 40, ∀ tops, SearchCostS S zSign (ftsCtx pos tops) (ftsShape (4 + s)) (4 + s) ((2 * 2 ^ (4 + s) - 2) + N.F s)
  joint : ∀ l < 3, ∀ p nds, ∀ cr < htCarryT (l + 1),
    SearchCostS (fun c => U c (accU (skipOK (l + 1)) (l + 1) cr)) zSign (upOf p l nds) (htShape l) (htHeight l) ((htN l - 2) + N.Y l + 1)

/-- Everything that the signer needs of its searches: moments, own calls only, hard caps, failure. -/
structure SearchCosts (S : SearchFn) (U : WordFn) (N : Nums) : Prop extends Tables S U N where
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ t k, OnlyQueries P (S c t k)
  onlyU : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  hard : ∀ h, ∀ s < 3, ∀ pos tops, compBlocks h (S (ftsCtx pos tops) (ftsShape (4 + s)) (4 + s)) ≤ (ftsShape (4 + s)).hard
  hardU : ∀ h, ∀ l < 3, ∀ p nds A, compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ capU l + 1
  fail : ∀ l < 3, ∀ p nds, ∀ cr < htCarryT (l + 1), ∀ ch : RCache, (∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) →
    Pr[fun x => x.1 = none | roRun (U (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) ch] ≤ qE (N.φ l)

/-- Own calls only, read on one hash. -/
theorem asked_only {α : Type} {P : Query → Prop} (h : Hash) (p : OracleComp HashSpec α) : OnlyQueries P p → ∀ q ∈ asked h p, P q := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ q hq => absurd hq List.not_mem_nil
  | query_bind q k ih =>
    intro hp r hr
    obtain ⟨h1, h2⟩ : P q ∧ ∀ u, OnlyQueries P (k u) := hp
    rcases List.mem_cons.1 (show r ∈ q :: asked h (k (h q)) from hr) with rfl | hr
    exacts [h1, ih (h q) (h2 _) r hr]

theorem one_up (p : HTPos) (l : Nat) (nds : List Node) : One (upOf p l nds) := fun k i n a b => by
  change Query.blocks (if k = htHeight l then _ else _) = 1
  split_ifs
  · exact blocks_wireHWots _ _ _ _ _ _
  · exact one_ht l _ nds k i n a b

/-- The joint search of the signer has the hard cap. -/
theorem full_hard (h : Hash) {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) (A : Judge) : compBlocks h (fullU (upOf p l nds) A (htShape l) (htHeight l)) ≤ capU l := by
  have e : compBlocks h (fullU (upOf p l nds) A (htShape l) (htHeight l)) = (asked h (fullU (upOf p l nds) A (htShape l) (htHeight l))).length := by
    rw [Signer.compBlocks_asked, List.map_congr_left (g := fun _ => 1) (asked_only h _ (only_full (P := fun q => q.blocks = 1) (one_up p l nds) A _ _))]
    simp
  rw [e, capU]
  obtain ⟨b, tl, tr, hj⟩ := Red.Leak.shape_eq l hl
  rw [hj]
  exact Signer.fullU_calls h _ A b (mTop l) tl tr _

/-- **What a joint search must satisfy** to replace `fullU`, in the trees of the signer: the result of `fullU` with the answer of the accepted pair, only calls of its context, the hard cap. -/
structure LinkU (U : WordFn) : Prop where
  same : ∀ h, ∀ l < 3, ∀ p nds A, evalWithAnswerFn h (U (upOf p l nds) A (htShape l) (htHeight l)) = evalWithAnswerFn h (askU fullU (upOf p l nds) A (htShape l) (htHeight l))
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  hard : ∀ h, ∀ l < 3, ∀ p nds A, compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ capU l + 1

/-- What a search must satisfy to replace `searchM`: only calls of its context, the hard cap. -/
structure LinkS (S : SearchFn) : Prop where
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ t k, OnlyQueries P (S c t k)
  hard : ∀ h, ∀ s < 3, ∀ pos tops, compBlocks h (S (ftsCtx pos tops) (ftsShape (4 + s)) (4 + s)) ≤ (ftsShape (4 + s)).hard

theorem link_searchM : LinkS searchM := ⟨only_search, fun h _ _ _ _ => cost_search h (one_fts _ _) _ _⟩

theorem none_ask (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : evalWithAnswerFn h (askU fullU c A t k) = none ↔ evalWithAnswerFn h (fullU c A t k) = none := by
  unfold askU
  rw [evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => simp
  | some q => simp [evalWithAnswerFn_bind]

theorem link_askU : LinkU (askU fullU) where
  same _ _ _ _ _ _ := rfl
  only hc A t k := onlyQueries_bind (only_full hc A t k) fun o => by
    cases o with
    | none => exact onlyQueries_pure _ _
    | some q => exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc ..)) fun _ => onlyQueries_pure _ _
  hard h l hl p nds A := by
    unfold askU
    rw [compBlocks_bind]
    refine Nat.add_le_add (full_hard h hl p nds A) ?_
    cases evalWithAnswerFn h (fullU (upOf p l nds) A (htShape l) (htHeight l)) with
    | none => exact Nat.zero_le _
    | some q =>
      dsimp only
      rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
      exact (one_up p l nds ..).le

/-- Programs that fail on the same hashes fail with the same chance, from any cache. -/
theorem none_congr {β β' : Type} {p : OracleComp HashSpec (Option β)} {p' : OracleComp HashSpec (Option β')} (e : ∀ h, evalWithAnswerFn h p = none ↔ evalWithAnswerFn h p' = none) (c : RCache) :
    Pr[fun x => x.1 = none | roRun p c] = Pr[fun x => x.1 = none | roRun p' c] := by
  classical
  have key : ∀ {β : Type} (p : OracleComp HashSpec (Option β)) (Q : Finset Query), footprint p ⊆ Q →
      Pr[fun x => x.1 = none | roRun p c] = expectedValue (tableDraw Q) fun t => if evalWithAnswerFn (extend Q c t) p = none then 1 else 0 := fun p Q hQ => by
    rw [← Signer.ev_run p Q hQ c fun r => if r = none then 1 else 0, probEvent_eq_tsum_ite]
    unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  rw [key p (footprint p ∪ footprint p') Finset.subset_union_left, key p' (footprint p ∪ footprint p') Finset.subset_union_right]
  simp only [e]

/-- **The moments are enough.** `hφ` is arithmetic: short lists, twins or 14 refused words (`Signer.eU`), or `mTop l` rejected pairs. -/
theorem costs_of {N : Nums} {S : SearchFn} {U : WordFn} (hS : LinkS S) (hU : LinkU U) (T : Tables S U N)
    (hφ : ∀ l < 3, ENNReal.ofReal (Signer.eU l) + qE (1 - hit (l + 1)) ^ mTop l ≤ qE (N.φ l)) : SearchCosts S U N where
  toTables := T
  only := hS.only
  onlyU := hU.only
  hard := hS.hard
  hardU := hU.hard
  fail l hl p nds cr hcr ch h0 := by
    have := none_le p hl nds hcr h0 fun h => asked_only h _ (only_full h0 _ _ _)
    rw [rho_hit (by omega) hcr] at this
    rw [none_congr (p' := fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) (fun h => by rw [hU.same h l hl]; exact none_ask h _ _ _ _) ch]
    exact this.trans (hφ l hl)

/-- **Arithmetic of the signing moment.** Powers of `zSign`, rounded up: `top` the top tree, `fs s` and `fo` the few-time part (`fo`: searched again, hard cap `HF`), `sb` the sibling leaf
of layer 0, `ct` all its counters, `op` the opening of layer 3. `tr l`: sibling leaf of layer `l + 1`, other leaves of tree `l`, joint search, extra call; `hd l`: the same with the hard
cap. `sr`: counter search of layer 0, `sk`: its skipped words. `k 0 + k 1 * X` bounds one attempt with `X` after a failure, `k 2 + k 3 * X` one below an old leaf of layer 1, `k 4` the mean
few-time part. `u j`: potential after `j` rejected positions. -/
structure Sheet (N : Nums) where
  (HF sk : Nat) (top fo sb ct op sr : ℚ) (fs tr hd k u : Nat → ℚ)
  HF_ok : ∀ s < 3, (ftsShape (4 + s)).hard ≤ HF
  top_le : zSign ^ (tree 3 + N.X) ≤ qE top
  fs_le : ∀ s < 3, zSign ^ (FS (2 ^ (4 + s)) + 1 + N.F s) ≤ qE (fs s)
  fo_le : zSign ^ (FS 64 + 1 + HF) ≤ qE fo
  sb_le : zSign ^ sibC 0 ≤ qE sb
  ct_le : zSign ^ htMaxCtr 0 ≤ qE ct
  op_le : zSign ^ opC ≤ qE op
  tr_le : ∀ l < 3, zSign ^ (sibC (l + 1) + (lvsC l + ((htN l - 2) + N.Y l + 1))) ≤ qE (tr l)
  hd_le : ∀ l < 3, zSign ^ (sibC (l + 1) + (lvsC l + (capU l + 1))) ≤ qE (hd l)
  sr_ok : ZR * (hit 0 + (1 - hit 0) * sr) ≤ sr
  sk_ok : (N_HTX 0 - N_SKIP 0) * 10 ^ 7 ≤ sk * N_HTX 0
  miss : 2 * htB 0 * 6931471808 * (2 ^ 144) ^ 2 ≤ (2 * (K_HIT_144 * N_SKIP 0) * 2 ^ 144 + (K_HIT_144 * N_SKIP 0) ^ 2) * htMaxCtr 0 * 10000000000
  one : 1 ≤ sb ∧ 1 ≤ ct ∧ 1 ≤ op ∧ 1 ≤ sr ∧ 0 ≤ top ∧ 0 ≤ fo
  one' : ∀ l < 3, 1 ≤ tr l ∧ 1 ≤ hd l ∧ 0 ≤ N.φ l ∧ 0 ≤ fs l
  k_nn : ∀ i < 5, 0 ≤ k i
  k0 : sb * (sr * (tr 0 * (tr 1 * (tr 2 * op)))) ≤ k 0
  k1 : sb * (sr * (tr 0 * (tr 1 * (hd 2 * N.φ 2) + hd 1 * N.φ 1) + hd 0 * N.φ 0) + ct * (1 / 2 ^ htB 0 + (sk / 10 ^ 7) ^ (SKIP_K + 1))) ≤ k 1
  k2 : sb * (ct * (hd 0 * (tr 1 * (tr 2 * op)))) ≤ k 2
  k3 : sb * (ct * (hd 0 * (tr 1 * (hd 2 * N.φ 2) + hd 1 * N.φ 1 + 1) + 1)) ≤ k 3
  k4 : (npos 0 * slot 0 : Nat) / (Z : ℚ) * fs 0 + (npos 1 * slot 1 : Nat) / (Z : ℚ) * fs 1 + (npos 2 * slot 2 : Nat) / (Z : ℚ) * fs 2 ≤ k 4
  u_one : ∀ j ≤ REJ_CAP + 1, 1 ≤ u j
  level : ∀ j ≤ REJ_CAP, ZR * ((1 - acc) * u j + acc * ((j * (6 / Z3) : ℚ) * u j + k 4 * (k 0 + k 1 * u (j + 1)) +
    (j * (6 / Z3) * (6 / Z1) / 512 : ℚ) * (fo * (k 2 + k 3 * u (j + 1))))) ≤ u j
  moment : top * ZR * u 0 ≤ 2 ^ 16

end ShrincsGolfCandidate.S2769.BudU
