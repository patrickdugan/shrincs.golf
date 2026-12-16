import ComparisonQueryRate

/-!
# Lazy Detached Simulator, Per-Query Martingale Billing, and Deterministic Coupling (`ComparisonLazy.lean`)

Lightweight module (imports only `ComparisonQueryRate`, RSS ~3.35 GiB under `-M3750`).

Defines:
- `LazyOracle spec`: abstract exposed search-answer and signing-reply oracle over `IdealTab`
- `exposed1Ans`, `postCtrAns`, `lazyAns`: lazy query responder consistent with `SeenEq`
- `LScript Out`, `InDom D`, `lazyRun`, `lazyBad`, `realRun`
- `GSeen D asked g0`: background-oracle equivalence relation + `unif_g_empty`, `unif_g_split`
- `lazy_bill_rec`, `lazy_bill_ideal`, `lazy_bill_htab`: exact martingale union bound (zero
  stopping-time deficit, two-sided `HTab ↔ IdealTab` transfer factor `K_BIAS^2`)
- `AgreesAll`, `lazy_coupled`: exact step-by-step coupling between `lazyRun` and `realRun`
  plus complete avoidance of `SaltHit1`, `FtsEarlyHit`, `FtsCollHit`, `HtEarlyHit`,
  `HtCollHit`, and `HtCtrCollHit` at the final signing history `final_sd`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure
  (histAt onPath cut known knownRev covered covL histAt_mono cut_mono path_mono known_step)
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (VT grpLeaves grpCoefs nGrps startOf P_F)
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw tableSampler)
open ShrincsGolfCandidate.S2795.Red (finite_bitVec256)
open ShrincsGolfCandidate.S2795.Red.Gen
  (unif unif_tower eval prob_unif prob_unif_eq probFailure_unif call ev_unif_true ev_swap ev_prod)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 2048

attribute [local irreducible] treeShape leafList srchCap encode packHT packFts wire

section

/-! ### 0. Classical Branching & Indicator Helpers -/

/-- Classical `dite` avoiding accidental `Fintype.decidableExistsFintype` synthesis. -/
noncomputable def cif {α : Type} (P : Prop) (t : P → α) (f : ¬ P → α) : α :=
  @dite α P (Classical.propDecidable P) t f

theorem cif_pos {α : Type} {P : Prop} (h : P) (t : P → α) (f : ¬ P → α) :
    cif P t f = t h := dif_pos h

theorem cif_neg {α : Type} {P : Prop} (h : ¬ P) (t : P → α) (f : ¬ P → α) :
    cif P t f = f h := dif_neg h

noncomputable def indP (P : Prop) : ℝ≥0∞ := cif P (fun _ => 1) (fun _ => 0)

theorem indP_mono {P Q : Prop} (h : P → Q) : indP P ≤ indP Q := by
  unfold indP
  rcases Classical.em P with hp | hp
  · rw [cif_pos hp, cif_pos (h hp)]
  · rw [cif_neg hp]; exact zero_le

theorem indP_or_le (P Q : Prop) : indP (P ∨ Q) ≤ indP P + indP Q := by
  unfold indP
  rcases Classical.em P with hp | hp
  · rw [cif_pos (Or.inl hp), cif_pos hp]; exact le_self_add
  · rcases Classical.em Q with hq | hq
    · rw [cif_pos (Or.inr hq), cif_pos hq]; exact le_add_self
    · rw [cif_neg (by tauto)]; exact zero_le

theorem indP_false : indP False = 0 := by rw [indP, cif_neg id]

theorem ev_indP_eq_prob {α : Type} (m : ProbComp α) (P : α → Prop) :
    expectedValue m (fun x => indP (P x)) = Pr[P | m] := by
  classical
  rw [expectedValue_def, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  rcases Classical.em (P x) with hx | hx
  · rw [indP, cif_pos hx, if_pos hx, mul_one]
  · rw [indP, cif_neg hx, if_neg hx, mul_zero]

private theorem ev_zero {α : Type} (m : ProbComp α) :
    expectedValue m (fun _ => (0 : ℝ≥0∞)) = 0 := by
  simp [expectedValue_def]

private theorem ev_const_mul' {α : Type} (m : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    c * expectedValue m f = expectedValue m (fun x => c * f x) := by
  simp [expectedValue_def, ← ENNReal.tsum_mul_left, mul_left_comm]

private theorem ev_const_val {α : Type} (m : ProbComp α) (hf : Pr[⊥ | m] = 0) (c : ℝ≥0∞) :
    expectedValue m (fun _ => c) = c := by
  have h1 : expectedValue m (fun _ => (1 : ℝ≥0∞)) = 1 := by
    rw [expectedValue_def]
    simp only [mul_one, tsum_probOutput_eq_sub, hf, tsub_zero]
  calc expectedValue m (fun _ => c)
      = expectedValue m (fun _ => c * 1) := by simp
    _ = c * expectedValue m (fun _ => 1) := (ev_const_mul' m c _).symm
    _ = c := by rw [h1, mul_one]

/-! ### 1. Abstract Lazy Oracle & Exposed Query Responders -/

structure LazyOracle (spec : IdealSpec) where
  srchAns : IdealTab → (l : Fin 4) → Fin (treeCount l.val) → Query → Option Answer
  srchAns_some_iff : ∀ ic l tr q, (srchAns ic l tr q).isSome ↔ q ∈ spec.srchQ ic l tr
  srchAns_dep : ∀ ic ic' l tr,
    (∀ i : Fin (N l.val), ic.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.1 ⟨l, tr, i⟩) →
    (∀ hl : l.val < 3, sibLeafUp (ofIdeal ic) l hl tr = sibLeafUp (ofIdeal ic') l hl tr) →
    (∀ i : Fin (srchCap l.val), ic.2.2.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.2.2.1 ⟨l, tr, i⟩) →
    ∀ q, srchAns ic l tr q = srchAns ic' l tr q
  replyOpt : IdealTab → Nonce → Digest → Option Sig
  replyOpt_seenEq : ∀ sd askedG ω0 ω x d,
    d ∈ sd → SeenEq spec sd askedG ω0 ω →
    replyOpt ω.2.2 x d = replyOpt ω0.2.2 x d

/-- Case-1 exposed planted query responder: answers every planted query whose location
and value are already completely determined by `SeenEq spec sd askedG`. -/
noncomputable def exposed1Ans (spec : IdealSpec)
    (srchAns : IdealTab → (l : Fin 4) → Fin (treeCount l.val) → Query → Option Answer)
    (sd : List Digest) (ic : IdealTab) (q : Query) : Option Answer :=
  let c := ofIdeal ic
  let S := spec.S ic
  let tag := q.2.toNat % 256
  if tag = 64 then
    cif (∃ k : FtsKey, KeyExposedFts sd k ∧
          q = asQuery (wire k.site (ftsArgs 0 c k).1 (ftsArgs 0 c k).2))
      (fun h => some (ic.2.1 h.choose)) (fun _ => none)
  else if tag = 5 then
    cif (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
          KeyExposedHt S sd (.chain ⟨lf, ci, st⟩) ∧
          q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
            (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds c lf) (chainInput c lf ci st)))
      (fun h => some (ic.2.2.1 ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩))
      (fun _ => none)
  else if tag = 6 then
    cif (∃ lf : LeafIdx, LeafSigned sd lf ∧
          q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds c lf)))
      (fun h => some (ic.2.2.2.1 h.choose)) (fun _ => none)
  else if tag = 7 then
    cif (sd ≠ [] ∧ ∃ pair, S.srchVal l3 tr3 = some pair ∧
          q = asQuery (HT.parent 3 0 0 8 0 (nodes pair)))
      (fun _ => some ic.2.2.2.2.2.2)
      (fun _ =>
        cif (∃ (l : Fin 4) (tr : Fin (treeCount l.val)),
              Pub sd l tr ∧ q ∈ spec.srchQ ic l tr)
          (fun h2 => srchAns ic h2.choose h2.choose_spec.choose q) (fun _ => none))
  else if tag = 8 then
    cif (∃ (p : Pos) (i : Fin (CR 0)),
          (∃ d ∈ sd, d.1 = p) ∧
          (∀ ctr0 ds0, S.ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0) ∧
          q = asQuery (HT.wordBlock p 0 i.val (ftsRoots c p)))
      (fun h =>
        let p := h.choose
        let i := h.choose_spec.choose
        some (shiftAns 0 ((sibLeaf0 c p).toNat % CT 0) (ic.2.2.2.2.1 (p, i))))
      (fun _ =>
        cif (∃ (l : Fin 4) (tr : Fin (treeCount l.val)),
              Pub sd l tr ∧ q ∈ spec.srchQ ic l tr)
          (fun h2 => srchAns ic h2.choose h2.choose_spec.choose q) (fun _ => none))
  else none

/-- Case-2 post-winning counter query responder (`ctr0 < i < CR 0` for a signed position `p`).
Its presence is determined by `SeenEq spec sd askedG`; its answer is free before `q` is asked
and becomes fixed in `SeenEq spec sd (insert q askedG)`. -/
noncomputable def postCtrAns (spec : IdealSpec) (sd : List Digest) (ic : IdealTab) (q : Query) :
    Option Answer :=
  let c := ofIdeal ic
  let S := spec.S ic
  cif (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
        (∃ d ∈ sd, d.1 = p) ∧ S.ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots c p)))
    (fun h =>
      let p := h.choose
      let i := h.choose_spec.choose
      some (shiftAns 0 ((sibLeaf0 c p).toNat % CT 0) (ic.2.2.2.2.1 (p, i))))
    (fun _ => none)

/-- Lazy oracle response for a non-HMSG query `q`. -/
noncomputable def lazyAns (spec : IdealSpec)
    (srchAns : IdealTab → (l : Fin 4) → Fin (treeCount l.val) → Query → Option Answer)
    (ic : IdealTab) (g : Hash) (cache : List (Query × Answer)) (sd : List Digest) (q : Query) :
    Answer :=
  match cache.lookup q with
  | some a => a
  | none =>
    match exposed1Ans spec srchAns sd ic q with
    | some a => a
    | none =>
      match postCtrAns spec sd ic q with
      | some a => a
      | none => g q

/-! ### 2. Uniqueness & `SeenEq` Invariance of `exposed1Ans` and `postCtrAns` -/

private theorem ftsArgs_indep_seed {seed1 seed2 : Seed} {c : HTab} {k : FtsKey}
    (hk : ∀ p j, k ≠ .seed p j) : ftsArgs seed1 c k = ftsArgs seed2 c k := by
  cases k with
  | seed p j => exact absurd rfl (hk p j)
  | term _ _ st => cases st with | mk s hs => cases s <;> rfl
  | bot _ _ => rfl
  | inc _ n _ st =>
    cases n with
    | mk nv hn => cases nv <;> cases st with | mk s hs => cases s <;> rfl
  | mrg _ _ _ => rfl

theorem keyExposedFts_ne_seed {sd : List Digest} {k : FtsKey}
    (h : KeyExposedFts sd k) : ∀ p j, k ≠ .seed p j := by
  intro p j heq; subst heq; exact h

private theorem knownRev_nonempty {S : Set Route} {k i : Nat} (h : knownRev S k i) : S.Nonempty := by
  induction k generalizing i with
  | zero => rcases h with ⟨r, hr, _⟩; exact ⟨r, hr⟩
  | succ k ih =>
    rcases h with ⟨r, hr, _⟩ | ⟨_, hch⟩
    · exact ⟨r, hr⟩
    · rcases hch false with hk | ⟨r, hr, _, _⟩
      · exact ih hk
      · exact ⟨r, hr⟩

private theorem known_edge_child {S : Set Route} {i v : Nat} (hi : i < 49)
    (h : known S i v) (b : Bool) :
    known S (i + 1) (child i v b) ∨ cut S i (child i v b) 0 := by
  rcases (known_step hi).mp h with ⟨g, hg, rfl⟩ | h
  · by_cases hb : b = g.branch i
    · rw [hb, ← Route.index]
      left
      by_cases he : i + 1 = 49
      · rw [he, known, Nat.sub_self, knownRev]
        exact ⟨g, hg, congrArg g.index he.symm⟩
      · exact (known_step (by omega)).mpr (.inl ⟨g, hg, rfl⟩)
    · have hn : b = !g.branch i := by cases b <;> cases he : g.branch i <;> simp [he] at hb ⊢
      exact Or.inr ⟨g, hg, by rw [hn, Route.sibling], Fin.zero_le _⟩
  · exact h.2 b

theorem keyExposedFts_imp_out {sd : List Digest} {k : FtsKey}
    (h : KeyExposedFts sd k) : OutExposedFts sd k := by
  cases k with
  | seed _ _ => exact h
  | term p i st =>
    rcases h with ⟨r, hr, hi, hd⟩
    exact ⟨r, hr, hi, by omega⟩
  | bot p i =>
    left; exact h
  | inc p n i st =>
    rcases h with hk | hc
    · exact Or.inl hk
    · right
      rcases hc with ⟨r, hr, hsib, hdep⟩
      refine ⟨r, hr, hsib, ?_⟩
      change 5 - st.val ≤ (r.depth (48 - n.val)).val
      have hdep' : 6 - st.val ≤ (r.depth (48 - n.val)).val := hdep
      omega
  | mrg p n i =>
    dsimp only [OutExposedFts]
    split_ifs with h48
    · exact knownRev_nonempty h
    · exact Or.inl h

theorem seenEq_ftsArgs_of_exposed {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) {k : FtsKey} (hk : KeyExposedFts sd k) :
    ftsArgs 0 (ofIdeal ω.2.2) k = ftsArgs 0 (ofIdeal ω0.2.2) k := by
  cases k with
  | seed _ _ => exact False.elim hk
  | term p i st =>
    cases st with
    | mk s hs =>
      cases s with
      | zero =>
        rcases hk with ⟨r, hr, hi, hd⟩
        change 6 - (r.depth 49).val ≤ 0 at hd
        have hsh : SeedHalfExposed sd p i := ⟨r, hr, hi, by have := (r.depth 49).isLt; omega⟩
        simp only [ftsArgs, ftsSeedNode]
        have heq := h.1 p i hsh
        unfold getSeedHalf at heq
        simp only [ofIdeal_fts]
        rw [heq]
      | succ s =>
        rcases hk with ⟨r, hr, hi, hd⟩
        change 6 - (r.depth 49).val ≤ s + 1 at hd
        have ho : OutExposedFts sd (.term p i ⟨s, by omega⟩) :=
          ⟨r, hr, hi, by omega⟩
        simp only [ftsArgs, ftsNode, ofIdeal_fts, h.2.1 _ ho]
  | bot p i =>
    rcases hk with ⟨r, hr, hi⟩
    have ho : OutExposedFts sd (.term p i ⟨5, by decide⟩) :=
      ⟨r, hr, hi, by change 6 - (r.depth 49).val ≤ 5 + 1; omega⟩
    simp only [ftsArgs, ftsNode, ofIdeal_fts, h.2.1 _ ho]
  | inc p n i st =>
    cases st with
    | mk s hs =>
      cases s with
      | zero =>
        cases n with
        | mk nv hn =>
          cases nv with
          | zero =>
            have ho : OutExposedFts sd (.bot p ⟨i.val, lt_of_lt_of_le i.isLt (width_le_ring _)⟩) := by
              dsimp only [KeyExposedFts] at hk
              dsimp only [OutExposedFts]
              exact hk
            simp only [ftsArgs, ftsNode, ofIdeal_fts, h.2.1 _ ho]
          | succ m =>
            have hi' : i.val < width (48 - m) := by
              have hw : width (49 - (m + 1)) = width (48 - m) := by congr 1; omega
              exact hw ▸ i.isLt
            have ho : OutExposedFts sd (.mrg p ⟨m, by omega⟩ ⟨i.val, hi'⟩) := by
              dsimp only [KeyExposedFts] at hk
              dsimp only [OutExposedFts]
              rw [if_neg (by omega)]
              simpa only [show 49 - (m + 1) = 48 - m by omega,
                show 48 - (m + 1) = 47 - m by omega] using hk
            simp only [ftsArgs, ftsNode, ofIdeal_fts, h.2.1 _ ho]
      | succ s =>
        have ho : OutExposedFts sd (.inc p n i ⟨s, by omega⟩) := by
          dsimp only [KeyExposedFts] at hk
          dsimp only [OutExposedFts]
          rcases hk with h1 | ⟨r, hr, hsib, hdep⟩
          · exact Or.inl h1
          · refine Or.inr ⟨r, hr, hsib, ?_⟩
            change 5 - s ≤ (r.depth (48 - n.val)).val
            have hdep' : 6 - (s + 1) ≤ (r.depth (48 - n.val)).val := hdep
            omega
        simp only [ftsArgs, ftsNode, ofIdeal_fts, h.2.1 _ ho]
  | mrg p n i =>
    have hfl := known_edge_child (by have := n.isLt; omega : 48 - n.val < 49) hk false
    have htr := known_edge_child (by have := n.isLt; omega : 48 - n.val < 49) hk true
    have hstep : 48 - n.val + 1 = 49 - n.val := by have := n.isLt; omega
    have ho_fl : OutExposedFts sd (.inc p n ⟨child (48 - n.val) i.val false, by
        rw [← hstep]; exact child_lt i.isLt false⟩ ⟨5, by decide⟩) := by
      dsimp only [OutExposedFts]
      rwa [hstep] at hfl
    have ho_tr : OutExposedFts sd (.inc p n ⟨child (48 - n.val) i.val true, by
        rw [← hstep]; exact child_lt i.isLt true⟩ ⟨5, by decide⟩) := by
      dsimp only [OutExposedFts]
      rwa [hstep] at htr
    simp only [ftsArgs, ftsNode, ofIdeal_fts, h.2.1 _ ho_fl, h.2.1 _ ho_tr]

theorem seenEq_chainEnd_of_signed {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) {lf : LeafIdx} (hls : LeafSigned sd lf)
    (ci : Fin (L lf.1.val)) :
    chainEnd (ofIdeal ω.2.2) lf ci = chainEnd (ofIdeal ω0.2.2) lf ci := by
  unfold chainEnd
  simp only [ofIdeal_chain]
  have hle : w lf.1.val - 1 - UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf) ci.val ≤
      (w lf.1.val - 2) + 1 := by
    have := w_ge_2 lf.1; omega
  rw [h.2.2.2.1 lf ci ⟨w lf.1.val - 2, by have := w_ge_2 lf.1; omega⟩ hls hle]

theorem seenEq_nonAbsEnds_of_signed {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) {lf : LeafIdx} (hls : LeafSigned sd lf) :
    nonAbsEnds (ofIdeal ω.2.2) lf = nonAbsEnds (ofIdeal ω0.2.2) lf := by
  unfold nonAbsEnds
  congr 1; funext i
  exact seenEq_chainEnd_of_signed h hls _

theorem seenEq_absEnds_of_signed {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) {lf : LeafIdx} (hls : LeafSigned sd lf) :
    absEnds (ofIdeal ω.2.2) lf = absEnds (ofIdeal ω0.2.2) lf := by
  unfold absEnds
  congr 1; funext i
  exact seenEq_chainEnd_of_signed h hls _

private theorem disclosed_le_w_sub_one {spec : IdealSpec} (ic : IdealTab) (sd : List Digest)
    (lf : LeafIdx) (ci : Fin (L lf.1.val)) :
    UpperTree.disclosed (issuedWord (spec.S ic) sd lf) ci.val ≤ w lf.1.val - 1 := by
  unfold issuedWord
  split_ifs with hls
  · cases hwat : wordAt (spec.S ic) lf with
    | none => simp [UpperTree.disclosed]
    | some ds =>
      have hv := spec.word_valid ic lf ds hwat
      obtain ⟨hlen, _, hb⟩ := UpperTree.valid_parts hv
      unfold UpperTree.disclosed
      have hlt := hb ci.val (by rw [hlen]; exact ci.isLt)
      simp only [Option.getD_some]
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact ci.isLt)]
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact ci.isLt)] at hlt
      omega
  · simp [UpperTree.disclosed]

theorem seenEq_chainInput_of_exposed {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω)
    {lf : LeafIdx} {ci : Fin (L lf.1.val)} {st : Fin (w lf.1.val - 1)}
    (hex : KeyExposedHt (spec.S ω0.2.2) sd (.chain ⟨lf, ci, st⟩)) :
    chainInput (ofIdeal ω.2.2) lf ci st = chainInput (ofIdeal ω0.2.2) lf ci st := by
  rcases hex with ⟨hls, hle⟩
  cases st with
  | mk s hs =>
    cases s with
    | zero =>
      simp only [chainInput]
      rw [startOf_ofIdeal ω.2.2 lf ci, startOf_ofIdeal ω0.2.2 lf ci]
      change w lf.1.val - 1 - UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf) ci.val ≤ 0 at hle
      have hdl := disclosed_le_w_sub_one (spec := spec) ω0.2.2 sd lf ci
      have hdw : UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf) ci.val = w lf.1.val - 1 := by
        omega
      have hev := h.2.2.1 lf ci hls hdw
      exact congrArg (fun x : Fin P_F => BitVec.ofNat 129 x.val) hev
    | succ s =>
      simp only [chainInput, ofIdeal_chain]
      rw [h.2.2.2.1 lf ci ⟨s, by omega⟩ hls hle]

theorem pub_up_of_pub {sd : List Digest} {l : Fin 4} (hl : l.val < 3)
    {tr : Fin (treeCount l.val)} (hp : Pub sd l tr) :
    let l1 : Fin 4 := ⟨l.val + 1, by omega⟩
    have htc : treeCount l.val = treeCount l1.val * N l1.val := treeCount_succ l.val hl
    Pub sd l1 ⟨tr.val / N l1.val, by rw [Nat.div_lt_iff_lt_mul (N_pos l1), ← htc]; exact tr.isLt⟩ := by
  rcases hp with ⟨d, hd, htr⟩
  refine ⟨d, hd, ?_⟩
  dsimp only
  have hN := N_pos ⟨l.val + 1, by omega⟩
  have hup := tree_up_eq d.1 l.val hl
  have hlf := leaf_lt_N d.1 ⟨l.val + 1, by omega⟩
  rw [← htr, hup, Nat.mul_comm _ (N _), Nat.mul_add_div hN, Nat.div_eq_of_lt hlf]; exact (Nat.add_zero _).symm

theorem pub_top_of_ne_nil {sd : List Digest} (hne : sd ≠ []) : Pub sd l3 tr3 := by
  cases sd with
  | nil => exact absurd rfl hne
  | cons d rest =>
    refine ⟨d, List.mem_cons_self, ?_⟩
    have hlt : HT.tree d.1 3 < treeCount 3 := tree_lt_treeCount d.1 l3
    have htc : treeCount 3 = 1 := rfl
    change HT.tree d.1 3 = 0; omega

theorem seenEq_sibLeaf0 {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) {p : Pos} (hp : ∃ d ∈ sd, d.1 = p) :
    sibLeaf0 (ofIdeal ω.2.2) p = sibLeaf0 (ofIdeal ω0.2.2) p := by
  rcases hp with ⟨d, hd, hdp⟩
  have hpub : Pub sd ⟨0, by decide⟩ ⟨HT.tree p 0, tree_lt_treeCount p ⟨0, by decide⟩⟩ :=
    ⟨d, hd, by rw [hdp]⟩
  unfold sibLeaf0 leafVal
  simp only [ofIdeal_leaf]
  rw [h.2.2.2.2.1 _ hpub]

theorem seenEq_sibLeafUp {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) {l : Fin 4} (hl : l.val < 3)
    {tr : Fin (treeCount l.val)} (hp : Pub sd l tr) :
    sibLeafUp (ofIdeal ω.2.2) l hl tr = sibLeafUp (ofIdeal ω0.2.2) l hl tr := by
  unfold sibLeafUp leafVal
  simp only [ofIdeal_leaf]
  rw [h.2.2.2.2.1 _ (pub_up_of_pub hl hp)]

theorem seenEq_srchQ {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) {l : Fin 4} {tr : Fin (treeCount l.val)}
    (hp : Pub sd l tr) :
    spec.srchQ ω.2.2 l tr = spec.srchQ ω0.2.2 l tr :=
  spec.srchQ_dep _ _ l tr (fun i => h.2.2.2.2.1 ⟨l, tr, i⟩ hp) (h.2.2.2.2.2.2.2.1 l tr hp)

theorem seenEq_srchAns {spec : IdealSpec} (O : LazyOracle spec) {sd : List Digest}
    {askedG : Finset Query} {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω)
    {l : Fin 4} {tr : Fin (treeCount l.val)} (hp : Pub sd l tr) (q : Query) :
    O.srchAns ω.2.2 l tr q = O.srchAns ω0.2.2 l tr q :=
  O.srchAns_dep _ _ l tr (fun i => h.2.2.2.2.1 ⟨l, tr, i⟩ hp)
    (fun hl => seenEq_sibLeafUp h hl hp) (h.2.2.2.2.2.2.2.1 l tr hp) q

theorem seenEq_srchVal_top {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) (hne : sd ≠ []) :
    (spec.S ω.2.2).srchVal l3 tr3 = (spec.S ω0.2.2).srchVal l3 tr3 :=
  spec.srchVal_dep _ _ l3 tr3 (h.2.2.2.2.2.2.2.1 l3 tr3 (pub_top_of_ne_nil hne))

/-! #### Header Uniqueness Helpers -/

theorem wire_site_eq {s1 s2 : Site} {a1 b1 a2 b2 : Node}
    (heq : asQuery (wire s1 a1 b1) = asQuery (wire s2 a2 b2))
    (hs1 : s1.op < 8 ∧ s1.layer < 64 ∧ s1.idx < 4096 ∧ s1.step < 8)
    (hs2 : s2.op < 8 ∧ s2.layer < 64 ∧ s2.idx < 4096 ∧ s2.step < 8) :
    s1 = s2 := by
  have hb := congrArg BitVec.toNat (asQuery_inj heq)
  unfold wire blockNum Site.addr at hb
  simp only [BitVec.toNat_ofNat] at hb
  have hpos : positions < 2 ^ 37 := by decide
  have hp1 := lt_trans s1.pos.isLt hpos
  have hp2 := lt_trans s2.pos.isLt hpos
  have h1 : 64 + 256 * (s1.layer + 64 * (s1.idx + 4096 * (s1.op + 8 * (s1.step + 8 * s1.pos.val))) +
      2 ^ 64 * (a1.toNat + 2 ^ 129 * b1.toNat)) < 2 ^ 512 := by
    have := a1.isLt; have := b1.isLt; omega
  have h2 : 64 + 256 * (s2.layer + 64 * (s2.idx + 4096 * (s2.op + 8 * (s2.step + 8 * s2.pos.val))) +
      2 ^ 64 * (a2.toNat + 2 ^ 129 * b2.toNat)) < 2 ^ 512 := by
    have := a2.isLt; have := b2.isLt; omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hb
  cases s1; cases s2; dsimp only at *
  congr 1 <;> first | exact Fin.ext (by omega) | omega

theorem ftsKey_site_bounds (k : FtsKey) :
    k.site.op < 8 ∧ k.site.layer < 64 ∧ k.site.idx < 4096 ∧ k.site.step < 8 := by
  cases k with
  | seed p j => simp [FtsKey.site]; have := j.isLt; unfold RING_M at *; omega
  | term p i st => simp [FtsKey.site]; have := i.isLt; have := st.isLt; unfold RING_M at *; omega
  | bot p i => simp [FtsKey.site]; have := i.isLt; unfold RING_M at *; omega
  | inc p n i st =>
    simp [FtsKey.site]
    have := n.isLt; have := lt_of_lt_of_le i.isLt (width_le_ring _); have := st.isLt
    unfold RING_M at *; omega
  | mrg p n i =>
    simp [FtsKey.site]
    have := n.isLt; have := lt_of_lt_of_le i.isLt (width_le_ring _)
    unfold RING_M at *; omega

theorem ftsKey_eq_of_wire {k1 k2 : FtsKey} {a1 b1 a2 b2 : Node}
    (heq : asQuery (wire k1.site a1 b1) = asQuery (wire k2.site a2 b2)) : k1 = k2 :=
  FtsKey.site_inj (wire_site_eq heq (ftsKey_site_bounds k1) (ftsKey_site_bounds k2))

theorem step_key_eq {lf1 lf2 : LeafIdx} {ci1 : Fin (L lf1.1.val)} {ci2 : Fin (L lf2.1.val)}
    {st1 : Fin (w lf1.1.val - 1)} {st2 : Fin (w lf2.1.val - 1)}
    {es1 es2 : List Node} {x1 x2 : Node}
    (heq : asQuery (HT.step (posOf lf1.1 lf1.2.1 lf1.2.2) lf1.1.val ci1.val st1.val es1 x1) =
           asQuery (HT.step (posOf lf2.1 lf2.2.1 lf2.2.2) lf2.1.val ci2.val st2.val es2 x2)) :
    (⟨lf1, ci1, st1⟩ : ChainKey) = ⟨lf2, ci2, st2⟩ := by
  unfold HT.step at heq
  have hf := htBlock_fields (by decide) (by decide) lf1.1.isLt lf2.1.isLt
    (by rw [tree_posOf]; exact lt_trans lf1.2.1.isLt (treeCount_lt_2p37 lf1.1))
    (by rw [tree_posOf]; exact lt_trans lf2.2.1.isLt (treeCount_lt_2p37 lf2.1))
    (by rw [leaf_posOf]; exact leafIdx_lt_1024 lf1)
    (by rw [leaf_posOf]; exact leafIdx_lt_1024 lf2)
    (lt_of_lt_of_le ci1.isLt (L_le_32 lf1.1)) (lt_of_lt_of_le ci2.isLt (L_le_32 lf2.1))
    (by have := st1.isLt; have := w_le_128 lf1.1; omega)
    (by have := st2.isLt; have := w_le_128 lf2.1; omega)
    (by decide) (by decide) heq
  rw [tree_posOf, tree_posOf, leaf_posOf, leaf_posOf] at hf
  rcases lf1 with ⟨l1, tr1, i1⟩; rcases lf2 with ⟨l2, tr2, i2⟩
  dsimp only at hf
  have hl : l1 = l2 := Fin.ext hf.2.1
  subst hl
  have htr : tr1 = tr2 := Fin.ext hf.2.2.1
  have hi : i1 = i2 := Fin.ext hf.2.2.2.1
  subst htr; subst hi
  have hci : ci1 = ci2 := Fin.ext hf.2.2.2.2.1
  have hst : st1 = st2 := Fin.ext hf.2.2.2.2.2.1
  subst hci; subst hst; rfl

theorem leafBlock_key_eq {lf1 lf2 : LeafIdx} {ts1 ts2 : List Node}
    (heq : asQuery (HT.leafBlock (posOf lf1.1 lf1.2.1 lf1.2.2) lf1.1.val ts1) =
           asQuery (HT.leafBlock (posOf lf2.1 lf2.2.1 lf2.2.2) lf2.1.val ts2)) :
    lf1 = lf2 := by
  unfold HT.leafBlock at heq
  have hf := htBlock_fields (by decide) (by decide) lf1.1.isLt lf2.1.isLt
    (by rw [tree_posOf]; exact lt_trans lf1.2.1.isLt (treeCount_lt_2p37 lf1.1))
    (by rw [tree_posOf]; exact lt_trans lf2.2.1.isLt (treeCount_lt_2p37 lf2.1))
    (by rw [leaf_posOf]; exact leafIdx_lt_1024 lf1)
    (by rw [leaf_posOf]; exact leafIdx_lt_1024 lf2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) heq
  rw [tree_posOf, tree_posOf, leaf_posOf, leaf_posOf] at hf
  rcases lf1 with ⟨l1, tr1, i1⟩; rcases lf2 with ⟨l2, tr2, i2⟩
  dsimp only at hf
  have hl : l1 = l2 := Fin.ext hf.2.1
  subst hl
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hf.2.2.1) (Fin.ext hf.2.2.2.1)))

theorem wordBlock0_eq {p1 p2 : Pos} {c1 c2 : Nat} {r1 r2 : Node × Node}
    (hc1 : c1 < 2 ^ 24) (hc2 : c2 < 2 ^ 24)
    (heq : asQuery (HT.wordBlock p1 0 c1 r1) = asQuery (HT.wordBlock p2 0 c2 r2)) :
    p1 = p2 ∧ c1 = c2 ∧ r1 = r2 := by
  unfold HT.wordBlock at heq
  have hf := htBlock_fields (by decide) (by decide) (by decide) (by decide)
    (lt_trans (tree_lt_treeCount p1 ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
    (lt_trans (tree_lt_treeCount p2 ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
    (leaf_val_lt_1024 p1 ⟨0, by decide⟩) (leaf_val_lt_1024 p2 ⟨0, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) hc1 hc2 heq
  have hdec : ∀ p : Pos, p.val = HT.tree p 0 * N 0 + HT.leaf p 0 := fun p => by
    unfold HT.tree HT.leaf HT.span; simp only [Nat.div_one, HT.span, Nat.one_mul]
    rw [Nat.mul_comm, Nat.div_add_mod]
  refine ⟨Fin.ext (by rw [hdec p1, hdec p2, hf.2.2.1, hf.2.2.2.1]), hf.2.2.2.2.2.2.1,
    Prod.ext hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1⟩

theorem srchQ_unique {spec : IdealSpec} {ic1 ic2 : IdealTab} {l1 l2 : Fin 4}
    {tr1 : Fin (treeCount l1.val)} {tr2 : Fin (treeCount l2.val)} {q : Query}
    (h1 : q ∈ spec.srchQ ic1 l1 tr1) (h2 : q ∈ spec.srchQ ic2 l2 tr2) :
    l1 = l2 ∧ HEq tr1 tr2 := by
  rcases spec.srchQ_shape ic1 l1 tr1 q h1 with
      ⟨idx1, ht1, salt1, ab1, hidx1, hht1, hsalt1, hq1, _⟩ | ⟨hl1, p1, ab1, htr1, hq1⟩ <;>
  rcases spec.srchQ_shape ic2 l2 tr2 q h2 with
      ⟨idx2, ht2, salt2, ab2, hidx2, hht2, hsalt2, hq2, _⟩ | ⟨hl2, p2, ab2, htr2, hq2⟩
  · have heq := hq1.symm.trans hq2
    unfold HT.parent at heq
    have hf := htBlock_fields (by decide) (by decide) l1.isLt l2.isLt
      (lt_trans tr1.isLt (treeCount_lt_2p37 l1)) (lt_trans tr2.isLt (treeCount_lt_2p37 l2))
      hidx1 hidx2 (by have := ht_le_10 l1; omega) (by have := ht_le_10 l2; omega)
      hsalt1 hsalt2 (by decide) (by decide) heq
    have hl : l1 = l2 := Fin.ext hf.2.1
    subst hl
    exact ⟨rfl, heq_of_eq (Fin.ext hf.2.2.1)⟩
  · have ht7 : q.2.toNat % 256 = 7 := by rw [hq1]; exact htBlock_tag (by decide)
    have ht8 : q.2.toNat % 256 = 8 := by rw [hq2]; exact htBlock_tag (by decide)
    omega
  · have ht8 : q.2.toNat % 256 = 8 := by rw [hq1]; exact htBlock_tag (by decide)
    have ht7 : q.2.toNat % 256 = 7 := by rw [hq2]; exact htBlock_tag (by decide)
    omega
  · have heq := hq1.symm.trans hq2
    unfold HT.wordBlock at heq
    have hf := htBlock_fields (by decide) (by decide) (by omega) (by omega)
      (lt_trans (tree_lt_treeCount p1 ⟨l1.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l1.val + 1, by omega⟩))
      (lt_trans (tree_lt_treeCount p2 ⟨l2.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l2.val + 1, by omega⟩))
      (leaf_val_lt_1024 p1 ⟨l1.val + 1, by omega⟩) (leaf_val_lt_1024 p2 ⟨l2.val + 1, by omega⟩)
      (by decide) (by decide) (by decide) (by decide) (by split_ifs <;> decide) (by split_ifs <;> decide) heq
    have hl : l1 = l2 := Fin.ext (by omega)
    subst hl
    have htr_eq : tr1.val = tr2.val := by
      rw [← htr1, ← htr2, tree_up_eq p1 l1.val hl1, tree_up_eq p2 l1.val hl2,
        hf.2.2.1, hf.2.2.2.1]
    exact ⟨rfl, heq_of_eq (Fin.ext htr_eq)⟩

private theorem srchAns_congr_eq {spec : IdealSpec} (O : LazyOracle spec) {sd : List Digest}
    {askedG : Finset Query} {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω)
    {l1 l0 : Fin 4} {tr1 : Fin (treeCount l1.val)} {tr0 : Fin (treeCount l0.val)}
    (hl : l1 = l0) (htr : HEq tr1 tr0) (hp0 : Pub sd l0 tr0) (q : Query) :
    O.srchAns ω.2.2 l1 tr1 q = O.srchAns ω0.2.2 l0 tr0 q := by
  subst hl; rcases eq_of_heq htr with rfl; exact seenEq_srchAns O h hp0 q

private theorem ctrAns_congr_eq {spec : IdealSpec} {sd : List Digest}
    {askedG : Finset Query} {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω)
    {p1 p0 : Pos} {i1 i0 : Fin (CR 0)} (hp : p1 = p0) (hi : i1 = i0)
    (hp0 : ∃ d ∈ sd, d.1 = p0)
    (hfix : (∀ ctr0 ds0, (spec.S ω0.2.2).ctrRes p0 = some (ctr0, ds0) → i0.val ≤ ctr0) ∨
      asQuery (HT.wordBlock p0 0 i0.val (ftsRoots (ofIdeal ω0.2.2) p0)) ∈ askedG) :
    some (shiftAns 0 ((sibLeaf0 (ofIdeal ω.2.2) p1).toNat % CT 0) (ω.2.2.2.2.2.2.1 (p1, i1))) =
    some (shiftAns 0 ((sibLeaf0 (ofIdeal ω0.2.2) p0).toNat % CT 0) (ω0.2.2.2.2.2.2.1 (p0, i0))) := by
  subst hp; subst hi
  rw [seenEq_sibLeaf0 h hp0, (h.2.2.2.2.2.2.1 _ hp0).2 _ hfix]

theorem exposed1Ans_seenEq {spec : IdealSpec} (O : LazyOracle spec) {sd : List Digest}
    {askedG : Finset Query} {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) (q : Query) :
    exposed1Ans spec O.srchAns sd ω.2.2 q = exposed1Ans spec O.srchAns sd ω0.2.2 q := by
  unfold exposed1Ans
  dsimp only
  split_ifs with ht64 ht5 ht6 ht7 ht8
  · -- tag 64
    have hiff : (∃ k : FtsKey, KeyExposedFts sd k ∧
          q = asQuery (wire k.site (ftsArgs 0 (ofIdeal ω.2.2) k).1 (ftsArgs 0 (ofIdeal ω.2.2) k).2)) ↔
        (∃ k : FtsKey, KeyExposedFts sd k ∧
          q = asQuery (wire k.site (ftsArgs 0 (ofIdeal ω0.2.2) k).1 (ftsArgs 0 (ofIdeal ω0.2.2) k).2)) := by
      constructor <;> rintro ⟨k, hk, hq⟩ <;> refine ⟨k, hk, ?_⟩
      · rwa [← seenEq_ftsArgs_of_exposed h hk]
      · rwa [seenEq_ftsArgs_of_exposed h hk]
    rcases Classical.em (∃ k : FtsKey, KeyExposedFts sd k ∧
        q = asQuery (wire k.site (ftsArgs 0 (ofIdeal ω0.2.2) k).1 (ftsArgs 0 (ofIdeal ω0.2.2) k).2)) with h0 | h0
    · have h1 := hiff.mpr h0
      rw [cif_pos h1, cif_pos h0]
      have hkeq : h1.choose = h0.choose := ftsKey_eq_of_wire (h1.choose_spec.2.symm.trans h0.choose_spec.2)
      rw [hkeq]
      exact congrArg some (h.2.1 _ (keyExposedFts_imp_out h0.choose_spec.1))
    · rw [cif_neg (fun h1 => h0 (hiff.mp h1)), cif_neg h0]
  · -- tag 5
    have hiw := seenEq_issuedWord h
    have hiff : (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
          KeyExposedHt (spec.S ω.2.2) sd (.chain ⟨lf, ci, st⟩) ∧
          q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
            (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds (ofIdeal ω.2.2) lf)
            (chainInput (ofIdeal ω.2.2) lf ci st))) ↔
        (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
          KeyExposedHt (spec.S ω0.2.2) sd (.chain ⟨lf, ci, st⟩) ∧
          q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
            (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds (ofIdeal ω0.2.2) lf)
            (chainInput (ofIdeal ω0.2.2) lf ci st))) := by
      constructor <;> rintro ⟨lf, ci, st, hex, hq⟩
      · have hex0 : KeyExposedHt (spec.S ω0.2.2) sd (.chain ⟨lf, ci, st⟩) := by
          simpa [KeyExposedHt, hiw lf] using hex
        refine ⟨lf, ci, st, hex0, ?_⟩
        rwa [seenEq_nonAbsEnds_of_signed h hex0.1, seenEq_chainInput_of_exposed h hex0] at hq
      · have hex1 : KeyExposedHt (spec.S ω.2.2) sd (.chain ⟨lf, ci, st⟩) := by
          simpa [KeyExposedHt, hiw lf] using hex
        refine ⟨lf, ci, st, hex1, ?_⟩
        rwa [← seenEq_nonAbsEnds_of_signed h hex.1, ← seenEq_chainInput_of_exposed h hex] at hq
    rcases Classical.em (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
          KeyExposedHt (spec.S ω0.2.2) sd (.chain ⟨lf, ci, st⟩) ∧
          q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
            (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds (ofIdeal ω0.2.2) lf)
            (chainInput (ofIdeal ω0.2.2) lf ci st))) with h0 | h0
    · have h1 := hiff.mpr h0
      rw [cif_pos h1, cif_pos h0]
      have hceq : (⟨h1.choose, h1.choose_spec.choose, h1.choose_spec.choose_spec.choose⟩ : ChainKey) =
          ⟨h0.choose, h0.choose_spec.choose, h0.choose_spec.choose_spec.choose⟩ :=
        step_key_eq (h1.choose_spec.choose_spec.choose_spec.2.symm.trans
          h0.choose_spec.choose_spec.choose_spec.2)
      rw [hceq]
      have hex0 := h0.choose_spec.choose_spec.choose_spec.1
      exact congrArg some (h.2.2.2.1 _ _ _ hex0.1 (Nat.le_succ_of_le hex0.2))
    · rw [cif_neg (fun h1 => h0 (hiff.mp h1)), cif_neg h0]
  · -- tag 6
    have hiff : (∃ lf : LeafIdx, LeafSigned sd lf ∧
          q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds (ofIdeal ω.2.2) lf))) ↔
        (∃ lf : LeafIdx, LeafSigned sd lf ∧
          q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds (ofIdeal ω0.2.2) lf))) := by
      constructor <;> rintro ⟨lf, hls, hq⟩ <;> refine ⟨lf, hls, ?_⟩
      · rwa [seenEq_absEnds_of_signed h hls] at hq
      · rwa [← seenEq_absEnds_of_signed h hls] at hq
    rcases Classical.em (∃ lf : LeafIdx, LeafSigned sd lf ∧
          q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds (ofIdeal ω0.2.2) lf))) with h0 | h0
    · have h1 := hiff.mpr h0
      rw [cif_pos h1, cif_pos h0]
      have hlfeq : h1.choose = h0.choose := leafBlock_key_eq (h1.choose_spec.2.symm.trans h0.choose_spec.2)
      rw [hlfeq]
      rcases h0.choose_spec.1 with ⟨d, hd, htr, _⟩
      exact congrArg some (h.2.2.2.2.1 _ ⟨d, hd, htr⟩)
    · rw [cif_neg (fun h1 => h0 (hiff.mp h1)), cif_neg h0]
  · -- tag 7
    have hroot_iff : (sd ≠ [] ∧ ∃ pair, (spec.S ω.2.2).srchVal l3 tr3 = some pair ∧
          q = asQuery (HT.parent 3 0 0 8 0 (nodes pair))) ↔
        (sd ≠ [] ∧ ∃ pair, (spec.S ω0.2.2).srchVal l3 tr3 = some pair ∧
          q = asQuery (HT.parent 3 0 0 8 0 (nodes pair))) := by
      constructor <;> rintro ⟨hne, pair, hv, hq⟩
      · exact ⟨hne, pair, by rwa [← seenEq_srchVal_top h hne], hq⟩
      · exact ⟨hne, pair, by rwa [seenEq_srchVal_top h hne], hq⟩
    rcases Classical.em (sd ≠ [] ∧ ∃ pair, (spec.S ω0.2.2).srchVal l3 tr3 = some pair ∧
          q = asQuery (HT.parent 3 0 0 8 0 (nodes pair))) with hr0 | hr0
    · rw [cif_pos (hroot_iff.mpr hr0), cif_pos hr0]
      exact congrArg some (h.2.2.2.2.2.2.2.2.2.2.2 hr0.1)
    · rw [cif_neg (fun h1 => hr0 (hroot_iff.mp h1)), cif_neg hr0]
      have hs_iff : (∃ (l : Fin 4) (tr : Fin (treeCount l.val)), Pub sd l tr ∧ q ∈ spec.srchQ ω.2.2 l tr) ↔
          (∃ (l : Fin 4) (tr : Fin (treeCount l.val)), Pub sd l tr ∧ q ∈ spec.srchQ ω0.2.2 l tr) := by
        constructor <;> rintro ⟨l, tr, hp, hq⟩ <;> refine ⟨l, tr, hp, ?_⟩
        · rwa [← seenEq_srchQ h hp]
        · rwa [seenEq_srchQ h hp]
      rcases Classical.em (∃ (l : Fin 4) (tr : Fin (treeCount l.val)), Pub sd l tr ∧ q ∈ spec.srchQ ω0.2.2 l tr) with hs0 | hs0
      · have hs1 := hs_iff.mpr hs0
        rw [cif_pos hs1, cif_pos hs0]
        obtain ⟨hl, htr⟩ := srchQ_unique hs1.choose_spec.choose_spec.2 hs0.choose_spec.choose_spec.2
        exact srchAns_congr_eq O h hl htr hs0.choose_spec.choose_spec.1 q
      · rw [cif_neg (fun h1 => hs0 (hs_iff.mp h1)), cif_neg hs0]
  · -- tag 8
    have hctr_iff : (∃ (p : Pos) (i : Fin (CR 0)),
          (∃ d ∈ sd, d.1 = p) ∧
          (∀ ctr0 ds0, (spec.S ω.2.2).ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0) ∧
          q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω.2.2) p))) ↔
        (∃ (p : Pos) (i : Fin (CR 0)),
          (∃ d ∈ sd, d.1 = p) ∧
          (∀ ctr0 ds0, (spec.S ω0.2.2).ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0) ∧
          q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω0.2.2) p))) := by
      constructor <;> rintro ⟨p, i, hp, hle, hq⟩ <;> refine ⟨p, i, hp, ?_, ?_⟩
      · intro c0 d0 hc0; exact hle c0 d0 ((h.2.2.2.2.2.2.1 p hp).1.trans hc0)
      · rwa [seenEq_ftsRoots h hp] at hq
      · intro c0 d0 hc0; exact hle c0 d0 ((h.2.2.2.2.2.2.1 p hp).1.symm.trans hc0)
      · rwa [← seenEq_ftsRoots h hp] at hq
    rcases Classical.em (∃ (p : Pos) (i : Fin (CR 0)),
          (∃ d ∈ sd, d.1 = p) ∧
          (∀ ctr0 ds0, (spec.S ω0.2.2).ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0) ∧
          q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω0.2.2) p))) with hc0 | hc0
    · have hc1 := hctr_iff.mpr hc0
      rw [cif_pos hc1, cif_pos hc0]
      have hcr_lt : ∀ i : Fin (CR 0), i.val < 2 ^ 24 := fun i => lt_trans i.isLt (by decide)
      obtain ⟨hpeq, hieq, _⟩ := wordBlock0_eq (hcr_lt _) (hcr_lt _)
        (hc1.choose_spec.choose_spec.2.2.symm.trans hc0.choose_spec.choose_spec.2.2)
      exact ctrAns_congr_eq h hpeq (Fin.ext hieq) hc0.choose_spec.choose_spec.1
        (Or.inl hc0.choose_spec.choose_spec.2.1)
    · rw [cif_neg (fun h1 => hc0 (hctr_iff.mp h1)), cif_neg hc0]
      have hs_iff : (∃ (l : Fin 4) (tr : Fin (treeCount l.val)), Pub sd l tr ∧ q ∈ spec.srchQ ω.2.2 l tr) ↔
          (∃ (l : Fin 4) (tr : Fin (treeCount l.val)), Pub sd l tr ∧ q ∈ spec.srchQ ω0.2.2 l tr) := by
        constructor <;> rintro ⟨l, tr, hp, hq⟩ <;> refine ⟨l, tr, hp, ?_⟩
        · rwa [← seenEq_srchQ h hp]
        · rwa [seenEq_srchQ h hp]
      rcases Classical.em (∃ (l : Fin 4) (tr : Fin (treeCount l.val)), Pub sd l tr ∧ q ∈ spec.srchQ ω0.2.2 l tr) with hs0 | hs0
      · have hs1 := hs_iff.mpr hs0
        rw [cif_pos hs1, cif_pos hs0]
        obtain ⟨hl, htr⟩ := srchQ_unique hs1.choose_spec.choose_spec.2 hs0.choose_spec.choose_spec.2
        exact srchAns_congr_eq O h hl htr hs0.choose_spec.choose_spec.1 q
      · rw [cif_neg (fun h1 => hs0 (hs_iff.mp h1)), cif_neg hs0]
  · rfl

theorem postCtrAns_isSome_seenEq {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} (h : SeenEq spec sd askedG ω0 ω) (q : Query) :
    (postCtrAns spec sd ω.2.2 q).isSome = (postCtrAns spec sd ω0.2.2 q).isSome := by
  unfold postCtrAns
  dsimp only
  have hiff : (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
        (∃ d ∈ sd, d.1 = p) ∧ (spec.S ω.2.2).ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω.2.2) p))) ↔
      (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
        (∃ d ∈ sd, d.1 = p) ∧ (spec.S ω0.2.2).ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω0.2.2) p))) := by
    constructor <;> rintro ⟨p, i, ctr0, ds0, hp, hres, hlt, hq⟩
    · exact ⟨p, i, ctr0, ds0, hp, (h.2.2.2.2.2.2.1 p hp).1.symm.trans hres, hlt, by rwa [← seenEq_ftsRoots h hp]⟩
    · exact ⟨p, i, ctr0, ds0, hp, (h.2.2.2.2.2.2.1 p hp).1.trans hres, hlt, by rwa [seenEq_ftsRoots h hp]⟩
  rcases Classical.em (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
        (∃ d ∈ sd, d.1 = p) ∧ (spec.S ω0.2.2).ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω0.2.2) p))) with h0 | h0
  · rw [cif_pos (hiff.mpr h0), cif_pos h0]; rfl
  · rw [cif_neg (fun h1 => h0 (hiff.mp h1)), cif_neg h0]

theorem postCtrAns_seenEq_insert {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query}
    {ω0 ω : Ω} {q : Query} (h : SeenEq spec sd (insert q askedG) ω0 ω) :
    postCtrAns spec sd ω.2.2 q = postCtrAns spec sd ω0.2.2 q := by
  unfold postCtrAns
  dsimp only
  have hiff : (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
        (∃ d ∈ sd, d.1 = p) ∧ (spec.S ω.2.2).ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω.2.2) p))) ↔
      (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
        (∃ d ∈ sd, d.1 = p) ∧ (spec.S ω0.2.2).ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω0.2.2) p))) := by
    constructor <;> rintro ⟨p, i, ctr0, ds0, hp, hres, hlt, hq⟩
    · exact ⟨p, i, ctr0, ds0, hp, (h.2.2.2.2.2.2.1 p hp).1.symm.trans hres, hlt, by rwa [← seenEq_ftsRoots h hp]⟩
    · exact ⟨p, i, ctr0, ds0, hp, (h.2.2.2.2.2.2.1 p hp).1.trans hres, hlt, by rwa [seenEq_ftsRoots h hp]⟩
  rcases Classical.em (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
        (∃ d ∈ sd, d.1 = p) ∧ (spec.S ω0.2.2).ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω0.2.2) p))) with h0 | h0
  · have h1 := hiff.mpr h0
    rw [cif_pos h1, cif_pos h0]
    have hcr_lt : ∀ i : Fin (CR 0), i.val < 2 ^ 24 := fun i => lt_trans i.isLt (by decide)
    obtain ⟨hpeq, hieq, _⟩ := wordBlock0_eq (hcr_lt _) (hcr_lt _)
      (h1.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.symm.trans
        h0.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2)
    have hp0 := h0.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hq0 := h0.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    exact ctrAns_congr_eq h hpeq (Fin.ext hieq) hp0
      (Or.inr (by rw [← hq0]; exact Finset.mem_insert_self q askedG))
  · rw [cif_neg (fun h1 => h0 (hiff.mp h1)), cif_neg h0]

/-! ### 3. `LScript`, `lazyRun`, `lazyBad`, and `GSeen` -/

/-- Minimal deterministic decision tree mirroring `CodeWReplay.Script` after fixing `(f, a, v, P)`. -/
inductive LScript (Out : Type) where
  | finish (out : Out)
  | hmsg (next : LScript Out)
  | hash (q : Query) (k : Answer → LScript Out)
  | sign (cd : Option (Nonce × Digest)) (k : Option Sig → LScript Out)

def InDom {Out : Type} (D : Finset Query) : LScript Out → Prop
  | .finish _ => True
  | .hmsg next => InDom D next
  | .hash q k => q ∈ D ∧ ∀ a, InDom D (k a)
  | .sign _ k => ∀ s, InDom D (k s)

/-- Lazy detached execution returning `(output, final_sd, other_count, final_cache)`. -/
noncomputable def lazyRun {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (ic : IdealTab) (g : Hash) :
    LScript Out → List (Query × Answer) → List Digest → Nat → Nat →
    Option Out × List Digest × Nat × List (Query × Answer)
  | .finish out, cache, sd, _, _ => (some out, sd, 0, cache)
  | .hmsg _, cache, sd, 0, _ => (none, sd, 0, cache)
  | .hmsg next, cache, sd, rem + 1, srem =>
      lazyRun spec O ic g next cache sd rem srem
  | .hash _ _, cache, sd, 0, _ => (none, sd, 0, cache)
  | .hash q k, cache, sd, rem + 1, srem =>
      match cache.lookup q with
      | some a =>
        let res := lazyRun spec O ic g (k a) cache sd rem srem
        (res.1, res.2.1, res.2.2.1 + 1, res.2.2.2)
      | none =>
        let a := lazyAns spec O.srchAns ic g cache sd q
        let res := lazyRun spec O ic g (k a) ((q, a) :: cache) sd rem srem
        (res.1, res.2.1, res.2.2.1 + 1, res.2.2.2)
  | .sign _ _, cache, sd, 0, _ => (none, sd, 0, cache)
  | .sign _ _, cache, sd, _ + 1, 0 => (none, sd, 0, cache)
  | .sign cd k, cache, sd, rem + 1, srem + 1 =>
      let sd' := match cd with | none => sd | some (_, d) => d :: sd
      let sig := cd.bind fun y => O.replyOpt ic y.1 y.2
      lazyRun spec O ic g (k sig) cache sd' rem srem

/-- First bad event along `lazyRun` (without stopping early). -/
def lazyBad {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (ω : Ω) (g : Hash) :
    LScript Out → List (Query × Answer) → List Digest → Nat → Nat → Prop
  | .finish _, _, _, _, _ => False
  | .hmsg _, _, _, 0, _ => False
  | .hmsg next, cache, sd, rem + 1, srem =>
      lazyBad spec O ω g next cache sd rem srem
  | .hash _ _, _, _, 0, _ => False
  | .hash q k, cache, sd, rem + 1, srem =>
      match cache.lookup q with
      | some a => lazyBad spec O ω g (k a) cache sd rem srem
      | none =>
        match exposed1Ans spec O.srchAns sd ω.2.2 q with
        | some a => lazyBad spec O ω g (k a) ((q, a) :: cache) sd rem srem
        | none =>
          match postCtrAns spec sd ω.2.2 q with
          | some a =>
            EarlyBad spec sd q ω ∨
              lazyBad spec O ω g (k a) ((q, a) :: cache) sd rem srem
          | none =>
            (EarlyBad spec sd q ω ∨ CollBad spec q ω (g q)) ∨
              lazyBad spec O ω g (k (g q)) ((q, g q) :: cache) sd rem srem
  | .sign _ _, _, _, 0, _ => False
  | .sign _ _, _, _, _ + 1, 0 => False
  | .sign cd k, cache, sd, rem + 1, srem + 1 =>
      let sd' := match cd with | none => sd | some (_, d) => d :: sd
      let sig := cd.bind fun y => O.replyOpt ω.2.2 y.1 y.2
      lazyBad spec O ω g (k sig) cache sd' rem srem

theorem lazyRun_sd_mono {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (ic : IdealTab) (g : Hash) (p : LScript Out) (cache : List (Query × Answer))
    (sd : List Digest) (rem srem : Nat) :
    ∀ d ∈ sd, d ∈ (lazyRun spec O ic g p cache sd rem srem).2.1 := by
  induction p generalizing cache sd rem srem with
  | finish out => intro d hd; exact hd
  | hmsg next ih =>
    cases rem with
    | zero => intro d hd; exact hd
    | succ rem => exact ih cache sd rem srem
  | hash q k ih =>
    cases rem with
    | zero => intro d hd; exact hd
    | succ rem =>
      cases hlk : cache.lookup q with
      | some a => simp only [lazyRun, hlk]; exact ih a cache sd rem srem
      | none => simp only [lazyRun, hlk]; exact ih _ _ sd rem srem
  | sign cd k ih =>
    cases rem with
    | zero => intro d hd; exact hd
    | succ rem =>
      cases srem with
      | zero => intro d hd; exact hd
      | succ srem =>
        dsimp only [lazyRun]
        intro d hd
        apply ih _ cache _ rem srem
        cases cd with
        | none => exact hd
        | some yd => exact List.mem_cons_of_mem _ hd

theorem denseFts_lazyRun_of_dense {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (ic : IdealTab) (g : Hash) (p : LScript Out) (cache : List (Query × Answer))
    (sd : List Digest) (rem srem : Nat) (hd : denseFts sd) :
    denseFts (lazyRun spec O ic g p cache sd rem srem).2.1 :=
  denseFts_mono (lazyRun_sd_mono spec O ic g p cache sd rem srem) hd

/-! ### 4. Background Table Equivalence `GSeen` & Splitting Lemma -/

def GSeen (D : Finset Query) (asked : Finset Query) (g0 g : D → Answer) : Prop :=
  ∀ q : D, q.1 ∈ asked → g q = g0 q

theorem gSeen_refl (D asked : Finset Query) (g : D → Answer) : GSeen D asked g g :=
  fun _ _ => rfl

theorem gSeen_symm {D asked : Finset Query} {g0 g : D → Answer} (h : GSeen D asked g0 g) :
    GSeen D asked g g0 := fun q hq => (h q hq).symm

theorem gSeen_trans {D asked : Finset Query} {g0 g1 g2 : D → Answer}
    (h1 : GSeen D asked g0 g1) (h2 : GSeen D asked g1 g2) : GSeen D asked g0 g2 :=
  fun q hq => (h2 q hq).trans (h1 q hq)

theorem gSeen_eq {D asked : Finset Query} {g0 g1 : D → Answer} (h : GSeen D asked g0 g1) :
    GSeen D asked g1 = GSeen D asked g0 := by
  funext g2; exact propext ⟨fun h2 => gSeen_trans h h2, fun h2 => gSeen_trans (gSeen_symm h) h2⟩

theorem gSeen_mono {D a1 a2 : Finset Query} (hsub : a1 ⊆ a2) {g0 g : D → Answer}
    (h : GSeen D a2 g0 g) : GSeen D a1 g0 g := fun q hq => h q (hsub hq)

theorem extend_empty_mem (D : Finset Query) (g : D → Answer) {q : Query} (hq : q ∈ D) :
    extend D ∅ g q = g ⟨q, hq⟩ := by
  unfold extend
  simp [hq]

theorem unif_g_empty (D : Finset Query) (g0 : D → Answer) (F : (D → Answer) → ℝ≥0∞) :
    expectedValue (unif (GSeen D ∅ g0) ⟨g0, gSeen_refl D ∅ g0⟩) F =
      expectedValue (tableDraw D) F := by
  classical
  have htrue : GSeen D ∅ g0 = fun _ => True := by
    funext g; exact propext ⟨fun _ => trivial, fun _ q hq => absurd hq (Finset.notMem_empty _)⟩
  let _ : SampleableType (D → Answer) := tableSampler D
  have heq : expectedValue (unif (GSeen D ∅ g0) ⟨g0, gSeen_refl D ∅ g0⟩) F =
      expectedValue (unif (fun _ : D → Answer => True) ⟨g0, trivial⟩) F := by
    simp only [htrue]
  rw [heq, ev_unif_true]
  rfl

theorem unif_g_split (D asked : Finset Query) (g0 : D → Answer)
    {q : Query} (hq : q ∈ D) (hnew : q ∉ asked) (F : (D → Answer) → ℝ≥0∞) :
    expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl D asked g0⟩) F =
      expectedValue ($ᵗ Answer : ProbComp Answer) fun y =>
        expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hq⟩ y))
          ⟨Function.update g0 ⟨q, hq⟩ y, gSeen_refl D (insert q asked) _⟩) F := by
  classical
  let qD : D := ⟨q, hq⟩
  let _ : Fintype (D → Answer) := inferInstance
  have hcard_eq : ∀ y : Answer,
      Nat.card {g : D → Answer // GSeen D (insert q asked) (Function.update g0 qD y) g} =
      Nat.card {g : D → Answer // GSeen D (insert q asked) (Function.update g0 qD 0) g} := by
    intro y
    refine Nat.card_congr
      { toFun := fun x => ⟨Function.update x.1 qD 0, fun r hr => by
          by_cases he : r = qD
          · subst he; simp [Function.update_self]
          · rw [Function.update_of_ne he, Function.update_of_ne he]
            have := x.2 r hr
            rwa [Function.update_of_ne he] at this⟩
        invFun := fun x => ⟨Function.update x.1 qD y, fun r hr => by
          by_cases he : r = qD
          · subst he; simp [Function.update_self]
          · rw [Function.update_of_ne he, Function.update_of_ne he]
            have := x.2 r hr
            rwa [Function.update_of_ne he] at this⟩
        left_inv := fun x => Subtype.ext (by
          funext r; dsimp only
          by_cases he : r = qD
          · subst he
            have hx := x.2 qD (Finset.mem_insert_self q asked)
            rw [Function.update_self] at hx
            rw [Function.update_self, hx]
          · rw [Function.update_of_ne he, Function.update_of_ne he])
        right_inv := fun x => Subtype.ext (by
          funext r; dsimp only
          by_cases he : r = qD
          · subst he
            have hx := x.2 qD (Finset.mem_insert_self q asked)
            rw [Function.update_self] at hx
            rw [Function.update_self, hx]
          · rw [Function.update_of_ne he, Function.update_of_ne he]) }
  have hcard_prod : Nat.card {g : D → Answer // GSeen D asked g0 g} =
      Fintype.card Answer *
        Nat.card {g : D → Answer // GSeen D (insert q asked) (Function.update g0 qD 0) g} := by
    rw [← Nat.card_eq_fintype_card (α := Answer), ← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun x => (x.1 qD, ⟨Function.update x.1 qD 0, fun r hr => by
          by_cases he : r = qD
          · subst he; simp [Function.update_self]
          · have hmem : r.1 ∈ asked := (Finset.mem_insert.mp hr).resolve_left (fun h1 => he (Subtype.ext h1))
            rw [Function.update_of_ne he, Function.update_of_ne he]; exact x.2 r hmem⟩)
        invFun := fun p => ⟨Function.update p.2.1 qD p.1, fun r hr => by
          have hne : r ≠ qD := fun he => hnew (by rw [show q = qD.1 from rfl, ← he]; exact hr)
          rw [Function.update_of_ne hne]
          have := p.2.2 r (Finset.mem_insert_of_mem hr)
          rwa [Function.update_of_ne hne] at this⟩
        left_inv := fun x => Subtype.ext (by
          funext r; dsimp only
          by_cases he : r = qD
          · subst he; simp [Function.update_self]
          · rw [Function.update_of_ne he, Function.update_of_ne he])
        right_inv := fun p => Prod.ext (by simp [Function.update_self]) (Subtype.ext (by
          funext r; dsimp only
          by_cases he : r = qD
          · subst he
            have hp := p.2.2 qD (Finset.mem_insert_self q asked)
            rw [Function.update_self] at hp
            rw [Function.update_self, hp]
          · rw [Function.update_of_ne he, Function.update_of_ne he])) }
  rw [expectedValue_def, expectedValue_def, tsum_fintype, tsum_fintype]
  have hL : ∀ g : D → Answer,
      Pr[= g | unif (GSeen D asked g0) ⟨g0, gSeen_refl D asked g0⟩] * F g =
      (if GSeen D asked g0 g then (Nat.card {g' : D → Answer // GSeen D asked g0 g'} : ℝ≥0∞)⁻¹ else 0) * F g :=
    fun g => by rw [prob_unif_eq]
  have hR : ∀ y : Answer,
      Pr[= y | ($ᵗ Answer : ProbComp Answer)] *
        expectedValue (unif (GSeen D (insert q asked) (Function.update g0 qD y))
          ⟨Function.update g0 qD y, gSeen_refl D (insert q asked) _⟩) F =
      ∑ g : D → Answer, (Fintype.card Answer : ℝ≥0∞)⁻¹ *
        ((if GSeen D (insert q asked) (Function.update g0 qD y) g then
            (Nat.card {g' : D → Answer // GSeen D (insert q asked) (Function.update g0 qD y) g'} : ℝ≥0∞)⁻¹
          else 0) * F g) := by
    intro y
    rw [probOutput_uniformSample, expectedValue_def, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by rw [prob_unif_eq]
  rw [Finset.sum_congr rfl (fun g _ => hL g), Finset.sum_congr rfl (fun y _ => hR y), Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hinner : ∀ y : Answer,
      (Fintype.card Answer : ℝ≥0∞)⁻¹ *
        ((if GSeen D (insert q asked) (Function.update g0 qD y) g then
            (Nat.card {g' : D → Answer // GSeen D (insert q asked) (Function.update g0 qD y) g'} : ℝ≥0∞)⁻¹
          else 0) * F g) =
      if y = g qD then
        (if GSeen D asked g0 g then
          (Nat.card {g' : D → Answer // GSeen D asked g0 g'} : ℝ≥0∞)⁻¹ * F g else 0)
      else 0 := by
    intro y
    by_cases hy : y = g qD
    · subst hy
      rw [if_pos rfl]
      have hiff : GSeen D (insert q asked) (Function.update g0 qD (g qD)) g ↔ GSeen D asked g0 g := by
        constructor
        · intro hg r hr
          have hne : r ≠ qD := fun he => hnew (by rw [show q = qD.1 from rfl, ← he]; exact hr)
          have := hg r (Finset.mem_insert_of_mem hr)
          rwa [Function.update_of_ne hne] at this
        · intro hg r hr
          by_cases he : r = qD
          · subst he; simp [Function.update_self]
          · have hmem := (Finset.mem_insert.mp hr).resolve_left (fun h1 => he (Subtype.ext h1))
            rw [Function.update_of_ne he]; exact hg r hmem
      by_cases hg : GSeen D asked g0 g
      · rw [if_pos (hiff.mpr hg), if_pos hg, hcard_eq, hcard_prod, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
      · rw [if_neg (fun h => hg (hiff.mp h)), if_neg hg, zero_mul, mul_zero]
    · rw [if_neg hy]
      have hneg : ¬ GSeen D (insert q asked) (Function.update g0 qD y) g := by
        intro hg
        have := hg qD (Finset.mem_insert_self q asked)
        rw [Function.update_self] at this
        exact hy this.symm
      rw [if_neg hneg, zero_mul, mul_zero]
  trans (∑ y : Answer, if y = g qD then
      (if GSeen D asked g0 g then (Nat.card {g' : D → Answer // GSeen D asked g0 g'} : ℝ≥0∞)⁻¹ * F g else 0)
    else 0)
  · by_cases hg : GSeen D asked g0 g <;> simp [hg, Finset.sum_ite_eq']
  · exact Finset.sum_congr rfl (fun y _ => (hinner y).symm)

/-! ### 5. Main Martingale Billing Theorem (`lazy_bill_rec`, `lazy_bill_ideal`, `lazy_bill_htab`) -/

private theorem mem_toFinset_map_fst {cache : List (Query × Answer)} {q : Query} :
    q ∈ (cache.map Prod.fst).toFinset ↔ (cache.lookup q).isSome := by
  induction cache with
  | nil => simp [List.lookup]
  | cons hd tl ih =>
    rcases hd with ⟨q', a'⟩
    by_cases h : q = q'
    · subst h; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne h, h, ih]

/-- **Per-step martingale billing theorem** on `SeenEq spec sd asked ω0 × GSeen D asked g0`.
Zero stopping-time deficit: every non-HMSG query step adds at most `cmpRate`. -/
theorem lazy_bill_rec {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (D : Finset Query) (p : LScript Out) (hdom : InDom D p)
    (cache : List (Query × Answer)) (sd : List Digest) (rem srem : Nat)
    (ω0 : Ω) (g0 : D → Answer) :
    let asked := (cache.map Prod.fst).toFinset
    expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl spec sd asked ω0⟩) (fun ω =>
      expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl D asked g0⟩) fun g =>
        let h := extend D ∅ g
        indP (¬ denseFts (lazyRun spec O ω.2.2 h p cache sd rem srem).2.1 ∧
              lazyBad spec O ω h p cache sd rem srem)) ≤
    cmpRate *
      expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl spec sd asked ω0⟩) (fun ω =>
        expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl D asked g0⟩) fun g =>
          ((lazyRun spec O ω.2.2 (extend D ∅ g) p cache sd rem srem).2.2.1 : ℝ≥0∞)) := by
  induction p generalizing cache sd rem srem ω0 g0 with
  | finish out =>
    intro asked
    simp only [lazyRun, lazyBad, and_false, indP_false, ev_zero, zero_le]
  | hmsg next ih =>
    intro asked
    cases rem with
    | zero =>
      simp only [lazyRun, lazyBad, and_false, indP_false, ev_zero, zero_le]
    | succ rem =>
      exact ih hdom cache sd rem srem ω0 g0
  | sign cd k ih =>
    intro asked
    cases rem with
    | zero =>
      simp only [lazyRun, lazyBad, and_false, indP_false, ev_zero, zero_le]
    | succ rem =>
      cases srem with
      | zero =>
        simp only [lazyRun, lazyBad, and_false, indP_false, ev_zero, zero_le]
      | succ srem =>
        cases cd with
        | none =>
          exact ih none (hdom none) cache sd rem srem ω0 g0
        | some yd =>
          rcases yd with ⟨x, d⟩
          let sd' := d :: sd
          have hsub_sd : ∀ d' ∈ sd, d' ∈ sd' := fun d' hd' => List.mem_cons_of_mem d hd'
          -- Apply `unif_tower` on `ω` refining `SeenEq spec sd asked` → `SeenEq spec sd' asked`.
          let F_lhs : Ω → Ω → ℝ≥0∞ := fun ω1 ω =>
            expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl D asked g0⟩) fun g =>
              let h := extend D ∅ g
              let sig := O.replyOpt ω1.2.2 x d
              indP (¬ denseFts (lazyRun spec O ω.2.2 h (k sig) cache sd' rem srem).2.1 ∧
                    lazyBad spec O ω h (k sig) cache sd' rem srem)
          let F_rhs : Ω → Ω → ℝ≥0∞ := fun ω1 ω =>
            expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl D asked g0⟩) fun g =>
              let sig := O.replyOpt ω1.2.2 x d
              ((lazyRun spec O ω.2.2 (extend D ∅ g) (k sig) cache sd' rem srem).2.2.1 : ℝ≥0∞)
          have hL := unif_tower (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩
            (SeenEq spec sd' asked) (seenEq_refl spec sd' asked)
            (fun _ _ h => seenEq_eq h)
            (fun ω1 ω2 h1 h2 => seenEq_trans h1 (seenEq_mono hsub_sd (Finset.Subset.refl _) h2))
            F_lhs (fun ω1 ω2 h => by
              funext ω'; dsimp only [F_lhs]
              rw [O.replyOpt_seenEq sd' asked ω1 ω2 x d List.mem_cons_self h])
          have hR := unif_tower (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩
            (SeenEq spec sd' asked) (seenEq_refl spec sd' asked)
            (fun _ _ h => seenEq_eq h)
            (fun ω1 ω2 h1 h2 => seenEq_trans h1 (seenEq_mono hsub_sd (Finset.Subset.refl _) h2))
            F_rhs (fun ω1 ω2 h => by
              funext ω'; dsimp only [F_rhs]
              rw [O.replyOpt_seenEq sd' asked ω1 ω2 x d List.mem_cons_self h])
          change expectedValue _ (fun ω => F_lhs ω ω) ≤ cmpRate * expectedValue _ (fun ω => F_rhs ω ω)
          rw [← hL, ← hR, ev_const_mul']
          refine expectedValue_mono _ fun ω1 => ?_
          exact ih (O.replyOpt ω1.2.2 x d) (hdom _) cache sd' rem srem ω1 g0
  | hash q k ih =>
    intro asked
    rcases hdom with ⟨hqD, hdom_k⟩
    cases rem with
    | zero =>
      simp only [lazyRun, lazyBad, and_false, indP_false, ev_zero, zero_le]
    | succ rem =>
      cases hlk : cache.lookup q with
      | some a =>
        -- Cached query: 0 bad probability, +1 to other count.
        have hstep := ih a (hdom_k a) cache sd rem srem ω0 g0
        simp only [lazyRun, lazyBad, hlk]
        calc expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
              expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                indP (¬ denseFts (lazyRun spec O ω.2.2 (extend D ∅ g) (k a) cache sd rem srem).2.1 ∧
                      lazyBad spec O ω (extend D ∅ g) (k a) cache sd rem srem))
            ≤ cmpRate * expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                  ((lazyRun spec O ω.2.2 (extend D ∅ g) (k a) cache sd rem srem).2.2.1 : ℝ≥0∞)) := hstep
          _ ≤ cmpRate * expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                  (((lazyRun spec O ω.2.2 (extend D ∅ g) (k a) cache sd rem srem).2.2.1 + 1 : Nat) : ℝ≥0∞)) := by
              refine mul_le_mul' le_rfl (expectedValue_mono _ fun ω => expectedValue_mono _ fun g => ?_)
              exact Nat.cast_le.mpr (Nat.le_succ _)
      | none =>
        have hq_new : q ∉ asked := by
          intro hm
          have hs := mem_toFinset_map_fst.mp hm
          rw [hlk] at hs; cases hs
        have hsub_ins : asked ⊆ insert q asked := Finset.subset_insert q asked
        have hcache_asked : ∀ a : Answer, (((q, a) :: cache).map Prod.fst).toFinset = insert q asked :=
          fun a => by simp [asked]
        -- Helper: split RHS `((n + 1 : Nat) : ℝ≥0∞) = (n : ℝ≥0∞) + 1`, so `cmpRate * (E[n] + 1) = cmpRate + cmpRate * E[n]`.
        -- Dispatch on Case 1 (`exposed1Ans ω0`), Case 2 (`postCtrAns ω0`), Case 3 (fresh `g q`).
        cases hex1 : exposed1Ans spec O.srchAns sd ω0.2.2 q with
        | some a =>
          -- **Case 1**: `exposed1Ans` is constant `some a` on `SeenEq spec sd asked ω0`.
          have hL_eq : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                  let h := extend D ∅ g
                  indP (¬ denseFts (lazyRun spec O ω.2.2 h (.hash q k) cache sd (rem + 1) srem).2.1 ∧
                        lazyBad spec O ω h (.hash q k) cache sd (rem + 1) srem)) =
              expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                  let h := extend D ∅ g
                  indP (¬ denseFts (lazyRun spec O ω.2.2 h (k a) ((q, a) :: cache) sd rem srem).2.1 ∧
                        lazyBad spec O ω h (k a) ((q, a) :: cache) sd rem srem)) := by
            refine expectedValue_congr_of_support fun ω hω => ?_
            have hmem : SeenEq spec sd asked ω0 ω := by
              unfold unif at hω; rw [support_map, Set.mem_image] at hω
              rcases hω with ⟨x, _, rfl⟩; exact x.2
            have he1 : exposed1Ans spec O.srchAns sd ω.2.2 q = some a :=
              (exposed1Ans_seenEq O hmem q).trans hex1
            simp only [lazyRun, lazyBad, lazyAns, hlk, he1]
          have hR_eq : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                  ((lazyRun spec O ω.2.2 (extend D ∅ g) (.hash q k) cache sd (rem + 1) srem).2.2.1 : ℝ≥0∞)) =
              expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                  (((lazyRun spec O ω.2.2 (extend D ∅ g) (k a) ((q, a) :: cache) sd rem srem).2.2.1 + 1 : Nat) : ℝ≥0∞)) := by
            refine expectedValue_congr_of_support fun ω hω => ?_
            have hmem : SeenEq spec sd asked ω0 ω := by
              unfold unif at hω; rw [support_map, Set.mem_image] at hω
              rcases hω with ⟨x, _, rfl⟩; exact x.2
            have he1 : exposed1Ans spec O.srchAns sd ω.2.2 q = some a :=
              (exposed1Ans_seenEq O hmem q).trans hex1
            simp only [lazyRun, lazyAns, hlk, he1]
          rw [hL_eq, hR_eq]
          -- Refine both `ω` and `g` via `unif_tower` to `insert q asked` and apply IH.
          let F_L : Ω → (D → Answer) → ℝ≥0∞ := fun ω g =>
            indP (¬ denseFts (lazyRun spec O ω.2.2 (extend D ∅ g) (k a) ((q, a) :: cache) sd rem srem).2.1 ∧
                  lazyBad spec O ω (extend D ∅ g) (k a) ((q, a) :: cache) sd rem srem)
          let F_R : Ω → (D → Answer) → ℝ≥0∞ := fun ω g =>
            ((lazyRun spec O ω.2.2 (extend D ∅ g) (k a) ((q, a) :: cache) sd rem srem).2.2.1 : ℝ≥0∞)
          have htw_L : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_L ω)) =
              expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω1 =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (fun g1 =>
                  expectedValue (unif (SeenEq spec sd (insert q asked) ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
                    expectedValue (unif (GSeen D (insert q asked) g1) ⟨g1, gSeen_refl _ _ _⟩) (F_L ω)))) := by
            have h1 := unif_tower (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩
              (SeenEq spec sd (insert q asked)) (seenEq_refl spec sd (insert q asked))
              (fun _ _ h => seenEq_eq h)
              (fun _ _ h1 h2 => seenEq_trans h1 (seenEq_mono (fun _ h => h) hsub_ins h2))
              (fun _ ω => expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_L ω))
              (fun _ _ _ => rfl)
            rw [← h1]
            refine expectedValue_congr_of_support fun ω1 _ => ?_
            rw [ev_swap]
            have h2 := unif_tower (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩
              (GSeen D (insert q asked)) (gSeen_refl D (insert q asked))
              (fun _ _ h => gSeen_eq h)
              (fun _ _ h1 h2 => gSeen_trans h1 (gSeen_mono hsub_ins h2))
              (fun _ g => expectedValue (unif (SeenEq spec sd (insert q asked) ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω => F_L ω g))
              (fun _ _ _ => rfl)
            rw [← h2]
            refine expectedValue_congr_of_support fun g1 _ => ?_
            rw [ev_swap]
          have htw_R : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_R ω)) =
              expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω1 =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (fun g1 =>
                  expectedValue (unif (SeenEq spec sd (insert q asked) ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
                    expectedValue (unif (GSeen D (insert q asked) g1) ⟨g1, gSeen_refl _ _ _⟩) (F_R ω)))) := by
            have h1 := unif_tower (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩
              (SeenEq spec sd (insert q asked)) (seenEq_refl spec sd (insert q asked))
              (fun _ _ h => seenEq_eq h)
              (fun _ _ h1 h2 => seenEq_trans h1 (seenEq_mono (fun _ h => h) hsub_ins h2))
              (fun _ ω => expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_R ω))
              (fun _ _ _ => rfl)
            rw [← h1]
            refine expectedValue_congr_of_support fun ω1 _ => ?_
            rw [ev_swap]
            have h2 := unif_tower (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩
              (GSeen D (insert q asked)) (gSeen_refl D (insert q asked))
              (fun _ _ h => gSeen_eq h)
              (fun _ _ h1 h2 => gSeen_trans h1 (gSeen_mono hsub_ins h2))
              (fun _ g => expectedValue (unif (SeenEq spec sd (insert q asked) ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω => F_R ω g))
              (fun _ _ _ => rfl)
            rw [← h2]
            refine expectedValue_congr_of_support fun g1 _ => ?_
            rw [ev_swap]
          have hle_tail : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_L ω)) ≤
              cmpRate * expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_R ω)) := by
            rw [htw_L, htw_R, ev_const_mul']
            refine expectedValue_mono _ fun ω1 => ?_
            rw [ev_const_mul']
            refine expectedValue_mono _ fun g1 => ?_
            have hstep := ih a (hdom_k a) ((q, a) :: cache) sd rem srem ω1 g1
            simpa only [hcache_asked a, F_L, F_R] using hstep
          exact hle_tail.trans (mul_le_mul' le_rfl (expectedValue_mono _ fun ω => expectedValue_mono _ fun g =>
            Nat.cast_le.mpr (Nat.le_succ _)))
        | none =>
          cases hpc0 : postCtrAns spec sd ω0.2.2 q with
          | some a0 =>
            -- **Case 2**: `postCtrAns` is `some (ans ω)` for every `ω ∈ SeenEq spec sd asked ω0`,
            -- and `ans ω` is constant on `SeenEq spec sd (insert q asked) ω1`.
            let ans : Ω → Answer := fun ω => (postCtrAns spec sd ω.2.2 q).getD 0
            have hans_some : ∀ ω, SeenEq spec sd asked ω0 ω →
                postCtrAns spec sd ω.2.2 q = some (ans ω) := by
              intro ω hω
              have his := (postCtrAns_isSome_seenEq hω q).trans (congrArg Option.isSome hpc0)
              cases hpc : postCtrAns spec sd ω.2.2 q with
              | none => simp [hpc] at his
              | some a => simp [ans, hpc]
            have hans_eq : ∀ ω1 ω2, SeenEq spec sd (insert q asked) ω1 ω2 → ans ω2 = ans ω1 := by
              intro ω1 ω2 h12
              dsimp only [ans]
              rw [postCtrAns_seenEq_insert h12]
            -- Step 2a: Split LHS ≤ E[indP (¬ denseFts sd ∧ EarlyBad)] + E[tail]
            have hsplit : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                    let h := extend D ∅ g
                    indP (¬ denseFts (lazyRun spec O ω.2.2 h (.hash q k) cache sd (rem + 1) srem).2.1 ∧
                          lazyBad spec O ω h (.hash q k) cache sd (rem + 1) srem)) ≤
                expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  indP (¬ denseFts sd ∧ EarlyBad spec sd q ω)) +
                expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                    let h := extend D ∅ g
                    indP (¬ denseFts (lazyRun spec O ω.2.2 h (k (ans ω)) ((q, ans ω) :: cache) sd rem srem).2.1 ∧
                          lazyBad spec O ω h (k (ans ω)) ((q, ans ω) :: cache) sd rem srem)) := by
              rw [← expectedValue_add]
              refine expectedValue_mono_of_support fun ω hω => ?_
              have hmem : SeenEq spec sd asked ω0 ω := by
                unfold unif at hω; rw [support_map, Set.mem_image] at hω
                rcases hω with ⟨x, _, rfl⟩; exact x.2
              have he1 : exposed1Ans spec O.srchAns sd ω.2.2 q = none :=
                (exposed1Ans_seenEq O hmem q).trans hex1
              have hpc : postCtrAns spec sd ω.2.2 q = some (ans ω) := hans_some ω hmem
              have hconst := (ev_const_val (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩)
                (probFailure_unif _ _) (indP (¬ denseFts sd ∧ EarlyBad spec sd q ω))).symm
              rw [hconst, ← expectedValue_add]
              refine expectedValue_mono _ fun g => ?_
              simp only [lazyRun, lazyBad, lazyAns, hlk, he1, hpc]
              refine (indP_mono (fun h => ?_)).trans (indP_or_le _ _)
              rcases h with ⟨hnd_fin, hE | hT⟩
              · exact Or.inl ⟨fun hd => hnd_fin (denseFts_lazyRun_of_dense spec O ω.2.2 _ _ _ _ _ _ hd), hE⟩
              · exact Or.inr ⟨hnd_fin, hT⟩
            -- Step 2b: Bound `E[indP (¬ denseFts sd ∧ EarlyBad)] ≤ cmpRate`.
            have hhead : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  indP (¬ denseFts sd ∧ EarlyBad spec sd q ω)) ≤ cmpRate := by
              rcases Classical.em (denseFts sd) with hd | hnd
              · have h0 : (fun ω => indP (¬ denseFts sd ∧ EarlyBad spec sd q ω)) = fun _ => 0 := by
                  funext ω; rw [indP, cif_neg (fun h => h.1 hd)]
                rw [h0, ev_zero]; exact zero_le
              · rw [ev_indP_eq_prob]
                have hle := query_step_le_rate spec sd asked ω0 q hq_new hnd
                refine le_trans ?_ hle
                have hcall : Pr[fun ω => ¬ denseFts sd ∧ EarlyBad spec sd q ω |
                      unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩] =
                    Pr[fun x : Answer × Ω => ¬ denseFts sd ∧ EarlyBad spec sd q x.2 |
                      call Answer (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩)] := by
                  rw [S2795.Red.Gen.call_eq]
                  exact (ev_const_val ($ᵗ Answer : ProbComp Answer) (by simp) _).symm
                rw [hcall]
                exact probEvent_mono fun x _ hx => Or.inl hx.2
            -- Step 2c: Bound tail via `unif_tower` on `ω` and `g` + IH.
            let F_L : Ω → Ω → (D → Answer) → ℝ≥0∞ := fun ω1 ω g =>
              indP (¬ denseFts (lazyRun spec O ω.2.2 (extend D ∅ g) (k (ans ω1)) ((q, ans ω1) :: cache) sd rem srem).2.1 ∧
                    lazyBad spec O ω (extend D ∅ g) (k (ans ω1)) ((q, ans ω1) :: cache) sd rem srem)
            let F_R : Ω → Ω → (D → Answer) → ℝ≥0∞ := fun ω1 ω g =>
              ((lazyRun spec O ω.2.2 (extend D ∅ g) (k (ans ω1)) ((q, ans ω1) :: cache) sd rem srem).2.2.1 : ℝ≥0∞)
            have htw_L : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_L ω ω)) =
                expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω1 =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (fun g1 =>
                    expectedValue (unif (SeenEq spec sd (insert q asked) ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
                      expectedValue (unif (GSeen D (insert q asked) g1) ⟨g1, gSeen_refl _ _ _⟩) (F_L ω1 ω)))) := by
              have h1 := unif_tower (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩
                (SeenEq spec sd (insert q asked)) (seenEq_refl spec sd (insert q asked))
                (fun _ _ h => seenEq_eq h)
                (fun _ _ h1 h2 => seenEq_trans h1 (seenEq_mono (fun _ h => h) hsub_ins h2))
                (fun ω1 ω => expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_L ω1 ω))
                (fun ω1 ω2 h => by funext ω'; dsimp only [F_L]; rw [hans_eq ω1 ω2 h])
              rw [← h1]
              refine expectedValue_congr_of_support fun ω1 _ => ?_
              rw [ev_swap]
              have h2 := unif_tower (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩
                (GSeen D (insert q asked)) (gSeen_refl D (insert q asked))
                (fun _ _ h => gSeen_eq h)
                (fun _ _ h1 h2 => gSeen_trans h1 (gSeen_mono hsub_ins h2))
                (fun _ g => expectedValue (unif (SeenEq spec sd (insert q asked) ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω => F_L ω1 ω g))
                (fun _ _ _ => rfl)
              rw [← h2]
              refine expectedValue_congr_of_support fun g1 _ => ?_
              rw [ev_swap]
            have htw_R : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_R ω ω)) =
                expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω1 =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (fun g1 =>
                    expectedValue (unif (SeenEq spec sd (insert q asked) ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
                      expectedValue (unif (GSeen D (insert q asked) g1) ⟨g1, gSeen_refl _ _ _⟩) (F_R ω1 ω)))) := by
              have h1 := unif_tower (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩
                (SeenEq spec sd (insert q asked)) (seenEq_refl spec sd (insert q asked))
                (fun _ _ h => seenEq_eq h)
                (fun _ _ h1 h2 => seenEq_trans h1 (seenEq_mono (fun _ h => h) hsub_ins h2))
                (fun ω1 ω => expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_R ω1 ω))
                (fun ω1 ω2 h => by funext ω'; dsimp only [F_R]; rw [hans_eq ω1 ω2 h])
              rw [← h1]
              refine expectedValue_congr_of_support fun ω1 _ => ?_
              rw [ev_swap]
              have h2 := unif_tower (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩
                (GSeen D (insert q asked)) (gSeen_refl D (insert q asked))
                (fun _ _ h => gSeen_eq h)
                (fun _ _ h1 h2 => gSeen_trans h1 (gSeen_mono hsub_ins h2))
                (fun _ g => expectedValue (unif (SeenEq spec sd (insert q asked) ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω => F_R ω1 ω g))
                (fun _ _ _ => rfl)
              rw [← h2]
              refine expectedValue_congr_of_support fun g1 _ => ?_
              rw [ev_swap]
            have htail : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_L ω ω)) ≤
                cmpRate * expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_R ω ω)) := by
              rw [htw_L, htw_R, ev_const_mul']
              refine expectedValue_mono _ fun ω1 => ?_
              rw [ev_const_mul']
              refine expectedValue_mono _ fun g1 => ?_
              have hstep := ih (ans ω1) (hdom_k _) ((q, ans ω1) :: cache) sd rem srem ω1 g1
              simpa only [hcache_asked _, F_L, F_R] using hstep
            -- Step 2d: Combine head + tail = cmpRate * (1 + E[tail_other]) = cmpRate * E[other]
            have hR_eq : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                    ((lazyRun spec O ω.2.2 (extend D ∅ g) (.hash q k) cache sd (rem + 1) srem).2.2.1 : ℝ≥0∞)) =
                1 + expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (F_R ω ω)) := by
              have h1 : (1 : ℝ≥0∞) =
                  expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun _ =>
                    expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) (fun _ => (1 : ℝ≥0∞))) := by
                rw [ev_const_val _ (probFailure_unif _ _) 1, ev_const_val _ (probFailure_unif _ _) 1]
              conv_rhs => rw [h1, ← expectedValue_add]
              refine expectedValue_congr_of_support fun ω hω => ?_
              have hmem : SeenEq spec sd asked ω0 ω := by
                unfold unif at hω; rw [support_map, Set.mem_image] at hω
                rcases hω with ⟨x, _, rfl⟩; exact x.2
              have he1 : exposed1Ans spec O.srchAns sd ω.2.2 q = none :=
                (exposed1Ans_seenEq O hmem q).trans hex1
              have hpc : postCtrAns spec sd ω.2.2 q = some (ans ω) := hans_some ω hmem
              rw [← expectedValue_add]
              refine expectedValue_congr_of_support fun g _ => ?_
              simp only [lazyRun, lazyAns, hlk, he1, hpc, F_R, Nat.cast_add, Nat.cast_one, add_comm]
            rw [hR_eq, mul_add, mul_one]
            exact hsplit.trans (add_le_add hhead htail)
          | none =>
            -- **Case 3**: unexposed query answered by fresh `g ⟨q, hqD⟩`!
            -- Rewrite `unif (GSeen D asked g0)` via `unif_g_split` into `y ← $ᵗ Answer`, `g ← unif (GSeen D (insert q asked) (update g0 q y))`.
            have hL_split : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                    let h := extend D ∅ g
                    indP (¬ denseFts (lazyRun spec O ω.2.2 h (.hash q k) cache sd (rem + 1) srem).2.1 ∧
                          lazyBad spec O ω h (.hash q k) cache sd (rem + 1) srem)) ≤
                expectedValue ($ᵗ Answer : ProbComp Answer) (fun y =>
                  expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) fun ω =>
                    indP (¬ denseFts sd ∧ (EarlyBad spec sd q ω ∨ CollBad spec q ω y))) +
                expectedValue ($ᵗ Answer : ProbComp Answer) (fun y =>
                  expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) fun ω =>
                    expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y))
                        ⟨Function.update g0 ⟨q, hqD⟩ y, gSeen_refl _ _ _⟩) fun g =>
                      let h := extend D ∅ g
                      indP (¬ denseFts (lazyRun spec O ω.2.2 h (k y) ((q, y) :: cache) sd rem srem).2.1 ∧
                            lazyBad spec O ω h (k y) ((q, y) :: cache) sd rem srem)) := by
              rw [← expectedValue_add]
              conv_lhs =>
                arg 2; ext ω
                rw [unif_g_split D asked g0 hqD hq_new]
              rw [ev_swap]
              refine expectedValue_mono_of_support fun y _ => ?_
              rw [← expectedValue_add]
              refine expectedValue_mono_of_support fun ω hω => ?_
              have hmem : SeenEq spec sd asked ω0 ω := by
                unfold unif at hω; rw [support_map, Set.mem_image] at hω
                rcases hω with ⟨x, _, rfl⟩; exact x.2
              have he1 : exposed1Ans spec O.srchAns sd ω.2.2 q = none :=
                (exposed1Ans_seenEq O hmem q).trans hex1
              have hpc : postCtrAns spec sd ω.2.2 q = none := by
                have his := (postCtrAns_isSome_seenEq hmem q).trans (congrArg Option.isSome hpc0)
                cases h : postCtrAns spec sd ω.2.2 q with
                | none => rfl
                | some _ => simp [h] at his
              have hconst := (ev_const_val (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y))
                  ⟨Function.update g0 ⟨q, hqD⟩ y, gSeen_refl _ _ _⟩)
                (probFailure_unif _ _) (indP (¬ denseFts sd ∧ (EarlyBad spec sd q ω ∨ CollBad spec q ω y)))).symm
              rw [hconst, ← expectedValue_add]
              refine expectedValue_mono_of_support fun g hg => ?_
              have hgmem : GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y) g := by
                unfold unif at hg; rw [support_map, Set.mem_image] at hg
                rcases hg with ⟨x, _, rfl⟩; exact x.2
              have hgq : extend D ∅ g q = y := by
                rw [extend_empty_mem D g hqD]
                have := hgmem ⟨q, hqD⟩ (Finset.mem_insert_self q asked)
                rwa [Function.update_self] at this
              simp only [lazyRun, lazyBad, lazyAns, hlk, he1, hpc, hgq]
              refine (indP_mono (fun h => ?_)).trans (indP_or_le _ _)
              rcases h with ⟨hnd_fin, hEC | hT⟩
              · exact Or.inl ⟨fun hd => hnd_fin (denseFts_lazyRun_of_dense spec O ω.2.2 _ _ _ _ _ _ hd), hEC⟩
              · exact Or.inr ⟨hnd_fin, hT⟩
            -- Step 3b: Head term ≤ `cmpRate` directly by `query_step_le_rate`!
            have hhead : expectedValue ($ᵗ Answer : ProbComp Answer) (fun y =>
                  expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) fun ω =>
                    indP (¬ denseFts sd ∧ (EarlyBad spec sd q ω ∨ CollBad spec q ω y))) ≤ cmpRate := by
              rcases Classical.em (denseFts sd) with hd | hnd
              · have h0 : ∀ y, (fun ω => indP (¬ denseFts sd ∧ (EarlyBad spec sd q ω ∨ CollBad spec q ω y))) =
                    fun _ => 0 := fun y => by funext ω; rw [indP, cif_neg (fun h => h.1 hd)]
                simp only [h0, ev_zero]; exact zero_le
              · have heq : expectedValue ($ᵗ Answer : ProbComp Answer) (fun y =>
                    expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) fun ω =>
                      indP (¬ denseFts sd ∧ (EarlyBad spec sd q ω ∨ CollBad spec q ω y))) =
                    Pr[fun x : Answer × Ω => ¬ denseFts sd ∧ (EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1) |
                      call Answer (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩)] := by
                  rw [S2795.Red.Gen.call_eq]
                  refine expectedValue_congr_of_support fun y _ => ev_indP_eq_prob _ _
                rw [heq]
                exact (probEvent_mono fun x _ hx => hx.2).trans
                  (query_step_le_rate spec sd asked ω0 q hq_new hnd)
            -- Step 3c: Tail term via `unif_tower` on `ω` + IH!
            have htail : expectedValue ($ᵗ Answer : ProbComp Answer) (fun y =>
                  expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) fun ω =>
                    expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y))
                        ⟨Function.update g0 ⟨q, hqD⟩ y, gSeen_refl _ _ _⟩) fun g =>
                      let h := extend D ∅ g
                      indP (¬ denseFts (lazyRun spec O ω.2.2 h (k y) ((q, y) :: cache) sd rem srem).2.1 ∧
                            lazyBad spec O ω h (k y) ((q, y) :: cache) sd rem srem)) ≤
                cmpRate * expectedValue ($ᵗ Answer : ProbComp Answer) (fun y =>
                  expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) fun ω =>
                    expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y))
                        ⟨Function.update g0 ⟨q, hqD⟩ y, gSeen_refl _ _ _⟩) fun g =>
                      ((lazyRun spec O ω.2.2 (extend D ∅ g) (k y) ((q, y) :: cache) sd rem srem).2.2.1 : ℝ≥0∞)) := by
              rw [ev_const_mul']
              refine expectedValue_mono _ fun y => ?_
              have htw1 := unif_tower (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩
                (SeenEq spec sd (insert q asked)) (seenEq_refl spec sd (insert q asked))
                (fun _ _ h => seenEq_eq h)
                (fun _ _ h1 h2 => seenEq_trans h1 (seenEq_mono (fun _ h => h) hsub_ins h2))
                (fun _ ω => expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y))
                    ⟨Function.update g0 ⟨q, hqD⟩ y, gSeen_refl _ _ _⟩) fun g =>
                  let h := extend D ∅ g
                  indP (¬ denseFts (lazyRun spec O ω.2.2 h (k y) ((q, y) :: cache) sd rem srem).2.1 ∧
                        lazyBad spec O ω h (k y) ((q, y) :: cache) sd rem srem))
                (fun _ _ _ => rfl)
              have htw2 := unif_tower (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩
                (SeenEq spec sd (insert q asked)) (seenEq_refl spec sd (insert q asked))
                (fun _ _ h => seenEq_eq h)
                (fun _ _ h1 h2 => seenEq_trans h1 (seenEq_mono (fun _ h => h) hsub_ins h2))
                (fun _ ω => expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y))
                    ⟨Function.update g0 ⟨q, hqD⟩ y, gSeen_refl _ _ _⟩) fun g =>
                  ((lazyRun spec O ω.2.2 (extend D ∅ g) (k y) ((q, y) :: cache) sd rem srem).2.2.1 : ℝ≥0∞))
                (fun _ _ _ => rfl)
              rw [← htw1, ← htw2, ev_const_mul']
              refine expectedValue_mono _ fun ω1 => ?_
              have hstep := ih y (hdom_k y) ((q, y) :: cache) sd rem srem ω1 (Function.update g0 ⟨q, hqD⟩ y)
              simpa only [hcache_asked y] using hstep
            -- Step 3d: Identify RHS = `1 + E[tail_other]` via `unif_g_split`
            have hR_eq : expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun ω =>
                  expectedValue (unif (GSeen D asked g0) ⟨g0, gSeen_refl _ _ _⟩) fun g =>
                    ((lazyRun spec O ω.2.2 (extend D ∅ g) (.hash q k) cache sd (rem + 1) srem).2.2.1 : ℝ≥0∞)) =
                1 + expectedValue ($ᵗ Answer : ProbComp Answer) (fun y =>
                  expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) fun ω =>
                    expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y))
                        ⟨Function.update g0 ⟨q, hqD⟩ y, gSeen_refl _ _ _⟩) fun g =>
                      ((lazyRun spec O ω.2.2 (extend D ∅ g) (k y) ((q, y) :: cache) sd rem srem).2.2.1 : ℝ≥0∞)) := by
              have h1 : (1 : ℝ≥0∞) =
                  expectedValue ($ᵗ Answer : ProbComp Answer) (fun _ =>
                    expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun _ =>
                      expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ 0))
                        ⟨Function.update g0 ⟨q, hqD⟩ 0, gSeen_refl _ _ _⟩) (fun _ => (1 : ℝ≥0∞)))) := by
                rw [ev_const_val _ (probFailure_unif _ _) 1, ev_const_val _ (probFailure_unif _ _) 1,
                    ev_const_val ($ᵗ Answer : ProbComp Answer) (by simp) 1]
              conv_lhs =>
                arg 2; ext ω
                rw [unif_g_split D asked g0 hqD hq_new]
              rw [ev_swap]
              have h1' : (1 : ℝ≥0∞) =
                  expectedValue ($ᵗ Answer : ProbComp Answer) (fun y =>
                    expectedValue (unif (SeenEq spec sd asked ω0) ⟨ω0, seenEq_refl _ _ _ _⟩) (fun _ =>
                      expectedValue (unif (GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y))
                        ⟨Function.update g0 ⟨q, hqD⟩ y, gSeen_refl _ _ _⟩) (fun _ => (1 : ℝ≥0∞)))) := by
                simp only [ev_const_val _ (probFailure_unif _ _) 1]
                exact (ev_const_val ($ᵗ Answer : ProbComp Answer) (by simp) 1).symm
              conv_rhs => rw [h1', ← expectedValue_add]
              refine expectedValue_congr_of_support fun y _ => ?_
              rw [← expectedValue_add]
              refine expectedValue_congr_of_support fun ω hω => ?_
              have hmem : SeenEq spec sd asked ω0 ω := by
                unfold unif at hω; rw [support_map, Set.mem_image] at hω
                rcases hω with ⟨x, _, rfl⟩; exact x.2
              have he1 : exposed1Ans spec O.srchAns sd ω.2.2 q = none :=
                (exposed1Ans_seenEq O hmem q).trans hex1
              have hpc : postCtrAns spec sd ω.2.2 q = none := by
                have his := (postCtrAns_isSome_seenEq hmem q).trans (congrArg Option.isSome hpc0)
                cases h : postCtrAns spec sd ω.2.2 q with
                | none => rfl
                | some _ => simp [h] at his
              rw [← expectedValue_add]
              refine expectedValue_congr_of_support fun g hg => ?_
              have hgmem : GSeen D (insert q asked) (Function.update g0 ⟨q, hqD⟩ y) g := by
                unfold unif at hg; rw [support_map, Set.mem_image] at hg
                rcases hg with ⟨x, _, rfl⟩; exact x.2
              have hgq : extend D ∅ g q = y := by
                rw [extend_empty_mem D g hqD]
                have := hgmem ⟨q, hqD⟩ (Finset.mem_insert_self q asked)
                rwa [Function.update_self] at this
              simp only [lazyRun, lazyAns, hlk, he1, hpc, hgq, Nat.cast_add, Nat.cast_one, add_comm]
            rw [hR_eq, mul_add, mul_one]
            exact hL_split.trans (add_le_add hhead htail)

/-- Ideal-table expectation bound for any script distribution `P_script : Ω → ProbComp (LScript Out)`
depending only on `SeenEq spec [] ∅` (i.e. `TopInfo` + `rootPkVal`) and supported on `InDom D`. -/
theorem lazy_bill_ideal {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (D : Finset Query) (P_script : Ω → ProbComp (LScript Out))
    (hP_top : ∀ ω0 ω, SeenEq spec [] ∅ ω0 ω → P_script ω = P_script ω0)
    (hP_dom : ∀ ω p, p ∈ support (P_script ω) → InDom D p)
    (rem srem : Nat) :
    expectedValue ($ᵗ Ω : ProbComp Ω) (fun ω =>
      expectedValue (tableDraw D) fun g =>
        expectedValue (P_script ω) fun p =>
          let h := extend D ∅ g
          indP (¬ denseFts (lazyRun spec O ω.2.2 h p [] [] rem srem).2.1 ∧
                lazyBad spec O ω h p [] [] rem srem)) ≤
    cmpRate *
      expectedValue ($ᵗ Ω : ProbComp Ω) (fun ω =>
        expectedValue (tableDraw D) fun g =>
          expectedValue (P_script ω) fun p =>
            ((lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞)) := by
  obtain ⟨ω_init⟩ : Nonempty Ω := inferInstance
  let g_init : D → Answer := fun _ => 0
  rw [← ev_unif_true (h := ⟨ω_init, trivial⟩), ← ev_unif_true (h := ⟨ω_init, trivial⟩)]
  have htwL := unif_tower (fun _ : Ω => True) ⟨ω_init, trivial⟩
    (SeenEq spec [] ∅) (seenEq_refl spec [] ∅) (fun _ _ h => seenEq_eq h)
    (fun _ _ _ _ => trivial)
    (fun ω1 ω => expectedValue (tableDraw D) fun g =>
      expectedValue (P_script ω1) fun p =>
        let h := extend D ∅ g
        indP (¬ denseFts (lazyRun spec O ω.2.2 h p [] [] rem srem).2.1 ∧
              lazyBad spec O ω h p [] [] rem srem))
    (fun ω1 ω2 h => by funext ω'; rw [hP_top ω1 ω2 h])
  have htwR := unif_tower (fun _ : Ω => True) ⟨ω_init, trivial⟩
    (SeenEq spec [] ∅) (seenEq_refl spec [] ∅) (fun _ _ h => seenEq_eq h)
    (fun _ _ _ _ => trivial)
    (fun ω1 ω => expectedValue (tableDraw D) fun g =>
      expectedValue (P_script ω1) fun p =>
        ((lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞))
    (fun ω1 ω2 h => by funext ω'; rw [hP_top ω1 ω2 h])
  rw [← htwL, ← htwR, ev_const_mul']
  refine expectedValue_mono _ fun ω1 => ?_
  -- Swap `P_script ω1` outside `unif (SeenEq ...)` and `tableDraw D`.
  have hswL : expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
        expectedValue (tableDraw D) fun g =>
          expectedValue (P_script ω1) fun p =>
            indP (¬ denseFts (lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.1 ∧
                  lazyBad spec O ω (extend D ∅ g) p [] [] rem srem)) =
      expectedValue (P_script ω1) fun p =>
        expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) fun ω =>
          expectedValue (unif (GSeen D ∅ g_init) ⟨g_init, gSeen_refl _ _ _⟩) fun g =>
            indP (¬ denseFts (lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.1 ∧
                  lazyBad spec O ω (extend D ∅ g) p [] [] rem srem) := by
    calc expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
            expectedValue (tableDraw D) fun g =>
              expectedValue (P_script ω1) fun p =>
                indP (¬ denseFts (lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.1 ∧
                      lazyBad spec O ω (extend D ∅ g) p [] [] rem srem))
        = expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
            expectedValue (P_script ω1) fun p =>
              expectedValue (tableDraw D) fun g =>
                indP (¬ denseFts (lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.1 ∧
                      lazyBad spec O ω (extend D ∅ g) p [] [] rem srem)) := by
            refine expectedValue_congr_of_support fun ω _ => ev_swap _ _ _
      _ = expectedValue (P_script ω1) (fun p =>
            expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) fun ω =>
              expectedValue (tableDraw D) fun g =>
                indP (¬ denseFts (lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.1 ∧
                      lazyBad spec O ω (extend D ∅ g) p [] [] rem srem)) := ev_swap _ _ _
      _ = _ := by
            refine expectedValue_congr_of_support fun p _ =>
              expectedValue_congr_of_support fun ω _ => (unif_g_empty D g_init _).symm
  have hswR : expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
        expectedValue (tableDraw D) fun g =>
          expectedValue (P_script ω1) fun p =>
            ((lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞)) =
      expectedValue (P_script ω1) fun p =>
        expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) fun ω =>
          expectedValue (unif (GSeen D ∅ g_init) ⟨g_init, gSeen_refl _ _ _⟩) fun g =>
            ((lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞) := by
    calc expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
            expectedValue (tableDraw D) fun g =>
              expectedValue (P_script ω1) fun p =>
                ((lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞))
        = expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) (fun ω =>
            expectedValue (P_script ω1) fun p =>
              expectedValue (tableDraw D) fun g =>
                ((lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞)) := by
            refine expectedValue_congr_of_support fun ω _ => ev_swap _ _ _
      _ = expectedValue (P_script ω1) (fun p =>
            expectedValue (unif (SeenEq spec [] ∅ ω1) ⟨ω1, seenEq_refl _ _ _ _⟩) fun ω =>
              expectedValue (tableDraw D) fun g =>
                ((lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞)) := ev_swap _ _ _
      _ = _ := by
            refine expectedValue_congr_of_support fun p _ =>
              expectedValue_congr_of_support fun ω _ => (unif_g_empty D g_init _).symm
  rw [hswL, hswR, ev_const_mul']
  refine expectedValue_mono_of_support fun p hp => ?_
  have hrec := lazy_bill_rec spec O D p (hP_dom ω1 p hp) [] [] rem srem ω1 g_init
  simpa only [List.map_nil, List.toFinset_nil] using hrec

/-- Real `HTab` expectation bound obtained by sandwiching `lazy_bill_ideal` with
`ev_htab_le_ideal` and `ev_ideal_le_htab` (total two-sided bias `K_BIAS * K_BIAS ≤ 1 + 2^{-80}`). -/
theorem lazy_bill_htab {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (D : Finset Query) (P_script : Ω → ProbComp (LScript Out))
    (hP_top : ∀ ω0 ω, SeenEq spec [] ∅ ω0 ω → P_script ω = P_script ω0)
    (hP_dom : ∀ ω p, p ∈ support (P_script ω) → InDom D p)
    (rem srem : Nat) :
    expectedValue ($ᵗ Seed : ProbComp Seed) (fun seed =>
      expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
        expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
          expectedValue (tableDraw D) fun g =>
            expectedValue (P_script (seed, r, toIdeal c)) fun p =>
              let h := extend D ∅ g
              indP (¬ denseFts (lazyRun spec O (toIdeal c) h p [] [] rem srem).2.1 ∧
                    lazyBad spec O (seed, r, toIdeal c) h p [] [] rem srem)) ≤
    K_BIAS * K_BIAS * cmpRate *
      expectedValue ($ᵗ Seed : ProbComp Seed) (fun seed =>
        expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
          expectedValue ($ᵗ HTab : ProbComp HTab) fun c =>
            expectedValue (tableDraw D) fun g =>
              expectedValue (P_script (seed, r, toIdeal c)) fun p =>
                ((lazyRun spec O (toIdeal c) (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞)) := by
  let L_of : Ω → ℝ≥0∞ := fun ω =>
    expectedValue (tableDraw D) fun g =>
      expectedValue (P_script ω) fun p =>
        let h := extend D ∅ g
        indP (¬ denseFts (lazyRun spec O ω.2.2 h p [] [] rem srem).2.1 ∧
              lazyBad spec O ω h p [] [] rem srem)
  let R_of : Ω → ℝ≥0∞ := fun ω =>
    expectedValue (tableDraw D) fun g =>
      expectedValue (P_script ω) fun p =>
        ((lazyRun spec O ω.2.2 (extend D ∅ g) p [] [] rem srem).2.2.1 : ℝ≥0∞)
  have h1 : expectedValue ($ᵗ Seed : ProbComp Seed) (fun seed =>
        expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
          expectedValue ($ᵗ HTab : ProbComp HTab) fun c => L_of (seed, r, toIdeal c)) ≤
      K_BIAS * expectedValue ($ᵗ Ω : ProbComp Ω) L_of := by
    rw [ev_prod (A := Seed) (B := Seed × IdealTab)]
    conv_rhs =>
      arg 2; arg 2; ext seed
      rw [ev_prod (A := Seed) (B := IdealTab)]
    rw [ev_const_mul']
    refine expectedValue_mono _ fun seed => ?_
    rw [ev_const_mul']
    refine expectedValue_mono _ fun r => ?_
    exact ev_htab_le_ideal (fun ic => L_of (seed, r, ic))
  have h2 : expectedValue ($ᵗ Ω : ProbComp Ω) L_of ≤
      cmpRate * expectedValue ($ᵗ Ω : ProbComp Ω) R_of :=
    lazy_bill_ideal spec O D P_script hP_top hP_dom rem srem
  have h3 : expectedValue ($ᵗ Ω : ProbComp Ω) R_of ≤
      K_BIAS * expectedValue ($ᵗ Seed : ProbComp Seed) (fun seed =>
        expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
          expectedValue ($ᵗ HTab : ProbComp HTab) fun c => R_of (seed, r, toIdeal c)) := by
    rw [ev_prod (A := Seed) (B := Seed × IdealTab)]
    conv_lhs =>
      arg 2; ext seed
      rw [ev_prod (A := Seed) (B := IdealTab)]
    rw [ev_const_mul']
    refine expectedValue_mono _ fun seed => ?_
    rw [ev_const_mul']
    refine expectedValue_mono _ fun r => ?_
    exact ev_ideal_le_htab (fun ic => R_of (seed, r, ic))
  calc expectedValue ($ᵗ Seed : ProbComp Seed) (fun seed =>
        expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
          expectedValue ($ᵗ HTab : ProbComp HTab) fun c => L_of (seed, r, toIdeal c))
      ≤ K_BIAS * expectedValue ($ᵗ Ω : ProbComp Ω) L_of := h1
    _ ≤ K_BIAS * (cmpRate * expectedValue ($ᵗ Ω : ProbComp Ω) R_of) := mul_le_mul' le_rfl h2
    _ ≤ K_BIAS * (cmpRate * (K_BIAS * expectedValue ($ᵗ Seed : ProbComp Seed) fun seed =>
          expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
            expectedValue ($ᵗ HTab : ProbComp HTab) fun c => R_of (seed, r, toIdeal c))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl h3)
    _ = K_BIAS * K_BIAS * cmpRate * _ := by ring

/-! ### 6. Deterministic Coupling & Bad-Event Avoidance (`AgreesAll`, `lazy_coupled`) -/

/-- Exact oracle agreement contract between background `g` and planted oracle `h`. -/
structure AgreesAll (spec : IdealSpec) (O : LazyOracle spec)
    (seed : Seed) (ic : IdealTab) (g h : Hash) : Prop where
  agrees_exposed1 : ∀ sd q a, exposed1Ans spec O.srchAns sd ic q = some a → h q = a
  agrees_postCtr : ∀ sd q a, postCtrAns spec sd ic q = some a → h q = a
  agrees_unplanted : ∀ sd q,
    exposed1Ans spec O.srchAns sd ic q = none →
    postCtrAns spec sd ic q = none →
    ¬ FtsEarlyHit seed (ofIdeal ic) sd q →
    ¬ HtEarlyHit seed (ofIdeal ic) (spec.S ic) (spec.srchQ ic) sd q →
    h q = g q

/-- Real execution on oracle `h` returning `(output, final_sd, asked_non_hmsg_queries)`. -/
noncomputable def realRun {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (ic : IdealTab) (h : Hash) :
    LScript Out → List Digest → Nat → Nat → Option Out × List Digest × List Query
  | .finish out, sd, _, _ => (some out, sd, [])
  | .hmsg _, sd, 0, _ => (none, sd, [])
  | .hmsg next, sd, rem + 1, srem => realRun spec O ic h next sd rem srem
  | .hash _ _, sd, 0, _ => (none, sd, [])
  | .hash q k, sd, rem + 1, srem =>
      let res := realRun spec O ic h (k (h q)) sd rem srem
      (res.1, res.2.1, q :: res.2.2)
  | .sign _ _, sd, 0, _ => (none, sd, [])
  | .sign _ _, sd, _ + 1, 0 => (none, sd, [])
  | .sign cd k, sd, rem + 1, srem + 1 =>
      let sd' := match cd with | none => sd | some (_, d) => d :: sd
      let sig := cd.bind fun y => O.replyOpt ic y.1 y.2
      realRun spec O ic h (k sig) sd' rem srem

/-- All six bad-event exclusions required by `CodeWReplay.coupled`, `fts_binding`, and `ht_binding`. -/
def QuerySafe (spec : IdealSpec) (ω : Ω) (h : Hash) (final_sd : List Digest) (q : Query) : Prop :=
  ¬ SaltHit1 q ω.2.1 ∧
  ¬ FtsEarlyHit ω.1 (ofIdeal ω.2.2) final_sd q ∧
  ¬ FtsCollHit ω.1 (ofIdeal ω.2.2) h q ∧
  ¬ HtEarlyHit ω.1 (ofIdeal ω.2.2) (spec.S ω.2.2) (spec.srchQ ω.2.2) final_sd q ∧
  ¬ HtCollHit (ofIdeal ω.2.2) (spec.S ω.2.2) (spec.srchQ ω.2.2) final_sd q (h q) ∧
  ¬ HtCtrCollHit (ofIdeal ω.2.2) (spec.S ω.2.2) final_sd q (h q)

private theorem keyExposedHt_mono {c : HTab} {S : HtSpec c} {sd1 sd2 : List Digest}
    (hsub : ∀ d ∈ sd1, d ∈ sd2) {lf : LeafIdx} {ci : Fin (L lf.1.val)} {st : Fin (w lf.1.val - 1)}
    (h : KeyExposedHt S sd1 (.chain ⟨lf, ci, st⟩)) :
    KeyExposedHt S sd2 (.chain ⟨lf, ci, st⟩) := by
  rcases h with ⟨hls1, hle1⟩
  have hls2 : LeafSigned sd2 lf := by
    rcases hls1 with ⟨d, hd, h1, h2⟩; exact ⟨d, hsub d hd, h1, h2⟩
  refine ⟨hls2, ?_⟩
  have hiw : issuedWord S sd1 lf = issuedWord S sd2 lf := by
    unfold issuedWord; rw [if_pos hls1, if_pos hls2]
  rwa [← hiw]

private theorem htEarlyHit_mono {seed : Seed} {c : HTab} {S : HtSpec c}
    {srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query}
    {sd1 sd2 : List Digest} (hsub : ∀ d ∈ sd1, d ∈ sd2) {q : Query}
    (h : HtEarlyHit seed c S srchQ sd2 q) : HtEarlyHit seed c S srchQ sd1 q := by
  rcases h with h1 | ⟨lf, ci, st, hne, hq⟩ | ⟨lf, hne, hq⟩ | ⟨p, i, hne, hq⟩ |
      ⟨l, tr, hne, hq⟩ | ⟨hnil, pair, hv, hq⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨lf, ci, st, fun h1 => hne (keyExposedHt_mono hsub h1), hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨lf, fun ⟨d, hd, h1, h2⟩ => hne ⟨d, hsub d hd, h1, h2⟩, hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, i, fun ⟨d, hd, hp⟩ => hne ⟨d, hsub d hd, hp⟩, hq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, tr, fun ⟨d, hd, ht⟩ => hne ⟨d, hsub d hd, ht⟩, hq⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, pair, hv, hq⟩))))
    cases sd1 with
    | nil => rfl
    | cons d _ => exact absurd (hsub d List.mem_cons_self) (by simp [hnil])

private theorem ftsEarlyHit_mono {seed : Seed} {c : HTab} {sd1 sd2 : List Digest}
    (hsub : ∀ d ∈ sd1, d ∈ sd2) {q : Query}
    (h : FtsEarlyHit seed c sd2 q) : FtsEarlyHit seed c sd1 q := by
  rcases h with ⟨k, hne, hq⟩
  exact ⟨k, fun h1 => hne (KeyExposedFts_mono hsub h1), hq⟩

theorem htBlock_header_eq {tag1 tag2 l1 l2 tr1 tr2 idx1 idx2 c1 c2 st1 st2 ctr1 ctr2 : Nat}
    {a1 a2 b1 b2 d1 d2 : Node}
    (ht1 : tag1 < 256) (ht2 : tag2 < 256)
    (hl1 : l1 < 4) (hl2 : l2 < 4)
    (htr1 : tr1 < 2 ^ 37) (htr2 : tr2 < 2 ^ 37)
    (hi1 : idx1 < 1024) (hi2 : idx2 < 1024)
    (heq : asQuery (HT.block tag1 l1 tr1 idx1 c1 st1 ctr1 a1 b1 d1) =
           asQuery (HT.block tag2 l2 tr2 idx2 c2 st2 ctr2 a2 b2 d2)) :
    tag1 = tag2 ∧ l1 = l2 ∧ tr1 = tr2 ∧ idx1 = idx2 := by
  have hb := congrArg (fun x => x.toNat % 2 ^ 57) (asQuery_inj heq)
  simp only [HT.block, BitVec.toNat_ofNat] at hb
  rw [Nat.mod_mod_of_dvd _ (show 2 ^ 57 ∣ 2 ^ 512 by decide),
      Nat.mod_mod_of_dvd _ (show 2 ^ 57 ∣ 2 ^ 512 by decide)] at hb
  have hmod : ∀ tag l tr idx c st ctr (a b d : Node), tag < 256 → l < 4 → tr < 2 ^ 37 → idx < 1024 →
      (tag + 256 * (l + 4 * (tr + 2 ^ 37 * (idx + 1024 * (c + 32 * (st + 128 * ctr)))) +
        2 ^ 96 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * d.toNat)))) % 2 ^ 57 =
      tag + 256 * (l + 4 * (tr + 2 ^ 37 * idx)) := by
    intro tag l tr idx c st ctr a b d ht hl htr hi
    have hsplit : tag + 256 * (l + 4 * (tr + 2 ^ 37 * (idx + 1024 * (c + 32 * (st + 128 * ctr)))) +
        2 ^ 96 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * d.toNat))) =
      (tag + 256 * (l + 4 * (tr + 2 ^ 37 * idx))) +
        2 ^ 57 * ((c + 32 * (st + 128 * ctr)) + 2 ^ 47 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * d.toNat))) := by
      ring
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod _ _ _ _ _ _ _ _ _ _ ht1 hl1 htr1 hi1,
      hmod _ _ _ _ _ _ _ _ _ _ ht2 hl2 htr2 hi2] at hb
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem exposed1_querySafe {spec : IdealSpec} (O : LazyOracle spec)
    {ω : Ω} {h : Hash} {sd1 sd2 : List Digest} (hsub : ∀ d ∈ sd1, d ∈ sd2)
    {q : Query} {a : Answer} (hex : exposed1Ans spec O.srchAns sd1 ω.2.2 q = some a) :
    QuerySafe spec ω h sd2 q := by
  unfold exposed1Ans at hex
  dsimp only at hex
  split_ifs at hex with ht64 ht5 ht6 ht7 ht8
  · -- tag 64 (exposed FTS)
    rcases Classical.em (∃ k : FtsKey, KeyExposedFts sd1 k ∧
        q = asQuery (wire k.site (ftsArgs 0 (ofIdeal ω.2.2) k).1 (ftsArgs 0 (ofIdeal ω.2.2) k).2)) with h0 | h0
    · rcases h0 with ⟨k0, hk0, hq0⟩
      refine ⟨no_salt_top (by omega) ω, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨k, hne, hq⟩
        have hkeq : k = k0 := ftsKey_eq_of_wire (hq.symm.trans hq0)
        subst hkeq; exact hne (KeyExposedFts_mono hsub hk0)
      · rintro ⟨k, _, a', b', hq, hneq, _⟩
        have hkeq : k = k0 := ftsKey_eq_of_wire (hq.symm.trans hq0)
        subst hkeq
        apply hneq
        rw [hq0]; unfold ftsLoc
        rw [ftsArgs_indep_seed (seed1 := ω.1) (seed2 := 0) (keyExposedFts_ne_seed hk0)]
      · rintro (h1 | h2 | h3 | h4 | h5 | h6)
        · exact no_prfE_top (by omega) ω h1
        · exact no_chainE_top (spec := spec) (by omega) ω h2
        · exact no_leafE_top (by omega) ω h3
        · exact no_ctrE_top (by omega) ω h4
        · exact no_srchE_top (spec := spec) (by omega) (by omega) ω h5
        · exact no_rootE_top (spec := spec) (by omega) ω h6
      · intro hc
        rcases htCollHit_imp_any hc with h1 | h2 | h3 | h4 | h5 | h6
        · exact no_chainC_top (by omega) ω (h q) h1
        · exact no_leafC_top (by omega) ω (h q) h2
        · exact no_parC_top (spec := spec) (by omega) ω (h q) h3
        · exact no_rootC_top (spec := spec) (by omega) ω (h q) h4
        · exact no_wordC0_top (spec := spec) (by omega) ω (h q) h5
        · exact no_wordC1_top (spec := spec) (by omega) ω (h q) h6
      · rintro ⟨p, ctr, ctr0, ds, hlt, _, hq, _, _, _⟩
        have ht8' : q.2.toNat % 256 = 8 := by rw [hq]; exact htBlock_tag (by decide)
        omega
    · rw [cif_neg h0] at hex; cases hex
  · -- tag 5 (exposed HT chain)
    rcases Classical.em (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
        KeyExposedHt (spec.S ω.2.2) sd1 (.chain ⟨lf, ci, st⟩) ∧
        q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
          (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds (ofIdeal ω.2.2) lf)
          (chainInput (ofIdeal ω.2.2) lf ci st))) with h0 | h0
    · rcases h0 with ⟨lf0, ci0, st0, hex0, hq0⟩
      refine ⟨no_salt_top (by omega) ω, no_ftsE_top (by omega) ω, no_ftsC_top (by omega) ω (h q), ?_, ?_, ?_⟩
      · rintro (h1 | ⟨lf, ci, st, hne, hq⟩ | h3 | h4 | h5 | h6)
        · exact no_prfE_top (by omega) ω h1
        · have hceq := step_key_eq (hq.symm.trans hq0)
          cases hceq; exact hne (keyExposedHt_mono hsub hex0)
        · exact no_leafE_top (by omega) ω h3
        · exact no_ctrE_top (by omega) ω h4
        · exact no_srchE_top (spec := spec) (by omega) (by omega) ω h5
        · exact no_rootE_top (spec := spec) (by omega) ω h6
      · intro hc
        rcases htCollHit_imp_any hc with ⟨lf, ci, st, es, x, hq, hneq, _⟩ | h2 | h3 | h4 | h5 | h6
        · have hceq := step_key_eq (hq.symm.trans hq0)
          cases hceq; exact hneq hq0
        · exact no_leafC_top (by omega) ω (h q) h2
        · exact no_parC_top (spec := spec) (by omega) ω (h q) h3
        · exact no_rootC_top (spec := spec) (by omega) ω (h q) h4
        · exact no_wordC0_top (spec := spec) (by omega) ω (h q) h5
        · exact no_wordC1_top (spec := spec) (by omega) ω (h q) h6
      · rintro ⟨p, ctr, ctr0, ds, _, _, hq, _, _, _⟩
        have ht8' : q.2.toNat % 256 = 8 := by rw [hq]; exact htBlock_tag (by decide)
        omega
    · rw [cif_neg h0] at hex; cases hex
  · -- tag 6 (exposed HT leaf)
    rcases Classical.em (∃ lf : LeafIdx, LeafSigned sd1 lf ∧
        q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds (ofIdeal ω.2.2) lf))) with h0 | h0
    · rcases h0 with ⟨lf0, hls0, hq0⟩
      refine ⟨no_salt_top (by omega) ω, no_ftsE_top (by omega) ω, no_ftsC_top (by omega) ω (h q), ?_, ?_, ?_⟩
      · rintro (h1 | h2 | ⟨lf, hne, hq⟩ | h4 | h5 | h6)
        · exact no_prfE_top (by omega) ω h1
        · exact no_chainE_top (spec := spec) (by omega) ω h2
        · have hle := leafBlock_key_eq (hq.symm.trans hq0)
          subst hle; rcases hls0 with ⟨d, hd, h1, h2⟩; exact hne ⟨d, hsub d hd, h1, h2⟩
        · exact no_ctrE_top (by omega) ω h4
        · exact no_srchE_top (spec := spec) (by omega) (by omega) ω h5
        · exact no_rootE_top (spec := spec) (by omega) ω h6
      · intro hc
        rcases htCollHit_imp_any hc with h1 | ⟨lf, ts, hq, hneq, _⟩ | h3 | h4 | h5 | h6
        · exact no_chainC_top (by omega) ω (h q) h1
        · have hle := leafBlock_key_eq (hq.symm.trans hq0)
          subst hle; exact hneq hq0
        · exact no_parC_top (spec := spec) (by omega) ω (h q) h3
        · exact no_rootC_top (spec := spec) (by omega) ω (h q) h4
        · exact no_wordC0_top (spec := spec) (by omega) ω (h q) h5
        · exact no_wordC1_top (spec := spec) (by omega) ω (h q) h6
      · rintro ⟨p, ctr, ctr0, ds, _, _, hq, _, _, _⟩
        have ht8' : q.2.toNat % 256 = 8 := by rw [hq]; exact htBlock_tag (by decide)
        omega
    · rw [cif_neg h0] at hex; cases hex
  · -- tag 7 (exposed root OR exposed parent search)
    rcases Classical.em (sd1 ≠ [] ∧ ∃ pair, (spec.S ω.2.2).srchVal l3 tr3 = some pair ∧
        q = asQuery (HT.parent 3 0 0 8 0 (nodes pair))) with hr0 | hr0
    · rcases hr0 with ⟨hne1, pair0, hv0, hq0⟩
      refine ⟨no_salt_top (by omega) ω, no_ftsE_top (by omega) ω, no_ftsC_top (by omega) ω (h q), ?_, ?_, ?_⟩
      · rintro (h1 | h2 | h3 | h4 | ⟨l, tr, _, hqs⟩ | ⟨hnil, _, _, _⟩)
        · exact no_prfE_top (by omega) ω h1
        · exact no_chainE_top (spec := spec) (by omega) ω h2
        · exact no_leafE_top (by omega) ω h3
        · exact no_ctrE_top (by omega) ω h4
        · rcases spec.srchQ_shape ω.2.2 l tr q hqs with
            ⟨idx, hght, salt, ab, hidx, hhght, hsalt, hq, _⟩ | ⟨_, _, _, _, hq⟩
          · have hf := htBlock_fields (by decide) (by decide) l.isLt (by decide)
              (lt_trans tr.isLt (treeCount_lt_2p37 l)) (by decide) hidx (by decide)
              (by have := ht_le_10 l; omega) (by decide) hsalt (by decide) (by decide) (by decide)
              (hq.symm.trans hq0)
            have hl3 : l = l3 := Fin.ext hf.2.1
            subst hl3
            have hh8 : hght = 8 := hf.2.2.2.2.1
            have : ht l3.val = 9 := rfl; omega
          · have ht8' : q.2.toNat % 256 = 8 := by rw [hq]; exact htBlock_tag (by decide)
            omega
        · cases sd1 with
          | nil => exact hne1 rfl
          | cons d _ => exact absurd (hsub d List.mem_cons_self) (by simp [hnil])
      · intro hc
        rcases htCollHit_imp_any hc with h1 | h2 |
            ⟨l, tr, idx, hght, salt, ab, pair, hidx, hhght, hsalt, hq, _, _, _⟩ |
            ⟨ab, pair, hq, hv, hab, _⟩ | h5 | h6
        · exact no_chainC_top (by omega) ω (h q) h1
        · exact no_leafC_top (by omega) ω (h q) h2
        · have hf := htBlock_fields (by decide) (by decide) l.isLt (by decide)
            (lt_trans tr.isLt (treeCount_lt_2p37 l)) (by decide) hidx (by decide)
            (by have := ht_le_10 l; omega) (by decide) hsalt (by decide) (by decide) (by decide)
            (hq.symm.trans hq0)
          have hl3 : l = l3 := Fin.ext hf.2.1
          subst hl3
          have hh8 : hght = 8 := hf.2.2.2.2.1
          have : ht l3.val = 9 := rfl; omega
        · have hp_eq : pair = pair0 := Option.some.inj (hv.symm.trans hv0)
          subst hp_eq
          have hf := htBlock_fields (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (hq.symm.trans hq0)
          exact hab (Prod.ext hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1)
        · exact no_wordC0_top (spec := spec) (by omega) ω (h q) h5
        · exact no_wordC1_top (spec := spec) (by omega) ω (h q) h6
      · rintro ⟨p, ctr, ctr0, ds, _, _, hq, _, _, _⟩
        have ht8' : q.2.toNat % 256 = 8 := by rw [hq]; exact htBlock_tag (by decide)
        omega
    · rw [cif_neg hr0] at hex
      rcases Classical.em (∃ (l : Fin 4) (tr : Fin (treeCount l.val)),
          Pub sd1 l tr ∧ q ∈ spec.srchQ ω.2.2 l tr) with hs0 | hs0
      · rcases hs0 with ⟨l0, tr0, hp0, hqs0⟩
        refine ⟨no_salt_top (by omega) ω, no_ftsE_top (by omega) ω, no_ftsC_top (by omega) ω (h q), ?_, ?_, ?_⟩
        · rintro (h1 | h2 | h3 | h4 | ⟨l, tr, hnp, hqs⟩ | ⟨_, pair, hv, hq⟩)
          · exact no_prfE_top (by omega) ω h1
          · exact no_chainE_top (spec := spec) (by omega) ω h2
          · exact no_leafE_top (by omega) ω h3
          · exact no_ctrE_top (by omega) ω h4
          · obtain ⟨hl, htr⟩ := srchQ_unique hqs hqs0
            subst hl; rcases eq_of_heq htr with rfl
            rcases hp0 with ⟨d, hd, ht⟩; exact hnp ⟨d, hsub d hd, ht⟩
          · rcases spec.srchQ_shape ω.2.2 l0 tr0 q hqs0 with
              ⟨idx, hght, salt, ab, hidx, hhght, hsalt, hq0, _⟩ | ⟨_, _, _, _, hq0⟩
            · have hf := htBlock_fields (by decide) (by decide) l0.isLt (by decide)
                (lt_trans tr0.isLt (treeCount_lt_2p37 l0)) (by decide) hidx (by decide)
                (by have := ht_le_10 l0; omega) (by decide) hsalt (by decide) (by decide) (by decide)
                (hq0.symm.trans hq)
              have hl3 : l0 = l3 := Fin.ext hf.2.1
              subst hl3
              have hh8 : hght = 8 := hf.2.2.2.2.1
              have : ht l3.val = 9 := rfl; omega
            · have ht8' : q.2.toNat % 256 = 8 := by rw [hq0]; exact htBlock_tag (by decide)
              omega
        · intro hc
          rcases htCollHit_imp_any hc with h1 | h2 |
              ⟨l, tr, idx, hght, salt, ab, pair, hidx, hhght, hsalt, hq, hnin, _, _⟩ |
              ⟨ab, pair, hq, _, _, _⟩ | h5 | h6
          · exact no_chainC_top (by omega) ω (h q) h1
          · exact no_leafC_top (by omega) ω (h q) h2
          · rcases spec.srchQ_shape ω.2.2 l0 tr0 q hqs0 with
              ⟨idx0, hght0, salt0, ab0, hidx0, hhght0, hsalt0, hq0, _⟩ | ⟨_, _, _, _, hq0⟩
            · have hf := htBlock_fields (by decide) (by decide) l.isLt l0.isLt
                (lt_trans tr.isLt (treeCount_lt_2p37 l)) (lt_trans tr0.isLt (treeCount_lt_2p37 l0))
                hidx hidx0 (by have := ht_le_10 l; omega) (by have := ht_le_10 l0; omega)
                hsalt hsalt0 (by decide) (by decide) (hq.symm.trans hq0)
              have hl : l = l0 := Fin.ext hf.2.1
              subst hl
              have htr : tr = tr0 := Fin.ext hf.2.2.1
              subst htr; exact hnin hqs0
            · have ht8' : q.2.toNat % 256 = 8 := by rw [hq0]; exact htBlock_tag (by decide)
              omega
          · rcases spec.srchQ_shape ω.2.2 l0 tr0 q hqs0 with
              ⟨idx0, hght0, salt0, ab0, hidx0, hhght0, hsalt0, hq0, _⟩ | ⟨_, _, _, _, hq0⟩
            · have hf := htBlock_fields (by decide) (by decide) l0.isLt (by decide)
                (lt_trans tr0.isLt (treeCount_lt_2p37 l0)) (by decide) hidx0 (by decide)
                (by have := ht_le_10 l0; omega) (by decide) hsalt0 (by decide) (by decide) (by decide)
                (hq0.symm.trans hq)
              have hl3 : l0 = l3 := Fin.ext hf.2.1
              subst hl3
              have hh8 : hght0 = 8 := hf.2.2.2.2.1
              have : ht l3.val = 9 := rfl; omega
            · have ht8' : q.2.toNat % 256 = 8 := by rw [hq0]; exact htBlock_tag (by decide)
              omega
          · exact no_wordC0_top (spec := spec) (by omega) ω (h q) h5
          · exact no_wordC1_top (spec := spec) (by omega) ω (h q) h6
        · rintro ⟨p, ctr, ctr0, ds, _, _, hq, _, _, _⟩
          have ht8' : q.2.toNat % 256 = 8 := by rw [hq]; exact htBlock_tag (by decide)
          omega
      · rw [cif_neg hs0] at hex; cases hex
  · -- tag 8 (exposed prefix ctr OR exposed wordBlock search)
    rcases Classical.em (∃ (p : Pos) (i : Fin (CR 0)),
        (∃ d ∈ sd1, d.1 = p) ∧
        (∀ ctr0 ds0, (spec.S ω.2.2).ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0) ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω.2.2) p))) with hc0 | hc0
    · rcases hc0 with ⟨p0, i0, hp0, hle0, hq0⟩
      have hi0_lt : i0.val < 2 ^ 24 := lt_trans i0.isLt (by decide)
      refine ⟨no_salt_top (by omega) ω, no_ftsE_top (by omega) ω, no_ftsC_top (by omega) ω (h q), ?_, ?_, ?_⟩
      · rintro (h1 | h2 | h3 | ⟨p, i, hnp, hq⟩ | ⟨l, tr, _, hqs⟩ | h6)
        · exact no_prfE_top (by omega) ω h1
        · exact no_chainE_top (spec := spec) (by omega) ω h2
        · exact no_leafE_top (by omega) ω h3
        · obtain ⟨hpeq, _, _⟩ := wordBlock0_eq (lt_trans i.isLt (by decide)) hi0_lt (hq.symm.trans hq0)
          subst hpeq; rcases hp0 with ⟨d, hd, hdp⟩; exact hnp ⟨d, hsub d hd, hdp⟩
        · rcases spec.srchQ_shape ω.2.2 l tr q hqs with
            ⟨_, _, _, _, _, _, _, hq, _⟩ | ⟨hl, p, ab, _, hq⟩
          · have ht7' : q.2.toNat % 256 = 7 := by rw [hq]; exact htBlock_tag (by decide)
            omega
          · have hh := htBlock_header_eq (by decide) (by decide) (by omega) (by decide)
              (lt_trans (tree_lt_treeCount p ⟨l.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l.val + 1, by omega⟩))
              (lt_trans (tree_lt_treeCount p0 ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
              (leaf_val_lt_1024 p ⟨l.val + 1, by omega⟩) (leaf_val_lt_1024 p0 ⟨0, by decide⟩)
              (hq.symm.trans hq0)
            omega
        · exact no_rootE_top (spec := spec) (by omega) ω h6
      · intro hc
        rcases htCollHit_imp_any hc with h1 | h2 | h3 | h4 |
            ⟨p, ctr, roots, ctr0, ds, hctr, hq, hbad, _, _⟩ |
            ⟨l, hl, tr, p, ctr, roots, ds, _, hq, _, _, _⟩
        · exact no_chainC_top (by omega) ω (h q) h1
        · exact no_leafC_top (by omega) ω (h q) h2
        · exact no_parC_top (spec := spec) (by omega) ω (h q) h3
        · exact no_rootC_top (spec := spec) (by omega) ω (h q) h4
        · obtain ⟨hpeq, hceq, hreq⟩ := wordBlock0_eq hctr hi0_lt (hq.symm.trans hq0)
          subst hpeq; subst hceq; subst hreq
          rcases hbad with hrne | hge
          · exact hrne rfl
          · omega
        · have hh := htBlock_header_eq (by decide) (by decide) (by omega) (by decide)
            (lt_trans (tree_lt_treeCount p ⟨l.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l.val + 1, by omega⟩))
            (lt_trans (tree_lt_treeCount p0 ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
            (leaf_val_lt_1024 p ⟨l.val + 1, by omega⟩) (leaf_val_lt_1024 p0 ⟨0, by decide⟩)
            (hq.symm.trans hq0)
          omega
      · rintro ⟨p, ctr, ctr0, ds, hlt, hgt, hq, _, hres, _⟩
        obtain ⟨hpeq, hceq, _⟩ := wordBlock0_eq (lt_trans hlt (by decide)) hi0_lt (hq.symm.trans hq0)
        subst hpeq; subst hceq
        have hle := hle0 ctr0 ds hres
        omega
    · rw [cif_neg hc0] at hex
      rcases Classical.em (∃ (l : Fin 4) (tr : Fin (treeCount l.val)),
          Pub sd1 l tr ∧ q ∈ spec.srchQ ω.2.2 l tr) with hs0 | hs0
      · rcases hs0 with ⟨l0, tr0, hp0, hqs0⟩
        -- `q ∈ srchQ l0 tr0` with tag 8 must be wordBlock at layer `l0 + 1`!
        have hshape := spec.srchQ_shape ω.2.2 l0 tr0 q hqs0
        rcases hshape with ⟨_, _, _, _, _, _, _, hq7, _⟩ | ⟨hl0, p0, ab0, htr0, hq0⟩
        · have ht7' : q.2.toNat % 256 = 7 := by rw [hq7]; exact htBlock_tag (by decide)
          omega
        refine ⟨no_salt_top (by omega) ω, no_ftsE_top (by omega) ω, no_ftsC_top (by omega) ω (h q), ?_, ?_, ?_⟩
        · rintro (h1 | h2 | h3 | ⟨p, i, _, hq⟩ | ⟨l, tr, hnp, hqs⟩ | h6)
          · exact no_prfE_top (by omega) ω h1
          · exact no_chainE_top (spec := spec) (by omega) ω h2
          · exact no_leafE_top (by omega) ω h3
          · have hh := htBlock_header_eq (by decide) (by decide) (by decide) (by omega)
              (lt_trans (tree_lt_treeCount p ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
              (lt_trans (tree_lt_treeCount p0 ⟨l0.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l0.val + 1, by omega⟩))
              (leaf_val_lt_1024 p ⟨0, by decide⟩) (leaf_val_lt_1024 p0 ⟨l0.val + 1, by omega⟩)
              (hq.symm.trans hq0)
            omega
          · obtain ⟨hl, htr⟩ := srchQ_unique hqs hqs0
            subst hl; rcases eq_of_heq htr with rfl
            rcases hp0 with ⟨d, hd, ht⟩; exact hnp ⟨d, hsub d hd, ht⟩
          · exact no_rootE_top (spec := spec) (by omega) ω h6
        · intro hc
          rcases htCollHit_imp_any hc with h1 | h2 | h3 | h4 |
              ⟨p, ctr, roots, ctr0, ds, hctr, hq, _, _, _⟩ |
              ⟨l, hl, tr, p, ctr, roots, ds, htrp, hq, hnin, _, _⟩
          · exact no_chainC_top (by omega) ω (h q) h1
          · exact no_leafC_top (by omega) ω (h q) h2
          · exact no_parC_top (spec := spec) (by omega) ω (h q) h3
          · exact no_rootC_top (spec := spec) (by omega) ω (h q) h4
          · have hh := htBlock_header_eq (by decide) (by decide) (by decide) (by omega)
              (lt_trans (tree_lt_treeCount p ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
              (lt_trans (tree_lt_treeCount p0 ⟨l0.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l0.val + 1, by omega⟩))
              (leaf_val_lt_1024 p ⟨0, by decide⟩) (leaf_val_lt_1024 p0 ⟨l0.val + 1, by omega⟩)
              (hq.symm.trans hq0)
            omega
          · have hh := htBlock_header_eq (by decide) (by decide) (by omega) (by omega)
              (lt_trans (tree_lt_treeCount p ⟨l.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l.val + 1, by omega⟩))
              (lt_trans (tree_lt_treeCount p0 ⟨l0.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l0.val + 1, by omega⟩))
              (leaf_val_lt_1024 p ⟨l.val + 1, by omega⟩) (leaf_val_lt_1024 p0 ⟨l0.val + 1, by omega⟩)
              (hq.symm.trans hq0)
            have hleq : l = l0 := Fin.ext (by omega)
            subst hleq
            have hteq : tr = tr0 := Fin.ext (by
              rw [← htrp, ← htr0, tree_up_eq p l.val hl, tree_up_eq p0 l.val hl0, hh.2.2.1, hh.2.2.2])
            subst hteq
            exact hnin hqs0
        · rintro ⟨p, ctr, ctr0, ds, hlt, _, hq, _, _, _⟩
          have hh := htBlock_header_eq (by decide) (by decide) (by decide) (by omega)
            (lt_trans (tree_lt_treeCount p ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
            (lt_trans (tree_lt_treeCount p0 ⟨l0.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l0.val + 1, by omega⟩))
            (leaf_val_lt_1024 p ⟨0, by decide⟩) (leaf_val_lt_1024 p0 ⟨l0.val + 1, by omega⟩)
            (hq.symm.trans hq0)
          omega
      · rw [cif_neg hs0] at hex; cases hex

private theorem postCtr_querySafe {spec : IdealSpec} {ω : Ω} {h : Hash}
    {sd1 sd2 : List Digest} (hsub : ∀ d ∈ sd1, d ∈ sd2)
    {q : Query} {a : Answer} (hpc : postCtrAns spec sd1 ω.2.2 q = some a)
    (hha : h q = a) (hnoE : ¬ EarlyBad spec sd1 q ω) :
    QuerySafe spec ω h sd2 q := by
  unfold postCtrAns at hpc
  dsimp only at hpc
  rcases Classical.em (∃ (p : Pos) (i : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat),
      (∃ d ∈ sd1, d.1 = p) ∧ (spec.S ω.2.2).ctrRes p = some (ctr0, ds0) ∧ ctr0 < i.val ∧
      q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω.2.2) p))) with h0 | h0
  · rw [cif_pos h0] at hpc
    have ha_eq : a = shiftAns 0 ((sibLeaf0 (ofIdeal ω.2.2) h0.choose).toNat % CT 0)
        (ω.2.2.2.2.2.2.1 (h0.choose, h0.choose_spec.choose)) := (Option.some.inj hpc).symm
    set p0 := h0.choose
    set i0 := h0.choose_spec.choose
    obtain ⟨ctr00, ds00, hp0, hres0, hlt0, hq0⟩ := h0.choose_spec.choose_spec
    have hi0_lt : i0.val < 2 ^ 24 := lt_trans i0.isLt (by decide)
    have ht8 : q.2.toNat % 256 = 8 := by rw [hq0]; exact htBlock_tag (by decide)
    refine ⟨no_salt_top (by omega) ω, no_ftsE_top (by omega) ω, no_ftsC_top (by omega) ω (h q), ?_, ?_, ?_⟩
    · rintro (h1 | h2 | h3 | ⟨p, i, hnp, hq⟩ | ⟨l, tr, _, hqs⟩ | h6)
      · exact no_prfE_top (by omega) ω h1
      · exact no_chainE_top (spec := spec) (by omega) ω h2
      · exact no_leafE_top (by omega) ω h3
      · obtain ⟨hpeq, _, _⟩ := wordBlock0_eq (lt_trans i.isLt (by decide)) hi0_lt (hq.symm.trans hq0)
        subst hpeq; rcases hp0 with ⟨d, hd, hdp⟩; exact hnp ⟨d, hsub d hd, hdp⟩
      · rcases spec.srchQ_shape ω.2.2 l tr q hqs with
          ⟨_, _, _, _, _, _, _, hq, _⟩ | ⟨hl, p, ab, _, hq⟩
        · have ht7' : q.2.toNat % 256 = 7 := by rw [hq]; exact htBlock_tag (by decide)
          omega
        · have hh := htBlock_header_eq (by decide) (by decide) (by omega) (by decide)
            (lt_trans (tree_lt_treeCount p ⟨l.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l.val + 1, by omega⟩))
            (lt_trans (tree_lt_treeCount p0 ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
            (leaf_val_lt_1024 p ⟨l.val + 1, by omega⟩) (leaf_val_lt_1024 p0 ⟨0, by decide⟩)
            (hq.symm.trans hq0)
          omega
      · exact no_rootE_top (spec := spec) (by omega) ω h6
    · intro hc
      rcases htCollHit_imp_any hc with h1 | h2 | h3 | h4 |
          ⟨p, ctr, roots, ctr0, ds, hctr, hq, hbad, _, _⟩ |
          ⟨l, hl, tr, p, ctr, roots, ds, _, hq, _, _, _⟩
      · exact no_chainC_top (by omega) ω (h q) h1
      · exact no_leafC_top (by omega) ω (h q) h2
      · exact no_parC_top (spec := spec) (by omega) ω (h q) h3
      · exact no_rootC_top (spec := spec) (by omega) ω (h q) h4
      · obtain ⟨hpeq, hceq, hreq⟩ := wordBlock0_eq hctr hi0_lt (hq.symm.trans hq0)
        subst hpeq; subst hceq; subst hreq
        rcases hbad with hrne | hge
        · exact hrne rfl
        · omega
      · have hh := htBlock_header_eq (by decide) (by decide) (by omega) (by decide)
          (lt_trans (tree_lt_treeCount p ⟨l.val + 1, by omega⟩) (treeCount_lt_2p37 ⟨l.val + 1, by omega⟩))
          (lt_trans (tree_lt_treeCount p0 ⟨0, by decide⟩) (treeCount_lt_2p37 ⟨0, by decide⟩))
          (leaf_val_lt_1024 p ⟨l.val + 1, by omega⟩) (leaf_val_lt_1024 p0 ⟨0, by decide⟩)
          (hq.symm.trans hq0)
        omega
    · rintro ⟨p, ctr, ctr0, ds, hlt, hgt, hq, _, hres, hdec⟩
      obtain ⟨hpeq, hceq, _⟩ := wordBlock0_eq (lt_trans hlt (by decide)) hi0_lt (hq.symm.trans hq0)
      subst hpeq; subst hceq
      apply hnoE
      right; right; right
      refine ⟨p0, i0, ctr0, ds, hgt, hq0, hp0, hres, ?_⟩
      rwa [ofIdeal_ctr, ← ha_eq, ← hha]
  · rw [cif_neg h0] at hpc; cases hpc

private theorem unexposed_querySafe {spec : IdealSpec} {ω : Ω} {g h : Hash}
    {sd1 sd2 : List Digest} (hsub : ∀ d ∈ sd1, d ∈ sd2)
    {q : Query} (hpc : postCtrAns spec sd1 ω.2.2 q = none)
    (hhg : h q = g q)
    (hnoE : ¬ EarlyBad spec sd1 q ω) (hnoC : ¬ CollBad spec q ω (g q)) :
    QuerySafe spec ω h sd2 q := by
  have hns : ¬ SaltHit1 q ω.2.1 := fun x => hnoE (Or.inl x)
  have hnfE : ¬ FtsEarlyHit ω.1 (ofIdeal ω.2.2) sd1 q := fun x => hnoE (Or.inr (Or.inl x))
  have hnhE : ¬ HtEarlyHit ω.1 (ofIdeal ω.2.2) (spec.S ω.2.2) (spec.srchQ ω.2.2) sd1 q :=
    fun x => hnoE (Or.inr (Or.inr (Or.inl x)))
  have hnfC : ¬ FtsCollHitY ω.1 (ofIdeal ω.2.2) q (g q) := fun x => hnoC (Or.inl x)
  have hnhC : ¬ HtCollHitAny (ofIdeal ω.2.2) (spec.S ω.2.2) (spec.srchQ ω.2.2) q (g q) :=
    fun x => hnoC (Or.inr x)
  refine ⟨hns, fun x => hnfE (ftsEarlyHit_mono hsub x),
    fun x => hnfC (by rwa [← hhg]),
    fun x => hnhE (htEarlyHit_mono hsub x),
    fun x => hnhC (by rw [← hhg]; exact htCollHit_imp_any x), ?_⟩
  rintro ⟨p, ctr, ctr0, ds, hlt, hgt, hq, _, hres, _⟩
  rcases Classical.em (∃ d ∈ sd1, d.1 = p) with hp1 | hnp1
  · unfold postCtrAns at hpc
    dsimp only at hpc
    have hex : ∃ (p' : Pos) (i : Fin (CR 0)) (c0 : Nat) (d0 : List Nat),
        (∃ d ∈ sd1, d.1 = p') ∧ (spec.S ω.2.2).ctrRes p' = some (c0, d0) ∧ c0 < i.val ∧
        q = asQuery (HT.wordBlock p' 0 i.val (ftsRoots (ofIdeal ω.2.2) p')) :=
      ⟨p, ⟨ctr, hlt⟩, ctr0, ds, hp1, hres, hgt, hq⟩
    rw [cif_pos hex] at hpc; cases hpc
  · exact hnhE (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, ⟨ctr, hlt⟩, hnp1, hq⟩))))

private theorem lazy_coupled_aux {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (ω : Ω) (g h : Hash) (hA : AgreesAll spec O ω.1 ω.2.2 g h)
    (p : LScript Out) (cache : List (Query × Answer)) (sd : List Digest) (rem srem : Nat)
    (hcache_ok : ∀ q a, cache.lookup q = some a → h q = a)
    (hcache_safe : ∀ q a, cache.lookup q = some a →
      QuerySafe spec ω h (lazyRun spec O ω.2.2 g p cache sd rem srem).2.1 q)
    (hnoBad : ¬ lazyBad spec O ω g p cache sd rem srem) :
    let lz := lazyRun spec O ω.2.2 g p cache sd rem srem
    let rl := realRun spec O ω.2.2 h p sd rem srem
    lz.1 = rl.1 ∧ lz.2.1 = rl.2.1 ∧
      ∀ q ∈ rl.2.2, QuerySafe spec ω h rl.2.1 q := by
  induction p generalizing cache sd rem srem with
  | finish out =>
    exact ⟨rfl, rfl, fun _ hq => by cases hq⟩
  | hmsg next ih =>
    cases rem with
    | zero => exact ⟨rfl, rfl, fun _ hq => by cases hq⟩
    | succ rem => exact ih cache sd rem srem hcache_ok hcache_safe hnoBad
  | sign cd k ih =>
    cases rem with
    | zero => exact ⟨rfl, rfl, fun _ hq => by cases hq⟩
    | succ rem =>
      cases srem with
      | zero => exact ⟨rfl, rfl, fun _ hq => by cases hq⟩
      | succ srem =>
        exact ih _ cache _ rem srem hcache_ok hcache_safe hnoBad
  | hash q k ih =>
    cases rem with
    | zero => exact ⟨rfl, rfl, fun _ hq => by cases hq⟩
    | succ rem =>
      cases hlk : cache.lookup q with
      | some a =>
        simp only [lazyRun, realRun, lazyBad, hlk] at hcache_safe hnoBad ⊢
        have hhq : h q = a := hcache_ok q a hlk
        rw [hhq]
        obtain ⟨h1, h2, h3⟩ := ih a cache sd rem srem hcache_ok hcache_safe hnoBad
        refine ⟨h1, h2, fun q' hq' => ?_⟩
        rcases List.mem_cons.mp hq' with rfl | htail
        · rw [← h2]; exact hcache_safe q' a hlk
        · exact h3 q' htail
      | none =>
        simp only [lazyRun, realRun, lazyBad, hlk] at hcache_safe hnoBad ⊢
        -- Determine the lazy answer `a` and prove `h q = a` and `QuerySafe ... q` at final `sd`.
        have hstep_sub : ∀ a : Answer, ∀ d ∈ sd,
            d ∈ (lazyRun spec O ω.2.2 g (k a) ((q, a) :: cache) sd rem srem).2.1 :=
          fun a => lazyRun_sd_mono spec O ω.2.2 g (k a) ((q, a) :: cache) sd rem srem
        cases hex1 : exposed1Ans spec O.srchAns sd ω.2.2 q with
        | some a =>
          simp only [hex1, lazyAns, hlk] at hcache_safe hnoBad ⊢
          have hhq : h q = a := hA.agrees_exposed1 sd q a hex1
          rw [hhq]
          have hq_safe := exposed1_querySafe O (h := h) (hstep_sub a) hex1
          have hcache_ok' : ∀ q' a', ((q, a) :: cache).lookup q' = some a' → h q' = a' := by
            intro q' a' hlk'
            by_cases he : q' = q
            · subst he; simp [List.lookup] at hlk'; rw [← hlk']; exact hhq
            · simp [List.lookup, beq_false_of_ne he] at hlk'; exact hcache_ok q' a' hlk'
          have hcache_safe' : ∀ q' a', ((q, a) :: cache).lookup q' = some a' →
              QuerySafe spec ω h (lazyRun spec O ω.2.2 g (k a) ((q, a) :: cache) sd rem srem).2.1 q' := by
            intro q' a' hlk'
            by_cases he : q' = q
            · subst he; exact hq_safe
            · simp [List.lookup, beq_false_of_ne he] at hlk'; exact hcache_safe q' a' hlk'
          obtain ⟨h1, h2, h3⟩ := ih a ((q, a) :: cache) sd rem srem hcache_ok' hcache_safe' hnoBad
          refine ⟨h1, h2, fun q' hq' => ?_⟩
          rcases List.mem_cons.mp hq' with rfl | htail
          · rw [← h2]; exact hq_safe
          · exact h3 q' htail
        | none =>
          cases hpc : postCtrAns spec sd ω.2.2 q with
          | some a =>
            simp only [hex1, hpc, lazyAns, hlk] at hcache_safe hnoBad ⊢
            have hnoE : ¬ EarlyBad spec sd q ω := fun x => hnoBad (Or.inl x)
            have hnoT : ¬ lazyBad spec O ω g (k a) ((q, a) :: cache) sd rem srem :=
              fun x => hnoBad (Or.inr x)
            have hhq : h q = a := hA.agrees_postCtr sd q a hpc
            rw [hhq]
            have hq_safe := postCtr_querySafe (hstep_sub a) hpc hhq hnoE
            have hcache_ok' : ∀ q' a', ((q, a) :: cache).lookup q' = some a' → h q' = a' := by
              intro q' a' hlk'
              by_cases he : q' = q
              · subst he; simp [List.lookup] at hlk'; rw [← hlk']; exact hhq
              · simp [List.lookup, beq_false_of_ne he] at hlk'; exact hcache_ok q' a' hlk'
            have hcache_safe' : ∀ q' a', ((q, a) :: cache).lookup q' = some a' →
                QuerySafe spec ω h (lazyRun spec O ω.2.2 g (k a) ((q, a) :: cache) sd rem srem).2.1 q' := by
              intro q' a' hlk'
              by_cases he : q' = q
              · subst he; exact hq_safe
              · simp [List.lookup, beq_false_of_ne he] at hlk'; exact hcache_safe q' a' hlk'
            obtain ⟨h1, h2, h3⟩ := ih a ((q, a) :: cache) sd rem srem hcache_ok' hcache_safe' hnoT
            refine ⟨h1, h2, fun q' hq' => ?_⟩
            rcases List.mem_cons.mp hq' with rfl | htail
            · rw [← h2]; exact hq_safe
            · exact h3 q' htail
          | none =>
            simp only [hex1, hpc, lazyAns, hlk] at hcache_safe hnoBad ⊢
            have hnoE : ¬ EarlyBad spec sd q ω := fun x => hnoBad (Or.inl (Or.inl x))
            have hnoC : ¬ CollBad spec q ω (g q) := fun x => hnoBad (Or.inl (Or.inr x))
            have hnoT : ¬ lazyBad spec O ω g (k (g q)) ((q, g q) :: cache) sd rem srem :=
              fun x => hnoBad (Or.inr x)
            have hhq : h q = g q := hA.agrees_unplanted sd q hex1 hpc
              (fun x => hnoE (Or.inr (Or.inl x))) (fun x => hnoE (Or.inr (Or.inr (Or.inl x))))
            rw [hhq]
            have hq_safe := unexposed_querySafe (hstep_sub (g q)) hpc hhq hnoE hnoC
            have hcache_ok' : ∀ q' a', ((q, g q) :: cache).lookup q' = some a' → h q' = a' := by
              intro q' a' hlk'
              by_cases he : q' = q
              · subst he; simp [List.lookup] at hlk'; rw [← hlk']; exact hhq
              · simp [List.lookup, beq_false_of_ne he] at hlk'; exact hcache_ok q' a' hlk'
            have hcache_safe' : ∀ q' a', ((q, g q) :: cache).lookup q' = some a' →
                QuerySafe spec ω h (lazyRun spec O ω.2.2 g (k (g q)) ((q, g q) :: cache) sd rem srem).2.1 q' := by
              intro q' a' hlk'
              by_cases he : q' = q
              · subst he; exact hq_safe
              · simp [List.lookup, beq_false_of_ne he] at hlk'; exact hcache_safe q' a' hlk'
            obtain ⟨h1, h2, h3⟩ := ih (g q) ((q, g q) :: cache) sd rem srem hcache_ok' hcache_safe' hnoT
            refine ⟨h1, h2, fun q' hq' => ?_⟩
            rcases List.mem_cons.mp hq' with rfl | htail
            · rw [← h2]; exact hq_safe
            · exact h3 q' htail

/-- **Main Deterministic Coupling Theorem (`lazy_coupled`)**:
If `AgreesAll spec O ω.1 ω.2.2 g h` and `¬ lazyBad`, then `lazyRun` and `realRun` produce
the EXACT same output and final digest history `final_sd`, and EVERY non-HMSG query asked
along `realRun` satisfies `QuerySafe spec ω h final_sd`. -/
theorem lazy_coupled {Out : Type} (spec : IdealSpec) (O : LazyOracle spec)
    (ω : Ω) (g h : Hash) (hA : AgreesAll spec O ω.1 ω.2.2 g h)
    (p : LScript Out) (rem srem : Nat)
    (hnoBad : ¬ lazyBad spec O ω g p [] [] rem srem) :
    let lz := lazyRun spec O ω.2.2 g p [] [] rem srem
    let rl := realRun spec O ω.2.2 h p [] rem srem
    lz.1 = rl.1 ∧ lz.2.1 = rl.2.1 ∧
      ∀ q ∈ rl.2.2, QuerySafe spec ω h rl.2.1 q :=
  lazy_coupled_aux spec O ω g h hA p [] [] rem srem
    (fun _ _ hlk => by cases hlk) (fun _ _ hlk => by cases hlk) hnoBad

end

#print axioms lazy_bill_rec
#print axioms lazy_bill_ideal
#print axioms lazy_bill_htab
#print axioms lazy_coupled

end ShrincsGolfCandidate.Match.Tapered.Comparison

