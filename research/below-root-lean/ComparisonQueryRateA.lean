import ComparisonQueryFree

/-!
# Per-Tag Single-Query Rate Bounds (ComparisonQueryRate.lean)

Dispatches query_step_le_rate across all domain-separation tags {2, 5, 6, 7, 8, 9, 64}
and all other tags, proving that for any q ∉ askedG and ¬ denseFts sd,
Pr[EarlyBad ∨ CollBad | call Answer (unif (SeenEq ...))] ≤ cmpRate.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (VT grpLeaves grpCoefs nGrps startOf P_F)
open ShrincsGolfCandidate.S2795.Red.Gen
open ShrincsGolfCandidate.Match.Tapered.HT
open scoped ENNReal BigOperators
section
open Classical

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 200000
set_option exponentiation.threshold 1000000

noncomputable local instance : DecidableEq Ω := Classical.decEq Ω

theorem free_r (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω) :
    Free (SeenEq spec sd askedG ω0) (fun ω => ω.2.1) (fun ω r' => (ω.1, r', ω.2.2)) where
  get_put _ _ := rfl
  put_put _ _ _ := rfl
  put_get _ := rfl
  mem _ _ h := h

theorem leaf_val_lt_1024 (p : Pos) (l : Fin 4) : HT.leaf p l.val < 1024 := by
  rcases l with ⟨lv, hlv⟩
  have h := leaf_lt_N p ⟨lv, hlv⟩
  dsimp only at h ⊢
  interval_cases lv <;> simp only [N] at h <;> omega

theorem leafIdx_lt_1024 (u : LeafIdx) : u.2.2.val < 1024 := by
  rcases u with ⟨⟨lv, hlv⟩, _, idx⟩
  have h := idx.isLt
  dsimp only at h ⊢
  interval_cases lv <;> simp only [N] at h <;> omega

theorem prfKey_g_lt_1024 (pk : PrfKey) : pk.1.2.2.val < 1024 := by
  rcases pk with ⟨⟨⟨lv, hlv⟩, _, g⟩, _⟩
  have h := g.isLt
  dsimp only at h ⊢
  interval_cases lv <;> simp only [S2769.nGrps, S2769.htN] at h <;> omega

theorem prfKey_k_lt_32 (pk : PrfKey) : pk.2.val < 32 := by
  rcases pk with ⟨⟨l, _, g⟩, k⟩
  dsimp only
  have h : k.val < S2769.grpCalls l.val g.val := k.isLt
  unfold S2769.grpCalls S2769.grpLeaves at h
  have hmin : min 12 (S2769.htN l.val - 12 * g.val) ≤ 12 := Nat.min_le_left _ _
  omega

theorem ht_le_10 (l : Fin 4) : ht l.val ≤ 10 := by fin_cases l <;> decide
theorem guardRadix_pos : 0 < guardRadix := by decide +kernel
theorem guardRadix_le : guardRadix ≤ 2 ^ 129 := by decide +kernel
theorem chainRadix_pos : 0 < chainRadix := by decide +kernel
theorem chainRadix_le : chainRadix ≤ 2 ^ 129 := by decide +kernel
theorem merkleRadix_pos : 0 < merkleRadix := by decide +kernel
theorem merkleRadix_le : merkleRadix ≤ 2 ^ 129 := by decide +kernel
theorem P_F_le : P_F ≤ 2 ^ 129 := by decide +kernel

theorem no_salt_top {q : Query} (hne : q.2.toNat % 256 ≠ 2) (ω : Ω) : ¬ SaltHit1 q ω.2.1 :=
  fun ⟨_, hm'⟩ => hne (by rw [← hm', saltBlock_tag])

theorem no_ftsE_top {sd : List Digest} {q : Query} (hne : q.2.toNat % 256 ≠ 64) (ω : Ω) :
    ¬ FtsEarlyHit ω.1 (ofIdeal ω.2.2) sd q :=
  fun ⟨_, _, hk⟩ => hne (by rw [hk]; exact wire_query_tag _ _ _)

theorem no_ftsC_top {q : Query} (hne : q.2.toNat % 256 ≠ 64) (ω : Ω) (y : Answer) :
    ¬ FtsCollHitY ω.1 (ofIdeal ω.2.2) q y :=
  fun ⟨_, _, _, _, hq, _, _⟩ => hne (by rw [hq]; exact wire_query_tag _ _ _)

theorem no_prfE_top {q : Query} (hne : q.2.toNat % 256 ≠ 9) (ω : Ω) :
    ¬ (∃ pk : PrfKey, q = asQuery (HT.block 9 pk.1.1.val pk.1.2.1.val pk.1.2.2.val pk.2.val 0 0 (ω.1.setWidth 129) 0 0)) :=
  fun ⟨_, hq⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_chainE_top {spec : IdealSpec} {sd : List Digest} {q : Query} (hne : q.2.toNat % 256 ≠ 5) (ω : Ω) :
    ¬ (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
        ¬ KeyExposedHt (spec.S ω.2.2) sd (.chain ⟨lf, ci, st⟩) ∧
        q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
          (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds (ofIdeal ω.2.2) lf)
          (chainInput (ofIdeal ω.2.2) lf ci st))) :=
  fun ⟨_, _, _, _, hq⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_chainC_top {q : Query} (hne : q.2.toNat % 256 ≠ 5) (ω : Ω) (y : Answer) :
    ¬ (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)) (es : List Node) (x : Node),
        q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val es x) ∧
        q ≠ asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
          (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds (ofIdeal ω.2.2) lf)
          (chainInput (ofIdeal ω.2.2) lf ci st)) ∧
        reduce chainRadix y = chainNode (ofIdeal ω.2.2) lf ci (st.val + 1)) :=
  fun ⟨_, _, _, _, _, hq, _, _⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_leafE_top {sd : List Digest} {q : Query} (hne : q.2.toNat % 256 ≠ 6) (ω : Ω) :
    ¬ (∃ lf : LeafIdx, ¬ LeafSigned sd lf ∧
        q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds (ofIdeal ω.2.2) lf))) :=
  fun ⟨_, _, hq⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_leafC_top {q : Query} (hne : q.2.toNat % 256 ≠ 6) (ω : Ω) (y : Answer) :
    ¬ (∃ (lf : LeafIdx) (ts : List Node),
        q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ts) ∧
        q ≠ asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds (ofIdeal ω.2.2) lf)) ∧
        reduce merkleRadix y = leafVal (ofIdeal ω.2.2) lf) :=
  fun ⟨_, _, hq, _, _⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_ctrE_top {sd : List Digest} {q : Query} (hne : q.2.toNat % 256 ≠ 8) (ω : Ω) :
    ¬ (∃ (p : Pos) (i : Fin (CR 0)), ¬ (∃ d ∈ sd, d.1 = p) ∧
        q = asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ω.2.2) p))) :=
  fun ⟨_, _, _, hq⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_ctrColl_top {spec : IdealSpec} {sd : List Digest} {q : Query} (hne : q.2.toNat % 256 ≠ 8) (ω : Ω) :
    ¬ HtCtrCollHitAt (ofIdeal ω.2.2) (spec.S ω.2.2) sd q :=
  fun ⟨_, _, _, _, _, hq, _, _, _⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_wordC0_top {spec : IdealSpec} {q : Query} (hne : q.2.toNat % 256 ≠ 8) (ω : Ω) (y : Answer) :
    ¬ (∃ (p : Pos) (ctr : Nat) (roots : Node × Node) (ctr0 : Nat) (ds : List Nat),
        ctr < 2 ^ 24 ∧ q = asQuery (HT.wordBlock p 0 ctr roots) ∧
        (roots ≠ ftsRoots (ofIdeal ω.2.2) p ∨ CR 0 ≤ ctr) ∧
        (spec.S ω.2.2).ctrRes p = some (ctr0, ds) ∧
        HT.decodeWord 0 y = some (ds, (sibLeaf0 (ofIdeal ω.2.2) p).toNat % CT 0)) :=
  fun ⟨_, _, _, _, _, _, hq, _, _, _⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_wordC1_top {spec : IdealSpec} {q : Query} (hne : q.2.toNat % 256 ≠ 8) (ω : Ω) (y : Answer) :
    ¬ (∃ (l : Fin 4) (hl : l.val < 3) (tr : Fin (treeCount l.val)) (p : Pos) (ctr : Nat)
        (roots : Node × Node) (ds : List Nat),
        HT.tree p l.val = tr.val ∧ q = asQuery (HT.wordBlock p (l.val + 1) ctr roots) ∧
        q ∉ spec.srchQ ω.2.2 l tr ∧
        wordAt (spec.S ω.2.2) ⟨⟨l.val + 1, by omega⟩, ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
          ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ = some ds ∧
        HT.decodeWord (l.val + 1) y = some (ds, (sibLeafUp (ofIdeal ω.2.2) l hl tr).toNat % CT (l.val + 1))) :=
  fun ⟨_, _, _, _, _, _, _, _, hq, _, _, _⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_srchE_top {spec : IdealSpec} {sd : List Digest} {q : Query}
    (h7 : q.2.toNat % 256 ≠ 7) (h8 : q.2.toNat % 256 ≠ 8) (ω : Ω) :
    ¬ (∃ (l : Fin 4) (tr : Fin (treeCount l.val)), ¬ Pub sd l tr ∧ q ∈ spec.srchQ ω.2.2 l tr) := by
  rintro ⟨l, tr, _, hq⟩
  rcases spec.srchQ_shape ω.2.2 l tr q hq with ⟨_, _, _, _, _, _, _, hq', _⟩ | ⟨_, _, _, _, hq'⟩
  · exact h7 (by rw [hq']; exact htBlock_tag (by decide))
  · exact h8 (by rw [hq']; exact htBlock_tag (by decide))

theorem no_rootE_top {spec : IdealSpec} {sd : List Digest} {q : Query} (hne : q.2.toNat % 256 ≠ 7) (ω : Ω) :
    ¬ (sd = [] ∧ ∃ pair, (spec.S ω.2.2).srchVal l3 tr3 = some pair ∧
        q = asQuery (HT.parent 3 0 0 8 0 (nodes pair))) :=
  fun ⟨_, _, _, hq⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_parC_top {spec : IdealSpec} {q : Query} (hne : q.2.toNat % 256 ≠ 7) (ω : Ω) (y : Answer) :
    ¬ (∃ (l : Fin 4) (tr : Fin (treeCount l.val)) (idx height salt : Nat) (ab : Node × Node) (pair : VT × VT),
        idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧
        q = asQuery (HT.parent l.val tr.val idx height salt ab) ∧
        q ∉ spec.srchQ ω.2.2 l tr ∧ (spec.S ω.2.2).srchVal l tr = some pair ∧
        HT.parentNode y = parentTarget pair l height idx) :=
  fun ⟨_, _, _, _, _, _, _, _, _, _, hq, _, _, _⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem no_rootC_top {spec : IdealSpec} {q : Query} (hne : q.2.toNat % 256 ≠ 7) (ω : Ω) (y : Answer) :
    ¬ (∃ (ab : Node × Node) (pair : VT × VT),
        q = asQuery (HT.parent 3 0 0 8 0 ab) ∧ (spec.S ω.2.2).srchVal l3 tr3 = some pair ∧
        ab ≠ nodes pair ∧ y.extractLsb' 0 128 = rootPkVal (ofIdeal ω.2.2)) :=
  fun ⟨_, _, hq, _, _, _⟩ => hne (by rw [hq]; exact htBlock_tag (by decide))

theorem query_tag2 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) (ht2 : q.2.toNat % 256 = 2) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤
      cmpRate := by
  let S := SeenEq spec sd askedG ω0
  have h0 : ∃ ω, S ω := ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  let m := unif S h0
  have no_salt := @no_salt_top (q := q)
  have no_ftsE := @no_ftsE_top (sd := sd) (q := q)
  have no_ftsC := @no_ftsC_top (q := q)
  have no_prfE := @no_prfE_top (q := q)
  have no_chainE := @no_chainE_top (spec := spec) (sd := sd) (q := q)
  have no_chainC := @no_chainC_top (q := q)
  have no_leafE := @no_leafE_top (sd := sd) (q := q)
  have no_leafC := @no_leafC_top (q := q)
  have no_ctrE := @no_ctrE_top (sd := sd) (q := q)
  have no_ctrColl := @no_ctrColl_top (spec := spec) (sd := sd) (q := q)
  have no_wordC0 := @no_wordC0_top (spec := spec) (q := q)
  have no_wordC1 := @no_wordC1_top (spec := spec) (q := q)
  have no_srchE := @no_srchE_top (spec := spec) (sd := sd) (q := q)
  have no_rootE := @no_rootE_top (spec := spec) (sd := sd) (q := q)
  have no_parC := @no_parC_top (spec := spec) (q := q)
  have no_rootC := @no_rootC_top (spec := spec) (q := q)
  have hE : Pr[EarlyBad spec sd q | m] ≤ frN 1 (2 ^ 128) := by
    rcases Classical.em (∃ r0 : Seed, SaltHit1 q r0) with hex | hex
    · obtain ⟨r0, m0, hm0⟩ := hex
      refine (probEvent_mono fun ω _ h => ?_).trans
        ((free_r spec sd askedG ω0).prob_le h0 (pr_seed_eq r0))
      rcases h with hs | hf | hh | hc
      · obtain ⟨m1, hm1⟩ := hs; exact saltBlock_seed_inj (hm1.trans hm0.symm)
      · exact absurd hf (no_ftsE (by omega) ω)
      · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
        · exact absurd h1 (no_prfE (by omega) ω)
        · exact absurd h1 (no_chainE (by omega) ω)
        · exact absurd h1 (no_leafE (by omega) ω)
        · exact absurd h1 (no_ctrE (by omega) ω)
        · exact absurd h1 (no_srchE (by omega) (by omega) ω)
        · exact absurd h1 (no_rootE (by omega) ω)
      · exact absurd hc (no_ctrColl (by omega) ω)
    · rw [probEvent_eq_zero fun ω _ h => ?_]; exact bot_le
      rcases h with hs | hf | hh | hc
      · exact hex ⟨ω.2.1, hs⟩
      · exact no_ftsE (by omega) ω hf
      · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
        · exact no_prfE (by omega) ω h1
        · exact no_chainE (by omega) ω h1
        · exact no_leafE (by omega) ω h1
        · exact no_ctrE (by omega) ω h1
        · exact no_srchE (by omega) (by omega) ω h1
        · exact no_rootE (by omega) ω h1
      · exact no_ctrColl (by omega) ω hc
  have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
    rw [probEvent_eq_zero fun y _ h => ?_]
    rcases h with hf | hh
    · exact no_ftsC (by omega) ω y hf
    · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
      · exact no_chainC (by omega) ω y h1
      · exact no_leafC (by omega) ω y h1
      · exact no_parC (by omega) ω y h1
      · exact no_rootC (by omega) ω y h1
      · exact no_wordC0 (by omega) ω y h1
      · exact no_wordC1 (by omega) ω y h1
  exact (price_hidden m hE hC).trans (by rw [add_zero]; exact rate_salt)


theorem query_tag9 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) (ht9 : q.2.toNat % 256 = 9) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤
      cmpRate := by
  let S := SeenEq spec sd askedG ω0
  have h0 : ∃ ω, S ω := ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  let m := unif S h0
  have no_salt := @no_salt_top (q := q)
  have no_ftsE := @no_ftsE_top (sd := sd) (q := q)
  have no_ftsC := @no_ftsC_top (q := q)
  have no_prfE := @no_prfE_top (q := q)
  have no_chainE := @no_chainE_top (spec := spec) (sd := sd) (q := q)
  have no_chainC := @no_chainC_top (q := q)
  have no_leafE := @no_leafE_top (sd := sd) (q := q)
  have no_leafC := @no_leafC_top (q := q)
  have no_ctrE := @no_ctrE_top (sd := sd) (q := q)
  have no_ctrColl := @no_ctrColl_top (spec := spec) (sd := sd) (q := q)
  have no_wordC0 := @no_wordC0_top (spec := spec) (q := q)
  have no_wordC1 := @no_wordC1_top (spec := spec) (q := q)
  have no_srchE := @no_srchE_top (spec := spec) (sd := sd) (q := q)
  have no_rootE := @no_rootE_top (spec := spec) (sd := sd) (q := q)
  have no_parC := @no_parC_top (spec := spec) (q := q)
  have no_rootC := @no_rootC_top (spec := spec) (q := q)
  have hE : Pr[EarlyBad spec sd q | m] ≤ frN 1 (2 ^ 128) := by
    rcases Classical.em (∃ (pk : PrfKey) (s0 : Seed),
        q = asQuery (HT.block 9 pk.1.1.val pk.1.2.1.val pk.1.2.2.val pk.2.val 0 0 (s0.setWidth 129) 0 0)) with hex | hex
    · obtain ⟨pk0, s0, hq0⟩ := hex
      refine (probEvent_mono fun ω _ h => ?_).trans
        ((free_seed spec sd askedG ω0).prob_le h0 (pr_seed_eq s0))
      rcases h with hs | hf | hh | hc
      · exact absurd hs (no_salt (by omega) ω)
      · exact absurd hf (no_ftsE (by omega) ω)
      · rcases hh with ⟨pk1, hq1⟩ | h1 | h1 | h1 | h1 | h1
        · have hlt_g : ∀ pk : PrfKey, pk.1.2.2.val < 1024 := prfKey_g_lt_1024
          have hlt_k : ∀ pk : PrfKey, pk.2.val < 32 := prfKey_k_lt_32
          have hbf := htBlock_fields (by decide) (by decide) pk1.1.1.isLt pk0.1.1.isLt
            (lt_of_lt_of_le pk1.1.2.1.isLt (treeCount_lt_2p37 _).le)
            (lt_of_lt_of_le pk0.1.2.1.isLt (treeCount_lt_2p37 _).le)
            (hlt_g pk1) (hlt_g pk0) (hlt_k pk1) (hlt_k pk0)
            (by decide) (by decide) (by decide) (by decide) (hq1.symm.trans hq0)
          have hv := congrArg BitVec.toNat hbf.2.2.2.2.2.2.2.1
          simp only [BitVec.toNat_setWidth] at hv
          have h1 := ω.1.isLt; have h2 := s0.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact BitVec.eq_of_toNat_eq hv
        · exact absurd h1 (no_chainE (by omega) ω)
        · exact absurd h1 (no_leafE (by omega) ω)
        · exact absurd h1 (no_ctrE (by omega) ω)
        · exact absurd h1 (no_srchE (by omega) (by omega) ω)
        · exact absurd h1 (no_rootE (by omega) ω)
      · exact absurd hc (no_ctrColl (by omega) ω)
    · rw [probEvent_eq_zero fun ω _ h => ?_]; exact bot_le
      rcases h with hs | hf | hh | hc
      · exact no_salt (by omega) ω hs
      · exact no_ftsE (by omega) ω hf
      · rcases hh with ⟨pk1, hq1⟩ | h1 | h1 | h1 | h1 | h1
        · exact hex ⟨pk1, ω.1, hq1⟩
        · exact no_chainE (by omega) ω h1
        · exact no_leafE (by omega) ω h1
        · exact no_ctrE (by omega) ω h1
        · exact no_srchE (by omega) (by omega) ω h1
        · exact no_rootE (by omega) ω h1
      · exact no_ctrColl (by omega) ω hc
  have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
    rw [probEvent_eq_zero fun y _ h => ?_]
    rcases h with hf | hh
    · exact no_ftsC (by omega) ω y hf
    · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
      · exact no_chainC (by omega) ω y h1
      · exact no_leafC (by omega) ω y h1
      · exact no_parC (by omega) ω y h1
      · exact no_rootC (by omega) ω y h1
      · exact no_wordC0 (by omega) ω y h1
      · exact no_wordC1 (by omega) ω y h1
  exact (price_hidden m hE hC).trans (by rw [add_zero]; exact rate_salt)


private theorem query_tag64_seed (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (p : Pos) (j : Fin ((RING_M + 1) / 2))
    (hE : Pr[EarlyBad spec sd q | unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩] ≤ frN 1 (2 ^ 128))
    (hC_eq : ∀ ω y, CollBad spec q ω y → (FtsKey.seed p j).site.op ≤ 3) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤ cmpRate := by
  let m := unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  have hC0 : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
    rw [probEvent_eq_zero fun y _ h => by have := hC_eq ω y h; simp [FtsKey.site] at this]
  exact (price_hidden m hE hC0).trans (by rw [add_zero]; exact rate_salt)

private theorem query_tag64_term0 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (p : Pos) (i : Fin RING_M) (hst : 0 < 6)
    (hE : Pr[EarlyBad spec sd q | unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩] ≤ frN 1 (2 ^ 128))
    (hC_eq : ∀ ω y, CollBad spec q ω y → reduce guardRadix y = ftsNode (ofIdeal ω.2.2) (.term p i ⟨0, hst⟩)) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤ cmpRate := by
  let m := unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN P_GUARD (2 ^ 256) := fun ω =>
    (probEvent_mono fun y _ h => hC_eq ω y h).trans (pr_reduce_eq guardRadix guardRadix_pos guardRadix_le _)
  exact (price_hidden m hE hC).trans rate_term0

private theorem query_tag64_chain (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (k : FtsKey)
    (hE : Pr[EarlyBad spec sd q | unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩] ≤ frN P_CHAIN (2 ^ 256))
    (hC_eq : ∀ ω y, CollBad spec q ω y → reduce chainRadix y = ftsNode (ofIdeal ω.2.2) k) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤ cmpRate := by
  let m := unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN P_CHAIN (2 ^ 256) := fun ω =>
    (probEvent_mono fun y _ h => hC_eq ω y h).trans (pr_reduce_eq chainRadix chainRadix_pos chainRadix_le _)
  exact (price_hidden m hE hC).trans rate_chain2

private theorem query_tag64_mrg48 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (p : Pos) (hnv : 48 < 49) (i : Fin (width (48 - 48)))
    (hE : Pr[EarlyBad spec sd q | unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩] ≤
        frN P_CHAIN (2 ^ 256) * frN P_CHAIN (2 ^ 256))
    (hC_eq : ∀ ω y, CollBad spec q ω y → reduce merkleRadix y = ftsNode (ofIdeal ω.2.2) (.mrg p ⟨48, hnv⟩ i)) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤ cmpRate := by
  let m := unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN P_MERKLE (2 ^ 256) := fun ω =>
    (probEvent_mono fun y _ h => hC_eq ω y h).trans (pr_reduce_eq merkleRadix merkleRadix_pos merkleRadix_le _)
  exact (price_hidden m hE hC).trans rate_mrg0

theorem query_tag64 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (_hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) (ht64 : q.2.toNat % 256 = 64) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤
      cmpRate := by
  let S := SeenEq spec sd askedG ω0
  have h0 : ∃ ω, S ω := ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  let m := unif S h0
  have no_salt := @no_salt_top (q := q)
  have no_prfE := @no_prfE_top (q := q)
  have no_chainE := @no_chainE_top (spec := spec) (sd := sd) (q := q)
  have no_chainC := @no_chainC_top (q := q)
  have no_leafE := @no_leafE_top (sd := sd) (q := q)
  have no_leafC := @no_leafC_top (q := q)
  have no_ctrE := @no_ctrE_top (sd := sd) (q := q)
  have no_ctrColl := @no_ctrColl_top (spec := spec) (sd := sd) (q := q)
  have no_wordC0 := @no_wordC0_top (spec := spec) (q := q)
  have no_wordC1 := @no_wordC1_top (spec := spec) (q := q)
  have no_srchE := @no_srchE_top (spec := spec) (sd := sd) (q := q)
  have no_rootE := @no_rootE_top (spec := spec) (sd := sd) (q := q)
  have no_parC := @no_parC_top (spec := spec) (q := q)
  have no_rootC := @no_rootC_top (spec := spec) (q := q)
  rcases Classical.em (∃ (k : FtsKey) (a b : Node), q = asQuery (wire k.site a b)) with hex | hex
  · obtain ⟨k, a, b, hqk⟩ := hex
    have huniq : ∀ k' a' b', q = asQuery (wire k'.site a' b') → k' = k := fun k' a' b' hq' =>
      FtsKey.site_inj (wire_injective k'.site_valid k.site_valid (hq'.symm.trans hqk)).1
    have hE_eq : ∀ ω, EarlyBad spec sd q ω → ¬ KeyExposedFts sd k ∧ q = ftsLoc ω.1 (ofIdeal ω.2.2) k := by
      intro ω h
      rcases h with hs | ⟨k', hke', hq'⟩ | hh | hc
      · exact absurd hs (no_salt (by omega) ω)
      · have hk_eq := huniq k' _ _ hq'; subst hk_eq; exact ⟨hke', hq'⟩
      · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
        · exact absurd h1 (no_prfE (by omega) ω)
        · exact absurd h1 (no_chainE (by omega) ω)
        · exact absurd h1 (no_leafE (by omega) ω)
        · exact absurd h1 (no_ctrE (by omega) ω)
        · exact absurd h1 (no_srchE (by omega) (by omega) ω)
        · exact absurd h1 (no_rootE (by omega) ω)
      · exact absurd hc (no_ctrColl (by omega) ω)
    have hC_eq : ∀ ω y, CollBad spec q ω y →
        k.site.op ≤ 3 ∧ reduce (ftsRadix k) y = ftsNode (ofIdeal ω.2.2) k := by
      intro ω y h
      rcases h with ⟨k', hop', a', b', hq', _, hred'⟩ | hh
      · have hk_eq := huniq k' a' b' hq'; subst hk_eq; exact ⟨hop', hred'⟩
      · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
        · exact absurd h1 (no_chainC (by omega) ω y)
        · exact absurd h1 (no_leafC (by omega) ω y)
        · exact absurd h1 (no_parC (by omega) ω y)
        · exact absurd h1 (no_rootC (by omega) ω y)
        · exact absurd h1 (no_wordC0 (by omega) ω y)
        · exact absurd h1 (no_wordC1 (by omega) ω y)
    have hE_le : Pr[EarlyBad spec sd q | m] ≤ ftsEarlyBound k :=
      (probEvent_mono fun ω _ h => hE_eq ω h).trans (fts_early_price spec sd askedG ω0 hnd k q)
    cases k with
    | seed p j => exact query_tag64_seed spec sd askedG ω0 q p j hE_le fun ω y h => (hC_eq ω y h).1
    | term p i st =>
      rcases st with ⟨st, hst⟩
      cases st with
      | zero =>
        simp only [ftsEarlyBound] at hE_le
        exact query_tag64_term0 spec sd askedG ω0 q p i hst hE_le fun ω y h => by
          have := (hC_eq ω y h).2; simpa [ftsRadix] using this
      | succ s =>
        simp only [ftsEarlyBound, Nat.succ_ne_zero, if_false] at hE_le
        exact query_tag64_chain spec sd askedG ω0 q _ hE_le fun ω y h => by
          have := (hC_eq ω y h).2; simpa [ftsRadix] using this
    | bot p i =>
      exact query_tag64_chain spec sd askedG ω0 q _ hE_le fun ω y h => (hC_eq ω y h).2
    | inc p n i st =>
      exact query_tag64_chain spec sd askedG ω0 q _ hE_le fun ω y h => (hC_eq ω y h).2
    | mrg p n i =>
      rcases n with ⟨nv, hnv⟩
      by_cases h48 : nv = 48
      · subst h48
        simp only [ftsEarlyBound] at hE_le
        exact query_tag64_mrg48 spec sd askedG ω0 q p hnv i hE_le fun ω y h => by
          have := (hC_eq ω y h).2; simpa [ftsRadix] using this
      · simp only [ftsEarlyBound, if_neg h48] at hE_le
        exact query_tag64_chain spec sd askedG ω0 q _ hE_le fun ω y h => by
          have := (hC_eq ω y h).2; simpa [ftsRadix, h48] using this
  · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
      rw [probEvent_eq_zero fun ω _ h => ?_]
      rcases h with hs | ⟨k', _, hq'⟩ | hh | hc
      · exact no_salt (by omega) ω hs
      · exact hex ⟨k', _, _, hq'⟩
      · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
        · exact no_prfE (by omega) ω h1
        · exact no_chainE (by omega) ω h1
        · exact no_leafE (by omega) ω h1
        · exact no_ctrE (by omega) ω h1
        · exact no_srchE (by omega) (by omega) ω h1
        · exact no_rootE (by omega) ω h1
      · exact no_ctrColl (by omega) ω hc
    have hC0 : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
      rw [probEvent_eq_zero fun y _ h => ?_]
      rcases h with ⟨k', _, a', b', hq', _, _⟩ | hh
      · exact hex ⟨k', a', b', hq'⟩
      · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
        · exact no_chainC (by omega) ω y h1
        · exact no_leafC (by omega) ω y h1
        · exact no_parC (by omega) ω y h1
        · exact no_rootC (by omega) ω y h1
        · exact no_wordC0 (by omega) ω y h1
        · exact no_wordC1 (by omega) ω y h1
    exact (price_hidden m hE0 hC0).trans (by simp)

theorem query_tag5 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) (ht5 : q.2.toNat % 256 = 5) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤
      cmpRate := by
  let S := SeenEq spec sd askedG ω0
  have h0 : ∃ ω, S ω := ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  let m := unif S h0
  have no_salt := @no_salt_top (q := q)
  have no_ftsE := @no_ftsE_top (sd := sd) (q := q)
  have no_ftsC := @no_ftsC_top (q := q)
  have no_prfE := @no_prfE_top (q := q)
  have no_chainE := @no_chainE_top (spec := spec) (sd := sd) (q := q)
  have no_chainC := @no_chainC_top (q := q)
  have no_leafE := @no_leafE_top (sd := sd) (q := q)
  have no_leafC := @no_leafC_top (q := q)
  have no_ctrE := @no_ctrE_top (sd := sd) (q := q)
  have no_ctrColl := @no_ctrColl_top (spec := spec) (sd := sd) (q := q)
  have no_wordC0 := @no_wordC0_top (spec := spec) (q := q)
  have no_wordC1 := @no_wordC1_top (spec := spec) (q := q)
  have no_srchE := @no_srchE_top (spec := spec) (sd := sd) (q := q)
  have no_rootE := @no_rootE_top (spec := spec) (sd := sd) (q := q)
  have no_parC := @no_parC_top (spec := spec) (q := q)
  have no_rootC := @no_rootC_top (spec := spec) (q := q)
  rcases Classical.em (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)) (es : List Node) (x : Node),
      q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val es x)) with hex | hex
  · obtain ⟨lf, ci, st, es0, x0, hq5⟩ := hex
    have huniq : ∀ (lf' : LeafIdx) (ci' : Fin (L lf'.1.val)) (st' : Fin (w lf'.1.val - 1)) (es' : List Node) (x' : Node),
        q = asQuery (HT.step (posOf lf'.1 lf'.2.1 lf'.2.2) lf'.1.val ci'.val st'.val es' x') →
        (⟨lf', ci', st'⟩ : ChainKey) = ⟨lf, ci, st⟩ ∧ x' = x0 := by
      intro lf' ci' st' es' x' hq'
      have hEq := hq'.symm.trans hq5
      have hlt_lf : ∀ u : LeafIdx, u.2.2.val < 1024 := leafIdx_lt_1024
      have hlt_ci : ∀ (l : Fin 4) (c : Fin (L l.val)), c.val < 32 := fun l c => by
        have := c.isLt; fin_cases l <;> simp [L] at this <;> omega
      have hlt_st : ∀ (l : Fin 4) (s : Fin (w l.val - 1)), s.val < 128 := fun l s => by
        have := s.isLt; fin_cases l <;> simp [w] at this <;> omega
      unfold HT.step at hEq
      rw [tree_posOf, leaf_posOf, tree_posOf, leaf_posOf] at hEq
      have hbf := htBlock_fields (by decide) (by decide) lf'.1.isLt lf.1.isLt
        (lt_of_lt_of_le lf'.2.1.isLt (treeCount_lt_2p37 _).le)
        (lt_of_lt_of_le lf.2.1.isLt (treeCount_lt_2p37 _).le)
        (hlt_lf lf') (hlt_lf lf) (hlt_ci lf'.1 ci') (hlt_ci lf.1 ci)
        (hlt_st lf'.1 st') (hlt_st lf.1 st) (by decide) (by decide) hEq
      have hl_eq : lf'.1 = lf.1 := Fin.ext hbf.2.1
      rcases lf' with ⟨l1, tr1, idx1⟩; rcases lf with ⟨l2, tr2, idx2⟩
      dsimp only at hl_eq; subst hl_eq
      have htr_eq : tr1 = tr2 := Fin.ext hbf.2.2.1
      have hidx_eq : idx1 = idx2 := Fin.ext hbf.2.2.2.1
      subst htr_eq hidx_eq
      have hci_eq : ci' = ci := Fin.ext hbf.2.2.2.2.1
      have hst_eq : st' = st := Fin.ext hbf.2.2.2.2.2.1
      subst hci_eq hst_eq
      exact ⟨rfl, hbf.2.2.2.2.2.2.2.1⟩
    have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN P_CHAIN (2 ^ 256) := fun ω => by
      refine (probEvent_mono fun y _ h => ?_).trans
        (pr_reduce_eq chainRadix chainRadix_pos chainRadix_le (chainNode (ofIdeal ω.2.2) lf ci (st.val + 1)))
      rcases h with hf | hh
      · exact absurd hf (no_ftsC (by omega) ω y)
      · rcases hh with ⟨lf', ci', st', es', x', hq', _, hred⟩ | h1 | h1 | h1 | h1 | h1
        · obtain ⟨hck, _⟩ := huniq lf' ci' st' es' x' hq'
          cases hck; exact hred
        · exact absurd h1 (no_leafC (by omega) ω y)
        · exact absurd h1 (no_parC (by omega) ω y)
        · exact absurd h1 (no_rootC (by omega) ω y)
        · exact absurd h1 (no_wordC0 (by omega) ω y)
        · exact absurd h1 (no_wordC1 (by omega) ω y)
    have hE_only : ∀ ω, S ω → EarlyBad spec sd q ω →
        ¬ KeyExposedHt (spec.S ω0.2.2) sd (.chain ⟨lf, ci, st⟩) ∧
        chainInput (ofIdeal ω.2.2) lf ci st = x0 := by
      intro ω hω h
      rcases h with hs | hf | hh | hc
      · exact absurd hs (no_salt (by omega) ω)
      · exact absurd hf (no_ftsE (by omega) ω)
      · rcases hh with h1 | ⟨lf', ci', st', hne', hq'⟩ | h1 | h1 | h1 | h1
        · exact absurd h1 (no_prfE (by omega) ω)
        · obtain ⟨hck, hx⟩ := huniq lf' ci' st' _ _ hq'
          cases hck
          have hiw := seenEq_issuedWord hω lf
          refine ⟨fun hex => hne' ⟨hex.1, by rw [hiw]; exact hex.2⟩, hx⟩
        · exact absurd h1 (no_leafE (by omega) ω)
        · exact absurd h1 (no_ctrE (by omega) ω)
        · exact absurd h1 (no_srchE (by omega) (by omega) ω)
        · exact absurd h1 (no_rootE (by omega) ω)
      · exact absurd hc (no_ctrColl (by omega) ω)
    by_cases hexp : KeyExposedHt (spec.S ω0.2.2) sd (.chain ⟨lf, ci, st⟩)
    · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
        rw [probEvent_eq_zero fun ω hω h => (hE_only ω (by
          have hne : Pr[= ω | m] ≠ 0 := by simpa [mem_support_iff] using hω
          unfold m at hne; rw [S2795.Red.Gen.prob_unif_eq] at hne
          by_contra hns; rw [if_neg hns] at hne; exact hne rfl) h).1 hexp]
      exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_chain_only)
    · rcases st with ⟨stv, hstv⟩
      cases stv with
      | zero =>
        have hnot0 : ¬ (LeafSigned sd lf ∧ UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf) ci.val = w lf.1.val - 1) := by
          rintro ⟨hls, hd⟩; exact hexp ⟨hls, by omega⟩
        obtain ⟨put, hF⟩ := free_wots_start spec sd askedG ω0 lf ci hnot0
        by_cases hxlt : x0.toNat < P_F
        · have hE : Pr[EarlyBad spec sd q | m] ≤ frN 1 P_F := by
            refine (probEvent_mono fun ω hω h => ?_).trans
              (hF.prob_le h0 (pr_fin_eq (⟨x0.toNat, hxlt⟩ : FeT)))
            have hS : S ω := by
              have hne : Pr[= ω | m] ≠ 0 := by simpa [mem_support_iff] using hω
              unfold m at hne; rw [S2795.Red.Gen.prob_unif_eq] at hne
              by_contra hns; rw [if_neg hns] at hne; exact hne rfl
            have hx := (hE_only ω hS h).2
            unfold chainInput at hx
            rw [startOf_ofIdeal] at hx
            have hv := congrArg BitVec.toNat hx
            simp only [BitVec.toNat_ofNat] at hv
            have hlt_e : (eval (grpPtNat (leafGrp lf)) (ω.2.2.1 (leafGrp lf)) (leafGrpPtCi lf ci)).val < 2 ^ 129 :=
              lt_of_lt_of_le (eval _ _ _).isLt P_F_le
            change (eval (grpPtNat (leafGrp lf)) (ω.2.2.1 (leafGrp lf)) (leafGrpPtCi lf ci)).val % 2 ^ 129 = x0.toNat at hv
            rw [Nat.mod_eq_of_lt hlt_e] at hv
            exact Fin.ext hv
          exact (price_hidden m hE hC).trans rate_wots0
        · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
            rw [probEvent_eq_zero fun ω hω h => ?_]
            have hS : S ω := by
              have hne : Pr[= ω | m] ≠ 0 := by simpa [mem_support_iff] using hω
              unfold m at hne; rw [S2795.Red.Gen.prob_unif_eq] at hne
              by_contra hns; rw [if_neg hns] at hne; exact hne rfl
            have hx := (hE_only ω hS h).2
            unfold chainInput at hx
            rw [startOf_ofIdeal] at hx
            have hv := congrArg BitVec.toNat hx
            simp only [BitVec.toNat_ofNat] at hv
            have hlt_e : (eval (grpPtNat (leafGrp lf)) (ω.2.2.1 (leafGrp lf)) (leafGrpPtCi lf ci)).val < P_F :=
              (eval _ _ _).isLt
            have hlt_129 : (eval (grpPtNat (leafGrp lf)) (ω.2.2.1 (leafGrp lf)) (leafGrpPtCi lf ci)).val < 2 ^ 129 :=
              lt_of_lt_of_le hlt_e P_F_le
            change (eval (grpPtNat (leafGrp lf)) (ω.2.2.1 (leafGrp lf)) (leafGrpPtCi lf ci)).val % 2 ^ 129 = x0.toNat at hv
            rw [Nat.mod_eq_of_lt hlt_129] at hv
            exact hxlt (hv ▸ hlt_e)
          exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_chain_only)
      | succ s =>
        let ckPrev : ChainKey := ⟨lf, ci, ⟨s, by omega⟩⟩
        have hnot_prev : ¬ (LeafSigned sd lf ∧ w lf.1.val - 1 - UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf) ci.val ≤ s + 1) :=
          fun h => hexp h
        have hE : Pr[EarlyBad spec sd q | m] ≤ frN P_CHAIN (2 ^ 256) := by
          refine (probEvent_mono fun ω hω h => ?_).trans
            ((free_chain_one spec sd askedG ω0 ckPrev hnot_prev).prob_le h0
              (pr_reduce_eq chainRadix chainRadix_pos chainRadix_le x0))
          have hS : S ω := by
            have hne : Pr[= ω | m] ≠ 0 := by simpa [mem_support_iff] using hω
            unfold m at hne; rw [S2795.Red.Gen.prob_unif_eq] at hne
            by_contra hns; rw [if_neg hns] at hne; exact hne rfl
          have hx := (hE_only ω hS h).2
          simpa only [chainInput, ofIdeal_chain] using hx
        exact (price_hidden m hE hC).trans rate_chain2
  · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
      rw [probEvent_eq_zero fun ω _ h => ?_]
      rcases h with hs | hf | hh | hc
      · exact no_salt (by omega) ω hs
      · exact no_ftsE (by omega) ω hf
      · rcases hh with h1 | ⟨lf', ci', st', _, hq'⟩ | h1 | h1 | h1 | h1
        · exact no_prfE (by omega) ω h1
        · exact hex ⟨lf', ci', st', _, _, hq'⟩
        · exact no_leafE (by omega) ω h1
        · exact no_ctrE (by omega) ω h1
        · exact no_srchE (by omega) (by omega) ω h1
        · exact no_rootE (by omega) ω h1
      · exact no_ctrColl (by omega) ω hc
    have hC0 : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
      rw [probEvent_eq_zero fun y _ h => ?_]
      rcases h with hf | hh
      · exact no_ftsC (by omega) ω y hf
      · rcases hh with ⟨lf', ci', st', es', x', hq', _, _⟩ | h1 | h1 | h1 | h1 | h1
        · exact hex ⟨lf', ci', st', es', x', hq'⟩
        · exact no_leafC (by omega) ω y h1
        · exact no_parC (by omega) ω y h1
        · exact no_rootC (by omega) ω y h1
        · exact no_wordC0 (by omega) ω y h1
        · exact no_wordC1 (by omega) ω y h1
    exact (price_hidden m hE0 hC0).trans (by simp)


theorem query_tag6 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) (ht6 : q.2.toNat % 256 = 6) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤
      cmpRate := by
  let S := SeenEq spec sd askedG ω0
  have h0 : ∃ ω, S ω := ⟨ω0, seenEq_refl spec sd askedG ω0⟩
  let m := unif S h0
  have no_salt := @no_salt_top (q := q)
  have no_ftsE := @no_ftsE_top (sd := sd) (q := q)
  have no_ftsC := @no_ftsC_top (q := q)
  have no_prfE := @no_prfE_top (q := q)
  have no_chainE := @no_chainE_top (spec := spec) (sd := sd) (q := q)
  have no_chainC := @no_chainC_top (q := q)
  have no_leafE := @no_leafE_top (sd := sd) (q := q)
  have no_leafC := @no_leafC_top (q := q)
  have no_ctrE := @no_ctrE_top (sd := sd) (q := q)
  have no_ctrColl := @no_ctrColl_top (spec := spec) (sd := sd) (q := q)
  have no_wordC0 := @no_wordC0_top (spec := spec) (q := q)
  have no_wordC1 := @no_wordC1_top (spec := spec) (q := q)
  have no_srchE := @no_srchE_top (spec := spec) (sd := sd) (q := q)
  have no_rootE := @no_rootE_top (spec := spec) (sd := sd) (q := q)
  have no_parC := @no_parC_top (spec := spec) (q := q)
  have no_rootC := @no_rootC_top (spec := spec) (q := q)
  rcases Classical.em (∃ (lf : LeafIdx) (ts : List Node),
      q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ts)) with hex | hex
  · obtain ⟨lf, ts0, hq6⟩ := hex
    have huniq : ∀ (lf' : LeafIdx) (ts' : List Node),
        q = asQuery (HT.leafBlock (posOf lf'.1 lf'.2.1 lf'.2.2) lf'.1.val ts') →
        lf' = lf ∧ ts'.getD 0 0 = ts0.getD 0 0 ∧ ts'.getD 1 0 = ts0.getD 1 0 := by
      intro lf' ts' hq'
      have hEq := hq'.symm.trans hq6
      have hlt_lf : ∀ u : LeafIdx, u.2.2.val < 1024 := leafIdx_lt_1024
      unfold HT.leafBlock at hEq
      rw [tree_posOf, leaf_posOf, tree_posOf, leaf_posOf] at hEq
      have hbf := htBlock_fields (by decide) (by decide) lf'.1.isLt lf.1.isLt
        (lt_of_lt_of_le lf'.2.1.isLt (treeCount_lt_2p37 _).le)
        (lt_of_lt_of_le lf.2.1.isLt (treeCount_lt_2p37 _).le)
        (hlt_lf lf') (hlt_lf lf) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hEq
      have hl_eq : lf'.1 = lf.1 := Fin.ext hbf.2.1
      rcases lf' with ⟨l1, tr1, idx1⟩; rcases lf with ⟨l2, tr2, idx2⟩
      dsimp only at hl_eq; subst hl_eq
      exact ⟨Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hbf.2.2.1) (Fin.ext hbf.2.2.2.1))),
        hbf.2.2.2.2.2.2.2.1, hbf.2.2.2.2.2.2.2.2.1⟩
    have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN P_MERKLE (2 ^ 256) := fun ω => by
      refine (probEvent_mono fun y _ h => ?_).trans
        (pr_reduce_eq merkleRadix merkleRadix_pos merkleRadix_le (leafVal (ofIdeal ω.2.2) lf))
      rcases h with hf | hh
      · exact absurd hf (no_ftsC (by omega) ω y)
      · rcases hh with h1 | ⟨lf', ts', hq', _, hred⟩ | h1 | h1 | h1 | h1
        · exact absurd h1 (no_chainC (by omega) ω y)
        · obtain ⟨rfl, _⟩ := huniq lf' ts' hq'; exact hred
        · exact absurd h1 (no_parC (by omega) ω y)
        · exact absurd h1 (no_rootC (by omega) ω y)
        · exact absurd h1 (no_wordC0 (by omega) ω y)
        · exact absurd h1 (no_wordC1 (by omega) ω y)
    by_cases hls : LeafSigned sd lf
    · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
        rw [probEvent_eq_zero fun ω _ h => ?_]
        rcases h with hs | hf | hh | hc
        · exact no_salt (by omega) ω hs
        · exact no_ftsE (by omega) ω hf
        · rcases hh with h1 | h1 | ⟨lf', hn', hq'⟩ | h1 | h1 | h1
          · exact no_prfE (by omega) ω h1
          · exact no_chainE (by omega) ω h1
          · obtain ⟨rfl, _⟩ := huniq lf' _ hq'; exact hn' hls
          · exact no_ctrE (by omega) ω h1
          · exact no_srchE (by omega) (by omega) ω h1
          · exact no_rootE (by omega) ω h1
        · exact no_ctrColl (by omega) ω hc
      exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_merkle_only)
    · have hl3 : 3 ≤ L lf.1.val := L_ge_3 lf.1
      have hw2 : 2 ≤ w lf.1.val := w_ge_2 lf.1
      let ck0 : ChainKey := ⟨lf, ⟨L lf.1.val - 3, by omega⟩, ⟨w lf.1.val - 2, by omega⟩⟩
      let ck1 : ChainKey := ⟨lf, ⟨L lf.1.val - 3 + 1, by omega⟩, ⟨w lf.1.val - 2, by omega⟩⟩
      have hne_ck : ck0 ≠ ck1 := by
        intro heq
        have : L lf.1.val - 3 = L lf.1.val - 3 + 1 :=
          congrArg (fun x : ChainKey => x.2.1.val) heq
        omega
      have hE : Pr[EarlyBad spec sd q | m] ≤ frN P_CHAIN (2 ^ 256) * frN P_CHAIN (2 ^ 256) := by
        refine (probEvent_mono fun ω _ h => ?_).trans
          ((free_chain_pair spec sd askedG ω0 ck0 ck1 hne_ck (fun h => hls h.1) (fun h => hls h.1)).pair_le
            h0 (pr_reduce_eq chainRadix chainRadix_pos chainRadix_le (ts0.getD 0 0))
               (pr_reduce_eq chainRadix chainRadix_pos chainRadix_le (ts0.getD 1 0)))
        rcases h with hs | hf | hh | hc
        · exact absurd hs (no_salt (by omega) ω)
        · exact absurd hf (no_ftsE (by omega) ω)
        · rcases hh with h1 | h1 | ⟨lf', _, hq'⟩ | h1 | h1 | h1
          · exact absurd h1 (no_prfE (by omega) ω)
          · exact absurd h1 (no_chainE (by omega) ω)
          · obtain ⟨hlfeq, ha0, ha1⟩ := huniq lf' _ hq'; rw [hlfeq] at ha0 ha1
            have hg0 : (absEnds (ofIdeal ω.2.2) lf).getD 0 0 = reduce chainRadix (ω.2.2.2.2.1 ck0) := by
              unfold absEnds; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
              simp [ck0, chainEnd, ofIdeal_chain]
            have hg1 : (absEnds (ofIdeal ω.2.2) lf).getD 1 0 = reduce chainRadix (ω.2.2.2.2.1 ck1) := by
              unfold absEnds; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
              simp [ck1, chainEnd, ofIdeal_chain]
            exact ⟨hg0.symm.trans ha0, hg1.symm.trans ha1⟩
          · exact absurd h1 (no_ctrE (by omega) ω)
          · exact absurd h1 (no_srchE (by omega) (by omega) ω)
          · exact absurd h1 (no_rootE (by omega) ω)
        · exact absurd hc (no_ctrColl (by omega) ω)
      exact (price_hidden m hE hC).trans rate_leaf
  · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
      rw [probEvent_eq_zero fun ω _ h => ?_]
      rcases h with hs | hf | hh | hc
      · exact no_salt (by omega) ω hs
      · exact no_ftsE (by omega) ω hf
      · rcases hh with h1 | h1 | ⟨lf', _, hq'⟩ | h1 | h1 | h1
        · exact no_prfE (by omega) ω h1
        · exact no_chainE (by omega) ω h1
        · exact hex ⟨lf', _, hq'⟩
        · exact no_ctrE (by omega) ω h1
        · exact no_srchE (by omega) (by omega) ω h1
        · exact no_rootE (by omega) ω h1
      · exact no_ctrColl (by omega) ω hc
    have hC0 : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
      rw [probEvent_eq_zero fun y _ h => ?_]
      rcases h with hf | hh
      · exact no_ftsC (by omega) ω y hf
      · rcases hh with h1 | ⟨lf', ts', hq', _, _⟩ | h1 | h1 | h1 | h1
        · exact no_chainC (by omega) ω y h1
        · exact hex ⟨lf', ts', hq'⟩
        · exact no_parC (by omega) ω y h1
        · exact no_rootC (by omega) ω y h1
        · exact no_wordC0 (by omega) ω y h1
        · exact no_wordC1 (by omega) ω y h1
    exact (price_hidden m hE0 hC0).trans (by simp)



end

#print axioms query_tag2
#print axioms query_tag9
#print axioms query_tag64
#print axioms query_tag5
#print axioms query_tag6

end ShrincsGolfCandidate.Match.Tapered.Comparison
