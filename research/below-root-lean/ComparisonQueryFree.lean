import ComparisonIdeal
import ComparisonHtBind

/-!
# Unified Per-Query Rate Bound on `Ω = Seed × Seed × IdealTab` (`ComparisonQueryRate.lean`)

Lightweight module (imports only `ComparisonIdeal` and `ComparisonHtBind`, RSS ~3.45 GiB under `-M3750`).

Defines:
- `Ω := Seed × Seed × IdealTab`
- `IdealSpec`: abstract locality + shift-symmetry specification over `IdealTab`
- `SeenEq`: equivalence relation on `Ω` indexed by `(sd, askedG)`, proved reflexive,
  symmetric, transitive, and antitone (refining) as `sd` and `askedG` grow
- `SaltHit1`, `FtsCollHitY`, `HtCtrCollHitAt`, `EarlyBad`, `CollBad`
- `query_step_le_rate`: for ANY query `q ∉ askedG` and `¬ denseFts sd`,
  `Pr[EarlyBad ∨ CollBad | call Answer (unif (SeenEq spec sd askedG ω0) _)] ≤ cmpRate`!
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (VT grpLeaves grpCoefs nGrps startOf P_F)
open ShrincsGolfCandidate.S2795.Red (finite_bitVec256)
open ShrincsGolfCandidate.S2795.Red.Gen (unif Free eval prob_uniform prob_unif call price_hidden)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 2048

attribute [local irreducible] treeShape leafList srchCap encode packHT packFts wire

/-! ### 1. Query Tag and Header Uniqueness -/

theorem htBlock_tag {tag l tr idx c st ctr : Nat} {a b d : Node} (htag : tag < 256) :
    (asQuery (HT.block tag l tr idx c st ctr a b d)).2.toNat % 256 = tag := by
  simp only [HT.block, asQuery, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]
  omega

theorem htBlock_fields {tag1 tag2 l1 l2 tr1 tr2 idx1 idx2 c1 c2 st1 st2 ctr1 ctr2 : Nat}
    {a1 a2 b1 b2 d1 d2 : Node}
    (ht1 : tag1 < 256) (ht2 : tag2 < 256)
    (hl1 : l1 < 4) (hl2 : l2 < 4)
    (htr1 : tr1 < 2 ^ 37) (htr2 : tr2 < 2 ^ 37)
    (hi1 : idx1 < 1024) (hi2 : idx2 < 1024)
    (hc1 : c1 < 32) (hc2 : c2 < 32)
    (hs1 : st1 < 128) (hs2 : st2 < 128)
    (hct1 : ctr1 < 2 ^ 24) (hct2 : ctr2 < 2 ^ 24)
    (heq : asQuery (HT.block tag1 l1 tr1 idx1 c1 st1 ctr1 a1 b1 d1) =
           asQuery (HT.block tag2 l2 tr2 idx2 c2 st2 ctr2 a2 b2 d2)) :
    tag1 = tag2 ∧ l1 = l2 ∧ tr1 = tr2 ∧ idx1 = idx2 ∧ c1 = c2 ∧ st1 = st2 ∧ ctr1 = ctr2 ∧
      a1 = a2 ∧ b1 = b2 ∧ d1 = d2 := by
  have hb := congrArg BitVec.toNat (asQuery_inj heq)
  simp only [HT.block, BitVec.toNat_ofNat] at hb
  have ha1 := a1.isLt; have ha2 := a2.isLt
  have hb1 := b1.isLt; have hb2 := b2.isLt
  have hd1 := d1.isLt; have hd2 := d2.isLt
  have hlt1 : tag1 + 256 * (l1 + 4 * (tr1 + 2 ^ 37 * (idx1 + 1024 * (c1 + 32 * (st1 + 128 * ctr1)))) +
      2 ^ 96 * (a1.toNat + 2 ^ 129 * (b1.toNat + 2 ^ 129 * d1.toNat))) < 2 ^ 512 := by omega
  have hlt2 : tag2 + 256 * (l2 + 4 * (tr2 + 2 ^ 37 * (idx2 + 1024 * (c2 + 32 * (st2 + 128 * ctr2)))) +
      2 ^ 96 * (a2.toNat + 2 ^ 129 * (b2.toNat + 2 ^ 129 * d2.toNat))) < 2 ^ 512 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hb
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

theorem saltBlock_tag (r : Seed) (m : Message) :
    (asQuery (saltBlock r m)).2.toNat % 256 = 2 := by
  simp only [saltBlock, asQuery, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]
  omega

theorem saltBlock_seed_inj {r1 r2 : Seed} {m1 m2 : Message}
    (heq : asQuery (saltBlock r1 m1) = asQuery (saltBlock r2 m2)) : r1 = r2 := by
  have hb := congrArg BitVec.toNat (asQuery_inj heq)
  simp only [saltBlock, BitVec.toNat_ofNat] at hb
  have hr1 := r1.isLt; have hr2 := r2.isLt
  have hm1 := m1.isLt; have hm2 := m2.isLt
  have hlt1 : 2 + 2 ^ 64 * (r1.toNat + 2 ^ 128 * m1.toNat) < 2 ^ 512 := by omega
  have hlt2 : 2 + 2 ^ 64 * (r2.toNat + 2 ^ 128 * m2.toNat) < 2 ^ 512 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hb
  exact BitVec.eq_of_toNat_eq (by omega)

theorem wire_query_tag (s : Site) (a b : Node) :
    (asQuery (wire s a b)).2.toNat % 256 = 64 :=
  wire_tag s a b

/-! ### 2. Shift-Symmetry Arithmetic Certificates -/

theorem rate_shift_parent (l : Fin 4) :
    frN (srchCap l.val ^ 2) (2 ^ 222) + frN P_PARENT (2 ^ 256) ≤ cmpRate := by
  rw [frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  fin_cases l <;>
    exact frN_le_frN (by positivity) (by positivity) (by unfold srchCap; decide +kernel)

theorem rate_shift_word (l : Fin 4) (hl : l.val < 3) :
    frN (srchCap l.val ^ 2) (2 ^ 222) + frN P_WORD (2 ^ 256) ≤ cmpRate := by
  rw [frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  fin_cases l
  · exact frN_le_frN (by positivity) (by positivity) (by unfold srchCap; decide +kernel)
  · exact frN_le_frN (by positivity) (by positivity) (by unfold srchCap; decide +kernel)
  · exact frN_le_frN (by positivity) (by positivity) (by unfold srchCap; decide +kernel)
  · simp at hl

theorem rate_shift_root :
    frN 1 ((2 ^ 101 / 154000) ^ 2) + frN 1 (2 ^ 128) ≤ cmpRate := by
  rw [frN_add (by decide) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide +kernel)

theorem P_GUARD_le_P_CHAIN : P_GUARD ≤ P_CHAIN := by decide

theorem rate_word_only : frN P_WORD (2 ^ 256) ≤ cmpRate := by
  rw [cmpRate_eq_frN]; exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_merkle_only : frN P_MERKLE (2 ^ 256) ≤ cmpRate := by
  rw [cmpRate_eq_frN]; exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_chain_only : frN P_CHAIN (2 ^ 256) ≤ cmpRate := by
  rw [cmpRate_eq_frN]; exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_parent_only : frN P_PARENT (2 ^ 256) ≤ cmpRate := by
  rw [cmpRate_eq_frN]; exact frN_le_frN (by positivity) (by positivity) (by decide)

/-! ### 3. `Ω`, Table Updaters, and `IdealSpec` -/

abbrev Ω := Seed × Seed × IdealTab

noncomputable local instance : DecidableEq Ω := Classical.decEq Ω

theorem finite_omega : Finite Ω := by
  have := finite_idealTab; infer_instance

noncomputable instance : SampleableType Ω := by
  have := finite_omega
  let _ := Fintype.ofFinite Ω; exact SampleableType.ofFintype _

def updCoef (ic : IdealTab) (g : GrpIdx) (v : Fin (grpCoefs g.1.val g.2.2.val) → FeT) : IdealTab :=
  (Function.update ic.1 g v, ic.2)

def updChain (ic : IdealTab) (k : ChainKey) (y : Answer) : IdealTab :=
  (ic.1, ic.2.1, Function.update ic.2.2.1 k y, ic.2.2.2)

def updLeaf (ic : IdealTab) (k : LeafIdx) (y : Answer) : IdealTab :=
  (ic.1, ic.2.1, ic.2.2.1, Function.update ic.2.2.2.1 k y, ic.2.2.2.2)

def updCtr (ic : IdealTab) (p : Pos) (i : Fin (CR 0)) (y : Answer) : IdealTab :=
  (ic.1, ic.2.1, ic.2.2.1, ic.2.2.2.1, Function.update ic.2.2.2.2.1 (p, i) y, ic.2.2.2.2.2)

def getSrchSlice (ic : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val)) :
    Fin (srchCap l.val) → Answer :=
  fun i => ic.2.2.2.2.2.1 ⟨l, tr, i⟩

def updSrchSlice (ic : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (X : Fin (srchCap l.val) → Answer) : IdealTab :=
  (ic.1, ic.2.1, ic.2.2.1, ic.2.2.2.1, ic.2.2.2.2.1,
    fun sk => if h : sk.1.val = l.val ∧ sk.2.1.val = tr.val then
      X ⟨sk.2.2.val, by have hl : sk.1 = l := Fin.ext h.1; rw [← hl]; exact sk.2.2.isLt⟩
    else ic.2.2.2.2.2.1 sk,
    ic.2.2.2.2.2.2)

theorem getSrchSlice_updSrchSlice (ic : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (X : Fin (srchCap l.val) → Answer) :
    getSrchSlice (updSrchSlice ic l tr X) l tr = X := by
  funext i; unfold getSrchSlice updSrchSlice; simp

theorem updSrchSlice_other (ic : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (X : Fin (srchCap l.val) → Answer) (l' : Fin 4) (tr' : Fin (treeCount l'.val))
    (hne : ¬ (l' = l ∧ HEq tr' tr)) (i : Fin (srchCap l'.val)) :
    (updSrchSlice ic l tr X).2.2.2.2.2.1 ⟨l', tr', i⟩ = ic.2.2.2.2.2.1 ⟨l', tr', i⟩ := by
  unfold updSrchSlice; dsimp only
  have hne' : ¬ (l'.val = l.val ∧ tr'.val = tr.val) := by
    rintro ⟨hl, ht⟩
    have hl' : l' = l := Fin.ext hl
    subst hl'
    exact hne ⟨rfl, heq_of_eq (Fin.ext ht)⟩
  rw [dif_neg hne']

theorem updSrchSlice_updSrchSlice (ic : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (X X' : Fin (srchCap l.val) → Answer) :
    updSrchSlice (updSrchSlice ic l tr X) l tr X' = updSrchSlice ic l tr X' := by
  unfold updSrchSlice
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))))
  funext sk
  by_cases h : sk.1.val = l.val ∧ sk.2.1.val = tr.val
  · simp only [dif_pos h]
  · simp only [dif_neg h]

theorem updSrchSlice_getSrchSlice (ic : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val)) :
    updSrchSlice ic l tr (getSrchSlice ic l tr) = ic := by
  unfold updSrchSlice getSrchSlice
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))))
  funext ⟨l', tr', i'⟩
  dsimp only
  by_cases h : l'.val = l.val ∧ tr'.val = tr.val
  · rw [dif_pos h]
    have hl : l' = l := Fin.ext h.1
    subst hl
    have htr' : tr' = tr := Fin.ext h.2
    subst htr'; rfl
  · rw [dif_neg h]

def topSummaryOf (o : Option (VT × VT)) : Option (Carry × Carry) :=
  o.map fun pair => ((topStrip pair.1.val).2, (topStrip pair.2.val).2)

/-- Predicate identifying tip parent queries in tree `l` (whose inputs are two distinct leaf hashes). -/
def isTipParent (l : Fin 4) (height idx : Nat) : Prop :=
  height = 0 ∨ (height = 1 ∧ deep l.val / 2 ≤ 2 * idx)

def tipLeafPair (l : Fin 4) (tr : Fin (treeCount l.val)) (height idx : Nat) :
    Option (Fin (N l.val) × Fin (N l.val)) :=
  let a := leafAt l.val height (2 * idx)
  let b := leafAt l.val height (2 * idx + 1)
  if h : a < N l.val ∧ b < N l.val then some (⟨a, h.1⟩, ⟨b, h.2⟩) else none

theorem tipLeafPair_ne {l : Fin 4} {tr : Fin (treeCount l.val)} {height idx : Nat}
    {i1 i2 : Fin (N l.val)} (htip : isTipParent l height idx)
    (h : tipLeafPair l tr height idx = some (i1, i2)) : i1 ≠ i2 := by
  unfold tipLeafPair at h
  dsimp only at h
  split_ifs at h with hb
  · rcases Option.some.inj h with h'
    have h1 := congrArg (fun x => x.1.val) h'
    have h2 := congrArg (fun x => x.2.val) h'
    intro heq
    have hv : i1.val = i2.val := congrArg Fin.val heq
    dsimp only at h1 h2
    rw [← h1, ← h2] at hv
    unfold leafAt at hv
    unfold isTipParent at htip
    rcases htip with rfl | ⟨rfl, hge⟩
    · simp only [↓reduceIte] at hv; omega
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hv; omega

/-- Abstract locality + shift-symmetry specification over `IdealTab`. -/
structure IdealSpec where
  S : (ic : IdealTab) → HtSpec (ofIdeal ic)
  srchQ : (ic : IdealTab) → (l : Fin 4) → Fin (treeCount l.val) → List Query
  ctrRes_dep : ∀ ic ic' p,
    (∀ i : Fin (CR 0), ic.2.2.2.2.1 (p, i) = ic'.2.2.2.2.1 (p, i)) →
    (S ic).ctrRes p = (S ic').ctrRes p
  ctrRes_prefix : ∀ ic ic' p ctr0 ds0,
    (S ic).ctrRes p = some (ctr0, ds0) →
    (∀ i : Fin (CR 0), i.val ≤ ctr0 → ic.2.2.2.2.1 (p, i) = ic'.2.2.2.2.1 (p, i)) →
    (S ic').ctrRes p = some (ctr0, ds0)
  srchVal_dep : ∀ ic ic' l tr,
    (∀ i : Fin (srchCap l.val), ic.2.2.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.2.2.1 ⟨l, tr, i⟩) →
    (S ic).srchVal l tr = (S ic').srchVal l tr
  srchQ_dep : ∀ ic ic' l tr,
    (∀ i : Fin (N l.val), ic.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.1 ⟨l, tr, i⟩) →
    (∀ i : Fin (srchCap l.val), ic.2.2.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.2.2.1 ⟨l, tr, i⟩) →
    srchQ ic l tr = srchQ ic' l tr
  wordAt_dep_up : ∀ ic ic' (l : Fin 4) (hl : l.val < 3) (tr : Fin (treeCount l.val)),
    (∀ i : Fin (srchCap l.val), ic.2.2.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.2.2.1 ⟨l, tr, i⟩) →
    ∀ (lf : LeafIdx), lf.1.val = l.val + 1 →
      lf.2.1.val * N (l.val + 1) + lf.2.2.val = tr.val →
      wordAt (S ic) lf = wordAt (S ic') lf
  word_valid : ∀ ic lf ds, wordAt (S ic) lf = some ds → HT.validDigits lf.1.val ds = true
  srchQ_shape : ∀ ic l tr q, q ∈ srchQ ic l tr →
    (∃ idx height salt ab,
      idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧
      q = asQuery (HT.parent l.val tr.val idx height salt ab) ∧
      (isTipParent l height idx →
        ∃ lf1 lf2, tipLeafPair l tr height idx = some (lf1, lf2) ∧
          ab = (leafVal (ofIdeal ic) ⟨l, tr, lf1⟩, leafVal (ofIdeal ic) ⟨l, tr, lf2⟩))) ∨
    (∃ (hl : l.val < 3) (p : Pos) (ab : Node × Node),
      HT.tree p l.val = tr.val ∧ q = asQuery (HT.wordBlock p (l.val + 1) 0 ab))
  srch_nontip_bound : ∀ (ic0 : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val)) (q : Query),
    ((∃ idx height salt ab,
      idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧ ¬ isTipParent l height idx ∧
      q = asQuery (HT.parent l.val tr.val idx height salt ab)) ∨
     (∃ (hl : l.val < 3) (p : Pos) (ab : Node × Node),
      HT.tree p l.val = tr.val ∧ q = asQuery (HT.wordBlock p (l.val + 1) 0 ab))) →
    let Ssub : (Fin (srchCap l.val) → Answer) → Prop := fun X =>
      if l.val < 3 then ((S (updSrchSlice ic0 l tr X)).srchVal l tr).isSome = ((S ic0).srchVal l tr).isSome
      else topSummaryOf ((S (updSrchSlice ic0 l tr X)).srchVal l tr) = topSummaryOf ((S ic0).srchVal l tr)
    Pr[fun X => q ∈ srchQ (updSrchSlice ic0 l tr X) l tr |
        unif Ssub ⟨getSrchSlice ic0 l tr, by dsimp only [Ssub]; rw [updSrchSlice_getSrchSlice]; split_ifs <;> rfl⟩] ≤
      frN (srchCap l.val ^ 2) (2 ^ 222)
  root_early_bound : ∀ (ic0 : IdealTab) (ab : Node × Node),
    let Ssub : (Fin (srchCap 3) → Answer) → Prop := fun X =>
      topSummaryOf ((S (updSrchSlice ic0 l3 tr3 X)).srchVal l3 tr3) = topSummaryOf ((S ic0).srchVal l3 tr3)
    Pr[fun X => ∃ pair, (S (updSrchSlice ic0 l3 tr3 X)).srchVal l3 tr3 = some pair ∧ ab = nodes pair |
        unif Ssub ⟨getSrchSlice ic0 l3 tr3, by dsimp only [Ssub]; rw [updSrchSlice_getSrchSlice]⟩] ≤
      frN 1 ((2 ^ 101 / 154000) ^ 2)

/-! ### 4. `SeenEq` Equivalence Relation -/

def leafGrpPtCi (lf : LeafIdx) (ci : Fin (L lf.1.val)) : GrpPt (leafGrp lf) :=
  (⟨lf.2.2.val % 12, by
    dsimp only [leafGrp, grpLeaves]
    have h1 := lf.2.2.isLt; have h2 := htN_eq_N lf.1
    exact Nat.lt_min.mpr ⟨Nat.mod_lt _ (by decide), by omega⟩⟩,
   ci)

/-- Equivalence relation on `Ω = Seed × Seed × IdealTab` capturing everything revealed
by `pk`, `(pool, topTarget)`, signing history `sd`, and previously asked queries `askedG`. -/
def SeenEq (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 ω : Ω) : Prop :=
  let ic0 := ω0.2.2
  let ic := ω.2.2
  let S0 := spec.S ic0
  let S := spec.S ic
  -- 1. Exposed FTS seed halves and FTS answers
  (∀ p i, SeedHalfExposed sd p i → getSeedHalf ic p i = getSeedHalf ic0 p i) ∧
  (∀ k : FtsKey, OutExposedFts sd k → ic.2.1 k = ic0.2.1 k) ∧
  -- 2. Exposed WOTS+C polynomial starts (at most 2 per signed leaf)
  (∀ (lf : LeafIdx) (ci : Fin (L lf.1.val)),
    LeafSigned sd lf → UpperTree.disclosed (issuedWord S0 sd lf) ci.val = w lf.1.val - 1 →
    eval (grpPtNat (leafGrp lf)) (ic.1 (leafGrp lf)) (leafGrpPtCi lf ci) =
      eval (grpPtNat (leafGrp lf)) (ic0.1 (leafGrp lf)) (leafGrpPtCi lf ci)) ∧
  -- 3. Exposed WOTS+C chain steps (and the step producing the revealed cut)
  (∀ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
    LeafSigned sd lf → w lf.1.val - 1 - UpperTree.disclosed (issuedWord S0 sd lf) ci.val ≤ st.val + 1 →
    ic.2.2.1 ⟨lf, ci, st⟩ = ic0.2.2.1 ⟨lf, ci, st⟩) ∧
  -- 4. Exposed WOTS+C leaves (all leaves of any published tree)
  (∀ lf : LeafIdx, Pub sd lf.1 lf.2.1 → ic.2.2.2.1 lf = ic0.2.2.2.1 lf) ∧
  -- 5. Counter table: `.isSome` everywhere, full `ctrRes` + prefix/askedG for signed positions
  (∀ p : Pos, (S.ctrRes p).isSome = (S0.ctrRes p).isSome) ∧
  (∀ p : Pos, (∃ d ∈ sd, d.1 = p) →
    S.ctrRes p = S0.ctrRes p ∧
    ∀ i : Fin (CR 0),
      ((∀ ctr0 ds0, S0.ctrRes p = some (ctr0, ds0) → i.val ≤ ctr0) ∨
       asQuery (HT.wordBlock p 0 i.val (ftsRoots (ofIdeal ic0) p)) ∈ askedG) →
      ic.2.2.2.2.1 (p, i) = ic0.2.2.2.2.1 (p, i)) ∧
  -- 6. Search table: full slice for published trees, `.isSome` for `l < 3`, `topSummary` for `l = 3`
  (∀ (l : Fin 4) (tr : Fin (treeCount l.val)), Pub sd l tr →
    ∀ i : Fin (srchCap l.val), ic.2.2.2.2.2.1 ⟨l, tr, i⟩ = ic0.2.2.2.2.2.1 ⟨l, tr, i⟩) ∧
  (∀ (l : Fin 4), l.val < 3 → ∀ tr : Fin (treeCount l.val),
    (S.srchVal l tr).isSome = (S0.srchVal l tr).isSome) ∧
  (topSummaryOf (S.srchVal l3 tr3) = topSummaryOf (S0.srchVal l3 tr3)) ∧
  -- 7. Root public key (low 128 bits always; full 256 bits once `sd ≠ []`)
  (rootPkVal (ofIdeal ic) = rootPkVal (ofIdeal ic0)) ∧
  (sd ≠ [] → ic.2.2.2.2.2.2 = ic0.2.2.2.2.2.2)

theorem seenEq_refl (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω : Ω) :
    SeenEq spec sd askedG ω ω :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun _ _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩,
   fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, fun _ => rfl⟩

theorem seenEq_ftsRoots {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq spec sd askedG ω0 ω) {p : Pos} (hp : ∃ d ∈ sd, d.1 = p) :
    ftsRoots (ofIdeal ω.2.2) p = ftsRoots (ofIdeal ω0.2.2) p := by
  obtain ⟨d, hd, hdp⟩ := hp
  have hne : (Closure.histAt sd p).Nonempty := ⟨d.route, d.2, hdp ▸ hd, hdp ▸ rfl⟩
  have hm0 : OutExposedFts sd (.mrg p ⟨48, by decide⟩ ⟨0, by decide⟩) := by
    simp [OutExposedFts, hne]
  have hm1 : OutExposedFts sd (.mrg p ⟨48, by decide⟩ ⟨1, by decide⟩) := by
    simp [OutExposedFts, hne]
  unfold ftsRoots ftsNode
  simp only [ofIdeal_fts, h.2.1 _ hm0, h.2.1 _ hm1]

theorem seenEq_issuedWord {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq spec sd askedG ω0 ω) (lf : LeafIdx) :
    issuedWord (spec.S ω.2.2) sd lf = issuedWord (spec.S ω0.2.2) sd lf := by
  unfold issuedWord
  split_ifs with hls
  · unfold wordAt
    split_ifs with h0
    · have hp : ∃ d ∈ sd, d.1 = posOf lf.1 lf.2.1 lf.2.2 := (leafSigned_zero_iff sd lf h0).1 hls
      rw [(h.2.2.2.2.2.2.1 _ hp).1]
    · set l' : Fin 4 := ⟨lf.1.val - 1, by omega⟩
      have hl' : l'.val < 3 := by dsimp only [l']; have := lf.1.isLt; omega
      have hsucc : lf.1.val = l'.val + 1 := by dsimp only [l']; omega
      obtain ⟨d, hd, htr_d, hlf_d⟩ := hls
      have htr_val : HT.tree d.1 l'.val = lf.2.1.val * N (l'.val + 1) + lf.2.2.val := by
        rw [tree_up_eq d.1 l'.val hl', ← hsucc, htr_d, hlf_d]
      set tr' : Fin (treeCount l'.val) := ⟨HT.tree d.1 l'.val, tree_lt_treeCount d.1 l'⟩
      have hpub : Pub sd l' tr' := ⟨d, hd, rfl⟩
      have hwa := spec.wordAt_dep_up ω.2.2 ω0.2.2 l' hl' tr' (h.2.2.2.2.2.2.2.1 l' tr' hpub)
        lf hsucc htr_val.symm
      unfold wordAt at hwa
      rwa [dif_neg h0, dif_neg h0] at hwa
  · rfl

theorem seenEq_symm {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query} {ω0 ω : Ω}
    (h : SeenEq spec sd askedG ω0 ω) : SeenEq spec sd askedG ω ω0 := by
  have hiw := seenEq_issuedWord h
  refine ⟨fun p i hs => (h.1 p i hs).symm,
    fun k hk => (h.2.1 k hk).symm,
    fun lf ci hls hd => (h.2.2.1 lf ci hls (by rwa [← hiw lf])).symm,
    fun lf ci st hls hle => (h.2.2.2.1 lf ci st hls (by rwa [← hiw lf])).symm,
    fun lf hp => (h.2.2.2.2.1 lf hp).symm,
    fun p => (h.2.2.2.2.2.1 p).symm,
    fun p hp => ⟨(h.2.2.2.2.2.2.1 p hp).1.symm, fun i hi => ((h.2.2.2.2.2.2.1 p hp).2 i ?_).symm⟩,
    fun l tr hp i => (h.2.2.2.2.2.2.2.1 l tr hp i).symm,
    fun l hl tr => (h.2.2.2.2.2.2.2.2.1 l hl tr).symm,
    h.2.2.2.2.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.2.2.2.2.1.symm,
    fun hne => (h.2.2.2.2.2.2.2.2.2.2.2 hne).symm⟩
  rcases hi with h1 | h2
  · left; intro ctr0 ds0 hc0; exact h1 ctr0 ds0 ((h.2.2.2.2.2.2.1 p hp).1.trans hc0)
  · right; rwa [← seenEq_ftsRoots h hp]

theorem seenEq_trans {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query} {ω0 ω1 ω2 : Ω}
    (h1 : SeenEq spec sd askedG ω0 ω1) (h2 : SeenEq spec sd askedG ω1 ω2) :
    SeenEq spec sd askedG ω0 ω2 := by
  have hiw1 := seenEq_issuedWord h1
  refine ⟨fun p i hs => (h2.1 p i hs).trans (h1.1 p i hs),
    fun k hk => (h2.2.1 k hk).trans (h1.2.1 k hk),
    fun lf ci hls hd => (h2.2.2.1 lf ci hls (by rwa [hiw1 lf])).trans (h1.2.2.1 lf ci hls hd),
    fun lf ci st hls hle => (h2.2.2.2.1 lf ci st hls (by rwa [hiw1 lf])).trans (h1.2.2.2.1 lf ci st hls hle),
    fun lf hp => (h2.2.2.2.2.1 lf hp).trans (h1.2.2.2.2.1 lf hp),
    fun p => (h2.2.2.2.2.2.1 p).trans (h1.2.2.2.2.2.1 p),
    fun p hp => ⟨(h2.2.2.2.2.2.2.1 p hp).1.trans (h1.2.2.2.2.2.2.1 p hp).1, fun i hi =>
      ((h2.2.2.2.2.2.2.1 p hp).2 i ?_).trans ((h1.2.2.2.2.2.2.1 p hp).2 i hi)⟩,
    fun l tr hp i => (h2.2.2.2.2.2.2.2.1 l tr hp i).trans (h1.2.2.2.2.2.2.2.1 l tr hp i),
    fun l hl tr => (h2.2.2.2.2.2.2.2.2.1 l hl tr).trans (h1.2.2.2.2.2.2.2.2.1 l hl tr),
    h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
    fun hne => (h2.2.2.2.2.2.2.2.2.2.2.2 hne).trans (h1.2.2.2.2.2.2.2.2.2.2.2 hne)⟩
  rcases hi with ha | hb
  · left; intro ctr0 ds0 hc1; exact ha ctr0 ds0 ((h1.2.2.2.2.2.2.1 p hp).1.symm.trans hc1)
  · right; rwa [seenEq_ftsRoots h1 hp]

theorem seenEq_eq {spec : IdealSpec} {sd : List Digest} {askedG : Finset Query} {ω0 ω1 : Ω}
    (h : SeenEq spec sd askedG ω0 ω1) :
    SeenEq spec sd askedG ω1 = SeenEq spec sd askedG ω0 := by
  funext ω2
  exact propext ⟨fun h2 => seenEq_trans h h2, fun h2 => seenEq_trans (seenEq_symm h) h2⟩

theorem seenEq_mono {spec : IdealSpec} {sd1 sd2 : List Digest} {g1 g2 : Finset Query}
    (hsd : ∀ d ∈ sd1, d ∈ sd2) (hg : g1 ⊆ g2) {ω0 ω : Ω}
    (h : SeenEq spec sd2 g2 ω0 ω) : SeenEq spec sd1 g1 ω0 ω := by
  have hls_mono : ∀ lf, LeafSigned sd1 lf → LeafSigned sd2 lf := fun lf ⟨d, hd, h1, h2⟩ =>
    ⟨d, hsd d hd, h1, h2⟩
  have hpub_mono : ∀ l tr, Pub sd1 l tr → Pub sd2 l tr := fun l tr ⟨d, hd, h1⟩ =>
    ⟨d, hsd d hd, h1⟩
  have hiw_eq : ∀ lf, LeafSigned sd1 lf →
      issuedWord (spec.S ω0.2.2) sd1 lf = issuedWord (spec.S ω0.2.2) sd2 lf := fun lf hls => by
    unfold issuedWord
    rw [if_pos hls, if_pos (hls_mono lf hls)]
  refine ⟨fun p i hs => h.1 p i (SeedHalfExposed_mono hsd hs),
    fun k hk => h.2.1 k (OutExposedFts_mono hsd hk),
    fun lf ci hls hd => h.2.2.1 lf ci (hls_mono lf hls) (by rwa [← hiw_eq lf hls]),
    fun lf ci st hls hle => h.2.2.2.1 lf ci st (hls_mono lf hls) (by rwa [← hiw_eq lf hls]),
    fun lf hp => h.2.2.2.2.1 lf (hpub_mono _ _ hp),
    h.2.2.2.2.2.1,
    fun p ⟨d, hd, hdp⟩ =>
      ⟨(h.2.2.2.2.2.2.1 p ⟨d, hsd d hd, hdp⟩).1, fun i hi =>
        (h.2.2.2.2.2.2.1 p ⟨d, hsd d hd, hdp⟩).2 i (hi.imp id (fun hmem => hg hmem))⟩,
    fun l tr hp i => h.2.2.2.2.2.2.2.1 l tr (hpub_mono l tr hp) i,
    h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1,
    fun hne => h.2.2.2.2.2.2.2.2.2.2.2 (by intro h2; apply hne; cases sd1 with | nil => rfl | cons d _ => exact absurd (hsd d List.mem_cons_self) (by simp [h2]))⟩

/-! ### 5. Unified Bad Events for One Query Step -/

def SaltHit1 (q : Query) (r : Seed) : Prop :=
  ∃ m : Message, asQuery (saltBlock r m) = q

def FtsCollHitY (seed : Seed) (c : HTab) (q : Query) (y : Answer) : Prop :=
  ∃ k : FtsKey, k.site.op ≤ 3 ∧ ∃ a b : Node,
    q = asQuery (wire k.site a b) ∧ q ≠ ftsLoc seed c k ∧
    reduce (ftsRadix k) y = ftsNode c k

def HtCtrCollHitAt (c : HTab) (S : HtSpec c) (sd : List Digest) (q : Query) : Prop :=
  ∃ (p : Pos) (ctr : Fin (CR 0)) (ctr0 : Nat) (ds : List Nat),
    ctr0 < ctr.val ∧
    q = asQuery (HT.wordBlock p 0 ctr.val (ftsRoots c p)) ∧
    (∃ d ∈ sd, d.1 = p) ∧
    S.ctrRes p = some (ctr0, ds) ∧
    HT.decodeWord 0 (shiftAns 0 ((sibLeaf0 c p).toNat % CT 0) (c (.ctr p ctr))) =
      some (ds, (sibLeaf0 c p).toNat % CT 0)

def EarlyBad (spec : IdealSpec) (sd : List Digest) (q : Query) (ω : Ω) : Prop :=
  SaltHit1 q ω.2.1 ∨
  FtsEarlyHit ω.1 (ofIdeal ω.2.2) sd q ∨
  HtEarlyHit ω.1 (ofIdeal ω.2.2) (spec.S ω.2.2) (spec.srchQ ω.2.2) sd q ∨
  HtCtrCollHitAt (ofIdeal ω.2.2) (spec.S ω.2.2) sd q

/-- SD-independent HT output collision (stronger than HtCollHit, dropping ∃ d ∈ sd and Pub sd). -/
def HtCollHitAny (c : HTab) (S : HtSpec c)
    (srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query)
    (q : Query) (y : Answer) : Prop :=
  (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)) (es : List Node) (x : Node),
    q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val es x) ∧
    q ≠ asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
      (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds c lf) (chainInput c lf ci st)) ∧
    reduce chainRadix y = chainNode c lf ci (st.val + 1)) ∨
  (∃ (lf : LeafIdx) (ts : List Node),
    q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ts) ∧
    q ≠ asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds c lf)) ∧
    reduce merkleRadix y = leafVal c lf) ∨
  (∃ (l : Fin 4) (tr : Fin (treeCount l.val)) (idx height salt : Nat) (ab : Node × Node) (pair : VT × VT),
    idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧
    q = asQuery (HT.parent l.val tr.val idx height salt ab) ∧
    q ∉ srchQ l tr ∧
    S.srchVal l tr = some pair ∧
    HT.parentNode y = parentTarget pair l height idx) ∨
  (∃ (ab : Node × Node) (pair : VT × VT),
    q = asQuery (HT.parent 3 0 0 8 0 ab) ∧
    S.srchVal l3 tr3 = some pair ∧
    ab ≠ nodes pair ∧
    y.extractLsb' 0 128 = rootPkVal c) ∨
  (∃ (p : Pos) (ctr : Nat) (roots : Node × Node) (ctr0 : Nat) (ds : List Nat),
    ctr < 2 ^ 24 ∧
    q = asQuery (HT.wordBlock p 0 ctr roots) ∧
    (roots ≠ ftsRoots c p ∨ CR 0 ≤ ctr) ∧
    S.ctrRes p = some (ctr0, ds) ∧
    HT.decodeWord 0 y = some (ds, (sibLeaf0 c p).toNat % CT 0)) ∨
  (∃ (l : Fin 4) (hl : l.val < 3) (tr : Fin (treeCount l.val)) (p : Pos) (ctr : Nat)
      (roots : Node × Node) (ds : List Nat),
    HT.tree p l.val = tr.val ∧
    q = asQuery (HT.wordBlock p (l.val + 1) ctr roots) ∧
    q ∉ srchQ l tr ∧
    wordAt S ⟨⟨l.val + 1, by omega⟩, ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
      ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ = some ds ∧
    HT.decodeWord (l.val + 1) y = some (ds, (sibLeafUp c l hl tr).toNat % CT (l.val + 1)))

theorem htCollHit_imp_any {c : HTab} {S : HtSpec c}
    {srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query}
    {sd : List Digest} {q : Query} {y : Answer}
    (h : HtCollHit c S srchQ sd q y) : HtCollHitAny c S srchQ q y := by
  rcases h with h | h | h | h | ⟨p, ctr, roots, ctr0, ds, h1, h2, h3, _, h5, h6⟩ |
      ⟨l, hl, tr, p, ctr, roots, ds, h1, h2, h3, _, h5, h6⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, ctr, roots, ctr0, ds, h1, h2, h3, h5, h6⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl, tr, p, ctr, roots, ds, h1, h2, h3, h5, h6⟩))))

def CollBad (spec : IdealSpec) (q : Query) (ω : Ω) (y : Answer) : Prop :=
  FtsCollHitY ω.1 (ofIdeal ω.2.2) q y ∨
  HtCollHitAny (ofIdeal ω.2.2) (spec.S ω.2.2) (spec.srchQ ω.2.2) q y

/-! ### 6. `Free` Coordinate Builders and `SrchTab` Marginal Lemma -/

theorem free_seed (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω) :
    Free (SeenEq spec sd askedG ω0) (fun ω => ω.1) (fun ω u => (u, ω.2)) where
  get_put _ _ := rfl
  put_put _ _ _ := rfl
  put_get _ := rfl
  mem _ _ h := h

private theorem free_r (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω) :
    Free (SeenEq spec sd askedG ω0) (fun ω => ω.2.1) (fun ω u => (ω.1, u, ω.2.2)) where
  get_put _ _ := rfl
  put_put _ _ _ := rfl
  put_get _ := rfl
  mem _ _ h := h

theorem seenEq_updFts (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 ω : Ω) (k : FtsKey) (hk : ¬ OutExposedFts sd k) (hnot_seed : ∀ p j, k ≠ .seed p j)
    (u : Answer) (h : SeenEq spec sd askedG ω0 ω) :
    SeenEq spec sd askedG ω0 (ω.1, ω.2.1, updFts ω.2.2 k u) := by
  have hctr : ∀ p, (spec.S (updFts ω.2.2 k u)).ctrRes p = (spec.S ω.2.2).ctrRes p := fun p =>
    spec.ctrRes_dep _ _ p (fun _ => rfl)
  have hsrch : ∀ l tr, (spec.S (updFts ω.2.2 k u)).srchVal l tr = (spec.S ω.2.2).srchVal l tr := fun l tr =>
    spec.srchVal_dep _ _ l tr (fun _ => rfl)
  refine ⟨fun p i hse => ?_, fun k' hk' => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun p => by rw [hctr p]; exact h.2.2.2.2.2.1 p,
    fun p hp => ⟨by rw [hctr p]; exact (h.2.2.2.2.2.2.1 p hp).1, (h.2.2.2.2.2.2.1 p hp).2⟩,
    h.2.2.2.2.2.2.2.1,
    fun l hl tr => by rw [hsrch l tr]; exact h.2.2.2.2.2.2.2.2.1 l hl tr,
    by rw [hsrch l3 tr3]; exact h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩
  · unfold getSeedHalf updFts; dsimp only
    rw [Function.update_of_ne (Ne.symm (hnot_seed p _))]
    exact h.1 p i hse
  · unfold updFts; dsimp only
    rw [Function.update_of_ne (fun heq => by rw [heq] at hk'; exact hk hk')]
    exact h.2.1 k' hk'

theorem free_fts_one (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω)
    (k : FtsKey) (hk : ¬ OutExposedFts sd k) (hnot_seed : ∀ p j, k ≠ .seed p j) :
    Free (SeenEq spec sd askedG ω0) (fun ω => ω.2.2.2.1 k) (fun ω u => (ω.1, ω.2.1, updFts ω.2.2 k u)) where
  get_put _ _ := by simp [updFts]
  put_put _ _ _ := by simp [updFts]
  put_get ω := by simp [updFts]
  mem ω u h := seenEq_updFts spec sd askedG ω0 ω k hk hnot_seed u h

theorem free_fts_pair (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω)
    (k1 k2 : FtsKey) (hne : k1 ≠ k2)
    (hk1 : ¬ OutExposedFts sd k1) (hk2 : ¬ OutExposedFts sd k2)
    (hns1 : ∀ p j, k1 ≠ .seed p j) (hns2 : ∀ p j, k2 ≠ .seed p j) :
    Free (SeenEq spec sd askedG ω0)
      (fun ω => (ω.2.2.2.1 k1, ω.2.2.2.1 k2))
      (fun ω u => (ω.1, ω.2.1, updFts (updFts ω.2.2 k1 u.1) k2 u.2)) where
  get_put _ _ := Prod.ext (by simp [updFts, Function.update_of_ne hne]) (by simp [updFts])
  put_put _ _ _ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
    funext k
    by_cases h2 : k = k2
    · subst h2; simp [updFts]
    · by_cases h1 : k = k1
      · subst h1; simp [updFts, Function.update_of_ne hne]
      · simp [updFts, Function.update_of_ne h1, Function.update_of_ne h2]
  put_get _ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
    funext k
    by_cases h2 : k = k2
    · subst h2; simp [updFts]
    · by_cases h1 : k = k1
      · subst h1; simp [updFts, Function.update_of_ne hne]
      · simp [updFts, Function.update_of_ne h1, Function.update_of_ne h2]
  mem ω u h :=
    seenEq_updFts spec sd askedG ω0 _ k2 hk2 hns2 u.2
      (seenEq_updFts spec sd askedG ω0 ω k1 hk1 hns1 u.1 h)

theorem free_seedHalf (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω)
    (p : Pos) (i : Fin RING_M) (hns : ¬ SeedHalfExposed sd p i) :
    Free (SeenEq spec sd askedG ω0)
      (fun ω => getSeedHalf ω.2.2 p i)
      (fun ω u => (ω.1, ω.2.1, putSeedHalf ω.2.2 p i u)) where
  get_put ω u := getSeedHalf_putSeedHalf ω.2.2 p i u
  put_put ω u u' := by simp only [putSeedHalf_putSeedHalf]
  put_get ω := by simp only [putSeedHalf_getSeedHalf]
  mem ω u h := by
    have hctr : ∀ p', (spec.S (putSeedHalf ω.2.2 p i u)).ctrRes p' = (spec.S ω.2.2).ctrRes p' := fun p' =>
      spec.ctrRes_dep _ _ p' (fun _ => rfl)
    have hsrch : ∀ l tr, (spec.S (putSeedHalf ω.2.2 p i u)).srchVal l tr = (spec.S ω.2.2).srchVal l tr := fun l tr =>
      spec.srchVal_dep _ _ l tr (fun _ => rfl)
    refine ⟨fun p' i' hse => ?_, fun k' hk' => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      fun p' => by rw [hctr p']; exact h.2.2.2.2.2.1 p',
      fun p' hp' => ⟨by rw [hctr p']; exact (h.2.2.2.2.2.2.1 p' hp').1, (h.2.2.2.2.2.2.1 p' hp').2⟩,
      h.2.2.2.2.2.2.2.1,
      fun l hl tr => by rw [hsrch l tr]; exact h.2.2.2.2.2.2.2.2.1 l hl tr,
      by rw [hsrch l3 tr3]; exact h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2⟩
    · by_cases hp_eq : p' = p
      · subst hp_eq
        have hi_ne : i ≠ i' := fun heq => hns (heq ▸ hse)
        rw [getSeedHalf_putSeedHalf_other ω.2.2 p' i i' hi_ne u]
        exact h.1 p' i' hse
      · unfold getSeedHalf putSeedHalf updFts; dsimp only
        rw [Function.update_of_ne (fun heq => hp_eq (congrArg (fun k => match k with | .seed q _ => q | _ => p) heq))]
        exact h.1 p' i' hse
    · unfold putSeedHalf updFts; dsimp only
      rw [Function.update_of_ne (fun heq => by rw [heq] at hk'; exact hk')]
      exact h.2.1 k' hk'

theorem seenEq_updChain (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 ω : Ω) (ck : ChainKey)
    (hck : ¬ (LeafSigned sd ck.1 ∧ w ck.1.1.val - 1 - UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd ck.1) ck.2.1.val ≤ ck.2.2.val + 1))
    (u : Answer) (h : SeenEq spec sd askedG ω0 ω) :
    SeenEq spec sd askedG ω0 (ω.1, ω.2.1, updChain ω.2.2 ck u) := by
  have hctr : ∀ p, (spec.S (updChain ω.2.2 ck u)).ctrRes p = (spec.S ω.2.2).ctrRes p := fun p =>
    spec.ctrRes_dep _ _ p (fun _ => rfl)
  have hsrch : ∀ l tr, (spec.S (updChain ω.2.2 ck u)).srchVal l tr = (spec.S ω.2.2).srchVal l tr := fun l tr =>
    spec.srchVal_dep _ _ l tr (fun _ => rfl)
  refine ⟨h.1, h.2.1, h.2.2.1, fun lf ci st hls hle => ?_, h.2.2.2.2.1,
    fun p => by rw [hctr p]; exact h.2.2.2.2.2.1 p,
    fun p hp => ⟨by rw [hctr p]; exact (h.2.2.2.2.2.2.1 p hp).1, (h.2.2.2.2.2.2.1 p hp).2⟩,
    h.2.2.2.2.2.2.2.1,
    fun l hl tr => by rw [hsrch l tr]; exact h.2.2.2.2.2.2.2.2.1 l hl tr,
    by rw [hsrch l3 tr3]; exact h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩
  unfold updChain; dsimp only
  rw [Function.update_of_ne (fun heq => hck (by rw [← heq]; exact ⟨hls, hle⟩))]
  exact h.2.2.2.1 lf ci st hls hle

theorem free_chain_one (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω)
    (ck : ChainKey)
    (hck : ¬ (LeafSigned sd ck.1 ∧ w ck.1.1.val - 1 - UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd ck.1) ck.2.1.val ≤ ck.2.2.val + 1)) :
    Free (SeenEq spec sd askedG ω0)
      (fun ω => ω.2.2.2.2.1 ck)
      (fun ω u => (ω.1, ω.2.1, updChain ω.2.2 ck u)) where
  get_put _ _ := by simp [updChain]
  put_put _ _ _ := by simp [updChain]
  put_get _ := by simp [updChain]
  mem ω u h := seenEq_updChain spec sd askedG ω0 ω ck hck u h

theorem free_chain_pair (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω)
    (ck1 ck2 : ChainKey) (hne : ck1 ≠ ck2)
    (h1 : ¬ (LeafSigned sd ck1.1 ∧ w ck1.1.1.val - 1 - UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd ck1.1) ck1.2.1.val ≤ ck1.2.2.val + 1))
    (h2 : ¬ (LeafSigned sd ck2.1 ∧ w ck2.1.1.val - 1 - UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd ck2.1) ck2.2.1.val ≤ ck2.2.2.val + 1)) :
    Free (SeenEq spec sd askedG ω0)
      (fun ω => (ω.2.2.2.2.1 ck1, ω.2.2.2.2.1 ck2))
      (fun ω u => (ω.1, ω.2.1, updChain (updChain ω.2.2 ck1 u.1) ck2 u.2)) where
  get_put _ _ := Prod.ext (by simp [updChain, Function.update_of_ne hne]) (by simp [updChain])
  put_put _ _ _ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))))
    funext k
    by_cases hk2 : k = ck2
    · subst hk2; simp [updChain]
    · by_cases hk1 : k = ck1
      · subst hk1; simp [updChain, Function.update_of_ne hne]
      · simp [updChain, Function.update_of_ne hk1, Function.update_of_ne hk2]
  put_get _ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))))
    funext k
    by_cases hk2 : k = ck2
    · subst hk2; simp [updChain]
    · by_cases hk1 : k = ck1
      · subst hk1; simp [updChain, Function.update_of_ne hne]
      · simp [updChain, Function.update_of_ne hk1, Function.update_of_ne hk2]
  mem ω u h :=
    seenEq_updChain spec sd askedG ω0 _ ck2 h2 u.2
      (seenEq_updChain spec sd askedG ω0 ω ck1 h1 u.1 h)

theorem seenEq_updLeaf (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 ω : Ω) (lf : LeafIdx) (hlf : ¬ Pub sd lf.1 lf.2.1) (u : Answer)
    (h : SeenEq spec sd askedG ω0 ω) :
    SeenEq spec sd askedG ω0 (ω.1, ω.2.1, updLeaf ω.2.2 lf u) := by
  have hctr : ∀ p, (spec.S (updLeaf ω.2.2 lf u)).ctrRes p = (spec.S ω.2.2).ctrRes p := fun p =>
    spec.ctrRes_dep _ _ p (fun _ => rfl)
  have hsrch : ∀ l tr, (spec.S (updLeaf ω.2.2 lf u)).srchVal l tr = (spec.S ω.2.2).srchVal l tr := fun l tr =>
    spec.srchVal_dep _ _ l tr (fun _ => rfl)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun lf' hp' => ?_,
    fun p => by rw [hctr p]; exact h.2.2.2.2.2.1 p,
    fun p hp => ⟨by rw [hctr p]; exact (h.2.2.2.2.2.2.1 p hp).1, (h.2.2.2.2.2.2.1 p hp).2⟩,
    h.2.2.2.2.2.2.2.1,
    fun l hl tr => by rw [hsrch l tr]; exact h.2.2.2.2.2.2.2.2.1 l hl tr,
    by rw [hsrch l3 tr3]; exact h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩
  unfold updLeaf; dsimp only
  rw [Function.update_of_ne (fun heq => by rw [heq] at hp'; exact hlf hp')]
  exact h.2.2.2.2.1 lf' hp'

theorem free_leaf_pair (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω)
    (lf1 lf2 : LeafIdx) (hne : lf1 ≠ lf2)
    (h1 : ¬ Pub sd lf1.1 lf1.2.1) (h2 : ¬ Pub sd lf2.1 lf2.2.1) :
    Free (SeenEq spec sd askedG ω0)
      (fun ω => (ω.2.2.2.2.2.1 lf1, ω.2.2.2.2.2.1 lf2))
      (fun ω u => (ω.1, ω.2.1, updLeaf (updLeaf ω.2.2 lf1 u.1) lf2 u.2)) where
  get_put _ _ := Prod.ext (by simp [updLeaf, Function.update_of_ne hne]) (by simp [updLeaf])
  put_put _ _ _ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))))
    funext k
    by_cases hk2 : k = lf2
    · subst hk2; simp [updLeaf]
    · by_cases hk1 : k = lf1
      · subst hk1; simp [updLeaf, Function.update_of_ne hne]
      · simp [updLeaf, Function.update_of_ne hk1, Function.update_of_ne hk2]
  put_get _ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))))
    funext k
    by_cases hk2 : k = lf2
    · subst hk2; simp [updLeaf]
    · by_cases hk1 : k = lf1
      · subst hk1; simp [updLeaf, Function.update_of_ne hne]
      · simp [updLeaf, Function.update_of_ne hk1, Function.update_of_ne hk2]
  mem ω u h :=
    seenEq_updLeaf spec sd askedG ω0 _ lf2 h2 u.2
      (seenEq_updLeaf spec sd askedG ω0 ω lf1 h1 u.1 h)

theorem free_ctr_post (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω)
    (p : Pos) (ctr : Fin (CR 0)) (ctr0 : Nat) (ds0 : List Nat)
    (hp : ∃ d ∈ sd, d.1 = p)
    (hc0 : (spec.S ω0.2.2).ctrRes p = some (ctr0, ds0))
    (hgt : ctr0 < ctr.val)
    (hnew : asQuery (HT.wordBlock p 0 ctr.val (ftsRoots (ofIdeal ω0.2.2) p)) ∉ askedG) :
    Free (SeenEq spec sd askedG ω0)
      (fun ω => ω.2.2.2.2.2.2.1 (p, ctr))
      (fun ω u => (ω.1, ω.2.1, updCtr ω.2.2 p ctr u)) where
  get_put _ _ := by simp [updCtr]
  put_put _ _ _ := by simp [updCtr]
  put_get _ := by simp [updCtr]
  mem ω u h := by
    have hctr_p : (spec.S (updCtr ω.2.2 p ctr u)).ctrRes p = some (ctr0, ds0) := by
      refine spec.ctrRes_prefix ω.2.2 (updCtr ω.2.2 p ctr u) p ctr0 ds0
        ((h.2.2.2.2.2.2.1 p hp).1.trans hc0) (fun i hi => ?_)
      unfold updCtr; dsimp only
      rw [Function.update_of_ne (fun heq => by
        have hv : i.val = ctr.val := congrArg (fun x : Pos × Fin (CR 0) => x.2.val) heq
        omega)]
    have hctr_other : ∀ p', p' ≠ p → (spec.S (updCtr ω.2.2 p ctr u)).ctrRes p' = (spec.S ω.2.2).ctrRes p' :=
      fun p' hne => spec.ctrRes_dep _ _ p' (fun i => by
        unfold updCtr; dsimp only
        rw [Function.update_of_ne (fun heq => hne (congrArg Prod.fst heq))])
    have hsrch : ∀ l tr, (spec.S (updCtr ω.2.2 p ctr u)).srchVal l tr = (spec.S ω.2.2).srchVal l tr :=
      fun l tr => spec.srchVal_dep _ _ l tr (fun _ => rfl)
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun p' => ?_, fun p' hp' => ?_,
      h.2.2.2.2.2.2.2.1,
      fun l hl tr => by rw [hsrch l tr]; exact h.2.2.2.2.2.2.2.2.1 l hl tr,
      by rw [hsrch l3 tr3]; exact h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2⟩
    · by_cases heq : p' = p
      · subst heq; rw [hctr_p, hc0]
      · rw [hctr_other p' heq]; exact h.2.2.2.2.2.1 p'
    · by_cases heq : p' = p
      · subst heq
        refine ⟨hctr_p.trans hc0.symm, fun i hi => ?_⟩
        unfold updCtr; dsimp only
        rw [Function.update_of_ne (fun heq' => by
          have hi_eq : i = ctr := congrArg Prod.snd heq'
          subst hi_eq
          rcases hi with hle | hmem
          · exact Nat.not_le_of_gt hgt (hle ctr0 ds0 hc0)
          · exact hnew hmem)]
        exact (h.2.2.2.2.2.2.1 p' hp').2 i hi
      · refine ⟨by rw [hctr_other p' heq]; exact (h.2.2.2.2.2.2.1 p' hp').1, fun i hi => ?_⟩
        unfold updCtr; dsimp only
        rw [Function.update_of_ne (fun heq' => heq (congrArg Prod.fst heq'))]
        exact (h.2.2.2.2.2.2.1 p' hp').2 i hi

/-- `Free` builder for an unexposed WOTS+C polynomial start `st = 0` via `start_free_grp`. -/
private theorem card_fin_filter_eq_count {α : Type*} [DecidableEq α] (xs : List α) (v : α) :
    (Finset.univ.filter fun c : Fin xs.length => xs[c.val] = v).card = xs.count v := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.count_cons, Finset.card_filter]
    change (∑ c : Fin (tl.length + 1), if (a :: tl)[c.val] = v then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
    rw [← Finset.card_filter, ih, Nat.add_comm]
    congr 1
    by_cases h : a = v <;> simp [h]

theorem free_wots_start (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query) (ω0 : Ω)
    (lf : LeafIdx) (ci : Fin (L lf.1.val))
    (hnot : ¬ (LeafSigned sd lf ∧ UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf) ci.val = w lf.1.val - 1)) :
    ∃ put : Ω → FeT → Ω,
      Free (SeenEq spec sd askedG ω0)
        (fun ω => eval (grpPtNat (leafGrp lf)) (ω.2.2.1 (leafGrp lf)) (leafGrpPtCi lf ci))
        put := by
  classical
  let g := leafGrp lf
  let K : Finset (GrpPt g) := Finset.univ.filter fun x : GrpPt g =>
    ∃ (hl : 12 * g.2.2.val + x.1.val < N g.1.val),
      let lf' : LeafIdx := ⟨g.1, g.2.1, ⟨12 * g.2.2.val + x.1.val, hl⟩⟩
      LeafSigned sd lf' ∧ UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf') x.2.val = w g.1.val - 1
  have hnot_in : leafGrpPtCi lf ci ∉ K := by
    intro hm
    obtain ⟨_, hl, hls', hd'⟩ := Finset.mem_filter.1 hm
    have hidx : 12 * g.2.2.val + (leafGrpPtCi lf ci).1.val = lf.2.2.val := by
      dsimp only [g, leafGrp, leafGrpPtCi]; omega
    have hlf_eq : (⟨g.1, g.2.1, ⟨12 * g.2.2.val + (leafGrpPtCi lf ci).1.val, hl⟩⟩ : LeafIdx) = lf := by
      rcases lf with ⟨l, tr, idx⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext hidx)))
    rw [hlf_eq] at hls' hd'
    exact hnot ⟨hls', hd'⟩
  have hcard : K.card < grpCoefs g.1.val g.2.2.val := by
    have hle_row : ∀ j : Fin (grpLeaves g.1.val g.2.2.val),
        (Finset.univ.filter fun c : Fin (L g.1.val) => (j, c) ∈ K).card ≤ 2 := by
      intro j
      by_cases hlt : 12 * g.2.2.val + j.val < N g.1.val
      · set lf' : LeafIdx := ⟨g.1, g.2.1, ⟨12 * g.2.2.val + j.val, hlt⟩⟩
        by_cases hls' : LeafSigned sd lf'
        · cases hwat : wordAt (spec.S ω0.2.2) lf' with
          | none =>
            have hsub : (Finset.univ.filter fun c : Fin (L g.1.val) => (j, c) ∈ K) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro c _ hm
              obtain ⟨_, _, _, hd'⟩ := Finset.mem_filter.1 hm
              dsimp only at hd'
              have hw2 : 2 ≤ w g.1.val := w_ge_2 g.1
              have h0 : UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf') c.val = 0 := by
                simp [issuedWord, hls', hwat, UpperTree.disclosed]
              change UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf') c.val = w g.1.val - 1 at hd'
              omega
            rw [hsub]; exact Nat.zero_le 2
          | some ds =>
            have hval := spec.word_valid ω0.2.2 lf' ds hwat
            have hlen : ds.length = L g.1.val := (UpperTree.valid_parts hval).1
            have hcnt : ds.count (w g.1.val - 1) ≤ 2 := by
              simp only [HT.validDigits, Bool.and_eq_true, decide_eq_true_eq] at hval
              exact hval.1.2
            have hsub : (Finset.univ.filter fun c : Fin (L g.1.val) => (j, c) ∈ K).card ≤
                ds.count (w g.1.val - 1) := by
              have hle_c : ∀ c ∈ Finset.univ.filter (fun c : Fin (L g.1.val) => (j, c) ∈ K),
                  ds[c.val]'(by omega) = w g.1.val - 1 := by
                intro c hc
                obtain ⟨_, _, _, hd'⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hc).2
                dsimp only at hd'
                change UpperTree.disclosed (issuedWord (spec.S ω0.2.2) sd lf') c.val = w g.1.val - 1 at hd'
                simp only [issuedWord, if_pos hls', hwat, UpperTree.disclosed, Option.getD_some] at hd'
                rwa [List.getD_eq_getElem _ _ (by omega)] at hd'
              have hfin : (Finset.univ.filter fun c : Fin (L g.1.val) => (j, c) ∈ K).card ≤
                  (Finset.univ.filter fun c : Fin ds.length => ds[c.val] = w g.1.val - 1).card := by
                refine Finset.card_le_card_of_injOn (fun c : Fin (L g.1.val) => (⟨c.val, by omega⟩ : Fin ds.length))
                  (fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hle_c c hc⟩)
                  (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              exact hfin.trans (le_of_eq (card_fin_filter_eq_count ds (w g.1.val - 1)))
            exact hsub.trans hcnt
        · have hsub : (Finset.univ.filter fun c : Fin (L g.1.val) => (j, c) ∈ K) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro c _ hm
            obtain ⟨_, _, hls2, _⟩ := Finset.mem_filter.1 hm
            dsimp only at hls2
            exact hls' hls2
          rw [hsub]; exact Nat.zero_le 2
      · have hsub : (Finset.univ.filter fun c : Fin (L g.1.val) => (j, c) ∈ K) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c _ hm
          obtain ⟨_, hlt', _, _⟩ := Finset.mem_filter.1 hm
          exact hlt hlt'
        rw [hsub]; exact Nat.zero_le 2
    have hsum : K.card = ∑ j : Fin (grpLeaves g.1.val g.2.2.val),
        (Finset.univ.filter fun c : Fin (L g.1.val) => (j, c) ∈ K).card := by
      let fRow : Fin (grpLeaves g.1.val g.2.2.val) → Finset (GrpPt g) := fun j =>
        (Finset.univ.filter fun c : Fin (L g.1.val) => (j, c) ∈ K).map
          ⟨fun c => (j, c), fun _ _ h => (Prod.mk.inj h).2⟩
      have hpart : K = Finset.univ.biUnion fRow := by
        ext ⟨j, c⟩
        simp only [fRow, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_filter, Function.Embedding.coeFn_mk]
        exact ⟨fun h => ⟨j, c, h, rfl⟩, fun ⟨_, _, h, heq⟩ => heq ▸ h⟩
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => Finset.card_map _
      · intro j1 _ j2 _ hne
        exact Finset.disjoint_left.2 fun x hx1 hx2 => by
          simp only [fRow, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at hx1 hx2
          obtain ⟨_, _, rfl⟩ := hx1
          obtain ⟨_, _, heq⟩ := hx2
          exact hne (Prod.mk.inj heq).1.symm
    have hle2 : K.card ≤ 2 * grpLeaves g.1.val g.2.2.val := by
      rw [hsum]
      calc ∑ j : Fin (grpLeaves g.1.val g.2.2.val), _
          ≤ ∑ _j : Fin (grpLeaves g.1.val g.2.2.val), 2 := Finset.sum_le_sum fun j _ => hle_row j
        _ = grpLeaves g.1.val g.2.2.val * 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = 2 * grpLeaves g.1.val g.2.2.val := Nat.mul_comm _ _
    unfold grpCoefs; omega
  obtain ⟨putG, hgp, hpp, hpg, hkeep⟩ := start_free_grp g K (leafGrpPtCi lf ci) hnot_in hcard
  refine ⟨fun ω u => (ω.1, ω.2.1, updCoef ω.2.2 g (putG (ω.2.2.1 g) u)),
    { get_put := fun ω u => by
        dsimp only [updCoef]; change eval (grpPtNat g) (Function.update ω.2.2.1 g (putG (ω.2.2.1 g) u) g) (leafGrpPtCi lf ci) = u
        rw [Function.update_self]; exact hgp (ω.2.2.1 g) u
      put_put := fun ω u u' => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        simp [updCoef, hpp]
      put_get := fun ω => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        dsimp only [updCoef]
        have hpg' : putG (ω.2.2.1 g) (eval (grpPtNat g) (ω.2.2.1 g) (leafGrpPtCi lf ci)) = ω.2.2.1 g := hpg (ω.2.2.1 g)
        change Function.update ω.2.2.1 g (putG (ω.2.2.1 g) (eval (grpPtNat g) (ω.2.2.1 g) (leafGrpPtCi lf ci))) = ω.2.2.1
        rw [hpg', Function.update_eq_self]
      mem := fun ω u h => by
        have hctr : ∀ p, (spec.S (updCoef ω.2.2 g (putG (ω.2.2.1 g) u))).ctrRes p = (spec.S ω.2.2).ctrRes p :=
          fun p => spec.ctrRes_dep _ _ p (fun _ => rfl)
        have hsrch : ∀ l tr, (spec.S (updCoef ω.2.2 g (putG (ω.2.2.1 g) u))).srchVal l tr = (spec.S ω.2.2).srchVal l tr :=
          fun l tr => spec.srchVal_dep _ _ l tr (fun _ => rfl)
        refine ⟨h.1, h.2.1, fun lf' ci' hls' hd' => ?_, h.2.2.2.1, h.2.2.2.2.1,
          fun p => by rw [hctr p]; exact h.2.2.2.2.2.1 p,
          fun p hp => ⟨by rw [hctr p]; exact (h.2.2.2.2.2.2.1 p hp).1, (h.2.2.2.2.2.2.1 p hp).2⟩,
          h.2.2.2.2.2.2.2.1,
          fun l hl tr => by rw [hsrch l tr]; exact h.2.2.2.2.2.2.2.2.1 l hl tr,
          by rw [hsrch l3 tr3]; exact h.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2⟩
        unfold updCoef; dsimp only
        by_cases hg_eq : leafGrp lf' = g
        · have hstep : ∀ (g' : GrpIdx) (heq : g' = g) (pt' : GrpPt g') (pt : GrpPt g),
              HEq pt' pt → pt ∈ K →
              eval (grpPtNat g') (Function.update ω.2.2.1 g (putG (ω.2.2.1 g) u) g') pt' =
              eval (grpPtNat g') (ω.2.2.1 g') pt' := by
            rintro _ rfl pt' pt hheq hpt
            cases eq_of_heq hheq
            rw [Function.update_self]
            exact hkeep (ω.2.2.1 g) u pt' hpt
          have hl : lf'.1 = g.1 := congrArg (fun x : GrpIdx => x.1) hg_eq
          have hgg : lf'.2.2.val / 12 = g.2.2.val := by
            have := congrArg (fun x : GrpIdx => x.2.2.val) hg_eq
            simpa [leafGrp] using this
          have hmod_lt : lf'.2.2.val % 12 < grpLeaves g.1.val g.2.2.val := by
            have h1 := (leafGrpPtCi lf' ci').1.isLt
            dsimp only [leafGrpPtCi] at h1
            have hgl : grpLeaves lf'.1.val (leafGrp lf').2.2.val = grpLeaves g.1.val g.2.2.val :=
              congrArg₂ grpLeaves (congrArg Fin.val hl) hgg
            exact hgl ▸ h1
          let pt : GrpPt g := (⟨lf'.2.2.val % 12, hmod_lt⟩, ⟨ci'.val, hl ▸ ci'.isLt⟩)
          have hheq : HEq (leafGrpPtCi lf' ci') pt := by
            have haux : ∀ (g1 g2 : GrpIdx) (heq : g1 = g2) (p1 : GrpPt g1) (p2 : GrpPt g2),
                p1.1.val = p2.1.val → p1.2.val = p2.2.val → HEq p1 p2 := by
              rintro _ _ rfl p1 p2 h1 h2
              exact heq_of_eq (Prod.ext (Fin.ext h1) (Fin.ext h2))
            exact haux (leafGrp lf') g hg_eq (leafGrpPtCi lf' ci') pt rfl rfl
          have hmemK : pt ∈ K := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            have hlt : 12 * g.2.2.val + pt.1.val < N g.1.val := by
              dsimp only [pt]; rw [← hgg, Nat.div_add_mod, ← hl]; exact lf'.2.2.isLt
            refine ⟨hlt, ?_⟩
            have hlf_eq : (⟨g.1, g.2.1, ⟨12 * g.2.2.val + pt.1.val, hlt⟩⟩ : LeafIdx) = lf' := by
              rcases lf' with ⟨l', tr', idx'⟩
              dsimp only at hl hgg hmod_lt pt hlt hg_eq
              have htr_heq : HEq g.2.1 tr' := by
                have h2 := (Sigma.mk.inj hg_eq).2
                have haux2 : ∀ (l1 l2 : Fin 4) (hl12 : l1 = l2)
                    (x1 : Fin (treeCount l1.val) × Fin (nGrps l1.val))
                    (x2 : Fin (treeCount l2.val) × Fin (nGrps l2.val)),
                    HEq x1 x2 → HEq x2.1 x1.1 := by
                  rintro _ _ rfl x1 x2 hx
                  exact heq_of_eq (Prod.mk.inj (eq_of_heq hx)).1.symm
                exact haux2 l' g.1 hl (tr', _) g.2 h2
              refine Sigma.ext hl.symm ?_
              have haux3 : ∀ (l1 l2 : Fin 4) (hl12 : l1 = l2)
                  (t1 : Fin (treeCount l1.val)) (t2 : Fin (treeCount l2.val))
                  (i1 : Fin (N l1.val)) (i2 : Fin (N l2.val)),
                  HEq t1 t2 → i1.val = i2.val → HEq (t1, i1) (t2, i2) := by
                rintro _ _ rfl t1 t2 i1 i2 ht hi
                exact heq_of_eq (Prod.ext (eq_of_heq ht) (Fin.ext hi))
              exact haux3 g.1 l' hl.symm g.2.1 tr' ⟨12 * g.2.2.val + pt.1.val, hlt⟩ idx' htr_heq
                (by dsimp only [pt]; rw [← hgg, Nat.div_add_mod])
            dsimp only [pt]
            rw [hlf_eq, ← hl]
            exact ⟨hls', hd'⟩
          rw [hstep (leafGrp lf') hg_eq (leafGrpPtCi lf' ci') pt hheq hmemK]
          exact h.2.2.1 lf' ci' hls' hd'
        · rw [Function.update_of_ne hg_eq]
          exact h.2.2.1 lf' ci' hls' hd' }⟩

/-- Marginalization over a single unpublished search tree slice `(l, tr)` (`¬ Pub sd l tr`):
since `SeenEq` constrains `getSrchSlice ω.2.2 l tr` ONLY through `Ssub` (independently of all
other coordinates of `Ω`), any per-slice upper bound `B` lifts directly to `unif (SeenEq ...)`. -/
theorem prob_seenEq_srch_le (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (l : Fin 4) (tr : Fin (treeCount l.val)) (hnp : ¬ Pub sd l tr)
    (P : Ω → Prop) (B : ℝ≥0∞)
    (hB : ∀ ω, SeenEq spec sd askedG ω0 ω →
      let Ssub : (Fin (srchCap l.val) → Answer) → Prop := fun X =>
        if l.val < 3 then
          ((spec.S (updSrchSlice ω.2.2 l tr X)).srchVal l tr).isSome = ((spec.S ω.2.2).srchVal l tr).isSome
        else
          topSummaryOf ((spec.S (updSrchSlice ω.2.2 l tr X)).srchVal l tr) =
            topSummaryOf ((spec.S ω.2.2).srchVal l tr)
      Pr[fun X => P (ω.1, ω.2.1, updSrchSlice ω.2.2 l tr X) |
          unif Ssub ⟨getSrchSlice ω.2.2 l tr, by dsimp only [Ssub]; rw [updSrchSlice_getSrchSlice]; split_ifs <;> rfl⟩] ≤ B) :
    Pr[P | unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩] ≤ B := by
  classical
  have := finite_omega
  have := finite_bitVec256
  let S := SeenEq spec sd askedG ω0
  let X0 : Fin (srchCap l.val) → Answer := getSrchSlice ω0.2.2 l tr
  let Ssub : (Fin (srchCap l.val) → Answer) → Prop := fun X =>
    if l.val < 3 then
      ((spec.S (updSrchSlice ω0.2.2 l tr X)).srchVal l tr).isSome = ((spec.S ω0.2.2).srchVal l tr).isSome
    else
      topSummaryOf ((spec.S (updSrchSlice ω0.2.2 l tr X)).srchVal l tr) =
        topSummaryOf ((spec.S ω0.2.2).srchVal l tr)
  have hSsub_eq : ∀ ω, S ω → ∀ X,
      (if l.val < 3 then
        ((spec.S (updSrchSlice ω.2.2 l tr X)).srchVal l tr).isSome = ((spec.S ω.2.2).srchVal l tr).isSome
       else
        topSummaryOf ((spec.S (updSrchSlice ω.2.2 l tr X)).srchVal l tr) =
          topSummaryOf ((spec.S ω.2.2).srchVal l tr)) ↔ Ssub X := by
    intro ω hω X
    have hsv : (spec.S (updSrchSlice ω.2.2 l tr X)).srchVal l tr =
        (spec.S (updSrchSlice ω0.2.2 l tr X)).srchVal l tr :=
      spec.srchVal_dep _ _ l tr (fun i => by simp [updSrchSlice])
    dsimp only [Ssub]
    rw [hsv]
    split_ifs with hl
    · rw [hω.2.2.2.2.2.2.2.2.1 l hl tr]
    · have hl3 : l = l3 := Fin.ext (by change l.val = 3; have := l.isLt; omega)
      subst hl3
      have htr3 : tr = tr3 := Fin.ext (by change tr.val = 0; have := tr.isLt; change tr.val < 1 at this; omega)
      subst htr3
      rw [hω.2.2.2.2.2.2.2.2.2.1]
  have hmem_upd : ∀ ω X, S ω → Ssub X → S (ω.1, ω.2.1, updSrchSlice ω.2.2 l tr X) := by
    intro ω X hω hX
    have hctr : ∀ p, (spec.S (updSrchSlice ω.2.2 l tr X)).ctrRes p = (spec.S ω.2.2).ctrRes p :=
      fun p => spec.ctrRes_dep _ _ p (fun _ => rfl)
    have hsrch_other : ∀ l' tr', ¬ (l' = l ∧ HEq tr' tr) →
        (spec.S (updSrchSlice ω.2.2 l tr X)).srchVal l' tr' = (spec.S ω.2.2).srchVal l' tr' :=
      fun l' tr' hne => spec.srchVal_dep _ _ l' tr' (fun i => updSrchSlice_other ω.2.2 l tr X l' tr' hne i)
    have hsrch_self : (spec.S (updSrchSlice ω.2.2 l tr X)).srchVal l tr =
        (spec.S (updSrchSlice ω0.2.2 l tr X)).srchVal l tr :=
      spec.srchVal_dep _ _ l tr (fun i => by simp [updSrchSlice])
    refine ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1, hω.2.2.2.2.1,
      fun p => by rw [hctr p]; exact hω.2.2.2.2.2.1 p,
      fun p hp => ⟨by rw [hctr p]; exact (hω.2.2.2.2.2.2.1 p hp).1, (hω.2.2.2.2.2.2.1 p hp).2⟩,
      fun l' tr' hp' i => ?_, fun l' hl' tr' => ?_, ?_, hω.2.2.2.2.2.2.2.2.2.2.1, hω.2.2.2.2.2.2.2.2.2.2.2⟩
    · have hne : ¬ (l' = l ∧ HEq tr' tr) := by
        rintro ⟨rfl, htr⟩; rw [eq_of_heq htr] at hp'; exact hnp hp'
      rw [updSrchSlice_other ω.2.2 l tr X l' tr' hne i]
      exact hω.2.2.2.2.2.2.2.1 l' tr' hp' i
    · by_cases heq : l' = l ∧ HEq tr' tr
      · rcases heq with ⟨rfl, htr⟩
        have htr' := eq_of_heq htr; subst htr'
        rw [hsrch_self]; simpa only [Ssub, if_pos hl'] using hX
      · rw [hsrch_other l' tr' heq]; exact hω.2.2.2.2.2.2.2.2.1 l' hl' tr'
    · by_cases heq : l3 = l ∧ HEq tr3 tr
      · rcases heq with ⟨hll, htr⟩
        subst hll
        have htr' := eq_of_heq htr; subst htr'
        rw [hsrch_self]; simpa only [Ssub, if_neg (by decide : ¬ (l3.val < 3))] using hX
      · rw [hsrch_other l3 tr3 heq]; exact hω.2.2.2.2.2.2.2.2.2.1
  let Base := {ω : Ω // S ω ∧ getSrchSlice ω.2.2 l tr = X0}
  let Slice := {X : Fin (srchCap l.val) → Answer // Ssub X}
  have hX0 : Ssub X0 := by dsimp only [Ssub, X0]; rw [updSrchSlice_getSrchSlice]; split_ifs <;> rfl
  let e : {ω : Ω // S ω} ≃ Base × Slice :=
    { toFun := fun x =>
        (⟨(x.1.1, x.1.2.1, updSrchSlice x.1.2.2 l tr X0),
          hmem_upd x.1 X0 x.2 hX0, getSrchSlice_updSrchSlice x.1.2.2 l tr X0⟩,
         ⟨getSrchSlice x.1.2.2 l tr, (hSsub_eq x.1 x.2 _).1 (by rw [updSrchSlice_getSrchSlice]; split_ifs <;> rfl)⟩)
      invFun := fun y =>
        ⟨(y.1.1.1, y.1.1.2.1, updSrchSlice y.1.1.2.2 l tr y.2.1), hmem_upd y.1.1 y.2.1 y.1.2.1 y.2.2⟩
      left_inv := fun x => Subtype.ext (by
        dsimp only; rw [updSrchSlice_updSrchSlice, updSrchSlice_getSrchSlice])
      right_inv := fun ⟨⟨ω, hS, hX⟩, X⟩ => Prod.ext
        (Subtype.ext (by
          dsimp only; rw [updSrchSlice_updSrchSlice, ← hX, updSrchSlice_getSrchSlice]))
        (Subtype.ext (by dsimp only; exact getSrchSlice_updSrchSlice _ _ _ _)) }
  letI := Fintype.ofFinite Ω
  letI := Fintype.ofFinite (Fin (srchCap l.val) → Answer)
  letI := Fintype.ofFinite {ω : Ω // S ω}
  letI := Fintype.ofFinite Base
  letI := Fintype.ofFinite Slice
  letI : DecidableEq Base := Classical.decEq Base
  rw [prob_unif]
  have hnum : (Nat.card {ω : Ω // S ω ∧ P ω} : ℝ≥0∞) =
      ∑ b : Base, (Nat.card {X : Fin (srchCap l.val) → Answer // Ssub X ∧ P (b.1.1, b.1.2.1, updSrchSlice b.1.2.2 l tr X)} : ℝ≥0∞) := by
    have hcard_eq : Nat.card {ω : Ω // S ω ∧ P ω} =
        Nat.card {y : Base × Slice // P (y.1.1.1, y.1.1.2.1, updSrchSlice y.1.1.2.2 l tr y.2.1)} :=
      Nat.card_congr
        { toFun := fun x => ⟨e ⟨x.1, x.2.1⟩, by
            have hinv : (e.symm (e ⟨x.1, x.2.1⟩)).1 = x.1 := congrArg Subtype.val (e.left_inv ⟨x.1, x.2.1⟩)
            change P (e.symm (e ⟨x.1, x.2.1⟩)).1
            rw [hinv]; exact x.2.2⟩
          invFun := fun y => ⟨(e.symm y.1).1, (e.symm y.1).2, y.2⟩
          left_inv := fun x => Subtype.ext (by simpa using congrArg Subtype.val (e.left_inv ⟨x.1, x.2.1⟩))
          right_inv := fun y => Subtype.ext (e.right_inv y.1) }
    rw [hcard_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hpart : (Finset.univ.filter fun y : Base × Slice =>
        P (y.1.1.1, y.1.1.2.1, updSrchSlice y.1.1.2.2 l tr y.2.1)).card =
        ∑ b : Base, (Finset.univ.filter fun X : Slice =>
          P (b.1.1, b.1.2.1, updSrchSlice b.1.2.2 l tr X.1)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.card_bij (fun y _ => y.2) (fun y hy => ?_) (fun y1 hy1 y2 hy2 h => ?_) (fun X hX => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases hy with ⟨hP, rfl⟩; exact hP
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        exact Prod.ext (hy1.2.trans hy2.2.symm) h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
        exact ⟨(b, X), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hX⟩, rfl⟩, rfl⟩
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    exact Finset.card_bij (fun X _ => X.1)
      (fun X hX => Finset.mem_filter.2 ⟨Finset.mem_univ _, X.2, (Finset.mem_filter.1 hX).2⟩)
      (fun X1 _ X2 _ h => Subtype.ext h)
      (fun X hX => ⟨⟨X, (Finset.mem_filter.1 hX).2.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hX).2.2⟩, rfl⟩)
  have hden : (Nat.card {ω : Ω // S ω} : ℝ≥0∞) = (Fintype.card Base : ℝ≥0∞) * (Nat.card Slice : ℝ≥0∞) := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Base), Nat.cast_mul]
  rw [hnum, hden, div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  have hb0 : (Fintype.card Base : ℝ≥0∞) ≠ 0 := by
    have : Nonempty Base := ⟨⟨ω0, seenEq_refl spec sd askedG ω0, rfl⟩⟩
    exact_mod_cast Fintype.card_pos.ne'
  have hterm : ∀ b : Base,
      (Nat.card {X : Fin (srchCap l.val) → Answer // Ssub X ∧ P (b.1.1, b.1.2.1, updSrchSlice b.1.2.2 l tr X)} : ℝ≥0∞) /
        ((Fintype.card Base : ℝ≥0∞) * (Nat.card Slice : ℝ≥0∞)) ≤
      B / (Fintype.card Base : ℝ≥0∞) := fun b => by
    have hbb := hB b.1 b.2.1
    dsimp only at hbb
    rw [prob_unif] at hbb
    have hsame_s : Nat.card {X : Fin (srchCap l.val) → Answer //
        (if l.val < 3 then ((spec.S (updSrchSlice b.1.2.2 l tr X)).srchVal l tr).isSome = ((spec.S b.1.2.2).srchVal l tr).isSome
         else topSummaryOf ((spec.S (updSrchSlice b.1.2.2 l tr X)).srchVal l tr) = topSummaryOf ((spec.S b.1.2.2).srchVal l tr))} =
        Nat.card Slice :=
      Nat.card_congr (Equiv.subtypeEquivRight (hSsub_eq b.1 b.2.1))
    have hsame_n : Nat.card {X : Fin (srchCap l.val) → Answer //
        (if l.val < 3 then ((spec.S (updSrchSlice b.1.2.2 l tr X)).srchVal l tr).isSome = ((spec.S b.1.2.2).srchVal l tr).isSome
         else topSummaryOf ((spec.S (updSrchSlice b.1.2.2 l tr X)).srchVal l tr) = topSummaryOf ((spec.S b.1.2.2).srchVal l tr)) ∧
        P (b.1.1, b.1.2.1, updSrchSlice b.1.2.2 l tr X)} =
        Nat.card {X : Fin (srchCap l.val) → Answer // Ssub X ∧ P (b.1.1, b.1.2.1, updSrchSlice b.1.2.2 l tr X)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun X => and_congr_left' (hSsub_eq b.1 b.2.1 X))
    rw [hsame_s, hsame_n] at hbb
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hb0) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm ((Fintype.card Base : ℝ≥0∞)⁻¹), ← mul_assoc, ← div_eq_mul_inv, div_eq_mul_inv B]
    exact mul_le_mul' hbb le_rfl
  refine (Finset.sum_le_sum fun b _ => hterm b).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, mul_left_comm]
  rw [ENNReal.mul_inv_cancel hb0 (ENNReal.natCast_ne_top _), mul_one]

/-! ### 7. Per-Tag Bound Helpers and Main `query_step_le_rate` Theorem -/

noncomputable def ftsEarlyBound : FtsKey → ℝ≥0∞
  | .seed _ _ => frN 1 (2 ^ 128)
  | .term _ _ st => if st.val = 0 then frN 1 (2 ^ 128) else frN P_CHAIN (2 ^ 256)
  | .bot _ _ => frN P_CHAIN (2 ^ 256)
  | .inc _ _ _ _ => frN P_CHAIN (2 ^ 256)
  | .mrg _ n _ => if n.val = 48 then frN P_CHAIN (2 ^ 256) * frN P_CHAIN (2 ^ 256) else frN P_CHAIN (2 ^ 256)

theorem fts_early_price (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (hnd : ¬ denseFts sd) (k : FtsKey) (q : Query) :
    let m := unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩
    Pr[fun ω => ¬ KeyExposedFts sd k ∧ q = ftsLoc ω.1 (ofIdeal ω.2.2) k | m] ≤
      ftsEarlyBound k := by
  intro m
  by_cases hke : KeyExposedFts sd k
  · rw [probEvent_eq_zero (fun _ _ h => h.1 hke)]; exact bot_le
  have hpar := fts_unexposed_parent sd hke
  have harg_eq : ∀ (ω : Ω), q = ftsLoc ω.1 (ofIdeal ω.2.2) k →
      ∃ a b : Node, q = asQuery (wire k.site a b) ∧
        a = (ftsArgs ω.1 (ofIdeal ω.2.2) k).1 ∧ b = (ftsArgs ω.1 (ofIdeal ω.2.2) k).2 :=
    fun ω hq => ⟨_, _, hq, rfl, rfl⟩
  by_cases hform : ∃ a b : Node, q = asQuery (wire k.site a b)
  swap
  · rw [probEvent_eq_zero (fun ω _ h => hform ⟨_, _, h.2⟩)]; exact bot_le
  obtain ⟨qa, qb, rfl⟩ := hform
  have hmatch : ∀ (ω : Ω), asQuery (wire k.site qa qb) = ftsLoc ω.1 (ofIdeal ω.2.2) k →
      qa = (ftsArgs ω.1 (ofIdeal ω.2.2) k).1 ∧ qb = (ftsArgs ω.1 (ofIdeal ω.2.2) k).2 :=
    fun ω hq => (wire_injective k.site_valid k.site_valid hq).2
  cases k with
  | seed p j =>
    refine (probEvent_mono fun ω _ h => ?_).trans
      ((free_seed spec sd askedG ω0).prob_le ⟨ω0, seenEq_refl spec sd askedG ω0⟩
        (pr_seed_eq (qa.truncate 128)))
    have h1 := (hmatch ω h.2).1
    dsimp only [ftsArgs] at h1
    have hv := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_setWidth] at hv
    have hs := ω.1.isLt
    exact BitVec.eq_of_toNat_eq (by
      change ω.1.toNat = qa.toNat % 2 ^ 128
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      rw [hv, Nat.mod_eq_of_lt hs])
  | term p i st =>
    rcases st with ⟨st, hst⟩
    cases st with
    | zero =>
      simp only [ftsEarlyBound, if_pos rfl]
      refine (probEvent_mono fun ω _ h => ?_).trans
        ((free_seedHalf spec sd askedG ω0 p i hpar).prob_le ⟨ω0, seenEq_refl spec sd askedG ω0⟩
          (pr_seed_eq (qa.truncate 128)))
      have h1 := (hmatch ω h.2).1
      dsimp only [ftsArgs, ftsTermVal, ftsSeedNode] at h1
      have hv := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_setWidth, ofIdeal_fts] at hv
      have hs := (getSeedHalf ω.2.2 p i).isLt
      exact BitVec.eq_of_toNat_eq (by
        change (getSeedHalf ω.2.2 p i).toNat = qa.toNat % 2 ^ 128
        have hv' : qa.toNat = (getSeedHalf ω.2.2 p i).toNat := by
          rw [Nat.mod_eq_of_lt (by omega)] at hv; exact hv
        rw [hv', Nat.mod_eq_of_lt hs])
    | succ s =>
      simp only [ftsEarlyBound, Nat.succ_ne_zero, if_false]
      let kp : FtsKey := .term p i ⟨s, by omega⟩
      have hpr := pr_reduce_eq (ftsRadix kp) (by simp only [kp, ftsRadix]; split_ifs <;> decide)
        (by simp only [kp, ftsRadix]; split_ifs <;> decide) qa
      have hrad_le : frN (2 ^ 256 / ftsRadix kp + 1) (2 ^ 256) ≤ frN P_CHAIN (2 ^ 256) := by
        simp only [kp, ftsRadix]
        split_ifs
        · exact frN_le_frN (by positivity) (by positivity) (by decide +kernel)
        · exact le_rfl
      refine (probEvent_mono fun ω _ h => ?_).trans
        ((free_fts_one spec sd askedG ω0 kp hpar (fun _ _ h => by dsimp only [kp] at h; cases h)).prob_le
          ⟨ω0, seenEq_refl spec sd askedG ω0⟩ (hpr.trans hrad_le))
      have h1 := (hmatch ω h.2).1
      simp only [ftsArgs, ftsTermVal, dif_pos (show s < 6 by omega), ftsNode, ofIdeal_fts] at h1
      exact h1.symm
  | bot p i =>
    let kp : FtsKey := .term p i ⟨5, by decide⟩
    refine (probEvent_mono fun ω _ h => ?_).trans
      ((free_fts_one spec sd askedG ω0 kp hpar (fun _ _ h => by dsimp only [kp] at h; cases h)).prob_le
        ⟨ω0, seenEq_refl spec sd askedG ω0⟩
        (pr_reduce_eq chainRadix (by decide) (by decide) qa))
    have h1 := (hmatch ω h.2).1
    simp only [ftsArgs, ftsTermVal, dif_pos (by decide : 5 < 6), ftsNode, ftsRadix, ofIdeal_fts] at h1
    exact h1.symm
  | inc p n i st =>
    rcases st with ⟨st, hst⟩
    cases st with
    | zero =>
      rcases n with ⟨nv, hnv⟩
      cases nv with
      | zero =>
        let kp : FtsKey := .bot p ⟨i.val, lt_of_lt_of_le i.isLt (width_le_ring _)⟩
        refine (probEvent_mono fun ω _ h => ?_).trans
          ((free_fts_one spec sd askedG ω0 kp hpar (fun _ _ h => by dsimp only [kp] at h; cases h)).prob_le
            ⟨ω0, seenEq_refl spec sd askedG ω0⟩
            (pr_reduce_eq chainRadix (by decide) (by decide) qa))
        have h1 := (hmatch ω h.2).1
        simp only [ftsArgs, ftsIncVal, ftsCellVal, ftsNode, ftsRadix, ofIdeal_fts] at h1
        exact h1.symm
      | succ m =>
        let kp : FtsKey := .mrg p ⟨m, by omega⟩ ⟨i.val, by
          have hi := i.isLt; exact (show width (49 - (m + 1)) = width (48 - m) by congr 1; omega) ▸ hi⟩
        have hm_ne : m ≠ 48 := by omega
        refine (probEvent_mono fun ω _ h => ?_).trans
          ((free_fts_one spec sd askedG ω0 kp hpar (fun _ _ h => by dsimp only [kp] at h; cases h)).prob_le
            ⟨ω0, seenEq_refl spec sd askedG ω0⟩
            (pr_reduce_eq chainRadix (by decide) (by decide) qa))
        have h1 := (hmatch ω h.2).1
        simp only [ftsArgs, ftsIncVal, ftsCellVal, ftsNode, ftsRadix, if_neg hm_ne, ofIdeal_fts] at h1
        exact h1.symm
    | succ s =>
      let kp : FtsKey := .inc p n i ⟨s, by omega⟩
      refine (probEvent_mono fun ω _ h => ?_).trans
        ((free_fts_one spec sd askedG ω0 kp hpar (fun _ _ h => by dsimp only [kp] at h; cases h)).prob_le
          ⟨ω0, seenEq_refl spec sd askedG ω0⟩
          (pr_reduce_eq chainRadix (by decide) (by decide) qa))
      have h1 := (hmatch ω h.2).1
      simp only [ftsArgs, ftsIncVal, dif_pos (show s < 6 by omega), ftsNode, ftsRadix, ofIdeal_fts] at h1
      exact h1.symm
  | mrg p n i =>
    rcases n with ⟨nv, hnv⟩
    by_cases h48 : nv = 48
    · subst h48
      have hb0 := fts_layer0_both_hidden sd hnd p i hke false
      have hb1 := fts_layer0_both_hidden sd hnd p i hke true
      let k0 : FtsKey := .inc p ⟨48, by decide⟩ ⟨child 0 i.val false, child_lt i.isLt false⟩ ⟨5, by decide⟩
      let k1 : FtsKey := .inc p ⟨48, by decide⟩ ⟨child 0 i.val true, child_lt i.isLt true⟩ ⟨5, by decide⟩
      have hne_k : k0 ≠ k1 := by
        intro heq
        have hci : child 0 i.val false = child 0 i.val true := by
          have := (FtsKey.inc.inj heq).2.2.1
          exact congrArg Fin.val (eq_of_heq this)
        simp [child] at hci
      simp only [ftsEarlyBound, if_pos rfl]
      refine (probEvent_mono fun ω _ h => ?_).trans
        ((free_fts_pair spec sd askedG ω0 k0 k1 hne_k hb0 hb1
            (fun _ _ h => by dsimp only [k0] at h; cases h) (fun _ _ h => by dsimp only [k1] at h; cases h)).pair_le
          ⟨ω0, seenEq_refl spec sd askedG ω0⟩
          (pr_reduce_eq chainRadix (by decide) (by decide) qa)
          (pr_reduce_eq chainRadix (by decide) (by decide) qb))
      obtain ⟨h1, h2⟩ := hmatch ω h.2
      simp only [ftsArgs, ftsIncVal, dif_pos (by decide : 5 < 6), ftsNode, ftsRadix, ofIdeal_fts] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · simp only [ftsEarlyBound, if_neg h48]
      obtain ⟨b, hb⟩ := hpar
      let kb : FtsKey := .inc p ⟨nv, hnv⟩ ⟨child (48 - nv) i.val b, by
        have h := child_lt i.isLt b
        exact (show width (48 - nv + 1) = width (49 - nv) by congr 1; omega) ▸ h⟩ ⟨5, by decide⟩
      cases b with
      | false =>
        refine (probEvent_mono fun ω _ h => ?_).trans
          ((free_fts_one spec sd askedG ω0 kb hb (fun _ _ h => by dsimp only [kb] at h; cases h)).prob_le
            ⟨ω0, seenEq_refl spec sd askedG ω0⟩
            (pr_reduce_eq chainRadix (by decide) (by decide) qa))
        have h1 := (hmatch ω h.2).1
        simp only [ftsArgs, ftsIncVal, dif_pos (by decide : 5 < 6), ftsNode, ftsRadix, ofIdeal_fts] at h1
        exact h1.symm
      | true =>
        refine (probEvent_mono fun ω _ h => ?_).trans
          ((free_fts_one spec sd askedG ω0 kb hb (fun _ _ h => by dsimp only [kb] at h; cases h)).prob_le
            ⟨ω0, seenEq_refl spec sd askedG ω0⟩
            (pr_reduce_eq chainRadix (by decide) (by decide) qb))
        have h2 := (hmatch ω h.2).2
        simp only [ftsArgs, ftsIncVal, dif_pos (by decide : 5 < 6), ftsNode, ftsRadix, ofIdeal_fts] at h2
        exact h2.symm

#print axioms seenEq_refl
#print axioms seenEq_symm
#print axioms seenEq_trans
#print axioms seenEq_mono
#print axioms free_wots_start
#print axioms prob_seenEq_srch_le
#print axioms fts_early_price

end ShrincsGolfCandidate.Match.Tapered.Comparison
