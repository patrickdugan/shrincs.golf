import ComparisonPlan

/-!
# Planted table plan injectivity and `plantPlan` (`ComparisonPlanInj.lean`)

Proves `keyLoc_tag`, `keyLoc_treeTag`, `keyLoc_inj`, and assembles
`plantPlan : Gen.Plan HKey Query Answer`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red.Gen (Plan)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape leafList srchCap

private theorem asQuery_inj {b1 b2 : Block} (h : asQuery b1 = asQuery b2) : b1 = b2 :=
  eq_of_heq (Sigma.mk.inj h).2

private theorem pos_eq_tree_leaf (p : Pos) : p.val = HT.tree p 0 * N 0 + HT.leaf p 0 := by
  have hd := Nat.div_add_mod p.val (N 0)
  change p.val = p.val / (1 * N 0) * N 0 + (p.val / 1) % N 0
  rw [Nat.one_mul, Nat.div_one, Nat.mul_comm]
  exact hd.symm

theorem keyLoc_tag (seed : Seed) (c : HTab) {k : HKey} {q : Query} (h : keyLoc seed c k = some q) :
    match k with
    | .fts _ => q.2.toNat % 256 = 64
    | .prf _ => q.2.toNat % 256 = 9
    | .chain _ => q.2.toNat % 256 = 5
    | .leaf _ => q.2.toNat % 256 = 6
    | .ctr _ _ => q.2.toNat % 256 = 8
    | .srch _ => q.2.toNat % 256 = 7 ∨ q.2.toNat % 256 = 8
    | .root => q.2.toNat % 256 = 7 := by
  cases k with
  | fts fk =>
    cases Option.some.inj h
    exact wire_tag _ _ _
  | prf pk =>
    rcases pk with ⟨⟨l, tr, g⟩, k⟩
    cases Option.some.inj h
    have hf : Address.Fits 9 l.val tr.val g.val k.val 0 0 :=
      ⟨by decide, l.isLt, lt_trans tr.isLt (treeCount_lt_2p37 l),
       lt_trans g.isLt (nGrps_lt_1024 l), lt_trans k.isLt (grpCalls_lt_32 l g),
       by decide, by decide⟩
    simp only [asQuery]; rw [Address.exact_block hf]; omega
  | chain ck =>
    rcases ck with ⟨lf, ci, st⟩
    cases Option.some.inj h
    have hf : Address.Fits 5 lf.1.val (HT.tree (posOf lf.1 lf.2.1 lf.2.2) lf.1.val)
        (HT.leaf (posOf lf.1 lf.2.1 lf.2.2) lf.1.val) ci.val st.val 0 :=
      ⟨by decide, lf.1.isLt, Address.tree_lt _ _, Address.leaf_lt _ _,
       lt_of_lt_of_le ci.isLt (L_le_32 lf.1),
       lt_of_lt_of_le (Nat.lt_of_lt_of_le st.isLt (Nat.sub_le _ _)) (w_le_128 lf.1), by decide⟩
    simp only [HT.step, asQuery]; rw [Address.exact_block hf]; omega
  | leaf lf =>
    cases Option.some.inj h
    have hf : Address.Fits 6 lf.1.val (HT.tree (posOf lf.1 lf.2.1 lf.2.2) lf.1.val)
        (HT.leaf (posOf lf.1 lf.2.1 lf.2.2) lf.1.val) 0 0 0 :=
      ⟨by decide, lf.1.isLt, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
    simp only [HT.leafBlock, asQuery]; rw [Address.exact_block hf]; omega
  | ctr p i =>
    cases Option.some.inj h
    have hi : i.val < 2 ^ 24 := lt_trans i.isLt (by decide)
    exact wordBlock_tag_eq8 (by decide) hi
  | srch sk =>
    rcases sk with ⟨l, tr, i⟩
    have hmem : q ∈ (srchRun c l tr).2 := List.mem_of_getElem? h
    rcases (srchRun_props c l tr).2.2 q hmem with
      ⟨j, idx, n, a, b, _, _, hj1, hj2, hi, hn, rfl⟩ | ⟨hl, a, b, rfl⟩
    · left
      have hf : Address.Fits 7 l.val tr.val idx (j - 1) n 0 :=
        ⟨by decide, l.isLt, lt_trans tr.isLt (treeCount_lt_2p37 l), hi, by omega, hn, by decide⟩
      simp only [HT.parent, asQuery]; rw [Address.exact_block hf]; omega
    · right
      exact wordBlock_tag_eq8 (by omega) (by decide)
  | root =>
    simp only [keyLoc, rootLocOf, Option.map_eq_some_iff] at h
    obtain ⟨pair, _, rfl⟩ := h
    have hf : Address.Fits 7 3 0 0 8 0 0 :=
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp only [HT.parent, asQuery]; rw [Address.exact_block hf]; omega

theorem keyLoc_treeTag (seed : Seed) (c : HTab) {k : HKey} {q : Query} (h : keyLoc seed c k = some q) :
    5 ≤ q.2.toNat % 256 := by
  have ht := keyLoc_tag seed c h
  cases k <;> simp only at ht
  · rw [ht]; decide
  · rw [ht]; decide
  · rw [ht]
  · rw [ht]; decide
  · rw [ht]; decide
  · rcases ht with ht | ht <;> rw [ht] <;> decide
  · rw [ht]; decide

private theorem ctr_ne_srch (seed : Seed) (c : HTab) (p : Pos) (i : Fin (CR 0))
    (sk : SrchKey) {q : Query}
    (h1 : keyLoc seed c (.ctr p i) = some q) (h2 : keyLoc seed c (.srch sk) = some q) : False := by
  rcases sk with ⟨l, tr, idx⟩
  have hmem : q ∈ (srchRun c l tr).2 := List.mem_of_getElem? h2
  cases Option.some.inj h1
  have htag1 : (asQuery (HT.wordBlock p 0 i.val (ftsRoots c p))).2.toNat % 256 = 8 :=
    wordBlock_tag_eq8 (by decide) (lt_trans i.isLt (by decide))
  rcases (srchRun_props c l tr).2.2 _ hmem with
    ⟨j, id', n, a, b, _, _, hj1, hj2, hi', hn, heq⟩ | ⟨hl, a, b, heq⟩
  · have hf : Address.Fits 7 l.val tr.val id' (j - 1) n 0 :=
      ⟨by decide, l.isLt, lt_trans tr.isLt (treeCount_lt_2p37 l), hi', by omega, hn, by decide⟩
    have htag2 : (asQuery (HT.parent l.val tr.val id' (j - 1) n (a, b))).2.toNat % 256 = 7 := by
      simp only [HT.parent, asQuery]; rw [Address.exact_block hf]; omega
    rw [heq] at htag1; exact absurd (htag1.symm.trans htag2) (by decide)
  · have hf1 : Address.Fits 8 0 (HT.tree p 0) (HT.leaf p 0) 0 0 i.val :=
      ⟨by decide, by decide, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide,
       lt_trans i.isLt (by decide)⟩
    have hf2 : Address.Fits 8 (l.val + 1) (HT.tree (posOf l tr ⟨0, N_pos l⟩) (l.val + 1))
        (HT.leaf (posOf l tr ⟨0, N_pos l⟩) (l.val + 1)) 0 0 0 :=
      ⟨by decide, by omega, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
    simp only [HT.wordBlock, if_true, show l.val + 1 ≠ 0 by omega, if_false] at heq
    exact Nat.zero_ne_add_one l.val (Address.injective hf1 hf2 heq).2.1

private theorem srch_ne_root (seed : Seed) (c : HTab) (sk : SrchKey) {q : Query}
    (h1 : keyLoc seed c (.srch sk) = some q) (h2 : keyLoc seed c .root = some q) : False := by
  rcases sk with ⟨l, tr, idx⟩
  simp only [keyLoc, rootLocOf, Option.map_eq_some_iff] at h2
  obtain ⟨pair, _, rfl⟩ := h2
  have hmem : asQuery (HT.parent 3 0 0 8 0 (nodes pair)) ∈ (srchRun c l tr).2 := List.mem_of_getElem? h1
  have hfr : Address.Fits 7 3 0 0 8 0 0 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rcases (srchRun_props c l tr).2.2 _ hmem with
    ⟨j, id', n, a, b, _, hlt, hj1, hj2, hi', hn, heq⟩ | ⟨hl, a, b, heq⟩
  · have hfs : Address.Fits 7 l.val tr.val id' (j - 1) n 0 :=
      ⟨by decide, l.isLt, lt_trans tr.isLt (treeCount_lt_2p37 l), hi', by omega, hn, by decide⟩
    obtain ⟨_, el, _, _, ej, _⟩ := Address.injective hfr hfs heq
    have hht3 : ht 3 = 9 := by decide
    rw [← el, hht3] at hlt
    omega
  · have hfw : Address.Fits 8 (l.val + 1) (HT.tree (posOf l tr ⟨0, N_pos l⟩) (l.val + 1))
        (HT.leaf (posOf l tr ⟨0, N_pos l⟩) (l.val + 1)) 0 0 0 :=
      ⟨by decide, by omega, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
    simp only [HT.wordBlock, show l.val + 1 ≠ 0 by omega, if_false] at heq
    exact absurd (Address.injective hfr hfw heq).1 (by decide)

theorem keyLoc_inj (seed : Seed) (c : HTab) (k k' : HKey) (q : Query)
    (h1 : keyLoc seed c k = some q) (h2 : keyLoc seed c k' = some q) : k = k' := by
  have ht1 := keyLoc_tag seed c h1
  have ht2 := keyLoc_tag seed c h2
  cases k with
  | fts fk1 =>
    cases k' with
    | fts fk2 =>
      clear ht1 ht2
      cases Option.some.inj h1
      have hblk := asQuery_inj (Option.some.inj h2).symm
      exact congrArg HKey.fts (FtsKey.site_inj (wire_inj fk1.site_valid fk2.site_valid hblk).1)
    | prf _ | chain _ | leaf _ | ctr _ _ | root =>
      simp only at ht1 ht2; exact absurd (ht1.symm.trans ht2) (by decide)
    | srch _ =>
      simp only at ht1 ht2; rcases ht2 with h | h <;> exact absurd (ht1.symm.trans h) (by decide)
  | prf pk1 =>
    cases k' with
    | prf pk2 =>
      clear ht1 ht2
      rcases pk1 with ⟨⟨l1, tr1, g1⟩, k1⟩
      rcases pk2 with ⟨⟨l2, tr2, g2⟩, k2⟩
      cases Option.some.inj h1
      have heq := Option.some.inj h2
      have hf1 : Address.Fits 9 l1.val tr1.val g1.val k1.val 0 0 :=
        ⟨by decide, l1.isLt, lt_trans tr1.isLt (treeCount_lt_2p37 l1),
         lt_trans g1.isLt (nGrps_lt_1024 l1), lt_trans k1.isLt (grpCalls_lt_32 l1 g1),
         by decide, by decide⟩
      have hf2 : Address.Fits 9 l2.val tr2.val g2.val k2.val 0 0 :=
        ⟨by decide, l2.isLt, lt_trans tr2.isLt (treeCount_lt_2p37 l2),
         lt_trans g2.isLt (nGrps_lt_1024 l2), lt_trans k2.isLt (grpCalls_lt_32 l2 g2),
         by decide, by decide⟩
      obtain ⟨_, el, etr, eg, ek, _⟩ := Address.injective hf1 hf2 heq.symm
      have hl : l1 = l2 := Fin.ext el; subst hl
      have htr : tr1 = tr2 := Fin.ext etr; subst htr
      have hg : g1 = g2 := Fin.ext eg; subst hg
      have hk : k1 = k2 := Fin.ext ek; subst hk
      rfl
    | fts _ | chain _ | leaf _ | ctr _ _ | root =>
      simp only at ht1 ht2; exact absurd (ht1.symm.trans ht2) (by decide)
    | srch _ =>
      simp only at ht1 ht2; rcases ht2 with h | h <;> exact absurd (ht1.symm.trans h) (by decide)
  | chain ck1 =>
    cases k' with
    | chain ck2 =>
      clear ht1 ht2
      rcases ck1 with ⟨⟨l1, tr1, idx1⟩, c1, st1⟩
      rcases ck2 with ⟨⟨l2, tr2, idx2⟩, c2, st2⟩
      cases Option.some.inj h1
      have heq := Option.some.inj h2
      have hf1 : Address.Fits 5 l1.val (HT.tree (posOf l1 tr1 idx1) l1.val)
          (HT.leaf (posOf l1 tr1 idx1) l1.val) c1.val st1.val 0 :=
        ⟨by decide, l1.isLt, Address.tree_lt _ _, Address.leaf_lt _ _,
         lt_of_lt_of_le c1.isLt (L_le_32 l1),
         lt_of_lt_of_le (Nat.lt_of_lt_of_le st1.isLt (Nat.sub_le _ _)) (w_le_128 l1), by decide⟩
      have hf2 : Address.Fits 5 l2.val (HT.tree (posOf l2 tr2 idx2) l2.val)
          (HT.leaf (posOf l2 tr2 idx2) l2.val) c2.val st2.val 0 :=
        ⟨by decide, l2.isLt, Address.tree_lt _ _, Address.leaf_lt _ _,
         lt_of_lt_of_le c2.isLt (L_le_32 l2),
         lt_of_lt_of_le (Nat.lt_of_lt_of_le st2.isLt (Nat.sub_le _ _)) (w_le_128 l2), by decide⟩
      obtain ⟨_, el, etr, eidx, ec, est, _⟩ := Address.injective hf1 hf2 heq.symm
      rw [tree_posOf, tree_posOf] at etr
      rw [leaf_posOf, leaf_posOf] at eidx
      have hl : l1 = l2 := Fin.ext el; subst hl
      have htr : tr1 = tr2 := Fin.ext etr; subst htr
      have hidx : idx1 = idx2 := Fin.ext eidx; subst hidx
      have hc : c1 = c2 := Fin.ext ec; subst hc
      have hst : st1 = st2 := Fin.ext est; subst hst
      rfl
    | fts _ | prf _ | leaf _ | ctr _ _ | root =>
      simp only at ht1 ht2; exact absurd (ht1.symm.trans ht2) (by decide)
    | srch _ =>
      simp only at ht1 ht2; rcases ht2 with h | h <;> exact absurd (ht1.symm.trans h) (by decide)
  | leaf lf1 =>
    cases k' with
    | leaf lf2 =>
      clear ht1 ht2
      rcases lf1 with ⟨l1, tr1, idx1⟩
      rcases lf2 with ⟨l2, tr2, idx2⟩
      cases Option.some.inj h1
      have heq := Option.some.inj h2
      have hf1 : Address.Fits 6 l1.val (HT.tree (posOf l1 tr1 idx1) l1.val)
          (HT.leaf (posOf l1 tr1 idx1) l1.val) 0 0 0 :=
        ⟨by decide, l1.isLt, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
      have hf2 : Address.Fits 6 l2.val (HT.tree (posOf l2 tr2 idx2) l2.val)
          (HT.leaf (posOf l2 tr2 idx2) l2.val) 0 0 0 :=
        ⟨by decide, l2.isLt, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
      obtain ⟨_, el, etr, eidx, _⟩ := Address.injective hf1 hf2 heq.symm
      rw [tree_posOf, tree_posOf] at etr
      rw [leaf_posOf, leaf_posOf] at eidx
      have hl : l1 = l2 := Fin.ext el; subst hl
      have htr : tr1 = tr2 := Fin.ext etr; subst htr
      have hidx : idx1 = idx2 := Fin.ext eidx; subst hidx
      rfl
    | fts _ | prf _ | chain _ | ctr _ _ | root =>
      simp only at ht1 ht2; exact absurd (ht1.symm.trans ht2) (by decide)
    | srch _ =>
      simp only at ht1 ht2; rcases ht2 with h | h <;> exact absurd (ht1.symm.trans h) (by decide)
  | ctr p1 i1 =>
    cases k' with
    | ctr p2 i2 =>
      clear ht1 ht2
      cases Option.some.inj h1
      have heq := Option.some.inj h2
      have hf1 : Address.Fits 8 0 (HT.tree p1 0) (HT.leaf p1 0) 0 0 i1.val :=
        ⟨by decide, by decide, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide,
         lt_trans i1.isLt (by decide)⟩
      have hf2 : Address.Fits 8 0 (HT.tree p2 0) (HT.leaf p2 0) 0 0 i2.val :=
        ⟨by decide, by decide, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide,
         lt_trans i2.isLt (by decide)⟩
      simp only [HT.wordBlock, if_true] at heq
      obtain ⟨_, _, etr, eidx, _, _, ei, _⟩ := Address.injective hf1 hf2 heq.symm
      have hp : p1 = p2 := Fin.ext (by
        rw [pos_eq_tree_leaf p1, pos_eq_tree_leaf p2, etr, eidx])
      subst hp
      rw [Fin.ext ei]
    | srch sk => exact False.elim (ctr_ne_srch seed c p1 i1 sk h1 h2)
    | fts _ | prf _ | chain _ | leaf _ | root =>
      simp only at ht1 ht2; exact absurd (ht1.symm.trans ht2) (by decide)
  | srch sk1 =>
    cases k' with
    | srch sk2 =>
      clear ht1 ht2
      rcases sk1 with ⟨l1, tr1, i1⟩
      rcases sk2 with ⟨l2, tr2, i2⟩
      have hm1 : q ∈ (srchRun c l1 tr1).2 := List.mem_of_getElem? h1
      have hm2 : q ∈ (srchRun c l2 tr2).2 := List.mem_of_getElem? h2
      have hsame : l1 = l2 ∧ tr1.val = tr2.val := by
        rcases (srchRun_props c l1 tr1).2.2 q hm1 with
          ⟨j1, id1, n1, a1, b1, _, _, hj1a, hj1b, hi1, hn1, rfl⟩ | ⟨hl1, a1, b1, rfl⟩ <;>
        rcases (srchRun_props c l2 tr2).2.2 _ hm2 with
          ⟨j2, id2, n2, a2, b2, _, _, hj2a, hj2b, hi2, hn2, heq⟩ | ⟨hl2, a2, b2, heq⟩
        · have hf1 : Address.Fits 7 l1.val tr1.val id1 (j1 - 1) n1 0 :=
            ⟨by decide, l1.isLt, lt_trans tr1.isLt (treeCount_lt_2p37 l1), hi1, by omega, hn1, by decide⟩
          have hf2 : Address.Fits 7 l2.val tr2.val id2 (j2 - 1) n2 0 :=
            ⟨by decide, l2.isLt, lt_trans tr2.isLt (treeCount_lt_2p37 l2), hi2, by omega, hn2, by decide⟩
          obtain ⟨_, el, etr, _⟩ := Address.injective hf1 hf2 heq
          exact ⟨Fin.ext el, etr⟩
        · have hf1 : Address.Fits 7 l1.val tr1.val id1 (j1 - 1) n1 0 :=
            ⟨by decide, l1.isLt, lt_trans tr1.isLt (treeCount_lt_2p37 l1), hi1, by omega, hn1, by decide⟩
          have hf2 : Address.Fits 8 (l2.val + 1) (HT.tree (posOf l2 tr2 ⟨0, N_pos l2⟩) (l2.val + 1))
              (HT.leaf (posOf l2 tr2 ⟨0, N_pos l2⟩) (l2.val + 1)) 0 0 0 :=
            ⟨by decide, by omega, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
          simp only [HT.wordBlock, show l2.val + 1 ≠ 0 by omega, if_false] at heq
          exact absurd (Address.injective hf1 hf2 heq).1 (by decide)
        · have hf1 : Address.Fits 8 (l1.val + 1) (HT.tree (posOf l1 tr1 ⟨0, N_pos l1⟩) (l1.val + 1))
              (HT.leaf (posOf l1 tr1 ⟨0, N_pos l1⟩) (l1.val + 1)) 0 0 0 :=
            ⟨by decide, by omega, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
          have hf2 : Address.Fits 7 l2.val tr2.val id2 (j2 - 1) n2 0 :=
            ⟨by decide, l2.isLt, lt_trans tr2.isLt (treeCount_lt_2p37 l2), hi2, by omega, hn2, by decide⟩
          simp only [HT.wordBlock, show l1.val + 1 ≠ 0 by omega, if_false] at heq
          exact absurd (Address.injective hf1 hf2 heq).1 (by decide)
        · have hf1 : Address.Fits 8 (l1.val + 1) (HT.tree (posOf l1 tr1 ⟨0, N_pos l1⟩) (l1.val + 1))
              (HT.leaf (posOf l1 tr1 ⟨0, N_pos l1⟩) (l1.val + 1)) 0 0 0 :=
            ⟨by decide, by omega, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
          have hf2 : Address.Fits 8 (l2.val + 1) (HT.tree (posOf l2 tr2 ⟨0, N_pos l2⟩) (l2.val + 1))
              (HT.leaf (posOf l2 tr2 ⟨0, N_pos l2⟩) (l2.val + 1)) 0 0 0 :=
            ⟨by decide, by omega, Address.tree_lt _ _, Address.leaf_lt _ _, by decide, by decide, by decide⟩
          simp only [HT.wordBlock, show l1.val + 1 ≠ 0 by omega, show l2.val + 1 ≠ 0 by omega, if_false] at heq
          obtain ⟨_, el, etr, eidx, _⟩ := Address.injective hf1 hf2 heq
          have hl : l1 = l2 := Fin.ext (Nat.succ.inj el)
          cases hl
          obtain ⟨ht1', hl1'⟩ := tree_posOf_zero_up l1 hl1 tr1
          obtain ⟨ht2', hl2'⟩ := tree_posOf_zero_up l1 hl2 tr2
          rw [ht1', ht2'] at etr; rw [hl1', hl2'] at eidx
          refine ⟨rfl, ?_⟩
          rw [← Nat.div_add_mod tr1.val (N (l1.val + 1)),
              ← Nat.div_add_mod tr2.val (N (l1.val + 1)), etr, eidx]
      rcases hsame with ⟨rfl, htrv⟩
      have htr : tr1 = tr2 := Fin.ext htrv
      subst htr
      dsimp only [keyLoc] at h1 h2
      have hnd := (srchRun_props c l1 tr1).1
      have hlt1 : i1.val < (srchRun c l1 tr1).2.length := (List.getElem?_eq_some_iff.1 h1).1
      have hlt2 : i2.val < (srchRun c l1 tr1).2.length := (List.getElem?_eq_some_iff.1 h2).1
      have hget1 : (srchRun c l1 tr1).2[i1.val] = q := by
        have := List.getElem?_eq_getElem hlt1; rw [this] at h1; exact Option.some.inj h1
      have hget2 : (srchRun c l1 tr1).2[i2.val] = q := by
        have := List.getElem?_eq_getElem hlt2; rw [this] at h2; exact Option.some.inj h2
      have hi_eq := (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨i1.val, hlt1⟩) (a₂ := ⟨i2.val, hlt2⟩) (hget1.trans hget2.symm)
      have hi : i1 = i2 := Fin.ext (congrArg (fun x : Fin (srchRun c l1 tr1).2.length => x.val) hi_eq)
      subst hi; rfl
    | ctr p2 i2 => exact False.elim (ctr_ne_srch seed c p2 i2 sk1 h2 h1)
    | root => exact False.elim (srch_ne_root seed c sk1 h1 h2)
    | fts _ | prf _ | chain _ | leaf _ =>
      simp only at ht1 ht2; rcases ht1 with h | h <;> exact absurd (h.symm.trans ht2) (by decide)
  | root =>
    cases k' with
    | root => rfl
    | srch sk => exact False.elim (srch_ne_root seed c sk h2 h1)
    | fts _ | prf _ | chain _ | leaf _ | ctr _ _ =>
      simp only at ht1 ht2; exact absurd (ht1.symm.trans ht2) (by decide)

def plantPlan (seed : Seed) : Plan HKey Query Answer where
  rk := HKey.rk
  loc := keyLoc seed
  enc := keyEnc
  loc_dep := keyLoc_dep seed
  enc_dep := keyEnc_dep
  inj := keyLoc_inj seed

#print axioms keyLoc_tag
#print axioms keyLoc_treeTag
#print axioms keyLoc_inj
#print axioms plantPlan

end ShrincsGolfCandidate.Match.Tapered.Comparison
