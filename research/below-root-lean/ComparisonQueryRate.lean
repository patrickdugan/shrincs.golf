import ComparisonQueryRateA

/-!
# Unified Single-Query Rate Bound (`ComparisonQueryRate.lean`)

Dispatches `query_step_le_rate` across all domain-separation tags (tags 7, 8, other here;
tags 2, 5, 6, 9, 64 in `ComparisonQueryRateA`).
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

private theorem query_tag7 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) (ht7 : q.2.toNat % 256 = 7) :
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
  rcases Classical.em (∃ ab : Node × Node, q = asQuery (HT.parent 3 0 0 8 0 ab)) with hroot_q | hroot_q
  · obtain ⟨ab0, hqr⟩ := hroot_q
    have hnot_low : ∀ (l : Fin 4) (tr : Fin (treeCount l.val)) (idx height salt : Nat) (ab : Node × Node),
        idx < 1024 → height < ht l.val - 1 → salt < 128 →
        q ≠ asQuery (HT.parent l.val tr.val idx height salt ab) := by
      intro l tr idx height salt ab hidx hht hs hq'
      have hbf := htBlock_fields (by decide) (by decide) l.isLt (by decide)
        (lt_of_lt_of_le tr.isLt (treeCount_lt_2p37 _).le) (by decide)
        hidx (by decide) (by have := ht_le_10 l; omega) (by decide)
        hs (by decide) (by decide) (by decide) (hq'.symm.trans hqr)
      have hl3 : l.val = 3 := hbf.2.1
      have hht8 : height = 8 := hbf.2.2.2.2.1
      have : ht l.val = 9 := by rw [hl3]; rfl
      omega
    have hab_uniq : ∀ ab, q = asQuery (HT.parent 3 0 0 8 0 ab) → ab = ab0 := fun ab hq' => by
      have hbf := htBlock_fields (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (hq'.symm.trans hqr)
      exact Prod.ext hbf.2.2.2.2.2.2.2.1 hbf.2.2.2.2.2.2.2.2.1
    have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN 1 (2 ^ 128) := fun ω => by
      refine (probEvent_mono fun y _ h => ?_).trans
        (pr_answer_half_eq 0 (Or.inl rfl) (rootPkVal (ofIdeal ω.2.2)))
      rcases h with hf | hh
      · exact absurd hf (no_ftsC (by omega) ω y)
      · rcases hh with h1 | h1 | ⟨l, tr, idx, height, salt, ab, _, hidx, hht, hs, hq', _, _, _⟩ | ⟨_, _, _, _, _, heq⟩ | h1 | h1
        · exact absurd h1 (no_chainC (by omega) ω y)
        · exact absurd h1 (no_leafC (by omega) ω y)
        · exact absurd hq' (hnot_low l tr idx height salt ab hidx hht hs)
        · exact heq
        · exact absurd h1 (no_wordC0 (by omega) ω y)
        · exact absurd h1 (no_wordC1 (by omega) ω y)
    by_cases hsd_nil : sd = []
    · have hnp3 : ¬ Pub sd l3 tr3 := by rintro ⟨d, hd, _⟩; simp [hsd_nil] at hd
      have hE : Pr[EarlyBad spec sd q | m] ≤ frN 1 ((2 ^ 101 / 154000) ^ 2) := by
        refine prob_seenEq_srch_le spec sd askedG ω0 l3 tr3 hnp3 (EarlyBad spec sd q) _ fun ω _ => ?_
        refine (probEvent_mono fun X _ h => ?_).trans (spec.root_early_bound ω.2.2 ab0)
        rcases h with hs | hf | hh | hc
        · exact absurd hs (no_salt (by omega) _)
        · exact absurd hf (no_ftsE (by omega) _)
        · rcases hh with h1 | h1 | h1 | h1 | ⟨l, tr, _, hq_s⟩ | ⟨_, pair, hp, hq'⟩
          · exact absurd h1 (no_prfE (by omega) _)
          · exact absurd h1 (no_chainE (by omega) _)
          · exact absurd h1 (no_leafE (by omega) _)
          · exact absurd h1 (no_ctrE (by omega) _)
          · rcases spec.srchQ_shape _ l tr q hq_s with ⟨idx, height, salt, ab, hidx, hht, hs, hq', _⟩ | ⟨_, _, _, _, hq'⟩
            · exact absurd hq' (hnot_low l tr idx height salt ab hidx hht hs)
            · exact absurd (by rw [hq']; exact htBlock_tag (by decide) : q.2.toNat % 256 = 8) (by omega)
          · exact ⟨pair, hp, (hab_uniq _ hq').symm⟩
        · exact absurd hc (no_ctrColl (by omega) _)
      exact (price_hidden m hE hC).trans rate_shift_root
    · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
        rw [probEvent_eq_zero fun ω _ h => ?_]
        rcases h with hs | hf | hh | hc
        · exact no_salt (by omega) ω hs
        · exact no_ftsE (by omega) ω hf
        · rcases hh with h1 | h1 | h1 | h1 | ⟨l, tr, _, hq_s⟩ | ⟨hnil, _⟩
          · exact no_prfE (by omega) ω h1
          · exact no_chainE (by omega) ω h1
          · exact no_leafE (by omega) ω h1
          · exact no_ctrE (by omega) ω h1
          · rcases spec.srchQ_shape _ l tr q hq_s with ⟨idx, height, salt, ab, hidx, hht, hs, hq', _⟩ | ⟨_, _, _, _, hq'⟩
            · exact hnot_low l tr idx height salt ab hidx hht hs hq'
            · exact (by omega : q.2.toNat % 256 ≠ 8) (by rw [hq']; exact htBlock_tag (by decide))
          · exact hsd_nil hnil
        · exact no_ctrColl (by omega) ω hc
      exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_salt)
  · -- Non-root tag 7: check if `q = asQuery (HT.parent l tr idx height salt ab)` with `height < ht l - 1`
    rcases Classical.em (∃ (l : Fin 4) (tr : Fin (treeCount l.val)) (idx height salt : Nat) (ab : Node × Node),
        idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧
        q = asQuery (HT.parent l.val tr.val idx height salt ab)) with hex | hex
    · obtain ⟨l, tr, idx, height, salt, ab0, hidx, hht, hs, hq7⟩ := hex
      have huniq : ∀ (l' : Fin 4) (tr' : Fin (treeCount l'.val)) (idx' height' salt' : Nat) (ab' : Node × Node),
          idx' < 1024 → height' < ht l'.val - 1 → salt' < 128 →
          q = asQuery (HT.parent l'.val tr'.val idx' height' salt' ab') →
          l' = l ∧ HEq tr' tr ∧ idx' = idx ∧ height' = height ∧ salt' = salt ∧ ab' = ab0 := by
        intro l' tr' idx' height' salt' ab' hi' hh' hs' hq'
        have hbf := htBlock_fields (by decide) (by decide) l'.isLt l.isLt
          (lt_of_lt_of_le tr'.isLt (treeCount_lt_2p37 _).le)
          (lt_of_lt_of_le tr.isLt (treeCount_lt_2p37 _).le)
          hi' hidx (by have := ht_le_10 l'; omega)
          (by have := ht_le_10 l; omega)
          hs' hs (by decide) (by decide) (hq'.symm.trans hq7)
        have hle : l' = l := Fin.ext hbf.2.1
        subst hle
        exact ⟨rfl, heq_of_eq (Fin.ext hbf.2.2.1), hbf.2.2.2.1, hbf.2.2.2.2.1, hbf.2.2.2.2.2.1,
          Prod.ext hbf.2.2.2.2.2.2.2.1 hbf.2.2.2.2.2.2.2.2.1⟩
      have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN P_PARENT (2 ^ 256) := fun ω => by
        cases hpair : (spec.S ω.2.2).srchVal l tr with
        | none =>
          rw [probEvent_eq_zero fun y _ h => ?_]; exact bot_le
          rcases h with hf | hh
          · exact no_ftsC (by omega) ω y hf
          · rcases hh with h1 | h1 | ⟨l', tr', idx', height', salt', ab', pair', hi', hh', hs', hq', _, hsv, _⟩ | ⟨ab', _, hq', _, _, _⟩ | h1 | h1
            · exact no_chainC (by omega) ω y h1
            · exact no_leafC (by omega) ω y h1
            · obtain ⟨rfl, htr, _⟩ := huniq l' tr' idx' height' salt' ab' hi' hh' hs' hq'
              rw [eq_of_heq htr, hpair] at hsv; cases hsv
            · exact hroot_q ⟨ab', hq'⟩
            · exact no_wordC0 (by omega) ω y h1
            · exact no_wordC1 (by omega) ω y h1
        | some pair =>
          refine (probEvent_mono fun y _ h => ?_).trans (pr_parentNode_eq (parentTarget pair l height idx))
          rcases h with hf | hh
          · exact absurd hf (no_ftsC (by omega) ω y)
          · rcases hh with h1 | h1 | ⟨l', tr', idx', height', salt', ab', pair', hi', hh', hs', hq', _, hsv, hpn⟩ | ⟨ab', _, hq', _, _, _⟩ | h1 | h1
            · exact absurd h1 (no_chainC (by omega) ω y)
            · exact absurd h1 (no_leafC (by omega) ω y)
            · obtain ⟨rfl, htr, rfl, rfl, _⟩ := huniq l' tr' idx' height' salt' ab' hi' hh' hs' hq'
              rw [eq_of_heq htr, hpair] at hsv
              cases Option.some.inj hsv; exact hpn
            · exact absurd ⟨ab', hq'⟩ hroot_q
            · exact absurd h1 (no_wordC0 (by omega) ω y)
            · exact absurd h1 (no_wordC1 (by omega) ω y)
      by_cases hpub : Pub sd l tr
      · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
          rw [probEvent_eq_zero fun ω _ h => ?_]
          rcases h with hs | hf | hh | hc
          · exact no_salt (by omega) ω hs
          · exact no_ftsE (by omega) ω hf
          · rcases hh with h1 | h1 | h1 | h1 | ⟨l', tr', hnp', hq_s⟩ | ⟨_, _, _, hq'⟩
            · exact no_prfE (by omega) ω h1
            · exact no_chainE (by omega) ω h1
            · exact no_leafE (by omega) ω h1
            · exact no_ctrE (by omega) ω h1
            · rcases spec.srchQ_shape _ l' tr' q hq_s with ⟨idx', height', salt', ab', hi', hh', hs', hq', _⟩ | ⟨_, _, _, _, hq'⟩
              · obtain ⟨rfl, htr, _⟩ := huniq l' tr' idx' height' salt' ab' hi' hh' hs' hq'
                rw [eq_of_heq htr] at hnp'; exact hnp' hpub
              · exact (by omega : q.2.toNat % 256 ≠ 8) (by rw [hq']; exact htBlock_tag (by decide))
            · exact hroot_q ⟨_, hq'⟩
          · exact no_ctrColl (by omega) ω hc
        exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_parent_only)
      · by_cases htip : isTipParent l height idx
        · -- Tip query: two distinct hidden leaf hashes in tree `(l, tr)`!
          cases htlp : tipLeafPair l tr height idx with
          | none =>
            have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
              rw [probEvent_eq_zero fun ω _ h => ?_]
              rcases h with hs | hf | hh | hc
              · exact no_salt (by omega) ω hs
              · exact no_ftsE (by omega) ω hf
              · rcases hh with h1 | h1 | h1 | h1 | ⟨l', tr', _, hq_s⟩ | ⟨_, _, _, hq'⟩
                · exact no_prfE (by omega) ω h1
                · exact no_chainE (by omega) ω h1
                · exact no_leafE (by omega) ω h1
                · exact no_ctrE (by omega) ω h1
                · rcases spec.srchQ_shape _ l' tr' q hq_s with ⟨idx', height', salt', ab', hi', hh', hs', hq', htip_f⟩ | ⟨_, _, _, _, hq'⟩
                  · obtain ⟨rfl, htr, rfl, rfl, _⟩ := huniq l' tr' idx' height' salt' ab' hi' hh' hs' hq'
                    have htr' := eq_of_heq htr; subst htr'
                    obtain ⟨_, _, hsome, _⟩ := htip_f htip
                    rw [htlp] at hsome; cases hsome
                  · exact (by omega : q.2.toNat % 256 ≠ 8) (by rw [hq']; exact htBlock_tag (by decide))
                · exact hroot_q ⟨_, hq'⟩
              · exact no_ctrColl (by omega) ω hc
            exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_parent_only)
          | some lfp =>
            rcases lfp with ⟨i1, i2⟩
            have hne_i : i1 ≠ i2 := tipLeafPair_ne htip htlp
            let lf1 : LeafIdx := ⟨l, tr, i1⟩
            let lf2 : LeafIdx := ⟨l, tr, i2⟩
            have hne_lf : lf1 ≠ lf2 := fun heq =>
              hne_i (Fin.ext (by
                have := eq_of_heq (Sigma.mk.inj heq).2
                exact congrArg Fin.val (Prod.mk.inj this).2))
            have hE : Pr[EarlyBad spec sd q | m] ≤ frN P_MERKLE (2 ^ 256) * frN P_MERKLE (2 ^ 256) := by
              refine (probEvent_mono fun ω _ h => ?_).trans
                ((free_leaf_pair spec sd askedG ω0 lf1 lf2 hne_lf hpub hpub).pair_le h0
                  (pr_reduce_eq merkleRadix merkleRadix_pos merkleRadix_le ab0.1)
                  (pr_reduce_eq merkleRadix merkleRadix_pos merkleRadix_le ab0.2))
              rcases h with hs | hf | hh | hc
              · exact absurd hs (no_salt (by omega) ω)
              · exact absurd hf (no_ftsE (by omega) ω)
              · rcases hh with h1 | h1 | h1 | h1 | ⟨l', tr', _, hq_s⟩ | ⟨_, _, _, hq'⟩
                · exact absurd h1 (no_prfE (by omega) ω)
                · exact absurd h1 (no_chainE (by omega) ω)
                · exact absurd h1 (no_leafE (by omega) ω)
                · exact absurd h1 (no_ctrE (by omega) ω)
                · rcases spec.srchQ_shape _ l' tr' q hq_s with ⟨idx', height', salt', ab', hi', hh', hs', hq', htip_f⟩ | ⟨_, _, _, _, hq'⟩
                  · obtain ⟨rfl, htr, rfl, rfl, _, rfl⟩ := huniq l' tr' idx' height' salt' ab' hi' hh' hs' hq'
                    have htr' := eq_of_heq htr; subst htr'
                    obtain ⟨j1, j2, hsome, hab⟩ := htip_f htip
                    rw [htlp] at hsome
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
                    have h1 := congrArg Prod.fst hab
                    have h2 := congrArg Prod.snd hab
                    exact ⟨by simpa [leafVal, ofIdeal_leaf, lf1] using h1.symm,
                           by simpa [leafVal, ofIdeal_leaf, lf2] using h2.symm⟩
                  · exact absurd (by rw [hq']; exact htBlock_tag (by decide) : q.2.toNat % 256 = 8) (by omega)
                · exact absurd ⟨_, hq'⟩ hroot_q
              · exact absurd hc (no_ctrColl (by omega) ω)
            exact (price_hidden m hE hC).trans rate_parent_tip
        · -- Non-tip query in unpublished tree `(l, tr)`: shift-111 symmetry bound!
          have hE : Pr[EarlyBad spec sd q | m] ≤ frN (srchCap l.val ^ 2) (2 ^ 222) := by
            refine prob_seenEq_srch_le spec sd askedG ω0 l tr hpub (EarlyBad spec sd q) _ fun ω _ => ?_
            refine (probEvent_mono fun X _ h => ?_).trans
              (spec.srch_nontip_bound ω.2.2 l tr q (.inl ⟨idx, height, salt, ab0, hidx, hht, hs, htip, hq7⟩))
            rcases h with hs' | hf | hh | hc
            · exact absurd hs' (no_salt (by omega) _)
            · exact absurd hf (no_ftsE (by omega) _)
            · rcases hh with h1 | h1 | h1 | h1 | ⟨l', tr', _, hq_s⟩ | ⟨_, _, _, hq'⟩
              · exact absurd h1 (no_prfE (by omega) _)
              · exact absurd h1 (no_chainE (by omega) _)
              · exact absurd h1 (no_leafE (by omega) _)
              · exact absurd h1 (no_ctrE (by omega) _)
              · rcases spec.srchQ_shape _ l' tr' q hq_s with ⟨idx', height', salt', ab', hi', hh', hs', hq', _⟩ | ⟨_, _, _, _, hq'⟩
                · obtain ⟨rfl, htr, _⟩ := huniq l' tr' idx' height' salt' ab' hi' hh' hs' hq'
                  rw [eq_of_heq htr] at hq_s; exact hq_s
                · exact absurd (by rw [hq']; exact htBlock_tag (by decide) : q.2.toNat % 256 = 8) (by omega)
              · exact absurd ⟨_, hq'⟩ hroot_q
            · exact absurd hc (no_ctrColl (by omega) _)
          exact (price_hidden m hE hC).trans (rate_shift_parent l)
    · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
        rw [probEvent_eq_zero fun ω _ h => ?_]
        rcases h with hs | hf | hh | hc
        · exact no_salt (by omega) ω hs
        · exact no_ftsE (by omega) ω hf
        · rcases hh with h1 | h1 | h1 | h1 | ⟨l', tr', _, hq_s⟩ | ⟨_, _, _, hq'⟩
          · exact no_prfE (by omega) ω h1
          · exact no_chainE (by omega) ω h1
          · exact no_leafE (by omega) ω h1
          · exact no_ctrE (by omega) ω h1
          · rcases spec.srchQ_shape _ l' tr' q hq_s with ⟨idx', height', salt', ab', hi', hh', hs', hq', _⟩ | ⟨_, _, _, _, hq'⟩
            · exact hex ⟨l', tr', idx', height', salt', ab', hi', hh', hs', hq'⟩
            · exact (by omega : q.2.toNat % 256 ≠ 8) (by rw [hq']; exact htBlock_tag (by decide))
          · exact hroot_q ⟨_, hq'⟩
        · exact no_ctrColl (by omega) ω hc
      have hC0 : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
        rw [probEvent_eq_zero fun y _ h => ?_]
        rcases h with hf | hh
        · exact no_ftsC (by omega) ω y hf
        · rcases hh with h1 | h1 | ⟨l', tr', idx', height', salt', ab', _, hi', hh', hs', hq', _, _, _⟩ | ⟨ab', _, hq', _, _, _⟩ | h1 | h1
          · exact no_chainC (by omega) ω y h1
          · exact no_leafC (by omega) ω y h1
          · exact hex ⟨l', tr', idx', height', salt', ab', hi', hh', hs', hq'⟩
          · exact hroot_q ⟨ab', hq'⟩
          · exact no_wordC0 (by omega) ω y h1
          · exact no_wordC1 (by omega) ω y h1
      exact (price_hidden m hE0 hC0).trans (by simp)


private theorem query_tag8 (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) (ht8 : q.2.toNat % 256 = 8) :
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
  rcases Classical.em (∃ (p : Pos) (ctr : Nat) (roots : Node × Node),
      ctr < 2 ^ 24 ∧ q = asQuery (HT.wordBlock p 0 ctr roots)) with hw0 | hw0
  · obtain ⟨p0, ctr0_q, roots0, hctr_lt, hq8⟩ := hw0
    have hnot_up : ∀ (l : Fin 4) (hl : l.val < 3) (p : Pos) (ctr : Nat) (roots : Node × Node),
        q ≠ asQuery (HT.wordBlock p (l.val + 1) ctr roots) := by
      intro l hl p ctr roots hq'
      have hEq := hq'.symm.trans hq8
      unfold HT.wordBlock at hEq
      simp only [show l.val + 1 ≠ 0 by omega, if_false, if_true] at hEq
      have hlt_lf : ∀ (p' : Pos) (l' : Fin 4), HT.leaf p' l'.val < 1024 := leaf_val_lt_1024
      have hbf := htBlock_fields (by decide) (by decide) (show l.val + 1 < 4 by omega) (by decide)
        (lt_of_lt_of_le (tree_lt_treeCount p ⟨l.val + 1, by omega⟩) (treeCount_lt_2p37 _).le)
        (lt_of_lt_of_le (tree_lt_treeCount p0 ⟨0, by decide⟩) (treeCount_lt_2p37 _).le)
        (hlt_lf p ⟨l.val + 1, by omega⟩) (hlt_lf p0 ⟨0, by decide⟩)
        (by decide) (by decide) (by decide) (by decide) (by decide) hctr_lt hEq
      omega
    have huniq0 : ∀ (p : Pos) (ctr : Nat) (roots : Node × Node),
        ctr < 2 ^ 24 → q = asQuery (HT.wordBlock p 0 ctr roots) →
        p = p0 ∧ ctr = ctr0_q ∧ roots = roots0 := by
      intro p ctr roots hct hq'
      have hEq := hq'.symm.trans hq8
      unfold HT.wordBlock at hEq; simp only [if_true] at hEq
      have hlt_lf : ∀ p' : Pos, HT.leaf p' 0 < 1024 := fun p' => by
        have := leaf_lt_N p' ⟨0, by decide⟩; simp [N] at this; omega
      have hbf := htBlock_fields (by decide) (by decide) (by decide) (by decide)
        (lt_of_lt_of_le (tree_lt_treeCount p ⟨0, by decide⟩) (treeCount_lt_2p37 _).le)
        (lt_of_lt_of_le (tree_lt_treeCount p0 ⟨0, by decide⟩) (treeCount_lt_2p37 _).le)
        (hlt_lf p) (hlt_lf p0) (by decide) (by decide) (by decide) (by decide) hct hctr_lt hEq
      have hp_eq : p = p0 := by
        apply Fin.ext
        have h1 : p.val = HT.tree p 0 * N 0 + HT.leaf p 0 := by
          unfold HT.tree HT.leaf HT.span; simp only [Nat.div_one, HT.span, Nat.one_mul]; rw [Nat.mul_comm, Nat.div_add_mod]
        have h2 : p0.val = HT.tree p0 0 * N 0 + HT.leaf p0 0 := by
          unfold HT.tree HT.leaf HT.span; simp only [Nat.div_one, HT.span, Nat.one_mul]; rw [Nat.mul_comm, Nat.div_add_mod]
        rw [h1, h2, hbf.2.2.1, hbf.2.2.2.1]
      exact ⟨hp_eq, hbf.2.2.2.2.2.2.1, Prod.ext hbf.2.2.2.2.2.2.2.1 hbf.2.2.2.2.2.2.2.2.1⟩
    have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN P_WORD (2 ^ 256) := fun ω => by
      cases hcres : (spec.S ω.2.2).ctrRes p0 with
      | none =>
        rw [probEvent_eq_zero fun y _ h => ?_]; exact bot_le
        rcases h with hf | hh
        · exact no_ftsC (by omega) ω y hf
        · rcases hh with h1 | h1 | h1 | h1 | ⟨p, ctr, roots, ctr0, ds, hct, hq', _, hcr, _⟩ | ⟨l, hl, _, p, ctr, roots, _, _, hq', _, _, _⟩
          · exact no_chainC (by omega) ω y h1
          · exact no_leafC (by omega) ω y h1
          · exact no_parC (by omega) ω y h1
          · exact no_rootC (by omega) ω y h1
          · obtain ⟨rfl, _⟩ := huniq0 p ctr roots hct hq'
            rw [hcres] at hcr; cases hcr
          · exact hnot_up l hl p ctr roots hq'
      | some x0 =>
        rcases x0 with ⟨ctr0, ds0⟩
        refine (probEvent_mono fun y _ h => ?_).trans
          (pr_decodeWord_eq ⟨0, by decide⟩ ds0 ((sibLeaf0 (ofIdeal ω.2.2) p0).toNat % CT 0))
        rcases h with hf | hh
        · exact absurd hf (no_ftsC (by omega) ω y)
        · rcases hh with h1 | h1 | h1 | h1 | ⟨p, ctr, roots, ctr0', ds', hct, hq', _, hcr, hdw⟩ | ⟨l, hl, _, p, ctr, roots, _, _, hq', _, _, _⟩
          · exact absurd h1 (no_chainC (by omega) ω y)
          · exact absurd h1 (no_leafC (by omega) ω y)
          · exact absurd h1 (no_parC (by omega) ω y)
          · exact absurd h1 (no_rootC (by omega) ω y)
          · obtain ⟨rfl, _⟩ := huniq0 p ctr roots hct hq'
            rw [hcres] at hcr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcr)
            exact hdw
          · exact absurd hq' (hnot_up l hl p ctr roots)
    by_cases hp_sd : ∃ d ∈ sd, d.1 = p0
    ·
      cases hcres0 : (spec.S ω0.2.2).ctrRes p0 with
      | none =>
        have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
          rw [probEvent_eq_zero fun ω hω h => ?_]
          have hS : S ω := by
            have hne : Pr[= ω | m] ≠ 0 := by simpa [mem_support_iff] using hω
            unfold m at hne; rw [S2795.Red.Gen.prob_unif_eq] at hne
            by_contra hns; rw [if_neg hns] at hne; exact hne rfl
          rcases h with hs | hf | hh | ⟨p, ctr, ctr0', ds', _, hq', _, hcr, _⟩
          · exact no_salt (by omega) ω hs
          · exact no_ftsE (by omega) ω hf
          · rcases hh with h1 | h1 | h1 | ⟨p, i, hnp, hq'⟩ | ⟨l, tr, _, hq_s⟩ | h1
            · exact no_prfE (by omega) ω h1
            · exact no_chainE (by omega) ω h1
            · exact no_leafE (by omega) ω h1
            · obtain ⟨rfl, _⟩ := huniq0 p i.val _ (lt_trans i.isLt (by decide)) hq'
              exact hnp hp_sd
            · rcases spec.srchQ_shape _ l tr q hq_s with ⟨_, _, _, _, _, _, _, hq', _⟩ | ⟨hl, p, ab, _, hq'⟩
              · exact (by omega : q.2.toNat % 256 ≠ 7) (by rw [hq']; exact htBlock_tag (by decide))
              · exact hnot_up l hl p 0 ab hq'
            · exact no_rootE (by omega) ω h1
          · obtain ⟨rfl, _⟩ := huniq0 p ctr.val _ (lt_trans ctr.isLt (by decide)) hq'
            rw [(hS.2.2.2.2.2.2.1 p hp_sd).1, hcres0] at hcr; cases hcr
        exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_word_only)
      | some x0 =>
        rcases x0 with ⟨ctr0, ds0⟩
        by_cases hpost : ∃ (hcr : ctr0_q < CR 0), ctr0 < ctr0_q ∧ roots0 = ftsRoots (ofIdeal ω0.2.2) p0
        · -- Post-winning planted `.ctr p0 ctr0_q`: `HtCollHit` is False (roots = ftsRoots ∧ ctr < CR 0),
          -- and `HtCtrCollHitAt` has `Free` coordinate `c (.ctr p0 ctr0_q)` → `frN P_WORD (2^256) ≤ cmpRate`!
          obtain ⟨hcr, hgt, hrt_eq⟩ := hpost
          have hC0 : ∀ ω, S ω → Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω hω => by
            rw [probEvent_eq_zero fun y _ h => ?_]
            rcases h with hf | hh
            · exact no_ftsC (by omega) ω y hf
            · rcases hh with h1 | h1 | h1 | h1 | ⟨p, ctr, roots, _, _, hct, hq', hne_or, _, _⟩ | ⟨l, hl, _, p, ctr, roots, _, _, hq', _, _, _⟩
              · exact no_chainC (by omega) ω y h1
              · exact no_leafC (by omega) ω y h1
              · exact no_parC (by omega) ω y h1
              · exact no_rootC (by omega) ω y h1
              · obtain ⟨rfl, rfl, rfl⟩ := huniq0 p ctr roots hct hq'
                rcases hne_or with hne | hge
                · exact hne (hrt_eq.trans (seenEq_ftsRoots hω hp_sd).symm)
                · omega
              · exact hnot_up l hl p ctr roots hq'
          have hnew_ctr : asQuery (HT.wordBlock p0 0 ctr0_q (ftsRoots (ofIdeal ω0.2.2) p0)) ∉ askedG := by
            rwa [← hrt_eq, ← hq8]
          have hE : Pr[EarlyBad spec sd q | m] ≤ frN P_WORD (2 ^ 256) := by
            have hF := free_ctr_post spec sd askedG ω0 p0 ⟨ctr0_q, hcr⟩ ctr0 ds0 hp_sd hcres0 hgt hnew_ctr
            have hsib_eq : ∀ ω, S ω → sibLeaf0 (ofIdeal ω.2.2) p0 = sibLeaf0 (ofIdeal ω0.2.2) p0 := fun ω hω => by
              obtain ⟨d, hd, hdp⟩ := hp_sd
              have hpub0 : Pub sd ⟨0, by decide⟩ ⟨HT.tree p0 0, tree_lt_treeCount p0 ⟨0, by decide⟩⟩ :=
                ⟨d, hd, by rw [hdp]⟩
              unfold sibLeaf0 leafVal; simp only [ofIdeal_leaf]
              exact congrArg (reduce merkleRadix) (hω.2.2.2.2.1 _ hpub0)
            have hpr_shift : Pr[fun a : Answer =>
                HT.decodeWord 0 (shiftAns 0 ((sibLeaf0 (ofIdeal ω0.2.2) p0).toNat % CT 0) a) =
                  some (ds0, (sibLeaf0 (ofIdeal ω0.2.2) p0).toNat % CT 0) | ($ᵗ Answer)] ≤
                frN P_WORD (2 ^ 256) := by
              have heq_p : Pr[fun a : Answer =>
                  HT.decodeWord 0 (shiftAns 0 ((sibLeaf0 (ofIdeal ω0.2.2) p0).toNat % CT 0) a) =
                    some (ds0, (sibLeaf0 (ofIdeal ω0.2.2) p0).toNat % CT 0) | ($ᵗ Answer)] =
                  Pr[fun a : Answer =>
                    HT.decodeWord 0 a = some (ds0, (sibLeaf0 (ofIdeal ω0.2.2) p0).toNat % CT 0) | ($ᵗ Answer)] := by
                rw [prob_uniform, prob_uniform]
                congr 2
                exact Nat.card_congr
                  { toFun := fun x => ⟨shiftAns 0 ((sibLeaf0 (ofIdeal ω0.2.2) p0).toNat % CT 0) x.1, x.2⟩
                    invFun := fun y => ⟨shiftAns 0 ((sibLeaf0 (ofIdeal ω0.2.2) p0).toNat % CT 0) y.1, by
                      rw [shiftAns_invol ⟨0, by decide⟩]; exact y.2⟩
                    left_inv := fun x => Subtype.ext (shiftAns_invol ⟨0, by decide⟩ _ x.1)
                    right_inv := fun y => Subtype.ext (shiftAns_invol ⟨0, by decide⟩ _ y.1) }
              rw [heq_p]
              exact pr_decodeWord_eq ⟨0, by decide⟩ ds0 _
            refine (probEvent_mono fun ω hω h => ?_).trans (hF.prob_le h0 hpr_shift)
            have hS : S ω := by
              have hne : Pr[= ω | m] ≠ 0 := by simpa [mem_support_iff] using hω
              unfold m at hne; rw [S2795.Red.Gen.prob_unif_eq] at hne
              by_contra hns; rw [if_neg hns] at hne; exact hne rfl
            rcases h with hs | hf | hh | ⟨p, ctr, ctr0', ds', _, hq', _, hcr', hdw⟩
            · exact absurd hs (no_salt (by omega) ω)
            · exact absurd hf (no_ftsE (by omega) ω)
            · rcases hh with h1 | h1 | h1 | ⟨p, i, hnp, hq'⟩ | ⟨l, tr, _, hq_s⟩ | h1
              · exact absurd h1 (no_prfE (by omega) ω)
              · exact absurd h1 (no_chainE (by omega) ω)
              · exact absurd h1 (no_leafE (by omega) ω)
              · obtain ⟨rfl, _⟩ := huniq0 p i.val _ (lt_trans i.isLt (by decide)) hq'
                exact absurd hp_sd hnp
              · rcases spec.srchQ_shape _ l tr q hq_s with ⟨_, _, _, _, _, _, _, hq', _⟩ | ⟨hl, p, ab, _, hq'⟩
                · exact absurd (by rw [hq']; exact htBlock_tag (by decide) : q.2.toNat % 256 = 7) (by omega)
                · exact absurd hq' (hnot_up l hl p 0 ab)
              · exact absurd h1 (no_rootE (by omega) ω)
            · obtain ⟨rfl, hctr_eq, _⟩ := huniq0 p ctr.val _ (lt_trans ctr.isLt (by decide)) hq'
              have hfin_eq : ctr = ⟨ctr0_q, hcr⟩ := Fin.ext hctr_eq
              subst hfin_eq
              rw [(hS.2.2.2.2.2.2.1 p hp_sd).1, hcres0] at hcr'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcr')
              rw [hsib_eq ω hS] at hdw
              simpa only [ofIdeal_ctr] using hdw
          -- Combine `hE` with `hC0` (note `hC0` holds on `support m`!):
          have hcall_le : Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 | call Answer m] ≤
              Pr[EarlyBad spec sd q | m] := by
            refine (probEvent_mono fun x hx h => ?_).trans (S2795.Red.Gen.call_snd_le m le_rfl)
            rcases h with h1 | h2
            · exact h1
            · exfalso
              have hx2 : x.2 ∈ support m := by
                unfold call at hx
                simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
                obtain ⟨_, _, _, hm2, heq⟩ := hx
                exact (Prod.mk.inj heq).2 ▸ hm2
              have hS : S x.2 := by
                have hne : Pr[= x.2 | m] ≠ 0 := by simpa [mem_support_iff] using hx2
                unfold m at hne; rw [S2795.Red.Gen.prob_unif_eq] at hne
                by_contra hns; rw [if_neg hns] at hne; exact hne rfl
              have hz := hC0 x.2 hS
              rw [le_zero_iff] at hz
              have hpos : Pr[fun y => CollBad spec q x.2 y | ($ᵗ Answer)] ≠ 0 := by
                intro hz'
                have h1 := probEvent_eq_zero_iff.1 hz' x.1 (by simp)
                exact h1 h2
              exact hpos hz
          exact (hcall_le.trans hE).trans rate_word_only
        · -- Not post-winning: `EarlyBad` is False on `S`, only `CollBad ≤ frN P_WORD (2^256)`!
          have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
            rw [probEvent_eq_zero fun ω hω h => ?_]
            have hS : S ω := by
              have hne : Pr[= ω | m] ≠ 0 := by simpa [mem_support_iff] using hω
              unfold m at hne; rw [S2795.Red.Gen.prob_unif_eq] at hne
              by_contra hns; rw [if_neg hns] at hne; exact hne rfl
            rcases h with hs | hf | hh | ⟨p, ctr, ctr0', ds', hgt', hq', _, hcr', _⟩
            · exact no_salt (by omega) ω hs
            · exact no_ftsE (by omega) ω hf
            · rcases hh with h1 | h1 | h1 | ⟨p, i, hnp, hq'⟩ | ⟨l, tr, _, hq_s⟩ | h1
              · exact no_prfE (by omega) ω h1
              · exact no_chainE (by omega) ω h1
              · exact no_leafE (by omega) ω h1
              · obtain ⟨rfl, _⟩ := huniq0 p i.val _ (lt_trans i.isLt (by decide)) hq'
                exact hnp hp_sd
              · rcases spec.srchQ_shape _ l tr q hq_s with ⟨_, _, _, _, _, _, _, hq', _⟩ | ⟨hl, p, ab, _, hq'⟩
                · exact (by omega : q.2.toNat % 256 ≠ 7) (by rw [hq']; exact htBlock_tag (by decide))
                · exact hnot_up l hl p 0 ab hq'
              · exact no_rootE (by omega) ω h1
            · obtain ⟨rfl, hce, hre⟩ := huniq0 p ctr.val _ (lt_trans ctr.isLt (by decide)) hq'
              rw [(hS.2.2.2.2.2.2.1 p hp_sd).1, hcres0] at hcr'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcr')
              exact hpost ⟨hce ▸ ctr.isLt, hce ▸ hgt', hre.symm.trans (seenEq_ftsRoots hS hp_sd)⟩
          exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_word_only)
    · -- `p0` NOT signed: `CollBad` is False, and `EarlyBad` needs BOTH `ftsRoots` (2 hidden `merkleRadix` nodes)!
      have hno_out : ∀ i : Fin (width 0), ¬ OutExposedFts sd (.mrg p0 ⟨48, by decide⟩ i) := by
        intro i ho
        simp only [OutExposedFts, if_true] at ho
        obtain ⟨r, c', hc', _⟩ := ho
        exact hp_sd ⟨(p0, c'), hc', rfl⟩
      let k0 : FtsKey := .mrg p0 ⟨48, by decide⟩ ⟨0, by decide⟩
      let k1 : FtsKey := .mrg p0 ⟨48, by decide⟩ ⟨1, by decide⟩
      have hne_k : k0 ≠ k1 := by intro h; dsimp only [k0, k1] at h; cases h
      have hE : Pr[EarlyBad spec sd q | m] ≤ frN P_MERKLE (2 ^ 256) * frN P_MERKLE (2 ^ 256) := by
        refine (probEvent_mono fun ω _ h => ?_).trans
          ((free_fts_pair spec sd askedG ω0 k0 k1 hne_k (hno_out ⟨0, by decide⟩) (hno_out ⟨1, by decide⟩)
              (fun _ _ h => by dsimp only [k0] at h; cases h) (fun _ _ h => by dsimp only [k1] at h; cases h)).pair_le h0
            (pr_reduce_eq merkleRadix merkleRadix_pos merkleRadix_le roots0.1)
            (pr_reduce_eq merkleRadix merkleRadix_pos merkleRadix_le roots0.2))
        rcases h with hs | hf | hh | ⟨p, ctr, _, _, _, hq', hp', _, _⟩
        · exact absurd hs (no_salt (by omega) ω)
        · exact absurd hf (no_ftsE (by omega) ω)
        · rcases hh with h1 | h1 | h1 | ⟨p, i, _, hq'⟩ | ⟨l, tr, _, hq_s⟩ | h1
          · exact absurd h1 (no_prfE (by omega) ω)
          · exact absurd h1 (no_chainE (by omega) ω)
          · exact absurd h1 (no_leafE (by omega) ω)
          · obtain ⟨rfl, _, hrt⟩ := huniq0 p i.val _ (lt_trans i.isLt (by decide)) hq'
            have h1 := congrArg Prod.fst hrt
            have h2 := congrArg Prod.snd hrt
            exact ⟨by simpa [ftsRoots, ftsNode, ftsRadix, ofIdeal_fts, k0] using h1,
                   by simpa [ftsRoots, ftsNode, ftsRadix, ofIdeal_fts, k1] using h2⟩
          · rcases spec.srchQ_shape _ l tr q hq_s with ⟨_, _, _, _, _, _, _, hq', _⟩ | ⟨hl, p, ab, _, hq'⟩
            · exact absurd (by rw [hq']; exact htBlock_tag (by decide) : q.2.toNat % 256 = 7) (by omega)
            · exact absurd hq' (hnot_up l hl p 0 ab)
          · exact absurd h1 (no_rootE (by omega) ω)
        · obtain ⟨rfl, _⟩ := huniq0 p ctr.val _ (lt_trans ctr.isLt (by decide)) hq'
          exact absurd hp' hp_sd
      exact (price_hidden m hE hC).trans rate_word_ctr
  · -- Upper layer tag 8: `l + 1 ∈ {1, 2, 3}`
    rcases Classical.em (∃ (l : Fin 4) (hl : l.val < 3) (p : Pos) (ctr : Nat) (roots : Node × Node),
        q = asQuery (HT.wordBlock p (l.val + 1) ctr roots)) with hw_up | hw_up
    · obtain ⟨l, hl, p0, ctr0_q, roots0, hq8⟩ := hw_up
      set tr : Fin (treeCount l.val) := ⟨HT.tree p0 l.val, tree_lt_treeCount p0 l⟩
      set l1 : Fin 4 := ⟨l.val + 1, by omega⟩
      set lf : LeafIdx := ⟨l1, ⟨HT.tree p0 l1.val, tree_lt_treeCount p0 l1⟩, ⟨HT.leaf p0 l1.val, leaf_lt_N p0 l1⟩⟩
      have huniq_up : ∀ (l' : Fin 4) (hl' : l'.val < 3) (p : Pos) (ctr : Nat) (roots : Node × Node),
          q = asQuery (HT.wordBlock p (l'.val + 1) ctr roots) →
          l' = l ∧ HT.tree p l'.val = tr.val ∧ HT.tree p (l'.val + 1) = HT.tree p0 (l.val + 1) ∧
            HT.leaf p (l'.val + 1) = HT.leaf p0 (l.val + 1) ∧ roots = roots0 := by
        intro l' hl' p ctr roots hq'
        have hEq := hq'.symm.trans hq8
        unfold HT.wordBlock at hEq
        simp only [show l'.val + 1 ≠ 0 by omega, show l.val + 1 ≠ 0 by omega, if_false] at hEq
        have hlt_lf : ∀ (p' : Pos) (l'' : Fin 4), HT.leaf p' l''.val < 1024 := leaf_val_lt_1024
        have hbf := htBlock_fields (by decide) (by decide) (show l'.val + 1 < 4 by omega) (show l.val + 1 < 4 by omega)
          (lt_of_lt_of_le (tree_lt_treeCount p ⟨l'.val + 1, by omega⟩) (treeCount_lt_2p37 _).le)
          (lt_of_lt_of_le (tree_lt_treeCount p0 l1) (treeCount_lt_2p37 _).le)
          (hlt_lf p ⟨l'.val + 1, by omega⟩) (hlt_lf p0 l1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hEq
        have hle : l = l' := Fin.ext (by omega)
        rcases hle with rfl
        refine ⟨rfl, ?_, hbf.2.2.1, hbf.2.2.2.1, Prod.ext hbf.2.2.2.2.2.2.2.1 hbf.2.2.2.2.2.2.2.2.1⟩
        dsimp only [tr]; rw [tree_up_eq p l.val hl, tree_up_eq p0 l.val hl, hbf.2.2.1, hbf.2.2.2.1]
      have hC : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ frN P_WORD (2 ^ 256) := fun ω => by
        cases hwa : wordAt (spec.S ω.2.2) lf with
        | none =>
          rw [probEvent_eq_zero fun y _ h => ?_]; exact bot_le
          rcases h with hf | hh
          · exact no_ftsC (by omega) ω y hf
          · rcases hh with h1 | h1 | h1 | h1 | ⟨p, ctr, roots, _, _, hct, hq', _, _, _⟩ | ⟨l', hl', tr', p, ctr, roots, ds', htr', hq', _, hwa', _⟩
            · exact no_chainC (by omega) ω y h1
            · exact no_leafC (by omega) ω y h1
            · exact no_parC (by omega) ω y h1
            · exact no_rootC (by omega) ω y h1
            · exact hw0 ⟨p, ctr, roots, hct, hq'⟩
            · obtain ⟨hl_eq, _, htr1, hlf1, _⟩ := huniq_up l' hl' p ctr roots hq'
              rcases hl_eq.symm with rfl
              have hlfeq : (⟨⟨l.val + 1, by omega⟩, ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
                  ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ : LeafIdx) = lf :=
                Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext htr1) (Fin.ext hlf1)))
              rw [hlfeq, hwa] at hwa'; cases hwa'
        | some ds =>
          refine (probEvent_mono fun y _ h => ?_).trans
            (pr_decodeWord_eq l1 ds ((sibLeafUp (ofIdeal ω.2.2) l hl tr).toNat % CT l1.val))
          rcases h with hf | hh
          · exact absurd hf (no_ftsC (by omega) ω y)
          · rcases hh with h1 | h1 | h1 | h1 | ⟨p, ctr, roots, _, _, hct, hq', _, _, _⟩ | ⟨l', hl', tr', p, ctr, roots, ds', htr', hq', _, hwa', hdw⟩
            · exact absurd h1 (no_chainC (by omega) ω y)
            · exact absurd h1 (no_leafC (by omega) ω y)
            · exact absurd h1 (no_parC (by omega) ω y)
            · exact absurd h1 (no_rootC (by omega) ω y)
            · exact absurd ⟨p, ctr, roots, hct, hq'⟩ hw0
            · obtain ⟨hl_eq, htr_eq, htr1, hlf1, _⟩ := huniq_up l' hl' p ctr roots hq'
              rcases hl_eq.symm with rfl
              have htr_f : tr' = tr := Fin.ext (htr'.symm.trans htr_eq)
              subst htr_f
              have hlfeq : (⟨⟨l.val + 1, by omega⟩, ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
                  ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ : LeafIdx) = lf :=
                Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext htr1) (Fin.ext hlf1)))
              rw [hlfeq, hwa] at hwa'
              cases Option.some.inj hwa'; exact hdw
      by_cases hpub : Pub sd l tr
      · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
          rw [probEvent_eq_zero fun ω _ h => ?_]
          rcases h with hs | hf | hh | ⟨p, ctr, _, _, _, hq', _, _, _⟩
          · exact no_salt (by omega) ω hs
          · exact no_ftsE (by omega) ω hf
          · rcases hh with h1 | h1 | h1 | ⟨p, i, _, hq'⟩ | ⟨l', tr', hnp', hq_s⟩ | h1
            · exact no_prfE (by omega) ω h1
            · exact no_chainE (by omega) ω h1
            · exact no_leafE (by omega) ω h1
            · exact hw0 ⟨p, i.val, _, lt_trans i.isLt (by decide), hq'⟩
            · rcases spec.srchQ_shape _ l' tr' q hq_s with ⟨_, _, _, _, _, _, _, hq', _⟩ | ⟨hl', p, ab, htr', hq'⟩
              · exact (by omega : q.2.toNat % 256 ≠ 7) (by rw [hq']; exact htBlock_tag (by decide))
              · obtain ⟨rfl, htr_eq, _⟩ := huniq_up l' hl' p 0 ab hq'
                have htr_f : tr' = tr := Fin.ext (htr'.symm.trans htr_eq)
                rw [htr_f] at hnp'; exact hnp' hpub
            · exact no_rootE (by omega) ω h1
          · exact hw0 ⟨p, ctr.val, _, lt_trans ctr.isLt (by decide), hq'⟩
        exact (price_hidden m hE0 hC).trans (by rw [zero_add]; exact rate_word_only)
      · -- Unpublished `(l, tr)`: shift-111 bound on `srchQ l tr`!
        have hq8_0 : q = asQuery (HT.wordBlock p0 (l.val + 1) 0 roots0) := by
          simpa only [HT.wordBlock, Nat.succ_ne_zero, if_false] using hq8
        have hE : Pr[EarlyBad spec sd q | m] ≤ frN (srchCap l.val ^ 2) (2 ^ 222) := by
          refine prob_seenEq_srch_le spec sd askedG ω0 l tr hpub (EarlyBad spec sd q) _ fun ω _ => ?_
          refine (probEvent_mono fun X _ h => ?_).trans
            (spec.srch_nontip_bound ω.2.2 l tr q (.inr ⟨hl, p0, roots0, rfl, hq8_0⟩))
          rcases h with hs | hf | hh | ⟨p, ctr, _, _, _, hq', _, _, _⟩
          · exact absurd hs (no_salt (by omega) _)
          · exact absurd hf (no_ftsE (by omega) _)
          · rcases hh with h1 | h1 | h1 | ⟨p, i, _, hq'⟩ | ⟨l', tr', _, hq_s⟩ | h1
            · exact absurd h1 (no_prfE (by omega) _)
            · exact absurd h1 (no_chainE (by omega) _)
            · exact absurd h1 (no_leafE (by omega) _)
            · exact absurd ⟨p, i.val, _, lt_trans i.isLt (by decide), hq'⟩ hw0
            · rcases spec.srchQ_shape _ l' tr' q hq_s with ⟨_, _, _, _, _, _, _, hq', _⟩ | ⟨hl', p, ab, htr', hq'⟩
              · exact absurd (by rw [hq']; exact htBlock_tag (by decide) : q.2.toNat % 256 = 7) (by omega)
              · obtain ⟨rfl, htr_eq, _⟩ := huniq_up l' hl' p 0 ab hq'
                have htr_f : tr' = tr := Fin.ext (htr'.symm.trans htr_eq)
                rw [htr_f] at hq_s; exact hq_s
            · exact absurd h1 (no_rootE (by omega) _)
          · exact absurd ⟨p, ctr.val, _, lt_trans ctr.isLt (by decide), hq'⟩ hw0
        exact (price_hidden m hE hC).trans (rate_shift_word l hl)
    · have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
        rw [probEvent_eq_zero fun ω _ h => ?_]
        rcases h with hs | hf | hh | ⟨p, ctr, _, _, _, hq', _, _, _⟩
        · exact no_salt (by omega) ω hs
        · exact no_ftsE (by omega) ω hf
        · rcases hh with h1 | h1 | h1 | ⟨p, i, _, hq'⟩ | ⟨l', tr', _, hq_s⟩ | h1
          · exact no_prfE (by omega) ω h1
          · exact no_chainE (by omega) ω h1
          · exact no_leafE (by omega) ω h1
          · exact hw0 ⟨p, i.val, _, lt_trans i.isLt (by decide), hq'⟩
          · rcases spec.srchQ_shape _ l' tr' q hq_s with ⟨_, _, _, _, _, _, _, hq', _⟩ | ⟨hl', p, ab, _, hq'⟩
            · exact (by omega : q.2.toNat % 256 ≠ 7) (by rw [hq']; exact htBlock_tag (by decide))
            · exact hw_up ⟨l', hl', p, 0, ab, hq'⟩
          · exact no_rootE (by omega) ω h1
        · exact hw0 ⟨p, ctr.val, _, lt_trans ctr.isLt (by decide), hq'⟩
      have hC0 : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
        rw [probEvent_eq_zero fun y _ h => ?_]
        rcases h with hf | hh
        · exact no_ftsC (by omega) ω y hf
        · rcases hh with h1 | h1 | h1 | h1 | ⟨p, ctr, roots, _, _, hct, hq', _, _, _⟩ | ⟨l', hl', _, p, ctr, roots, _, _, hq', _, _, _⟩
          · exact no_chainC (by omega) ω y h1
          · exact no_leafC (by omega) ω y h1
          · exact no_parC (by omega) ω y h1
          · exact no_rootC (by omega) ω y h1
          · exact hw0 ⟨p, ctr, roots, hct, hq'⟩
          · exact hw_up ⟨l', hl', p, ctr, roots, hq'⟩
      exact (price_hidden m hE0 hC0).trans (by simp)


private theorem query_tag_other (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) (ht2 : q.2.toNat % 256 ≠ 2) (ht9 : q.2.toNat % 256 ≠ 9) (ht64 : q.2.toNat % 256 ≠ 64) (ht5 : q.2.toNat % 256 ≠ 5) (ht6 : q.2.toNat % 256 ≠ 6) (ht7 : q.2.toNat % 256 ≠ 7) (ht8 : q.2.toNat % 256 ≠ 8) :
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
  have hE0 : Pr[EarlyBad spec sd q | m] ≤ 0 := by
    rw [probEvent_eq_zero fun ω _ h => ?_]
    rcases h with hs | hf | hh | hc
    · exact no_salt ht2 ω hs
    · exact no_ftsE ht64 ω hf
    · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
      · exact no_prfE ht9 ω h1
      · exact no_chainE ht5 ω h1
      · exact no_leafE ht6 ω h1
      · exact no_ctrE ht8 ω h1
      · exact no_srchE ht7 ht8 ω h1
      · exact no_rootE ht7 ω h1
    · exact no_ctrColl ht8 ω hc
  have hC0 : ∀ ω, Pr[fun y => CollBad spec q ω y | ($ᵗ Answer)] ≤ 0 := fun ω => by
    rw [probEvent_eq_zero fun y _ h => ?_]
    rcases h with hf | hh
    · exact no_ftsC ht64 ω y hf
    · rcases hh with h1 | h1 | h1 | h1 | h1 | h1
      · exact no_chainC ht5 ω y h1
      · exact no_leafC ht6 ω y h1
      · exact no_parC ht7 ω y h1
      · exact no_rootC ht7 ω y h1
      · exact no_wordC0 ht8 ω y h1
      · exact no_wordC1 ht8 ω y h1
  exact (price_hidden m hE0 hC0).trans (by simp)


/-- **Main Unified Single-Query Rate Bound (query_step_le_rate)**:
For ANY fixed query q ∉ askedG and ¬ denseFts sd, the combined probability of
EarlyBad ∨ CollBad on a fresh uniform answer y ←  Answer paired with ω ← unif (SeenEq ...)
is at most cmpRate. -/
theorem query_step_le_rate (spec : IdealSpec) (sd : List Digest) (askedG : Finset Query)
    (ω0 : Ω) (q : Query) (hq_new : q ∉ askedG) (hnd : ¬ denseFts sd) :
    Pr[fun x : Answer × Ω => EarlyBad spec sd q x.2 ∨ CollBad spec q x.2 x.1 |
        call Answer (unif (SeenEq spec sd askedG ω0) ⟨ω0, seenEq_refl spec sd askedG ω0⟩)] ≤
      cmpRate := by
  by_cases ht2 : q.2.toNat % 256 = 2
  · exact query_tag2 spec sd askedG ω0 q hq_new hnd ht2
  by_cases ht9 : q.2.toNat % 256 = 9
  · exact query_tag9 spec sd askedG ω0 q hq_new hnd ht9
  by_cases ht64 : q.2.toNat % 256 = 64
  · exact query_tag64 spec sd askedG ω0 q hq_new hnd ht64
  by_cases ht5 : q.2.toNat % 256 = 5
  · exact query_tag5 spec sd askedG ω0 q hq_new hnd ht5
  by_cases ht6 : q.2.toNat % 256 = 6
  · exact query_tag6 spec sd askedG ω0 q hq_new hnd ht6
  by_cases ht7 : q.2.toNat % 256 = 7
  · exact query_tag7 spec sd askedG ω0 q hq_new hnd ht7
  by_cases ht8 : q.2.toNat % 256 = 8
  · exact query_tag8 spec sd askedG ω0 q hq_new hnd ht8
  exact query_tag_other spec sd askedG ω0 q hq_new hnd ht2 ht9 ht64 ht5 ht6 ht7 ht8

end

#print axioms query_step_le_rate

end ShrincsGolfCandidate.Match.Tapered.Comparison
