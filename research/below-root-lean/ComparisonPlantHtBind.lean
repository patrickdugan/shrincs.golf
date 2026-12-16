import ComparisonPlantParents

/-!
# Planted Oracle HtBindProps (ComparisonPlantHtBind.lean)

Discharges HtBindProps seed c (plantHtSpec c) (fun l tr => (srchRun c l tr).2) (plantH seed c g)
so ht_binding applies directly to plantH seed c g.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (Tr Ctx VT Judge agree PairGood merkleNodeOf searchM fullU)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795 (SKIP_K)
open ShrincsGolfCandidate.S2795.Scheme (order hQuery evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery asked_pure)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape searchM fullU leafList srchCap srchVal encode packHT packFts

section

private theorem searchSkipM_ok {β : Type} (h : Hash) (inp : Nat → Query)
    (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel ctr k c0 v, evalWithAnswerFn h (searchSkipM inp dec ok fuel ctr k) = some (c0, v) →
      ok v = true
  | 0, _, _, _, _, e => by cases e
  | fuel + 1, ctr, k, c0, v, e => by
    rw [searchSkipM.eq_def, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    cases hd : dec (h (inp ctr)) with
    | none => rw [hd] at e; exact searchSkipM_ok h inp dec ok fuel (ctr + 1) k c0 v e
    | some u =>
      rw [hd] at e; dsimp only at e
      by_cases hok : ok u = true
      · rw [if_pos hok, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e
        exact e.2 ▸ hok
      · rw [if_neg hok] at e
        cases k with
        | zero => cases e
        | succ k => exact searchSkipM_ok h inp dec ok fuel (ctr + 1) k c0 v e

private theorem searchSkipM_ge {β : Type} (h : Hash) (inp : Nat → Query)
    (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel start k c0 v, evalWithAnswerFn h (searchSkipM inp dec ok fuel start k) = some (c0, v) →
      start ≤ c0
  | 0, _, _, _, _, e => by cases e
  | fuel + 1, start, k, c0, v, e => by
    rw [searchSkipM.eq_def, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    cases hd : dec (h (inp start)) with
    | none =>
      rw [hd] at e
      have := searchSkipM_ge h inp dec ok fuel (start + 1) k c0 v e; omega
    | some u =>
      rw [hd] at e; dsimp only at e
      by_cases hok : ok u = true
      · rw [if_pos hok, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e; omega
      · rw [if_neg hok] at e
        cases k with
        | zero => cases e
        | succ k' =>
          have := searchSkipM_ge h inp dec ok fuel (start + 1) k' c0 v e; omega

private theorem searchSkipM_asked_gt {β : Type} (h : Hash) (inp : Nat → Query)
    (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel start k c0 v,
      evalWithAnswerFn h (searchSkipM inp dec ok fuel start k) = some (c0, v) →
      c0 - start < (asked h (searchSkipM inp dec ok fuel start k)).length
  | 0, _, _, _, _, e => by cases e
  | fuel + 1, start, k, c0, v, e => by
    rw [searchSkipM.eq_def, asked_bind, asked_hQuery, List.singleton_append, List.length_cons]
    rw [searchSkipM.eq_def, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rw [evalWithAnswerFn_hQuery]
    cases hd : dec (h (inp start)) with
    | none =>
      rw [hd] at e; dsimp only at e ⊢
      have ih := searchSkipM_asked_gt h inp dec ok fuel (start + 1) k c0 v e
      have hge := searchSkipM_ge h inp dec ok fuel (start + 1) k c0 v e
      omega
    | some u =>
      rw [hd] at e; dsimp only at e ⊢
      by_cases hok : ok u = true
      · rw [if_pos hok, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e
        omega
      · rw [if_neg hok] at e ⊢
        cases k with
        | zero => cases e
        | succ k' =>
          dsimp only at e ⊢
          have ih := searchSkipM_asked_gt h inp dec ok fuel (start + 1) k' c0 v e
          have hge := searchSkipM_ge h inp dec ok fuel (start + 1) k' c0 v e
          omega

theorem plant_word_valid (seed : Seed) (c : HTab) (g : Hash) (lf : LeafIdx) (ds : List Nat)
    (h : wordAt (plantHtSpec c) lf = some ds) : HT.validDigits lf.1.val ds = true := by
  unfold wordAt at h
  by_cases h0 : lf.1.val = 0
  · rw [dif_pos h0, Option.map_eq_some_iff] at h
    obtain ⟨⟨ctr0, ds'⟩, hctr, rfl⟩ := h
    dsimp only [plantHtSpec] at hctr
    have hev := eval_counterM_plant seed c g (posOf lf.1 lf.2.1 lf.2.2)
    rw [hctr] at hev
    rw [h0]
    exact searchSkipM_ok (plantH seed c g) _ _ _ _ _ _ _ _ hev
  · rw [dif_neg h0, Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ys⟩, hst, rfl⟩ := h
    let l' : Fin 4 := ⟨lf.1.val - 1, by omega⟩
    have hl' : l'.val < 3 := by dsimp only [l']; have := lf.1.isLt; omega
    have hdl : DigitsLt l'.val [] := by
      intro i; simp only [List.getD_nil]
      have hlc : l'.val = 0 ∨ l'.val = 1 ∨ l'.val = 2 := by omega
      rcases hlc with h | h | h <;> rw [h] <;> decide
    have hev := eval_signTreeM_plant seed c g (posOf lf.1 lf.2.1 lf.2.2) l' hl' [] hdl
    dsimp only [plantHtSpec] at hst
    rw [hst] at hev
    unfold signTreeM at hev; dsimp only at hev
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hev
    generalize eq : evalWithAnswerFn (plantH seed c g) (fullU ..) = out at hev
    cases out with
    | none => cases hev
    | some q =>
      obtain ⟨-, zs, hy, hok⟩ := SearchProof.up_good (plantH seed c g) _ _ _ _ q eq
      dsimp only at hev
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_ask, hy,
        Option.getD_some, Option.some.injEq, Prod.mk.injEq] at hev
      have hl_eq : l'.val + 1 = lf.1.val := by dsimp only [l']; omega
      rw [← hl_eq]; exact hev.2 ▸ hok

private theorem plant_srch_twin (seed : Seed) (c : HTab) (g : Hash)
    (l : Fin 4) (tr : Fin (treeCount l.val)) (pair : VT × VT)
    (idx height salt1 salt2 : Nat) (ab1 ab2 : Node × Node)
    (hval : srchVal c l tr = some pair) (hidx : idx < 1024) (hht : height < ht l.val - 1)
    (hs1 : salt1 < 128) (hs2 : salt2 < 128)
    (hm1 : asQuery (HT.parent l.val tr.val idx height salt1 ab1) ∈ (srchRun c l tr).2)
    (hm2 : asQuery (HT.parent l.val tr.val idx height salt2 ab2) ∈ (srchRun c l tr).2)
    (he1 : HT.parentNode (hBlk (plantH seed c g) (HT.parent l.val tr.val idx height salt1 ab1)) =
      parentTarget pair l height idx)
    (he2 : HT.parentNode (hBlk (plantH seed c g) (HT.parent l.val tr.val idx height salt2 ab2)) =
      parentTarget pair l height idx) :
    salt1 = salt2 ∧ ab1 = ab2 := by
  let h := plantH seed c g
  let p0 := posOf l tr ⟨0, N_pos l⟩
  have htr0 : HT.tree p0 l.val = tr.val := tree_posOf l tr ⟨0, N_pos l⟩
  have hht10 : ht l.val ≤ 10 := treeShape_ht l
  have hfits : Fits (treeShape l.val) (ht l.val) := treeShape_fits l
  have hAt : ∀ salt ab, salt < 128 →
      asQuery (HT.parent l.val tr.val idx height salt ab) ∈ (srchRun c l tr).2 →
      At (treeShape l.val) (ht l.val) 0 (height + 1) idx salt ∧
      asQuery (HT.parent l.val tr.val idx height salt ab) =
        (context p0 l.val (leafList c l tr)).ask (height + 1) idx salt ab.1 ab.2 := by
    intro salt ab hsalt hm
    rcases (srchRun_props c l tr).2.2 _ hm with
      ⟨j, i', n', a', b', hat, _, hj1, hj2, hi', hn', hq⟩ | ⟨hl', a', b', hq⟩
    · have hblk := asQuery_inj hq
      obtain ⟨him, hhm, hsm, habm⟩ := parent_block_decode (l := l) (tr := tr)
        hidx (by omega) hsalt hi' (by omega) hn' hblk
      have hj_eq : j = height + 1 := by omega
      subst hj_eq; subst hsm; subst him
      refine ⟨hat, ?_⟩
      rw [hq]; simp only [context, htr0, Nat.add_sub_cancel, ← habm]
    · have ht7 : (asQuery (HT.parent l.val tr.val idx height salt ab)).2.toNat % 256 = 7 := by
        unfold HT.parent HT.block asQuery; dsimp only
        rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega
      have ht8 : (asQuery (HT.wordBlock (posOf l tr ⟨0, N_pos l⟩) (l.val + 1) 0 (a', b'))).2.toNat % 256 = 8 := by
        unfold HT.wordBlock HT.block asQuery; dsimp only
        rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega
      rw [hq] at ht7; omega
  obtain ⟨hat1, hq1⟩ := hAt salt1 ab1 hs1 hm1
  obtain ⟨hat2, hq2⟩ := hAt salt2 ab2 hs2 hm2
  unfold parentTarget at he1 he2; dsimp only at he1 he2
  rw [vtDnAt_eq_dnAt] at he1 he2
  have hd_eq : ht l.val - 2 - height = ht l.val - 1 - (height + 1) := by omega
  rw [hd_eq] at he1 he2
  obtain ⟨b, tl, tr', hsh⟩ := treeShape_join l
  by_cases hl : l.val < 3
  · rw [if_pos hl] at hsh
    obtain ⟨hev, hask⟩ := eval_fullU_plant seed c g p0 l hl
    have htr_fin : (⟨HT.tree p0 l.val, tree_lt_treeCount p0 l⟩ : Fin (treeCount l.val)) = tr := Fin.ext htr0
    rw [htr_fin, hval, hsh] at hev; rw [htr_fin, hsh] at hask
    have hup_ask : ∀ (salt : Nat) (ab : Node × Node),
        (up (context p0 l.val (leafList c l tr)) p0 l.val).ask (height + 1) idx salt ab.1 ab.2 =
          (context p0 l.val (leafList c l tr)).ask (height + 1) idx salt ab.1 ab.2 := by
      intro salt ab; simp [up, Nat.ne_of_lt (show height + 1 < ht l.val by omega)]
    have ht := fullU_twin h (up (context p0 l.val (leafList c l tr)) p0 l.val)
      (judge (l.val + 1) ((sibLeafUp c l hl tr).toNat % CT (l.val + 1))) b (mT l.val) tl tr' (ht l.val)
      (by have := Budget.up_inj p0 l.val hl (leafList c l tr); rwa [hsh] at this)
      (by rwa [hsh] at hfits) pair hev (height + 1) idx salt1 salt2 ab1.1 ab2.1 ab1.2 ab2.2
      (by omega) (by rwa [← hsh]) (by rwa [← hsh])
      (by rw [hask, hup_ask, ← hq1]; exact hm1) (by rw [hask, hup_ask, ← hq2]; exact hm2)
      (by rw [hup_ask, ← hq1]; exact he1) (by rw [hup_ask, ← hq2]; exact he2)
    exact ⟨ht.1, Prod.ext ht.2.1 ht.2.2⟩
  · have hl3 : l.val = 3 := by have := l.isLt; omega
    have hev := eval_searchM_ge3_plant seed c g l tr hl
    have hask := asked_searchM_ge3_plant seed c g l tr hl
    rw [hval, ← hl3] at hev; rw [← hl3] at hask
    have ht := search2_twin h (context p0 l.val (leafList c l tr)) (treeShape l.val) (ht l.val)
      (by have hinj := Budget.context_inj p0 3 (by decide) (leafList c l tr); rwa [← hl3] at hinj)
      hfits pair hev (height + 1) idx salt1 salt2 ab1.1 ab2.1 ab1.2 ab2.2
      (by omega) hat1 hat2
      (by rw [hask, ← hq1]; exact hm1) (by rw [hask, ← hq2]; exact hm2)
      (by rw [← hq1]; exact he1) (by rw [← hq2]; exact he2)
    exact ⟨ht.1, Prod.ext ht.2.1 ht.2.2⟩

private theorem decodeWord_of_judge_false {l target : Nat} {a : Answer} {xs : List Nat}
    (hfalse : (judge l target).ok a = false) :
    HT.decodeWord l a ≠ some (xs, target) := by
  intro hdec
  unfold HT.decodeWord at hdec
  dsimp only at hdec
  split at hdec
  · rename_i hlt
    split at hdec
    · rename_i hval
      obtain ⟨rfl, htgt⟩ := Prod.mk.inj (Option.some.inj hdec)
      have hhit : hit l target a = some (HT.unrank (w l) (L l) (V l) (a.toNat % 2 ^ 144 % NX l)) := by
        unfold hit; dsimp only; rw [if_pos ⟨hlt, htgt⟩]
      simp only [judge, hhit, Option.any_some, hval] at hfalse
      cases hfalse
    · cases hdec
  · cases hdec

private theorem plant_srch_rejected (seed : Seed) (c : HTab) (g : Hash)
    (l : Fin 4) (hl : l.val < 3) (tr : Fin (treeCount l.val)) (p : Pos)
    (ctr : Nat) (roots : Node × Node) (pair : VT × VT) (xs : List Nat)
    (htr : HT.tree p l.val = tr.val) (hval : srchVal c l tr = some pair)
    (hne : roots ≠ nodes pair)
    (hmem : asQuery (HT.wordBlock p (l.val + 1) ctr roots) ∈ (srchRun c l tr).2) :
    HT.decodeWord (l.val + 1) (hBlk (plantH seed c g) (HT.wordBlock p (l.val + 1) ctr roots)) ≠
      some (xs, (sibLeafUp c l hl tr).toNat % CT (l.val + 1)) := by
  have hwb0 : HT.wordBlock p (l.val + 1) ctr roots = HT.wordBlock p (l.val + 1) 0 roots := by
    simp [HT.wordBlock]
  rw [hwb0] at hmem ⊢
  obtain ⟨b, tl, tr', hsh⟩ := treeShape_join l
  rw [if_pos hl] at hsh
  obtain ⟨hev, hask⟩ := eval_fullU_plant seed c g p l hl
  have htr_fin : (⟨HT.tree p l.val, tree_lt_treeCount p l⟩ : Fin (treeCount l.val)) = tr := Fin.ext htr
  rw [htr_fin, hval, hsh] at hev; rw [htr_fin, hsh] at hask
  have hq_eq : (up (context p l.val (leafList c l tr)) p l.val).ask (ht l.val) 0 0 roots.1 roots.2 =
      asQuery (HT.wordBlock p (l.val + 1) 0 roots) := by simp [up]
  have hrej := fullU_rejected (plantH seed c g) (up (context p l.val (leafList c l tr)) p l.val)
    (judge (l.val + 1) ((sibLeafUp c l hl tr).toNat % CT (l.val + 1))) b (mT l.val) tl tr' (ht l.val)
    (by have := Budget.up_inj p l.val hl (leafList c l tr); rwa [hsh] at this)
    (by have := treeShape_fits l; rwa [hsh] at this)
    roots.1 roots.2 (by rw [hask, hq_eq]; exact hmem)
    (fun pr hpr => by rw [hev, Option.some.injEq] at hpr; subst hpr; exact hne.symm)
  rw [hq_eq] at hrej
  exact decodeWord_of_judge_false hrej

private theorem plant_ctr_rejected (seed : Seed) (c : HTab) (g : Hash)
    (p : Pos) (ctr ctr0 : Nat) (ds xs : List Nat)
    (hctr : ctrRes c p = some (ctr0, ds)) (hlt : ctr < ctr0) :
    HT.decodeWord 0 (hBlk (plantH seed c g) (HT.wordBlock p 0 ctr (ftsRoots c p))) ≠
      some (xs, (sibLeaf0 c p).toNat % CT 0) := by
  have hev := eval_counterM_plant seed c g p
  rw [hctr] at hev
  unfold counterM at hev
  have hlen : ctr0 < (asked (plantH seed c g)
      (searchSkipM (fun i => asQuery (HT.wordBlock p 0 i (ftsRoots c p)))
        (hit 0 ((sibLeaf0 c p).toNat % CT 0)) (HT.validDigits 0) (CR 0) 0 SKIP_K)).length := by
    have := searchSkipM_asked_gt (plantH seed c g) _ _ _ (CR 0) 0 SKIP_K ctr0 ds hev
    simpa only [Nat.sub_zero] using this
  apply decodeWord_of_judge_false
  unfold judge; dsimp only
  cases hhit : hit 0 ((sibLeaf0 c p).toNat % CT 0)
      (hBlk (plantH seed c g) (HT.wordBlock p 0 ctr (ftsRoots c p))) with
  | none => rfl
  | some u =>
    simp only [Option.any_some]
    exact searchSkipM_rejected (plantH seed c g)
      (fun i => asQuery (HT.wordBlock p 0 i (ftsRoots c p)))
      (hit 0 ((sibLeaf0 c p).toNat % CT 0)) (HT.validDigits 0) (CR 0) 0 SKIP_K
      ctr (lt_trans hlt hlen)
      (fun c' v' he' => by rw [hev, Option.some.injEq, Prod.mk.injEq] at he'; omega)
      u (by rw [Nat.zero_add]; exact hhit)

private theorem plant_signTree_word_eq (c : HTab) (p : Pos) (l : Fin 4) (hl : l.val < 3)
    (ds : List Nat) (o : OpenLayer) (ys : List Nat)
    (h : signTreeOf c p l hl ds = some (o, ys)) :
    wordAt (plantHtSpec c) ⟨⟨l.val + 1, by omega⟩,
      ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
      ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ = some ys := by
  let l1 : Fin 4 := ⟨l.val + 1, by omega⟩
  let lf : LeafIdx := ⟨l1, ⟨HT.tree p l1.val, tree_lt_treeCount p l1⟩, ⟨HT.leaf p l1.val, leaf_lt_N p l1⟩⟩
  have htr_pos : HT.tree (posOf l1 lf.2.1 lf.2.2) l.val = HT.tree p l.val := by
    rw [tree_up_eq _ l.val hl, tree_up_eq p l.val hl, tree_posOf, leaf_posOf]
  unfold wordAt
  rw [dif_neg (by dsimp only [lf, l1]; omega)]
  dsimp only [plantHtSpec]
  have hcongr : ∀ (l' : Fin 4) (hl' : l'.val < 3), l' = l →
      (signTreeOf c (posOf lf.1 lf.2.1 lf.2.2) l' hl' []).map Prod.snd = some ys := by
    intro l' hl' heq; subst heq
    unfold signTreeOf at h ⊢
    dsimp only at h ⊢
    have htr_fin : (⟨HT.tree (posOf lf.1 lf.2.1 lf.2.2) l'.val, tree_lt_treeCount _ l'⟩ : Fin (treeCount l'.val)) =
        ⟨HT.tree p l'.val, tree_lt_treeCount p l'⟩ := Fin.ext htr_pos
    rw [htr_fin]
    cases hval : srchVal c l' ⟨HT.tree p l'.val, tree_lt_treeCount p l'⟩ with
    | none => rw [hval] at h; cases h
    | some q =>
      rw [hval] at h
      dsimp only at h ⊢
      have hwb_eq : HT.wordBlock (posOf lf.1 lf.2.1 lf.2.2) (l'.val + 1) 0 (nodes q) =
          HT.wordBlock p (l'.val + 1) 0 (nodes q) := by
        unfold HT.wordBlock; rw [tree_posOf, leaf_posOf]
      rw [hwb_eq]
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
  exact hcongr ⟨lf.1.val - 1, by dsimp only [lf, l1]; omega⟩ _ (Fin.ext (by dsimp only [lf, l1]; omega))

/-! ### 5. Honest Packed Layers (`honest_pack_ok`) -/

theorem topStrip_fst_lt {x : Node} (hx : x.toNat < merkleRadix) :
    (topStrip x).1 < THI * 2 ^ TLO := by
  unfold topStrip; dsimp only
  rw [Nat.div_div_eq_div_mul]
  refine Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx ?_)
  have h1 : merkleRadix = (A * 2 ^ 21) * 2 ^ 99 := by
    unfold merkleRadix; rw [Nat.mul_assoc, ← Nat.pow_add]
  have h2 : 2 ^ 19 * HMSG_T * (THI * 2 ^ TLO) = (HMSG_T * THI) * 2 ^ 99 := by
    unfold TLO
    calc 2 ^ 19 * HMSG_T * (THI * 2 ^ 80)
        = (HMSG_T * THI) * (2 ^ 19 * 2 ^ 80) := by ring
      _ = (HMSG_T * THI) * 2 ^ 99 := by rw [← Nat.pow_add]
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem signTreeOf_cuts (c : HTab) (p : Pos) (l : Fin 4) (hl : l.val < 3)
    (ds : List Nat) (oL : OpenLayer) (ys : List Nat)
    (hs : signTreeOf c p l hl ds = some (oL, ys)) (ci : Fin (L l.val)) :
    oL.cuts.getD ci.val 0 =
      chainNode c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
        ci (w l.val - 1 - ds.getD ci.val 0) := by
  unfold signTreeOf at hs; dsimp only at hs
  cases hq : srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ with
  | none => rw [hq] at hs; cases hs
  | some q =>
    rw [hq] at hs
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hs)
    dsimp only
    have hl_lt : HT.leaf p l.val < (leavesOf c p l ds).length := by simp [leavesOf, leaf_lt_N p l]
    rw [List.getD_eq_getElem (leavesOf c p l ds) default hl_lt]
    simp only [leavesOf, List.getElem_ofFn, ↓reduceIte]
    have hL3 : 3 ≤ L l.val := L_ge_3 l
    have hlen : (List.map Chain.cut (leafOf c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩,
        ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩ ds).chains).length = L l.val := by
      simp only [List.length_map, leafOf, List.length_append, List.length_ofFn]; omega
    rw [List.getD_eq_getElem _ 0 (by rw [hlen]; exact ci.isLt), List.getElem_map]
    unfold leafOf; dsimp only
    by_cases hci : ci.val < L l.val - 3
    · rw [List.getElem_append_left (by simp [hci]), List.getElem_ofFn]
      unfold chainOf; dsimp only; rw [if_neg (by omega)]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have hidx_eq : (⟨L l.val - 3 + (ci.val - (L l.val - 3)), by have := ci.isLt; omega⟩ : Fin (L l.val)) = ci :=
        Fin.ext (by dsimp only; omega)
      simp only [List.length_ofFn, hidx_eq]
      unfold chainOf; dsimp only; rw [if_neg (by omega)]

private theorem openTopOf_cuts (c : HTab) (pair3 : VT × VT) (p : Pos) (z : List Nat) (ci : Fin (L 3)) :
    (openTopOf c pair3 p z).cuts.getD ci.val 0 =
      chainNode c ⟨l3, ⟨HT.tree p 3, tree_lt_treeCount p l3⟩, ⟨HT.leaf p 3, leaf_lt_N p l3⟩⟩
        ci (w 3 - 1 - z.getD ci.val 0) := by
  unfold openTopOf; dsimp only
  rw [List.getD_eq_getElem _ 0 (by simp [ci.isLt]), List.getElem_ofFn]
  have htr3 : tr3 = ⟨HT.tree p 3, tree_lt_treeCount p l3⟩ := by
    apply Fin.ext; have h1 := tree_lt_treeCount p l3; change 0 = HT.tree p 3; change HT.tree p 3 < 1 at h1; omega
  rw [htr3]

private theorem srchVal_idx_congr (c : HTab) (l1 l2 : Fin 4)
    (t1 : Fin (treeCount l1.val)) (t2 : Fin (treeCount l2.val))
    (hl : l1 = l2) (ht : HEq t1 t2) :
    srchVal c l1 t1 = srchVal c l2 t2 := by
  subst hl; cases ht; rfl

private theorem topPair_eq_srchVal (c : HTab) : topPair c = srchVal c l3 tr3 := by
  unfold topPair
  exact srchVal_idx_congr c lTop l3 trTop tr3 (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))

private theorem packed_rem0 (p : Pos) (o : Nat → OpenLayer) (hfit : FitsLayers p o) (l : Fin 4) :
    HT.rem0 (packed p o) l.val = (o l.val).sibling.toNat / CT l.val := by
  have hj := (packed_header hfit l.isLt).2
  unfold HT.joinLeaf at hj; dsimp only at hj
  split at hj
  · rename_i hlt
    have hbv := congrArg BitVec.toNat (Option.some.inj hj)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (by decide : merkleRadix ≤ 2 ^ 129))] at hbv
    have hct : 0 < CT l.val := by fin_cases l <;> decide
    have hdm := Nat.div_add_mod (o l.val).sibling.toNat (CT l.val)
    rw [Nat.mul_comm] at hdm
    have hmul : HT.rem0 (packed p o) l.val * CT l.val = (o l.val).sibling.toNat / CT l.val * CT l.val := by omega
    exact Nat.mul_right_cancel hct hmul
  · cases hj

private theorem packed_topField (p : Pos) (o : Nat → OpenLayer) (hfit : FitsLayers p o) :
    (packed p o).2.2.1.val = (topStrip ((o 3).path.getLastD 0)).1 := by
  have hj := packed_top hfit
  unfold HT.joinTop at hj; dsimp only at hj
  split at hj
  · have heq := Option.some.inj hj
    have hts2 : (topStrip ((o 3).path.getLastD 0)).2.val = ((o 3).path.getLastD 0).toNat / 2 ^ 19 % HMSG_T := rfl
    rw [hts2] at heq
    have hdm := Nat.div_add_mod (((o 3).path.getLastD 0).toNat / 2 ^ 19) HMSG_T
    rw [Nat.mul_comm] at hdm
    have hmul : (packed p o).2.2.1.val * HMSG_T =
        ((o 3).path.getLastD 0).toNat / 2 ^ 19 / HMSG_T * HMSG_T := by omega
    exact Nat.mul_right_cancel (by decide : 0 < HMSG_T) hmul
  · cases hj

private theorem plant_word0_ok (seed : Seed) (c : HTab) (g : Hash)
    (p : Pos) (ctr0 : Nat) (ds0 : List Nat) (hctr : ctrRes c p = some (ctr0, ds0)) :
    WordOK (plantH seed c g) seed p 0 ctr0 (ftsRoots c p) ds0 := by
  let h := plantH seed c g
  have hev := eval_counterM_plant seed c g p
  rw [hctr, sibLeaf0_eq_wots seed c g p] at hev
  have hval0 : HT.validDigits 0 ds0 = true := searchSkipM_ok h _ _ _ _ _ _ _ _ hev
  have hhit0 : hit 0 ((Wots.node h seed p 0 (HT.leaf p 0 ^^^ 1)).toNat % CT 0)
      (h (asQuery (HT.wordBlock p 0 ctr0 (ftsRoots c p)))) = some ds0 := by
    have hgo : ∀ {β : Type} (inp : Nat → Query) (dec : Answer → Option β) (ok : β → Bool)
        fuel start k c0 val, evalWithAnswerFn h (searchSkipM inp dec ok fuel start k) = some (c0, val) →
        dec (h (inp c0)) = some val := by
      intro β inp dec ok fuel
      induction fuel with
      | zero => intro _ _ _ _ e; cases e
      | succ f ih =>
        intro start k c0 val e
        rw [searchSkipM.eq_def, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
        cases hd : dec (h (inp start)) with
        | none => rw [hd] at e; exact ih (start + 1) k c0 val e
        | some x =>
          rw [hd] at e; dsimp only at e
          by_cases hok : ok x = true
          · rw [if_pos hok, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e
            rcases e with ⟨rfl, rfl⟩; exact hd
          · rw [if_neg hok] at e
            cases k with
            | zero => cases e
            | succ k' => exact ih (start + 1) k' c0 val e
    exact hgo _ _ _ _ _ _ _ _ hev
  exact ⟨hval0, hit_decode hhit0 hval0⟩

private theorem plant_sign_step (seed : Seed) (c : HTab) (g : Hash)
    (p : Pos) (ctr0 : Nat) (l : Fin 4) (hl : l.val < 3)
    (msg : Node × Node) (ds : List Nat) (oL : OpenLayer) (next : List Nat)
    (hw : WordOK (plantH seed c g) seed p l.val ctr0 msg ds)
    (hst : signTreeOf c p l hl ds = some (oL, next)) :
    ∃ q, LayerWitness (plantH seed c g) seed p l.val ctr0 msg ds oL q ∧
      WordOK (plantH seed c g) seed p (l.val + 1) ctr0 (nodes q) next ∧
      srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ = some q := by
  let h := plantH seed c g
  have hd := valid_digits_lt hw.valid
  have hev := eval_signTreeM_plant seed c g p l hl ds hd
  rw [hst] at hev
  unfold signTreeM at hev; dsimp only at hev
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind,
    Wots.grouped_nodes h seed p l.val l.isLt ds hd] at hev
  have htn := treeNodes_eq_leafList seed c g p l
  obtain ⟨hfu, _⟩ := eval_fullU_plant seed c g p l hl
  rw [htn] at hev
  rw [hfu] at hev
  cases hq : srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ with
  | none => rw [hq] at hev; cases hev
  | some q =>
    rw [hq] at hev hfu
    rw [← htn] at hfu
    obtain ⟨good, ys, hy, hok⟩ := SearchProof.up_good h _ p l.val _ q hfu
    dsimp only at hev
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, ask, evalWithAnswerFn_hQuery, hy,
      Option.getD_some, Option.some.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    refine ⟨q, ⟨hw.valid, hw.word, good, rfl, rfl, ?_, ?_⟩, ⟨hok, ?_⟩, rfl⟩
    · exact Wots.eval_node h seed p l.val l.isLt ds hd (Path.lane_spec p l.isLt).2.2.1
    · exact Wots.self_cuts h seed p l.val hl ds hd
    · have hwb : HT.wordBlock p (l.val + 1) ctr0 (nodes q) = HT.wordBlock p (l.val + 1) 0 (nodes q) := by
        simp [HT.wordBlock]
      rw [hwb, ← sibLeafUp_eq_wots seed c g p l hl]
      exact hit_decode hy hok

private theorem plant_honest_pack_ok (seed : Seed) (c : HTab) (g : Hash)
    (p : Pos) (ctr0 : Nat) (ds0 : List Nat) (a b o2 : OpenLayer)
    (u v z : List Nat) (pair3 : VT × VT)
    (hctr : ctrRes c p = some (ctr0, ds0))
    (hs0 : signTreeOf c p ⟨0, by decide⟩ (by decide) ds0 = some (a, u))
    (hs1 : signTreeOf c p ⟨1, by decide⟩ (by decide) u = some (b, v))
    (hs2 : signTreeOf c p ⟨2, by decide⟩ (by decide) v = some (o2, z))
    (hp3 : srchVal c l3 tr3 = some pair3) :
    let h := plantH seed c g
    let t := packHT p a b o2 (openTopOf c pair3 p z)
    HT.padOK p t = true ∧
    t.2.2.1.val = (topStrip ((topPath p 3 pair3).1.getLastD 0)).1 ∧
    (∀ (l : Fin 4) (pair_l : VT × VT),
      srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ = some pair_l →
      let lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
      let sibLf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩,
        ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩⟩
      let ds_l := match l.val with | 0 => ds0 | 1 => u | 2 => v | _ => z
      let top_t := ((topPath p 3 pair3).1.getLastD 0).toNat / 2 ^ 19
      HT.nonce t l.val = (topPath p l.val pair_l).2 ∧
      HT.rem0 t l.val = (leafVal c sibLf).toNat / CT l.val ∧
      (∀ ci : Fin (L l.val), HT.cut t l.val ci.val = chainNode c lf ci (w l.val - 1 - ds_l.getD ci.val 0)) ∧
      ∃ ref : HonLayerRef c h (fun l' tr' => (srchRun c l' tr').2) p l pair_l,
        ref.t = t ∧ ref.top = top_t ∧ ref.ds = ds_l) := by
  intro h t
  let topT : Top := ⟨leavesOf c ⟨0, by decide⟩ l3 [], pair3⟩
  have hmake : evalWithAnswerFn h (makeTopM seed) = some topT := by
    rw [eval_makeTopM_plant seed c g]; unfold topOf; rw [topPair_eq_srchVal, hp3]; rfl
  have htop_ok : TopOK h seed topT := top_ok h seed hmake
  have hword0 := plant_word0_ok seed c g p ctr0 ds0 hctr
  obtain ⟨q0, hlw0, hw1, hq0⟩ := plant_sign_step seed c g p ctr0 ⟨0, by decide⟩ (by decide) _ ds0 a u hword0 hs0
  obtain ⟨q1, hlw1, hw2, hq1⟩ := plant_sign_step seed c g p ctr0 ⟨1, by decide⟩ (by decide) _ u b v hw1 hs1
  obtain ⟨q2, hlw2, hw3, hq2⟩ := plant_sign_step seed c g p ctr0 ⟨2, by decide⟩ (by decide) _ v o2 z hw2 hs2
  have hopen3 : evalWithAnswerFn h (openTopM topT p z) = openTopOf c pair3 p z :=
    eval_openTopM_of (plant_agreesLeaf seed c g) pair3 p z (valid_digits_lt hw3.valid)
  have hlw3 : LayerWitness h seed p 3 ctr0 (nodes q2) z (openTopOf c pair3 p z) pair3 := by
    rw [← hopen3]; exact open_step h seed p htop_ok ctr0 hw3
  let o := fourLayers a b o2 (openTopOf c pair3 p z)
  have hfit : FitsLayers p o := by
    intro i hi
    have hor : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hor with rfl | rfl | rfl | rfl
    · exact hlw0.fits hi
    · exact hlw1.fits hi
    · exact hlw2.fits hi
    · exact hlw3.fits hi
  have ht_eq : t = packed p o := by simp only [t, packed, o, fourLayers]
  refine ⟨ht_eq ▸ packed_padding hfit, ?_, ?_⟩
  · rw [ht_eq]
    have htf := packed_topField p o hfit
    simp only [o, fourLayers] at htf
    rwa [hlw3.path] at htf
  · intro l pair_l hval_l
    let lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
    let sibLf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩,
      ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩⟩
    let ds_l := match l.val with | 0 => ds0 | 1 => u | 2 => v | _ => z
    have hlw_l : ∃ msg, LayerWitness h seed p l.val ctr0 msg ds_l (o l.val) pair_l := by
      fin_cases l
      · rw [hq0, Option.some.injEq] at hval_l; subst hval_l; exact ⟨_, hlw0⟩
      · rw [hq1, Option.some.injEq] at hval_l; subst hval_l; exact ⟨_, hlw1⟩
      · rw [hq2, Option.some.injEq] at hval_l; subst hval_l; exact ⟨_, hlw2⟩
      · have htr3 : (⟨HT.tree p 3, tree_lt_treeCount p l3⟩ : Fin (treeCount 3)) = tr3 := by
          apply Fin.ext; have h1 := tree_lt_treeCount p l3; change HT.tree p 3 = 0; change HT.tree p 3 < 1 at h1; omega
        rw [htr3, hp3, Option.some.injEq] at hval_l; subst hval_l; exact ⟨_, hlw3⟩
    obtain ⟨msg, hlw⟩ := hlw_l
    have hsib_eq : (o l.val).sibling = leafVal c sibLf :=
      hlw.sibling.trans (wots_node_eq_leafVal seed c g p l ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩)
    have hnonce : HT.nonce t l.val = (topPath p l.val pair_l).2 := by
      rw [ht_eq]; exact (packed_header hfit l.isLt).1.trans hlw.salt
    have hrem0 : HT.rem0 t l.val = (leafVal c sibLf).toNat / CT l.val := by
      rw [ht_eq, ← hsib_eq]; exact packed_rem0 p o hfit l
    have hcut_l : ∀ ci : Fin (L l.val),
        HT.cut t l.val ci.val = chainNode c lf ci (w l.val - 1 - ds_l.getD ci.val 0) := by
      intro ci
      rw [ht_eq, packed_cut hfit l.isLt ci.isLt]
      fin_cases l <;> dsimp only [o, fourLayers, ds_l, lf]
      · exact signTreeOf_cuts c p ⟨0, by decide⟩ (by decide) ds0 a u hs0 ci
      · exact signTreeOf_cuts c p ⟨1, by decide⟩ (by decide) u b v hs1 ci
      · exact signTreeOf_cuts c p ⟨2, by decide⟩ (by decide) v o2 z hs2 ci
      · exact openTopOf_cuts c pair3 p z ci
    have hleaf_eq : HT.leafM (M := Id) (hBlk h) p t l.val ds_l = leafVal c lf := by
      have hout := UpperTree.out_leaf (runOf h) p t l.val ds_l
      rw [tableOf_runOf] at hout
      rw [← hout]
      change evalWithAnswerFn h (HT.leafM ask p t l.val ds_l) = leafVal c lf
      have hcut_w : ∀ ci < L l.val, HT.cut t l.val ci =
          (Wots.openings h p l.val (Wots.coeff h seed p l.val (HT.leaf p l.val)) ds_l).getD ci 0 := by
        intro ci hci; rw [ht_eq]; exact (packed_cut hfit l.isLt hci).trans (congrArg (fun xs => xs.getD ci 0) hlw.cuts)
      exact (Wots.verify_leaf h p l.val _ ds_l hlw.valid t hcut_w).trans
        ((Wots.self_node h seed p l.val l.isLt).symm.trans
          ((congrArg (fun xs => xs.getD (HT.leaf p l.val) 0) (treeNodes_eq_leafList seed c g p l)).trans
            (leafList_getD c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ ⟨HT.leaf p l.val, leaf_lt_N p l⟩)))
    have htop_val : Path.topValue o = ((topPath p 3 pair3).1.getLastD 0).toNat / 2 ^ 19 := by
      unfold Path.topValue; simp only [o, fourLayers]; rw [hlw3.path]
    refine ⟨hnonce, hrem0, hcut_l, mkHonLayerRef seed c g p l pair_l hval_l o hfit ds_l hlw.path hlw.salt hsib_eq (ht_eq ▸ hleaf_eq),
      ht_eq.symm, htop_val, rfl⟩

/-! ### 6. Main Bundled Theorem: `plantHtBindProps` -/

theorem plantHtBindProps (seed : Seed) (c : HTab) (g : Hash) :
    HtBindProps seed c (plantHtSpec c) (fun l tr => (srchRun c l tr).2) (plantH seed c g) where
  agreesHt := plant_agreesHt seed c g
  word_valid := plant_word_valid seed c g
  hon_ref := plant_hon_ref seed c g
  srch_twin := plant_srch_twin seed c g
  srch_rejected := plant_srch_rejected seed c g
  ctr_rejected := plant_ctr_rejected seed c g
  signTree_word_eq := plant_signTree_word_eq c
  honest_pack_ok := plant_honest_pack_ok seed c g

end

#print axioms plantHtBindProps

end ShrincsGolfCandidate.Match.Tapered.Comparison
