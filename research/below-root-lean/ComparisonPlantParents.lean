import ComparisonPlantClimb

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (Tr Ctx VT Judge agree PairGood merkleNodeOf searchM fullU)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Scheme (order)
open ShrincsGolfCandidate.S2795.Red (asked)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape searchM fullU leafList srchCap srchVal encode packHT packFts

noncomputable section

def mkHonLayerRef (seed : Seed) (c : HTab) (g : Hash)
    (p : Pos) (l : Fin 4) (pair : VT × VT)
    (hval : srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ = some pair)
    (o : Nat → OpenLayer) (hfit : FitsLayers p o) (ds : List Nat)
    (hpath_o : (o l.val).path = (topPath p l.val pair).1)
    (hsalt_o : (o l.val).salt = (topPath p l.val pair).2)
    (hsib_o : (o l.val).sibling = leafVal c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩,
      ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩⟩)
    (hleaf_eq : HT.leafM (M := Id) (hBlk (plantH seed c g)) p (packed p o) l.val ds =
      leafVal c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩) :
    HonLayerRef c (plantH seed c g) (fun l' tr' => (srchRun c l' tr').2) p l pair := by
  let h := plantH seed c g
  let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
  let t := packed p o
  let top := Path.topValue o
  let sib := (o l.val).sibling
  have hleaf_eval : evalWithAnswerFn h (HT.leafM ask p t l.val ds) =
      (leafList c l tr).getD (HT.leaf p l.val) 0 := by
    have hout := UpperTree.out_leaf (runOf h) p t l.val ds
    rw [tableOf_runOf] at hout
    change (runOf h).out _ = _
    rw [hout, hleaf_eq]
    exact (leafList_getD c l tr ⟨HT.leaf p l.val, leaf_lt_N p l⟩).symm
  have hsib_list : (o l.val).sibling = (leafList c l tr).getD (HT.leaf p l.val ^^^ 1) 0 := by
    rw [hsib_o]
    exact (leafList_getD c l tr ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩).symm
  have hpath_id : HT.pathM (M := Id) (hBlk h) p t l.val top ds sib = nodes pair := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hgood⟩ := srch_alone_pair seed c g l tr p rfl pair hval
    have hpath_eval : evalWithAnswerFn h (HT.pathM ask p t l.val top ds sib) = nodes pair :=
      Path.path_fwd h p o hfit l.val l.isLt (leafList c l tr) pair hgood hpath_o hsalt_o hsib_list ds hleaf_eval
    have hout := UpperTree.out_path (runOf h) p t l.val top ds sib
    rw [tableOf_runOf] at hout
    exact hout.symm.trans hpath_eval
  have hnonce_eq : HT.nonce t l.val = (topPath p l.val pair).2 :=
    (packed_header hfit l.isLt).1.trans hsalt_o
  refine ⟨t, top, ds, sib, hsib_o, hnonce_eq, hleaf_eq, hpath_id, ?_⟩
  intro idx height salt ab hidx hht hsalt hmem
  obtain ⟨b, tl, tr', La, Lb, hsh, hqs_mem, hAL, hAR, hgood⟩ :=
    srch_alone_pair seed c g l tr p rfl pair hval
  obtain ⟨_, _, _, hplen, hht_eq, hi_lt, _, hbits_all⟩ := Path.lane_spec p l.isLt
  set m := HT.pathLen p l.val - 2
  set kk := HT.shallow p l.val + 1
  set idx0 := HT.index p l.val / 2
  set sTop := idx0.testBit m with hsTop_def
  have hsh' : treeShape l.val = .join b (if l.val < 3 then mT l.val else 1) tl tr' := hsh
  rw [hsh', Path.route_succ, Path.bitsOn, Option.map_eq_some_iff] at hbits_all
  obtain ⟨⟨r0, B0⟩, hbits_sub, hrb0⟩ := hbits_all
  obtain ⟨rfl, hB_eq⟩ := Prod.mk.inj hrb0
  dsimp only at hB_eq
  have hdiv_top : idx0 / 2 ^ m = sTop.toNat := by
    have hb := Path.bit_div idx0 m
    have h0 : idx0 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt hi_lt
    rw [h0, Nat.mul_zero, Nat.zero_add] at hb
    exact hb
  have hhal_top : Alone h (context p l.val (leafList c l tr))
      (if sTop then tr' else tl) (kk + m) sTop.toNat
      (if sTop then Lb else La) (if sTop then pair.2 else pair.1) := by
    have hkm : kk + m = ht l.val - 1 := by omega
    rw [hkm]
    cases sTop <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true]
    · exact hAL
    · exact hAR
  have hopen_eq : topPath p l.val pair =
      (((if sTop then pair.2 else pair.1).path (Path.route m idx0)).1 ++
          [(if sTop then pair.1 else pair.2).val],
       ((if sTop then pair.2 else pair.1).path (Path.route m idx0)).2) := by
    rw [← Path.openPair_eq p pair l.isLt, Path.route_succ]
    simp only [Path.openPair]; rfl
  have hsib_ok : Path.SibOk (fun k' cur => HT.sibling p t l.val (k' - kk) cur) kk m
      ((if sTop then pair.2 else pair.1).path (Path.route m idx0)).1 B0 := by
    intro j hj cur hag
    have hj_slot : j < HT.slotCount p l.val := by
      unfold HT.slotCount; split <;> omega
    have hB_len : B0.length = m := by
      have hlen := congrArg List.length hB_eq
      simp only [List.length_append, List.length_singleton, List.length_map, List.length_range] at hlen
      omega
    have hB_get : B0.getD j 0 = HT.skip p l.val j := by
      have := congrArg (fun xs => xs.getD j 0) hB_eq
      rw [List.getD_append _ _ _ _ (by omega)] at this
      rw [this, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
        List.getElem_map, List.getElem_range]
    have hP_len : ((if sTop then pair.2 else pair.1).path (Path.route m idx0)).1.length = m :=
      (Path.node_fwd h (context p l.val (leafList c l tr)) m _ _ _ _ hhal_top.good (by rwa [← hsTop_def] at hbits_sub) hdiv_top).1
    have hP_get : ((if sTop then pair.2 else pair.1).path (Path.route m idx0)).1.getD j 0 =
        (o l.val).path.getD j 0 := by
      rw [hpath_o, hopen_eq, List.getD_append _ _ _ _ (by omega)]
    rw [hB_get, hP_get] at hag
    dsimp only; rw [hP_get, Nat.add_sub_cancel_left]
    exact packed_sibling hfit l.isLt hj_slot cur (by rw [agree, beq_iff_eq] at hag; exact hag.symm)
  have hr128 : R_nonce l.val ≤ 128 := by fin_cases l <;> decide
  have hspec := alone_climb_spec h p l (leafList c l tr) t idx0 m
    (if sTop then tr' else tl) sTop.toNat (if sTop then Lb else La)
    (if sTop then pair.2 else pair.1) (R_nonce l.val) B0 hr128 hhal_top (by rwa [← hsTop_def] at hbits_sub) hdiv_top hsib_ok
  have hfp_eq : UpperTree.firstParent (hBlk h) p l.val t ds sib =
      HT.parent l.val (HT.tree p l.val) idx0 (HT.shallow p l.val)
        ((if sTop then pair.2 else pair.1).path (Path.route m idx0)).2
        ((context p l.val (leafList c l tr)).lv kk idx0) := by
    unfold UpperTree.firstParent
    dsimp only [sib]
    rw [hnonce_eq, hopen_eq, hleaf_eq, hsib_o]
    have hlo := Path.leaf_order p l.val (leafList c l tr) l.isLt
    rw [leafList_getD c l tr ⟨HT.leaf p l.val, leaf_lt_N p l⟩,
        leafList_getD c l tr ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩] at hlo
    exact congrArg (HT.parent l.val (HT.tree p l.val) idx0 (HT.shallow p l.val) _) hlo
  unfold UpperTree.parents at hmem
  dsimp only at hmem
  rw [hfp_eq, climbQ_eq_upperClimb] at hmem
  obtain ⟨k, salt', ab', hkm, hs128', hbeq, hq_in, hnode_eq⟩ := hspec.2 _ hmem
  have hht10 : ht l.val ≤ 10 := treeShape_ht l
  have hidx_lt : idx0 / 2 ^ k < 1024 := by
    have hpow : 2 ^ (m + 1) ≤ 1024 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show m + 1 ≤ 10 by dsimp only [kk] at hht_eq; omega)).trans (by decide)
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hi_lt hpow)
  have hhh2 : HT.shallow p l.val + k < 32 := by dsimp only [kk] at hht_eq; omega
  obtain ⟨hidx_eq, hheight_eq, _, _⟩ := parent_block_decode (l := l) (tr := tr)
    hidx (by omega) hsalt hidx_lt hhh2 hs128' hbeq
  refine ⟨?_, ?_⟩
  · refine hqs_mem _ ?_
    have hkm_eq : HT.shallow p l.val + 1 + m = ht l.val - 1 := by dsimp only [kk] at hht_eq; omega
    rw [hkm_eq] at hq_in
    generalize sTop = bS at hq_in
    cases bS <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] at hq_in
    · exact List.mem_append_left _ hq_in
    · exact List.mem_append_right _ hq_in
  · dsimp only at hnode_eq
    rw [hnode_eq, hidx_eq, hheight_eq]
    unfold parentTarget; dsimp only
    rw [vtDnAt_eq_dnAt]
    have hd_eq : ht l.val - 2 - (HT.shallow p l.val + k) = m - k := by dsimp only [kk] at hht_eq; omega
    rw [hd_eq]
    have hbit : (idx0 / 2 ^ k) / 2 ^ (m - k) % 2 = sTop.toNat := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show k + (m - k) = m by omega, hdiv_top]
      cases sTop <;> decide
    cases hs : sTop <;> simp only [hs, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at hbit ⊢
    · rw [if_neg (by omega)]
    · rw [if_pos hbit]

/-! ### 3. Dummy `HonLayerRef` (`plant_hon_ref`) -/

private theorem leafM_zero_ds (seed : Seed) (c : HTab) (g : Hash)
    (p : Pos) (l : Fin 4) (t : HTFields)
    (hcut : ∀ ci : Fin (L l.val),
      HT.cut t l.val ci.val =
        chainNode c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩ ci (w l.val - 1)) :
    HT.leafM (M := Id) (hBlk (plantH seed c g)) p t l.val (List.replicate (L l.val) 0) =
      leafVal c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩ := by
  let lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
  have hwalk0 : ∀ es off n (hnb : off + n ≤ L l.val),
      HT.endsM (M := Id) (hBlk (plantH seed c g)) p t l.val es (List.replicate n 0) off =
        List.ofFn fun i : Fin n => chainNode c lf ⟨off + i.val, by dsimp only [lf]; omega⟩ (w l.val - 1) := by
    intro es off n
    induction n generalizing off with
    | zero => intro _; rfl
    | succ n ih =>
      intro hnb
      simp only [List.replicate_succ, HT.endsM, HT.walkM, bind, pure]
      rw [hcut ⟨off, by omega⟩, ih (off + 1) (by omega), List.ofFn_succ]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        exact congrArg (fun x => chainNode c lf x (w l.val - 1)) (Fin.ext (by dsimp only [Fin.val_succ]; omega))
  have hL3 : 3 ≤ L l.val := by fin_cases l <;> decide
  have htake : (List.replicate (L l.val) 0).take (L l.val - 3) = List.replicate (L l.val - 3) 0 := by
    simp
  have hdrop : (List.replicate (L l.val) 0).drop (L l.val - 3) = List.replicate 3 0 := by
    simp [show L l.val - (L l.val - 3) = 3 by omega]
  have habs_eq : (List.ofFn fun i : Fin 3 => chainNode c lf ⟨L l.val - 3 + i.val, by dsimp only [lf]; omega⟩ (w l.val - 1)) =
      absEnds c lf := by
    unfold absEnds
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      unfold chainNode chainEnd
      rw [dif_neg (by dsimp only [lf]; omega)]
  unfold HT.leafM
  simp only [htake, hdrop, bind, pure]
  rw [hwalk0 [] 0 (L l.val - 3) (by omega), hwalk0 _ (L l.val - 3) 3 (by omega), habs_eq]
  have hblk_eq : HT.leafBlock p l.val (absEnds c lf) =
      HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds c lf) := by
    unfold HT.leafBlock; rw [tree_posOf, leaf_posOf]
  rw [hblk_eq]
  exact congrArg (reduce merkleRadix) ((plant_agreesLeaf seed c g).leaf lf)

theorem plant_hon_ref (seed : Seed) (c : HTab) (g : Hash)
    (p : Pos) (l : Fin 4) (pair : VT × VT)
    (hval : srchVal c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ = some pair) :
    Nonempty (HonLayerRef c (plantH seed c g) (fun l' tr' => (srchRun c l' tr').2) p l pair) := by
  let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
  let lf : LeafIdx := ⟨l, tr, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
  let sibLf : LeafIdx := ⟨l, tr, ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hgood⟩ := srch_alone_pair seed c g l tr p rfl pair hval
  obtain ⟨hlen_p, hsalt_p, hnodes_p, _⟩ := Path.honest_pair (plantH seed c g) p l.val l.isLt (leafList c l tr) pair hgood
  let oL : OpenLayer :=
    ⟨leafVal c sibLf, (topPath p l.val pair).1, (topPath p l.val pair).2,
     List.ofFn fun ci : Fin (L l.val) => chainNode c lf ci (w l.val - 1)⟩
  let o : Nat → OpenLayer := fun i =>
    if i = l.val then oL
    else ⟨0, List.replicate (HT.pathLen p i - 1) 0, 0, List.replicate (L i) 0⟩
  have hfit : FitsLayers p o := by
    intro i hi
    by_cases heq : i = l.val
    · subst heq
      simp only [o, if_pos rfl]
      refine ⟨hsalt_p, ?_, hlen_p, hnodes_p, List.length_ofFn, ?_⟩
      · dsimp only [oL]; unfold leafVal reduce; rw [BitVec.toNat_ofNat]
        have hm := Nat.mod_lt (c (.leaf sibLf)).toNat (by decide : 0 < merkleRadix)
        rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hm (by decide : merkleRadix ≤ 2 ^ 129))]
      · intro x hx
        dsimp only [oL] at hx
        obtain ⟨ci, rfl⟩ := List.mem_ofFn.1 hx
        have hw1 : 0 < w l.val - 1 := by fin_cases l <;> decide
        unfold chainNode; rw [dif_neg (by dsimp only [lf]; omega)]
        unfold chainEnd reduce; rw [BitVec.toNat_ofNat]
        have hm := Nat.mod_lt (c (.chain ⟨lf, ci, ⟨w lf.1.val - 2, by dsimp only [lf]; omega⟩⟩)).toNat (by decide : 0 < chainRadix)
        rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hm (by decide : chainRadix ≤ 2 ^ 129))]
    · simp only [o, if_neg heq]
      have hR : 0 < R_nonce i := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      exact ⟨hR, by show (0 : Node).toNat < merkleRadix; decide, List.length_replicate,
        fun x hx => by rw [List.eq_of_mem_replicate hx]; decide,
        List.length_replicate,
        fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
  have hcut : ∀ ci : Fin (L l.val), HT.cut (packed p o) l.val ci.val = chainNode c lf ci (w l.val - 1) := by
    intro ci
    rw [packed_cut hfit l.isLt ci.isLt]
    simp only [o, if_pos rfl, oL]; rw [List.getD_eq_getElem _ _ (by simp [ci.isLt]), List.getElem_ofFn]
  exact ⟨mkHonLayerRef seed c g p l pair hval o hfit (List.replicate (L l.val) 0)
    (by simp [o, oL]) (by simp [o, oL]) (by simp [o, oL, sibLf, tr]) (leafM_zero_ds seed c g p l _ hcut)⟩

end

#print axioms mkHonLayerRef
#print axioms plant_hon_ref

end ShrincsGolfCandidate.Match.Tapered.Comparison
