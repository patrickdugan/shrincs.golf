import ShrincsGolfCandidate.Match.SparseCorrect
import ShrincsGolfCandidate.Match.UnsentSignBase
import ShrincsGolfCandidate.Match.UnsentSignFts
import ShrincsGolfCandidate.Match.Bind

section
/-! # Checkpoints on the planted oracle come entirely from the existing circuit. -/

namespace ShrincsGolfCandidate.S2769.Red.PkACD
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range)

variable {h : Hash} {seed : BitVec 128} {v : CircuitVals}
  (ha : SiteAgrees h v) (hs : TreeStarts h seed v 3 ⟨0, by decide⟩)

def topCache (v : CircuitVals) : Sparse.Cache :=
  (List.range (htN 3)).map fun lf => (List.range (htL 3)).map fun c =>
    Corr.marks fun t => (openedVal v 3 ⟨0, by decide⟩ (List.replicate (htL 3) (42 - t)) lf).getD c 0

include ha hs

theorem opened_top (lf : Fin (htN 3)) (ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW 3 - 1) :
    Corr.opened h seed 3 0 ds lf.val = openedAt v 3 ⟨0, by decide⟩ lf ds := by
  have e := Corr.eval_leaf h seed 3 0 lf.val hd
  rw [Corr.coef, eval_coefsM] at e
  have e' := eval_htLeafM ha 3 ⟨0, by decide⟩ lf (coefsAt h seed 3 0 (lf.val / 12)) ds
    (fun c => (hs lf c).symm) (fun c _ => hd c)
  exact congrArg Prod.snd (e.symm.trans e')

theorem cache_eq : Corr.cache3 h seed = topCache v := by
  unfold Corr.cache3 Corr.slots3 topCache
  refine List.map_congr_left fun lf hl => List.map_congr_left fun c hc => ?_
  have hlf := List.mem_range.mp hl
  have hci := List.mem_range.mp hc
  have get (t : Nat) (ht : t ≤ 42) :
      Corr.cval h seed 3 0 lf c t = (openedVal v 3 ⟨0, by decide⟩ (List.replicate (htL 3) (42 - t)) lf).getD c 0 := by
    let ds := List.replicate (htL 3) (42 - t)
    have hd (i : Nat) : ds.getD i 0 ≤ htW 3 - 1 := by
      change ds.getD i 0 ≤ 42
      by_cases hi : i < ds.length
      · rw [List.getD_eq_getElem _ _ hi, List.getElem_replicate]; omega
      · rw [List.getD_eq_default _ _ (by omega)]; decide
    have e : ds.getD c 0 = 42 - t := by
      rw [List.getD_eq_getElem _ _ (by simpa [ds] using hci), List.getElem_replicate]
    have w : htW 3 - 1 = 42 := rfl
    unfold openedVal
    erw [dif_pos hlf, ← opened_top ha hs ⟨lf, hlf⟩ ds hd, Corr.opened, getD_map_range _ _ hci,
      e, w, show 42 - (42 - t) = t by omega]
  simp only [Corr.marks, get 0 (by decide), get 8 (by decide), get 16 (by decide), get 24 (by decide),
    get 32 (by decide), get 40 (by decide), get 42 (by decide)]

theorem eval_open_top (lf : Fin (htN 3)) (ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW 3 - 1) :
    evalWithAnswerFn h (Sparse.openM lf.val ((topCache v).getD lf.val []) ds) = openedAt v 3 ⟨0, by decide⟩ lf ds := by
  rw [← cache_eq ha hs, Corr.eval_openM h seed lf.val lf.isLt ds]
  exact opened_top ha hs lf ds hd

end ShrincsGolfCandidate.S2769.Red.PkACD

end

/-!
# The signer on the planted hash when three counters are not sent (`UnsentSignTree.lean`): few-time signature, sibling leaves, trees

`signTreeM` in tree `l` fails exactly if the leaf above it has no word.
-/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkACD (SiteAgrees coefsAt eval_coefsM eval_htLeafM eval_htLeavesM leafVal openedVal openedAt leafOut PreOk)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery searchSkipM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (getD_map_range eval_searchSkipM searchV searchV_congr searchV_some)

theorem tops_eq (v : CircuitVals) (pos : PosN) : (List.range (nOwners (posU pos.val) 0)).map (topAt v pos 0) = ownerTops v pos := by
  unfold ownerTops
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < nOwners (posU pos.val) 0 := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_finRange]
  unfold topAt; rw [dif_pos ⟨Nat.succ_pos 14, hi⟩]; rfl

theorem decodeHWotsTarget_ok {l t : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} (h : decodeHWotsTarget l t a = some ds) : WotsOK l ds := by
  unfold decodeHWotsTarget at h
  split at h
  · rename_i v c e
    split_ifs at h
    exact Option.some.inj h ▸ (Bind.decode_spec hl e).1
  · cases h

/-- Every layer: counter 0, and the word of the search in the tree below (layer 0: the few-time top). -/
theorem wordsOf_eq (sr : SrchTab) (raw : CtrTab) (f : WotsLeaf) : wordsOf sr raw f = (wordU (skipOK f.l.val) (stream (sr f.sub)) f).map fun ds => (0, ds) := rfl
theorem wordsOf_zero (sr : SrchTab) (raw : CtrTab) {f : WotsLeaf} (_h : f.l.val = 0) :
    wordsOf sr raw f = (wordU (skipOK f.l.val) (stream (sr f.sub)) f).map fun ds => (0, ds) := rfl
theorem wordsOf_up (sr : SrchTab) (raw : CtrTab) {f : WotsLeaf} (_h : f.l.val ≠ 0) :
    wordsOf sr raw f = (wordU (skipOK f.l.val) (stream (sr f.sub)) f).map fun ds => (0, ds) := rfl

theorem wordsOf_ok {sr : SrchTab} {raw : CtrTab} {f : WotsLeaf} {x : Nat × List Nat} (e : wordsOf sr raw f = some x) :
    WotsOK f.l.val x.2 ∧ startsOf f.l.val x.2 ≤ START_MAX := by
  rw [wordsOf_eq] at e
  obtain ⟨ds, hd, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨h3, _, _, -, -, h2⟩ := wordU_spec ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ hd
  exact ⟨decodeHWotsTarget_ok f.l.isLt h2, (of_decide_eq_true h3).1⟩
theorem words_digit {sr : SrchTab} {raw : CtrTab} {f : WotsLeaf} {x : Nat × List Nat} (hx : wordsOf sr raw f = some x) (c : Nat) : x.2.getD c 0 ≤ htW f.l.val - 1 := by
  have h := (wordsOf_ok hx).1
  by_cases hc : c < x.2.length
  · rw [List.getD_eq_getElem _ _ hc]; have := h.2.1 _ (List.getElem_mem hc); omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

theorem leaves_fst (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (pre : Option Pre) (ds : List Nat) :
    ((List.range (htN l.val)).map (leafOut v l tree pre ds)).map Prod.fst = leafVals v l tree := by rw [PkACD.leafVals_eq, List.map_map]; rfl
theorem leaves_snd (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (pre : Pre) (ds : List Nat) (lf : Fin (htN l.val)) (h : pre.lf ≠ lf.val) :
    (((List.range (htN l.val)).map (leafOut v l tree (some pre) ds)).map Prod.snd).getD lf.val [] = openedAt v l tree lf ds := by
  rw [List.map_map, getD_map_range _ _ lf.isLt]
  have hn : ¬ (some pre).map Pre.lf = some lf.val := fun e => h (Option.some.inj e)
  change (if (some pre).map Pre.lf = some lf.val then [] else openedVal v l tree ds lf.val) = _
  rw [if_neg hn]; unfold openedVal; rw [dif_pos lf.isLt]

/-- What the signer keeps of the top tree. -/
noncomputable def topOf (w : Plant) : Top := ⟨leafVals w.vals 3 ⟨0, by decide⟩, (pairOf (w.sr topTree) topTree).getD default, PkACD.topCache w.vals⟩

section
variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash)

theorem guardStarts (pos : PosN) (sk : SecretKey) : GuardStarts (planted sk (w.tab pa pm raw) base) (skSeedOf sk) (w.tab pa pm raw).vals pos := fun o x => by
  have e := planted_prf sk (w.tab pa pm raw) base (.guard pos o ⟨x.val / 2, by omega⟩)
  change (w.tab pa pm raw (.prf (.guard pos o ⟨x.val / 2, by omega⟩))).extractLsb' _ _ = _
  rw [← e]; rfl

include hpa

/-- The sibling leaf of layer `l`, as the signer keeps it. -/
noncomputable def preOf (w : Plant) (h : Hash) (p : HTPos) (l : Fin 4) : Pre :=
  ⟨p.leafAt l.val ^^^ 1, coefsAt h (skSeedOf w.key) l.val (htTree l.val p.nat) (p.leafAt l.val / 12), labelNode w.vals (.inr (auth0Site (wotsLeafAt l p)))⟩

theorem eval_sib (p : HTPos) (l : Fin 4) (hl : l.val ≠ 3) (t3 : Top) : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (sibM (skSeedOf w.key) t3 p l.val) =
    preOf w (planted w.key (w.tab pa pm raw) base) p l := by
  have hv := PlantU.tab_vals hpa pm raw
  have S := PlantU.sites w.key (w.tab pa pm raw) base
  have hst := PlantU.starts w.key (w.tab pa pm raw) base l (wotsLeafAt l p).tree
  generalize planted w.key (w.tab pa pm raw) base = h at S hst ⊢
  have hf : p.leafAt l.val < htN l.val := (wotsLeafAt l p).leaf.isLt
  have hf' : p.leafAt l.val ^^^ 1 < htN l.val := (sibLeaf l.isLt hf).1
  have hq : (p.leafAt l.val ^^^ 1) / 12 = p.leafAt l.val / 12 := by rw [xor_one]; split_ifs <;> omega
  have hsib := eval_htLeafM S l (wotsLeafAt l p).tree ⟨p.leafAt l.val ^^^ 1, hf'⟩ (coefsAt h (skSeedOf w.key) l.val (htTree l.val p.nat) (p.leafAt l.val / 12)) []
    (fun c => by rw [hst, ← hq]; rfl) (fun _ _ => Nat.zero_le _)
  have hsib' : evalWithAnswerFn h (htLeafM l.val (htTree l.val p.nat) (p.leafAt l.val ^^^ 1) (coefsAt h (skSeedOf w.key) l.val (htTree l.val p.nat) (p.leafAt l.val / 12)) []) = _ := hsib
  unfold sibM preOf
  rw [if_neg hl, evalWithAnswerFn_bind, eval_coefsM, evalWithAnswerFn_bind, hsib', evalWithAnswerFn_pure, hv, auth0Site_eq]
  rfl

attribute [local irreducible] leafVals pairOf in
omit hpa in
theorem eval_sib_top (h : Hash) (p : HTPos) : (evalWithAnswerFn h (sibM (skSeedOf w.key) (topOf w) p 3)).nd = labelNode w.vals (.inr (auth0Site (wotsLeafAt 3 p))) := by
  have etr : (wotsLeafAt 3 p).tree = (⟨0, by decide⟩ : TreeN (3 : Fin 4).val) := Fin.ext (Nat.lt_one_iff.1 (wotsLeafAt 3 p).tree.isLt)
  have et : leafVals w.vals (wotsLeafAt 3 p).l (wotsLeafAt 3 p).tree = (topOf w).nds := congrArg (leafVals w.vals 3) etr
  have e := leafVals_sib w.vals (wotsLeafAt 3 p)
  rw [et] at e
  unfold sibM
  rw [if_pos rfl, evalWithAnswerFn_pure]
  exact e

/-- **Tree `l`, 0 to 2**: it fails exactly if the leaf above it has no word. -/
theorem eval_signTree (p : HTPos) {l : Nat} (hl : l < 3) (ctr : Nat) (up : Pre) (hu : up.nd = labelNode w.vals (.inr (auth0Site (wotsLeafAt ⟨l + 1, by omega⟩ p)))) (ds : List Nat)
    (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base)
        (signTreeM (skSeedOf w.key) p l ctr (preOf w (planted w.key (w.tab pa pm raw) base) p ⟨l, by omega⟩) up ds) =
      match wordsOf w.sr raw (wotsLeafAt ⟨l + 1, by omega⟩ p) with
      | none => .inl (l + 1)
      | some x => .inr (layerOut w (wotsLeafAt ⟨l, by omega⟩ p) (ctr, ds), x.2) := by
  have hv := PlantU.tab_vals hpa pm raw
  have S := PlantU.sites w.key (w.tab pa pm raw) base
  have hst := PlantU.starts w.key (w.tab pa pm raw) base ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree
  have U := PlantU.unsent w.key (w.tab pa pm raw) base (wotsLeafAt ⟨l + 1, by omega⟩ p) (Nat.succ_ne_zero l)
  have V := fun q => PlantU.word w.key (w.tab pa pm raw) base (wotsLeafAt ⟨l + 1, by omega⟩ p) (Nat.succ_ne_zero l) (p := q)
  rw [hv] at S hst U V
  rw [show (w.tab pa pm raw).sr = w.sr from rfl] at U V
  generalize planted w.key (w.tab pa pm raw) base = h at S hst U V ⊢
  have hf : p.leafAt l < htN l := (wotsLeafAt ⟨l, by omega⟩ p).leaf.isLt
  have hf' : p.leafAt l ^^^ 1 < htN l := (sibLeaf (by omega) hf).1
  have hq : (p.leafAt l ^^^ 1) / 12 = p.leafAt l / 12 := by rw [xor_one]; split_ifs <;> omega
  have hL := eval_htLeavesM S (skSeedOf w.key) ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (some (preOf w h p ⟨l, by omega⟩)) ds hst (fun c _ => hd c) (fun q e => by
    obtain rfl := Option.some.inj e
    refine ⟨by unfold preOf; dsimp only; rw [hq]; rfl, ?_⟩
    unfold preOf leafVal; dsimp only; rw [dif_pos hf', auth0Site_eq]; rfl)
  have hL' : evalWithAnswerFn h (htLeavesM (skSeedOf w.key) l (htTree l p.nat) (some (preOf w h p ⟨l, by omega⟩)) ds) = _ := hL
  have h1 := leaves_fst w.vals ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (some (preOf w h p ⟨l, by omega⟩)) ds
  have h2 := leaves_snd w.vals ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (preOf w h p ⟨l, by omega⟩) ds (wotsLeafAt ⟨l, by omega⟩ p).leaf
    (show p.leafAt l ^^^ 1 ≠ p.leafAt l by rw [xor_one]; split_ifs <;> omega)
  have hc : (auth0Strip (l + 1) up.nd).2 = auth0CarryOf w.vals (wotsLeafAt ⟨l + 1, by omega⟩ p) := by rw [hu]; rfl
  have es : pairA (w.sr (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree)) (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree) =
      pairU (skipOK (l + 1)) (stream (w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p).sub)) (wotsLeafAt ⟨l + 1, by omega⟩ p) := by
    rw [← sub_succ p hl]; exact pairA_some (sub_up _)
  have hs := wordU_isSome (wotsLeafAt ⟨l + 1, by omega⟩ p) (stream (w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p).sub))
  have hR := search_real w.vals p hl
  unfold signTreeM
  rw [evalWithAnswerFn_bind, hL', evalWithAnswerFn_bind]
  dsimp only
  generalize (List.range (htN l)).map (leafOut w.vals ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (some (preOf w h p ⟨l, by omega⟩)) ds) = lv at h1 h2 ⊢
  have h2' : (lv.map Prod.snd).getD (p.leafAt l) [] = _ := h2
  rw [h1, hc, hR, h2', show evalWithAnswerFn h (realU (skipOK (l + 1)) w.vals (wotsLeafAt ⟨l + 1, by omega⟩ p)) = _ from U, wordsOf_eq]
  have es' : pairA (w.sr (.ht (wotsLeafAt ⟨l, by omega⟩ p).l (wotsLeafAt ⟨l, by omega⟩ p).tree)) (.ht (wotsLeafAt ⟨l, by omega⟩ p).l (wotsLeafAt ⟨l, by omega⟩ p).tree) =
      pairU (skipOK (wotsLeafAt ⟨l + 1, by omega⟩ p).l.val) (stream (w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p).sub)) (wotsLeafAt ⟨l + 1, by omega⟩ p) := es
  clear es U hL hL' hR h1 h2 h2'
  generalize pairU (skipOK (wotsLeafAt ⟨l + 1, by omega⟩ p).l.val) (stream (w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p).sub)) (wotsLeafAt ⟨l + 1, by omega⟩ p) = z at hs es' V ⊢
  rcases z with _ | q
  · rw [Option.isSome_eq_false_iff.1 hs |> Option.isNone_iff_eq_none.1]; rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have V' := V q rfl
    rw [hx] at V' ⊢
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have V'' : decodeHWotsTarget (l + 1) (auth0CarryOf w.vals (wotsLeafAt ⟨l + 1, by omega⟩ p)) (h (wireHWots (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) 0 q.1.val q.2.val)) = some x := V'
    rw [V'']
    unfold layerOut
    dsimp only
    rw [es', if_neg (show ¬ (wotsLeafAt ⟨l, by omega⟩ p).l.val = 3 from fun e => by change l = 3 at e; omega)]
    rfl
end

end ShrincsGolfCandidate.S2769.Red.SignU
