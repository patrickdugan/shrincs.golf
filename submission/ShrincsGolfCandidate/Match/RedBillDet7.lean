import ShrincsGolfCandidate.Match.UnsentCapSign
import ShrincsGolfCandidate.Match.UnsentLeak5
import ShrincsGolfCandidate.Match.RedPkD2
import ShrincsGolfCandidate.S2795.RedDetMain
import ShrincsGolfCandidate.S2795.BudF
import ShrincsGolfCandidate.Match.RedBillDet6
import ShrincsGolfCandidate.Match.UnsentSign
import ShrincsGolfCandidate.S2795.RedHtMain

section
/-!
# Every message gets a signature (`UnsentCap.lean`)

`RedBudFCap.lean` with three counters that are not sent. The streams below the leaves of layers 1 to 3 move from the fixed part of the table to the part that the caps draw.
`signerCap_of` is `Red.signerCap`, from the failure of the other searches (`Red.trees_fail`) and the caps of the signer (`2^-146`).
-/

namespace ShrincsGolfCandidate.S2769.CapU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkACD (finite_sTree splitTab splitPlant SiteTab StartTab finite_siteTab finite_startTab finite_srchTab MidTab finite_midTab)
open ShrincsGolfCandidate.S2769.Security (ofQ)
open ShrincsGolfCandidate.S2795.Red (CtrN ctrN finite_bitVec256)
open ShrincsGolfCandidate.S2795.BudF (pr pr_mono pr_or_le pr_equiv pr_prod sum_div_card_le rAt_inj pr_tableDraw)
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw tableSampler footprint probEvent_eager)

attribute [local instance 10] Classical.propDecidable

/-! ### Uniform tables by parts -/

/-- A part of a uniform object is uniform. -/
theorem pr_part {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty C] (e : A ≃ B × C) (P : B → Prop) : pr (fun a => P (e a).1) = pr P := by
  rw [pr_equiv e fun x => P x.1, pr_prod]
  have h : ∀ b, pr (fun _ : C => P b) = if P b then 1 else 0 := fun b => by
    unfold pr
    by_cases hb : P b
    · simp only [hb, Finset.filter_true, if_true, Finset.card_univ]
      exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
    · simp only [hb, Finset.filter_false, if_false, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  simp only [h]
  unfold pr
  rw [Finset.sum_boole]

theorem pr_unif {A : Type} [Fintype A] [SampleableType A] (P : A → Prop) : Pr[P | $ᵗ A] = pr P := probEvent_uniformSample _ P

section
variable [Fintype HTab] [Fintype Plant] [Fintype SrchTab]

/-- Search failure on the table of honest answers: package I. -/
theorem trees_tab (hI : Pr[fun w : Plant => ¬ TreesOk w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130)) : pr (fun t : HTab => ¬ TreesOk t.sr) ≤ ofQ (33 / 10 / 2 ^ 130) := by
  have := finite_siteTab; have := finite_startTab; have := finite_prfTab; have := finite_ctrTab; have := finite_bitVec256
  have : Finite SecretKey := finite_bitVec256
  have : Finite Message := finite_bitVec256
  have : Nonempty CoefTab := ⟨fun _ _ => ⟨0, pF_pos⟩⟩
  have := finite_midTab
  have := PkACD.finite_rootTab
  let _ : Fintype (PrfTab × SiteTab × RootTab × MidTab × MsgTab × CtrTab) := Fintype.ofFinite _
  let _ : Fintype (SecretKey × StartTab × SiteTab × RootTab × MidTab) := Fintype.ofFinite _
  let e1 : HTab ≃ SrchTab × (PrfTab × SiteTab × RootTab × MidTab × MsgTab × CtrTab) := splitTab.trans
    ⟨fun x => (x.2.2.1, x.1, x.2.1, x.2.2.2), fun x => (x.2.1, x.2.2.1, x.1, x.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let e2 : Plant ≃ SrchTab × (SecretKey × StartTab × SiteTab × RootTab × MidTab) := splitPlant.trans
    ⟨fun x => (x.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.2), fun x => (x.2.1, x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  have h1 := pr_part e1 fun sr => ¬ TreesOk sr
  have h2 := pr_part e2 fun sr => ¬ TreesOk sr
  have h3 : Pr[fun w : Plant => ¬ TreesOk w.sr | $ᵗ Plant] = pr fun w : Plant => ¬ TreesOk w.sr := pr_unif _
  exact (h1.trans h2.symm).le.trans (h3.symm.le.trans hI)
end

/-! ### The caps -/

theorem finite_range {ι : Type} [Finite ι] (f : ι → Query) : (Set.range f).Finite := Set.finite_range f
theorem finite_pair : Finite (RVal × Message) := by
  have : Finite Message := finite_bitVec256
  infer_instance
/-- Salts `r + i` of the signer differ for different `i < 2^26` (salt of `SALT_BITS` bits). -/
theorem rAtM_inj26 {r : MRVal} {i j : Nat} (hi : i < 2 ^ 26) (hj : j < 2 ^ 26) (h : rAtM r i = rAtM r j) : i = j := by
  unfold rAtM at h
  have h := congrArg BitVec.toNat (add_left_cancel h)
  have b : (2 : Nat) ^ 26 < 2 ^ SALT_BITS := by decide
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hi.trans b), Nat.mod_eq_of_lt (hj.trans b)] at h
/-- All digest calls. -/
noncomputable def Qm : Finset Query := (@Set.finite_range _ _ (fun x : RVal × Message => wireHMsg x.1 x.2) finite_pair).toFinset
theorem mem_hmsg (r : RVal) (m : Message) : wireHMsg r m ∈ Qm := (Set.Finite.mem_toFinset _).2 ⟨(r, m), rfl⟩

/-- Trees below a leaf of layers 1 to 3, and the other trees. -/
abbrev Low : Type := {x : STree // ¬ x.up = none}
abbrev Free : Type := {x : STree // x.up = none}

/-- A search table from its two parts. -/
noncomputable def joinS (a : Free → TimeN → BitVec 256) (b : Low → TimeN → BitVec 256) : SrchTab := fun x => if h : x.up = none then a ⟨x, h⟩ else b ⟨x, h⟩
theorem joinS_self (sr : SrchTab) : joinS (fun x => sr x.1) (fun x => sr x.1) = sr := by funext x; unfold joinS; split_ifs <;> rfl
theorem joinS_free (a : Free → TimeN → BitVec 256) (b : Low → TimeN → BitVec 256) {x : STree} (h : x.up = none) : joinS a b x = a ⟨x, h⟩ := dif_pos h
theorem joinS_low (a : Free → TimeN → BitVec 256) (b : Low → TimeN → BitVec 256) {x : STree} (h : ¬ x.up = none) : joinS a b x = b ⟨x, h⟩ := dif_neg h
theorem sub_low {w : WotsLeaf} (h : w.l.val ≠ 0) : ¬ w.sub.up = none := by rw [up_sub h]; exact Option.some_ne_none _
/-- At 2,760 every leaf, also of layer 0, has its search below it (`sub_up`): no counter table is read. -/
theorem sub_low' (w : WotsLeaf) : ¬ w.sub.up = none := by rw [sub_up w]; exact Option.some_ne_none _
theorem wordsOf_eq (sr : SrchTab) (raw : CtrTab) (f : WotsLeaf) : wordsOf sr raw f = (wordU (skipOK f.l.val) (stream (sr f.sub)) f).map fun ds => (0, ds) := rfl
theorem l3_join (a : Free → TimeN → BitVec 256) (b b' : Low → TimeN → BitVec 256) : l3CarryOf (joinS a b) = l3CarryOf (joinS a b') := by
  unfold l3CarryOf; rw [joinS_free a b up_top, joinS_free a b' up_top]

/-- Streams below the leaves of layers 1 to 3, counter tables and digest answers, as one table. -/
abbrev Hi (D : Finset Query) : Type := (Low × TimeN) ⊕ ((WotsLeaf × CtrN) ⊕ D)

/-- A part of a uniform table is uniform. -/
theorem pr_comp {A B : Type} [Finite A] [Fintype (A → BitVec 256)] [Fintype (B → BitVec 256)] (e : B → A) (he : Function.Injective e) (P : (B → BitVec 256) → Prop) :
    pr (fun g : A → BitVec 256 => P fun b => g (e b)) = pr P := by
  have := finite_bitVec256
  let _ : Fintype ({x : A // ¬ x ∈ Set.range e} → BitVec 256) := Fintype.ofFinite _
  exact pr_part ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range e) fun _ => BitVec 256).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl (BitVec 256))) (Equiv.refl _))) P

/-- Failure of the search below any leaf, layer 0 too. -/
theorem unsent_pr_all (w : WotsLeaf) [Fintype (TimeN → BitVec 256)] : pr (fun f : TimeN → BitVec 256 => pairU (skipOK w.l.val) (stream f) w = none) ≤ pF w.l.val :=
  (pr_unif (A := TimeN → BitVec 256) _).symm.le.trans (Leak.unsent_le_all w)
theorem unsent_pr (w : WotsLeaf) (_h0 : w.l.val ≠ 0) [Fintype (TimeN → BitVec 256)] : pr (fun f : TimeN → BitVec 256 => pairU (skipOK w.l.val) (stream f) w = none) ≤ pF w.l.val :=
  unsent_pr_all w

section
variable (D : Finset Query) (a : Free → TimeN → BitVec 256)

/-- The words on such a table. -/
noncomputable def wordsH (g : Hi D → BitVec 256) : CWords := wordsOf (joinS a fun x i => g (.inl (x, i))) fun w c => g (.inr (.inl (w, c)))

/-- Places that leaf `w` reads. -/
def ownH (w : WotsLeaf) : Hi D → Prop
  | .inl x => x.1.1.up = some w
  | .inr (.inl x) => x.1 = w
  | .inr (.inr _) => False

theorem reads_H {w : WotsLeaf} {g g' : Hi D → BitVec 256} (h : ∀ x, ownH D w x → g x = g' x) : wordsH D a g w = wordsH D a g' w := by
  unfold wordsH
  rw [wordsOf_eq, wordsOf_eq, joinS_low _ _ (sub_low' w), joinS_low _ _ (sub_low' w)]
  have e : (fun i => g (.inl (⟨w.sub, sub_low' w⟩, i))) = fun i => g' (.inl (⟨w.sub, sub_low' w⟩, i)) := funext fun i => h (.inl (⟨w.sub, sub_low' w⟩, i)) (sub_up w)
  rw [e]

/-- **Failure of one leaf**, layer 0 too: the search below it (`Leak.unsent_le_all`). -/
theorem fail_H [Fintype Low] [Fintype WotsLeaf] (w : WotsLeaf) : pr (fun g : Hi D → BitVec 256 => wordsH D a g w = none) ≤ pF w.l.val := by
  have : Finite (TimeN → BitVec 256) := by have := finite_bitVec256; infer_instance
  let F : Fintype (TimeN → BitVec 256) := Fintype.ofFinite _
  have e := pr_comp (A := Hi D) (fun i : TimeN => .inl (⟨w.sub, sub_low' w⟩, i)) (fun i j e => (Prod.ext_iff.1 (Sum.inl.inj e)).2) fun f => pairU (skipOK w.l.val) (stream f) w = none
  refine le_trans (le_of_eq ?_) (e.le.trans (unsent_pr_all w))
  refine congrArg pr (funext fun g => propext ?_)
  unfold wordsH
  rw [wordsOf_eq, joinS_low _ _ (sub_low' w), Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none, wordU_isSome, Option.not_isSome_iff_eq_none]
end

section
variable (D : Finset Query) (hD : Qm ⊆ D) (a : Free → TimeN → BitVec 256) (pm : MsgTab)

noncomputable def placesOf [Fintype Low] [Fintype WotsLeaf] : Places (Hi D) where
  own := ownH D
  Fail g w := wordsH D a g w = none
  pm m i := .inr (.inr ⟨wireHMsg (widen (rAtM (rOfAnsM (pm m)) i)) m, hD (mem_hmsg _ _)⟩)
  t3 := l3CarryOf (joinS a fun _ _ => 0)
  own_inj {w w' x} h h' := by
    rcases x with x | x | x
    · exact Option.some.inj (Eq.trans (Eq.symm h) h')
    · exact Eq.trans (Eq.symm h) h'
    · exact absurd h id
  reads h := by rw [reads_H D a h]
  fail_le := fail_H D a
  pm_inj hi hj e := rAtM_inj26 hi hj (ShrincsGolfCandidate.S2769.widen_inj (wireHMsg_inj (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e)))).1)
  ne _ _ _ h := h
  t3_lt := l3_lt _

/-- The drawn part of a table of honest answers. -/
noncomputable def hiOf (t : HTab) (g : D → BitVec 256) : Hi D → BitVec 256 := Sum.elim (fun x => t.sr x.1.1 x.2) (Sum.elim (fun x => t (.wots x.1 x.2)) g)
theorem words_hi (t : HTab) (g : D → BitVec 256) : wordsH D (fun x => t.sr x.1) (hiOf D t g) = wordsT t :=
  congrArg (fun s => wordsOf s fun w c => t (.wots w c)) (joinS_self t.sr)

/-- A message without a signature means a full cap or no good trial. -/
theorem bad_of [Fintype Low] [Fintype WotsLeaf] (sk : SecretKey) (hZ : ∀ (t : HTab) (base : Hash), SignU.Zero0 (plantOf sk t) (fun c => t (.prf c)) (fun m => t (.msg m)) (fun w c => t (.wots w c)) base) (t : HTab) (g : D → BitVec 256) (hT : TreesOk t.sr) (m : Message)
    (hb : evalWithAnswerFn (planted sk t (extend D ∅ g)) (signIdeal sk m) = none) :
    (placesOf D hD (fun x => t.sr x.1) fun m => t (.msg m)).Cap m (hiOf D t g) ∨ (placesOf D hD (fun x => t.sr x.1) fun m => t (.msg m)).NoGood m (hiOf D t g) := by
  have hW : ∀ w, wordsT t w = none ↔ (placesOf D hD (fun x => t.sr x.1) fun m => t (.msg m)).Fail (hiOf D t g) w := fun w => by
    rw [← words_hi D t g]; rfl
  have h3 : l3CarryOf t.sr = (placesOf D hD (fun x => t.sr x.1) fun m => t (.msg m)).t3 :=
    (congrArg l3CarryOf (joinS_self t.sr)).symm.trans (l3_join _ _ _)
  have hA : (List.range' 0 M_FTS).map (fun i => extend D ∅ g (wireHMsg (widen (rAtM (rOfAnsM (t (.msg m))) i)) m)) =
      ((placesOf D hD (fun x => t.sr x.1) fun m => t (.msg m)).mq m).map (hiOf D t g) := by
    rw [Places.mq, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    unfold extend; rw [dif_pos (hD (mem_hmsg _ _))]; rfl
  have hG : GoodU (decodeHMsgTarget (l3CarryOf t.sr)) (wordsT t) = (placesOf D hD (fun x => t.sr x.1) fun m => t (.msg m)).GoodD (hiOf D t g) := by
    rw [h3]; exact funext fun u => propext (exists_congr fun gd => and_congr Iff.rfl (forall_congr' fun l => not_congr (hW _)))
  have hs := eval_sign sk t (extend D ∅ g) hT (hZ t _) m
  rw [hb] at hs
  have link := run_link (W := wordsT t) (decodeHMsgTarget (l3CarryOf t.sr)) (fun i => extend D ∅ g (wireHMsg (widen (rAtM (rOfAnsM (t (.msg m))) i)) m)) M_FTS 0 0 [] [] ∅ (Nat.zero_le _)
    ⟨fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp (Finset.notMem_empty _),
      fun _ hp => absurd hp (Finset.notMem_empty _)⟩ hs.symm
  rw [hA, hG] at link
  rcases link with e | ⟨β, h1, h2, h3', h4⟩
  · exact .inr e
  · refine .inl ⟨β, h1, h2, fun w hw => (hW w).1 (h3' w hw), ?_⟩
    rw [h3] at h4; exact h4

include hD in
/-- **The caps**, for all messages, if the top tree and the few-time tops succeed. -/
theorem caps_le [Fintype HTab] (sk : SecretKey) (hZ : ∀ (t : HTab) (base : Hash), SignU.Zero0 (plantOf sk t) (fun c => t (.prf c)) (fun m => t (.msg m)) (fun w c => t (.wots w c)) base) : pr (fun x : HTab × (D → BitVec 256) =>
    TreesOk x.1.sr ∧ ∃ m, evalWithAnswerFn (planted sk x.1 (extend D ∅ x.2)) (signIdeal sk m) = none) ≤ (2 ^ 146)⁻¹ := by
  have := finite_siteTab; have := finite_prfTab; have := finite_sTree; have := finite_bitVec256; have := finite_wotsLeaf
  have : Finite Message := finite_bitVec256
  let _ : Fintype WotsLeaf := Fintype.ofFinite _
  let _ : Fintype Low := Fintype.ofFinite _
  have := finite_midTab
  have := PkACD.finite_rootTab
  let _ : Fintype (PrfTab × SiteTab × (Free → TimeN → BitVec 256) × (RootTab × MidTab) × MsgTab) := Fintype.ofFinite _
  let e : HTab × (D → BitVec 256) ≃ (PrfTab × SiteTab × (Free → TimeN → BitVec 256) × (RootTab × MidTab) × MsgTab) × (Hi D → BitVec 256) :=
    ⟨fun x => ((fun c => x.1 (.prf c), fun s => x.1 (.site s), fun y => x.1.sr y.1, (x.1.rt, fun m => x.1 (.mid m)), fun m => x.1 (.msg m)), hiOf D x.1 x.2),
      fun x => (PkACD.tabOf x.1.1 x.1.2.1 (joinS x.1.2.2.1 fun y i => x.2 (.inl (y, i))) x.1.2.2.2.1.1 x.1.2.2.2.1.2 x.1.2.2.2.2 fun w c => x.2 (.inr (.inl (w, c))), fun d => x.2 (.inr (.inr d))),
      fun x => Prod.ext (by
        funext k
        cases k with
        | srch y i => exact congrFun (congrFun (joinS_self x.1.sr) y) i
        | _ => rfl) rfl,
      fun x => Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun y => joinS_free x.1.2.2.1 (fun y i => x.2 (.inl (y, i))) y.2) rfl))) (by
        funext k
        rcases k with ⟨y, i⟩ | k | k
        · exact congrFun (joinS_low x.1.2.2.1 (fun y i => x.2 (.inl (y, i))) y.2) i
        · rfl
        · rfl)⟩
  let Q : (PrfTab × SiteTab × (Free → TimeN → BitVec 256) × (RootTab × MidTab) × MsgTab) × (Hi D → BitVec 256) → Prop := fun y =>
    ∃ m, (placesOf D hD y.1.2.2.1 y.1.2.2.2.2).Cap m y.2 ∨ (placesOf D hD y.1.2.2.1 y.1.2.2.2.2).NoGood m y.2
  refine (pr_mono (Q := fun x => Q (e x)) fun x ⟨hT, m, hm⟩ => ⟨m, bad_of D hD sk hZ x.1 x.2 hT m hm⟩).trans ((pr_equiv e Q).le.trans ?_)
  rw [pr_prod]
  exact sum_div_card_le _ _ fun a => table_le (placesOf D hD a.2.2.1 a.2.2.2.2)
end

/-! ### The whole failure -/

attribute [local irreducible] footprint tableDraw extend

theorem eval_congr {α : Type} {h1 h2 : Hash} (p : OracleComp HashSpec α) (hag : ∀ q ∈ footprint p, h1 q = h2 q) : evalWithAnswerFn h1 p = evalWithAnswerFn h2 p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    have hag' : ∀ x ∈ footprint (hQuery q >>= k), h1 x = h2 x := hag
    have hs := S2795.Budgets.footprint_tail_sub q k (h2 q)
    rw [hag' q (S2795.Budgets.footprint_head_mem q k)]
    exact ih (h2 q) fun x hx => hag' x (hs hx)

/-- A uniform table is a planted one. -/
theorem table_eq [Fintype HTab] (sk : SecretKey) (D : Finset Query) (F : (D → BitVec 256) → Prop) :
    Pr[F | tableDraw D] = pr fun x : HTab × (D → BitVec 256) => F fun q => planted sk x.1 (extend D ∅ x.2) q.val := by
  have ind : ∀ P : (D → BitVec 256) → Prop, expectedValue (tableDraw D) (fun g => if P g then 1 else 0) = pr P := fun P => by
    rw [← pr_tableDraw, probEvent_eq_tsum_ite, expectedValue_def]
    exact tsum_congr fun g => by split_ifs <;> simp
  have s2 := PkACD.table_planted (plan sk) D fun g => if F g then 1 else 0
  rw [ind F, S2795.Red.Gen.ev_uniform] at s2
  rw [pr_tableDraw, ← s2, pr_prod, mul_comm, ← div_eq_mul_inv]
  exact congrArg (· / _) (Finset.sum_congr rfl fun t _ => ind fun g => F fun q => (plan sk).plant t (extend D ∅ g) q.val)

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 10000 in
theorem total_le : ofQ (33 / 10 / 2 ^ 130) + (2 ^ 146)⁻¹ ≤ ofQ (1 / 2 ^ 128) := by
  have h : ∀ n : Nat, ((2 : ℝ≥0∞) ^ n)⁻¹ = ofQ (1 / 2 ^ n) := fun n => by
    unfold Security.ofQ; push_cast
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have e := h 146
  rw [e, ← Security.ofQ_add (by positivity) (by positivity)]
  exact Security.ofQ_mono (by norm_num)

theorem eval_signsAll (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (signsAll sk) = true ↔ ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
  have key : ∀ ms : List Message,
      evalWithAnswerFn h (ms.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true) = true ↔
        ∀ msg ∈ ms, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih => rw [List.foldrM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_map, Bool.and_eq_true, ih, List.forall_mem_cons]
  unfold signsAll; rw [key]; simp

/-- A finite set with all calls of all messages. -/
theorem cover (sk : SecretKey) : ∃ D : Finset Query, footprint (signsAll sk) ⊆ D ∧ Qm ⊆ D ∧ ∀ m, footprint (signIdeal sk m) ⊆ D := by
  have : Finite Message := finite_bitVec256
  obtain ⟨D, h⟩ := S2795.Red.exists_cover fun m : Message => footprint (signIdeal sk m)
  exact ⟨footprint (signsAll sk) ∪ (Qm ∪ D), Finset.subset_union_left, Finset.subset_union_left.trans Finset.subset_union_right,
    fun m => ((h m).trans Finset.subset_union_right).trans Finset.subset_union_right⟩

attribute [local irreducible] signIdeal signsAll planted

/-- Some message has no signature. -/
def NoSig (sk : SecretKey) (h : Hash) : Prop := ∃ m, evalWithAnswerFn h (signIdeal sk m) = none

theorem false_le (sk : SecretKey) (D : Finset Query) (h1 : footprint (signsAll sk) ⊆ D) :
    Pr[= false | withRandomOracle (signsAll sk)] ≤ Pr[fun g => NoSig sk (extend D ∅ g) | tableDraw D] := by
  rw [← probEvent_eq_eq_probOutput, probEvent_eager _ _ D h1]
  refine probEvent_mono fun g _ hg => ?_
  by_contra hn
  have := (eval_signsAll (extend D ∅ g) sk).2 fun m => Option.isSome_iff_ne_none.2 fun e => hn ⟨m, e⟩
  exact Bool.false_ne_true (hg.symm.trans this)

theorem noSig_congr (sk : SecretKey) (D : Finset Query) (h3 : ∀ m, footprint (signIdeal sk m) ⊆ D) (h : Hash) (hn : NoSig sk (extend D ∅ fun q => h q.val)) : NoSig sk h := by
  obtain ⟨m, hm⟩ := hn
  exact ⟨m, (eval_congr (signIdeal sk m) fun q hq => (S2795.Red.extend_self D h (h3 m hq)).symm).trans hm⟩

theorem split_le [Fintype HTab] [Fintype Plant] [Fintype SrchTab] (hI : Pr[fun w : Plant => ¬ TreesOk w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130)) (sk : SecretKey)
    (hZ : ∀ (t : HTab) (base : Hash), SignU.Zero0 (plantOf sk t) (fun c => t (.prf c)) (fun m => t (.msg m)) (fun w c => t (.wots w c)) base)
    (D : Finset Query) (h2 : Qm ⊆ D) : pr (fun x : HTab × (D → BitVec 256) => NoSig sk (planted sk x.1 (extend D ∅ x.2))) ≤ ofQ (33 / 10 / 2 ^ 130) + (2 ^ 146)⁻¹ := by
  have e1 : pr (fun x : HTab × (D → BitVec 256) => ¬ TreesOk x.1.sr) ≤ ofQ (33 / 10 / 2 ^ 130) :=
    (pr_part (Equiv.refl (HTab × (D → BitVec 256))) fun t => ¬ TreesOk t.sr).le.trans (trees_tab hI)
  have e2 : pr (fun x : HTab × (D → BitVec 256) => TreesOk x.1.sr ∧ NoSig sk (planted sk x.1 (extend D ∅ x.2))) ≤ (2 ^ 146)⁻¹ := caps_le D h2 sk hZ
  have e3 := (pr_or_le (fun x : HTab × (D → BitVec 256) => ¬ TreesOk x.1.sr) fun x => TreesOk x.1.sr ∧ NoSig sk (planted sk x.1 (extend D ∅ x.2))).trans (add_le_add e1 e2)
  exact (pr_mono fun x hx => (Classical.em (TreesOk x.1.sr)).symm.imp_right fun hT => ⟨hT, hx⟩).trans e3

/-- **Every message gets a signature**, for every key, except with chance `2^-128`. `hI` is `Red.trees_fail` (package I); `hZ` is `Red.zero0` (`RedBillDet7`, lane U),
with `plantOf_prf`: layer 0 of the plant, now that its few-time top offers pairs. -/
theorem signerCap_of (hI : Pr[fun w : Plant => ¬ TreesOk w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130)) (sk : SecretKey)
    (hZ : ∀ (t : HTab) (base : Hash), SignU.Zero0 (plantOf sk t) (fun c => t (.prf c)) (fun m => t (.msg m)) (fun w c => t (.wots w c)) base) :
    Pr[= false | withRandomOracle (signsAll sk)] ≤ ofQ (1 / 2 ^ 128) := by
  have := finite_hTab; have := finite_plant; have := finite_srchTab
  have := Fintype.ofFinite HTab; have := Fintype.ofFinite Plant; have := Fintype.ofFinite SrchTab
  obtain ⟨D, h1, h2, h3⟩ := cover sk
  have s1 := false_le sk D h1
  rw [table_eq sk D] at s1
  exact s1.trans ((pr_mono fun x hx => noSig_congr sk D h3 _ hx).trans ((split_le hI sk hZ D h2).trans total_le))

end ShrincsGolfCandidate.S2769.CapU

end

/-! # `BillDet.lean`, part 7 (`RedBillDet7.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_MIN ofQ)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

open ShrincsGolfCandidate.S2795.Red (hMsgFrame ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

section

open Classical

end

section

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}

include hpa

/-- **R2, layer 0** (`UnsentSign.Zero0`): the planted few-time top offers its pairs to the message hash of leaf 0 and returns the table's word, with counter 0
(`SignU.zero0_planted`: `eval_unsent_planted` and `eval_word_planted` at the leaf of layer 0, and the few-time rounds of `ftsOut`). Still open for layer 0
elsewhere: `Leak.alive` and `Leak.dead` (hypothesis `PkF.Law0` of `div_fix`), `unsent_le` of `UnsentFail` and the failure law of `CapU`. -/
theorem zero0 : SignU.Zero0 w pa pm raw base := SignU.zero0_planted hpa pm raw base

/-- E2. **The real signer** sends `sigOf` of the first usable digest, if every search succeeds. -/
theorem eval_sign_planted (hT : TreesOk w.sr) {m : Message} {s : Sig} (h : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m) = some s) :
    ∃ i g, i < M_FTS ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM (rOfAnsM (pm m)) i)) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
      s = sigOf w (wordsOf w.sr raw) (rAtM (rOfAnsM (pm m)) i) g ∧
      ∀ j < i, ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM (rOfAnsM (pm m)) j)) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := by
  exact SignU.eval_sign_planted hpa pm raw base hT (zero0 hpa pm raw base) h

end

section

open Classical

end

/-- F1. **Completeness of the signer**, which the contest asks for anyway. -/
theorem signerCap (sk : SecretKey) : Pr[= false | withRandomOracle (signsAll sk)] ≤ ofQ (1 / 2 ^ 128) :=
  CapU.signerCap_of trees_fail sk fun t base => zero0 (CapU.plantOf_prf sk t) (fun m => t (.msg m)) (fun w c => t (.wots w c)) base

end ShrincsGolfCandidate.S2769.Red
