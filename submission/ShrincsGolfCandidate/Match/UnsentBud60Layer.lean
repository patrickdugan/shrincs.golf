import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.Match.UnsentBud60Sheet
import ShrincsGolfCandidate.Match.UnsentBud60Gen

section
/-! # The cache adds no search calls or cost to the initial tree. -/

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_bind V V_map RCache)
open ShrincsGolfCandidate.S2769.BudU (Plain opC)

/-- Digits of a word, or of no word. -/
def Dig (l : Nat) (ds : List Nat) : Prop := ∀ c, ds.getD c 0 ≤ htW l - 1

theorem pl_top (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) : OnlyQueries Plain (signTopM seed t3 p ds) := by
  unfold signTopM Sparse.openM
  refine onlyQueries_bind (BudU.pl_seq (fun c => ?_) _ _) fun _ => onlyQueries_pure _ _
  unfold Sparse.resumeM
  split
  · exact BudU.pl_htChain _ _ _ _ _ _ _
  · exact BudU.pl_foldChain _ _ _ _ _ _ _ _

theorem cost_top (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) {ds : List Nat} (_hd : Dig 3 ds) :
    compBlocks h (signTopM seed t3 p ds) ≤ opC := Sparse.cost_signTopM h seed t3 p ds

theorem cost_row7 (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) :
    compBlocks h (signTopM seed t3 p ds) ≤ (Next60.ws.getD 7 (0, 0, 0, 0)).1 ∧
    (Next60.ws.getD 7 (0, 0, 0, 0)).1 = 154 := by
  rw [Next60.Bud.n_op]
  exact ⟨Sparse.cost_signTopM h seed t3 p ds, rfl⟩

theorem only_fst {P : Query → Prop} {α β : Type} (oa : OracleComp HashSpec (α × β))
    (h : OnlyQueries P (Prod.fst <$> oa)) : OnlyQueries P oa := by
  rw [map_eq_bind_pure_comp] at h
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
    rw [bind_assoc] at h
    exact ⟨h.1, fun u => ih u (h.2 u)⟩

theorem V_sparse (S : SearchFn) (seed : BitVec 128) (z : ENNReal) (c : RCache) :
    V z (Sparse.treeM S seed) c = V z (htTreeS S seed 3 0 none []) c := by
  rw [← erase_sparse, V_map]

end ShrincsGolfCandidate.S2769.BudU60

end

/-!
# Signing moment of 2,760: one attempt (`UnsentBud60Layer.lean`)

As `UnsentBudLayer.lean` (2,762), for the signer without a counter search. `V_fts60`: the few-time top with its offers to layer 0, `V_tree60`: one tree with its
offers to the leaf above, `V_attempt60`: all together. A sibling leaf is paid in the tree that holds it (`tree l` of the sheet), so each step carries the sibling leaf
of the layer below as a factor `z ^ sibCostAt l (p.leafAt l)` in front. `L0 = 2` stands for a position below an old leaf of layer 1: the few-time top and tree 0 may then meet old
answers and pay their hard caps. The rows, `Sr`, `pL`, `f` and `k` are those of `Next60Num.lean`; `att60_le` is its `affine`.
-/

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun
  roRun_preserves_fresh zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div)
open ShrincsGolfCandidate.S2769.BudU (Plain TQ FQ tag_TQ tag_FQ not_plain_TQ not_plain_FQ not_TQ_FQ tq_ask fq_ask pl_coefs pl_leaf pl_leaves pl_rounds only_full
  cost_rest cost_sib cost_leaf leafC cost_allRounds rdC sibC lvsC sibCostAt lvsCostAt split_cost opC sh_lt upOf one_up V_two)
open scoped BigOperators ENNReal

/-! ### Calls of a position (as `UnsentBudLayer.lean`) -/

/-- Message calls of layer `l` for position `p`. -/
def cov (l : Nat) (p : HTPos) (q : Query) : Prop := ∃ c a b, c < 2 ^ 24 ∧ q = wireHWots l (htTree l p.nat) (p.leafAt l) c a b

theorem tag_cov {l : Nat} {p : HTPos} {q : Query} (h : cov l p q) : queryTag q = 4 := by
  obtain ⟨c, a, b, -, rfl⟩ := h; exact queryTag_wireHWots _ _ _ _ _ _
theorem pos_lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 992 ∧ p.lf2.val < 512 ∧ p.lf3.val < 412 := ⟨p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt⟩
theorem nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by have := pos_lt p; unfold HTPos.nat; omega
theorem tree_lt (l : Nat) (p : HTPos) : htTree l p.nat < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt ((nat_lt p).trans (by norm_num))
theorem leafAt_lt (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l := by
  interval_cases l
  exacts [p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt]
theorem leafAt_lt' (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < 4096 :=
  (leafAt_lt p hl).trans_le (by interval_cases l <;> decide)

theorem cov_inj {l l' : Nat} {p p' : HTPos} {q : Query} (hl : l < 4) (hl' : l' < 4) (h : cov l p q) (h' : cov l' p' q) :
    l = l' ∧ htTree l p.nat = htTree l' p'.nat ∧ p.leafAt l = p'.leafAt l' := by
  obtain ⟨c, a, b, hc, e⟩ := h
  obtain ⟨c', a', b', hc', e'⟩ := h'
  obtain ⟨h1, h2, h3, -⟩ := wireHWots_inj (by omega) (by omega) (tree_lt l p) (tree_lt l' p') (leafAt_lt' p hl) (leafAt_lt' p' hl') hc hc' (e.symm.trans e')
  exact ⟨h1, h2, h3⟩

/-- Same leaf of layer 3, 2 or 1: same leaves above it too. -/
theorem same_up {l : Nat} (hl : l < 4) {p p' : HTPos} (h1 : htTree l p.nat = htTree l p'.nat) (h2 : p.leafAt l = p'.leafAt l) :
    p.lf3.val = p'.lf3.val ∧ (l < 3 → p.lf2.val = p'.lf2.val) ∧ (l < 2 → p.lf1.val = p'.lf1.val) := by
  have a := pos_lt p
  have b := pos_lt p'
  interval_cases l <;> simp only [htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] at h1 h2 <;> omega

/-- A tree of layer `l` hangs below a leaf of layer `l + 1`. -/
theorem same_tree {l : Nat} (hl : l < 3) {p p' : HTPos} (h : htTree l p.nat = htTree l p'.nat) :
    p.lf3.val = p'.lf3.val ∧ (l < 2 → p.lf2.val = p'.lf2.val) ∧ (l < 1 → p.lf1.val = p'.lf1.val) := by
  have a := pos_lt p
  have b := pos_lt p'
  interval_cases l <;> simp only [htTree, htBitOffset, htHeight, HTPos.nat] at h <;> omega
theorem same_pos {p p' : HTPos} (h : p.nat = p'.nat) : p.lf3.val = p'.lf3.val ∧ p.lf2.val = p'.lf2.val ∧ p.lf1.val = p'.lf1.val := by
  have a := pos_lt p
  have b := pos_lt p'
  simp only [HTPos.nat] at h; omega

/-- What an attempt at `p` may ask up to the message calls of the layers below `L` and the trees of the layers below `T`; the few-time top always. -/
def Mine (p : HTPos) (L T : Nat) (q : Query) : Prop :=
  Plain q ∨ FQ p.nat q ∨ (∃ l, l < L ∧ cov l p q) ∨ ∃ l, l < T ∧ l < 3 ∧ TQ l (htTree l p.nat) q
def Sub (c0 : RCache) (p : HTPos) (L T : Nat) (c : RCache) : Prop := ∀ q, c0 q = none → ¬ Mine p L T q → c q = none

theorem Mine_mono {p : HTPos} {L L' T T' : Nat} (hL : L ≤ L') (hT : T ≤ T') {q : Query} (h : Mine p L T q) : Mine p L' T' q :=
  h.imp id (Or.imp id (Or.imp (fun ⟨l, hl, h⟩ => ⟨l, by omega, h⟩) fun ⟨l, hl, h⟩ => ⟨l, by omega, h⟩))
theorem Sub_mono {c0 : RCache} {p : HTPos} {L L' T T' : Nat} {c : RCache} (hL : L ≤ L') (hT : T ≤ T') (hs : Sub c0 p L T c) : Sub c0 p L' T' c :=
  fun q h0 hn => hs q h0 fun h => hn (Mine_mono hL hT h)
theorem Sub_run {α : Type} {oa : OracleComp HashSpec α} {c0 : RCache} {p : HTPos} {L T : Nat} (hoa : OnlyQueries (Mine p L T) oa) {c : RCache}
    (hs : Sub c0 p L T c) : ∀ x ∈ support (roRun oa c), Sub c0 p L T x.2 :=
  fun x hx q h0 hn => roRun_preserves_fresh hoa hn c (hs q h0 hn) x hx

theorem cov_mine {l : Nat} {p : HTPos} {q : Query} (hl : l < 4) (h : cov l p q) {L T : Nat} (hL : L ≤ l) : ¬ Mine p L T q := by
  have ht := tag_cov h
  rintro (h' | h' | ⟨l', hl', h'⟩ | ⟨l', -, hl', h'⟩)
  · have := h'.1; omega
  · have := tag_FQ h'; omega
  · have := (cov_inj hl (by omega) h h').1; omega
  · have := tag_TQ (by omega) h'; omega
theorem tq_mine {l : Nat} {p : HTPos} {q : Query} (hl : l < 3) (h : TQ l (htTree l p.nat) q) {L T : Nat} (hT : T ≤ l) : ¬ Mine p L T q := by
  have ht := tag_TQ (by omega) h
  rintro (h' | h' | ⟨l', hl', h'⟩ | ⟨l', h1, hl', h'⟩)
  · exact not_plain_TQ (by omega) h h'
  · exact not_TQ_FQ (by omega) h h'
  · have := tag_cov h'; omega
  · have a := h.1; have b := h'.1; omega

theorem strip_lt {l : Nat} (hl : l < 4) (x : Node) : (auth0Strip l x).2 < htCarryT l := Nat.mod_lt _ (by interval_cases l <;> decide)

theorem xor_lt {n k : Nat} (hn : n % 2 = 0) (hk : k < n) : k ^^^ 1 < n := by
  have e : (k ^^^ 1) / 2 = k / 2 := by rw [Nat.xor_div_two]; simp
  omega


theorem dig_of {l : Nat} (hl : l < 4) {t : Nat} {u : BitVec 256} : Dig l ((decodeHWotsTarget l t u).getD []) := fun c => by
  cases h : decodeHWotsTarget l t u with
  | none => exact Nat.zero_le _
  | some ds =>
    have hd := target_ok hl h
    rw [Option.getD_some]
    by_cases hc : c < ds.length
    · have := hd.2.1 _ (List.getElem_mem hc)
      rw [← List.getElem_eq_getD (h := hc)]; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

/-! ### Parts in front of a search -/

variable {S : SearchFn} {U : WordFn} {γ : Type}

/-- Work in front of everything else, with plain calls only. -/
theorem V_pre {A : Type} {C L T : Nat} {pre : OracleComp HashSpec A} (hp : OnlyQueries Plain pre) (hC : ∀ h, compBlocks h pre ≤ C) {p : HTPos} {c0 c : RCache} (hs : Sub c0 p L T c)
    (k : A → OracleComp HashSpec γ) (B : ℝ≥0∞) (hk : ∀ a, a ∈ Prod.fst '' support (roRun pre c) → ∀ c, Sub c0 p L T c → V zSign (k a) c ≤ B) : V zSign (pre >>= k) c ≤ zSign ^ C * B :=
  (V_bind_le zSign pre k c B fun x hx => hk _ ⟨x, hx, rfl⟩ _ (Sub_run (onlyQueries_mono (fun _ h => .inl h) hp) hs x hx)).trans
    (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ hC c) le_rfl)

theorem pl_sib (seed : BitVec 128) (t3 : Top) (p : HTPos) (l : Nat) : OnlyQueries Plain (sibM seed t3 p l) := by
  unfold sibM; split_ifs
  · exact onlyQueries_pure _ _
  · exact onlyQueries_bind (pl_coefs _ _ _ _) fun _ => onlyQueries_bind (pl_leaf _ _ _ _ _) fun _ => onlyQueries_pure _ _
theorem cost_sibM (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) {l : Nat} (hl : l < 4) : compBlocks h (sibM seed t3 p l) ≤ sibCostAt l (p.leafAt l) := by
  unfold sibM; split_ifs with h3
  · exact Nat.zero_le _
  · have := cost_sib h seed (by omega : l < 3) (htTree l p.nat) (leafAt_lt p hl) (p.leafAt l ^^^ 1)
    simp only [compBlocks_bind, compBlocks_pure] at this ⊢
    exact this.le
theorem sib_lf (seed : BitVec 128) (t3 : Top) (p : HTPos) {l : Nat} (hl : l < 4) (c : RCache) {a : Pre} (ha : a ∈ Prod.fst '' support (roRun (sibM seed t3 p l) c)) : a.lf < htN l ∧ a.lf / 12 = p.leafAt l / 12 := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨h, -, e⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (sibM seed t3 p l) c x.1).mpr ⟨x.2, hx⟩
  have hev : htN l % 2 = 0 := by interval_cases l <;> decide
  have : x.1.lf = p.leafAt l ^^^ 1 := by
    rw [← e]; unfold sibM; split_ifs with h3
    · subst h3; rfl
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [this]
  have hdiv : (p.leafAt l ^^^ 1) / 2 = p.leafAt l / 2 := by rw [Nat.xor_div_two]; simp
  exact ⟨xor_lt hev (leafAt_lt p hl), by omega⟩

/-- A call of the joint search of tree `l`: a message call of the leaf above, or a call of the tree. -/
theorem up_ask {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) (k i n : Nat) (a b : Node) :
    cov (l + 1) p ((upOf p l nds).ask k i n a b) ∨ TQ l (htTree l p.nat) ((upOf p l nds).ask k i n a b) := by
  by_cases hk : k = htHeight l
  · exact .inl ⟨0, a, b, by norm_num, if_pos hk⟩
  · refine .inr ?_
    rw [show (upOf p l nds).ask k i n a b = (htCtx l (htTree l p.nat) nds).ask k i n a b from if_neg hk]
    exact tq_ask (by omega) (tree_lt l p) nds k i n a b
theorem up_mine {l : Nat} (hl : l < 3) {p : HTPos} {q : Query} (h : cov (l + 1) p q ∨ TQ l (htTree l p.nat) q) : Mine p (l + 2) (l + 1) q :=
  h.elim (fun h => .inr (.inr (.inl ⟨l + 1, by omega, h⟩))) fun h => .inr (.inr (.inr ⟨l, by omega, hl, h⟩))

/-- A call of the search of the few-time top: a message call of leaf `lf0`, or a call of the top. -/
theorem upF_ask (p : HTPos) (tops : List (Node × Node)) (k i n : Nat) (a b : Node) :
    cov 0 p ((upF p tops).ask k i n a b) ∨ FQ p.nat ((upF p tops).ask k i n a b) := by
  by_cases hk : k = p.uLog
  · exact .inl ⟨0, a, b, by norm_num, if_pos hk⟩
  · refine .inr ?_
    rw [show (upF p tops).ask k i n a b = (ftsCtx p.nat tops).ask k i n a b from if_neg hk]
    exact fq_ask (nat_lt p) tops k i n a b
theorem upF_mine {p : HTPos} {q : Query} (h : cov 0 p q ∨ FQ p.nat q) : Mine p 1 0 q :=
  h.elim (fun h => .inr (.inr (.inl ⟨0, Nat.one_pos, h⟩))) fun h => .inr (.inl h)

/-! ### Numbers -/

/-- The calls of the parts are those of the sheet's rows. -/
theorem nums60 : (∀ l < 3, sibC l = Next60.sibC l ∧ sibC l + lvsC l + (htN l - 2) = Next60.tree l) ∧ sibC 3 = 0 ∧ opC = Next60.opC ∧
    ∀ s < 3, rdC s + (2 * 2 ^ (4 + s) - 2) ≤ Next60.FS (2 ^ (4 + s)) + 1 ∧ Next60.FS (2 ^ (4 + s)) ≤ Next60.FS 64 := by decide +kernel

theorem z_nn : ∀ i < 16, 0 ≤ Next60.z i := by decide +kernel
theorem pL_nn (l : Nat) : 0 ≤ Next60.pL l := by unfold Next60.pL; positivity

theorem zS_ne (n : Nat) : zSign ^ n ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one one_le_zSign))
theorem zS_top (n : Nat) : zSign ^ n ≠ ⊤ := by
  refine ENNReal.pow_ne_top ?_
  rw [ShrincsGolfCandidate.S2795.Budgets.zSign_eq_ofReal]; exact ENNReal.ofReal_ne_top
theorem div_bd {n : Nat} {v B : ℝ≥0∞} (h : zSign ^ n * v ≤ B) : v ≤ B / zSign ^ n :=
  (ENNReal.le_div_iff_mul_le (Or.inl (zS_ne n)) (Or.inl (zS_top n))).mpr (by rw [mul_comm]; exact h)
theorem mul_div_bd (n : Nat) (B : ℝ≥0∞) : zSign ^ n * (B / zSign ^ n) ≤ B := ENNReal.mul_div_le

/-- The sibling leaf of layer `l` (none in layer 3). -/
theorem sib_le' {l : Nat} (hl : l < 4) (lf : Nat) : zSign ^ sibCostAt l lf ≤ qE (Next60.sib l) := by
  refine (pow_le_pow_right₀ one_le_zSign (show sibCostAt l lf ≤ sibC l from Nat.sub_le _ _)).trans ?_
  by_cases h3 : l = 3
  · subst h3; rw [nums60.2.1, pow_zero]; exact le_of_eq qE_one.symm
  · rw [(nums60.1 l (by omega)).1]; exact Next60.Bud.sib_le l (by omega)

/-! ### One tree -/

/-- **One tree** `l`, with the sibling leaf of layer `l` in front (made earlier, paid here): the sibling leaf of layer `l + 1`, the other leaves of tree `l`, the
search with its offers. `Bs` bounds what follows a success, with the sibling leaf of layer `l + 1` in front; `Bf` what follows a failure. -/
theorem V_tree60 (C : SearchCosts60 S U) (seed : BitVec 128) (t3 : Top) (p : HTPos) {l : Nat} (hl : l < 3) {c0 : RCache} {fresh : Prop} [Decidable fresh]
    (hfr : fresh → ∀ q, cov (l + 1) p q ∨ TQ l (htTree l p.nat) q → c0 q = none) (ctr : Nat) (pre : Pre) (ds : List Nat) (hp : pre.lf < htN l ∧ pre.lf / 12 = p.leafAt l / 12) (hd : Dig l ds)
    (k : Pre → Nat ⊕ (LayerOut × List Nat) → OracleComp HashSpec γ) (Bs Bf : ℝ≥0∞)
    (hs : ∀ up o ds c, up.lf < htN (l + 1) ∧ up.lf / 12 = p.leafAt (l + 1) / 12 → Dig (l + 1) ds → Sub c0 p (l + 2) (l + 1) c → zSign ^ sibCostAt (l + 1) (p.leafAt (l + 1)) * V zSign (k up (.inr (o, ds))) c ≤ Bs)
    (hf : ∀ up c, Sub c0 p (l + 2) (l + 1) c → V zSign (k up (.inl (l + 1))) c ≤ Bf) (c : RCache) (hsub : Sub c0 p (l + 1) l c) :
    zSign ^ sibCostAt l (p.leafAt l) * V zSign (sibM seed t3 p (l + 1) >>= fun up => signTreeS U seed p l ctr pre up ds >>= k up) c ≤
      if fresh then qE (Next60.Sr (l + 1)) * qE (Next60.zT l) * Bs + qE (Next60.f (l + 1)) * Bf
      else qE (Next60.zC (l + 1)) * (Bs + qE (Next60.sib (l + 1)) * Bf) := by
  obtain ⟨gS, -, gC, gB, -⟩ := Next60.signs.1 (l + 1) (by omega)
  set s := sibCostAt (l + 1) (p.leafAt (l + 1))
  set hc := Next60.HB l + Next60.mT l + 1 with hhc
  have eT : sibCostAt l (p.leafAt l) + lvsCostAt l (p.leafAt l) + ((htN l - 2) + Next60.X l) = Next60.tree l + Next60.X l := by rw [← (nums60.1 l hl).2, split_cost hl]; omega
  have eC : sibCostAt l (p.leafAt l) + lvsCostAt l (p.leafAt l) + hc ≤ Next60.tree l + Next60.HB l + Next60.mT l + 1 := by rw [hhc, ← (nums60.1 l hl).2, split_cost hl]; omega
  have zT := Next60.Bud.zT_le l hl
  have zC := Next60.Bud.zC_le l hl
  have sbl := sib_le' (l := l + 1) (by omega) (p.leafAt (l + 1))
  -- the search and what follows it
  obtain ⟨B, hB, hU⟩ : ∃ B : ℝ≥0∞, zSign ^ sibCostAt l (p.leafAt l) * (zSign ^ s * (zSign ^ lvsCostAt l (p.leafAt l) * B)) ≤ (if fresh then qE (Next60.Sr (l + 1)) * qE (Next60.zT l) * Bs + qE (Next60.f (l + 1)) * Bf
        else qE (Next60.zC (l + 1)) * (Bs + qE (Next60.sib (l + 1)) * Bf)) ∧
      ∀ nds cr c (K : Option ((VT × VT) × BitVec 256) → OracleComp HashSpec γ), cr < htCarryT (l + 1) → Sub c0 p (l + 1) l c →
        (∀ q c, Sub c0 p (l + 2) (l + 1) c → V zSign (K (some q)) c ≤ Bs / zSign ^ s) → (∀ c, Sub c0 p (l + 2) (l + 1) c → V zSign (K none) c ≤ Bf) →
        V zSign (U (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l) >>= K) c ≤ B := by
    have sub : ∀ nds cr c, Sub c0 p (l + 1) l c → ∀ x ∈ support (roRun (U (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) c), Sub c0 p (l + 2) (l + 1) x.2 :=
      fun nds cr c hc x hx => Sub_run (onlyQueries_mono (fun _ => up_mine hl) (C.onlyU (up_ask hl p nds) _ _ _)) (Sub_mono (by omega) (by omega) hc) x hx
    by_cases h : fresh
    · refine ⟨sr (l + 1) * zSign ^ ((htN l - 2) + Next60.X l) * (Bs / zSign ^ s) + zSign ^ hc * qE (Next60.pL (l + 1)) * Bf, ?_, fun nds cr c K hcr hc' ks kf => ?_⟩
      · rw [if_pos h, sr_eq]
        calc _ = qE (Next60.Sr (l + 1)) * zSign ^ (sibCostAt l (p.leafAt l) + lvsCostAt l (p.leafAt l) + ((htN l - 2) + Next60.X l)) * (zSign ^ s * (Bs / zSign ^ s)) +
              zSign ^ (sibCostAt l (p.leafAt l) + lvsCostAt l (p.leafAt l) + hc) * zSign ^ s * qE (Next60.pL (l + 1)) * Bf := by simp only [pow_add]; ring
          _ ≤ qE (Next60.Sr (l + 1)) * qE (Next60.zT l) * Bs + qE (Next60.zC (l + 1)) * qE (Next60.sib (l + 1)) * qE (Next60.pL (l + 1)) * Bf := by
              refine add_le_add (mul_le_mul' (mul_le_mul' le_rfl (by rw [eT]; exact zT)) (mul_div_bd s Bs)) ?_
              exact mul_le_mul' (mul_le_mul' (mul_le_mul' ((pow_le_pow_right₀ one_le_zSign eC).trans zC) sbl) le_rfl) le_rfl
          _ = _ := by
              unfold Next60.f
              rw [qE_mul (mul_nonneg (zero_le_one.trans gB) (zero_le_one.trans gC)), qE_mul (zero_le_one.trans gB)]
              ring
      · have h0 : ∀ k i n a b, c ((upOf p l nds).ask k i n a b) = none := fun k i n a b => by
          have g := up_ask hl p nds k i n a b
          exact hc' _ (hfr h _ g) (g.elim (fun g => cov_mine (by omega) g le_rfl) fun g => tq_mine hl g le_rfl)
        refine (V_two one_le_zSign _ K c (fun h => C.hardU h l hl p nds _) (C.fail l hl p nds cr hcr c h0) (fun q x hx _ => ks q _ (sub nds cr c hc' x hx))
          fun x hx _ => kf _ (sub nds cr c hc' x hx)).trans ?_
        exact add_le_add (mul_le_mul' (C.joint l hl p nds cr hcr c h0) le_rfl) le_rfl
    · refine ⟨zSign ^ hc * (Bs / zSign ^ s + Bf), ?_, fun nds cr c K _ hc' ks kf => ?_⟩
      · rw [if_neg h]
        calc _ = zSign ^ (sibCostAt l (p.leafAt l) + lvsCostAt l (p.leafAt l) + hc) * (zSign ^ s * (Bs / zSign ^ s) + zSign ^ s * Bf) := by simp only [pow_add]; ring
          _ ≤ _ := mul_le_mul' ((pow_le_pow_right₀ one_le_zSign eC).trans zC) (add_le_add (mul_div_bd s Bs) (mul_le_mul' sbl le_rfl))
      · refine (V_bind_le zSign _ K c (Bs / zSign ^ s + Bf) fun x hx => ?_).trans ?_
        · obtain ⟨o, c1⟩ := x
          cases o with
          | none => exact (kf _ (sub nds cr c hc' _ hx)).trans le_add_self
          | some q => exact (ks q _ (sub nds cr c hc' _ hx)).trans le_self_add
        · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => C.hardU h l hl p nds _) c) le_rfl
  refine le_trans (mul_le_mul' le_rfl ?_) hB
  refine V_pre (pl_sib _ _ _ _) (fun h => cost_sibM h seed t3 p (by omega)) hsub _ _ fun up hup c1 s1 => ?_
  have hlf := sib_lf seed t3 p (by omega) c hup
  unfold signTreeS htTreeU
  simp only [bind_assoc, pure_bind]
  refine V_pre (pl_leaves _ _ _ _ _) (fun h => by rw [cost_rest h seed hl _ pre ds hp.1 hd, lvsCostAt, lvsCostAt, hp.2]) s1 _ _ fun lv _ c2 s2 => ?_
  refine hU (lv.map Prod.fst) _ c2 _ (strip_lt (by omega) _) s2 (fun q c3 s3 => ?_) fun c3 s3 => ?_
  · dsimp only; rw [pure_bind]; exact div_bd (hs _ _ _ _ hlf (dig_of (by omega)) s3)
  · dsimp only; rw [pure_bind]; exact hf _ _ s3

/-! ### The few-time top -/

/-- Few-time part of one attempt: rounds and search of the top, `z (1 + s)` (fresh) or `z 15` (below an old leaf of layer 1). -/
def zP (L0 s : Nat) : ℚ := if L0 = 0 then Next60.z (1 + s) else Next60.z 15

/-- **The few-time top with its offers**, with the sibling leaf of layer 0 in front (made before it, paid in tree 0 or here). `Bs`: what follows a success, with
the sibling leaf of layer 0 in front; `Bf`: what follows a failure. `hF`: on a new position no call of the top is known. -/
theorem V_fts60 (C : SearchCosts60 S U) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (c0 : RCache) (L0 : Nat) (hc : L0 = 0 → ∀ q, cov 0 gd.pos q → c0 q = none)
    (K : Option (FtsOut × List Nat) → OracleComp HashSpec γ) (Bs Bf : ℝ≥0∞)
    (hs : ∀ f d c, Dig 0 d → Sub c0 gd.pos 1 0 c → zSign ^ sibCostAt 0 (gd.pos.leafAt 0) * V zSign (K (some (f, d))) c ≤ Bs)
    (hn : ∀ c, Sub c0 gd.pos 1 0 c → V zSign (K none) c ≤ Bf) (c : RCache) (hsub : Sub c0 gd.pos 0 0 c)
    (hF : L0 = 0 → ∀ q, FQ gd.pos.nat q → c q = none) :
    zSign ^ sibCostAt 0 (gd.pos.leafAt 0) * V zSign (ftsOfferU U seed gd sib >>= K) c ≤
      qE (zP L0 gd.pos.sh) * (if L0 = 0 then qE (Next60.Sr 0) * Bs + qE (Next60.f 0) * Bf else qE (Next60.zC 0) * (Bs + qE (Next60.sib 0) * Bf)) := by
  obtain ⟨-, -, gC, gB, -⟩ := Next60.signs.1 0 (by decide)
  have hs3 := sh_lt gd.pos
  have hn6 := (nums60.2.2.2 gd.pos.sh hs3)
  set s := sibCostAt 0 (gd.pos.leafAt 0)
  set hcF := Next60.HB 3 + Next60.mF + 1
  have sb0 := sib_le' (l := 0) (by decide) (gd.pos.leafAt 0)
  have zC0 := Next60.Bud.zC0_le
  have zF := Next60.Bud.fs_le gd.pos.sh hs3
  have zfo := Next60.Bud.fo_le
  have pn := pL_nn 0
  have hP := nat_lt gd.pos
  have ecr : (auth0Strip 0 sib).2 < htCarryT 0 := strip_lt (by decide) _
  simp only [ftsOfferU, bind_assoc, pure_bind]
  -- after the rounds
  obtain ⟨B, hB, hU⟩ : ∃ B : ℝ≥0∞, zSign ^ s * (zSign ^ rdC gd.pos.sh * B) ≤ qE (zP L0 gd.pos.sh) * (if L0 = 0 then qE (Next60.Sr 0) * Bs + qE (Next60.f 0) * Bf
        else qE (Next60.zC 0) * (Bs + qE (Next60.sib 0) * Bf)) ∧
      ∀ tops c (K' : Option ((VT × VT) × BitVec 256) → OracleComp HashSpec γ), Sub c0 gd.pos 0 0 c → (L0 = 0 → ∀ q, FQ gd.pos.nat q → c q = none) →
        (∀ q c, Sub c0 gd.pos 1 0 c → V zSign (K' (some q)) c ≤ Bs / zSign ^ s) → (∀ c, Sub c0 gd.pos 1 0 c → V zSign (K' none) c ≤ Bf) →
        V zSign (U (upF gd.pos tops) (accU (skipOK 0) 0 (auth0Strip 0 sib).2) (ftsShape gd.pos.uLog) gd.pos.uLog >>= K') c ≤ B := by
    have sub : ∀ tops c, Sub c0 gd.pos 0 0 c → ∀ x ∈ support (roRun (U (upF gd.pos tops) (accU (skipOK 0) 0 (auth0Strip 0 sib).2) (ftsShape gd.pos.uLog) gd.pos.uLog) c),
        Sub c0 gd.pos 1 0 x.2 :=
      fun tops c hc x hx => Sub_run (onlyQueries_mono (fun _ => upF_mine) (C.onlyU (upF_ask gd.pos tops) _ _ _)) (Sub_mono (by omega) le_rfl hc) x hx
    by_cases h : L0 = 0
    · refine ⟨sr 0 * zSign ^ ((2 * 2 ^ gd.pos.uLog - 2) + Next60.X (4 + gd.pos.sh)) * (Bs / zSign ^ s) + zSign ^ hcF * qE (Next60.pL 0) * Bf, ?_,
        fun tops c K' hc' hF' ks kf => ?_⟩
      · rw [if_pos h, zP, if_pos h, sr_eq]
        have e1 : zSign ^ (rdC gd.pos.sh + ((2 * 2 ^ gd.pos.uLog - 2) + Next60.X (4 + gd.pos.sh))) ≤ qE (Next60.z (1 + gd.pos.sh)) :=
          (pow_le_pow_right₀ one_le_zSign (by unfold HTPos.uLog; omega)).trans zF
        have e2 : zSign ^ rdC gd.pos.sh ≤ qE (Next60.z (1 + gd.pos.sh)) := (pow_le_pow_right₀ one_le_zSign (by omega)).trans zF
        calc _ = qE (Next60.Sr 0) * zSign ^ (rdC gd.pos.sh + ((2 * 2 ^ gd.pos.uLog - 2) + Next60.X (4 + gd.pos.sh))) * (zSign ^ s * (Bs / zSign ^ s)) +
              zSign ^ rdC gd.pos.sh * (zSign ^ s * zSign ^ hcF * qE (Next60.pL 0)) * Bf := by simp only [pow_add]; ring
          _ ≤ qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * Bs + qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.sib 0) * qE (Next60.zC 0) * qE (Next60.pL 0)) * Bf :=
              add_le_add (mul_le_mul' (mul_le_mul' le_rfl e1) (mul_div_bd s Bs)) (mul_le_mul' (mul_le_mul' e2 (mul_le_mul' (mul_le_mul' sb0 zC0) le_rfl)) le_rfl)
          _ = _ := by
              unfold Next60.f
              rw [qE_mul (mul_nonneg (zero_le_one.trans gB) (zero_le_one.trans gC)), qE_mul (zero_le_one.trans gB)]
              ring
      · have h0 : ∀ k i n a b, c ((upF gd.pos tops).ask k i n a b) = none := fun k i n a b => by
          rcases upF_ask gd.pos tops k i n a b with g | g
          · exact hc' _ (hc h _ g) (cov_mine (by decide) g le_rfl)
          · exact hF' h _ g
        refine (V_two one_le_zSign _ K' c (fun h => C.hardF h gd.pos tops _) (C.failF gd.pos tops _ ecr c h0) (fun q x hx _ => ks q _ (sub tops c hc' x hx))
          fun x hx _ => kf _ (sub tops c hc' x hx)).trans ?_
        exact add_le_add (mul_le_mul' (C.fts gd.pos tops _ ecr c h0) le_rfl) le_rfl
    · refine ⟨zSign ^ hcF * (Bs / zSign ^ s + Bf), ?_, fun tops c K' hc' _ ks kf => ?_⟩
      · rw [if_neg h, zP, if_neg h]
        have e2 : zSign ^ rdC gd.pos.sh ≤ qE (Next60.z 15) :=
          (pow_le_pow_right₀ one_le_zSign (by have := hn6.1; have := hn6.2; omega)).trans zfo
        calc _ = zSign ^ rdC gd.pos.sh * (zSign ^ hcF * (zSign ^ s * (Bs / zSign ^ s) + zSign ^ s * Bf)) := by ring
          _ ≤ _ := mul_le_mul' e2 (mul_le_mul' zC0 (add_le_add (mul_div_bd s Bs) (mul_le_mul' sb0 le_rfl)))
      · refine (V_bind_le zSign _ K' c (Bs / zSign ^ s + Bf) fun x hx => ?_).trans ?_
        · obtain ⟨o, c1⟩ := x
          cases o with
          | none => exact (kf _ (sub tops c hc' _ hx)).trans le_add_self
          | some q => exact (ks q _ (sub tops c hc' _ hx)).trans le_self_add
        · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => C.hardF h gd.pos tops _) c) le_rfl
  refine le_trans (mul_le_mul' le_rfl ?_) hB
  refine (V_bind_le zSign _ _ c B fun x hx => ?_).trans (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => (cost_allRounds h seed gd).le) c) le_rfl)
  have s1' : Sub c0 gd.pos 0 0 x.2 := Sub_run (onlyQueries_mono (fun _ h => .inl h) (pl_rounds _ _ _ _)) hsub x hx
  have hF1 : L0 = 0 → ∀ q, FQ gd.pos.nat q → x.2 q = none := fun h q hq => roRun_preserves_fresh (pl_rounds _ _ _ _) (not_plain_FQ hq) c (hF h q hq) x hx
  obtain ⟨⟨tops, g, eds⟩, c1⟩ := x
  dsimp only
  refine hU tops c1 _ s1' hF1 (fun q c3 s3 => ?_) fun c3 s3 => ?_
  · exact div_bd (hs _ _ _ (dig_of (by decide)) s3)
  · exact hn _ s3

/-! ### One attempt -/

/-- Bound for one attempt after the few-time part, with `X` after a failure: `k 0 + k 1 X` on a new position, `k 2 + k 3 X` below an old leaf of layer 1. -/
def att (L0 : Nat) (X : ℚ) : ℚ := if L0 = 0 then Next60.k 0 + Next60.k 1 * X else Next60.k 2 + Next60.k 3 * X

/-- Layers 1 to 3 after tree 0, with `X` after a failure: `Next60.affine` read from the top. -/
def up2 (X : ℚ) : ℚ := Next60.Sr 3 * Next60.zT 2 * Next60.zT 3 + Next60.f 3 * X
def up1 (X : ℚ) : ℚ := Next60.Sr 2 * Next60.zT 1 * up2 X + Next60.f 2 * X

theorem att60_le (L0 : Nat) {X : ℚ} (hX : 0 ≤ X) : 0 ≤ up2 X ∧ 0 ≤ up1 X ∧ 1 ≤ att L0 X ∧
    (if L0 = 0 then qE (Next60.Sr 0) * (qE (Next60.Sr 1) * qE (Next60.zT 0) * qE (up1 X) + qE (Next60.f 1) * qE X) + qE (Next60.f 0) * qE X
      else qE (Next60.zC 0) * (qE (Next60.zC 1) * (qE (up1 X) + qE (Next60.sib 1) * qE X) + qE (Next60.sib 0) * qE X)) ≤ qE (att L0 X) := by
  obtain ⟨s1, -, s7, -, -⟩ := Next60.signs
  obtain ⟨k0, k1, k2, k3, -⟩ := Next60.affine
  have g := fun l (hl : l < 4) => s1 l hl
  have o := fun l (hl : l < 4) => (zero_le_one.trans (g l hl).1)
  have o2 := fun l (hl : l < 4) => (zero_le_one.trans (g l hl).2.1)
  have o3 := fun l (hl : l < 4) => (zero_le_one.trans (g l hl).2.2.1)
  have o4 := fun l (hl : l < 4) => (zero_le_one.trans (g l hl).2.2.2.1)
  have o5 := fun l (hl : l < 4) => (g l hl).2.2.2.2
  have mu : ∀ {a b : ℚ}, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun ha hb => one_le_mul_of_one_le_of_one_le ha hb
  have u2 : 0 ≤ up2 X := add_nonneg (mul_nonneg (mul_nonneg (o 3 (by decide)) (o2 2 (by decide))) (o2 3 (by decide))) (mul_nonneg (o5 3 (by decide)) hX)
  have u1 : 0 ≤ up1 X := add_nonneg (mul_nonneg (mul_nonneg (o 2 (by decide)) (o2 1 (by decide))) u2) (mul_nonneg (o5 2 (by decide)) hX)
  have n1 := mul_nonneg (s7 1 (by decide)) hX
  have n3 := mul_nonneg (s7 3 (by decide)) hX
  have p0 : 1 ≤ Next60.k 0 := (mu (g 0 (by decide)).1 (mu (mu (g 1 (by decide)).1 (g 0 (by decide)).2.1) (mu (mu (g 2 (by decide)).1 (g 1 (by decide)).2.1)
    (mu (mu (g 3 (by decide)).1 (g 2 (by decide)).2.1) (g 3 (by decide)).2.1)))).trans k0
  have p2 : 1 ≤ Next60.k 2 := (mu (g 0 (by decide)).2.2.1 (mu (g 1 (by decide)).2.2.1 (mu (mu (g 2 (by decide)).1 (g 1 (by decide)).2.1)
    (mu (mu (g 3 (by decide)).1 (g 2 (by decide)).2.1) (g 3 (by decide)).2.1)))).trans k2
  have k1' := mul_le_mul_of_nonneg_right k1 hX
  have k3' := mul_le_mul_of_nonneg_right k3 hX
  have a0 := o 0 (by decide); have a1 := o 1 (by decide); have b0 := o2 0 (by decide); have c0' := o3 0 (by decide); have c1' := o3 1 (by decide)
  have d0 := o4 0 (by decide); have d1 := o4 1 (by decide); have f0 := o5 0 (by decide); have f1 := o5 1 (by decide)
  refine ⟨u2, u1, ?_, ?_⟩
  · unfold att; split_ifs <;> linarith
  · unfold att
    by_cases h : L0 = 0
    · have hx1 := mul_nonneg f1 hX
      have hx0 := mul_nonneg f0 hX
      have e : qE (Next60.Sr 0 * (Next60.Sr 1 * Next60.zT 0 * up1 X + Next60.f 1 * X) + Next60.f 0 * X) =
          qE (Next60.Sr 0) * (qE (Next60.Sr 1) * qE (Next60.zT 0) * qE (up1 X) + qE (Next60.f 1) * qE X) + qE (Next60.f 0) * qE X := by
        rw [qE_add (mul_nonneg a0 (add_nonneg (mul_nonneg (mul_nonneg a1 b0) u1) hx1)) hx0, qE_mul a0, qE_add (mul_nonneg (mul_nonneg a1 b0) u1) hx1,
          qE_mul (mul_nonneg a1 b0), qE_mul a1, qE_mul f1, qE_mul f0]
      rw [if_pos h, if_pos h, ← e]
      refine qE_mono (le_trans (le_of_eq ?_) (add_le_add k0 k1'))
      unfold up1 up2; ring
    · have hx1 := mul_nonneg d1 hX
      have hx0 := mul_nonneg d0 hX
      have e : qE (Next60.zC 0 * (Next60.zC 1 * (up1 X + Next60.sib 1 * X) + Next60.sib 0 * X)) =
          qE (Next60.zC 0) * (qE (Next60.zC 1) * (qE (up1 X) + qE (Next60.sib 1) * qE X) + qE (Next60.sib 0) * qE X) := by
        rw [qE_mul c0', qE_add (mul_nonneg c1' (add_nonneg u1 hx1)) hx0, qE_mul c1', qE_add u1 hx1, qE_mul d1, qE_mul d0]
      rw [if_neg h, if_neg h, ← e]
      refine qE_mono (le_trans (le_of_eq ?_) (add_le_add k2 k3'))
      unfold up1 up2; ring

attribute [local irreducible] signTreeS ftsOfferU sibM signTopM

/-- **One attempt.** `hfr`, `hft`, `hf`: what is still unknown in the cache `c0` (all on a new position, `L0 = 0`; layers 2, 3 and trees 1, 2 below an old leaf of
layer 1, `L0 = 2`). `X`: the bound after a failure. -/
theorem V_attempt60 (C : SearchCosts60 S U) (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : GoodDigest) (c0 : RCache) (L0 : Nat)
    (hfr : ∀ l, L0 ≤ l → l < 4 → ∀ q, cov l gd.pos q → c0 q = none) (hL : L0 ≤ 2) (hft : ∀ l, l < 3 → L0 = 0 ∨ 1 ≤ l → ∀ q, TQ l (htTree l gd.pos.nat) q → c0 q = none)
    (hf : L0 = 0 → ∀ q, FQ gd.pos.nat q → c0 q = none) (k : Nat ⊕ Sig → OracleComp HashSpec γ) (X : ℚ) (hX : 0 ≤ X)
    (hkf : ∀ l c, l < 4 → Sub c0 gd.pos (l + 1) l c → V zSign (k (.inl l)) c ≤ qE X) (hks : ∀ s c, V zSign (k (.inr s)) c ≤ 1) :
    V zSign (signAttemptS S U seed t3 r gd >>= k) c0 ≤ qE (zP L0 gd.pos.sh) * qE (att L0 X) := by
  obtain ⟨u2, u1, -, hA⟩ := att60_le L0 hX
  obtain ⟨s1, -⟩ := Next60.signs
  have opz : zSign ^ opC ≤ qE (Next60.zT 3) := by rw [nums60.2.2.1]; exact Next60.Bud.op_le
  rw [BudU.signAttemptS_flat, bind_assoc]
  -- the sibling leaf of layer 0, then the few-time top
  set Bt := qE (zP L0 gd.pos.sh) * (if L0 = 0 then qE (Next60.Sr 0) * (qE (Next60.Sr 1) * qE (Next60.zT 0) * qE (up1 X) + qE (Next60.f 1) * qE X) + qE (Next60.f 0) * qE X
      else qE (Next60.zC 0) * (qE (Next60.zC 1) * (qE (up1 X) + qE (Next60.sib 1) * qE X) + qE (Next60.sib 0) * qE X)) with hBt
  have hfin : Bt ≤ qE (zP L0 gd.pos.sh) * qE (att L0 X) := mul_le_mul' le_rfl hA
  refine le_trans ?_ hfin
  refine (V_bind_le zSign _ _ c0 (Bt / zSign ^ sibCostAt 0 (gd.pos.leafAt 0)) fun x hx => ?_).trans ((mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _
    (fun h => cost_sibM h seed t3 gd.pos (by decide)) c0) le_rfl).trans (mul_div_bd _ _))
  have s0 : Sub c0 gd.pos 0 0 x.2 := Sub_run (onlyQueries_mono (fun _ h => .inl h) (pl_sib _ _ _ _)) (fun _ h _ => h) x hx
  have hF0 : L0 = 0 → ∀ q, FQ gd.pos.nat q → x.2 q = none := fun h q hq => roRun_preserves_fresh (pl_sib _ _ _ _) (not_plain_FQ hq) c0 (hf h q hq) x hx
  have l0 := sib_lf seed t3 gd.pos (by decide) c0 ⟨x, hx, rfl⟩
  obtain ⟨p0, c1⟩ := x
  dsimp only at s0 hF0 l0 ⊢
  refine div_bd ?_
  rw [bind_assoc]
  refine le_trans (V_fts60 C seed gd p0.nd c0 L0 (fun h => hfr 0 h.le (by decide)) _
    (if L0 = 0 then qE (Next60.Sr 1) * qE (Next60.zT 0) * qE (up1 X) + qE (Next60.f 1) * qE X else qE (Next60.zC 1) * (qE (up1 X) + qE (Next60.sib 1) * qE X)) (qE X) ?_
    (fun c hc => by dsimp only; rw [pure_bind]; exact hkf 0 c (by decide) hc) c1 s0 hF0) (le_of_eq ?_)
  swap
  · rw [hBt]
    by_cases h : L0 = 0
    · simp only [if_pos h]
    · simp only [if_neg h]
  intro f d0 c3 hd0 s2
  dsimp only
  simp only [bind_assoc]
  refine V_tree60 C seed t3 gd.pos (l := 0) (by decide) (fresh := L0 = 0) (fun h q hq => hq.elim (hfr 1 (by omega) (by decide) q) (hft 0 (by decide) (.inl h) q)) 0 p0 d0 l0 hd0
    _ _ _ ?_ (fun _ c hc => by dsimp only; rw [pure_bind]; exact hkf 1 c (by decide) hc) c3 s2
  intro p1 o0 d1 c4 l1 hd1 s3
  dsimp only
  simp only [bind_assoc]
  refine (V_tree60 C seed t3 gd.pos (l := 1) (by decide) (fresh := True) (fun _ q hq => hq.elim (hfr 2 hL (by decide) q) (hft 1 (by decide) (.inr le_rfl) q)) 0 p1 d1 l1 hd1
    _ (qE (up2 X)) (qE X) ?_ (fun _ c hc => by dsimp only; rw [pure_bind]; exact hkf 2 c (by decide) hc) c4 s3).trans (le_of_eq ?_)
  swap
  · rw [if_pos trivial]; unfold up1
    rw [qE_add (mul_nonneg (mul_nonneg (zero_le_one.trans (s1 2 (by decide)).1) (zero_le_one.trans (s1 1 (by decide)).2.1)) u2) (mul_nonneg (s1 2 (by decide)).2.2.2.2 hX),
      qE_mul (mul_nonneg (zero_le_one.trans (s1 2 (by decide)).1) (zero_le_one.trans (s1 1 (by decide)).2.1)), qE_mul (zero_le_one.trans (s1 2 (by decide)).1),
      qE_mul (s1 2 (by decide)).2.2.2.2]
  intro p2 o1 d2 c5 l2 hd2 s4
  dsimp only
  simp only [bind_assoc]
  refine (V_tree60 C seed t3 gd.pos (l := 2) (by decide) (fresh := True) (fun _ q hq => hq.elim (hfr 3 (by omega) (by decide) q) (hft 2 (by decide) (.inr (by decide)) q)) 0 p2 d2 l2 hd2
    _ (qE (Next60.zT 3)) (qE X) ?_ (fun _ c hc => by dsimp only; rw [pure_bind]; exact hkf 3 c (by decide) hc) c5 s4).trans (le_of_eq ?_)
  swap
  · rw [if_pos trivial]; unfold up2
    rw [qE_add (mul_nonneg (mul_nonneg (zero_le_one.trans (s1 3 (by decide)).1) (zero_le_one.trans (s1 2 (by decide)).2.1)) (zero_le_one.trans (s1 3 (by decide)).2.1)) (mul_nonneg (s1 3 (by decide)).2.2.2.2 hX),
      qE_mul (mul_nonneg (zero_le_one.trans (s1 3 (by decide)).1) (zero_le_one.trans (s1 2 (by decide)).2.1)), qE_mul (zero_le_one.trans (s1 3 (by decide)).1),
      qE_mul (s1 3 (by decide)).2.2.2.2]
  intro p3 o2 d3 c6 l3 hd3 s5
  dsimp only
  simp only [bind_assoc]
  rw [show sibCostAt 3 (gd.pos.leafAt 3) = 0 by simp [sibCostAt, nums60.2.1], pow_zero, one_mul]
  refine (V_pre (pl_top _ _ _ _) (fun h => cost_top h seed t3 gd.pos hd3) s5 _ 1 fun o _ c7 _ => ?_).trans (by rw [mul_one]; exact opz)
  rw [pure_bind]; exact hks _ _

end ShrincsGolfCandidate.S2769.BudU60
