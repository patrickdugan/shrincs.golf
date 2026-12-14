import ShrincsGolfCandidate.Match.RedPkFCalls
import ShrincsGolfCandidate.Match.RedPlantUp2
import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.UnsentLeak3
import ShrincsGolfCandidate.Match.RedPkESite

section
/-!
# What a call of a search without a sent counter hashes (`UnsentBill1.lean`)
`callA_inputs`: a node call hashes the two values below a nonce node, or the values of two different answers of the search. `msgA_inputs`: a message call hashes two such
values, also if its answer is rejected. `topA_inputs`: so does the chosen pair.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkF

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkB ShrincsGolfCandidate.S2769.Red.Unsent4
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

/-! ### Two contexts that agree below the root -/

section
variable {c c' : Ctx} (hv : c.lv = c'.lv)
include hv

theorem next_ctx : ∀ (tr : Tr) (k i : Nat) (s : St), (∀ j ≤ k, c.ask j = c'.ask j) → nextM c tr k i s = nextM c' tr k i s
  | .tip r, k, i, .tip s, h => by unfold nextM; rw [h k le_rfl, hv]
  | .join b n tl tr, k, i, .join s l r xs ys q, h => by
    have e1 : nextM c tl (k - 1) (2 * i) = nextM c' tl (k - 1) (2 * i) := funext fun s => next_ctx tl _ _ s fun j hj => h j (by omega)
    have e2 : nextM c tr (k - 1) (2 * i + 1) = nextM c' tr (k - 1) (2 * i + 1) := funext fun s => next_ctx tr _ _ s fun j hj => h j (by omega)
    unfold nextM; rw [h k le_rfl, e1, e2]
  | .tip _, _, _, .join .., _ => rfl
  | .join .., _, _, .tip _, _ => rfl

omit hv in
theorem add_ctx {k : Nat} (h : c.ask k = c'.ask k) (i : Nat) : ∀ ps m, addM c k i ps m = addM c' k i ps m
  | [], _ => rfl
  | p :: ps, m => by unfold addM; rw [h, add_ctx h i ps m]; simp only [add_ctx h i ps]

theorem batch_ctx : ∀ (tr : Tr) (k i : Nat) (s : St), (∀ j ≤ k, c.ask j = c'.ask j) → batchM c tr k i s = batchM c' tr k i s
  | .tip r, k, i, .tip s, h => by unfold batchM; rw [h k le_rfl, hv]
  | .join b n tl tr, k, i, .join s l r xs ys q, h => by
    unfold batchM
    rw [batch_ctx tl _ _ l fun j hj => h j (by omega), batch_ctx tr _ _ r fun j hj => h j (by omega)]
    simp only [add_ctx (h k le_rfl)]
  | .tip _, _, _, .join .., _ => rfl
  | .join .., _, _, .tip _, _ => rfl
end

/-! ### The whole search -/

section
variable {t : STree} {v : CircuitVals} {c : Ctx} {A : Judge} {b : Nat} {tl tr : Tr} {k : Nat}

/-- The result and every call have their values from the log `T`. -/
def RS (t : STree) (v : CircuitVals) (c : Ctx) (k : Nat) (T : Facts) (o : Option (VT × VT)) (M : List (Query × Node)) : Prop :=
  (∀ p, o = some p → LV t T (k - 1) 0 p.1.val ∧ LV t T (k - 1) 1 p.2.val) ∧
    ∀ x ∈ M, Sup t v T x.1 ∨ ∃ a b, x.1 = c.ask k 0 0 a b ∧ LV t T (k - 1) 0 a ∧ LV t T (k - 1) 1 b

theorem last_sup : ∀ (ps : List (VT × VT)) (j : Nat), Sp (lastM c A k j ps) fun o M => ∀ T : Facts, (∀ x ∈ M, T x) → (∀ p ∈ ps, LV t T (k - 1) 0 p.1.val ∧ LV t T (k - 1) 1 p.2.val) → RS t v c k T o M
  | [], _ => Sp.pure fun T _ _ => ⟨fun _ h => (by cases h), by simp⟩
  | p :: ps, j => by
    refine Sp.bind (Q := fun a M => M = [(c.ask k 0 0 p.1.val p.2.val, merkleNodeOf a)]) (Sp.query fun a => rfl) ?_
    rintro a M rfl
    split_ifs
    · refine Sp.pure fun T _ hp => ⟨fun q e => ?_, fun x hx => ?_⟩
      · obtain rfl := Option.some.inj e; exact hp p List.mem_cons_self
      · rw [List.append_nil, List.mem_singleton] at hx; rw [hx]; exact .inr ⟨_, _, rfl, hp p List.mem_cons_self⟩
    · refine Sp.pure fun T _ hp => ⟨fun q e => (by cases e), fun x hx => ?_⟩
      rw [List.append_nil, List.mem_singleton] at hx; rw [hx]; exact .inr ⟨_, _, rfl, hp p List.mem_cons_self⟩
    · refine (last_sup ps _).mono fun o M f T hT hp => ?_
      obtain ⟨f1, f2⟩ := f T (all_append.1 hT).2 fun q hq => hp q (List.mem_cons_of_mem _ hq)
      refine ⟨f1, all_append.2 ⟨fun x hx => ?_, f2⟩⟩
      rw [List.mem_singleton.1 hx]; exact .inr ⟨_, _, rfl, hp p List.mem_cons_self⟩

variable (hv : c.lv = (ctxOf v t).lv) (ha : ∀ j ≤ k - 1, c.ask j = (ctxOf v t).ask j) (gl : Geo t tl (k - 1) 0) (gr : Geo t tr (k - 1) 1)
include hv ha gl gr

theorem rest_sup (n j : Nat) (H : Half) : Sp (restU c A b n tl tr k j H) fun o M => ∀ T : Facts, (∀ x ∈ M, T x) → HG t T tl tr (k - 1) 0 1 H → RS t v c k T o M := by
  unfold restU
  split_ifs
  swap
  · exact Sp.pure fun T _ _ => ⟨fun _ h => (by cases h), by simp⟩
  rw [batch_ctx hv tl _ _ _ ha]
  simp only [batch_ctx hv tr _ _ _ ha]
  refine (batch_sup tl _ _ gl H.l).bind fun L M1 hl => (batch_sup tr _ _ gr H.r).bind fun R' M2 hr => (last_sup (t := t) (v := v) _ _).mono fun o M f T hT h => ?_
  rw [all_append, all_append] at hT
  obtain ⟨-, l1, l2⟩ := hl T hT.1 h.l
  obtain ⟨-, r1, r2⟩ := hr T hT.2.1 h.r
  obtain ⟨f1, f2⟩ := f T hT.2.2 fun p hp => by
    obtain ⟨m1, m2, -⟩ := mem_pairs (List.mem_filter.1 (List.mem_of_mem_take hp)).1
    exact ⟨l1 _ m1, r1 _ m2⟩
  exact ⟨f1, all_append.2 ⟨fun x hx => .inl (l2 x hx), all_append.2 ⟨fun x hx => .inl (r2 x hx), f2⟩⟩⟩

theorem try_sup (m : Nat) : ∀ (n j : Nat) (H : Half), Sp (tryM c A (restU c A b m tl tr k) b tl tr k n j H) fun o M => ∀ T : Facts, (∀ x ∈ M, T x) → HG t T tl tr (k - 1) 0 1 H → RS t v c k T o M
  | 0, _, _ => Sp.pure fun T _ _ => ⟨fun _ h => (by cases h), by simp⟩
  | n + 1, j, H => by
    have e1 : nextM c tl (k - 1) (2 * 0) = nextM (ctxOf v t) tl (k - 1) 0 := funext fun s => next_ctx hv tl _ _ s ha
    have e2 : nextM c tr (k - 1) (2 * 0 + 1) = nextM (ctxOf v t) tr (k - 1) 1 := funext fun s => next_ctx hv tr _ _ s ha
    unfold tryM
    rw [e1, e2]
    refine (fill_sup (next_sup tl (k - 1) 0 gl) (next_sup tr (k - 1) 1 gr) _ H).bind fun ⟨ok, h⟩ M f => ?_
    dsimp only at f ⊢
    split
    · refine (rest_sup hv ha gl gr m j h).mono fun o M' g T hT hH => ?_
      rw [all_append] at hT
      obtain ⟨f1, f2⟩ := f T hT.1 hH
      obtain ⟨g1, g2⟩ := g T hT.2 f1
      exact ⟨g1, all_append.2 ⟨fun x hx => .inl (f2 x hx), g2⟩⟩
    · rename_i p q hq
      refine Sp.bind (Q := fun a M => M = [(c.ask k 0 0 p.1.val p.2.val, merkleNodeOf a)]) (Sp.query fun a => rfl) ?_
      rintro a M' rfl
      have hp : ∀ {T : Facts}, HG t T tl tr (k - 1) 0 1 h → LV t T (k - 1) 0 p.1.val ∧ LV t T (k - 1) 1 p.2.val := fun g => g.q p (by rw [hq]; exact List.mem_cons_self)
      split_ifs
      · refine Sp.pure fun T hT hH => ?_
        rw [List.append_nil] at hT ⊢
        obtain ⟨f1, f2⟩ := f T (all_append.1 hT).1 hH
        refine ⟨fun p' e => ?_, all_append.2 ⟨fun x hx => .inl (f2 x hx), fun x hx => ?_⟩⟩
        · obtain rfl := Option.some.inj e; exact hp f1
        · rw [List.mem_singleton.1 hx]; exact .inr ⟨_, _, rfl, hp f1⟩
      · refine Sp.pure fun T hT hH => ?_
        rw [List.append_nil] at hT ⊢
        obtain ⟨f1, f2⟩ := f T (all_append.1 hT).1 hH
        refine ⟨fun p' e => (by cases e), all_append.2 ⟨fun x hx => .inl (f2 x hx), fun x hx => ?_⟩⟩
        rw [List.mem_singleton.1 hx]; exact .inr ⟨_, _, rfl, hp f1⟩
      · refine (try_sup m n _ { h with q := q }).mono fun o M' g T hT hH => ?_
        rw [all_append, all_append] at hT
        obtain ⟨f1, f2⟩ := f T hT.1 hH
        obtain ⟨g1, g2⟩ := g T hT.2.2 ⟨f1.l, f1.r, f1.xs, f1.ys, fun p' hp' => f1.q p' (by rw [hq]; exact List.mem_cons_of_mem _ hp')⟩
        refine ⟨g1, all_append.2 ⟨fun x hx => .inl (f2 x hx), all_append.2 ⟨fun x hx => ?_, g2⟩⟩⟩
        rw [List.mem_singleton.1 hx]; exact .inr ⟨_, _, rfl, hp f1⟩
end

/-! ### On the table of a tree -/

/-- The log of the signer's search in `t`. -/
def LogA (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : Facts := fun x => ∃ j : TimeN, (callsOf v f t)[j.val]? = some x.1 ∧ x.2 = merkleNodeOf (f j)

theorem log_all {v : CircuitVals} {f : TimeN → BitVec 256} {t : STree} : ∀ x ∈ lg (stream f) 0 (callsOf v f t), LogA v f t x := fun x hx => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  rw [lg_get] at hj
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hj
  have hj := (List.getElem?_eq_some_iff.1 hq).1.trans_le (callsOf_len v f t)
  refine ⟨⟨j, hj⟩, hq, ?_⟩
  dsimp only
  rw [Nat.zero_add]; unfold stream; congr 2; exact Fin.ext (Nat.mod_eq_of_lt hj)

theorem logA_up (v : CircuitVals) (f : TimeN → BitVec 256) {t : STree} {w : WotsLeaf} (hu : t.up = some w) :
    (∀ p, pairA f t = some p → LV t (LogA v f t) (t.height - 1) 0 p.1.val ∧ LV t (LogA v f t) (t.height - 1) 1 p.2.val) ∧
      ∀ q ∈ callsOf v f t, Sup t v (LogA v f t) q ∨ ∃ a b, q = msgQ w a b ∧ LV t (LogA v f t) (t.height - 1) 0 a ∧ LV t (LogA v f t) (t.height - 1) 1 b := by
  obtain rfl := up_some hu
  obtain ⟨b, n, tl, tr, hs, gl, gr⟩ := geo_top w.sub
  have h0 : 0 < w.sub.height := by
    cases tl with
    | tip r => obtain ⟨g, -⟩ := gl; have := (hasNode_le g).1; omega
    | join => obtain ⟨g, -⟩ := gl; have := (hasNode_le g).1; omega
  have h := try_sup (t := w.sub) (v := v) (c := ctxU w (ctxOf v w.sub)) (A := accU (skipOK w.l.val) w.l.val 0) (b := b) (k := w.sub.height) rfl
    (fun j hj => by funext i n a b; exact if_neg (by omega)) gl gr n n SKIP_K ⟨St.init tl, St.init tr, [], [], []⟩ (stream f) 0
  have e : pairA f w.sub = (runS (stream f) (fullU (ctxU w (ctxOf v w.sub)) (accU (skipOK w.l.val) w.l.val 0) (.join b n tl tr) w.sub.height) 0).1 := by
    rw [pairA_some hu]; unfold pairU; rw [hs]; exact (sim_full _ _ _ _ _ _ 0).1
  have e' : callsOf v f w.sub = (runS (stream f) (fullU (ctxU w (ctxOf v w.sub)) (accU (skipOK w.l.val) w.l.val 0) (.join b n tl tr) w.sub.height) 0).2 := by
    rw [callsOf_some hu]; unfold callsU; rw [hs]
  unfold fullU searchU at e e'
  rw [← e, ← e'] at h
  obtain ⟨h1, h2⟩ := h (LogA v f w.sub) log_all ⟨gd_init _ _ _ _, gd_init _ _ _ _, by simp, by simp, by simp⟩
  refine ⟨h1, fun q hq => ?_⟩
  rw [← lg_fst (f := stream f) 0 (callsOf v f w.sub)] at hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  rcases h2 x hx with h | ⟨a, b, e, h⟩
  · exact .inl h
  · exact .inr ⟨a, b, e.trans (ask_root _ _ _ _ _), h⟩

section
variable {t : STree} {v : CircuitVals} {f : TimeN → BitVec 256}

theorem two_of_LA {k i i' : Nat} {a b : Node} (hi : i ≠ i') (ha : LV t (LogA v f t) k i a) (hb : LV t (LogA v f t) k i' b) : TwoIn f a b := by
  obtain ⟨n, x, y, o, j, h1, h2⟩ := ha
  obtain ⟨n', x', y', o', j', h1', h2'⟩ := hb
  refine ⟨j, j', fun e => hi ?_, h2.symm, h2'.symm⟩
  rw [e] at h1
  exact (PkB.ask_inj o o' (Option.some.inj (h1.symm.trans h1'))).2.1

/-- **The chosen top pair**: two different answers. -/
theorem topA_inputs {p : Node × Node} (h : topA f t = some p) : TwoIn f p.1 p.2 := by
  rcases hu : t.up with _ | w
  · unfold topA at h; rw [pairA_none hu] at h; exact top_inputs h
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := (logA_up ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ f hu).1 q hq
    exact two_of_LA (by decide) h1 h2

/-- **The inputs of a node call.** -/
theorem callA_inputs {c : NodeCall} (hk : c.Ok) (h : c.q ∈ callsOf v f c.t) :
    (∃ u, c.t.inputs c.k c.i = some u ∧ labelNode v u.1 = c.a ∧ labelNode v u.2 = c.b) ∨ c.t.inputs c.k c.i = none ∧ TwoIn f c.a c.b := by
  rcases hu : c.t.up with _ | w
  · rw [callsOf_none hu] at h; exact call_inputs hk h
  rcases (logA_up v f hu).2 _ h with (⟨k, i, n, u, o, hi, e⟩ | ⟨k, i, a, b, o, hi, e, ha, hb⟩) | ⟨a, b, e, -⟩
  · obtain ⟨rfl, rfl, -, e1, e2⟩ := PkB.ask_inj hk o e
    exact .inl ⟨u, hi, e1.symm, e2.symm⟩
  · obtain ⟨rfl, rfl, -, rfl, rfl⟩ := PkB.ask_inj hk o e
    exact .inr ⟨hi, two_of_LA (by omega) ha hb⟩
  · exact absurd e (node_ne_msg _ _ _ _)

/-- **The inputs of a message call**, whatever its counter. -/
theorem msgA_inputs {w : WotsLeaf} {n : Nat} (hn : n < 2 ^ 24) {a b : Node} (h : wotsQuery w n a b ∈ callsOf v f t) : TwoIn f a b := by
  rcases hu : t.up with _ | w'
  · rcases callsOf_ok h with ⟨c, -, -, e⟩ | ⟨w', a', b', e, -⟩
    · have e1 := PkACD.queryTag_node c
      rw [e, PkACD.queryTag_wotsQuery] at e1
      exact absurd e1 (by decide)
    · rw [hu] at e; cases e
  have key : ∀ c : NodeCall, c.q ≠ wotsQuery w n a b := fun c e => by
    have e1 := PkACD.queryTag_node c
    rw [e, PkACD.queryTag_wotsQuery] at e1
    exact absurd e1 (by decide)
  rcases (logA_up v f hu).2 _ h with (⟨k, i, n, u, o, hi, e⟩ | ⟨k, i, a, b, o, hi, e, -⟩) | ⟨a', b', e, ha, hb⟩
  · exact absurd e.symm (key ⟨t, _, _, _, _, _⟩)
  · exact absurd e.symm (key ⟨t, _, _, _, _, _⟩)
  · obtain ⟨-, -, rfl, rfl⟩ := PkACD.wotsQuery_inj hn (by decide) e
    exact two_of_LA (by decide) ha hb
end

end ShrincsGolfCandidate.S2769.Red.PkF

end

/-!
# A hidden search, given that it succeeds or fails (`UnsentBill2.lean`)
`Seen.al` fixes for each search below a leaf (layers 0 to 3) whether it succeeds (`Fix`). Otherwise an unpublished search is uniform, so this costs one factor `1 / Pr[Fix]`
(`cond_le`): at most 2 if the search succeeds, at most `2 ^ 60` if it fails, and 1 for a search that `al` does not fix.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkF

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Red (Gen.Free Gen.unif Gen.prob_unif Gen.prob_uniform Gen.card_ne_zero')
open scoped ENNReal

abbrev Strm : Type := TimeN → BitVec 256

/-- What `al` says about the stream of `t`. -/
def Fix (w0 : Plant) (t : STree) (f : Strm) : Prop := t.up.isSome → (pairA f t).isSome = (pairA (w0.sr t) t).isSome

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

open Classical in
noncomputable def putS (t : STree) (w : Plant) (f : Strm) : Plant := { w with sr := Function.update w.sr t f }

theorem fix_seen {t : STree} {w : Plant} (h : Seen sd sw w0 w) : Fix w0 t (w.sr t) := fun hu => by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hu
  obtain rfl := up_some hf
  exact h.al f

/-- The class without `Fix` at `t`. -/
def Wide (sd : List GoodDigest) (sw : Words) (w0 : Plant) (t : STree) (w : Plant) : Prop := ∃ f, Seen sd sw w0 (putS t w f)

theorem put_put (t : STree) (w : Plant) (f g : Strm) : putS t (putS t w f) g = putS t w g := by unfold putS; simp only [Function.update_idem]
theorem put_self (t : STree) (w : Plant) : putS t w (w.sr t) = w := by unfold putS; simp only [Function.update_eq_self]

theorem wide_free (t : STree) : Gen.Free (Wide sd sw w0 t) (fun w => w.sr t) (putS t) :=
  ⟨fun _ _ => by unfold putS; exact Function.update_self .., fun w f g => put_put t w f g, put_self t, fun w u ⟨f, h⟩ => ⟨f, by rw [put_put]; exact h⟩⟩

theorem seen_iff {t : STree} (ht : ¬ Pub sd sw t) (w : Plant) : Seen sd sw w0 w ↔ Wide sd sw w0 t w ∧ Fix w0 t (w.sr t) := by
  refine ⟨fun h => ⟨⟨w.sr t, by rw [put_self]; exact h⟩, fix_seen h⟩, fun ⟨⟨f, h⟩, hb⟩ => ?_⟩
  have e : ∀ x, x ≠ t → (putS t w f).sr x = w.sr x := fun x hx => Function.update_of_ne hx _ _
  refine ⟨h.gs, h.fe, h.av, h.merge, fun x hx => (e x fun a => ht (a ▸ hx)).symm.trans (h.sr x hx), h.rt, fun g => ?_, h.mid⟩
  by_cases hg : g.sub = t
  · rw [hg]; exact hb (by rw [← hg, sub_up g]; rfl)
  · rw [← e _ hg]; exact h.al g

/-- **One hidden search, given everything shown.** -/
theorem cond_le {t : STree} (ht : ¬ Pub sd sw t) (E : Strm → Prop) : Pr[fun w => E (w.sr t) | rem sd sw w0] ≤ Pr[E | $ᵗ Strm] / Pr[Fix w0 t | $ᵗ Strm] := by
  have hw : ∃ w, Wide sd sw w0 t w := ⟨w0, w0.sr t, by rw [put_self]; exact Seen.refl w0⟩
  have : Nonempty {w // Wide sd sw w0 t w} := ⟨⟨_, hw.choose_spec⟩⟩
  have a1 := (wide_free (sd := sd) (sw := sw) (w0 := w0) t).prob hw (Fix w0 t)
  have a2 := (wide_free (sd := sd) (sw := sw) (w0 := w0) t).prob hw fun f => Fix w0 t f ∧ E f
  have c1 : Nat.card {w // Seen sd sw w0 w} = Nat.card {w // Wide sd sw w0 t w ∧ Fix w0 t (w.sr t)} := Nat.card_congr (Equiv.subtypeEquivRight (seen_iff ht))
  have c2 : Nat.card {w // Seen sd sw w0 w ∧ E (w.sr t)} = Nat.card {w // Wide sd sw w0 t w ∧ Fix w0 t (w.sr t) ∧ E (w.sr t)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun w => by rw [seen_iff ht, and_assoc])
  rw [Gen.prob_unif] at a1 a2
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right (probEvent_mono (p := fun f => Fix w0 t f ∧ E f) fun f _ h => h.2) _)
  rw [← a1, ← a2]
  unfold rem
  rw [Gen.prob_unif, c1, c2]
  simp only [div_eq_mul_inv]
  have n0 := Gen.card_ne_zero' {w // Wide sd sw w0 t w}
  have nt : (Nat.card {w // Wide sd sw w0 t w} : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (.inr (ENNReal.inv_ne_top.2 n0)) (.inr (ENNReal.inv_ne_zero.2 nt)), inv_inv, mul_mul_mul_comm, ENNReal.inv_mul_cancel n0 nt, mul_one]

open Classical in
/-- Cost of knowing whether the search in `t` succeeds. -/
noncomputable def fac (w0 : Plant) (t : STree) : ℝ≥0∞ := if t.up = none then 1 else if (pairA (w0.sr t) t).isSome then 2 else 2 ^ 60

theorem fac_le (w0 : Plant) (t : STree) : fac w0 t ≤ if (pairA (w0.sr t) t).isSome then 2 else 2 ^ 60 := by
  unfold fac
  split_ifs <;> first | exact le_rfl | exact one_le_two | exact one_le_pow₀ one_le_two
theorem one_le_fac (w0 : Plant) (t : STree) : 1 ≤ fac w0 t := by
  unfold fac
  split_ifs <;> first | exact le_rfl | exact one_le_two | exact one_le_pow₀ one_le_two

/-- **Hypothesis: layer 0 of `Leak.alive` and `Leak.dead`** (lane B adds them to `UnsentLeak3.lean`). The search below a leaf of layer 0, in its few-time top,
succeeds at least half the time and fails with chance at least `2 ^ -60`. `Leak0.alive0` and `Leak0.dead0` (`Unsent0Law.lean`, with `2 ^ -28`) state this for
`pair0`, which is `pairU` by `top0_eq`. -/
def Law0 : Prop := ∀ w : WotsLeaf, w.l.val = 0 →
  1 / 2 ≤ Pr[fun f : Strm => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ Strm] ∧ 1 / 2 ^ 60 ≤ Pr[fun f : Strm => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ Strm]

theorem div_fix (hL : Law0) (w0 : Plant) (t : STree) (x : ℝ≥0∞) : x / Pr[Fix w0 t | $ᵗ Strm] ≤ fac w0 t * x := by
  have key : ∀ a : ℝ≥0∞, 1 / a ≤ Pr[Fix w0 t | $ᵗ Strm] → x / Pr[Fix w0 t | $ᵗ Strm] ≤ a * x := fun a h => by
    rw [div_eq_mul_inv, mul_comm a]
    refine mul_le_mul_right ?_ _
    rw [← inv_inv a, ENNReal.inv_le_inv, ← one_div]; exact h
  unfold fac
  by_cases hu : t.up = none
  · rw [if_pos hu]
    refine key 1 (le_of_eq ?_)
    rw [div_one, eq_comm, probEvent_eq_one_iff]
    exact ⟨by simp, fun f _ h => by rw [hu] at h; cases h⟩
  · rw [if_neg hu]
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hu
    have hA : 1 / 2 ≤ Pr[fun f : Strm => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ Strm] := by
      by_cases h0 : w.l.val = 0
      · exact (hL w h0).1
      · exact Leak.alive w h0
    have hD : 1 / 2 ^ 60 ≤ Pr[fun f : Strm => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ Strm] := by
      by_cases h0 : w.l.val = 0
      · exact (hL w h0).2
      · exact Leak.dead w h0
    split_ifs with ha
    · refine key _ (hA.trans (probEvent_mono fun f _ h _ => ?_))
      rw [ha, pairA_some hw]; exact h
    · refine key _ (hD.trans (probEvent_mono fun f _ h _ => ?_))
      rw [Bool.eq_false_iff.2 ha, pairA_some hw, h]; rfl

/-- Two answers of a uniform stream are independent. -/
theorem answers_unif {i j : TimeN} (hij : i ≠ j) {A B : BitVec 256 → Prop} {a b : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) (hB : Pr[B | $ᵗ BitVec 256] ≤ b) :
    Pr[fun f : Strm => A (f i) ∧ B (f j) | $ᵗ Strm] ≤ a * b := by
  have F : Gen.Free (Ω := Strm) (fun _ => True) (fun f => (f i, f j)) fun f u => Function.update (Function.update f i u.1) j u.2 := by
    refine ⟨fun f u => ?_, fun f u u' => ?_, fun f => ?_, fun _ _ _ => trivial⟩
    · rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
    · rw [Function.update_comm hij, Function.update_idem, Function.update_comm hij.symm, Function.update_idem]
    · rw [Function.update_eq_self, Function.update_eq_self]
  refine le_trans (le_of_eq ?_) (F.pair_le ⟨fun _ => 0, trivial⟩ hA hB)
  rw [Gen.prob_uniform, Gen.prob_unif, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Strm => trivial)]
  simp only [true_and]

end ShrincsGolfCandidate.S2769.Red.PkF
