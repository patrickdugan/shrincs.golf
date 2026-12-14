import ShrincsGolfCandidate.Match.Unsent4
import ShrincsGolfCandidate.Match.UnsentPlantCalls

section
/-! # The search below a leaf of layers 1 to 3 on a stream (`UnsentPlantUp.lean`): number of calls, last call, good nodes; for `RedPlantUp2.lean` -/

namespace ShrincsGolfCandidate.S2769.Red.Unsent4

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkB
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind)

/-! ### Number of calls -/

theorem asked_runS_aux {α : Type} {f : Nat → BitVec 256} (p : OracleComp HashSpec α) {h : Hash} : ∀ i, (∀ (j : Nat) (q : Query), (runS f p i).2[j]? = some q → h q = f (i + j)) →
    asked h p = (runS f p i).2 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i _; rfl
  | query_bind q k ih =>
    intro i hh
    have e : runS f ((liftM (HashSpec.query q) : OracleComp HashSpec (BitVec 256)) >>= k) i = _ := runS_query q k i
    have step : asked h ((liftM (HashSpec.query q) : OracleComp HashSpec (BitVec 256)) >>= k) = q :: asked h (k (h q)) := asked_bind h (hQuery q) k
    erw [e] at hh ⊢
    erw [step]
    have h0 : h q = f i := hh 0 q rfl
    rw [h0, ih (f i) (i + 1) fun j q' hj => by rw [hh (j + 1) q' hj]; congr 1; omega]
/-- A hash with the stream's answers makes the stream's calls. -/
theorem asked_runS {α : Type} {f : Nat → BitVec 256} (p : OracleComp HashSpec α) {h : Hash} (hh : ∀ (j : Nat) (q : Query), (runS f p 0).2[j]? = some q → h q = f j) :
    asked h p = (runS f p 0).2 := asked_runS_aux p 0 fun j q hj => by rw [hh j q hj, Nat.zero_add]

section
variable {ok : List Nat → Bool} {f : Nat → BitVec 256} {w : WotsLeaf}

theorem callsU_len (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) : (callsU ok v f w).length ≤ w.sub.shape.cap + w.sub.shape.hard := by
  classical
  have e : asked (fun q => f ((callsU ok v f w).idxOf q)) (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height) = callsU ok v f w :=
    asked_runS _ fun j q hj => by
      change (callsU ok v f w)[j]? = some q at hj
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      rw [(once_U ok v f w).idxOf_getElem]
  rw [← e]
  obtain ⟨b, n, tl, tr, hs, -, -⟩ := geo_top w.sub
  rw [hs]
  exact Signer.fullU_calls _ _ _ b n tl tr _

/-! ### The last call -/

/-- If `p` finds a pair, its last call is the root call of that pair, and the answer is accepted. -/
def Lst (c : Ctx) (A : Judge) (k : Nat) (p : OracleComp HashSpec (Option (VT × VT))) : Prop := ∀ f i x, (runS f p i).1 = some x →
  ∃ L, (runS f p i).2 = L ++ [c.ask k 0 0 x.1.val x.2.val] ∧ A (f (i + L.length)) = true

theorem Lst.none (c : Ctx) (A : Judge) (k : Nat) : Lst c A k (pure none) := fun _ _ _ e => by cases e
theorem Lst.bind {α : Type} {c : Ctx} {A : Judge} {k : Nat} (p : OracleComp HashSpec α) {g : α → OracleComp HashSpec (Option (VT × VT))} (h : ∀ a, Lst c A k (g a)) : Lst c A k (p >>= g) := by
  intro f i x e
  rw [runS_bind] at e ⊢
  obtain ⟨L, e1, e2⟩ := h _ f _ x e
  refine ⟨(runS f p i).2 ++ L, ?_, ?_⟩
  · dsimp only; rw [e1, List.append_assoc]
  · rw [List.length_append, ← Nat.add_assoc]; exact e2
/-- One offer. -/
theorem Lst.offer {c : Ctx} {A : Judge} {k : Nat} (p : VT × VT) (j : Nat) {g : BitVec 256 → OracleComp HashSpec (Option (VT × VT))} (h : ∀ a, Lst c A k (g a)) :
    Lst c A k (hQuery (c.ask k 0 0 p.1.val p.2.val) >>= fun a => if A a then pure (some p) else if A.stop j a then pure Option.none else g a) := by
  intro f i x e
  rw [runS_bind, runS_hQuery] at e ⊢
  dsimp only [List.length_singleton] at e ⊢
  by_cases ha : A (f i) = true
  · rw [if_pos ha] at e ⊢
    obtain rfl := Option.some.inj e
    exact ⟨[], rfl, ha⟩
  · by_cases hs : A.stop j (f i) = true
    · rw [if_neg ha, if_pos hs] at e; cases e
    rw [if_neg ha, if_neg hs] at e ⊢
    obtain ⟨L, e1, e2⟩ := h _ f _ x e
    refine ⟨c.ask k 0 0 p.1.val p.2.val :: L, by rw [e1]; rfl, ?_⟩
    rw [List.length_cons, show i + (L.length + 1) = i + 1 + L.length by omega]; exact e2

theorem lst_last (c : Ctx) (A : Judge) (k : Nat) : ∀ ps j, Lst c A k (lastM c A k j ps)
  | [], _ => Lst.none c A k
  | p :: ps, j => Lst.offer p j fun _ => lst_last c A k ps _
theorem lst_try (c : Ctx) (A : Judge) (k b m : Nat) (tl tr : Tr) : ∀ n j H, Lst c A k (tryM c A (restU c A b m tl tr k) b tl tr k n j H)
  | 0, _, _ => Lst.none c A k
  | n + 1, j, H => by
    unfold tryM
    refine Lst.bind _ fun x => ?_
    split
    · unfold restU
      split_ifs
      exacts [Lst.bind _ fun _ => Lst.bind _ fun _ => lst_last c A k _ _, Lst.none c A k]
    · exact Lst.offer _ j fun _ => lst_try c A k b m tl tr n _ _
theorem lst_full (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : Lst c A k (fullU c A t k) := by
  cases t with
  | tip => exact Lst.none c A k
  | join b n tl tr => exact lst_try c A k b n tl tr n _ _

/-- The last call of a successful search is the message call of the chosen pair. -/
theorem last_call (v : CircuitVals) {p : VT × VT} (h : pairU ok f w = some p) : (callsU ok v f w)[(callsU ok v f w).length - 1]? = some (msgQ w p.1.val p.2.val) ∧
    accU ok w.l.val 0 (f ((callsU ok v f w).length - 1)) = true := by
  have e : (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height) 0).1 = some p := (sim_full _ _ _ _ _ f 0).1.trans h
  obtain ⟨L, e1, e2⟩ := lst_full _ _ _ _ f 0 p e
  have e1 : callsU ok v f w = L ++ [msgQ w p.1.val p.2.val] := e1.trans (by rw [ask_root])
  rw [e1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [Nat.zero_add] at e2
  exact ⟨by simp, e2⟩
theorem wordU_eq (v : CircuitVals) {p : VT × VT} (h : pairU ok f w = some p) : wordU ok f w = decodeHWotsTarget w.l.val 0 (f ((callsU ok v f w).length - 1)) := by
  unfold wordU
  rw [h, Option.bind_some]
  congr 3
  exact (sim_full _ _ _ _ _ f 0).2

/-! ### Good nodes -/

theorem pairU_good (v : CircuitVals) {h : Hash} {p : VT × VT} (e : pairU ok f w = some p)
    (hh : ∀ (i : Nat) (q : Query) (c : NodeCall), (callsU ok v f w)[i]? = some q → c.Ok → c.q = q → h q = f i) : PairGood h (ctxOf v w.sub) w.sub.shape w.sub.height p := by
  obtain ⟨b, n, tl, tr, hs, gl, gr⟩ := geo_top w.sub
  obtain ⟨l, r, N, G, hp, u⟩ := full_spec (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) b n tl tr w.sub.height f 0
  have ec : (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) (.join b n tl tr) w.sub.height) 0).2 = callsU ok v f w := by unfold callsU; rw [hs]
  have ep : (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) (.join b n tl tr) w.sub.height) 0).1 = some p := by
    rw [← e]; unfold pairU; rw [hs]; exact (sim_full _ _ _ _ _ f 0).1
  rw [ec] at hp
  rw [ep, List.nil_append, List.nil_append] at u
  obtain ⟨e1, e2, e3, -⟩ := u.ent p rfl
  have key : ∀ z : Rec, (z.call w.sub).Ok → Rec.out (ctxU w (ctxOf v w.sub)) z ∈ N.map nv → z.v = merkleNodeOf (h ((ctxU w (ctxOf v w.sub)).ask z.k z.i z.n z.a z.b)) := fun z o hz => by
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 hz
    obtain ⟨x1, x2⟩ := Prod.mk.inj ex
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (hp.mem_iff.2 (List.mem_append_left _ hx))
    rw [lr_get] at hj
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hj
    dsimp only at x1 x2
    rw [Nat.zero_add] at x2
    rw [← x1, hh j q _ hq o ((ask_rec o).symm.trans x1.symm)]
    exact x2.symm
  have hk : 0 < w.sub.height := (Nat.zero_le _).trans_lt (hasNode_le (by
    cases tl with
    | tip => exact gl.1
    | join => exact gl.1)).1
  rw [hs]
  have g : PairGood h (ctxU w (ctxOf v w.sub)) (.join b n tl tr) w.sub.height p := ⟨e3,
    good_of u.wl e1 fun z hz => key z (recs_ok _ gl u.wl z hz).1 (u.node.mem_iff.1 (List.mem_append_left _ (List.mem_map_of_mem hz))),
    good_of u.wr e2 fun z hz => key z (recs_ok _ gr u.wr z hz).1 (u.node.mem_iff.1 (List.mem_append_right _ (List.mem_map_of_mem hz)))⟩
  refine Signer.pair_congr h (c := ctxU w (ctxOf v w.sub)) (c' := ctxOf v w.sub) rfl hk (fun j hj => ?_) g
  funext i n a b
  exact if_neg hj.ne
end

end ShrincsGolfCandidate.S2769.Red.Unsent4

end

/-!
# The signer's search in any tree: T3 to T7 of `RedPlantTree2.lean` for `callsOf`, `pairA`, `chosenA` (`RedPlantUp2.lean`)

From `Unsent4.lean` below the leaves of layers 1 to 3, and from packages B and C in the other trees.
-/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red.Unsent4

/-- Different leaves have different trees below. -/
theorem sub_injA {w w' : WotsLeaf} (h : w.sub = w'.sub) : w = w' := by
  unfold WotsLeaf.sub at h
  obtain ⟨⟨l, hl⟩, t, f⟩ := w
  obtain ⟨⟨l', hl'⟩, t', f'⟩ := w'
  dsimp only at h
  obtain ⟨rfl, hb⟩ : l = l' ∧ WotsLeaf.below ⟨⟨l, hl⟩, t, f⟩ = WotsLeaf.below ⟨⟨l', hl'⟩, t', f'⟩ := by
    by_cases h0 : l = 0 <;> by_cases h0' : l' = 0
    · rw [dif_pos h0, dif_pos h0'] at h
      injection h with e
      exact ⟨h0.trans h0'.symm, Fin.mk.inj e⟩
    · rw [dif_pos h0, dif_neg h0'] at h; cases h
    · rw [dif_neg h0, dif_pos h0'] at h; cases h
    · rw [dif_neg h0, dif_neg h0'] at h
      injection h with e1 e2
      obtain rfl : l = l' := by have := Fin.mk.inj e1; omega
      exact ⟨rfl, Fin.mk.inj (eq_of_heq e2)⟩
  have b1 := lt_of_lt_of_le f.isLt (htN_le_pow l hl)
  have b2 := lt_of_lt_of_le f'.isLt (htN_le_pow l hl)
  unfold WotsLeaf.below at hb
  dsimp only at hb b1 b2
  have e3 := congrArg (· % 2 ^ htHeight l) hb
  have e4 := congrArg (· / 2 ^ htHeight l) hb
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at e3
  simp only [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt b1, Nat.div_eq_of_lt b2, Nat.zero_add] at e4
  rw [Fin.ext e3, Fin.ext e4]
/-- The 2,762 form, for files outside `Red*`. -/
theorem sub_inj {w w' : WotsLeaf} (_h0 : w.l.val ≠ 0) (_h0' : w'.l.val ≠ 0) (h : w.sub = w'.sub) : w = w' := sub_injA h

theorem up_some {t : STree} {w : WotsLeaf} (h : t.up = some w) : w.sub = t := by
  unfold STree.up at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  exact hx.choose_spec
theorem sub_up (w : WotsLeaf) : w.sub.up = some w := by
  have hx : ∃ w' : WotsLeaf, w'.sub = w.sub := ⟨w, rfl⟩
  unfold STree.up
  rw [dif_pos hx, sub_injA hx.choose_spec]
/-- The 2,762 form, for files outside `Red*`. -/
theorem up_sub {w : WotsLeaf} (_h0 : w.l.val ≠ 0) : w.sub.up = some w := sub_up w
/-- The top tree takes its first pair, as before. -/
theorem up_top : topTree.up = none := by
  by_contra h
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
  have h1 := up_some hw
  unfold WotsLeaf.sub topTree at h1
  by_cases h0 : w.l.val = 0
  · rw [dif_pos h0] at h1; cases h1
  rw [dif_neg h0] at h1
  injection h1 with e1 e2
  have e := congrArg Fin.val e1
  change w.l.val - 1 = 3 at e
  have := w.l.isLt
  omega
/-- A few-time top hangs below its leaf of layer 0. -/
theorem up_fts (pos : PosN) : (STree.fts pos).up = some (ftsLeaf pos) := by
  rw [← ftsLeaf_sub]; exact sub_up _
section
variable {v v' : CircuitVals} {f f' : TimeN → BitVec 256} {t t' : STree}

theorem callsOf_some {w : WotsLeaf} (h : t.up = some w) : callsOf v f t = callsU (skipOK w.l.val) v (stream f) w := by unfold callsOf; rw [h]
theorem callsOf_none (h : t.up = none) : callsOf v f t = srchCalls v f t := by unfold callsOf; rw [h]
theorem pairA_some {w : WotsLeaf} (h : t.up = some w) : pairA f t = pairU (skipOK w.l.val) (stream f) w := by unfold pairA; rw [h]
theorem pairA_none (h : t.up = none) : pairA f t = pairOf f t := by unfold pairA; rw [h]

/-- T5. Every call is a node call of the tree or the message hash above it. -/
theorem callsOf_ok {q : Query} (h : q ∈ callsOf v f t) : (∃ c : NodeCall, c.Ok ∧ c.t = t ∧ c.q = q) ∨ ∃ w a b, t.up = some w ∧ q = msgQ w a b := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu] at h
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h
    exact .inl (PkB.srchCalls_ok hj)
  · rw [callsOf_some hu] at h
    rcases callsU_ok h with ⟨c, h1, h2, h3⟩ | ⟨a, b, h1⟩
    · exact .inl ⟨c, h1, h2.trans (up_some hu), h3⟩
    · exact .inr ⟨w, a, b, rfl, h1⟩
theorem callsOf_tree {q : Query} (h : q ∈ callsOf v f t) (h' : q ∈ callsOf v' f' t') : t = t' := by
  rcases callsOf_ok h with ⟨c, hc, e, rfl⟩ | ⟨w, a, b, e, rfl⟩ <;> rcases callsOf_ok h' with ⟨d, hd, e', q'⟩ | ⟨w', a', b', e', q'⟩
  · rw [← e, ← e', PkACD.nodeCall_inj hc hd q'.symm]
  · exact absurd q' (node_ne_msg _ _ _ _)
  · exact absurd q' (node_ne_msg _ _ _ _)
  · rw [← (up_some e), ← (up_some e'), (msgQ_inj q').1]
theorem callsOf_site (s : Site) (xs : List Node) (hx : xs.length = (parents s).length) : siteQuery s xs ∉ callsOf v f t := fun h => by
  rcases callsOf_ok h with ⟨c, hc, -, e⟩ | ⟨w, a, b, -, e⟩
  · exact PkACD.node_ne_site hc s xs hx e.symm
  · have e1 := PkACD.queryTag_siteQuery s xs
    rw [e, msgQ, PkACD.queryTag_wotsQuery] at e1
    exact absurd e1 (by decide)
/-- T4. **No input is hashed twice.** -/
theorem callsOf_once (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : (callsOf v f t).Nodup := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu]; exact PkB.search_once v f t
  · rw [callsOf_some hu]; exact once_U _ v _ w
/-- T3. Room for all calls: at most `mTop` message calls and `Tr.hard` node calls. `restU` takes what the lazy phase has left. -/
theorem callsOf_len (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : (callsOf v f t).length ≤ TIMES := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu]; exact (PkB.search_len (ctxOf v t) t.shape t.height (stream f)).trans (PkB.hard_lt t).le
  · rw [callsOf_some hu]
    refine (callsU_len _ v _ w).trans ?_
    have e : ∀ l : Fin 4, (htShape l.val).cap + (htShape l.val).hard ≤ TIMES := by decide +kernel
    unfold WotsLeaf.sub
    split
    · show (ftsShape (posULog w.below)).cap + (ftsShape (posULog w.below)).hard ≤ TIMES
      have h4 : 4 ≤ posULog w.below := Nat.le_add_right _ _
      have h6 := posULog_le w.below
      generalize posULog w.below = u at h4 h6 ⊢
      interval_cases u <;> decide +kernel
    · exact e ⟨w.l.val - 1, by omega⟩
/-- T1. A place depends on earlier answers only. -/
theorem callsOf_dep {n : Nat} (h : ∀ i < n, stream f i = stream f' i) : (callsOf v f t)[n]? = (callsOf v f' t)[n]? := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu, callsOf_none hu]; exact PkB.runS_dep _ h
  · rw [callsOf_some hu, callsOf_some hu]; exact callsU_dep h
/-- T7. **Twin rule**, with the message hash among the calls. -/
theorem chosenA_alone {c : NodeCall} (hk : c.Ok) {j : Nat} {x : VT} (hx : chosenA f c.t c.k c.i = some x) (hc : (callsOf v f c.t)[j]? = some c.q)
    (hv : merkleNodeOf (stream f j) = x.val) : madeOf v c.t c.k c.i x = some (c.n, c.a, c.b) := by
  unfold chosenA at hx
  rcases hu : c.t.up with _ | w
  · rw [callsOf_none hu] at hc; rw [pairA_none hu] at hx
    exact PkB.chosen_alone hk hx hc hv
  · rw [callsOf_some hu] at hc; rw [pairA_some hu] at hx
    have ht := (up_some hu).symm
    exact chosen_aloneU hk ht (by unfold chosenU; rw [← ht]; exact hx) hc hv
/-- T6. Every chosen node is the hash of what lies below it. -/
theorem pairA_good (v : CircuitVals) {h : Hash} {p : VT × VT} (e : pairA f t = some p)
    (hh : ∀ (i : Nat) (q : Query) (c : NodeCall), (callsOf v f t)[i]? = some q → c.Ok → c.q = q → h q = stream f i) : PairGood h (ctxOf v t) t.shape t.height p := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu] at hh; rw [pairA_none hu] at e
    exact PkB.pair_good v e fun i q hq => by
      obtain ⟨c, hc, -, e⟩ := PkB.srchCalls_ok hq
      exact hh i q c hq hc e
  · rw [callsOf_some hu] at hh; rw [pairA_some hu] at e
    have g := pairU_good v e hh
    rwa [(up_some hu)] at g
end

/-- The word of a leaf exists exactly when the search below it succeeds. -/
theorem wordU_isSome (l : WotsLeaf) (f : Nat → BitVec 256) : (wordU (skipOK l.l.val) f l).isSome = (pairU (skipOK l.l.val) f l).isSome := by
  rcases h : pairU (skipOK l.l.val) f l with _ | p
  · unfold wordU; rw [h]; rfl
  · have v : CircuitVals := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    have ha := (last_call v h).2
    rw [wordU_eq v h]
    change Option.any _ _ = true at ha
    rcases hd : decodeHWotsTarget l.l.val 0 (f ((callsU (skipOK l.l.val) v f l).length - 1)) with _ | ds
    · rw [hd] at ha; cases ha
    · rfl
/-- It is the answer to the chosen pair, and `skipOK` takes it. -/
theorem wordU_spec {w : WotsLeaf} {f : Nat → BitVec 256} {ds : List Nat} (v : CircuitVals) (h : wordU (skipOK w.l.val) f w = some ds) : skipOK w.l.val ds = true ∧
    ∃ (p : VT × VT) (j : Nat), pairU (skipOK w.l.val) f w = some p ∧ (callsU (skipOK w.l.val) v f w)[j]? = some (msgQ w p.1.val p.2.val) ∧
      decodeHWotsTarget w.l.val 0 (f j) = some ds := by
  rcases hp : pairU (skipOK w.l.val) f w with _ | p
  · unfold wordU at h; rw [hp] at h; cases h
  · obtain ⟨h1, h2⟩ := last_call v hp
    rw [wordU_eq v hp] at h
    change Option.any _ _ = true at h2
    rw [h] at h2
    exact ⟨h2, p, _, rfl, h1, h⟩

end ShrincsGolfCandidate.S2769.Red
