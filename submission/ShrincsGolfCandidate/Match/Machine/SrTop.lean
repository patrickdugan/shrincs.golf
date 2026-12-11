import ShrincsGolfCandidate.Match.Machine.SrBatchNode
import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-!
# Tree search, part 6 (`SrTop.lean`): what the frame needs from the two phases, and its pure part

* `LazyTop`: from `m1_look` at the root with empty lists, `fillP` ends at `m1_found` (67) or at `m2_start` (116). **To prove by the lazy phase.**
* `BatchTop`: from `m2_down` (118) at node `i`, `batchP` ends at `m2_next` (304) of the same node. **To prove by the second phase.**
* Cycles: `cL` own cycles per entry that the lazy phase makes, and `c0` once. The second phase gets `W T t i` for a subtree `t` at node `i`, less `cL` for every entry that is already
  there, so no entry is paid twice. Both functions are free: the last file only checks the sum against `msCyc`.
* `UseAt`: usable buckets. **A left child has one bucket** (`m2_mask`), a right child has buckets by its match bits.
* The first clearing loop runs to 0x128000, so `MarkZ` holds after the entry. `Pd` comes from `top_pd`.
* **Changed 01:15:** `LazyTop` also ends with `Chg T (Sub 1) s u` (`Same` of SrLazy gives it), so that `MarkZ` survives the lazy phase.
* `fit_search`: the result of `searchP` fits the shape, on every path.

**Total that the top theorem needs (for `SrSum`)**, with `T` the table, `t` the tree, `cL = 206`, `c0 = 126`:

`1364893 + c0 + wAll cL t + Top.twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 + frC t ≤ msCyc k`

`1364893`: entry. `frC t = 43 * (cap of the left child) + 72`: **`m2_root` makes up to one round of 43 cycles for every usable entry of node 2**, so a constant is not enough; 72 is for the moves at
the root and the return.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-! ### The two statements -/

/-- Entries of a subtree: one call for each. -/
def tot : PSt → Nat
  | .tip es => es.length
  | .join es l r _ _ => es.length + tot l + tot r

/-- Own cycles of `m2_root`, the moves at the root and the return. -/
def frC : Tr → Nat
  | .tip _ => 0
  | .join _ _ l _ => 48 * l.cap + 72

/-- All that a phase may write. -/
abbrev Wr (T : Tab) : List (Nat × Nat) := WrB T

/-- Entries of a subtree at heap node `i`. The root has none. -/
def EntT (T : Tab) (s : MachineState) : Nat → PSt → Prop
  | i, .tip es => EntsAt s (T.eb i) es ∧ es.length ≤ T.room i
  | i, .join es l r _ _ => (i ≠ 1 → EntsAt s (T.eb i) es ∧ es.length ≤ T.room i) ∧ EntT T s (2 * i) l ∧ EntT T s (2 * i + 1) r

/-- Usable entries and changes, as in SrBatchNode. -/
abbrev UseAt := UseB
abbrev ChgW := ChgB
/-- Work arrays of the second phase and of the sort. -/
def Wrk (a : Nat) : Prop := 0x118000 ≤ a ∧ a < 0x190000

/-- **Lazy phase.** -/
def LazyTop (image : Image) (b : Word) (cL c0 : Nat) : Prop :=
  ∀ (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (k : Nat) (s : MachineState), TabOK T → Env T s → Fits T c (.join β n tl tr) 1 k 0 → s.pc = ad b 48 →
    s.getReg .x8 = 1#64 → s.getReg .x9 = BitVec.ofNat 64 T.tb → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) →
    LazyAt T s (.join β n tl tr) 1 0 (.join [] (PSt.init tl) (PSt.init tr) 0 []) →
    Amt image s (fillP β (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩)
      (cL * (tl.hardAt + tr.hardAt) + c0) fun u y κ m =>
        Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (Wr T) s u ∧ Chg T (Sub 1) s u ∧
        LazyAt T u (.join β n tl tr) 1 0 (.join [] y.2.l y.2.r y.2.s y.2.q) ∧
        y.2.l.es.length = (y.2.s + 1) / 2 ∧ y.2.r.es.length = y.2.s / 2 ∧ Even tl y.2.l ∧ Even tr y.2.r ∧
        m = tot y.2.l + tot y.2.r ∧ κ ≤ cL * m + c0 ∧
        match y.2.q with
        | [] => u.pc = ad b 112
        | p :: _ => u.pc = ad b 67 ∧ u.getReg .x9 = BitVec.ofNat 64 T.tb ∧ u.getReg .x10 = BitVec.ofNat 64 p.1 ∧ u.getReg .x11 = BitVec.ofNat 64 p.2

/-- **Second phase**, for every node below the root. `W T t i`: own cycles for the subtree `t` at node `i`, with the clearing of its buckets (`3 * zW`). -/
def BatchTop (image : Image) (b : Word) (cL : Nat) (W : Tab → Tr → Nat → Nat) : Prop :=
  ∀ (T : Tab) (c : Ctx) (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState), TabOK T → Lim T → Env T s → T.Nd i → Fits T c t i k x → s.pc = ad b 114 → AtN T s i → MarkZ s →
    LazyAt T s t i st.es.length st → Even t st → Pd t st →
    Amt image s (batchP c t k x st) (W T t i - cL * tot st) fun u y κ m =>
      Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (Wr T) s u ∧ ChgW T (Sub i) s u ∧ u.pc = ad b 282 ∧ AtN T u i ∧ MarkZ u ∧
      EntT T u i y.1 ∧ UseAt T u i y.1.es y.2.2 ∧ m + tot st ≤ t.hardAt ∧ κ + cL * tot st ≤ W T t i

/-! ### The result fits, on every path -/

/-- Entries have Merkle values and indices inside the lists of the children. -/
def Wf : Tr → PSt → Prop
  | .tip r, .tip es => es.length ≤ r ∧ ∀ e ∈ es, InMerkle e.v
  | .join _ _ tl tr, .join es l r _ q => (∀ e ∈ es, InMerkle e.v ∧ e.li < l.es.length ∧ e.ri < r.es.length) ∧ (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧ Wf tl l ∧ Wf tr r
  | _, _ => False

theorem wf_init : ∀ t, Wf t (PSt.init t)
  | .tip _ => ⟨Nat.zero_le _, by simp⟩
  | .join _ _ l r => ⟨by simp, by simp, wf_init l, wf_init r⟩

theorem getD_mem {es : List PEnt} {j : Nat} (h : j < es.length) : es.getD j default ∈ es := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem Wf.pick : ∀ {t : Tr} {st : PSt} {j : Nat}, Wf t st → j < st.es.length → Fit t (st.pick j)
  | .tip _, .tip _, _, h, hj => ⟨h.2 _ (getD_mem hj), lt_of_lt_of_le hj h.1⟩
  | .join .., .join .., _, h, hj => ⟨(h.1 _ (getD_mem hj)).1, Wf.pick h.2.2.1 (h.1 _ (getD_mem hj)).2.1, Wf.pick h.2.2.2 (h.1 _ (getD_mem hj)).2.2⟩

theorem newP_lt {b : Nat} {X Y : List PEnt} {s : Nat} {p : Nat × Nat} (h : p ∈ newP b X Y s) : p.1 < X.length ∧ p.2 < Y.length := by
  unfold newP at h
  split_ifs at h with hs
  · split at h
    · simp at h
    · rename_i e he
      have := (List.getElem?_eq_some_iff.1 he).1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact ⟨this, by dsimp only; omega⟩
  · split at h
    · simp at h
    · rename_i e he
      have := (List.getElem?_eq_some_iff.1 he).1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact ⟨by dsimp only; omega, this⟩

theorem inM (a : BitVec 256) : InMerkle (merkleNodeOf a) := inMerkle_merkleNodeOf a

theorem path_ask {c : Ctx} {k i : Nat} {l r : PSt} {p : Nat × Nat} : PathInv (fun e : PEnt => InMerkle e.v ∧ e.li = p.1 ∧ e.ri = p.2) (askP c k i l r p) :=
  fun a => ⟨inM a, rfl, rfl⟩
theorem path_tip {c : Ctx} {k i n : Nat} : PathInv (fun e : PEnt => InMerkle e.v) (tipP c k i n) := fun a => inM a

/-- A child that makes one more entry stays well formed and does not shrink. -/
def NxW (t : Tr) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ st, Wf t st → PathInv (fun y => Wf t y.2 ∧ st.es.length ≤ y.2.es.length) (nx st)

structure HW (tl tr : Tr) (h h' : HalfP) : Prop where
  l : Wf tl h'.l
  r : Wf tr h'.r
  ll : h.l.es.length ≤ h'.l.es.length
  rr : h.r.es.length ≤ h'.r.es.length
  q : ∀ p ∈ h'.q, p.1 < h'.l.es.length ∧ p.2 < h'.r.es.length

theorem fill_wf {b : Nat} {tl tr : Tr} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : NxW tl nl) (hr : NxW tr nr) : ∀ (f : Nat) (g h : HalfP), HW tl tr g h →
    PathInv (fun y => HW tl tr g y.2) (fillP b nl nr f h)
  | 0, _, _, w => w
  | f + 1, g, h, w => by
    rw [fillP]
    split_ifs with h1 h2
    · exact w
    · refine PathInv.bind (hl h.l w.l) fun y hy => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only at hy ⊢
      split_ifs
      · exact fill_wf hl hr f g _ ⟨hy.1, w.r, w.ll.trans hy.2, w.rr, fun p hp => newP_lt hp⟩
      · exact ⟨hy.1, w.r, w.ll.trans hy.2, w.rr, fun p hp => ⟨(w.q p hp).1.trans_le hy.2, (w.q p hp).2⟩⟩
    · refine PathInv.bind (hr h.r w.r) fun y hy => ?_
      obtain ⟨ok, r'⟩ := y
      dsimp only at hy ⊢
      split_ifs
      · exact fill_wf hl hr f g _ ⟨w.l, hy.1, w.ll, w.rr.trans hy.2, fun p hp => newP_lt hp⟩
      · exact ⟨w.l, hy.1, w.ll, w.rr.trans hy.2, fun p hp => ⟨(w.q p hp).1, (w.q p hp).2.trans_le hy.2⟩⟩

theorem next_wf (c : Ctx) : ∀ (t : Tr) (k i : Nat), NxW t (nextP c t k i)
  | .tip r, k, i, .tip es, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind path_tip fun e he => ?_
      refine ⟨⟨by simp only [List.length_append, List.length_singleton]; omega, fun x hx => ?_⟩, by simp [PSt.es]⟩
      rcases List.mem_append.1 hx with h | h
      · exact w.2 x h
      · rw [List.mem_singleton.1 h]; exact he
    · exact ⟨w, le_rfl⟩
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind (fill_wf (next_wf c tl _ _) (next_wf c tr _ _) _ ⟨l, r, s, q⟩ ⟨l, r, s, q⟩ ⟨w.2.2.1, w.2.2.2, le_rfl, le_rfl, w.2.1⟩) fun y hy => ?_
      obtain ⟨ok, hh⟩ := y
      dsimp only at hy ⊢
      have old : ∀ e ∈ es, InMerkle e.v ∧ e.li < hh.l.es.length ∧ e.ri < hh.r.es.length := fun e he =>
        ⟨(w.1 e he).1, (w.1 e he).2.1.trans_le hy.ll, (w.1 e he).2.2.trans_le hy.rr⟩
      split
      · rename_i p q' hq
        refine PathInv.bind path_ask fun e he => ?_
        have hp := hy.q p (by rw [hq]; exact List.mem_cons_self ..)
        refine ⟨⟨fun x hx => ?_, fun x hx => hy.q x (by rw [hq]; exact List.mem_cons_of_mem _ hx), hy.l, hy.r⟩, by simp [PSt.es]⟩
        rcases List.mem_append.1 hx with h | h
        · exact old x h
        · rw [List.mem_singleton.1 h]; exact ⟨he.1, he.2.1 ▸ hp.1, he.2.2 ▸ hp.2⟩
      · exact ⟨⟨old, hy.q, hy.l, hy.r⟩, le_rfl⟩
    · exact ⟨w, le_rfl⟩
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

theorem tips_wf (c : Ctx) (k i : Nat) : ∀ (m : Nat) (es : List PEnt), (∀ e ∈ es, InMerkle e.v) →
    PathInv (fun es' : List PEnt => es'.length = es.length + m ∧ ∀ e ∈ es', InMerkle e.v) (tipsP c k i m es)
  | 0, _, h => ⟨rfl, h⟩
  | m + 1, es, h => by
    rw [tipsP]
    refine PathInv.bind path_tip fun e he => ?_
    refine PathInv.mono (tips_wf c k i m (es ++ [e]) fun x hx => ?_) fun es' h' => ⟨by rw [h'.1]; simp; omega, h'.2⟩
    rcases List.mem_append.1 hx with h1 | h1
    · exact h x h1
    · rw [List.mem_singleton.1 h1]; exact he

/-- Entries over lists of `a` and `b` entries. -/
def EW (a b : Nat) (es : List PEnt) : Prop := ∀ e ∈ es, InMerkle e.v ∧ e.li < a ∧ e.ri < b

theorem EW.add {a b : Nat} {es : List PEnt} (h : EW a b es) {e : PEnt} (he : InMerkle e.v ∧ e.li < a ∧ e.ri < b) : EW a b (es ++ [e]) := fun x hx => by
  rcases List.mem_append.1 hx with h1 | h1
  · exact h x h1
  · rw [List.mem_singleton.1 h1]; exact he

theorem more_wf (c : Ctx) (b n k i : Nat) (l r : PSt) (X Y : List PEnt) {A B : Nat} (hX : X.length ≤ A) (hY : Y.length ≤ B) : ∀ (f : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)),
    EW A B es → (∀ p ∈ q, p.1 < A ∧ p.2 < B) → PathInv (fun es' => EW A B es' ∧ es.length ≤ es'.length) (moreP c b n k i l r X Y f es s q)
  | 0, _, _, _, h, _ => ⟨h, le_rfl⟩
  | f + 1, es, s, q, h, hq => by
    unfold moreP
    by_cases h1 : n ≤ es.length
    · rw [if_pos h1]; exact ⟨h, le_rfl⟩
    · rw [if_neg h1]
      cases q with
      | cons p q' =>
        dsimp only
        have hp := hq p (List.mem_cons_self ..)
        refine PathInv.bind path_ask fun e he => ?_
        exact PathInv.mono (more_wf c b n k i l r X Y hX hY f _ s q' (h.add ⟨he.1, he.2.1 ▸ hp.1, he.2.2 ▸ hp.2⟩) fun p hp => hq p (List.mem_cons_of_mem _ hp))
          fun es' h' => ⟨h'.1, by have := h'.2; simp only [List.length_append, List.length_singleton] at this; omega⟩
      | nil =>
        dsimp only
        split_ifs
        · exact more_wf c b n k i l r X Y hX hY f es (s + 1) _ h fun p hp => ⟨(newP_lt hp).1.trans_le hX, (newP_lt hp).2.trans_le hY⟩
        · exact ⟨h, le_rfl⟩

theorem use_wf (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) {A B : Nat} : ∀ (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat), EW A B es → F.length ≤ es.length →
    (∀ p ∈ ps, p.1 < A ∧ p.2 < B) → (∀ j ∈ out, j < es.length) →
    PathInv (fun y : List PEnt × List Nat => EW A B y.1 ∧ es.length ≤ y.1.length ∧ ∀ j ∈ y.2, j < y.1.length) (useP c k i l r F ps es out)
  | [], _, _, h, _, _, ho => ⟨h, le_rfl, ho⟩
  | p :: ps, es, out, h, hF, hp, ho => by
    have p1 := hp p (List.mem_cons_self ..)
    have p2 : ∀ x ∈ ps, x.1 < A ∧ x.2 < B := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [useP]
    split
    · rename_i j hj
      refine use_wf c k i l r F ps es _ h hF p2 fun x hx => ?_
      rcases List.mem_append.1 hx with h1 | h1
      · exact ho x h1
      · rw [List.mem_singleton.1 h1]
        exact (List.findIdx?_eq_some_iff_getElem.1 hj).1.trans_le hF
    · refine PathInv.bind path_ask fun e he => ?_
      refine PathInv.mono (use_wf c k i l r F ps (es ++ [e]) _ (h.add ⟨he.1, he.2.1 ▸ p1.1, he.2.2 ▸ p1.2⟩) (by simp only [List.length_append]; omega) p2 fun x hx => ?_)
        fun y hy => ⟨hy.1, by have := hy.2.1; simp only [List.length_append, List.length_singleton] at this; omega, hy.2.2⟩
      simp only [List.length_append, List.length_singleton]
      rcases List.mem_append.1 hx with h1 | h1
      · have := ho x h1; omega
      · rw [List.mem_singleton.1 h1]; omega

theorem pairs_mem {b : Nat} {l r : PSt} {L R : List Nat} {p : Nat × Nat} (h : p ∈ pairsP b l r L R) : p.1 ∈ L ∧ p.2 ∈ R := by
  simp only [pairsP, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact ⟨hx, hy.1⟩

theorem batch_wf (c : Ctx) : ∀ (t : Tr) (k i : Nat) (st : PSt), Wf t st →
    PathInv (fun y : PSt × Nat × List Nat => Wf t y.1 ∧ st.es.length ≤ y.1.es.length ∧ ∀ j ∈ y.2.2, j < y.1.es.length) (batchP c t k i st)
  | .tip r, k, i, .tip es, w => by
    rw [batchP]
    refine PathInv.bind (tips_wf c k i _ es w.2) fun es' h => ?_
    have := w.1
    exact ⟨⟨by rw [h.1]; omega, h.2⟩, by show es.length ≤ es'.length; omega, fun j hj => List.mem_range.1 (List.mem_filter.1 hj).1⟩
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [batchP]
    refine PathInv.bind (batch_wf c tl _ _ l w.2.2.1) fun y hy => PathInv.bind (batch_wf c tr _ _ r w.2.2.2) fun z hz => ?_
    obtain ⟨l', nl, ul⟩ := y
    obtain ⟨r', nr, ur⟩ := z
    dsimp only at hy hz ⊢
    have old : EW l'.es.length r'.es.length es := fun e he => ⟨(w.1 e he).1, (w.1 e he).2.1.trans_le hy.2.1, (w.1 e he).2.2.trans_le hz.2.1⟩
    have oq : ∀ p ∈ q, p.1 < l'.es.length ∧ p.2 < r'.es.length := fun p hp => ⟨(w.2.1 p hp).1.trans_le hy.2.1, (w.2.1 p hp).2.trans_le hz.2.1⟩
    refine PathInv.bind (more_wf c b n k i l' r' _ _ (List.length_take_le' _ _) (List.length_take_le' _ _) _ es s q old oq) fun F hF => ?_
    refine PathInv.bind (use_wf c k i l' r' F _ F [] hF.1 le_rfl (fun p hp => ?_) (by simp)) fun u hu => ?_
    · have := pairs_mem (List.mem_of_mem_take hp)
      exact ⟨hy.2.2 _ this.1, hz.2.2 _ this.2⟩
    · obtain ⟨es', out⟩ := u
      exact ⟨⟨hu.1, oq, hy.1, hz.1⟩, hF.2.trans hu.2.1, fun j hj => hu.2.2 j (List.mem_filter.1 hj).1⟩
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

/-- **The result fits the shape.** -/
theorem fit_search (c : Ctx) (t : Tr) (k : Nat) : PathInv (fun r : Option (VT × VT) => ∀ p, r = some p → FitPair t p) (searchP c t k) := by
  cases t with
  | tip _ => intro p hp; cases hp
  | join b n tl tr =>
    rw [searchP]
    refine PathInv.bind (fill_wf (next_wf c tl _ _) (next_wf c tr _ _) _ _ _ ⟨wf_init tl, wf_init tr, le_rfl, le_rfl, by simp⟩) fun y hy => ?_
    obtain ⟨ok, h⟩ := y
    dsimp only at hy ⊢
    split
    · rename_i p q' hq _
      intro x hx
      cases hx
      have := hy.q p (by rw [hq]; exact List.mem_cons_self ..)
      exact ⟨hy.l.pick this.1, hy.r.pick this.2⟩
    · refine PathInv.bind (batch_wf c tl _ _ _ hy.l) fun y hy' => PathInv.bind (batch_wf c tr _ _ _ hy.r) fun z hz => ?_
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
      have := pairs_mem (List.mem_of_mem_head? hp)
      exact ⟨hy'.1.pick (hy'.2.2 _ this.1), hz.1.pick (hz.2.2 _ this.2)⟩

end ShrincsGolfCandidate.S2769.Machine.Sr
