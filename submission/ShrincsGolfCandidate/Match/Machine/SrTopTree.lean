import ShrincsGolfCandidate.Match.Machine.SrTopRun

/-! # Tree search, part 6 (`SrTopTree.lean`): all nodes of a memory, the empty start, and the twin check `m1_found`

`AtE st i j es`: node `j` has the list `es`, if `st` sits at node `i`. `Mkd`: the memory of all nodes is the same, except for new twin bits at twins.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

/-! ### Nodes of a memory -/

def AtE : PSt → Nat → Nat → List PEnt → Prop
  | .tip es, i, j, e => j = i ∧ e = es
  | .join es l r _ _, i, j, e => (j = i ∧ e = es) ∨ AtE l (2 * i) j e ∨ AtE r (2 * i + 1) j e

theorem AtE.root : ∀ (st : PSt) (i : Nat), AtE st i i st.es
  | .tip _, _ => ⟨rfl, rfl⟩
  | .join .., _ => .inl ⟨rfl, rfl⟩

/-- Nodes of the subtree are in the heap. -/
theorem AtE.nd {c : Ctx} : ∀ {t : Tr} {st : PSt} {i k x rd j : Nat} {es : List PEnt} {s : MachineState}, Fits T c t i k x → LazyAt T s t i rd st → AtE st i j es → i ≤ j ∧ j < 2 * T.tip0 ∧ Sub i j
  | .tip _, .tip _, _, _, _, _, _, _, _, f, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨le_rfl, f.2.1, 0, by simp⟩
  | .join .., .join .., i, _, _, _, j, _, _, f, l, h => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    obtain ⟨-, -, -, -, -, ll, lr⟩ := l
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨le_rfl, by omega, 0, by simp⟩
    · obtain ⟨a, a', k, e⟩ := AtE.nd fl ll h
      exact ⟨by omega, a', k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; omega⟩
    · obtain ⟨a, a', k, e⟩ := AtE.nd fr lr h
      exact ⟨by omega, a', k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; omega⟩
  | .tip _, .join .., _, _, _, _, _, _, _, _, l, _ => l.elim
  | .join .., .tip _, _, _, _, _, _, _, _, _, l, _ => l.elim

/-- Every heap node below `i` is in the memory. -/
theorem AtE.ex {c : Ctx} : ∀ {t : Tr} {st : PSt} {i k x rd j : Nat} {s : MachineState}, Fits T c t i k x → LazyAt T s t i rd st → Sub i j → j < 2 * T.tip0 → ∃ es, AtE st i j es
  | .tip _, .tip es, i, _, _, _, j, _, f, _, ⟨k, hk⟩, hj => by
    refine ⟨es, ?_, rfl⟩
    cases k with
    | zero => simpa using hk
    | succ k =>
      have h1 := Nat.div_mul_le_self j (2 ^ (k + 1))
      have h2 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      rw [hk] at h1
      have := Nat.mul_le_mul_left i h2
      have := f.1
      omega
  | .join .., .join es l r _ _, i, _, _, _, j, _, f, la, ⟨k, hk⟩, hj => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    obtain ⟨-, -, -, -, -, ll, lr⟩ := la
    cases k with
    | zero => exact ⟨es, .inl ⟨by simpa using hk, rfl⟩⟩
    | succ k =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hk
      rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ k) with h | h
      · obtain ⟨e, he⟩ := AtE.ex fl ll ⟨k, by omega⟩ hj; exact ⟨e, .inr (.inl he)⟩
      · obtain ⟨e, he⟩ := AtE.ex fr lr ⟨k, by omega⟩ hj; exact ⟨e, .inr (.inr he)⟩
  | .tip _, .join .., _, _, _, _, _, _, _, l, _, _ => l.elim
  | .join .., .tip _, _, _, _, _, _, _, _, l, _, _ => l.elim

theorem sub_one : ∀ j, 1 ≤ j → Sub 1 j := fun j hj => ⟨j.log2, by
  have h1 := Nat.log2_self_le (by omega : j ≠ 0)
  have h2 := Nat.lt_log2_self (n := j)
  rw [pow_succ] at h2
  exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩

theorem LazyAt.node : ∀ {t : Tr} {st : PSt} {i rd j : Nat} {es : List PEnt} {s : MachineState}, 1 ≤ i → LazyAt T s t i rd st → AtE st i j es → j ≠ 1 → ∃ rd', NodeL T s j rd' es
  | .tip _, .tip _, _, rd, _, _, _, _, l, h, _ => by obtain ⟨rfl, rfl⟩ := h; exact ⟨rd, l.1⟩
  | .join .., .join .., _, rd, _, _, _, i1, l, h, hj => by
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨rd, l.1 hj⟩
    · exact LazyAt.node (by omega) l.2.2.2.2.2.1 h hj
    · exact LazyAt.node (by omega) l.2.2.2.2.2.2 h hj
  | .tip _, .join .., _, _, _, _, _, _, l, _, _ => l.elim
  | .join .., .tip _, _, _, _, _, _, _, l, _, _ => l.elim

/-! ### The empty start -/

theorem init_es (t : Tr) : (PSt.init t).es = [] := by cases t <;> rfl

theorem lazy_init {c : Ctx} (hT : TabOK T) {s : MachineState} (z1 : Zr s 0x110000 0x128000) (z2 : Zr s srTabLo srTabHi) : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → 1 ≤ i →
    LazyAt T s t i 0 (PSt.init t) := by
  have nl : ∀ i, T.Nd i → NodeL T s i 0 [] := fun i hi => by
    have h0 := hT.tip0
    obtain ⟨-, l8, l0, l1⟩ := hT.lb i hi
    refine ⟨z1 _ (by unfold Tab.sa; omega) (by have := hi.2; unfold Tab.sa; omega) (by unfold Tab.sa; omega), Nat.zero_le _, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _), fun y hy => ⟨?_, trivial⟩⟩
    exact z2 _ (by omega) (by omega) (by omega)
  intro t
  induction t with
  | tip r => exact fun f i1 => ⟨nl _ ⟨by have := f.1; have := hT.tip0; omega, f.2.1⟩, Nat.zero_le _, by simp⟩
  | join β n l r hl hr =>
    intro i k x f i1
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    have h0 := hT.tip0
    refine ⟨fun h => nl i ⟨by omega, by omega⟩, z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), ⟨0, [], rfl, z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)
      (by unfold Tab.sa; omega), z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), trivial⟩, by simp, by simp, ?_, ?_⟩
    · rw [init_es]; exact hl fl (by omega)
    · rw [init_es]; exact hr fr (by omega)

/-! ### Twin marks -/

theorem or_tbit (w : Word) : (w ||| tbit).toNat = if w.toNat / 2 ^ 48 % 2 = 1 then w.toNat else w.toNat + 2 ^ 48 := by
  have ht : tbit.toNat = 2 ^ 48 := rfl
  rw [BitVec.toNat_or, ht]
  split_ifs with h
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 48 = k
    · subst hk
      have : w.toNat.testBit 48 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using h
      simp [this]
    · simp [hk]
  · have h' : w.toNat.testBit 48 = false := by rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using h
    rw [Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt (i := 48) (b := w.toNat % 2 ^ 48) (Nat.mod_lt _ (by decide)) (w.toNat / 2 ^ 48)
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 48 = k
    · subst hk
      rw [h', Nat.testBit_eq_decide_div_mod_eq, show (w.toNat + 2 ^ 48) / 2 ^ 48 = w.toNat / 2 ^ 48 + 1 by omega]
      simp; omega
    · simp only [hk, decide_false, Bool.false_or]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      rcases lt_or_gt_of_ne hk with hk | hk
      · obtain ⟨m, rfl⟩ : ∃ m, k = 48 + 1 + m := ⟨k - 49, by omega⟩
        rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show (w.toNat + 2 ^ 48) / 2 ^ (48 + 1) = w.toNat / 2 ^ (48 + 1) by omega]
      · obtain ⟨m, hm⟩ : ∃ m, 48 = k + 1 + m := ⟨47 - k, by omega⟩
        rw [hm, pow_add, pow_succ, show w.toNat + 2 ^ k * 2 * 2 ^ m = w.toNat + 2 ^ k * (2 * 2 ^ m) by ring, Nat.add_mul_div_left _ _ (by positivity)]
        congr 1; simp only [eq_iff_iff]; omega

theorem fldG (f : Nat) (s : MachineState) (eb j : Nat) : fld f s eb j = (gm s (eb + 24 * j + 16)).toNat / 2 ^ f % 2 ^ 16 := rfl

/-- The last word of an entry after a mark. -/
def LwM (es : List PEnt) (x : Nat) (w w' : Word) : Prop := w' = w ∨ w' = w ||| tbit ∧ Twin es x

theorem LwM.f32 {es : List PEnt} {x : Nat} {w w' : Word} (h : LwM es x w w') : w'.toNat / 2 ^ 32 % 2 ^ 16 = w.toNat / 2 ^ 32 % 2 ^ 16 ∧ w'.toNat % 2 ^ 32 = w.toNat % 2 ^ 32 := by
  rcases h with rfl | ⟨rfl, -⟩
  · exact ⟨rfl, rfl⟩
  · rw [or_tbit]; split_ifs <;> omega

theorem LwM.f48 {es : List PEnt} {x : Nat} {w w' : Word} (h : LwM es x w w') (h0 : w.toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨ w.toNat / 2 ^ 48 % 2 ^ 16 = 1 ∧ Twin es x) :
    w'.toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨ w'.toNat / 2 ^ 48 % 2 ^ 16 = 1 ∧ Twin es x := by
  rcases h with rfl | ⟨rfl, t⟩
  · exact h0
  · right; refine ⟨?_, t⟩; rw [or_tbit]; split_ifs <;> omega

theorem chain_of {f : Nat} {s t : MachineState} {eb : Nat} : ∀ {l : List Nat}, (∀ k ∈ l, fld f t eb k = fld f s eb k) → Chain f s eb l → Chain f t eb l
  | [], _, _ => trivial
  | j :: l, h, c => ⟨(h j (List.mem_cons_self ..)).trans c.1, chain_of (fun k hk => h k (List.mem_cons_of_mem _ hk)) c.2⟩

/-- Node `j` with the list `es`: the same memory, except for new twin bits. -/
structure MkN (T : Tab) (s u : MachineState) (j : Nat) (es : List PEnt) : Prop where
  v : ∀ x < es.length, gm u (T.eb j + 24 * x) = gm s (T.eb j + 24 * x) ∧ gm u (T.eb j + 24 * x + 8) = gm s (T.eb j + 24 * x + 8)
  l : ∀ x < es.length, LwM es x (gm s (T.eb j + 24 * x + 16)) (gm u (T.eb j + 24 * x + 16))
  b : ∀ y < 2 ^ T.bt j, gm u (T.lb j + 8 * y) = gm s (T.lb j + 8 * y)

def Mkd (T : Tab) (s u : MachineState) (st : PSt) (i : Nat) : Prop := ∀ j es, AtE st i j es → (∀ k < 4, gm u (Tab.sa j + 8 * k) = gm s (Tab.sa j + 8 * k)) ∧ (j ≠ 1 → MkN T s u j es)

theorem EntsAt.mark {s u : MachineState} {j : Nat} {es : List PEnt} (h : EntsAt s (T.eb j) es) (m : MkN T s u j es) : EntsAt u (T.eb j) es := fun x hx => by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h x hx
  exact ⟨⟨(m.v x hx).1.trans h1, (m.v x hx).2.trans h2, h3⟩, (m.l x hx).f32.2.trans h4, h5⟩

theorem NodeL.mark {s u : MachineState} {j rd : Nat} {es : List PEnt} (h : NodeL T s j rd es) (h0 : gm u (Tab.sa j) = gm s (Tab.sa j)) (m : MkN T s u j es) : NodeL T u j rd es where
  cnt := h0.trans h.cnt
  room := h.room
  le := h.le
  ents := EntsAt.mark h.ents m
  nx x hx hr := (m.l x hx).f32.1.trans (h.nx x hx hr)
  us x hx := (m.l x hx).f48 (h.us x hx)
  bk y hy := ⟨(m.b y hy).trans (h.bk y hy).1, chain_of (fun k hk => (m.l k (by
    have := List.mem_range.1 (List.mem_filter.1 hk).1
    have := h.le
    omega)).f32.1) (h.bk y hy).2⟩

/-- A nonce node is not the root. -/
def Ge : Tr → Nat → Prop
  | .tip _, i => 2 ≤ i
  | .join .., i => 1 ≤ i
theorem ge2 {t : Tr} {i : Nat} (h : 2 ≤ i) : Ge t i := by cases t <;> unfold Ge <;> omega

theorem LazyAt.mark {s u : MachineState} : ∀ {t : Tr} {st : PSt} {i rd : Nat}, Ge t i → LazyAt T s t i rd st → Mkd T s u st i → LazyAt T u t i rd st
  | .tip _, .tip es, i, rd, i1, l, m => by
    have m0 := m i es ⟨rfl, rfl⟩
    exact ⟨NodeL.mark l.1 (m0.1 0 (by decide)) (m0.2 (by unfold Ge at i1; omega)), l.2⟩
  | .join .., .join es l r st q, i, rd, i1, la, m => by
    unfold Ge at i1
    obtain ⟨l1, l2, ⟨e, ps, w1, w2, w3, w4⟩, l4, l5, l6, l7⟩ := la
    have m0 := m i es (.inl ⟨rfl, rfl⟩)
    have mk : ∀ d, d < 2 → MkN T s u (2 * i + d) (if d = 0 then l.es else r.es) := fun d hd => by
      obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · exact (m _ _ (.inr (.inl (AtE.root l _)))).2 (by omega)
      · exact (m _ _ (.inr (.inr (AtE.root r _)))).2 (by omega)
    refine ⟨fun h => NodeL.mark (l1 h) (m0.1 0 (by decide)) (m0.2 h), (m0.1 1 (by decide)).trans l2, ⟨e, ps, w1, (m0.1 2 (by decide)).trans w2, (m0.1 3 (by decide)).trans w3, chain_of (fun k hk => ?_) w4⟩, l4, l5,
      LazyAt.mark (ge2 (by omega)) l6 fun j es h => m j es (.inr (.inl h)), LazyAt.mark (ge2 (by omega)) l7 fun j es h => m j es (.inr (.inr h))⟩
    have mm := mk (st % 2) (Nat.mod_lt _ (by decide))
    have hq := l5 (if st % 2 = 1 then (e, k) else (k, e)) (by rw [w1]; exact List.mem_map_of_mem hk)
    refine (mm.l k ?_).f32.1
    rcases Nat.mod_two_eq_zero_or_one st with h | h
    · rw [h] at hq ⊢; exact hq.1
    · rw [h] at hq ⊢; exact hq.2
  | .tip _, .join .., _, _, _, l, _ => l.elim
  | .join .., .tip _, _, _, _, l, _ => l.elim

/-! ### Changes in other nodes -/

theorem own_rng (hT : TabOK T) {j a : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * T.tip0) (h : Own T j a) : (0x110000 ≤ a ∧ a < 0x118000) ∨ (0x190000 ≤ a ∧ a < srTabHi) := by
  have h0 := hT.tip0
  rcases h with h | ⟨nd, h | h | h⟩
  · unfold Tab.sa at h; omega
  · have := (hT.eb j nd).2.2; omega
  · have := (hT.lb j nd).2.2; omega
  · have := (hT.ub j nd).2.2; omega

/-- A part that works in the nodes `S` keeps the memory of every other node. -/
theorem keep_own (hT : TabOK T) {S : Nat → Prop} {s u : MachineState} (h : ChgW T S s u) {j a : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * T.tip0) (hj : ¬ S j) (ha : Own T j a) : gm u a = gm s a := by
  have hr := own_rng hT h1 h2 ha
  have := hT.F
  refine h a (by unfold MEMORY_BYTES; omega) (by unfold Scr; omega) (by omega) fun j' a1 a2 hS ho => hj ?_
  rwa [hT.sep j j' a h1 h2 a1 a2 ha ho]

/-- All words of node `j`. -/
theorem keep_node (hT : TabOK T) {S : Nat → Prop} {s u : MachineState} (h : ChgW T S s u) {j : Nat} {es : List PEnt} (nd : T.Nd j) (hj : ¬ S j) (hl : es.length ≤ T.room j) : MkN T s u j es where
  v x hx := ⟨keep_own hT h (by have := nd.1; omega) nd.2 hj (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩), keep_own hT h (by have := nd.1; omega) nd.2 hj (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩)⟩
  l x hx := .inl (keep_own hT h (by have := nd.1; omega) nd.2 hj (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩))
  b y hy := keep_own hT h (by have := nd.1; omega) nd.2 hj (.inr ⟨nd, .inr (.inl ⟨by omega, by omega⟩)⟩)

/-! ### Twins -/

theorem key_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x y : Nat} (hx : x < es.length) (hy : y < es.length) :
    keyAt s eb x = keyAt s eb y ↔ (es.getD x default).v = (es.getD y default).v := by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := h x hx
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := h y hy
  unfold keyAt
  rw [a1, a2, b1, b2]
  constructor
  · intro e
    have q1 := (nodeLo1 (es.getD x default).v).isLt
    have q2 := (nodeLo1 (es.getD y default).v).isLt
    exact S2795.node_eq_of_parts (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (a3.trans b3.symm)
  · intro e; rw [e]

theorem dup_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x : Nat} (hx : x < es.length) : Dup (keyAt s eb) es.length x ↔ Twin es x := by
  have gv : ∀ y (hy : y < es.length), (es.map PEnt.v)[y]'(by simpa using hy) = (es.getD y default).v := fun y hy => by rw [List.getElem_map, List.getD_eq_getElem _ _ hy]
  unfold Twin
  rw [Nat.lt_iff_add_one_le, ← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
  constructor
  · rintro ⟨y, hy, ne, e⟩
    rw [key_iff h hy hx] at e
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨⟨y, by simpa using hy⟩, ⟨x, by simpa using hx⟩, l, by simpa [gv y hy] using e.symm, by simpa using (gv x hx).symm⟩
    · exact ⟨⟨x, by simpa using hx⟩, ⟨y, by simpa using hy⟩, l, by simpa using (gv x hx).symm, by simpa [gv y hy] using e.symm⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩, l, e1, e2⟩
    have hn' : n < es.length := by simpa using hn
    have hm' : m < es.length := by simpa using hm
    have l : n < m := l
    rw [List.get_eq_getElem, gv n hn'] at e1
    rw [List.get_eq_getElem, gv m hm'] at e2
    by_cases c : n = x
    · exact ⟨m, hm', by omega, (key_iff h hm' hx).2 e2.symm⟩
    · exact ⟨n, hn', c, (key_iff h hn' hx).2 e1.symm⟩

theorem nodup_iff (es : List PEnt) : (es.map PEnt.v).Nodup ↔ ∀ x < es.length, ¬ Twin es x := by
  rw [List.nodup_iff_forall_not_duplicate]
  unfold Twin
  constructor
  · intro h x _ c; exact h _ (List.duplicate_iff_two_le_count.2 c)
  · intro h v c
    obtain ⟨x, hx, e⟩ := List.getElem_of_mem c.mem
    have hx' : x < es.length := by simpa using hx
    refine h x hx' ?_
    have : (es.getD x default).v = v := by rw [← e, List.getElem_map, List.getD_eq_getElem _ _ hx']
    rw [this]; exact List.duplicate_iff_two_le_count.1 c

theorem twins_iff : ∀ (st : PSt) (i : Nat), st.twins = false ↔ ∀ j es, AtE st i j es → (es.map PEnt.v).Nodup
  | .tip es, i => by
    simp only [PSt.twins, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨fun h j e he => he.2 ▸ h, fun h => h i es ⟨rfl, rfl⟩⟩
  | .join es l r _ _, i => by
    simp only [PSt.twins, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, twins_iff l (2 * i), twins_iff r (2 * i + 1)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ j e (⟨-, rfl⟩ | h | h)
      exacts [h1, h2 j e h, h3 j e h]
    · exact fun h => ⟨⟨h i es (.inl ⟨rfl, rfl⟩), fun j e he => h j e (.inr (.inl he))⟩, fun j e he => h j e (.inr (.inr he))⟩

/-! ### The loop over all nodes -/

theorem log2_next {i : Nat} (h : 2 ≤ i) : i.log2 = if i = 2 ^ ((i - 1).log2 + 1) then (i - 1).log2 + 1 else (i - 1).log2 := by
  have a1 := Nat.log2_self_le (by omega : i - 1 ≠ 0)
  have a2 := Nat.lt_log2_self (n := i - 1)
  split_ifs with c
  · conv_lhs => rw [c]
    exact Nat.log2_two_pow
  · exact (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩

/-- Before the level test at node `i`. -/
structure Lvl (T : Tab) (s : MachineState) (i : Nat) : Prop where
  s0 : s.getReg .x8 = BitVec.ofNat 64 i
  s1 : s.getReg .x9 = BitVec.ofNat 64 (T.tb + 64 * (i - 1).log2)
  s11 : s.getReg .x27 = BitVec.ofNat 64 (2 ^ ((i - 1).log2 + 1))

theorem lg_le {i : Nat} (h1 : 1 ≤ i) (h : i < 1024) : i.log2 < 10 := (Nat.log2_lt (by omega)).2 h

/-- The level test (instructions `p` to `p + 2`): the row of node `i`. -/
theorem lvlS {p : Nat} (v1 : ∀ s : MachineState, s.pc = ad b p → ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then p + 1 else p + 3) [] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (v2 : ∀ s : MachineState, s.pc = ad b (p + 1) → ∃ t, Stp image b 2 (p + 3) [.x9, .x27] s t ∧ t.getReg .x27 = s.getReg .x27 <<< 1 ∧ t.getReg .x9 = s.getReg .x9 + 64#64 ∧ ∀ a, t.getMem a = s.getMem a)
    {s : MachineState} {i : Nat} (hpc : s.pc = ad b p) (L : Lvl T s i) (h2 : 2 ≤ i) (hi : i < 1024) :
    ∃ t k, k ≤ 3 ∧ Stp image b k (p + 3) [.x9, .x27] s t ∧ AtN T t i ∧ t.getReg .x27 = BitVec.ofNat 64 (2 ^ (i.log2 + 1)) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, m⟩ := v1 s hpc
  have lg := log2_next h2
  have l10 := lg_le (by omega) (by omega : i - 1 < 1024)
  have p2 : 2 ^ ((i - 1).log2 + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  have ce : s.getReg .x8 = s.getReg .x27 ↔ i = 2 ^ ((i - 1).log2 + 1) := by
    rw [L.s0, L.s11]
    refine ⟨fun e => ?_, fun e => by rw [← e]⟩
    have := congrArg BitVec.toNat e
    rwa [tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)] at this
  by_cases c : i = 2 ^ ((i - 1).log2 + 1)
  · rw [if_pos (ce.2 c)] at h
    rw [if_pos c] at lg
    obtain ⟨u, h', e27, e9, m'⟩ := v2 t h.pc
    refine ⟨u, 1 + 2, le_rfl, h.trans h' _, ⟨?_, ?_⟩, ?_, fun a => (m' a).trans (m a)⟩
    · rw [h'.keep .x8, h.keep .x8, L.s0]
    · rw [e9, h.keep .x9, L.s1]; unfold Tab.row; rw [lg, ad8]; congr 1
    · rw [e27, h.keep .x27, L.s11, lg]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, pow_succ 2 ((i - 1).log2 + 1), pow_one]
      omega
  · rw [if_neg fun e => c (ce.1 e)] at h
    rw [if_neg c] at lg
    refine ⟨t, 1, by decide, ⟨h.run, h.pc, h.regs.mono (by simp)⟩, ⟨?_, ?_⟩, ?_, m⟩
    · rw [h.keep .x8, L.s0]
    · rw [h.keep .x9, L.s1]; unfold Tab.row; rw [lg]
    · rw [h.keep .x27, L.s11, lg]

/-- Limit of a list in the lazy phase. -/
def cc (T : Tab) (i : Nat) : Nat := if i < T.tip0 then T.cap i else T.R
/-- Own cycles of `ms_twins`. -/
def srtC (m : Nat) : Nat := Nat.clog 2 m * (16 * m + 21) + 36 * m + 17
theorem srtC_mono {m n : Nat} (h : m ≤ n) : srtC m ≤ srtC n := by
  unfold srtC
  have := Nat.mul_le_mul (Nat.clog_mono_right 2 h) (by omega : 16 * m + 21 ≤ 16 * n + 21)
  omega

theorem cc_le (hT : TabOK T) (hL : Lim T) {i : Nat} (hi : T.Nd i) : cc T i ≤ T.room i ∧ cc T i ≤ 17408 := by
  unfold cc Tab.room
  have := hT.R
  split_ifs with h
  · have := hL.cap i hi h; omega
  · omega

/-- Registers that the loop may change. -/
abbrev twCl : List Reg := [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x27, .x28, .x29, .x30, .x31]

theorem tw_sub : (∀ r ∈ leafClob, r ∈ twCl) ∧ ∀ r ∈ [Reg.x1, .x5, .x25], r ∈ twCl := by decide

/-- `MS_MARK` is the same. -/
def KM (s u : MachineState) : Prop := ∀ a, 0x120000 ≤ a → a < 0x128000 → gm u a = gm s a

/-- Lists of the lazy phase are within their limits. -/
def Small (T : Tab) (st : PSt) : Prop := ∀ j es, AtE st 1 j es → j ≠ 1 → es.length ≤ cc T j

/-- `m1_row` to the next node, or to `m2_start` (116) at a twin. -/
theorem rowS (hc : SrAt image b) (hT : TabOK T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) {s : MachineState} {i : Nat} (E : Env T s)
    (la : LazyAt T s (.join β n tl tr) 1 0 st) (nd : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 74) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ srtC (cc T i) + 5 ∧ SafeSteps image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (Wr T) s u ∧ KM s u) ∧
      u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9 ∧ u.getReg .x27 = s.getReg .x27 ∧
      (u.pc = ad b 79 ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 112 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  classical
  obtain ⟨t8, t512⟩ := hT.tip0
  obtain ⟨F8, F0, F1⟩ := hT.F
  have i2 := nd.1
  have i3 := nd.2
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨es, he⟩ := AtE.ex f la (sub_one i (by omega)) nd.2
  obtain ⟨rd, N⟩ := LazyAt.node le_rfl la he (by omega)
  have c1 := cc_le hT hL nd
  have c2 := sm i es he (by omega)
  have sh : s.getReg .x22 + s.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [E.s6, hA.1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Tab.sa]
    omega
  obtain ⟨s1, h1, e25, m1⟩ := tR hc.search s hpc (by rw [sh]; exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (Or.inl (by unfold Tab.sa; omega)))
  rw [sh, N.cnt] at e25
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := SearchAt.callS (i := 77) hc.search rfl rfl s1 h1.pc
  have q2' : s2.pc = ad b 458 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x25], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp [hr]), h1.regs r (by simp [hr])]
  have mm : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have E2 : Env T s2 := Env.out (rs := []) E hT (fun r hr => k2 r (by revert r; decide)) (fun a _ => mm a) (by simp) (by simp)
  have N2 : EntsAt s2 (T.eb i) es := fun y hy => by
    have := N.ents y hy
    unfold EntAt Val lw at this ⊢
    simpa only [mm] using this
  obtain ⟨u, n', k', nk, kk, r3, x17, tE, tR3⟩ := twins_spec hc hT E2 nd ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩ q2' ((g2 _ (by decide)).trans e25) (by omega) (by omega)
  obtain ⟨pu, ru, ou⟩ := tR3
  rw [ra2, hc.search.even] at pu
  obtain ⟨e8, e0, e1⟩ := (hT.eb i nd).2
  have oW : MemEqOutside (Wr T) s u := fun a ha => by
    rw [out_sub ou ?_ a ha, mm]
    have : MS_SA = 0x13a000 := rfl
    have : MS_HN = 0x17e000 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega
  have ku : ∀ r ∉ twCl, u.getReg r = s.getReg r := fun r hr => by
    rw [ru r (fun h => hr (tw_sub.1 r h)), k2 r (fun h => hr (tw_sub.2 r h))]
  have keep : ∀ r ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], u.getReg r = s.getReg r := fun r hr => by
    rw [ru r (by revert r; decide), k2 r (by revert r; decide)]
  have tb := hT.tbo
  have ow : ∀ a, a ≤ MEMORY_BYTES → ((0x110000 ≤ a ∧ a < 0x13a000) ∨ (0x17e000 ≤ a ∧ a < srTabHi)) → (a < T.eb i ∨ T.eb i + 24 * es.length ≤ a) → gm u a = gm s a := fun a h1 h2 h3 => by
    refine (out_at ou h1 ?_).trans (mm _)
    have : MS_SA = 0x13a000 := rfl
    have : MS_HN = 0x17e000 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  have Eu : Env T u := Env.out E hT (fun r hr => keep r (by revert r; decide)) oW
    (by
      have h1 := hT.tb
      have a1 := tb T.tb le_rfl (by omega)
      have a2 := tb (T.tb + 639) (by omega) (by omega)
      have a3 := tb (max T.tb 0x1000)
      have a4 := tb (max T.tb (T.F + 112))
      have a5 := tb (max T.tb 0x110000)
      unfold Scr at a1 a2 a3 a4 a5
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega)
    (by have := hT.hp; have := hT.hpo; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  have la' : LazyAt T u (.join β n tl tr) 1 0 st := LazyAt.mark (by unfold Ge; omega) la fun j es' hj => by
    obtain ⟨j1, j2, -⟩ := AtE.nd f la hj
    have dis : ∀ a, Own T j a → j ≠ i → a < T.eb i ∨ T.eb i + 24 * es.length ≤ a := fun a ha ne => by
      by_contra hh
      exact ne (hT.sep j i a j1 j2 (by omega) nd.2 ha (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩))
    refine ⟨fun z hz => ow _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), fun hj1 => ?_⟩
    have ndj : T.Nd j := ⟨by omega, j2⟩
    obtain ⟨rd', N'⟩ := LazyAt.node le_rfl la hj hj1
    have rj := N'.room
    obtain ⟨b8, b0, b1⟩ := (hT.eb j ndj).2
    obtain ⟨l8, l0, l1⟩ := (hT.lb j ndj).2
    have lbS : ∀ y < 2 ^ T.bt j, gm u (T.lb j + 8 * y) = gm s (T.lb j + 8 * y) := fun y hy => ow _ (by omega) (by omega) (by omega)
    by_cases ji : j = i
    · subst ji
      have le : es'.length = es.length := by
        have rn := N.room
        have q := congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
        rwa [tn (by omega), tn (by omega)] at q
      refine ⟨fun y hy => ?_, fun y hy => ?_, lbS⟩
      · obtain ⟨t0, t1, -⟩ := tE y (by omega)
        exact ⟨t0.trans (mm _), t1.trans (mm _)⟩
      · obtain ⟨-, -, t2⟩ := tE y (by omega)
        have N2' : EntsAt s2 (T.eb j) es' := fun y hy => by
          have := N'.ents y hy
          unfold EntAt Val lw at this ⊢
          simpa only [mm] using this
        by_cases d : Dup (keyAt s2 (T.eb j)) es.length y
        · right
          rw [if_pos d, mm, setTbit_eq_or_tbit _ (by
            have hu := N'.us y hy; unfold fld lw at hu
            rcases hu with hu | ⟨hu, _⟩ <;> omega)] at t2
          exact ⟨t2, (dup_iff N2' hy).1 (by rwa [le])⟩
        · left
          rw [if_neg d, mm] at t2
          exact t2
    · have nn : ∀ y < es'.length, ∀ z < 24, T.eb j + 24 * y + z < T.eb i ∨ T.eb i + 24 * es.length ≤ T.eb j + 24 * y + z := fun y hy z hz => dis _ (.inr ⟨ndj, .inl ⟨by omega, by omega⟩⟩) ji
      exact ⟨fun y hy => ⟨ow _ (by omega) (by omega) (nn y hy 0 (by decide)), ow _ (by omega) (by omega) (nn y hy 8 (by decide))⟩, fun y hy => .inl (ow _ (by omega) (by omega) (nn y hy 16 (by decide))), lbS⟩
  obtain ⟨v, h4, m4⟩ := tR2 hc.search u pu
  have kv : ∀ r, v.getReg r = u.getReg r := fun r => h4.regs r (by simp)
  refine ⟨v, 3 + (1 + (n' + 1)), 3 + (1 + (k' + 1)), by omega, ?_, h1.run.trans (r2.trans (r3.trans h4.run)), Env.out (rs := []) Eu hT (fun r _ => kv r) (fun a _ => m4 a) (by simp) (by simp),
    LazyAt.mark (by unfold Ge; omega) la' (fun j es' _ => ⟨fun z _ => m4 _, fun _ => ⟨fun y _ => ⟨m4 _, m4 _⟩, fun y _ => .inl (m4 _), fun y _ => m4 _⟩⟩), fun r hr => (kv r).trans (ku r hr), ⟨fun a ha => (m4 a).trans (oW a ha), fun a h1 h2 => (m4 _).trans (ow a (by omega) (by omega) (by omega))⟩,
    (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), ?_⟩
  · have := srtC_mono c2
    change k' ≤ srtC es.length at kk
    omega
  · have pv := h4.pc
    have nd' : (∃ j < es.length, Dup (keyAt s2 (T.eb i)) es.length j) ↔ ¬ (es.map PEnt.v).Nodup := by
      rw [nodup_iff]; push Not
      exact ⟨fun ⟨j, hj, d⟩ => ⟨j, hj, (dup_iff N2 hj).1 d⟩, fun ⟨j, hj, d⟩ => ⟨j, hj, (dup_iff N2 hj).2 d⟩⟩
    by_cases d : ∃ j < es.length, Dup (keyAt s2 (T.eb i)) es.length j
    · rw [if_pos d] at x17
      rw [x17, if_neg (by decide)] at pv
      exact .inr ⟨pv, es, he, nd'.1 d⟩
    · rw [if_neg d] at x17
      rw [x17, if_pos rfl] at pv
      refine .inl ⟨pv, fun es' he' => ?_⟩
      -- any list at this node has the same memory
      obtain ⟨rd', N'⟩ := LazyAt.node le_rfl la he' (by omega)
      have le : es'.length = es.length := by
        have rn' := N'.room
        have rn := N.room
        have q := congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
        rwa [tn (by omega), tn (by omega)] at q
      rw [nodup_iff]
      intro y hy ty
      have N2' : EntsAt s2 (T.eb i) es' := fun y hy => by
        have := N'.ents y hy
        unfold EntAt Val lw at this ⊢
        simpa only [mm] using this
      exact d ⟨y, by omega, by have := (dup_iff N2' hy).2 ty; rwa [le] at this⟩

/-- Own cycles of the twin check of `N` nodes from `i` on. -/
def twC (T : Tab) : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, i => srtC (cc T i) + 11 + twC T N (i + 1)

/-- The end of a loop over the nodes: `addi s0,s0,1`, `slli t0,s4,1`, `bltu`. -/
theorem endC {s : MachineState} (hT : TabOK T) (E : Env T s) {i : Nat} (hi : i < 2 * T.tip0) (h8 : s.getReg .x8 = BitVec.ofNat 64 i) :
    ((s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat ↔ i + 1 < 2 * T.tip0) ∧ s.getReg .x8 + 1#64 = BitVec.ofNat 64 (i + 1) := by
  have := hT.tip0
  refine ⟨?_, by rw [h8]; exact ad8 _ _⟩
  rw [h8, E.s4, BitVec.toNat_shiftLeft, ad8 i 1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- One round of `m1_level`. -/
theorem twR (hc : SrAt image b) (hT : TabOK T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) {s : MachineState} {i : Nat}
    (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0) (E : Env T s) (la : LazyAt T s (.join β n tl tr) 1 0 st) (L : Lvl T s i) (hpc : s.pc = ad b 71) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ srtC (cc T i) + 11 ∧ SafeSteps image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (Wr T) s u ∧ KM s u) ∧
      (u.pc = ad b (if i + 1 < 2 * T.tip0 then 71 else 82) ∧ Lvl T u (i + 1) ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 112 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  have h0 := hT.tip0
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := lvlS (p := 71) (fun s h => tV hc.search s h) (fun s h => tV2 hc.search s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have la1 : LazyAt T s1 (.join β n tl tr) 1 0 st := LazyAt.mark (by unfold Ge; omega) la fun j es' _ => ⟨fun z _ => m1 _, fun _ => ⟨fun y _ => ⟨m1 _, m1 _⟩, fun y _ => .inl (m1 _), fun y _ => m1 _⟩⟩
  obtain ⟨u, n', k', nk, kk, r2, E2, la2, g2, ⟨o2, km⟩, x8, x9, x27, res⟩ := rowS hc hT hL f sm E1 la1 ⟨i2, i3⟩ A1 h1.pc
  have g : RegsPreserved twCl s u := (h1.regs).trans g2 (by decide) (by decide)
  have o : MemEqOutside (Wr T) s u := fun a ha => (o2 a ha).trans (m1 a)
  have km : KM s u := fun a h1 h2 => (km a h1 h2).trans (m1 _)
  rcases res with ⟨pu, nd⟩ | ⟨pu, tw⟩
  · obtain ⟨v, h3, e8, m3⟩ := tN hc.search u pu
    have u8 : u.getReg .x8 = BitVec.ofNat 64 i := x8.trans A1.1
    obtain ⟨c1, c2⟩ := endC hT E2 i3 u8
    refine ⟨v, k1 + (n' + 3), k1 + (k' + 3), by omega, by omega, h1.run.trans (r2.trans h3.run), Env.out (rs := []) E2 hT (fun r hr => h3.regs r (by revert r; decide)) (fun a _ => m3 a) (by simp) (by simp),
      LazyAt.mark (by unfold Ge; omega) la2 (fun j es' _ => ⟨fun z _ => m3 _, fun _ => ⟨fun y _ => ⟨m3 _, m3 _⟩, fun y _ => .inl (m3 _), fun y _ => m3 _⟩⟩), g.trans h3.regs (by decide) (by decide),
      ⟨fun a ha => (m3 a).trans (o a ha), fun a h1 h2 => (m3 _).trans (km a h1 h2)⟩, .inl ⟨?_, ⟨e8.trans c2, ?_, ?_⟩, nd⟩⟩
    · rw [h3.pc]
      by_cases c : i + 1 < 2 * T.tip0
      · rw [if_pos c, if_pos (c1.2 c)]
      · rw [if_neg c, if_neg fun h => c (c1.1 h)]
    · rw [h3.keep .x9, x9, A1.2, Nat.add_sub_cancel]; rfl
    · rw [h3.keep .x27, x27, e27, Nat.add_sub_cancel]
  · exact ⟨u, k1 + n', k1 + k', by omega, by omega, h1.run.trans r2, E2, la2, g, ⟨o, km⟩, .inr ⟨pu, tw⟩⟩

/-- **`m1_level`**: the twin check of all nodes from `i` on. -/
theorem twS (hc : SrAt image b) (hT : TabOK T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) : ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i → Env T s → LazyAt T s (.join β n tl tr) 1 0 st → Lvl T s i → s.pc = ad b 71 →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ twC T (N + 1) i ∧ SafeSteps image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (Wr T) s u ∧ KM s u) ∧
      (u.pc = ad b 82 ∧ (∀ j, i ≤ j → j < 2 * T.tip0 → ∀ es, AtE st 1 j es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 112 ∧ ∃ j es, j ≠ 1 ∧ AtE st 1 j es ∧ ¬ (es.map PEnt.v).Nodup) := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 E la L hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h5, h6, h7, h8⟩ := twR hc hT hL f sm i2 (by omega) E la L hpc
    refine ⟨u, n', k', h1, by simpa [twC] using h2, h3, h4, h5, h6, h7, ?_⟩
    rcases h8 with ⟨p, -, d⟩ | ⟨p, es, d⟩
    · rw [if_neg (by omega)] at p
      exact .inl ⟨p, fun j j1 j2 => by obtain rfl : j = i := by omega
                                       exact d⟩
    · exact .inr ⟨p, i, es, by omega, d⟩
  | succ N ih =>
    intro s i hN i2 E la L hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h5, h6, h7, h8⟩ := twR hc hT hL f sm i2 (by omega) E la L hpc
    rcases h8 with ⟨p, L', d⟩ | ⟨p, es, d⟩
    · rw [if_pos (by omega)] at p
      obtain ⟨v, n2, k2, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (by omega) (by omega) h4 h5 L' p
      refine ⟨v, n' + n2, k' + k2, by omega, by rw [twC]; omega, h3.trans a3, a4, a5, h6.trans a6 (by simp) (by simp), ⟨h7.1.trans a7.1, fun a h1 h2 => (a7.2 a h1 h2).trans (h7.2 a h1 h2)⟩, ?_⟩
      rcases a8 with ⟨q, d'⟩ | h
      · refine .inl ⟨q, fun j j1 j2 => ?_⟩
        rcases Nat.eq_or_lt_of_le j1 with rfl | l
        · exact d
        · exact d' j l j2
      · exact .inr h
    · exact ⟨u, n', k', h1, by rw [twC]; omega, h3, h4, h5, h6, h7, .inr ⟨p, i, es, by omega, d⟩⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
