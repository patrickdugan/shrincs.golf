import ShrincsGolfCandidate.Match.Machine.SrBatchTool
import ShrincsGolfCandidate.Match.Machine.SrLazyPut
import ShrincsGolfCandidate.Match.Machine.SrRead

/-!
# Tree search, second phase: `m2_join` to `m2_full` is `moreP`

**CHANGE for SrJoin:** `MoreStmt` (SrBatchNode) does not hold for `st ≥ 2 ^ 64`: the program keeps `st` in one word, so it would begin to read the children again. `more_stmt` proves
`MoreStmtB`, which is `MoreStmt` with the last hypothesis `st < 2 ^ 64`. `JoinStmt` needs the same hypothesis; in `walk_spec` it follows from `Even` (`l.es.length = (st + 1) / 2`)
and the room of the child.

`more_stmt : SrAt image b → MoreStmtB image b`. `MV` is the state at `m2_more` (140). One round makes an entry (`ask_step`), reads an entry of a child
(`read_step`), or counts a half-step whose list is at its end (`skip_step`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
open Z (hCl)

set_option maxRecDepth 8000

/-- `MoreStmt` with `st < 2 ^ 64`. -/
def MoreStmtB (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    TabOK T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 133 → AtN T s i →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr → nl ≤ l.es.length → nr ≤ r.es.length →
    NodeK T s (2 * i) (min ((st + 1) / 2) nl) l.es → NodeK T s (2 * i + 1) (min (st / 2) nr) r.es → st < 2 ^ 64 →
    Amt image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) (T.cap i + nl + nr) es st q) (cEnt * (T.cap i - es.length) + cHlf * (nl + nr - st) + 20) fun u F _ m =>
      u.pc = ad b 164 ∧ Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (MR T i) s u ∧ AtS T u i F.length ∧ NodeL T u i rd F ∧ (∃ st' q', MoreI (T.cap i) nl nr F st' q') ∧
      F.length = es.length + m ∧ EntsAt u (T.eb (2 * i)) l.es ∧ SameF 48 s u (T.eb (2 * i)) l.es.length ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧ SameF 48 s u (T.eb (2 * i + 1)) r.es.length

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Lists -/

theorem getD_take {es : List PEnt} {n j : Nat} (h : j < n) : (es.take n).getD j default = es.getD j default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]

theorem inB_take {β n m x : Nat} {es : List PEnt} (h : m ≤ n) : inB β (es.take n) (List.range m) x = inB β es (List.range m) x :=
  List.filter_congr fun j hj => by rw [getD_take (by have := List.mem_range.mp hj; omega)]

/-- The partners that `ms_read` finds. -/
theorem newP_read {β nl nr st : Nat} {X Y : List PEnt} (hl : nl ≤ X.length) (hr : nr ≤ Y.length) (h : st / 2 < if st % 2 = 0 then nl else nr) :
    newP β (X.take nl) (Y.take nr) st = (inB β (if st % 2 = 0 then Y else X) (List.range (if st % 2 = 0 then min (st / 2) nr else min (st / 2 + 1) nl))
      (((if st % 2 = 0 then X else Y).getD (st / 2) default).v.toNat % 2 ^ β)).map fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2) := by
  have a1 : (X.take nl).length = nl := by rw [List.length_take]; omega
  have a2 : (Y.take nr).length = nr := by rw [List.length_take]; omega
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h
    rw [newP_eq _ _ _ _ (by rw [if_pos c]; omega)]
    simp only [if_pos c, a2]
    rw [getD_take h, inB_take (by omega)]
  · simp only [if_neg c] at h
    rw [newP_eq _ _ _ _ (by rw [if_neg c]; omega)]
    simp only [if_neg c, a1]
    rw [getD_take h, inB_take (by omega)]

theorem newP_skip {β nl nr st : Nat} {X Y : List PEnt} (h : ¬ st / 2 < if st % 2 = 0 then nl else nr) : newP β (X.take nl) (Y.take nr) st = [] := by
  unfold newP
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]
  · simp only [if_neg c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-! ### The state at `m2_more` -/

/-- Both children. `s0`: state at `m2_join`. -/
structure KV (T : Tab) (i nl nr : Nat) (X Y : List PEnt) (s0 s : MachineState) (st : Nat) : Prop where
  cl : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl
  cr : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr
  kl : NodeK T s (2 * i) (min ((st + 1) / 2) nl) X
  kr : NodeK T s (2 * i + 1) (min (st / 2) nr) Y
  ul : SameF 48 s0 s (T.eb (2 * i)) X.length
  ur : SameF 48 s0 s (T.eb (2 * i + 1)) Y.length

structure MV (T : Tab) (i rd nl nr : Nat) (X Y : List PEnt) (s0 s : MachineState) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) : Prop where
  env : Env T s
  at_ : AtS T s i es.length
  regs : RegsPreserved allClob s0 s
  mem : MemEqOutside (MR T i) s0 s
  node : NodeL T s i rd es
  wst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st
  wait : WaitAt T s i st q
  mi : MoreI (T.cap i) nl nr es st q
  kv : KV T i nl nr X Y s0 s st

theorem own_eb {s t : MachineState} {j n : Nat} (hj : T.Nd j) (hn : n ≤ T.room j) (h : ∀ a, Own T j a → ¬ (Tab.sa j + 8 ≤ a ∧ a < Tab.sa j + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (hT : TabOK T) : Eqr s t (T.eb j) (T.eb j + 24 * n) := fun a h1 h2 => h a (Or.inr ⟨hj, Or.inl ⟨h1, by omega⟩⟩) (by
  have := (hT.eb j hj).2.2.1; have := hj.2; have := hT.tip0.2; unfold Tab.sa; omega)
theorem own_lb {s t : MachineState} {j : Nat} (hj : T.Nd j) (h : ∀ a, Own T j a → ¬ (Tab.sa j + 8 ≤ a ∧ a < Tab.sa j + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (hT : TabOK T) : Eqr s t (T.lb j) (T.lb j + 8 * 2 ^ T.bt j) := fun a h1 h2 => h a (Or.inr ⟨hj, Or.inr (Or.inl ⟨h1, h2⟩)⟩) (by
  have := hT.lb j hj; have := hj.2; have := hT.tip0.2; unfold Tab.sa; omega)
theorem own_sa (T : Tab) (j : Nat) {z : Nat} (hz : z < 32) : Own T j (Tab.sa j + z) := Or.inl ⟨by omega, by omega⟩

/-- Node `j` without the words 1 to 3 of its state. -/
theorem NodeL.frM (hT : TabOK T) {s t : MachineState} {j rd : Nat} {es : List PEnt} (hj : T.Nd j)
    (h : ∀ a, Own T j a → ¬ (Tab.sa j + 8 ≤ a ∧ a < Tab.sa j + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (hN : NodeL T s j rd es) : NodeL T t j rd es :=
  hN.congr (h _ (own_sa T j (z := 0) (by omega)) (by omega)) (own_eb hj hN.room h hT) (own_lb hj h hT)
theorem NodeK.frM (hT : TabOK T) {s t : MachineState} {j rd : Nat} {es : List PEnt} (hj : T.Nd j)
    (h : ∀ a, Own T j a → ¬ (Tab.sa j + 8 ≤ a ∧ a < Tab.sa j + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (hN : NodeK T s j rd es) : NodeK T t j rd es :=
  hN.congr (h _ (own_sa T j (z := 0) (by omega)) (by omega)) (own_eb hj hN.room h hT) (own_lb hj h hT)

theorem KV.fr (hT : TabOK T) {i nl nr st : Nat} {X Y : List PEnt} {s0 s t : MachineState} (h1 : 1 ≤ i) (h2 : i < T.tip0) (h : KV T i nl nr X Y s0 s st)
    (hm : ∀ j, j = 2 * i ∨ j = 2 * i + 1 → ∀ a, Own T j a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : KV T i nl nr X Y s0 t st := by
  have n1 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n2 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have g1 := hm _ (Or.inl rfl)
  have g2 := hm _ (Or.inr rfl)
  exact ⟨(g1 _ (own_sa T _ (by omega))).trans h.cl, (g2 _ (own_sa T _ (by omega))).trans h.cr, h.kl.frM hT n1 fun a ha _ => g1 a ha, h.kr.frM hT n2 fun a ha _ => g2 a ha,
    fun k hk => (fld_congr (own_eb n1 h.kl.room (fun a ha _ => g1 a ha) hT) hk).trans (h.ul k hk), fun k hk => (fld_congr (own_eb n2 h.kr.room (fun a ha _ => g2 a ha) hT) hk).trans (h.ur k hk)⟩

theorem mr_trans {i : Nat} {s0 s t : MachineState} {rs : List (Nat × Nat)} (h : MemEqOutside (MR T i) s0 s) (h' : MemEqOutside rs s t) (hr : ∀ r ∈ rs, ∃ r' ∈ MR T i, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) :
    MemEqOutside (MR T i) s0 t := fun a ha => (h' a fun r hm => by
  obtain ⟨r', h1, h2, h3⟩ := hr r hm
  have := ha r' h1
  omega).trans (h a ha)

/-- Registers that the rounds keep. -/
abbrev KM : List Reg := [.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23, .x8, .x9, .x24, .x25]

/-- Only temporary registers changed. -/
theorem MV.tmp {i rd nl nr st : Nat} {X Y es : List PEnt} {q : List (Nat × Nat)} {s0 s t : MachineState} (hT : TabOK T) (hi : T.Nd i) (h2 : i < T.tip0) (h : MV T i rd nl nr X Y s0 s es st q)
    {cl : List Reg} (hr : RegsPreserved cl s t) (k1 : ∀ r ∈ cl, r ∈ allClob) (k2 : ∀ r ∈ KM, r ∉ cl) (hm : ∀ a, t.getMem a = s.getMem a) : MV T i rd nl nr X Y s0 t es st q := by
  have g : ∀ r ∈ KM, t.getReg r = s.getReg r := fun r hx => hr r (k2 r hx)
  refine ⟨Env.frameB hT h.env (fun r hx => g r (by revert r; decide)) fun _ _ _ _ => hm _, ⟨⟨(g _ (by decide)).trans h.at_.1.1, (g _ (by decide)).trans h.at_.1.2⟩, (g _ (by decide)).trans h.at_.2.1, (g _ (by decide)).trans h.at_.2.2⟩,
    fun r hx => (hr r fun c => hx (k1 r c)).trans (h.regs r hx), fun a ha => (hm a).trans (h.mem a ha), h.node.frM hT hi fun _ _ _ => hm _, (hm _).trans h.wst, Z.WaitAt.same hm h.wait, h.mi,
    h.kv.fr hT (by have := hi.1; omega) h2 fun _ _ _ _ => hm _⟩

/-! ### An entry -/

/-- `m2_pair` (164) to `m2_more`. -/
theorem ask_step (hb : SrAt image b) (hT : TabOK T) {i rd nl nr st k x : Nat} {l r : PSt} {es : List PEnt} {p : Nat × Nat} {q : List (Nat × Nat)} {s0 s : MachineState} (hi : T.Nd i) (h2 : i < T.tip0)
    (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2) (hl : nl ≤ l.es.length) (hr : nr ≤ r.es.length) (h : MV T i rd nl nr l.es r.es s0 s es st (p :: q)) (hn : es.length < T.cap i) (hpc : s.pc = ad b 160) :
    Amt image s (askP c k x l r p) 122 fun t e _ m => m = 1 ∧ ixs e = p ∧ t.pc = ad b 136 ∧ MV T i rd nl nr l.es r.es s0 t (es ++ [e]) st q := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have t2 := hT.tip0.2
  have i2 := hi.1
  have n1 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n2 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have cl := hT.cap _ n1
  have cr := hT.cap _ n2
  have ci := hT.cap _ hi
  have el := hT.eb _ n1
  have er := hT.eb _ n2
  have ei := hT.eb _ hi
  have ll := h.kv.kl.room
  have lr := h.kv.kr.room
  have rm : T.room i = 2 * T.cap i := if_pos h2
  have hsa : Tab.sa i + 32 ≤ 0x190000 ∧ 0x110000 ≤ Tab.sa i := by unfold Tab.sa; omega
  have rng : ∀ r' ∈ p :: q, r'.1 < T.room (2 * i) ∧ r'.2 < T.room (2 * i + 1) := fun r' hr' => by
    have := h.mi.rng r' (List.mem_append_right _ hr'); omega
  have pr := h.mi.rng p (List.mem_append_right _ List.mem_cons_self)
  have hat := h.at_
  -- ms_pair
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callB hb 160 530 _ _ rfl rfl (by decide) s hpc
  obtain ⟨s2, ⟨k2, y2, l2, l2', r2⟩, x10, x11, q2, g2, m2⟩ := pair_spec hb hT s1 i st p q q1 (by omega) h2 ((g1 _ (by decide)).trans hat.2.1) ((m1 _).trans h.wst) (Z.WaitAt.same m1 h.wait)
  rw [ra1, hb.search.even] at q2
  have G2 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s s2 := g1.trans g2 (by decide) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  -- ms_next_pair
  obtain ⟨s4, r4, q4, ra4, g4, m4⟩ := callB hb 161 540 _ _ rfl rfl (by decide) s2 q2
  have G4 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s s4 := G2.trans g4 (fun _ h => h) (by decide)
  have M4 : ∀ a, s4.getMem a = s.getMem a := fun a => (m4 a).trans (M2 a)
  have E4 : Env T s4 := Env.frameB hT h.env (fun r hr => G4 r (by revert r; decide)) fun a _ _ _ => M4 _
  obtain ⟨s5, ⟨k5, y5, l5, l5', r5⟩, q5, ra5, a10, a11, W5, f1, f2, g5, m5⟩ := next_spec hb hT s4 i st p q q4 E4 (by omega) h2
    ⟨(G4 _ (by decide)).trans hat.1.1, (G4 _ (by decide)).trans hat.1.2⟩ ((G4 _ (by decide)).trans hat.2.1) ((M4 _).trans h.wst) (Z.WaitAt.same M4 h.wait) rng
    ((g4 _ (by decide)).trans x10) ((g4 _ (by decide)).trans x11)
  have G5 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s s5 := G4.trans g5 (by decide) (fun _ h => h)
  have S5 : ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) → s5.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h h' =>
    (outB m5 ha (by unfold Scr at h; simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (M4 _)
  have E5 : Env T s5 := Env.frameB hT h.env (fun r hr => G5 r (by revert r; decide)) fun a ha h h' => S5 a ha h (by omega)
  have val : ∀ {e0 : Nat} {es : List PEnt} {j : Nat}, 0x190000 ≤ e0 → e0 + 24 * j + 24 ≤ srTabLo → j < es.length → EntsAt s e0 es → Val s5 (e0 + 24 * j) (es.getD j default).v :=
    fun {e0 es j} h1 h2 h3 h => by
      obtain ⟨⟨z1, z2, z3⟩, _⟩ := h j h3
      exact ⟨(S5 _ (by omega) (by unfold Scr; omega) (by omega)).trans z1, (S5 _ (by omega) (by unfold Scr; omega) (by omega)).trans z2, z3⟩
  have H := Z.hjoin_spec hb hT s5 q5 E5 hi (log2_lt hT hi) ⟨(G5 _ (by decide)).trans hat.1.1, (G5 _ (by decide)).trans hat.1.2⟩ hq a10 a11
    (by omega) (by omega) (val el.2.2.1 (by omega) (by omega) h.kv.kl.ents) (val er.2.2.1 (by omega) (by omega) h.kv.kr.ents)
  have big := (SafeSteps.trans (SafeSteps.trans (r1.trans r2) r4) r5)
  refine Amt.steps (k1 := 48) (K := 74) big (by omega) (by omega) ?_
  refine Amt.bind H (by decide) ?_
  rintro t a k' m hk' ⟨hm, pt, b10, b11, _, gt, mt⟩
  rw [ra5, hb.search.even] at pt
  have Mt : ∀ a < MEMORY_BYTES, ¬ ((0x1000 ≤ a ∧ a < 0x1060) ∨ (T.F + 120 ≤ a ∧ a < T.F + 128)) → t.getMem (BitVec.ofNat 64 a) = s5.getMem (BitVec.ofNat 64 a) := fun a ha h =>
    outB mt ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  obtain ⟨t', ⟨k7, y7, l7, l7', r7⟩, q7, ra7, c12, g7, m7⟩ := next_end hb hT t _ pt ((gt _ (by decide)).trans E5.sp) ((Mt _ (by omega) (by omega)).trans f2)
  rw [ra4, hb.search.even] at q7
  -- ms_append
  obtain ⟨u, r8, q8, ra8, g8, m8⟩ := callB hb 162 395 _ _ rfl rfl (by decide) t' q7
  have Gu : RegsPreserved ([.x1, .x28, .x29] ++ hCl) s u := fun r hr => by
    have key : ∀ x ∈ [Reg.x1] ++ [Reg.x1, .x12] ++ hCl ++ [.x1, .x5, .x6, .x10, .x11, .x28, .x29], x ∈ [Reg.x1, .x28, .x29] ++ hCl := by decide
    have hr : r ∉ [Reg.x1] ++ [Reg.x1, .x12] ++ hCl ++ [.x1, .x5, .x6, .x10, .x11, .x28, .x29] := fun h => hr (key r h)
    rw [List.mem_append, List.mem_append, List.mem_append, not_or, not_or, not_or] at hr
    rw [g8 r hr.1.1.1, g7 r hr.1.1.2, gt r hr.1.2, G5 r hr.2]
  have Mu : ∀ a, u.getMem a = t.getMem a := fun a => (m8 a).trans (m7 a)
  have Su : ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h h' =>
    (Mu _).trans ((Mt a ha (by unfold Scr at h; omega)).trans (S5 a ha h h'))
  have scr : ∀ {j a : Nat}, j < 2 * T.tip0 → Own T j a → a < MEMORY_BYTES ∧ ¬ Scr T a := fun hj ha => by have := Own.rangeB hT hj ha; unfold Scr; omega
  have Eu : Env T u := Env.frameB hT h.env (fun r hr => Gu r (by revert r; decide)) fun a ha h h' => Su a ha h (by omega)
  have Nu : NodeL T u i rd es := h.node.frM hT hi fun a ha hx => Su a (scr hi.2 ha).1 (scr hi.2 ha).2 (by omega)
  have Wu : WaitAt T u i st q := W5.frameZ (nl := 2 ^ 16) (nr := 2 ^ 16) (fun r' hr' => by have := rng r' (List.mem_cons_of_mem _ hr'); omega) (fun a h1 h2 => (Mu _).trans (Mt a (by omega) (by omega)))
    (fun j hj => (Mu _).trans (Mt _ (by omega) (by omega))) (fun j hj => (Mu _).trans (Mt _ (by omega) (by omega)))
  obtain ⟨v, ⟨k9, y9, l9, l9', r9⟩, A9, -, N9, R9⟩ := append_spec hb hT u i rd es ⟨merkleNodeOf a, p.1, p.2⟩ q8 Eu hi
    ⟨⟨(Gu _ (by decide)).trans hat.1.1, (Gu _ (by decide)).trans hat.1.2⟩, (Gu _ (by decide)).trans hat.2.1, (Gu _ (by decide)).trans hat.2.2⟩ Nu (by omega)
    ((g8 _ (by decide)).trans ((g7 _ (by decide)).trans b10)) ((g8 _ (by decide)).trans ((g7 _ (by decide)).trans b11)) (merkle_hiBit_zero (inMerkle_merkleNodeOf a))
    ((g8 _ (by decide)).trans (c12.trans ((Mt _ (by omega) (by omega)).trans f1))) (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨q9, g9, m9⟩ := R9
  rw [ra8, hb.search.even] at q9
  obtain ⟨w, z1, m10⟩ := u167 hb.search v q9
  refine (Amt.steps (k1 := 24) (K := 0) (((r7.trans r8).trans r9).trans z1.run) (by omega) (by omega) (Amt.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
  have Gw : RegsPreserved ([Reg.x1, .x28, .x29, .x13, .x25] ++ hCl) s w := fun r hr => by
    have key : ∀ x ∈ [Reg.x5, .x6, .x13, .x25] ++ ([.x1, .x28, .x29] ++ hCl), x ∈ [Reg.x1, .x28, .x29, .x13, .x25] ++ hCl := by decide
    have hr : r ∉ [Reg.x5, .x6, .x13, .x25] ++ ([.x1, .x28, .x29] ++ hCl) := fun h => hr (key r h)
    rw [List.mem_append, not_or] at hr
    rw [z1.regs r List.not_mem_nil, g9 r hr.1, Gu r hr.2]
  have keepW : ∀ r, w.getReg r = v.getReg r := fun r => z1.regs r List.not_mem_nil
  -- memory of `append`
  have Sw : ∀ a < MEMORY_BYTES, ¬ (T.eb i ≤ a ∧ a < T.eb i + 24 * T.room i) → ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 8) → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun a ha h h' =>
    (m10 _).trans (outB m9 ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩))
  have kid : ∀ j, j = 2 * i ∨ j = 2 * i + 1 → ∀ a, Own T j a → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) ∧ u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj a ha => by
    have no : ¬ Own T i a := fun c => by have := hT.sep i j a (by omega) (by omega) (by omega) (by omega) c ha; omega
    have hs := scr (by omega) ha
    exact ⟨Sw a hs.1 (fun c => no (Or.inr ⟨hi, Or.inl c⟩)) (fun c => no (Or.inl ⟨by omega, by omega⟩)), Su a hs.1 hs.2 fun c => no (Or.inl ⟨by omega, by omega⟩)⟩
  refine ⟨by omega, rfl, z1.pc, ?_⟩
  have memU : MemEqOutside (MR T i) s0 w := by
    refine mr_trans (mr_trans (mr_trans (mr_trans h.mem (fun a _ => M4 a : MemEqOutside [] s s4) (by simp)) m5 ?_) mt ?_) (rs := [(T.eb i + 24 * es.length, T.eb i + 24 * es.length + 24), (Tab.sa i, Tab.sa i + 8)])
      (fun a ha => (m10 a).trans ((m9 a ha).trans (Mu a))) ?_
    · intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact ⟨(T.F + 112, T.F + 144), by simp, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨(Tab.sa i, Tab.sa i + 32), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact ⟨(0x1000, 0x1060), by simp, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨(T.F + 112, T.F + 144), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨(Tab.sa i, Tab.sa i + 32), by simp, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨Env.frameB hT Eu (fun r hr => (keepW r).trans (g9 r (by revert r; decide))) fun a ha h h' => Sw a ha (by omega) (by omega), ?_, fun r hr => (Gw r fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x28, .x29, .x13, .x25] ++ hCl, x ∈ allClob) r h)).trans (h.regs r hr),
    memU, N9.frM hT hi fun _ _ _ => m10 _, (Sw _ (by omega) (by omega) (by omega)).trans ((Su _ (by omega) (by unfold Scr; omega) (by omega)).trans h.wst), ?_, h.mi.ask hn rfl,
    h.kv.fr hT (by omega) h2 fun j hj a ha => (kid j hj a ha).1.trans (kid j hj a ha).2⟩
  · rw [List.length_append]
    exact ⟨⟨(keepW _).trans A9.1.1, (keepW _).trans A9.1.2⟩, (keepW _).trans A9.2.1, (keepW _).trans A9.2.2⟩
  · exact Wu.frameZ (nl := T.room (2 * i)) (nr := T.room (2 * i + 1)) (fun r' hr' => rng r' (List.mem_cons_of_mem _ hr')) (fun a h1 h2 => Sw a (by omega) (by omega) (by omega))
      (fun j hj => (kid _ (Or.inl rfl) _ (Or.inr ⟨n1, Or.inl ⟨by omega, by omega⟩⟩)).1) (fun j hj => (kid _ (Or.inr rfl) _ (Or.inr ⟨n2, Or.inl ⟨by omega, by omega⟩⟩)).1)

/-! ### A half-step -/

/-- `m2_read` (159) to `m2_more`: child `C` (entries `E`, the next one is `j`), sibling `D` (entries `G`). -/
theorem read_core (hb : SrAt image b) (hT : TabOK T) {i rd st j rg : Nat} {es E G : List PEnt} {s : MachineState} (hi : T.Nd i) (h2 : i < T.tip0) (env : Env T s) (hat : AtS T s i es.length)
    (node : NodeL T s i rd es) (wst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (x10 : s.getReg .x10 = BitVec.ofNat 64 j) (x6 : s.getReg .x6 = BitVec.ofNat 64 (st % 2))
    (kc : NodeK T s (2 * i + st % 2) j E) (hj : j < E.length) (kd : NodeK T s (2 * i + (st + 1) % 2) rg G) (hpc : s.pc = ad b 155) :
    ∃ t, Run image s t 73 ∧ t.pc = ad b 136 ∧ Env T t ∧ AtS T t i es.length ∧ RegsPreserved allClob s t ∧ NodeL T t i rd es ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt T t i (st + 1) ((inB (T.bt (2 * i + st % 2)) G (List.range rg) ((E.getD j default).v.toNat % 2 ^ T.bt (2 * i + st % 2))).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
      NodeK T t (2 * i + st % 2) (j + 1) E ∧ SameF 48 s t (T.eb (2 * i + st % 2)) E.length ∧ NodeK T t (2 * i + (st + 1) % 2) rg G ∧ SameF 48 s t (T.eb (2 * i + (st + 1) % 2)) G.length ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) ∧
      MemEqOutside [(T.F + 112, T.F + 144), (T.eb (2 * i + st % 2), T.eb (2 * i + st % 2) + 24 * T.room (2 * i + st % 2)),
        (T.lb (2 * i + st % 2), T.lb (2 * i + st % 2) + 8 * 2 ^ T.bt (2 * i + st % 2)), (Tab.sa i, Tab.sa i + 32)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have t2 := hT.tip0.2
  have i2 := hi.1
  obtain ⟨nc, nd, -, -, -, -, -⟩ := sib hT (by omega : 1 ≤ i) h2 st
  have m1 := Nat.mod_lt st (by omega : 0 < 2)
  have ec := hT.eb _ nc
  have lc := hT.lb _ nc
  have hsa : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  obtain ⟨s1, r1, y8, y9, m1'⟩ := u159 hb.search s hpc
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callB hb 158 556 _ _ rfl rfl (by decide) s1 r1.pc
  have G2 : RegsPreserved [.x1, .x8, .x9] s s2 := r1.regs.trans g2 (by decide) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1' a)
  have E2 : Env T s2 := Env.frameB hT env (fun r hr => G2 r (by revert r; decide)) fun a _ _ _ => M2 _
  have A2 : AtN T s2 (2 * i + st % 2) := by
    refine ⟨?_, ?_⟩
    · rw [g2 _ (by decide), y8, hat.1.1, x6, shl1, ad8]
    · rw [g2 _ (by decide), y9, hat.1.2, row_kid (by omega) m1]; exact ad8 _ 64
  obtain ⟨t, ⟨k3, l3, a3, b3, r3⟩, A3, K3, U3, D3, -, w3, W3, p3, g3, m3⟩ := read_specB hb hT s2 i _ _ st j rg es.length E G q2 E2 (by omega) h2 rfl rfl A2 ((G2 _ (by decide)).trans x10)
    ((M2 _).trans node.cnt) ((M2 _).trans wst) (kc.frM hT nc fun _ _ _ => M2 _) hj (kd.frM hT nd fun _ _ _ => M2 _)
  rw [ra2, hb.search.even] at p3
  obtain ⟨u, z, m4⟩ := u163 hb.search t p3
  have kr := kc.room
  have keep : ∀ r, u.getReg r = t.getReg r := fun r => z.regs r List.not_mem_nil
  have Mu : ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (T.eb (2 * i + st % 2) ≤ a ∧ a < T.eb (2 * i + st % 2) + 24 * T.room (2 * i + st % 2)) →
      ¬ (T.lb (2 * i + st % 2) ≤ a ∧ a < T.lb (2 * i + st % 2) + 8 * 2 ^ T.bt (2 * i + st % 2)) → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) →
      u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 h3 h4 =>
    (m4 _).trans ((outB m3 ha (by unfold Scr at h1; simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (M2 _))
  have scr : ∀ {j a : Nat}, j < 2 * T.tip0 → Own T j a → a < MEMORY_BYTES ∧ ¬ Scr T a := fun hj ha => by have := Own.rangeB hT hj ha; unfold Scr; omega
  have oth : ∀ n, 1 ≤ n → n < 2 * T.tip0 → n ≠ 2 * i + st % 2 → ∀ a, Own T n a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun n h1 h3 h4 a ha h5 => by
    have no : ¬ Own T (2 * i + st % 2) a := fun c => h4 (hT.sep _ _ a h1 h3 (by omega) nc.2 ha c)
    exact Mu a (scr h3 ha).1 (scr h3 ha).2 (fun c => no (Or.inr ⟨nc, Or.inl c⟩)) (fun c => no (Or.inr ⟨nc, Or.inr (Or.inl c)⟩)) h5
  refine ⟨u, ⟨_, _, ?_, ?_, ((r1.run.trans r2).trans r3).trans z.run⟩, z.pc, ?_, ⟨⟨(keep _).trans A3.1.1, (keep _).trans A3.1.2⟩, (keep _).trans A3.2.1, (keep _).trans A3.2.2⟩, ?_,
    node.frM hT hi (oth i (by omega) hi.2 (by omega)), (m4 _).trans w3, Z.WaitAt.same m4 W3, K3.frM hT nc fun _ _ _ => m4 _, ?_, D3.frM hT nd fun _ _ _ => m4 _, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · exact Env.frameB hT env (fun r hr => (keep r).trans ((g3 r (by revert r; decide)).trans (G2 r (by revert r; decide)))) fun a ha h h' => Mu a ha h (by omega) (by omega) (by rw [hsa]; omega)
  · intro r hr
    rw [keep, g3 r fun h => hr ((by decide : ∀ x ∈ [Reg.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31], x ∈ allClob) r h),
      G2 r fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x8, .x9], x ∈ allClob) r h)]
  · intro k hk
    have a := U3 k hk
    unfold fld lw at a ⊢
    rw [m4, a, M2]
  · intro k hk
    refine fld_congr (own_eb nd kd.room (fun a ha _ => oth _ (by omega) nd.2 (by omega) a ha fun c => ?_) hT) hk
    have := hT.sep i _ a (by omega) hi.2 (by omega) nd.2 (Or.inl ⟨by omega, by omega⟩) ha
    omega
  · exact Mu _ (by rw [hsa]; omega) (by unfold Scr; rw [hsa]; omega) (by rw [hsa]; omega) (by rw [hsa]; omega) (by rw [hsa, hsa]; omega)
  · exact Mu _ (by rw [hsa]; omega) (by unfold Scr; rw [hsa]; omega) (by rw [hsa]; omega) (by rw [hsa]; omega) (by rw [hsa, hsa]; omega)
  · intro a ha
    simp only [List.forall_mem_cons] at ha
    rw [m4, m3 a (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), M2]

/-- `m2_side` with an entry left: a half-step of `moreP`. -/
theorem read_step (hb : SrAt image b) (hT : TabOK T) {i rd nl nr st : Nat} {X Y es : List PEnt} {s0 s : MachineState} (hi : T.Nd i) (h2 : i < T.tip0) (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (h : MV T i rd nl nr X Y s0 s es st []) (x10 : s.getReg .x10 = BitVec.ofNat 64 (st / 2)) (x6 : s.getReg .x6 = BitVec.ofNat 64 (st % 2)) (hlt : st / 2 < if st % 2 = 0 then nl else nr) (hpc : s.pc = ad b 155) :
    ∃ t, Run image s t 73 ∧ t.pc = ad b 136 ∧ MV T i rd nl nr X Y s0 t es (st + 1) (newP (T.bt (2 * i)) (X.take nl) (Y.take nr) st) := by
  have F0 := hT.F
  have i2 := hi.1
  have a1 : (X.take nl).length = nl := by rw [List.length_take]; omega
  have a2 : (Y.take nr).length = nr := by rw [List.length_take]; omega
  have mi : MoreI (T.cap i) nl nr es (st + 1) (newP (T.bt (2 * i)) (X.take nl) (Y.take nr) st) := by
    have := MoreI.read (b := T.bt (2 * i)) (X := X.take nl) (Y := Y.take nr) (n := T.cap i) (es := es) (s := st) (by rw [a1, a2]; exact h.mi)
    rwa [a1, a2] at this
  have kv := h.kv
  rcases Nat.mod_two_eq_zero_or_one st with c | c
  · have d : (st + 1) % 2 = 1 := by omega
    rw [if_pos c] at hlt
    obtain ⟨t, r1, p1, e1, A1, g1, N1, w1, W1, K1, U1, D1, V1, c1, c2, m1⟩ := read_core hb hT (j := st / 2) (rg := min (st / 2) nr) (E := X) (G := Y) hi h2 h.env h.at_ h.node h.wst x10 x6
      (by rw [c]; have := kv.kl; rwa [show min ((st + 1) / 2) nl = st / 2 by omega] at this) (by omega) (by rw [d]; exact kv.kr) hpc
    rw [c] at W1 K1 U1 m1
    rw [d] at D1 V1
    refine ⟨t, r1, p1, e1, A1, fun r hx => (g1 r hx).trans (h.regs r hx), mr_trans h.mem m1 ?_, N1, w1, ?_, mi, c1.trans kv.cl, c2.trans kv.cr, ?_, ?_, fun k hk => (U1 k hk).trans (kv.ul k hk),
      fun k hk => (V1 k hk).trans (kv.ur k hk)⟩
    · intro r hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩
    · rw [newP_read hl hr (by rw [if_pos c]; exact hlt)]
      simp only [if_pos c] at W1 ⊢
      exact W1
    · rw [show min ((st + 1 + 1) / 2) nl = st / 2 + 1 by omega]; exact K1
    · rw [show min ((st + 1) / 2) nr = min (st / 2) nr by omega]; exact D1
  · have d : (st + 1) % 2 = 0 := by omega
    have c' : ¬ st % 2 = 0 := by omega
    rw [if_neg c'] at hlt
    obtain ⟨t, r1, p1, e1, A1, g1, N1, w1, W1, K1, U1, D1, V1, c1, c2, m1⟩ := read_core hb hT (j := st / 2) (rg := min ((st + 1) / 2) nl) (E := Y) (G := X) hi h2 h.env h.at_ h.node h.wst x10 x6
      (by rw [c]; have := kv.kr; rwa [show min (st / 2) nr = st / 2 by omega] at this) (by omega) (by rw [d]; exact kv.kl) hpc
    have eb : T.bt (2 * i + 1) = T.bt (2 * i) := by have := (sib hT (by omega : 1 ≤ i) h2 0).2.2.2.1; simpa using this
    rw [c] at W1 K1 U1 m1
    rw [d] at D1 V1
    refine ⟨t, r1, p1, e1, A1, fun r hx => (g1 r hx).trans (h.regs r hx), mr_trans h.mem m1 ?_, N1, w1, ?_, mi, c1.trans kv.cl, c2.trans kv.cr, ?_, ?_, fun k hk => (V1 k hk).trans (kv.ul k hk),
      fun k hk => (U1 k hk).trans (kv.ur k hk)⟩
    · intro r hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩
    · rw [newP_read hl hr (by rw [if_neg c']; exact hlt)]
      rw [eb, show (st + 1) / 2 = st / 2 + 1 by omega] at W1
      simp only [if_neg c'] at W1 ⊢
      simpa only [one_ne_zero, if_false] using W1
    · rw [show min ((st + 1 + 1) / 2) nl = min ((st + 1) / 2) nl by omega]; exact D1
    · rw [show min ((st + 1) / 2) nr = st / 2 + 1 by omega]; exact K1

/-- `m2_side` (156) with the list at its end: the half-step only counts. -/
theorem skip_step (hb : SrAt image b) (hT : TabOK T) {i rd nl nr st : Nat} {X Y es : List PEnt} {s0 s : MachineState} (hi : T.Nd i) (h2 : i < T.tip0)
    (h : MV T i rd nl nr X Y s0 s es st []) (x5 : s.getReg .x5 = BitVec.ofNat 64 st) (hge : ¬ st / 2 < if st % 2 = 0 then nl else nr) (hpc : s.pc = ad b 152) :
    ∃ t, Run image s t 3 ∧ t.pc = ad b 136 ∧ MV T i rd nl nr X Y s0 t es (st + 1) [] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have F0 := hT.F
  have i2 := hi.1
  have t2 := hT.tip0.2
  have hsa : Tab.sa i = 0x110000 + 32 * i := rfl
  have e8 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [h.at_.2.1]; exact ad8 _ 8
  obtain ⟨t, r1, -, m1⟩ := u156 hb.search s hpc (by rw [e8]; exact ok (by omega) (by omega))
  rw [e8] at m1
  have Mt : ∀ a < MEMORY_BYTES, a ≠ Tab.sa i + 8 → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by rw [m1, if_neg (ne' (by omega) (by omega) hne)]
  have g : ∀ r ∈ KM, t.getReg r = s.getReg r := fun r hx => r1.regs r ((by decide : ∀ r ∈ KM, r ∉ [Reg.x5]) r hx)
  have kv : KV T i nl nr X Y s0 t st := h.kv.fr hT (by omega) h2 fun j hj a ha => Mt a (by have := Own.rangeB hT (by omega) ha; omega) fun c => by
    have := hT.sep i j a (by omega) hi.2 (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩) ha; omega
  have hk : min ((st + 1 + 1) / 2) nl = min ((st + 1) / 2) nl ∧ min ((st + 1) / 2) nr = min (st / 2) nr := by split_ifs at hge <;> omega
  obtain ⟨e, ps, w0, w1, w2, -⟩ := h.wait
  have ps0 : ps = [] := by cases ps with | nil => rfl | cons => simp at w0
  subst ps0
  refine ⟨t, ⟨3, 3, le_rfl, le_rfl, r1.run⟩, r1.pc, Env.frameB hT h.env (fun r hx => g r (by revert r; decide)) fun a ha _ _ => Mt a ha (by omega),
    ⟨⟨(g _ (by decide)).trans h.at_.1.1, (g _ (by decide)).trans h.at_.1.2⟩, (g _ (by decide)).trans h.at_.2.1, (g _ (by decide)).trans h.at_.2.2⟩,
    fun r hx => (r1.regs r fun c => hx ((by decide : ∀ r ∈ [Reg.x5], r ∈ allClob) r c)).trans (h.regs r hx), mr_trans h.mem (rs := [(Tab.sa i + 8, Tab.sa i + 16)]) (fun a ha => ?_) ?_,
    h.node.frM hT hi fun a ha hx => Mt a (by have := Own.rangeB hT hi.2 ha; omega) (by omega), ?_, ⟨e, [], rfl, (Mt _ (by omega) (by omega)).trans w1, (Mt _ (by omega) (by omega)).trans w2, trivial⟩,
    ⟨h.mi.len, h.mi.nodup, fun p hp => by have := h.mi.rng p hp; omega⟩, ⟨kv.cl, kv.cr, by rw [hk.1]; exact kv.kl, by rw [hk.2]; exact kv.kr, kv.ul, kv.ur⟩⟩
  · rw [m1, if_neg]
    rintro rfl
    have := ha _ (List.mem_singleton.mpr rfl)
    rw [tn (by omega)] at this
    dsimp only at this
    omega
  · intro r hm
    rw [List.mem_singleton.mp hm]
    exact ⟨(Tab.sa i, Tab.sa i + 32), by simp, by dsimp only; omega, by dsimp only; omega⟩
  · rw [m1, if_pos rfl, x5]; exact ad8 _ 1

/-! ### The loop -/

/-- What `m2_full` gets. -/
def MQ (T : Tab) (b : Word) (i rd nl nr n0 : Nat) (X Y : List PEnt) (s0 u : MachineState) (F : List PEnt) (m : Nat) : Prop :=
  u.pc = ad b 164 ∧ F.length = n0 + m ∧ ∃ st q, MV T i rd nl nr X Y s0 u F st q

theorem more_loop (hb : SrAt image b) (hT : TabOK T) {i rd nl nr k x : Nat} {l r : PSt} {s0 : MachineState} (hi : T.Nd i) (h2 : i < T.tip0) (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hl : nl ≤ l.es.length) (hr : nr ≤ r.es.length) : ∀ (f : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState), left (T.cap i) nl nr es st ≤ f → st < 2 ^ 64 → s.pc = ad b 136 →
    MV T i rd nl nr l.es r.es s0 s es st q →
    Amt image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) f es st q) (130 * (T.cap i - es.length) + 110 * (nl + nr - st) + 11)
      fun u F _ m => MQ T b i rd nl nr es.length l.es r.es s0 u F m := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have F0 := hT.F
  have i2 := hi.1
  have t2 := hT.tip0.2
  have tb := hT.tb
  have hsa : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have hd := log2_lt hT hi
  have okR : Ok (BitVec.ofNat 64 (T.row i) + 16#64) := by
    rw [show BitVec.ofNat 64 (T.row i) + 16#64 = _ from ad8 _ 16]; exact ok (by unfold Tab.row; omega) (by unfold Tab.row; omega) (by unfold Tab.row; rcases tb.2.2 with h | h <;> [left; right] <;> omega)
  have ci := hT.cap i hi
  have rm : T.room i = 2 * T.cap i := if_pos h2
  have n1 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n2 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have c1 := hT.cap _ n1
  have c2 := hT.cap _ n2
  have a1 : (l.es.take nl).length = nl := by rw [List.length_take]; omega
  have a2 : (r.es.take nr).length = nr := by rw [List.length_take]; omega
  intro f
  induction f with
  | zero =>
    intro es st q s hf hs hpc h
    have hlen := h.mi.len
    unfold left at hf
    have w : s.getMem (s.getReg .x9 + 16#64) = BitVec.ofNat 64 (T.cap i) := by rw [h.at_.1.2, ← ci.1, ← h.env.tab _ hd 2 (by omega)]; exact congrArg _ (ad8 _ 16)
    obtain ⟨t, r1, -, m1⟩ := u140 hb.search s hpc (by rw [h.at_.1.2]; exact okR)
    have r1' := r1.pc
    rw [w, h.at_.2.2, tn (by omega), tn (by omega), if_neg (by omega)] at r1'
    exact (Amt.steps (k1 := 2) (K := 0) r1.run le_rfl le_rfl (Amt.pure ⟨r1', rfl, st, q, h.tmp hT hi h2 r1.regs (by decide) (by decide) m1⟩)).mono (by omega) fun _ _ _ _ _ h => h
  | succ f ih =>
    intro es st q s hf hs hpc h
    have hlen := h.mi.len
    unfold left at hf
    have w : s.getMem (s.getReg .x9 + 16#64) = BitVec.ofNat 64 (T.cap i) := by rw [h.at_.1.2, ← ci.1, ← h.env.tab _ hd 2 (by omega)]; exact congrArg _ (ad8 _ 16)
    obtain ⟨t, r1, -, m1⟩ := u140 hb.search s hpc (by rw [h.at_.1.2]; exact okR)
    have r1' := r1.pc
    have h1 := h.tmp hT hi h2 r1.regs (by decide) (by decide) m1
    rw [w, h.at_.2.2, tn (by omega), tn (by omega)] at r1'
    by_cases hn : T.cap i ≤ es.length
    · rw [show moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) (f + 1) es st q = pure es by cases q <;> rw [moreP, if_pos hn]]
      rw [if_neg (by omega)] at r1'
      exact (Amt.steps (k1 := 2) (K := 0) r1.run le_rfl le_rfl (Amt.pure ⟨r1', rfl, st, q, h1⟩)).mono (by omega) fun _ _ _ _ _ h => h
    rw [if_pos (by omega)] at r1'
    have e24 : t.getReg .x24 + 24#64 = BitVec.ofNat 64 (Tab.sa i + 24) := by rw [h1.at_.2.1]; exact ad8 _ 24
    have e8 : ∀ {v : MachineState}, v.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) → v.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := fun hv => by rw [hv]; exact ad8 _ 8
    have h24 := hsa i
    obtain ⟨u, r2, -, m2⟩ := u142 hb.search t r1' (by rw [e24]; exact ok (by omega) (by omega))
    have r2' := r2.pc
    rw [e24] at r2'
    have h3 := h1.tmp hT hi h2 r2.regs (by decide) (by decide) m2
    cases q with
    | cons p q =>
      rw [moreP, if_neg hn]
      obtain ⟨e, j, ps, hp, -, -, w24, -, -⟩ := h1.wait.cons
      have pr := h.mi.rng p (List.mem_append_right _ List.mem_cons_self)
      have hj : j < 2 ^ 16 := by
        have q1 := h.kv.kl.room; have q2 := h.kv.kr.room
        rw [hp] at pr; split_ifs at pr <;> (dsimp only at pr; omega)
      rw [w24, if_neg (ne' (by omega) (by omega) (by omega) : BitVec.ofNat 64 (j + 1) ≠ BitVec.ofNat 64 0)] at r2'
      have H := ask_step (c := c) hb hT hi h2 hq hl hr h3 (by omega) r2'
      refine (Amt.steps (k1 := 4) (K := 130 * (T.cap i - es.length) + 110 * (nl + nr - st) + 7) (r1.run.trans r2.run) (by omega) (by omega) ?_).mono (by omega) fun _ _ _ _ _ h => h
      refine Amt.bind H (by omega) fun v e' k' m hk ⟨hm, _, pv, hv⟩ => ?_
      have ll : (es ++ [e']).length = es.length + 1 := by simp
      refine (ih (es ++ [e']) st q v (by unfold left; omega) hs pv hv).mono (by omega) fun y F _ m' _ ⟨z1, z2, z3⟩ => ⟨z1, by omega, z3⟩
    | nil =>
      obtain ⟨e, ps, w0, -, w24, -⟩ := h1.wait
      have ps0 : ps = [] := by cases ps with | nil => rfl | cons => simp at w0
      subst ps0
      rw [w24, if_pos (show BitVec.ofNat 64 (hd1 []) = 0#64 from rfl)] at r2'
      have row6 : u.getReg .x22 + u.getReg .x8 <<< 6 = BitVec.ofNat 64 (Tab.sa (2 * i)) := by
        rw [h3.env.s6, h3.at_.1.1, show BitVec.ofNat 64 i <<< 6 = BitVec.ofNat 64 (64 * i) from by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega, ad8]
        unfold Tab.sa; congr 1; ring
      have b8 : BitVec.ofNat 64 (Tab.sa (2 * i)) + 8#64 = BitVec.ofNat 64 (Tab.sa (2 * i) + 8) := ad8 _ 8
      have b40 : BitVec.ofNat 64 (Tab.sa (2 * i)) + 40#64 = BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8) := (ad8 _ 40).trans (by rw [hsa, hsa]; congr 1)
      have q1 := h.kv.kl.room
      have q2 := h.kv.kr.room
      have s1 := hsa (2 * i)
      have s2 := hsa (2 * i + 1)
      obtain ⟨v, r3, x5, -, x7, x28, -, m3⟩ := u144 hb.search u r2' (by rw [row6, b40]; exact ok (by omega) (by omega)) (by rw [row6, b8]; exact ok (by omega) (by omega))
        (by rw [e8 h3.at_.2.1]; exact ok (by omega) (by omega))
      have r3' := r3.pc
      have h4 := h3.tmp hT hi h2 r3.regs (by decide) (by decide) m3
      rw [e8 h3.at_.2.1, h3.wst] at r3' x5
      rw [row6, b8, h3.kv.cl] at r3' x7
      rw [row6, b40, h3.kv.cr] at x28
      rw [b40, h3.kv.cr, ad8, tn (by omega : nl + nr ≤ _)] at r3'
      rw [moreP, if_neg hn, a1, a2]
      have tst : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega
      rw [tst] at r3'
      have R3 := (r1.run.trans r2.run).trans r3.run
      by_cases hlt : st < nl + nr
      · rw [if_pos hlt] at r3' ⊢
        -- half-step
        obtain ⟨y, r4, x6, x10, m4⟩ := u151 hb.search v r3'
        have h5 := h4.tmp hT hi h2 r4.regs (by decide) (by decide) m4
        have r4' := r4.pc
        rw [x5, and1] at r4' x6
        have x10' : y.getReg .x10 = BitVec.ofNat 64 (st / 2) := by
          rw [x10, x5]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, tst, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
        -- the length of the list to read
        have side : ∃ z, ∃ n ≤ 4, SafeSteps image v n n z ∧ z.pc = ad b 151 ∧ RegsPreserved [.x6, .x7, .x10] v z ∧ (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x6 = y.getReg .x6 ∧ z.getReg .x10 = y.getReg .x10 ∧
            z.getReg .x7 = BitVec.ofNat 64 (if st % 2 = 0 then nl else nr) := by
          rcases Nat.mod_two_eq_zero_or_one st with o | o
          · rw [o, if_pos rfl] at r4'
            exact ⟨y, 3, by omega, r4.run, r4', fun r hx => r4.regs r fun h => hx ((by decide : ∀ r ∈ [Reg.x6, .x10], r ∈ [Reg.x6, .x7, .x10]) r h), m4, rfl, rfl, by rw [if_pos o, r4.regs _ (by decide), x7]⟩
          · rw [o, if_neg (by decide)] at r4'
            obtain ⟨z, r5, z7, m5⟩ := u154 hb.search y r4'
            exact ⟨z, 4, le_rfl, r4.run.trans r5.run, r5.pc, r4.regs.trans r5.regs (by decide) (by decide), fun a => (m5 a).trans (m4 a), r5.regs _ (by decide), r5.regs _ (by decide),
              by rw [if_neg (by omega), z7, r4.regs _ (by decide), x28]⟩
        obtain ⟨z, n, hn4, r5, p5, g5, m5, z6, z10, z7⟩ := side
        obtain ⟨a, r6, m6⟩ := u155 hb.search z p5
        have h6 := (h4.tmp hT hi h2 g5 (by decide) (by decide) m5).tmp hT hi h2 r6.regs (by decide) (by decide) m6
        have r6' := r6.pc
        have hside : (if st % 2 = 0 then nl else nr) ≤ MEMORY_BYTES := by split_ifs <;> omega
        rw [z10, x10', z7, tn (by omega), tn hside] at r6'
        have keep : ∀ r, a.getReg r = z.getReg r := fun r => r6.regs r List.not_mem_nil
        have fin : ∀ (K : Nat) (w : MachineState) (q' : List (Nat × Nat)), K ≤ 73 → Run image a w K → w.pc = ad b 136 → MV T i rd nl nr l.es r.es s0 w es (st + 1) q' →
            Amt image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) f es (st + 1) q') (130 * (T.cap i - es.length) + 110 * (nl + nr - st) + 11)
              fun u F _ m => MQ T b i rd nl nr es.length l.es r.es s0 u F m := fun K w q' hK ⟨n', k', b1, b2, b3⟩ pw hw =>
          (Amt.steps (k1 := 89) (((R3.trans r5).trans r6.run).trans b3) (by omega) (by omega) (ih es (st + 1) q' w (by unfold left; omega) (by omega) pw hw)).mono (by omega) fun _ _ _ _ _ h => h
        by_cases hs' : st / 2 < if st % 2 = 0 then nl else nr
        · rw [if_pos hs'] at r6'
          obtain ⟨w, b1, b2, b3⟩ := read_step hb hT hi h2 hl hr h6 ((keep _).trans (z10.trans x10')) ((keep _).trans (z6.trans x6)) hs' r6'
          exact fin 73 w _ le_rfl b1 b2 b3
        · rw [if_neg hs'] at r6'
          obtain ⟨w, b1, b2, b3⟩ := skip_step hb hT hi h2 h6 ((keep _).trans ((g5 _ (by decide)).trans x5)) hs' r6'
          rw [newP_skip hs']
          exact fin 3 w _ (by omega) b1 b2 b3
      · rw [if_neg hlt] at r3' ⊢
        exact (Amt.steps (k1 := 11) (K := 0) R3 (by omega) (by omega) (Amt.pure ⟨r3', rfl, st, [], h4⟩)).mono (by omega) fun _ _ _ _ _ h => h

/-- **`m2_join` to `m2_full` is `moreP`.** -/
theorem more_stmt (hb : SrAt image b) : MoreStmtB image b := by
  intro T c i k x rd l r nl nr es st q s hT hE hi h2 hq hpc hA hN hst hW hM hl hr h1 h1' kl kr hst64
  have F0 := hT.F
  have i2 := hi.1
  have t2 := hT.tip0.2
  have hsa : Tab.sa i = 0x110000 + 32 * i := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e5 : s.getReg .x22 + s.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1, show BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) from by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega, ad8]
    rfl
  obtain ⟨t, r1, -, x24, x25, m1⟩ := u137 hb.search s hpc (by rw [e5]; exact ok (by omega) (by omega))
  rw [e5] at x24 x25
  have g : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23, .x8, .x9], t.getReg r = s.getReg r := fun r hx => r1.regs r ((by decide : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23, .x8, .x9], r ∉ [Reg.x5, .x24, .x25]) r hx)
  have V : MV T i rd nl nr l.es r.es s t es st q := ⟨Env.frameB hT hE (fun r hx => g r (by revert r; decide)) fun _ _ _ _ => m1 _,
    ⟨⟨(g _ (by decide)).trans hA.1, (g _ (by decide)).trans hA.2⟩, x24, x25.trans hN.cnt⟩, fun r hx => r1.regs r fun c => hx ((by decide : ∀ r ∈ [Reg.x5, .x24, .x25], r ∈ allClob) r c), fun a _ => m1 a,
    hN.frM hT hi fun _ _ _ => m1 _, (m1 _).trans hst, Z.WaitAt.same m1 hW, hM,
    KV.fr (s := s) hT (by omega) h2 ⟨hl, hr, kl, kr, fun _ _ => rfl, fun _ _ => rfl⟩ fun _ _ _ _ => m1 _⟩
  refine (Amt.steps (k1 := 3) (K := 130 * (T.cap i - es.length) + 110 * (nl + nr - st) + 11) (Q := fun u F _ m => MQ T b i rd nl nr es.length l.es r.es s u F m) r1.run le_rfl le_rfl (more_loop (c := c) (k := k) (x := x) hb hT hi h2 hq h1 h1' (T.cap i + nl + nr) es st q t (by unfold left; omega) hst64 r1.pc V)).mono (by change _ ≤ 130 * _ + 110 * _ + 20; omega) ?_
  rintro u F _ m _ ⟨z1, z2, st', q', z⟩
  exact ⟨z1, z.env, z.regs, z.mem, z.at_, z.node, ⟨st', q', z.mi⟩, z2, z.kv.kl.ents, z.kv.ul, z.kv.kr.ents, z.kv.ur⟩

end ShrincsGolfCandidate.S2769.Machine.Sr
