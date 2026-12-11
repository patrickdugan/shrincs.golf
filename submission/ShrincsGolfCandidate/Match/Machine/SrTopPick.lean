import ShrincsGolfCandidate.Match.Machine.SrTopTree

/-! # Tree search, part 6 (`SrTopPick.lean`): `ms_pick`, the chosen tree goes to the heap, parents before children

`Sel st i x j y e`: below entry `x` of node `i`, the chosen entry of node `j` is number `y`, and it is `e`. Before node `i` the heap has the index of every node whose parent is done, and the value of every
node that is done. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Entries of a subtree -/

theorem AtE.nd' : ∀ {t : Tr} {st : PSt} {i k x j : Nat} {es : List PEnt}, Fits T c t i k x → Wf t st → AtE st i j es → i ≤ j ∧ j < 2 * T.tip0 ∧ Sub i j
  | .tip _, .tip _, _, _, _, _, _, f, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨le_rfl, f.2.1, 0, by simp⟩
  | .join .., .join .., i, _, _, j, _, f, w, h => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨le_rfl, by omega, 0, by simp⟩
    · obtain ⟨a, a', k, e⟩ := AtE.nd' fl w.2.2.1 h
      exact ⟨by omega, a', k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; omega⟩
    · obtain ⟨a, a', k, e⟩ := AtE.nd' fr w.2.2.2 h
      exact ⟨by omega, a', k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; omega⟩
  | .tip _, .join .., _, _, _, _, _, _, w, _ => w.elim
  | .join .., .tip _, _, _, _, _, _, _, w, _ => w.elim

theorem EntT.node {s : MachineState} : ∀ {st : PSt} {i j : Nat} {es : List PEnt}, 2 ≤ i → EntT T s i st → AtE st i j es → EntsAt s (T.eb j) es ∧ es.length ≤ T.room j
  | .tip _, _, _, _, _, l, h => by obtain ⟨rfl, rfl⟩ := h; exact l
  | .join .., i, _, _, i2, l, h => by
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact l.1 (by omega)
    · exact EntT.node (by omega) l.2.1 h
    · exact EntT.node (by omega) l.2.2 h

theorem EntsAt.same {s u : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) (m : ∀ x < es.length, ∀ z < 24, gm u (eb + 24 * x + z) = gm s (eb + 24 * x + z)) : EntsAt u eb es := fun x hx => by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h x hx
  exact ⟨⟨(m x hx 0 (by decide)).trans h1, (m x hx 8 (by decide)).trans h2, h3⟩, (congrArg (fun w : Word => w.toNat % 2 ^ 32) (m x hx 16 (by decide))).trans h4, h5⟩

theorem EntT.same {s u : MachineState} : ∀ {st : PSt} {i : Nat}, EntT T s i st → (∀ j es, AtE st i j es → j ≠ 1 → ∀ x < es.length, ∀ z < 24, gm u (T.eb j + 24 * x + z) = gm s (T.eb j + 24 * x + z)) → 2 ≤ i → EntT T u i st
  | .tip es, i, l, m, i2 => ⟨EntsAt.same l.1 (m i es ⟨rfl, rfl⟩ (by omega)), l.2⟩
  | .join es _ _ _ _, i, l, m, i2 => ⟨fun h => ⟨EntsAt.same (l.1 h).1 (m i es (.inl ⟨rfl, rfl⟩) h), (l.1 h).2⟩, EntT.same l.2.1 (fun j e h => m j e (.inr (.inl h))) (by omega),
      EntT.same l.2.2 (fun j e h => m j e (.inr (.inr h))) (by omega)⟩

theorem LazyAt.ent {s : MachineState} : ∀ {t : Tr} {st : PSt} {i rd : Nat}, LazyAt T s t i rd st → EntT T s i st
  | .tip _, .tip _, _, _, l => ⟨l.1.ents, l.1.room⟩
  | .join .., .join .., _, _, l => ⟨fun h => ⟨(l.1 h).ents, (l.1 h).room⟩, LazyAt.ent l.2.2.2.2.2.1, LazyAt.ent l.2.2.2.2.2.2⟩
  | .tip _, .join .., _, _, l => l.elim
  | .join .., .tip _, _, _, l => l.elim

/-! ### The chosen entries -/

def Sel : PSt → Nat → Nat → Nat → Nat → PEnt → Prop
  | .tip es, i, x, j, y, e => j = i ∧ y = x ∧ e = es.getD x default
  | .join es l r _ _, i, x, j, y, e => (j = i ∧ y = x ∧ e = es.getD x default) ∨ Sel l (2 * i) (es.getD x default).li j y e ∨ Sel r (2 * i + 1) (es.getD x default).ri j y e

theorem Sel.at : ∀ {t : Tr} {st : PSt} {i x j y : Nat} {e : PEnt}, Wf t st → x < st.es.length → Sel st i x j y e → ∃ es, AtE st i j es ∧ y < es.length ∧ e = es.getD y default
  | .tip _, .tip es, _, _, _, _, _, _, hx, h => by obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨es, ⟨rfl, rfl⟩, hx, rfl⟩
  | .join .., .join es _ _ _ _, _, _, _, _, _, w, hx, h => by
    obtain ⟨-, a, b⟩ := w.1 _ (getD_mem hx)
    rcases h with ⟨rfl, rfl, rfl⟩ | h | h
    · exact ⟨es, .inl ⟨rfl, rfl⟩, hx, rfl⟩
    · obtain ⟨e, h1, h2⟩ := Sel.at w.2.2.1 a h; exact ⟨e, .inr (.inl h1), h2⟩
    · obtain ⟨e, h1, h2⟩ := Sel.at w.2.2.2 b h; exact ⟨e, .inr (.inr h1), h2⟩
  | .tip _, .join .., _, _, _, _, _, w, _, _ => w.elim
  | .join .., .tip _, _, _, _, _, _, w, _, _ => w.elim

/-- Every node below `i` has a chosen entry. -/
theorem Sel.ex : ∀ {t : Tr} {st : PSt} {i k x z j : Nat}, Fits T c t i k z → Wf t st → Sub i j → j < 2 * T.tip0 → ∃ y e, Sel st i x j y e
  | .tip _, .tip es, i, _, x, _, j, f, _, ⟨k, hk⟩, hj => by
    refine ⟨x, _, ?_, rfl, rfl⟩
    cases k with
    | zero => simpa using hk
    | succ k =>
      have h1 := Nat.div_mul_le_self j (2 ^ (k + 1))
      have h2 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      rw [hk] at h1
      have := Nat.mul_le_mul_left i h2
      have := f.1
      omega
  | .join .., .join es l r _ _, i, _, x, _, j, f, w, ⟨k, hk⟩, hj => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    cases k with
    | zero => exact ⟨x, _, .inl ⟨by simpa using hk, rfl, rfl⟩⟩
    | succ k =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hk
      rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ k) with h | h
      · obtain ⟨y, e, he⟩ := Sel.ex fl w.2.2.1 ⟨k, by omega⟩ hj; exact ⟨y, e, .inr (.inl he)⟩
      · obtain ⟨y, e, he⟩ := Sel.ex fr w.2.2.2 ⟨k, by omega⟩ hj; exact ⟨y, e, .inr (.inr he)⟩
  | .tip _, .join .., _, _, _, _, _, _, w, _, _ => w.elim
  | .join .., .tip _, _, _, _, _, _, _, w, _, _ => w.elim

/-- A node that is not the top has a chosen parent. -/
theorem Sel.up : ∀ {st : PSt} {i x j y : Nat} {e : PEnt}, Sel st i x j y e → j = i ∧ y = x ∨ ∃ y' e', Sel st i x (j / 2) y' e' ∧ y = if j % 2 = 0 then e'.li else e'.ri
  | .tip _, _, _, _, _, _, h => .inl ⟨h.1, h.2.1⟩
  | .join es l r _ _, i, x, j, y, e, h => by
    rcases h with h | h | h
    · exact .inl ⟨h.1, h.2.1⟩
    · right
      rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, h2⟩
      · exact ⟨x, _, .inl ⟨by omega, rfl, rfl⟩, by rw [if_pos (by omega)]⟩
      · exact ⟨y', e', .inr (.inl h1), h2⟩
    · right
      rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, h2⟩
      · exact ⟨x, _, .inl ⟨by omega, rfl, rfl⟩, by rw [if_neg (by omega)]⟩
      · exact ⟨y', e', .inr (.inr h1), h2⟩

theorem vt_of {u : MachineState} : ∀ {st : PSt} {i x : Nat}, (∀ j y e, Sel st i x j y e → gm u (T.hp + 32 * j + 24) = BitVec.ofNat 64 y ∧ NodeAt u (BitVec.ofNat 64 (T.hp + 32 * j)) e.v) →
    VTAt u (BitVec.ofNat 64 T.hp) (st.pick x) i
  | .tip _, i, x, h => by
    obtain ⟨h1, h2⟩ := h i x _ ⟨rfl, rfl, rfl⟩
    exact ⟨by rw [ad8]; exact h2, by rw [ad8]; exact h1⟩
  | .join .., i, x, h => ⟨by rw [ad8]; exact (h i x _ (.inl ⟨rfl, rfl, rfl⟩)).2, vt_of fun j y e hj => h j y e (.inr (.inl hj)), vt_of fun j y e hj => h j y e (.inr (.inr hj))⟩

theorem sub23 {j : Nat} (h : 2 ≤ j) : Sub 2 j ∨ Sub 3 j := by
  obtain ⟨k, hk⟩ := sub_one j (by omega)
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at hk
    rcases (by omega : j / 2 ^ k = 2 ∨ j / 2 ^ k = 3) with h | h
    exacts [.inl ⟨k, h⟩, .inr ⟨k, h⟩]

/-! ### The loop -/

/-- The two chosen subtrees. -/
def Sel2 (l r : PSt) (x1 x2 j y : Nat) (e : PEnt) : Prop := Sel l 2 x1 j y e ∨ Sel r 3 x2 j y e

structure PInv (T : Tab) (l r : PSt) (x1 x2 : Nat) (s : MachineState) (i : Nat) : Prop where
  ix : ∀ j y e, Sel2 l r x1 x2 j y e → j / 2 < i → gm s (T.hp + 32 * j + 24) = BitVec.ofNat 64 y
  nv : ∀ j y e, Sel2 l r x1 x2 j y e → j < i → NodeAt s (BitVec.ofNat 64 (T.hp + 32 * j)) e.v

/-- What the loop reads. -/
structure PSrc (T : Tab) (c : Ctx) (tl tr : Tr) (k : Nat) (l r : PSt) (x1 x2 : Nat) (s : MachineState) : Prop where
  fl : Fits T c tl 2 k 0
  fr : Fits T c tr 3 k 1
  wl : Wf tl l
  wr : Wf tr r
  h1 : x1 < l.es.length
  h2 : x2 < r.es.length
  el : EntT T s 2 l
  er : EntT T s 3 r

theorem PSrc.at {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (p : PSrc T c tl tr k l r x1 x2 s) {j y : Nat} {e : PEnt} (h : Sel2 l r x1 x2 j y e) :
    T.Nd j ∧ EntAt s (T.eb j) y e ∧ y < T.room j := by
  rcases h with h | h
  · obtain ⟨es, a, hy, rfl⟩ := Sel.at p.wl p.h1 h
    obtain ⟨j1, j2, -⟩ := AtE.nd' p.fl p.wl a
    obtain ⟨e1, e2⟩ := EntT.node le_rfl p.el a
    exact ⟨⟨j1, j2⟩, e1 y hy, by omega⟩
  · obtain ⟨es, a, hy, rfl⟩ := Sel.at p.wr p.h2 h
    obtain ⟨j1, j2, -⟩ := AtE.nd' p.fr p.wr a
    obtain ⟨e1, e2⟩ := EntT.node (by decide) p.er a
    exact ⟨⟨by omega, j2⟩, e1 y hy, by omega⟩

theorem PSrc.out (hT : TabOK T) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s u : MachineState} (p : PSrc T c tl tr k l r x1 x2 s) {rs : List (Nat × Nat)} (o : MemEqOutside rs s u)
    (hd : ∀ r ∈ rs, r.2 ≤ 0x190000) : PSrc T c tl tr k l r x1 x2 u := by
  have key : ∀ j, T.Nd j → ∀ n, n ≤ T.room j → ∀ x < n, ∀ z < 24, gm u (T.eb j + 24 * x + z) = gm s (T.eb j + 24 * x + z) := fun j nd n hn x hx z hz => by
    have := (hT.eb j nd).2
    exact out_at o (by unfold MEMORY_BYTES; omega) fun r hr => by have := hd r hr; omega
  refine ⟨p.fl, p.fr, p.wl, p.wr, p.h1, p.h2, EntT.same p.el (fun j es a _ => ?_) le_rfl, EntT.same p.er (fun j es a _ => ?_) (by decide)⟩
  · obtain ⟨j1, j2, -⟩ := AtE.nd' p.fl p.wl a
    exact key j ⟨j1, j2⟩ _ (EntT.node le_rfl p.el a).2
  · obtain ⟨j1, j2, -⟩ := AtE.nd' p.fr p.wr a
    exact key j ⟨by omega, j2⟩ _ (EntT.node (by decide) p.er a).2

abbrev pkCl : List Reg := [.x1, .x5, .x6, .x7, .x8, .x9, .x13, .x14, .x15, .x16, .x27, .x28, .x31]
abbrev pkW (T : Tab) : List (Nat × Nat) := [(T.hp + 64, T.hp + 64 * T.tip0)]

theorem a24 (e y : Nat) : BitVec.ofNat 64 e + BitVec.ofNat 64 y * 24#64 = BitVec.ofNat 64 (e + 24 * y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_comm, Nat.add_mod_mod, show (24 : Nat) % 2 ^ 64 = 24 from rfl, Nat.mod_add_mod]
theorem aSh (h i k : Nat) : BitVec.ofNat 64 h + BitVec.ofNat 64 i <<< k = BitVec.ofNat 64 (h + 2 ^ k * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, ← Nat.add_mod, Nat.mul_comm]

theorem li_of {w : Word} {a c : Nat} (h : w.toNat % 2 ^ 32 = a + 2 ^ 16 * c) (ha : a < 2 ^ 16) (hc : c < 2 ^ 16) : (w <<< 48) >>> 48 = BitVec.ofNat 64 a ∧ (w <<< 32) >>> 48 = BitVec.ofNat 64 c := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] <;> omega

/-- One round of `ms_node`. -/
theorem pkR (hc : SrAt image b) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} {i : Nat} (P : PSrc T c tl tr k l r x1 x2 s) (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0)
    (E : Env T s) (L : Lvl T s i) (I : PInv T l r x1 x2 s i) (hpc : s.pc = ad b 85) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 37 ∧ SafeSteps image s n' k' u ∧ Env T u ∧ PSrc T c tl tr k l r x1 x2 u ∧ PInv T l r x1 x2 u (i + 1) ∧ Lvl T u (i + 1) ∧ RegsPreserved pkCl s u ∧ MemEqOutside (pkW T) s u ∧
      u.pc = ad b (if i + 1 < 2 * T.tip0 then 85 else 110) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have h0 := hT.tip0
  have hF := hT.F
  obtain ⟨hp8, hp1⟩ := hT.hp
  obtain ⟨y, e, hy⟩ : ∃ y e, Sel2 l r x1 x2 i y e := by
    rcases sub23 i2 with h | h
    · obtain ⟨y, e, h⟩ := Sel.ex (x := x1) P.fl P.wl h i3; exact ⟨y, e, .inl h⟩
    · obtain ⟨y, e, h⟩ := Sel.ex (x := x2) P.fr P.wr h i3; exact ⟨y, e, .inr h⟩
  obtain ⟨nd, en, yr⟩ := P.at hy
  obtain ⟨b8, b0, b1⟩ := (hT.eb i nd).2
  -- the row
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := lvlS (p := 85) (fun s h => tPV hc.search s h) (fun s h => tPV2 hc.search s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)
  -- the list
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := SearchAt.callS (i := 88) hc.search rfl rfl s1 h1.pc
  have q2' : s2.pc = ad b 342 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have E2 : Env T s2 := Env.out (rs := []) E1 hT (fun r hr => g2 r (by revert r; decide)) (fun a _ => m2 a) (by simp) (by simp)
  obtain ⟨s3, r3, e13, q3, g3, m3⟩ := base_spec hc hT E2 nd ⟨(g2 _ (by decide)).trans A1.1, (g2 _ (by decide)).trans A1.2⟩ q2'
  rw [ra2, hc.search.even] at q3
  have mm : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have k3 : ∀ q ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], s3.getReg q = s1.getReg q := fun q hq => by rw [g3 q (by revert q; decide), g2 q (by revert q; decide)]
  have E3 : Env T s3 := Env.out (rs := []) E1 hT (fun q hq => k3 q (by revert q; decide)) (fun a _ => (m3 a).trans (m2 a)) (by simp) (by simp)
  have r8 : s3.getReg .x8 = BitVec.ofNat 64 i := (k3 _ (by simp)).trans A1.1
  have ah : s3.getReg .x19 + s3.getReg .x8 <<< 5 = BitVec.ofNat 64 (T.hp + 32 * i) := by rw [E3.s3, r8]; exact aSh _ _ 5
  have ah' : s3.getReg .x19 + s3.getReg .x8 <<< 6 = BitVec.ofNat 64 (T.hp + 64 * i) := by rw [E3.s3, r8]; exact aSh _ _ 6
  have wy : s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64) = BitVec.ofNat 64 y := by rw [ah, ad8, mm]; exact I.ix i y e hy (by omega)
  have ae : s3.getReg .x13 + s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64) * 24#64 = BitVec.ofNat 64 (T.eb i + 24 * y) := by
    rw [wy, e13, a24]
  obtain ⟨s4, r4, p4, g4, e31, e28, e14, e15, m4⟩ := tP1 hc.search s3 q3 (by rw [ah, ad8]; exact ok (by omega) (by omega)) (by rw [ae]; exact ok (by omega) (by omega)) (by rw [ae, ad8]; exact ok (by omega) (by omega))
  rw [ah] at e31
  rw [ae] at e28 e14
  rw [ae, ad8] at e15
  obtain ⟨⟨v0, v1, v2⟩, v3, v4, v5⟩ := en
  rw [mm, v0] at e14
  rw [mm, v1] at e15
  obtain ⟨s5, h5, m5⟩ := tP2 hc.search s4 p4 (by rw [e31]; exact ok (by omega) (by omega)) (by rw [e31, ad8]; exact ok (by omega) (by omega)) (by rw [e31, ad8]; exact ok (by omega) (by omega))
  rw [e31, ad8, ad8, e14, e15] at m5
  have r58 : s4.getReg .x8 = BitVec.ofNat 64 i := (g4 .x8 (by decide)).trans r8
  have r520 : s4.getReg .x20 = BitVec.ofNat 64 T.tip0 := (g4 .x20 (by decide)).trans E3.s4
  have c5 : (s4.getReg .x8).toNat < (s4.getReg .x20).toNat ↔ i < T.tip0 := by rw [r58, r520, tn (by omega), tn (by omega)]
  have E4 : Env T s4 := Env.out (rs := []) E3 hT (fun q hq => g4 q (by revert q; decide)) (fun a _ => m4 a) (by simp) (by simp)
  obtain ⟨li, ri⟩ := li_of v3 v4 v5
  -- both ends of the round
  obtain ⟨s6, k6, hk6, h6, o6, m6⟩ : ∃ s6 k6, k6 ≤ 6 ∧ Stp image b k6 107 [.x5, .x6] s5 s6 ∧ MemEqOutside (pkW T) s5 s6 ∧ ∀ a ≤ MEMORY_BYTES, gm s6 a = if i < T.tip0 ∧ a = T.hp + 64 * i + 56 then BitVec.ofNat 64 e.ri
      else if i < T.tip0 ∧ a = T.hp + 64 * i + 24 then BitVec.ofNat 64 e.li else gm s5 a := by
    by_cases ct : i < T.tip0
    · rw [if_pos (c5.2 ct)] at h5
      have k19 : s5.getReg .x19 = s3.getReg .x19 := (h5.keep .x19).trans (g4 .x19 (by decide))
      have k8 : s5.getReg .x8 = s3.getReg .x8 := (h5.keep .x8).trans (g4 .x8 (by decide))
      have k28 : s5.getReg .x28 = BitVec.ofNat 64 (T.eb i + 24 * y) := (h5.keep .x28).trans e28
      have m5_16 : s5.getMem (BitVec.ofNat 64 (T.eb i + 24 * y + 16)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * y + 16)) := by
        rw [m5, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), m4, mm]
      obtain ⟨s6, h6, m6⟩ := tP3 hc.search s5 h5.pc (by rw [k19, k8, ah', ad8]; exact ok (by omega) (by omega)) (by rw [k19, k8, ah', ad8]; exact ok (by omega) (by omega)) (by rw [k28, ad8]; exact ok (by omega) (by omega)) (by rw [k28, k19, k8, ah', ad8, ad8]; exact ne' (by omega) (by omega) (by omega))
      rw [k19, k8, ah', ad8, ad8, k28, ad8, m5_16, li, ri] at m6
      refine ⟨s6, 6, le_rfl, h6, out_of (ws := [T.hp + 64 * i + 56, T.hp + 64 * i + 24]) (fun a ha => ?_) ?_, fun a ha => ?_⟩
      · rw [m6, if_neg (ha _ (by simp)), if_neg (ha _ (by simp))]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_left]; omega
      change s6.getMem _ = _
      rw [m6]
      simp only [ct, true_and]
      congr 1
      · rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn ha, tn (by omega)] at this, fun h => by rw [h]⟩
      · congr 1
        rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn ha, tn (by omega)] at this, fun h => by rw [h]⟩
    · rw [if_neg fun h => ct (c5.1 h)] at h5
      exact ⟨s5, 0, by decide, ⟨SafeSteps.refl _, h5.pc, fun _ _ => rfl⟩, fun _ _ => rfl, fun a _ => by simp [ct]⟩
  have m5' : ∀ a ≤ MEMORY_BYTES, gm s5 a = if a = T.hp + 32 * i + 16 then 0#64 else if a = T.hp + 32 * i + 8 then nodeLo1 e.v else if a = T.hp + 32 * i then nodeLo0 e.v else gm s a := fun a ha => by
    have q : ∀ z, z ≤ MEMORY_BYTES → ((BitVec.ofNat 64 a = BitVec.ofNat 64 z) = (a = z)) := fun z hz => by
      rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn ha, tn hz] at this, fun h => by rw [h]⟩
    change s5.getMem _ = _
    rw [m5, m4, mm]
    simp only [q _ (by omega : T.hp + 32 * i + 16 ≤ MEMORY_BYTES), q _ (by omega : T.hp + 32 * i + 8 ≤ MEMORY_BYTES), q _ (by omega : T.hp + 32 * i ≤ MEMORY_BYTES)]
  have o5 : MemEqOutside (pkW T) s s5 := out_of (ws := [T.hp + 32 * i + 16, T.hp + 32 * i + 8, T.hp + 32 * i]) (fun a ha => by
      rw [m5, if_neg (ha _ (by simp)), if_neg (ha _ (by simp)), if_neg (ha _ (by simp)), m4, mm])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_left]; omega)
  obtain ⟨s7, h7, e8, m7⟩ := tPN hc.search s6 h6.pc
  have o7 : MemEqOutside (pkW T) s s7 := fun a ha => (m7 a).trans ((o6 a ha).trans (o5 a ha))
  have g7 : RegsPreserved [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31] s3 s7 :=
    ((g4.trans h5.regs (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]) (by decide) (by decide)).trans h6.regs (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]) (by decide) (by decide)).trans h7.regs (by decide) (by decide)
  have g13 : RegsPreserved pkCl s s3 := ((h1.regs.trans g2 (c := pkCl) (by decide) (by decide)).trans g3 (c := pkCl) (by decide) (by decide))
  have E7 : Env T s7 := Env.out E hT (fun q hq => by rw [g7 q (by revert q; decide), g13 q (by revert q; decide)]) o7
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)
  have r68 : s6.getReg .x8 = BitVec.ofNat 64 i := by rw [h6.keep .x8, h5.keep .x8, r58]
  have E6 : s6.getReg .x20 = BitVec.ofNat 64 T.tip0 := by rw [h6.keep .x20, h5.keep .x20, r520]
  have c7 : (s6.getReg .x8 + 1#64).toNat < (s6.getReg .x20 <<< 1).toNat ↔ i + 1 < 2 * T.tip0 := by
    rw [r68, E6, BitVec.toNat_shiftLeft, ad8 i 1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have rd : ∀ a ≤ MEMORY_BYTES, gm s7 a = if i < T.tip0 ∧ a = T.hp + 64 * i + 56 then BitVec.ofNat 64 e.ri else if i < T.tip0 ∧ a = T.hp + 64 * i + 24 then BitVec.ofNat 64 e.li else
      if a = T.hp + 32 * i + 16 then 0#64 else if a = T.hp + 32 * i + 8 then nodeLo1 e.v else if a = T.hp + 32 * i then nodeLo0 e.v else gm s a := fun a ha => by
    rw [← m5' a ha, ← m6 a ha]; exact m7 _
  -- every choice at node `i` is the one in memory
  have uq : ∀ y' e', Sel2 l r x1 x2 i y' e' → e'.v = e.v ∧ e'.li = e.li ∧ e'.ri = e.ri := fun y' e' h' => by
    obtain ⟨-, ⟨⟨u0, u1, u2⟩, u3, u4, u5⟩, yr'⟩ := P.at h'
    have yy : y' = y := by
      have q := congrArg BitVec.toNat ((I.ix i y' e' h' (by omega)).symm.trans (I.ix i y e hy (by omega)))
      have := (hT.cap i nd).2.2
      rwa [tn (by omega), tn (by omega)] at q
    subst yy
    rw [v3] at u3
    exact ⟨S2795.node_eq_of_parts (u0.symm.trans v0) (u1.symm.trans v1) (u2.trans v2.symm), by omega, by omega⟩
  refine ⟨s7, k1 + (1 + (5 + (8 + (4 + (k6 + 3))))), k1 + (1 + (8 + (11 + (4 + (k6 + 3))))), by omega, by omega, h1.run.trans (r2.trans (r3.trans (r4.trans (h5.run.trans (h6.run.trans h7.run))))), E7,
    P.out hT o7 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega), ⟨fun j y' e' hj lt => ?_, fun j y' e' hj lt => ?_⟩, ⟨?_, ?_, ?_⟩, g13.trans g7 (by decide) (by decide), o7, ?_⟩
  · have ndj := (P.at hj).1
    by_cases ji : j / 2 = i
    · -- a child of `i`
      have par : ∃ y0 e0, Sel2 l r x1 x2 i y0 e0 ∧ y' = if j % 2 = 0 then e0.li else e0.ri := by
        rcases hj with h | h
        · rcases Sel.up h with ⟨rfl, -⟩ | ⟨y0, e0, h1, h2⟩
          · omega
          · exact ⟨y0, e0, .inl (ji ▸ h1), h2⟩
        · rcases Sel.up h with ⟨rfl, -⟩ | ⟨y0, e0, h1, h2⟩
          · omega
          · exact ⟨y0, e0, .inr (ji ▸ h1), h2⟩
      obtain ⟨y0, e0, h1, rfl⟩ := par
      obtain ⟨-, q1, q2⟩ := uq _ _ h1
      have ndj2 := ndj.2
      rw [rd _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with hm | hm
      · rw [if_neg (by omega), if_pos (by omega), if_pos hm, q1]
      · rw [if_pos (by omega), if_neg (by omega), q2]
    · have ndj2 := ndj.2
      rw [rd _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact I.ix j y' e' hj (by omega)
  · have ndj := (P.at hj).1
    have ndj2 := ndj.2
    by_cases ji : j = i
    · subst ji
      obtain ⟨q1, -⟩ := uq _ _ hj
      rw [q1]
      refine ⟨?_, ?_, ?_⟩
      · refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [ad8]; refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [ad8]; refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl, v2]
    · obtain ⟨n0, n1, n2⟩ := I.nv j y' e' hj (by omega)
      rw [ad8] at n1 n2
      refine ⟨?_, ?_, ?_⟩
      · refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n0
      · rw [ad8]; refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n1
      · rw [ad8]; refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n2
  · rw [e8, r68]; exact ad8 _ _
  · rw [g7 _ (by decide), k3 _ (by simp), A1.2, Nat.add_sub_cancel]; rfl
  · rw [g7 _ (by decide), k3 _ (by simp), e27, Nat.add_sub_cancel]
  · rw [h7.pc]
    by_cases c : i + 1 < 2 * T.tip0
    · rw [if_pos c, if_pos (c7.2 c)]
    · rw [if_neg c, if_neg fun h => c (c7.1 h)]

/-- All rounds. -/
theorem pkL (hc : SrAt image b) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} : ∀ (N : Nat) {s : MachineState} {i : Nat}, i + (N + 1) = 2 * T.tip0 → 2 ≤ i →
    PSrc T c tl tr k l r x1 x2 s → Env T s → Lvl T s i → PInv T l r x1 x2 s i → s.pc = ad b 85 →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 37 * (N + 1) ∧ SafeSteps image s n' k' u ∧ Env T u ∧ PInv T l r x1 x2 u (2 * T.tip0) ∧ PSrc T c tl tr k l r x1 x2 u ∧ RegsPreserved pkCl s u ∧ MemEqOutside (pkW T) s u ∧ u.pc = ad b 110 := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 P E L I hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pkR hc hT hb P i2 (by omega) E L I hpc
    rw [if_neg (by omega)] at h10
    rw [show i + 1 = 2 * T.tip0 by omega] at h6
    exact ⟨u, n', k', h1, by omega, h3, h4, h6, h5, h8, h9, h10⟩
  | succ N ih =>
    intro s i hN i2 P E L I hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pkR hc hT hb P i2 (by omega) E L I hpc
    rw [if_pos (by omega)] at h10
    obtain ⟨v, n2, k2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih (by omega) (by omega) h5 h4 h7 h6 h10
    exact ⟨v, n' + n2, k' + k2, by omega, by omega, h3.trans a3, a4, a5, a6, h8.trans a7 (by simp) (by simp), h9.trans a8, a9⟩

/-- **`ms_pick`** (83 to 346): the chosen tree is in the heap. For any flag. -/
theorem pickS1 (hc : SrAt image b) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (P : PSrc T c tl tr k l r x1 x2 s) (E : Env T s)
    (r9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (hpc : s.pc = ad b 83) :
    ∃ u n' k', n' ≤ k' ∧ k' + 60 ≤ 74 * T.tip0 ∧ SafeSteps image s n' k' u ∧ u.pc = ad b 321 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x10 = 1#64 ∧ RegsPreserved allClob s u ∧ MemEqOutside (pkW T) s u ∧
      VTAt u (BitVec.ofNat 64 T.hp) (l.pick x1) 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) (r.pick x2) 3 := by
  have h0 := hT.tip0
  have hF := hT.F
  obtain ⟨s1, h1, e8, e27, m1⟩ := tP0 hc.search s hpc
  have e9 := (h1.keep .x9).trans r9
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have rt : ∀ j y e, Sel2 l r x1 x2 j y e → j / 2 < 2 → gm s (T.hp + 32 * j + 24) = BitVec.ofNat 64 y := fun j y e hj lt => by
    have nd := (P.at hj).1.1
    rcases hj with h | h
    · rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, -⟩
      · exact w1
      · have := (P.at (.inl h1)).1.1; omega
    · rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, -⟩
      · exact w2
      · have := (P.at (.inr h1)).1.1; omega
  obtain ⟨u, n', k', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := pkL hc hT hb (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl (P.out (rs := []) hT (fun a _ => m1 a) (by simp)) E1 ⟨e8, e9, e27⟩
    ⟨fun j y e hj lt => (m1 _).trans (rt j y e hj lt), fun j y e hj lt => by have := (P.at hj).1.1; omega⟩ h1.pc
  obtain ⟨v, h2, e10, m2⟩ := tPE hc.search u a9
  have fin : ∀ j y e, Sel2 l r x1 x2 j y e → gm v (T.hp + 32 * j + 24) = BitVec.ofNat 64 y ∧ NodeAt v (BitVec.ofNat 64 (T.hp + 32 * j)) e.v := fun j y e hj => by
    have nd := (P.at hj).1.2
    refine ⟨(m2 _).trans (a5.ix j y e hj (by omega)), ?_⟩
    have := a5.nv j y e hj nd
    unfold NodeAt at this ⊢
    simpa only [m2] using this
  refine ⟨v, 2 + (n' + 2), 2 + (k' + 2), by omega, by omega, h1.run.trans (a3.trans h2.run), h2.pc, ?_, e10, ?_, fun a ha => (m2 a).trans ((a8 a ha).trans (m1 a)), vt_of fun j y e hj => fin j y e (.inl hj), vt_of fun j y e hj => fin j y e (.inr hj)⟩
  · rw [h2.keep .x2, a7 _ (by decide), h1.keep .x2]
  · exact (h1.regs.trans a7 (c := allClob) (by decide) (by decide)).trans h2.regs (by decide) (by decide)

/-- The flag of the joint search: row 0, offset 24. -/
theorem flagM {s : MachineState} (E : Env T s) : s.getMem (BitVec.ofNat 64 (T.tb + 24)) = T.w 0 3 := E.tab 0 (by decide) 3 (by decide)

/-- **`ms_pick`** (82 to 346), when the search has no offers. -/
theorem pickS (hc : SrAt image b) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (P : PSrc T c tl tr k l r x1 x2 s) (E : Env T s)
    (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (fl : T.w 0 3 = 0#64) (hpc : s.pc = ad b 82) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 74 * T.tip0 ∧ SafeSteps image s n' k' u ∧ u.pc = ad b 321 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x10 = 1#64 ∧ RegsPreserved allClob s u ∧ MemEqOutside (pkW T) s u ∧
      VTAt u (BitVec.ofNat 64 T.hp) (l.pick x1) 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) (r.pick x2) 3 := by
  have hF := hT.F
  have htb := hT.tb
  have tb' : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb := tb
  obtain ⟨s1, h1, e9, m1⟩ := nP hc s hpc (by rw [E.sp, ad8]; exact ok (by omega) (by omega)) (by rw [E.sp, ad8, tb', ad8]; exact ok (by omega) (by omega)) (by rw [E.sp, ad8, tb', ad8, flagM E, fl])
  rw [E.sp, ad8, tb'] at e9
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  obtain ⟨u, n', k', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := pickS1 hc hT hb (P.out (rs := []) hT (fun a _ => m1 a) (by simp)) E1 e9 ((m1 _).trans w1) ((m1 _).trans w2) h1.pc
  exact ⟨u, 5 + n', 5 + k', by omega, by omega, h1.run.trans a3, a4, a5.trans (h1.keep .x2), a6, h1.regs.trans a7 (by decide) (by simp), fun a ha => (a8 a ha).trans (m1 a), a9, a10⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
