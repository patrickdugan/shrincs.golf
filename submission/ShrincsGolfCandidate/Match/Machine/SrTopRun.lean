import ShrincsGolfCandidate.Match.Machine.SrGo

/-! # Tree search, part 6 (`SrTopRun.lean`): entry and clearing loops, the twin check, the chosen tree, the first pair below the root -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

/-! ### Memory -/

/-- The word at the number `a`. -/
abbrev gm (s : MachineState) (a : Nat) : Word := s.getMem (BitVec.ofNat 64 a)

theorem out_at {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) {a : Nat} (ha : a ≤ MEMORY_BYTES) (hd : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) : gm t a = gm s a :=
  h _ fun r hr => by rw [tn ha]; exact hd r hr

/-- Writes at numbers. -/
theorem out_of {rs : List (Nat × Nat)} {s t : MachineState} {ws : List Nat} (h : ∀ a, (∀ w ∈ ws, a ≠ BitVec.ofNat 64 w) → t.getMem a = s.getMem a)
    (hw : ∀ w ∈ ws, w ≤ MEMORY_BYTES ∧ ∃ r ∈ rs, r.1 ≤ w ∧ w < r.2) : MemEqOutside rs s t := fun a ha => h a fun w hm e => by
  obtain ⟨h1, r, hr, h2, h3⟩ := hw w hm
  have := ha r hr
  rw [e, tn h1] at this
  omega

theorem out_sub {r₁ r₂ : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r₁ s t) (hs : ∀ x ∈ r₁, ∃ y ∈ r₂, y.1 ≤ x.1 ∧ x.2 ≤ y.2) : MemEqOutside r₂ s t := fun a ha => h a fun x hx => by
  obtain ⟨y, hy, h1, h2⟩ := hs x hx
  have := ha y hy
  omega

/-! ### Clearing loops -/

/-- All words from `x` to `y` are 0. -/
def Zr (s : MachineState) (x y : Nat) : Prop := ∀ a, x ≤ a → a < y → a % 8 = 0 → gm s a = 0#64

theorem Zr.out {s t : MachineState} {x y : Nat} {rs : List (Nat × Nat)} (h : Zr s x y) (ho : MemEqOutside rs s t) (hy : y ≤ MEMORY_BYTES) (hd : ∀ r ∈ rs, y ≤ r.1 ∨ r.2 ≤ x) : Zr t x y :=
  fun a h1 h2 h3 => (out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans (h a h1 h2 h3)

/-- Generic 3-word clearing loop (`sd zero, 0(t0); addi t0, 8; bltu t0, t1, -8`). -/
theorem z1S {p : Nat} (hc : CodeAt image (ad b p) (bS 24 3)) : ∀ (m : Nat) {s : MachineState} {a : Nat}, s.pc = ad b p → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * (m + 1)) →
    a % 8 = 0 → a + 8 * (m + 1) ≤ 0xe00000 → ∃ t, Stp image b (3 * (m + 1)) (p + 3) [.x5] s t ∧ Zr t a (a + 8 * (m + 1)) ∧ MemEqOutside [(a, a + 8 * (m + 1))] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro m
  induction m with
  | zero =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := tZ1 hc s hpc (by rw [r5]; exact ok h8 (by omega))
    rw [r5, r6, ad8, tn (by omega), if_neg (by omega)] at h
    rw [r5] at m1
    refine ⟨t, h, fun x h1 h2 h3 => ?_, out_of (ws := [a]) (fun x hx => by rw [m1, if_neg (hx _ (by simp))]) (by simp; omega)⟩
    obtain rfl : x = a := by omega
    show t.getMem _ = _
    rw [m1, if_pos rfl]
  | succ m ih =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := tZ1 hc s hpc (by rw [r5]; exact ok h8 (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r5] at m1 e5
    rw [ad8] at e5
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 8) h.pc e5 (by rw [h.keep .x6, r6]; congr 1; ring) (by omega) (by omega)
    have o : MemEqOutside [(a, a + 8 * (m + 1 + 1))] s t := out_of (ws := [a]) (fun x hx => by rw [m1, if_neg (hx _ (by simp))]) (by simp; omega)
    refine ⟨u, by have := h.trans h' [.x5]; rwa [show 3 + 3 * (m + 1) = 3 * (m + 1 + 1) by ring] at this, fun x h1 h2 h3 => ?_, o.trans (out_sub o' (by simp; omega))⟩
    by_cases hx : x = a
    · rw [hx, out_at o' (by omega) (by simp)]; show t.getMem _ = _; rw [m1, if_pos rfl]
    · exact w' x (by omega) (by omega) h3

/-! ### Entry -/

/-- The frame of `ms_search`: saved registers of the caller `s`, and the table. -/
def Sav (T : Tab) (s u : MachineState) : Prop :=
  gm u (T.F + 104) = BitVec.ofNat 64 T.tb ∧ ∀ p ∈ [(0, Reg.x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25), (88, .x26), (96, .x27)],
    gm u (T.F + p.1) = s.getReg p.2

theorem Sav.out {s u v : MachineState} (h : Sav T s u) (hT : TabOK T) {rs : List (Nat × Nat)} (ho : MemEqOutside rs u v) (hd : ∀ r ∈ rs, T.F + 112 ≤ r.1 ∨ r.2 ≤ T.F) : Sav T s v := by
  have := hT.F
  refine ⟨(out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans h.1, fun p hp => (out_at ho ?_ fun r hr => ?_).trans (h.2 p hp)⟩
  all_goals have : p.1 ≤ 96 := by revert p; decide
  · omega
  · have := hd r hr; omega

/-- What the caller gives. -/
structure Pre (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)
  gp : s.getReg .x3 = 0x1000#64
  a0 : s.getReg .x10 = BitVec.ofNat 64 T.tb
  a1 : s.getReg .x11 = BitVec.ofNat 64 T.hp
  a2 : s.getReg .x12 = T.x2
  tab : ∀ d < 10, ∀ k < 8, gm s (T.tb + 64 * d + 8 * k) = T.w d k
  inp : ∀ i, T.tip0 ≤ i → i < 2 * T.tip0 → NodeAt s (BitVec.ofNat 64 (T.hp + 64 * i)) (T.inp i).1 ∧ NodeAt s (BitVec.ofNat 64 (T.hp + 64 * i + 32)) (T.inp i).2
  w0 : T.w 0 0 = BitVec.ofNat 64 T.tip0 ∧ T.w 0 1 = BitVec.ofNat 64 T.R ∧ T.w 0 2 = if T.few then 7#64 else 0#64
  hi : T.F + 144 ≤ T.tb

theorem nodeAt_out {s t : MachineState} {rs : List (Nat × Nat)} (ho : MemEqOutside rs s t) {a : Nat} {v : Node} (h : NodeAt s (BitVec.ofNat 64 a) v) (ha : a + 24 ≤ MEMORY_BYTES)
    (hd : ∀ r ∈ rs, a + 24 ≤ r.1 ∨ r.2 ≤ a) : NodeAt t (BitVec.ofNat 64 a) v := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [ad8] at h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> (try rw [ad8])
  · exact (out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans h0
  · exact (out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans h1
  · exact (out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans h2

theorem Env.out {s t : MachineState} {rs : List (Nat × Nat)} (h : Env T s) (hT : TabOK T) (hr : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r)
    (ho : MemEqOutside rs s t) (h1 : ∀ r ∈ rs, T.tb + 640 ≤ r.1 ∨ r.2 ≤ T.tb) (h2 : ∀ r ∈ rs, T.hp + 128 * T.tip0 ≤ r.1 ∨ r.2 ≤ T.hp + 64 * T.tip0) : Env T t := by
  have := hT.tb
  have := hT.hp
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by simp)).trans h.sp, (hr _ (by simp)).trans h.gp, (hr _ (by simp)).trans h.s2, (hr _ (by simp)).trans h.s3, (hr _ (by simp)).trans h.s4, (hr _ (by simp)).trans h.s5, (hr _ (by simp)).trans h.s6,
    (hr _ (by simp)).trans h.s7, fun d hd k hk => (out_at ho (by omega) fun r hr => by have := h1 r hr; omega).trans (h.tab d hd k hk), fun i hi hi' => ?_⟩
  exact ⟨nodeAt_out ho (h.inp i hi hi').1 (by omega) fun r hr => by have := h2 r hr; omega, nodeAt_out ho (h.inp i hi hi').2 (by omega) fun r hr => by have := h2 r hr; omega⟩

theorem spk {v : Word} {F k l : Nat} (h : v = BitVec.ofNat 64 (F + 144)) (_ : F < 2 ^ 60) (hl : l = 2 ^ 64 - 144 + k) (_ : k < 144) : v + BitVec.ofNat 64 l = BitVec.ofNat 64 (F + k) := by
  subst h hl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- What keygen gives `KG_ms_search` (zeroed memory, table at `sp`, heap in `s6`, `x2 = 0`). -/
structure PreKG (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)
  tbEq : T.tb = T.F + 144
  gp : s.getReg .x3 = 0x1000#64
  s6 : s.getReg .x22 = BitVec.ofNat 64 T.hp
  x2_0 : T.x2 = 0#64
  tab : ∀ d < 10, ∀ k < 8, gm s (T.tb + 64 * d + 8 * k) = T.w d k
  inp : ∀ i, T.tip0 ≤ i → i < 2 * T.tip0 → NodeAt s (BitVec.ofNat 64 (T.hp + 64 * i)) (T.inp i).1 ∧ NodeAt s (BitVec.ofNat 64 (T.hp + 64 * i + 32)) (T.inp i).2
  w0 : T.w 0 0 = BitVec.ofNat 64 T.tip0 ∧ T.w 0 1 = BitVec.ofNat 64 T.R ∧ T.w 0 2 = if T.few then 7#64 else 0#64
  z1 : Zr s 0x110000 0x128000
  z2 : Zr s srTabLo srTabHi

/-- **`ms_search` after its frame in sign** (un-unrolled 3-word clearing loops at `ad b 25..38`). -/
theorem entryR_sg (hc : SearchAt image b) (hE2 : CodeAt image (ad b 25) (bS 18 6))
    (hZ1 : CodeAt image (ad b 31) (bS 24 3)) (hZ2 : CodeAt image (ad b 34) (bS 27 2)) (hZ3 : CodeAt image (ad b 36) (bS 24 3))
    (hT : TabOK T) {p : Nat} {s s' s1 : MachineState} (P : Pre T s)
    (h1 : Stp image b p 25 ([.x2, .x9, .x18, .x19] ++ [.x29]) s s1) (e2 : s1.getReg .x2 = BitVec.ofNat 64 (T.F + 0))
    (e9 : s1.getReg .x9 = s.getReg .x10) (e18 : s1.getReg .x18 = s.getReg .x12) (e19 : s1.getReg .x19 = s.getReg .x11)
    (o1 : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s s1) (sv : Sav T s' s1) :
    ∃ t, Stp image b (p + 3224075) 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s' t ∧
      Zr t 0x110000 0x128000 ∧ Zr t srTabLo srTabHi ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := by
  obtain ⟨F8, F0, F1⟩ := hT.F
  obtain ⟨b8, b1, bsafe⟩ := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hp := hT.hp
  have hpo := hT.hpo
  have ht := hT.tip0
  have q10 : s1.getReg .x10 = BitVec.ofNat 64 T.tb := (h1.keep .x10).trans P.a0
  have tb1 : ∀ d < 10, ∀ k < 8, gm s1 (T.tb + 64 * d + 8 * k) = T.w d k := fun d hd k hk => by
    have := P.hi
    exact (out_at o1 (by omega) (by simp; omega)).trans (P.tab d hd k hk)
  obtain ⟨s2, h2, e20, e21, e23, e22, e5, e6, m2⟩ := tE2 hE2 s1 h1.pc (by rw [q10]; exact ok (by omega) (by omega)) (by rw [q10, ad8]; exact ok (by omega) (by omega)) (by rw [q10, ad8]; exact ok (by omega) (by omega))
  rw [q10] at e20 e21 e23
  rw [ad8] at e21 e23
  obtain ⟨s3, h3, z3, o3⟩ := z1S hZ1 12287 (a := 0x110000) h2.pc e5 e6 (by decide) (by decide)
  obtain ⟨s4, h4, f5, f6, m4⟩ := tZ2 hZ2 s3 h3.pc
  obtain ⟨s5, h5, z5, o5⟩ := z1S hZ3 1062399 (a := srTabLo) h4.pc f5 f6 (by decide) (by decide)
  obtain ⟨s6, h6, g8, g24, m6⟩ := tL hc s5 h5.pc
  have kk : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23, .x9], s6.getReg r = s2.getReg r := fun r hr => by
    have n1 : r ∉ [Reg.x8, .x24] := by revert r; decide
    have n2 : r ∉ [Reg.x5] := by revert r; decide
    have n3 : r ∉ [Reg.x5, .x6] := by revert r; decide
    rw [h6.regs r n1, h5.regs r n2, h4.regs r n3, h3.regs r n2]
  have o2 : MemEqOutside [(0x110000, srTabHi)] s1 s6 := fun a ha => by
    rw [m6, out_sub o5 (by simp) a ha, m4, out_sub o3 (by simp) a ha, m2]
  have oo : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s s6 := o1.trans (out_sub o2 (by simp))
  have run := ((((h1.trans h2 (.x2 :: allClob)).trans h3 (.x2 :: allClob)).trans h4 (.x2 :: allClob)).trans h5 (.x2 :: allClob)).trans h6 (.x2 :: allClob)
  refine ⟨s6, ⟨run.run.of_eq (by omega) (by omega), run.pc, run.regs⟩, ?_, g8, ?_, ?_, sv.out hT o2 (by simp; omega), ?_, ?_, oo⟩
  · have := P.hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun d hd k hk => (out_at o2 (by omega) (by simp; omega)).trans (tb1 d hd k hk), fun i hi hi' => ?_⟩
    · rw [kk _ (by simp), h2.keep .x2, e2, Nat.add_zero]
    · rw [kk _ (by simp), h2.keep .x3, h1.keep .x3, P.gp]
    · rw [kk _ (by simp), h2.keep .x18, e18, P.a2]
    · rw [kk _ (by simp), h2.keep .x19, e19, P.a1]
    · rw [kk _ (by simp), e20, ← P.w0.1]; exact tb1 0 (by decide) 0 (by decide)
    · rw [kk _ (by simp), e21, ← P.w0.2.1]; exact tb1 0 (by decide) 1 (by decide)
    · rw [kk _ (by simp), e22]
    · rw [kk _ (by simp), e23, ← P.w0.2.2]; exact tb1 0 (by decide) 2 (by decide)
    · exact ⟨nodeAt_out oo (P.inp i hi hi').1 (by omega) (by simp; omega), nodeAt_out oo (P.inp i hi hi').2 (by omega) (by simp; omega)⟩
  · rw [kk _ (by simp), h2.keep .x9, e9, P.a0]
  · rw [g24, h5.keep .x22, h4.keep .x22, h3.keep .x22, e22]; rfl
  · exact fun a h1 h2 h3 => by show s6.getMem _ = _; rw [m6]; exact (out_at o5 (by omega) (by simp; omega)).trans ((m4 _).trans (z3 a h1 h2 h3))
  · exact fun a h1 h2 h3 => by show s6.getMem _ = _; rw [m6]; exact z5 a h1 h2 h3

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
