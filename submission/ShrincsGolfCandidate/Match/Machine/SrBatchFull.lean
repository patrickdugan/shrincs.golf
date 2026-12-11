import ShrincsGolfCandidate.Match.Machine.SrBatchMark

/-! # Tree search, second phase: from `m2_full` to `m2_go`

The complete list `F` of node `i` is done: its length goes to the state, and `MS_HL`, `MS_HN` get its entries by left index. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

shrincs_block fu0 := symRun { noAlias := true } (bs 164 7) 0x1000#64 7
shrincs_block fu1 := symRun {} (bs 175 8) 0x1000#64 8

/-- Memory that `m2_full` writes. -/
abbrev fuR (i n : Nat) : List (Nat × Nat) := [(Tab.sa i + 8, Tab.sa i + 16), (aHL, aHL + 8 * 4096), (aHN, aHN + 8 * n)]

/-- **`m2_full` to `m2_go`.** -/
theorem full_spec (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i nx : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hj : i < T.tip0) (hA : AtS T s i F.length)
    (hpc : s.pc = ad b 164) (hx : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i))) = BitVec.ofNat 64 nx) (hnx : nx ≤ 4096) (hF : F.length ≤ 9216) (hR : F.length ≤ T.room i)
    (hli : ∀ e ∈ F, e.li < nx) (hL : Lws s (T.eb i) F) :
    ∃ t n k, n ≤ k ∧ k ≤ 3 * nx + 12 * F.length + 31 ∧ SafeSteps image s n k t ∧ t.pc = ad b 194 ∧ HlI t F nx 0 ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 F.length ∧ RegsPreserved (.x1 :: leafClob) s t ∧ MemEqOutside (fuR i F.length) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q3 : aHN = 0x17e000 := rfl
  have t0 := h.tip0
  have i2 := hi.1
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  obtain ⟨hN, r24, r25⟩ := hA
  have sai : Tab.sa i = 0x110000 + 32 * i := rfl
  have sai2 : Tab.sa (2 * i) = 0x110000 + 64 * i := by unfold Tab.sa; ring
  have b1 : s.getReg .x22 + s.getReg .x8 <<< 6 = BitVec.ofNat 64 (Tab.sa (2 * i)) := by
    rw [e.s6, hN.1, bv_shl_ofNat_eq _ 6 (by omega) (by omega), ad8, sai2]; congr 2; ring
  have b2 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [r24]; exact ad8 _ 8
  -- the length, and the bound of `m2_zhl`
  have r0 := symRun_safe_reloc fu0 rfl (hc.search.sub 164 7 (by decide)) s hpc
    (by
      simp only [Result.obligsSafe, fu0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, evA, evL _ 6 (by decide), BitVec.add_zero]; rw [b1, b2]
      exact ⟨ne' (by omega) (by omega) (by omega), ok (by omega) (by omega), ok (by omega) (by omega)⟩)
  have p0 : fu0.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 164) - 0x1000#64) = ad b 171 := by dsimp only [fu0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [.x5, .x6] s (fu0.res.st.toState s (ad b 171)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (fu0.res.st.toState s (ad b 171)).getMem a = if a = BitVec.ofNat 64 (Tab.sa i + 8) then BitVec.ofNat 64 F.length else s.getMem a := fun a => by
    rw [← b2, ← r25]; rfl
  have x5 : (fu0.res.st.toState s (ad b 171)).getReg .x5 = BitVec.ofNat 64 (aHL + 8 * nx) := by
    have : (fu0.res.st.toState s (ad b 171)).getReg .x5 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 6) <<< 3 + 0x118000#64 := rfl
    rw [this, b1, hx, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x118000#64 : Word) = BitVec.ofNat 64 0x118000 from rfl, ad8]; congr 1; omega
  have x6 : (fu0.res.st.toState s (ad b 171)).getReg .x6 = BitVec.ofNat 64 aHL := rfl
  have q0 : (fu0.res.st.toState s (ad b 171)).pc = ad b 171 := rfl
  generalize fu0.res.st.toState s (ad b 171) = s0 at *
  have o0 : MemEqOutside (fuR i F.length) s s0 := fun a ha => by
    rw [m0, if_neg]; rintro rfl; have := ha (Tab.sa i + 8, Tab.sa i + 16) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
  -- clear the heads
  obtain ⟨s1, h1, w1, o1⟩ := zhlS hc.search (nx - 1) (a := aHL) (e := aHL + 8 * nx) q0 x6 x5 (by omega) (by omega) (by omega)
  have o1' : MemEqOutside (fuR i F.length) s s1 := o0.trans fun a ha => o1 a fun r hr => by
    have := ha (aHL, aHL + 8 * 4096) (by simp); rw [List.mem_singleton.mp hr]; dsimp only at this ⊢; omega
  -- ms_base
  obtain ⟨s2, r2, p2, ra2, g2, m2⟩ := SearchAt.callS (i := 174) hc.search rfl rfl s1 h1.pc
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp [hr]), h1.keep r (by simp [hr]), g0 r (by simp [hr])]
  have far : ∀ {u : MachineState}, MemEqOutside (fuR i F.length) s u → ∀ y ≤ MEMORY_BYTES, (y < 0x110000 ∨ 0x190000 ≤ y) → u.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun hu y h1 h2 =>
    hu _ fun r hr => by
      simp only [fuR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [tn h1]; rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega
  have o2 : MemEqOutside (fuR i F.length) s s2 := fun a ha => (m2 a).trans (o1' a ha)
  have w2 : ∀ k < 8, s2.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).2
    rw [far o2 _ (by unfold Tab.row; omega) (by omega)]
    exact rowW h e hi hk
  have p2' : s2.pc = ad b 342 := by rw [p2]; unfold ad; rw [BitVec.add_assoc]; rfl
  obtain ⟨s3, r3, x13, p3, g3, m3⟩ := base_core hc h hi (w2 0 (by omega)) (w2 1 (by omega)) ⟨(k2 _ (by decide)).trans hN.1, (k2 _ (by decide)).trans hN.2⟩ p2'
  rw [ra2, hc.search.even] at p3
  have k3 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s3.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g3 r (by simp [hr]), k2 r (by simp [hr])]
  -- registers of `m2_hl`
  have r4 := symRun_safe_reloc fu1 rfl (hc.search.sub 175 8 (by decide)) s3 p3 (by trivial)
  have p4 : fu1.res.pc.eval s3 + (b + BitVec.ofNat 64 (4 * 175) - 0x1000#64) = ad b 183 := by dsimp only [fu1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p4] at r4
  have g4 : RegsPreserved [.x5, .x6, .x7, .x30, .x31] s3 (fu1.res.st.toState s3 (ad b 183)) := SymState.regsPreserved rfl s3 _
  have m4 : ∀ a, (fu1.res.st.toState s3 (ad b 183)).getMem a = s3.getMem a := fun a => rfl
  have n25 : s3.getReg .x25 = BitVec.ofNat 64 F.length := (k3 _ (by decide)).trans r25
  have y5 : (fu1.res.st.toState s3 (ad b 183)).getReg .x5 = BitVec.ofNat 64 F.length := n25
  have y6 : (fu1.res.st.toState s3 (ad b 183)).getReg .x6 = BitVec.ofNat 64 (T.eb i + 24 * F.length) := by
    have : (fu1.res.st.toState s3 (ad b 183)).getReg .x6 = s3.getReg .x13 + s3.getReg .x25 * 24#64 := rfl
    rw [this, x13, n25, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul, ad8]; congr 1; ring
  have y30 : (fu1.res.st.toState s3 (ad b 183)).getReg .x30 = BitVec.ofNat 64 (aHN + 8 * F.length) := by
    have : (fu1.res.st.toState s3 (ad b 183)).getReg .x30 = s3.getReg .x25 <<< 3 + 0x17e000#64 := rfl
    rw [this, n25, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x17e000#64 : Word) = BitVec.ofNat 64 0x17e000 from rfl, ad8]; congr 1; omega
  have y31 : (fu1.res.st.toState s3 (ad b 183)).getReg .x31 = BitVec.ofNat 64 aHL := rfl
  have q4 : (fu1.res.st.toState s3 (ad b 183)).pc = ad b 183 := rfl
  generalize fu1.res.st.toState s3 (ad b 183) = s4 at *
  have e4 : ∀ a, s4.getMem a = s1.getMem a := fun a => (m4 a).trans ((m3 a).trans (m2 a))
  have o4 : MemEqOutside (fuR i F.length) s s4 := fun a ha => (e4 a).trans (o1' a ha)
  -- the loop
  obtain ⟨t, h5, hI, o5⟩ := hlS hc.search (F := F) (eb := T.eb i) (nx := nx) e8 e0 (by omega) hnx hF hli F.length (s := s4) le_rfl q4 y5 y6 y30 y31
    (fun j hj => by unfold lw; rw [far o4 _ (by omega) (by omega)]; exact hL j hj)
    (fun x hx => by rw [wl_end, e4, w1 x (by omega)]; rfl)
  refine ⟨t, _, _, ?_, ?_, ((((r0.trans h1.run).trans r2).trans r3).trans r4).trans h5.run, h5.pc, hI, ?_, fun r hr => ?_, o4.trans fun a ha => o5 a fun r hr => ?_⟩
  · simp only [fu0.res, fu1.res]; omega
  · simp only [fu0.res, fu1.res]; omega
  · rw [o5 _ fun r hr => by rw [tn (by omega)]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> dsimp only <;> omega, e4,
      o1 _ fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega, m0, if_pos rfl]
  · simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h5.keep r (by simp [hr]), g4 r (by simp [hr]), k3 r (by simp [hr])]
  · have a1 := ha (aHL, aHL + 8 * 4096) (by simp)
    have a2 := ha (aHN, aHN + 8 * F.length) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    dsimp only at a1 a2
    rcases hr with rfl | rfl <;> dsimp only <;> omega

end ShrincsGolfCandidate.S2769.Machine.Sr
