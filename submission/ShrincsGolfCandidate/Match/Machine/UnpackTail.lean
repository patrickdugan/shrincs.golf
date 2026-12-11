import ShrincsGolfCandidate.Match.Machine.UnpackSlots

/-! # Lane U: counters, salt, bit setup (39 to 63), carried remainders (89 to 111), test & epilogue -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 39 to 58 -/

shrincs_block eP := symRun {} (ucut 38 5) (PU 38) 29
shrincs_block eE := symRun {} (ucut 43 2) (PU 43) 29
shrincs_block eF := symRun {} (ucut 45 3) (PU 45) 29
shrincs_block eG := symRun {} (ucut 48 10) (PU 48) 29

/-- Digits, constants and frame between the loops. -/
structure MidI (s0 : MachineState) (sp : Nat) (sig : Sig) (N : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s3 : t.getReg .x19 = 0x1a00#64
  digs : Digs t N 185

theorem MidI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s t : MachineState} (h : MidI s0 sp sig N s)
    {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, 0x1060 ≤ r.1 ∧ r.2 ≤ 0x1070 ∨ 0x1090 ≤ r.1 ∧ r.2 ≤ 0x10e0) : MidI s0 sp sig N t where
  fr := h.fr.next hsp hr hc.1 hm fun r hr => .inl (hrs r hr)
  s3 := (hr _ hc.2).trans h.s3
  digs := h.digs.keep le_rfl hm fun r hr => by have := hrs r hr; omega

/-- Digit `i` loaded at a fixed offset from `s3`. -/
theorem MidI.at {s0 : MachineState} {sp : Nat} {sig : Sig} {N : Nat} {t : MachineState} (h : MidI s0 sp sig N t) (i : Nat) (hi : i < 185) :
    t.getMem (t.getReg .x19 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (dig N i) := by
  rw [h.s3, show (0x1a00#64 : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, h.digs i hi]

theorem dig_zero_lt4 (N l : Nat) (hl : l < 4) : dig N l = 0 := by
  have hr : smallRad.getD l 0 = 1 := by interval_cases l <;> decide
  rw [dig, hr, Nat.mod_one]

/-- The byte behind the last whole byte of the stream, as `lbu` reads it: seven stream bits, then one chain bit. -/
theorem last_byte {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) : (extractByte (t.getMem 2584#64) 5).zeroExtend 64 = BitVec.ofNat 64 (byt sig 2509 1) := by
  have e : (extractByte (t.getMem 2584#64) 5) = t.getByte 2589#64 := rfl
  have hb : (t.getByte 2589#64).toNat = byt sig 2509 1 := by
    rw [byt, ← rb_num h 2509 1 (by decide)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    by_cases hi : i < 8
    · rw [readBuffer_getLsbD t (80 + 2509) 1 i hi, show 80 + 2509 + i / 8 = 2589 by omega, Nat.mod_eq_of_lt hi]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have := byt_lt sig 2509 1
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

/-- Bit 120 of chain-like values 128 to 132, in `s5`: one bit behind the stream, then the four bits of digit 14. -/
theorem bit_load {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 38) : ∃ t, Go 5 s t ∧ t.pc = PU 43 ∧ MidI s0 sp sig N t ∧ t.getReg .x21 = BitVec.ofNat 64 (bitT sig N) ∧ ∀ a, t.getMem a = s.getMem a := by
  have v := h.at 14 (by decide)
  have w := last_byte h.fr.raw
  have hB := byt_lt sig 2509 1
  have g1 := go_sym eP 5 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, eP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, h.fr.gp, and_true]; decide)
  have i1 := h.next hsp (SymState.regsPreserved (clob := [.x6, .x21]) (by decide) s _) (by decide) (t := eP.res.toState s) (rs := []) (fun a _ => rfl) (by simp)
  refine ⟨_, g1, rfl, i1, ?_, fun a => rfl⟩
  have e : (eP.res.toState s).getReg .x21 = s.getMem (s.getReg .x19 + BitVec.ofNat 64 (8 * 14)) <<< 0 ||| (extractByte (s.getMem 2584#64) 5).zeroExtend 64 >>> 8 := by
    simp only [Result.toState_getReg, eP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h.fr.gp]; rfl
  rw [e, v, w, bv_shr_ofNat_eq _ _ (by omega), show byt sig 2509 1 / 2 ^ 8 = 0 by omega, BitVec.shiftLeft_zero, BitVec.or_zero, bitT]

/-- One R3 `load8` call seen from the caller. -/
theorem MidI.load8 {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s : MachineState} (h : MidI s0 sp sig N s)
    (hpc : s.pc = VF_PC_load_le_bytes) (p k : Nat) (hj : 80 ≤ p ∧ p + 8 ≤ 2838) (h1 : s.getReg .x1 = PU k) (hk : PU k &&& ~~~1#64 = PU k)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 p) :
    ∃ t, Go 53 s t ∧ t.pc = PU k ∧ t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) 8) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + 8) ∧
      MidI s0 sp sig N t ∧ RegsPreserved load8R3Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, g, p1, v, w8, k1, m⟩ := call_load8_r3 s hpc sig h.fr.raw p hj h8
  exact ⟨t, g, by rw [p1, h1, hk], v, w8, h.next hsp k1 (by decide) (rs := []) (fun a _ => m a) (by simp), k1, m⟩

/-- One R3 `load_le_bytes` call seen from the caller. -/
theorem MidI.llb {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s : MachineState} (h : MidI s0 sp sig N s)
    (hpc : s.pc = VF_PC_load_le_bytes + 4#64) (p n k : Nat) (hn : 1 ≤ n ∧ n ≤ 8) (hj : 80 ≤ p ∧ p + n ≤ 2838) (h1 : s.getReg .x1 = PU k) (hk : PU k &&& ~~~1#64 = PU k)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, Go (4 + 6 * n) s t ∧ t.pc = PU k ∧ t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + n) ∧
      MidI s0 sp sig N t ∧ RegsPreserved llbR3Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, g, p1, v, w8, k1, m⟩ := call_llb_r3 s hpc sig h.fr.raw p n hn.1 hn.2 hj h8 h11
  exact ⟨t, g, by rw [p1, h1, hk], v, w8, h.next hsp k1 (by decide) (rs := []) (fun a _ => m a) (by simp), k1, m⟩

theorem mid_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hctr0 : ∀ l < 4, s0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hpc : s.pc = PU 38) : ∃ t, Go 100 s t ∧ ChainI s0 sp sig N 0 t := by
  obtain ⟨t0, g0, p0, i0, a0, m0⟩ := bit_load hsp s h hpc
  have hc : ∀ l < 4, t0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l) := fun l hl => by
    rw [dig_zero_lt4 N l hl, m0, h.fr.mem _ (by
      intro r hr
      simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [bv_ofNat_toNat_of_lt (by omega)]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega), hctr0 l hl]
  -- first 8 bytes of the salt
  have g1 := go_sym eE 2 (by decide) (by decide) t0 p0 (by simp [Result.obligs, eE.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x8] t0 (eE.res.toState t0) := SymState.regsPreserved (by decide) t0 _
  have m1 : ∀ a, (eE.res.toState t0).getMem a = t0.getMem a := fun a => rfl
  have i1 := i0.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have a21 : (eE.res.toState t0).getReg .x21 = BitVec.ofNat 64 (bitT sig N) := (k1 _ (by decide)).trans a0
  have a8 : (eE.res.toState t0).getReg .x8 = BitVec.ofNat 64 2652 := by
    simp only [Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]; rfl
  obtain ⟨t2, g2, p2, v2, w8_2, i2, k2, m2⟩ := i1.load8 hsp rfl 2652 45 (by decide) rfl (by decide) a8
  generalize eE.res.toState t0 = t1 at *
  have b21 := (k2 .x21 (by decide)).trans a21
  -- next 3 bytes
  have g3 := go_sym eF 3 (by decide) (by decide) t2 p2 (by simp [Result.obligs, eF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i2.fr.gp]; decide)
  have k3 : RegsPreserved [.x1, .x11] t2 (eF.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (eF.res.toState t2).getMem x = if x = BitVec.ofNat 64 0x1060 then BitVec.ofNat 64 (byt sig 2572 8) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, eF.res, memEval, Addr.eval, E.eval, i2.fr.gp, v2]; rfl
  have i3 := i2.next hsp k3 (by decide) (store_frame m3 (by decide)) (by simp)
  have c8 : (eF.res.toState t2).getReg .x8 = BitVec.ofNat 64 2660 := (k3 .x8 (by decide)).trans w8_2
  obtain ⟨t4, g4, p4, v4, w8_4, i4, k4, m4⟩ := i3.llb hsp rfl 2660 3 48 (by decide) (by decide) rfl (by decide) c8 rfl
  have c21 := (k4 .x21 (by decide)).trans ((k3 .x21 (by decide)).trans b21)
  clear c8
  generalize eF.res.toState t2 = t3 at *
  -- top 9 bits of the salt + chain loop init
  have v10 := i4.at 15 (by decide)
  have hD := dig_lt N (i := 15) (by decide)
  have hD' := (smallRad_le 15 (by decide)).2.1 (by decide)
  have hB := byt_lt sig 2580 3
  have e1 : BitVec.ofNat 64 (byt sig 2580 3) ||| BitVec.ofNat 64 (dig N 15) <<< 24 = BitVec.ofNat 64 (byt sig 2580 3 + dig N 15 * 2 ^ 24) :=
    or_glue hB (by decide)
  have g5 := go_sym eG 10 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, eG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i4.s3, i4.fr.gp, and_true]; decide)
  have k5 : RegsPreserved [.x6, .x8, .x9, .x10, .x18, .x20, .x22, .x23] t4 (eG.res.toState t4) := SymState.regsPreserved (by decide) t4 _
  have m5 : ∀ x, (eG.res.toState t4).getMem x = if x = BitVec.ofNat 64 0x1068 then BitVec.ofNat 64 (byt sig 2580 3 + dig N 15 * 2 ^ 24) else t4.getMem x := fun x => by
    rw [← e1, ← v10]
    simp only [Result.toState_getMem, eG.res, memEval, Addr.eval, E.eval, BinOp.eval, i4.fr.gp, v4]; rfl
  have i5 := i4.next hsp k5 (by decide) (store_frame m5 (by decide)) (by simp)
  have hm : ∀ x, (eG.res.toState t4).getMem x = if x = BitVec.ofNat 64 0x1068 then BitVec.ofNat 64 (byt sig 2580 3 + dig N 15 * 2 ^ 24) else
      if x = BitVec.ofNat 64 0x1060 then BitVec.ofNat 64 (byt sig 2572 8) else t0.getMem x := fun x => by
    rw [m5, m4, m3, m2, m1]
  refine ⟨_, ((((g0.trans g1).trans g2).trans g3).trans g4 |>.trans g5).mono (by decide),
    ⟨i5.fr, rfl, i5.s3, rfl, i5.digs, fun i hi => absurd hi (by omega), ⟨?_, ?_, fun l hl => ?_⟩⟩, rfl, rfl, rfl,
    (k5 _ (by decide)).trans c21, ?_, ?_⟩
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), hc l hl]
  · simp only [Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, w8_4]
  · simp only [Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, i4.s3]; rfl

/-! ### Carried remainders: 84 to 98 -/

shrincs_block rA := symRun {} (ucut 83 4) (PU 83) 29
shrincs_block rB := symRun {} (ucut 87 1) (PU 87) 29
shrincs_block rC := symRun {} (ucut 88 3) (PU 88) 29
shrincs_block rD := symRun {} (ucut 91 7) (PU 91) 29

/-- Remainders `0 .. k - 1` are in memory. -/
def Cars (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ c < k,
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c)) = BitVec.ofNat 64 (byt sig (2510 + 13 * c) 8) ∧
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c + 8)) = BitVec.ofNat 64 (byt sig (2510 + 13 * c + 8) 5 + dig N (10 + c) * 2 ^ 40)

structure CarI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends MidI s0 sp sig N t where
  slots : Slots t sig N 133
  hd : Hd t sig N
  pc : t.pc = PU (if k < 4 then 87 else 98)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2590 + 13 * k)
  s2 : t.getReg .x18 = 0x10e0#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * k)
  s7 : t.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (10 + k))
  cars : Cars t sig N k

theorem car_start {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 133 s) : ∃ t, Go 4 s t ∧ CarI s0 sp sig N 0 t := by
  have g := go_sym rA 4 (by decide) (by decide) s h.pc (by simp [Result.obligs, rA.res, Oblig.all])
  have k1 : RegsPreserved [.x8, .x18, .x20, .x23] s (rA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), h.s3, h.digs⟩, h.slots, ⟨h.hd.r0, h.hd.r1, h.hd.ctr⟩, rfl, ?_, ?_, ?_, ?_,
    fun c hc => absurd hc (by omega)⟩
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.s3]; rfl

theorem car_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 4) (s : MachineState)
    (h : CarI s0 sp sig N k s) : ∃ t, Go 98 s t ∧ CarI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym rB 1 (by decide) (by decide) s hpc (by simp [Result.obligs, rB.res, Oblig.all])
  have k1 : RegsPreserved [.x1] s (rB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (rB.res.toState s).getMem a = s.getMem a := fun a => rfl
  have i1 := h.toMidI.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  obtain ⟨t2, g2, p2, v2, w8_2, i2, k2, m2⟩ := i1.load8 hsp rfl (2590 + 13 * k) 88 (by omega) rfl (by decide) h.s0
  generalize rB.res.toState s = t1 at *
  rw [show 2590 + 13 * k - 80 = 2510 + 13 * k by omega] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have b20 := (k12 .x20 (by decide)).trans h.s4
  have g3 := go_sym rC 3 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, rC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b20, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have k3 : RegsPreserved [.x1, .x11] t2 (rC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (rC.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (byt sig (2510 + 13 * k) 8) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, rC.res, memEval, Addr.eval, E.eval, b20, v2, BitVec.add_zero]
  have i3 := i2.next hsp k3 (by decide) (store_frame m3 (by omega)) (by simp only [List.mem_singleton, forall_eq]; omega)
  have c8 : (rC.res.toState t2).getReg .x8 = BitVec.ofNat 64 (2590 + 13 * k + 8) := (k3 .x8 (by decide)).trans w8_2
  obtain ⟨t4, g4, p4, v4, w8_4, i4, k4, m4⟩ := i3.llb hsp rfl (2590 + 13 * k + 8) 5 91 (by decide) (by omega) rfl (by decide) c8 rfl
  clear c8
  generalize rC.res.toState t2 = t3 at *
  rw [show 2590 + 13 * k + 8 - 80 = 2510 + 13 * k + 8 by omega] at v4
  have k14 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t4 := (k12.trans k3 (fun _ h => h) (by decide)).trans k4 (fun _ h => h) (by decide)
  have h18 := (k14 .x18 (by decide)).trans h.s2
  have h20 := (k14 .x20 (by decide)).trans h.s4
  have h23 := (k14 .x23 (by decide)).trans h.s7
  have hd := i4.digs (10 + k) (by omega)
  have g5 := go_sym rD 7 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, rD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h23, h20, bv_ofNat_add, BitVec.add_zero, and_true]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have e2 : BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5) ||| BitVec.ofNat 64 (dig N (10 + k)) <<< 40 =
      BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5 + dig N (10 + k) * 2 ^ 40) := or_glue (byt_lt sig _ 5) (by decide)
  have m5 : ∀ x, (rD.res.toState t4).getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5 + dig N (10 + k) * 2 ^ 40) else t4.getMem x := fun x => by
    rw [← e2]
    simp only [Result.toState_getMem, rD.res, memEval, Addr.eval, E.eval, BinOp.eval, h23, h20, hd, v4, bv_ofNat_add, BitVec.add_zero]
    rfl
  have k5 : RegsPreserved [.x10, .x20, .x23, .x28] t4 (rD.res.toState t4) := SymState.regsPreserved (by decide) t4 _
  have i5 := i4.next hsp k5 (by decide) (store_frame m5 (by omega)) (by simp only [List.mem_singleton, forall_eq]; omega)
  have hm : ∀ x, (rD.res.toState t4).getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5 + dig N (10 + k) * 2 ^ 40) else
      if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (byt sig (2510 + 13 * k) 8) else s.getMem x := fun x => by
    rw [m5, m4, m3, m2, m1]
  have hf : MemEqOutside [(0x10a0 + 16 * k, 0x10a0 + 16 * k + 16)] s (rD.res.toState t4) := fun x hx => by
    have := hx _ List.mem_cons_self
    have hne : ∀ j < 16, x ≠ BitVec.ofNat 64 (0x10a0 + 16 * k + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  have hu : (BitVec.ofNat 64 (0x10a0 + 16 * k + 16)).ult 0x10e0#64 = decide (0x10a0 + 16 * k + 16 < 0x10e0) := onat_ult (by omega) (by decide)
  refine ⟨_, ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by decide), i5, h.slots.keep le_rfl hf (by simp only [List.mem_singleton, forall_eq]; omega),
    h.hd.keep hf (by simp only [List.mem_singleton, forall_eq]; omega), ?_, ?_, (k5 _ (by decide)).trans h18, ?_, ?_, fun c hc => ?_⟩
  · simp only [Result.toState_pc, rD.res, E.eval, CmpOp.eval, BinOp.eval, h20, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 4
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · rw [(k5 .x8 (by decide)).trans w8_4]; congr 1
  · simp only [Result.toState_getReg, rD.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]; congr 1
  · simp only [Result.toState_getReg, rD.res, RegFile.get, E.eval, BinOp.eval, h23, bv_ofNat_add]; congr 1
  · rw [hm, hm]
    by_cases hck : c = k
    · subst hck
      exact ⟨by rw [if_neg (by rw [onat_inj] <;> omega), if_pos rfl], by rw [if_pos rfl]⟩
    · rw [if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
      exact h.cars c (by omega)

/-! ### Top remainder: 99 to 106 -/

shrincs_block uA := symRun {} (ucut 98 1) (PU 98) 29
shrincs_block uB := symRun {} (ucut 99 3) (PU 99) 29
shrincs_block uC := symRun {} (ucut 102 4) (PU 102) 29

theorem top_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : CarI s0 sp sig N 4 s) : ∃ t, Go 77 s t ∧ t.pc = PU 106 ∧ MidI s0 sp sig N t ∧ Slots t sig N 133 ∧ Hd t sig N ∧ Cars t sig N 4 ∧
      t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8) ∧ t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := by
  have g1 := go_sym uA 1 (by decide) (by decide) s h.pc (by simp [Result.obligs, uA.res, Oblig.all])
  have k1 : RegsPreserved [.x1] s (uA.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (uA.res.toState s).getMem a = s.getMem a := fun a => rfl
  have i1 := h.toMidI.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  obtain ⟨t2, g2, p2, v2, w8_2, i2, k2, m2⟩ := i1.load8 hsp rfl 2642 99 (by decide) rfl (by decide) h.s0
  generalize uA.res.toState s = t1 at *
  have b20 : t2.getReg .x20 = 0x10e0#64 := (k2 .x20 (by decide)).trans ((k1 .x20 (by decide)).trans h.s4)
  have g3 := go_sym uB 3 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, uB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b20, and_true]; decide)
  have k3 : RegsPreserved [.x1, .x11] t2 (uB.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (uB.res.toState t2).getMem x = if x = BitVec.ofNat 64 0x1090 then BitVec.ofNat 64 (byt sig 2562 8) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, uB.res, memEval, Addr.eval, E.eval, b20, v2]; rfl
  have i3 := i2.next hsp k3 (by decide) (store_frame m3 (by decide)) (by simp)
  have c8 : (uB.res.toState t2).getReg .x8 = BitVec.ofNat 64 2650 := (k3 .x8 (by decide)).trans w8_2
  obtain ⟨t4, g4, p4, v4, _, i4, k4, m4⟩ := i3.llb hsp rfl 2650 2 102 (by decide) (by decide) rfl (by decide) c8 rfl
  have c20 := (k4 .x20 (by decide)).trans ((k3 .x20 (by decide)).trans b20)
  clear c8
  generalize uB.res.toState t2 = t3 at *
  have v9 := i4.at 9 (by decide)
  have g5 := go_sym uC 4 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, uC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i4.s3, c20, and_true]; decide)
  have e1 : BitVec.ofNat 64 (byt sig 2570 2) ||| BitVec.ofNat 64 (dig N 9) <<< 16 = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := or_glue (byt_lt sig _ 2) (by decide)
  have m5 : ∀ x, (uC.res.toState t4).getMem x = if x = BitVec.ofNat 64 0x1098 then BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) else t4.getMem x := fun x => by
    rw [← e1, ← v9]
    simp only [Result.toState_getMem, uC.res, memEval, Addr.eval, E.eval, BinOp.eval, c20, v4]; rfl
  have k5 : RegsPreserved [.x10, .x28] t4 (uC.res.toState t4) := SymState.regsPreserved (by decide) t4 _
  have i5 := i4.next hsp k5 (by decide) (store_frame m5 (by decide)) (by simp)
  have hm : ∀ x, (uC.res.toState t4).getMem x = if x = BitVec.ofNat 64 0x1098 then BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) else
      if x = BitVec.ofNat 64 0x1090 then BitVec.ofNat 64 (byt sig 2562 8) else s.getMem x := fun x => by
    rw [m5, m4, m3, m2, m1]
  have hf : MemEqOutside [(0x1090, 0x10a0)] s (uC.res.toState t4) := fun x hx => by
    have := hx _ List.mem_cons_self
    rw [hm, if_neg (by rintro rfl; revert this; decide), if_neg (by rintro rfl; revert this; decide)]
  refine ⟨_, ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by decide), rfl, i5, h.slots.keep le_rfl hf (by simp), h.hd.keep hf (by simp), fun c hc => ?_, ?_, ?_⟩
  · rw [hm, hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
    exact h.cars c hc
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Test and epilogue -/

shrincs_block zA := symRun {} (ucut 36 2) (PU 36) 29
shrincs_block zD := symRun {} (ucut 106 1) (PU 106) 29

/-- The test reads limb 0, which is 0 exactly when the number is below the product of the radices. -/
theorem test_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState) (h : TriI s0 sp sig (smallN sig) 56 s) :
    ∃ t, Go 2 s t ∧ t.pc = (if smallN sig < smallRad.prod then PU 38 else 0x10f0#64) ∧ MidI s0 sp sig (smallN sig) t := by
  have g := go_sym zA 2 (by decide) (by decide) s h.pc (by
    simp only [Result.obligs, zA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, and_true]; decide)
  have k1 : RegsPreserved [.x6] s (zA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hl : s.getMem 0x1800#64 = BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) := by simpa using h.limbs.2 0 (by decide)
  refine ⟨_, g, ?_, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), (k1 _ (by decide)).trans h.s3, h.digs⟩
  simp only [Result.toState_pc, zA.res, E.eval, BinOp.eval, CmpOp.eval, h.s3,
    show (0x1a00#64 : Word) + 18446744073709551104#64 = 0x1800#64 from rfl, hl]
  have hz : (BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) = 0#64) ↔ smallN sig < smallRad.prod := by
    rw [← reject_iff (smallN_lt sig)]
    exact onat_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  by_cases hc : smallN sig < smallRad.prod
  · rw [if_pos hc, hz.2 hc]; rfl
  · rw [if_neg hc, if_pos (by simpa [bne_iff_ne] using fun e => hc (hz.1 e))]

/-- Epilogue. -/
theorem ret_run {s : MachineState} (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) {sig : Sig} (t : MachineState)
    (h : Fr s (s.getReg .x2).toNat sig t) (hpc : t.pc = PU 106) :
    ∃ u, Go 1 t u ∧ u.getReg .x10 = t.getReg .x10 ∧ (∀ a, u.getMem a = t.getMem a) ∧
      (u.pc = 0x1004#64 ∧ RegsPreserved allClob s u ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] s u) := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xfffa70 := by unfold RO_R0 at hhi; omega
  have g := go_sym zD 1 (by decide) (by decide) t hpc (by simp [Result.obligs, zD.res, Oblig.all])
  refine ⟨_, g, rfl, fun a => rfl, ?_, fun r hr => ?_, fun a ha => ?_⟩
  · rfl
  · have e2 : (zD.res.toState t).getReg .x2 = s.getReg .x2 := by
      simp only [Result.toState_getReg, zD.res, RegFile.get, E.eval, h.spv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases r <;> first | exact absurd (by decide) hr | exact e2 | exact h.gp.trans hgp.symm | exact h.tp.trans htp.symm | rfl
  · refine h.mem a fun r hr => ?_
    simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have h1 := ha (0x1060, 0x10e0) (by simp); dsimp only at h1 ⊢; omega
    · have h1 := ha (0x1060, 0x10e0) (by simp); dsimp only at h1 ⊢; omega
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact ha (stk s 80) (by simp)

end ShrincsGolfCandidate.S2769.Machine.UnpackU
