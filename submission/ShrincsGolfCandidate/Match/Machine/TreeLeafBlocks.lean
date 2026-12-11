import ShrincsGolfCandidate.Match.Machine.TreeLeafBase

/-! # Lane T1: straight-line blocks of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- [yG] `lfA` relative to the body piece `leafC0`. -/
def lfA2 : List (BitVec 32) := (leafC0.drop 17).take 6
def lfB2 : List (BitVec 32) := (leafC1.drop 0).take 7
def lfC2 : List (BitVec 32) := (leafC1.drop 7).take 5
def lfD2 : List (BitVec 32) := leafS2
def lfH2 : List (BitVec 32) := (leafC4.drop 0).take 8
shrincs_block lfA2Sym := symRun {} lfA2 0x1000#64 30
shrincs_block lfB2Sym := symRun {} lfB2 0x1000#64 30
shrincs_block lfC2Sym := symRun { noAlias := true } lfC2 0x1000#64 30
shrincs_block lfD2Sym := symRun { noAlias := true } lfD2 0x1000#64 30
shrincs_block lfH2Sym := symRun {} lfH2 0x1000#64 30

/-- Registers that `ht_leaf` keeps during its loop. `F` is its stack frame. -/
structure LeafRegs (t : MachineState) (F l tree lf sv : Nat) (cb : Word) (c : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r19 : t.getReg .x19 = BitVec.ofNat 64 sv
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r23 : t.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)
  r27 : t.getReg .x27 = BitVec.ofNat 64 c

theorem LeafRegs.keep {s t : MachineState} {F l tree lf sv : Nat} {cb : Word} {c : Nat} (h : LeafRegs s F l tree lf sv cb c)
    (hr : RegsPreserved (.x25 :: .x26 :: callerClob) s t) : LeafRegs t F l tree lf sv cb c :=
  ⟨(hr _ (by decide)).trans h.r2, (hr _ (by decide)).trans h.r3, (hr _ (by decide)).trans h.r8, (hr _ (by decide)).trans h.r9, (hr _ (by decide)).trans h.r18,
    (hr _ (by decide)).trans h.r19, (hr _ (by decide)).trans h.r20, (hr _ (by decide)).trans h.r21, (hr _ (by decide)).trans h.r22,
    (hr _ (by decide)).trans h.r23, (hr _ (by decide)).trans h.r27⟩

theorem LeafRegs.keepC {s t : MachineState} {F l tree lf sv : Nat} {cb : Word} {c : Nat} (h : LeafRegs s F l tree lf sv cb c)
    (hr : RegsPreserved callerClob s t) : LeafRegs t F l tree lf sv cb c :=
  h.keep (hr.mono (by decide))

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word} {c : Nat}
include hT

/-- Argument of `poly_at`. -/
theorem lfA_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x70#64) (h : LeafRegs s F l tree lf sv cb c) (hlf : lf < 4096) (hc : c < 22) :
    ∃ t, Steps image s 6 9 t ∧ t.pc = T.ht_leaf + 0x88#64 ∧ RegsPreserved callerClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 4) + c + 1) ∧ t.getReg .x11 = cb := by
  refine ⟨_, symRun_reloc lfA2Sym rfl (piece (off' := 0x70#64) hT.ht_leaf_s0 17 6 (by decide) rfl) s hpc (by simp [Result.obligs, lfA2Sym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfA2Sym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r22⟩
  simp only [SymState.toState_getReg, lfA2Sym.res, RegFile.get, E.eval, BinOp.eval, h.r18, h.r27]
  have e : (BitVec.ofNat 64 lf &&& 3#64 : Word) = BitVec.ofNat 64 (lf % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change lf % 2 ^ 64 &&& (2 ^ 2 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]
  omega

/-- Chain address, default full-chain args, and the branch on `sv`. -/
theorem lfB_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x8c#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < 22)
    (hsv : sv < 2 ^ 64) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = T.ht_leaf + (if sv = 0 then 0xec#64 else 0xa8#64) ∧ RegsPreserved [.x13, .x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = 0#64 ∧
      t.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x17 = 0#64 := by
  refine ⟨_, symRun_reloc lfB2Sym rfl (piece (off' := 0x8c#64) hT.ht_leaf_s1 0 7 (by decide) rfl) s hpc (by simp [Result.obligs, lfB2Sym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r9, rfl, h.r21, rfl⟩
  · simp only [SymState.toState_pc, lfB2Sym.res, E.eval, CmpOp.eval, h.r19]
    by_cases h0 : sv = 0
    · subst h0; exact bv_reloc_off _ _ _ _ rfl
    · have : (BitVec.ofNat 64 sv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; simp at this; omega
      simp only [this, h0, if_false, Bool.false_eq_true]
      exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, lfB2Sym.res, RegFile.get, E.eval, BinOp.eval, h.r23, h.r27]
    rw [BitVec.or_comm]; exact packHdr0_fHt l lf c (by omega) hlf (by omega)

/-- Arguments of the first part of an opened chain (no stack spills: keeps `d` in `x25` and `htW l - 1 - d` in `x26`). -/
theorem lfC_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xa8#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (d : Nat) (hd : d ≤ htW l - 1) (hw : htW l ≤ 55)
    (hdig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_leaf + 0xbc#64 ∧ RegsPreserved [.x5, .x6, .x16, .x25, .x26] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x16 = BitVec.ofNat 64 (htW l - 1 - d) ∧
      t.getReg .x25 = BitVec.ofNat 64 d ∧ t.getReg .x26 = BitVec.ofNat 64 (htW l - 1 - d) := by
  have e1 : (0x1000#64 + BitVec.ofNat 64 c <<< 3 + 608#64 : Word) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [shl_ofNat, Nat.mul_comm c, BitVec.add_comm 0x1000#64, BitVec.add_assoc, show (0x1000#64 : Word) + 608#64 = ADDR_WOTS_DIGS from rfl, BitVec.add_comm]; rfl
  have e2 : (BitVec.ofNat 64 (htW l - 1) - BitVec.ofNat 64 d : Word) = BitVec.ofNat 64 (htW l - 1 - d) := (bv_ofNat_sub hd (by omega))
  have hs : (3#64 : Word).toNat % 64 = 3 := rfl
  refine ⟨_, symRun_reloc lfC2Sym rfl (piece (off' := 0xa8#64) hT.ht_leaf_s1 7 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfC2Sym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfC2Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r3, h.r27, hs, e1]
    oblw
  · simp only [SymState.toState_getReg, lfC2Sym.res, RegFile.get, E.eval, BinOp.eval, h.r3, h.r21, h.r27, hs, e1, hdig, e2]
  · simp only [SymState.toState_getReg, lfC2Sym.res, RegFile.get, E.eval, BinOp.eval, h.r3, h.r27, hs, e1, hdig]
  · simp only [SymState.toState_getReg, lfC2Sym.res, RegFile.get, E.eval, BinOp.eval, h.r3, h.r21, h.r27, hs, e1, hdig, e2]

/-- Save the opened value, then set the arguments of the rest of the chain from `x23, x25, x26`. -/
theorem lfD_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xc0#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < 22)
    (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000) :
    ∃ t, Steps image s 11 11 t ∧ t.pc = T.ht_leaf + 0xec#64 ∧ RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(sv + 32 * c, sv + 32 * c + 32)] s t ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧
      t.getReg .x15 = s.getReg .x26 ∧ t.getReg .x16 = s.getReg .x25 ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 8#64) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 16#64) = s.getReg .x12 := by
  have e1 : (BitVec.ofNat 64 sv + BitVec.ofNat 64 c <<< 5 : Word) = BitVec.ofNat 64 (sv + 32 * c) := by
    rw [shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm c]; rfl
  have hs : (5#64 : Word).toNat % 64 = 5 := rfl
  have st1 := symRun_reloc lfD2Sym rfl hT.ht_leaf_s2 s hpc (by
    simp only [Result.obligs, lfD2Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r27, h.r19, hs, e1]
    oblw)
  refine ⟨_, st1, bv_reloc_off _ _ _ _ (by simp [lfD2Sym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ?_, h.r9, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfD2Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r19, h.r27, hs, e1] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfD2Sym.res, RegFile.get, E.eval, BinOp.eval, h.r23, h.r27]
    rw [BitVec.or_comm]; exact packHdr0_fHt l lf c (by omega) hlf (by omega)
  all_goals
    simp only [SymState.toState_getMem, lfD2Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r19, h.r27, hs, e1, BitVec.ofNat_add, BitVec.add_zero]
    memw

/-- Store the end of a chain, next round. -/
theorem lfH_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xf0#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < htL l) (hL : htL l ≤ 22) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = T.ht_leaf + (if c + 1 < htL l then 0x70#64 else 0x110#64) ∧ RegsPreserved [.x5, .x6, .x24, .x27] s t ∧
      MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] s t ∧ t.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
      t.getReg .x24 = s.getReg .x24 ||| (s.getReg .x12 <<< c) ∧
      t.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = s.getReg .x11 := by
  have e1 : (0x1000#64 + BitVec.ofNat 64 c <<< 4 + 1552#64 : Word) = BitVec.ofNat 64 (0x1610 + 16 * c) := by
    rw [shl_ofNat, Nat.mul_comm c, BitVec.add_comm 0x1000#64, BitVec.add_assoc, show (0x1000#64 : Word) + 1552#64 = 0x1610#64 from rfl, BitVec.add_comm, ← BitVec.ofNat_add]; rfl
  have e2 : (0x1000#64 + BitVec.ofNat 64 c <<< 4 + 1560#64 : Word) = BitVec.ofNat 64 (0x1618 + 16 * c) := by
    rw [shl_ofNat, Nat.mul_comm c, BitVec.add_comm 0x1000#64, BitVec.add_assoc, show (0x1000#64 : Word) + 1560#64 = 0x1618#64 from rfl, BitVec.add_comm, ← BitVec.ofNat_add]; rfl
  have e3 : (BitVec.ofNat 64 c).toNat % 64 = c := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 c + 1#64 : Word) = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add _ _).symm
  have hs : (4#64 : Word).toNat % 64 = 4 := rfl
  refine ⟨_, symRun_reloc lfH2Sym rfl (piece (off' := 0xf0#64) hT.ht_leaf_s4 0 8 (by decide) rfl) s hpc ?_,
    ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfH2Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r3, h.r27, hs, e1, e2]
    oblw
  · simp only [SymState.toState_pc, lfH2Sym.res, E.eval, CmpOp.eval, BinOp.eval, h.r27, h.r20, e4]
    have : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
      rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]
    by_cases h0 : c + 1 < htL l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfH2Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r3, h.r27, hs, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r27).trans e4
  · simp only [SymState.toState_getReg, lfH2Sym.res, RegFile.get, E.eval, BinOp.eval, h.r27, e3]
  all_goals
    simp only [SymState.toState_getMem, lfH2Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r3, h.r27, hs, e1, e2]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
