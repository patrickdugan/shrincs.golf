import ShrincsGolfCandidate.Match.Machine.VmSpec
import ShrincsGolfCandidate.S2795.Machine.Base

/-!
# RV64IM Bytecode VM Execution Simulation (`VmExec.lean`)

Proves that `emuKeygenImage`'s interpreter loop (`PC_VM_FETCH .. end`) simulates every
ordinary instruction, `HASH` ecall, and `HALT` ecall of `keygenImage` whenever the guest
memory access is disjoint from the VM's private 64 KiB RAM window `[0xe00000, 0xe10000)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-! ### VM memory layout -/

abbrev VM_UOPS : Word := 0xe00000#64
abbrev VM_REGS : Word := 0xe08000#64
abbrev VM_JTAB : Word := 0xe08100#64

theorem safeWord_alignToDword {a : Word} (h : SafeWord a) : SafeWord (alignToDword a) := by
  have hal := alignToDword_toNat a
  unfold SafeWord VM_LO VM_HI at h ⊢
  omega

theorem safeWord_of_alignToDword {a : Word} (h : SafeWord (alignToDword a)) : SafeWord a := by
  have hal := alignToDword_toNat a
  unfold SafeWord VM_LO VM_HI at h ⊢
  omega

theorem alignToDword_idemp (a : Word) : alignToDword (alignToDword a) = alignToDword a := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, alignToDword_toNat]
  omega

theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

theorem setMem_getMem_self (s : MachineState) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.setMem, MachineState.getMem]

theorem getReg_x0_eq_zero (s : MachineState) : s.getReg .x0 = 0#64 := rfl

/-! ### Simulation invariant `HostMatches` -/

structure HostMatches (uops : List (BitVec 64)) (jtab : List Byte)
    (h g : MachineState) : Prop where
  pc    : h.pc = PC_VM_FETCH
  s0    : h.getReg .x8  = 0xdfe000#64
  s1    : h.getReg .x9  = VM_REGS
  s2    : h.getReg .x18 = g.pc
  s3    : h.getReg .x19 = VM_JTAB
  s4    : h.getReg .x20 = PC_HANDLERS_BASE
  uopsH : ∀ idx (hi : idx < uops.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = uops[idx]'hi
  jtabH : ∀ k, k < 32 → h.getByte (VM_JTAB + BitVec.ofNat 64 k) = jtab.getD k 0#8
  regsH : ∀ r : Reg, h.getMem (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g.getReg r
  memH  : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a

theorem HostMatches.getByte_eq {uops jtab h g} (hm : HostMatches uops jtab h g)
    {a : Word} (hs : SafeWord a) : h.getByte a = g.getByte a := by
  simp only [MachineState.getByte]
  rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]

theorem HostMatches.read_eq {uops jtab h g} (hm : HostMatches uops jtab h g)
    {a : Word} (hs : SafeWord a) (k : LoadKind) : k.read h a = k.read g a := by
  cases k <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword,
    MachineState.getByte]
  · exact hm.memH a hs
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]

theorem HostMatches.readBuffer_eq {uops jtab h g} (hm : HostMatches uops jtab h g)
    {addr n : Nat} (hbound : addr + n ≤ VM_LO ∨ (VM_HI ≤ addr ∧ addr + n < 2 ^ 64)) :
    readBuffer h addr n = readBuffer g addr n := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  have hs : SafeWord (BitVec.ofNat 64 (addr + i)) := by
    unfold SafeWord
    have hlt : addr + i < 2 ^ 64 := by
      rcases hbound with h1 | ⟨_, h2⟩ <;> (simp only [VM_LO, VM_HI] at *; omega)
    rw [bv_ofNat_toNat_of_lt hlt]
    rcases hbound with h1 | ⟨h1, _⟩ <;> (simp only [VM_LO, VM_HI] at *; omega)
  rw [hm.getByte_eq hs]

/-! ### Code slice & `shrincs_block` witnesses for `CODE_vm_exec` -/

abbrev PV (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

theorem codeAt_vmKg : CodeAt emuKeygenImage 0x1000#64 vmKgCode :=
  ⟨by decide, by decide, by decide, List.prefix_rfl⟩

theorem vmBlk {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((vmKgCode.drop k).take len) (PV k) fuel = some r)
    (h : k + len ≤ vmKgCode.length)
    (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s) :
    Steps emuKeygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_vmKg k len h) s hpc ho

theorem vm_fetch_word (k : Nat) (w : BitVec 32) (hw : vmKgCode[k]? = some w)
    (s : MachineState) (hpc : s.pc = PV k) :
    fetch emuKeygenImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_vmKg k w hw s hpc

theorem Steps.of_micro {image : Image} {s t : MachineState} {i : Instruction} {m : Micro}
    (hf : fetch image s = some i) (hc : classify i = some m) (hm : m.exec s = some t) :
    Steps image s 1 (instructionCycles i) t :=
  Steps.step hf ((classify_sound hc s).trans hm) (Steps.refl _)

-- Symbolic blocks for fetch, rs2 load, dispatch, writeback, branch-taken, JAL, JALR, ECALL
shrincs_block b_fetch_head := symRun {} ((vmKgCode.drop 137).take 12) (PV 137) 20
shrincs_block b_fetch_rs2  := symRun {} ((vmKgCode.drop 149).take 2)  (PV 149) 10
shrincs_block b_disp_pre   := symRun {} ((vmKgCode.drop 151).take 3)  (PV 151) 10
shrincs_block b_disp_post  := symRun {} ((vmKgCode.drop 155).take 3)  (PV 155) 10
shrincs_block b_wb_chk     := symRun {} ((vmKgCode.drop 158).take 1)  (PV 158) 10
shrincs_block b_wb_st      := symRun {} ((vmKgCode.drop 159).take 3)  (PV 159) 10
shrincs_block b_br_taken   := symRun {} ((vmKgCode.drop 162).take 2)  (PV 162) 10
theorem setReg_x10_setPC_getReg_eq (s : MachineState) (v p : Word) :
    ((s.setReg .x10 v).setPC p).getReg .x10 = v := by
  simp [MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem setReg_x10_setPC_getReg_ne (s : MachineState) (v p : Word) {r : Reg} (hr : r ≠ .x10) :
    ((s.setReg .x10 v).setPC p).getReg r = s.getReg r := by
  cases r <;> first | exact absurd rfl hr | rfl

theorem setReg_setPC_getMem (s : MachineState) (r : Reg) (v p a : Word) :
    ((s.setReg r v).setPC p).getMem a = s.getMem a := by
  cases r <;> rfl

shrincs_block b_h_jal      := symRun {} ((vmKgCode.drop 219).take 3)  (PV 219) 10
shrincs_block b_h_jalr     := symRun {} ((vmKgCode.drop 222).take 5)  (PV 222) 10
shrincs_block b_h_ecall_ld := symRun {} ((vmKgCode.drop 227).take 4)  (PV 227) 10
shrincs_block b_h_ecall_j  := symRun {} ((vmKgCode.drop 232).take 1)  (PV 232) 10

/-! ### BitVec & micro-op extraction lemmas -/

theorem extractByte_eq_extractLsb (u : BitVec 64) (bo : Nat) :
    extractByte u bo = u.extractLsb' (8 * bo) 8 := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

theorem extractWord32_eq_extractLsb (u : BitVec 64) (wo : Nat) :
    extractWord32 u wo = u.extractLsb' (32 * wo) 32 := by
  unfold extractWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

theorem uop_ptr_eq (gpc : Word) (hge : 0x1000 ≤ gpc.toNat) (hal : gpc.toNat % 4 = 0)
    (_hlt : (gpc.toNat - 0x1000) / 4 < keygenCode.length) :
    0xdfe000#64 + (gpc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * ((gpc.toNat - 0x1000) / 4)) := by
  have hlen : keygenCode.length = 941 := by decide
  have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
  omega

theorem uop_ptr_valid (idx : Nat) (hi : idx < keygenCode.length) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have hlen : keygenCode.length = 941 := by decide
  have hto : (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xe00000 + 8 * idx := by
    simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · exact accessValid_of_nat _ 1 (by simp only [MEMORY_BYTES]; omega) (by omega)
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 4
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto]; omega

theorem reg_ptr_valid (r : Reg) :
    accessValid (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) 8 = true := by
  have hr : r.toNat < 32 := by cases r <;> decide
  apply accessValid_of_nat _ 8
  · simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega
  · simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem jtab_ptr_valid (k : Nat) (hk : k < 32) :
    accessValid (VM_JTAB + BitVec.ofNat 64 k) 1 = true := by
  apply accessValid_of_nat _ 1
  · simp only [VM_JTAB, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega
  · omega

theorem reg_ptr_align (r : Reg) :
    alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) =
      VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  have hr : r.toNat < 32 := by cases r <;> decide
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_align (idx : Nat) (_hi : idx < keygenCode.length) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  have hlen : keygenCode.length = 941 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem jtab_align_ne_reg (k : Nat) (hk : k < 32) (r : Reg) :
    alignToDword (VM_JTAB + BitVec.ofNat 64 k) ≠
      alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) := by
  have hr : r.toNat < 32 := by cases r <;> decide
  rw [reg_ptr_align]
  intro heq
  have hto := congrArg BitVec.toNat heq
  rw [alignToDword_toNat] at hto
  simp only [VM_JTAB, VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
  omega

theorem uop_align_ne_reg (idx : Nat) (hi : idx < keygenCode.length) (r : Reg) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) ≠
      alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) := by
  have hlen : keygenCode.length = 941 := by decide
  have hr : r.toNat < 32 := by cases r <;> decide
  rw [uop_ptr_align idx hi, reg_ptr_align]
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [VM_UOPS, VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
  omega

theorem reg_align_ne_safe (a : Word) (ha : SafeWord a) (r : Reg) :
    alignToDword a ≠ alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) := by
  have hr : r.toNat < 32 := by cases r <;> decide
  have hsa := safeWord_alignToDword ha
  rw [reg_ptr_align]
  intro heq
  have hto := congrArg BitVec.toNat heq
  have h2 : (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)).toNat = 0xe08000 + 8 * r.toNat := by
    simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold SafeWord VM_LO VM_HI at hsa
  omega

theorem safe_align_ne_uop (a : Word) (ha : SafeWord a) (idx : Nat) (hi : idx < keygenCode.length) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) ≠ alignToDword a := by
  have hlen : keygenCode.length = 941 := by decide
  have hsa := safeWord_alignToDword ha
  rw [uop_ptr_align idx hi]
  intro heq
  have hto := congrArg BitVec.toNat heq
  have h1 : (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xe00000 + 8 * idx := by
    simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold SafeWord VM_LO VM_HI at hsa
  omega

theorem safe_align_ne_jtab (a : Word) (ha : SafeWord a) (k : Nat) (hk : k < 32) :
    alignToDword (VM_JTAB + BitVec.ofNat 64 k) ≠ alignToDword a := by
  have hsa := safeWord_alignToDword ha
  intro heq
  have hto := congrArg BitVec.toNat heq
  rw [alignToDword_toNat] at hto
  simp only [VM_JTAB, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
  unfold SafeWord VM_LO VM_HI at hsa
  omega

theorem reg_align_ne_reg {r r' : Reg} (hne : r' ≠ r) :
    alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r'.toNat)) ≠
      alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) := by
  have hr : r.toNat < 32 := by cases r <;> decide
  have hr' : r'.toNat < 32 := by cases r' <;> decide
  rw [reg_ptr_align, reg_ptr_align]
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
  exact hne (Reg.toNat_inj (by omega))

private theorem byte_and_128_ne_zero :
    ∀ n < 256, ((BitVec.ofNat 64 n &&& 128#64) != 0#64) = decide (128 ≤ n) := by
  decide

private theorem byte_and_127_eq :
    ∀ n < 256, BitVec.ofNat 64 n &&& 127#64 = BitVec.ofNat 64 (n % 128) := by
  decide

/-! ### Fetch + Dispatch lemma -/

theorem zext_extractByte_eq (u : BitVec 64) (bo : Nat) :
    (extractByte u bo).zeroExtend 64 = BitVec.ofNat 64 (u.extractLsb' (8 * bo) 8).toNat := by
  rw [extractByte_eq_extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

/-- Running `vm_fetch` + optional `f_rs2` + `vm_disp` arrives at the handler for `uopBase u`
with `a0 = g.getReg rs1`, `a1 = if useImm then imm else g.getReg rs2`, `t3 = 8 * rd.toNat`,
`t6 = imm`, `s2 = g.pc + 4`, and memory completely untouched. -/
theorem step_fetch_disp {h g : MachineState} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : HostMatches kgUops64 vmKgJtab h g)
    (hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < keygenCode.length)
    (hrd : uopRd8 (kgUops64[idx]'(by rw [kgUops_len]; exact hidx)) = 8 * rd.toNat)
    (hrs1 : uopRs1_8 (kgUops64[idx]'(by rw [kgUops_len]; exact hidx)) = 8 * rs1.toNat)
    (hrs2 : uopRs2_8 (kgUops64[idx]'(by rw [kgUops_len]; exact hidx)) = 8 * rs2.toNat)
    (hbase : uopBase (kgUops64[idx]'(by rw [kgUops_len]; exact hidx)) < 32) :
    let u := kgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    let joff := (vmKgJtab.getD (uopBase u) 0#8).toNat
    ∃ h' k, k ≤ 21 ∧ Steps emuKeygenImage h k k h' ∧
      h'.pc = (PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * joff)) &&& ~~~1#64 ∧
      h'.getReg .x8  = 0xdfe000#64 ∧
      h'.getReg .x9  = VM_REGS ∧
      h'.getReg .x18 = g.pc + 4#64 ∧
      h'.getReg .x19 = VM_JTAB ∧
      h'.getReg .x20 = PC_HANDLERS_BASE ∧
      h'.getReg .x10 = g.getReg rs1 ∧
      h'.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      h'.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) ∧
      h'.getReg .x31 = uopImm u ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  intro u joff
  have hiU : idx < kgUops64.length := by rw [kgUops_len]; exact hidx
  have huop_ptr : 0xdfe000#64 + (g.pc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
    rw [← hgpc.2.2]; exact uop_ptr_eq g.pc hgpc.1 hgpc.2.1 (by omega)
  have huop_mem : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u := hm.uopsH idx hiU
  have hv_uop := uop_ptr_valid idx hidx
  have hv_rs1 := reg_ptr_valid rs1
  have hv_rs2 := reg_ptr_valid rs2
  have h_b0 : (extractByte u 0).zeroExtend 64 = BitVec.ofNat 64 (uopOp u) :=
    zext_extractByte_eq u 0
  have h_b1 : (extractByte u 1).zeroExtend 64 = BitVec.ofNat 64 (8 * rd.toNat) := by
    rw [zext_extractByte_eq u 1]; exact congrArg (BitVec.ofNat 64) hrd
  have h_b2 : (extractByte u 2).zeroExtend 64 = BitVec.ofNat 64 (8 * rs1.toNat) := by
    rw [zext_extractByte_eq u 2]; exact congrArg (BitVec.ofNat 64) hrs1
  have h_b3 : (extractByte u 3).zeroExtend 64 = BitVec.ofNat 64 (8 * rs2.toNat) := by
    rw [zext_extractByte_eq u 3]; exact congrArg (BitVec.ofNat 64) hrs2
  have h_w1 : (extractWord32 u 1).signExtend 64 = uopImm u := by
    rw [extractWord32_eq_extractLsb u 1]; rfl
  -- Step 1: `b_fetch_head` (12 steps)
  have hobl1 : b_fetch_head.res.obligs h := by
    simp only [Result.obligs, b_fetch_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, hm.s0, hm.s1, hm.s2, huop_ptr, huop_mem,
      h_b2, BitVec.add_zero]
    exact ⟨hv_rs1, hv_uop.2.2.2.2.1, hv_uop.2.2.2.1, hv_uop.2.2.1, hv_uop.2.1, hv_uop.2.2.2.2.2, hv_uop.1⟩
  have st1 := vmBlk b_fetch_head (by decide) h hm.pc hobl1
  set h1 := b_fetch_head.res.toState h
  have h1_s0 : h1.getReg .x8 = 0xdfe000#64 := hm.s0
  have h1_s1 : h1.getReg .x9 = VM_REGS := hm.s1
  have h1_s2 : h1.getReg .x18 = g.pc := hm.s2
  have h1_s3 : h1.getReg .x19 = VM_JTAB := hm.s3
  have h1_s4 : h1.getReg .x20 = PC_HANDLERS_BASE := hm.s4
  have h1_t1 : h1.getReg .x6 = BitVec.ofNat 64 (uopOp u) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 0).zeroExtend 64 = _
    rw [hm.s0, hm.s2, huop_ptr, huop_mem, h_b0]
  have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).zeroExtend 64 = _
    rw [hm.s0, hm.s2, huop_ptr, huop_mem, h_b1]
  have h1_t5 : h1.getReg .x30 = BitVec.ofNat 64 (8 * rs2.toNat) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 3).zeroExtend 64 = _
    rw [hm.s0, hm.s2, huop_ptr, huop_mem, h_b3]
  have h1_t6 : h1.getReg .x31 = uopImm u := by
    change (extractWord32 (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).signExtend 64 = _
    rw [hm.s0, hm.s2, huop_ptr, huop_mem, h_w1]
  have h1_a0 : h1.getReg .x10 = g.getReg rs1 := by
    change h.getMem (h.getReg .x9 + (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 2).zeroExtend 64) = _
    rw [hm.s0, hm.s1, hm.s2, huop_ptr, huop_mem, h_b2, hm.regsH rs1]
  have h1_a1 : h1.getReg .x11 = uopImm u := by
    change (extractWord32 (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).signExtend 64 = _
    rw [hm.s0, hm.s2, huop_ptr, huop_mem, h_w1]
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  -- Step 2: branch on `uopUseImm u` to reach `PV 151` (`vm_disp`)
  have h1_cond : ((BitVec.ofNat 64 (uopOp u) &&& 128#64) != 0#64) = uopUseImm u :=
    byte_and_128_ne_zero (uopOp u) (u.extractLsb' 0 8).isLt
  have h1_pc_eq : h1.pc = if uopUseImm u then PV 151 else PV 149 := by
    change (if ((extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 0).zeroExtend 64 &&& 128#64) != 0#64 then _ else _) = _
    rw [hm.s0, hm.s2, huop_ptr, huop_mem, h_b0, h1_cond]
    simp only [E.eval]
    cases uopUseImm u <;> decide
  have hreach_disp : ∃ h2 k2, k2 ≤ 14 ∧ Steps emuKeygenImage h k2 k2 h2 ∧
      h2.pc = PV 151 ∧
      h2.getReg .x8  = 0xdfe000#64 ∧
      h2.getReg .x9  = VM_REGS ∧
      h2.getReg .x18 = g.pc ∧
      h2.getReg .x19 = VM_JTAB ∧
      h2.getReg .x20 = PC_HANDLERS_BASE ∧
      h2.getReg .x6  = BitVec.ofNat 64 (uopOp u) ∧
      h2.getReg .x10 = g.getReg rs1 ∧
      h2.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      h2.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) ∧
      h2.getReg .x31 = uopImm u ∧
      (∀ a, h2.getMem a = h.getMem a) := by
    cases himm : uopUseImm u
    · rw [himm] at h1_pc_eq
      have hobl2 : b_fetch_rs2.res.obligs h1 := by
        simp only [Result.obligs, b_fetch_rs2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, h1_s1, h1_t5, BitVec.add_zero]
        exact hv_rs2
      have st2 := vmBlk b_fetch_rs2 (by decide) h1 h1_pc_eq hobl2
      refine ⟨b_fetch_rs2.res.toState h1, 14, le_rfl, st1.trans st2, rfl,
        h1_s0, h1_s1, h1_s2, h1_s3, h1_s4, h1_t1, h1_a0, ?_, h1_t3, h1_t6, fun _ => rfl⟩
      change h1.getMem (h1.getReg .x9 + h1.getReg .x30) = g.getReg rs2
      rw [h1_s1, h1_t5, h1_mem, hm.regsH rs2]
    · rw [himm] at h1_pc_eq
      exact ⟨h1, 12, by decide, st1, h1_pc_eq,
        h1_s0, h1_s1, h1_s2, h1_s3, h1_s4, h1_t1, h1_a0, h1_a1, h1_t3, h1_t6, h1_mem⟩
  obtain ⟨h2, k2, hk2, st12, h2_pc, h2_s0, h2_s1, h2_s2, h2_s3, h2_s4,
          h2_t1, h2_a0, h2_a1, h2_t3, h2_t6, h2_mem⟩ := hreach_disp
  -- Step 3: `b_disp_pre` (3 steps) + `lbu t0, 0(t0)` (1 step) + `b_disp_post` (3 steps)
  have st3 := vmBlk b_disp_pre (by decide) h2 h2_pc trivial
  set h3 := b_disp_pre.res.toState h2
  have hbase_eq : BitVec.ofNat 64 (uopOp u) &&& 127#64 = BitVec.ofNat 64 (uopBase u) :=
    byte_and_127_eq (uopOp u) (u.extractLsb' 0 8).isLt
  have h3_t0 : h3.getReg .x5 = VM_JTAB + BitVec.ofNat 64 (uopBase u) := by
    change h2.getReg .x19 + (h2.getReg .x6 &&& 127#64) = _
    rw [h2_s3, h2_t1, hbase_eq]
  have hf_lbu : fetch emuKeygenImage h3 = some (.base (.LBU .x5 .x5 0#12)) := by
    rw [vm_fetch_word 154 0x0002c283#32 (by decide) h3 rfl]; rfl
  have hv_lbu : accessValid (h3.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [h3_t0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact jtab_ptr_valid (uopBase u) hbase
  have st4 := Steps.of_lbu hf_lbu hv_lbu
  set h4 := (h3.setReg .x5 ((h3.getByte (h3.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (h3.pc + 4#64)
  have h4_pc : h4.pc = PV 155 := by
    change h3.pc + 4#64 = PV 155
    change PV 154 + 4#64 = PV 155
    decide
  have h4_t0 : h4.getReg .x5 = BitVec.ofNat 64 joff := by
    have hget : h4.getReg .x5 = (h3.getByte (h3.getReg .x5 + signExtend12 0#12)).zeroExtend 64 := by
      simp [h4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
    rw [hget, h3_t0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hbyte : h3.getByte (VM_JTAB + BitVec.ofNat 64 (uopBase u)) = vmKgJtab.getD (uopBase u) 0#8 := by
      have h3m : ∀ a, h3.getMem a = h.getMem a := fun a => h2_mem a
      simp only [MachineState.getByte, h3m]
      exact hm.jtabH (uopBase u) hbase
    rw [hbyte]
    apply BitVec.eq_of_toNat_eq
    simp [joff, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have st5 := vmBlk b_disp_post (by decide) h4 h4_pc trivial
  set h5 := b_disp_post.res.toState h4
  have h5_pc : h5.pc = (PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * joff)) &&& ~~~1#64 := by
    change (h4.getReg .x20 + (h4.getReg .x5 <<< ((2#64 : Word).toNat % 64))) &&& 0xfffffffffffffffe#64 = _
    have hs4' : h4.getReg .x20 = PC_HANDLERS_BASE := h2_s4
    rw [hs4', h4_t0]
    have hjlt : joff < 256 := (vmKgJtab.getD (uopBase u) 0#8).isLt
    have hsh : (BitVec.ofNat 64 joff <<< ((2#64 : Word).toNat % 64)) = BitVec.ofNat 64 (4 * joff) := by
      have h2 : ((2#64 : Word).toNat % 64) = 2 := by decide
      rw [h2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      omega
    rw [hsh]; rfl
  refine ⟨h5, k2 + 7, by omega,
    Steps.of_eq (((st12.trans st3).trans st4).trans st5)
      (by dsimp only [b_disp_pre.res, b_disp_post.res])
      (by dsimp only [b_disp_pre.res, b_disp_post.res]),
    h5_pc, h2_s0, h2_s1, ?_, h2_s3, h2_s4, h2_a0, h2_a1, h2_t3, h2_t6, fun a => h2_mem a⟩
  change h2.getReg .x18 + 4#64 = g.pc + 4#64
  rw [h2_s2]

/-! ### Writeback (`vm_wb`) and Branch-Taken (`vm_br_taken`) lemmas -/

theorem step_vm_wb {h h0 g : MachineState} {rd : Reg} {val newpc : Word}
    (hm : HostMatches kgUops64 vmKgJtab h0 g)
    (hpc : h.pc = PC_VM_WB)
    (hs0 : h.getReg .x8  = 0xdfe000#64)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = newpc)
    (hs3 : h.getReg .x19 = VM_JTAB)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (ha0 : h.getReg .x10 = val)
    (ht3 : h.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat))
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h' k, k ≤ 4 ∧ Steps emuKeygenImage h k k h' ∧
      HostMatches kgUops64 vmKgJtab h' ((g.setReg rd val).setPC newpc) := by
  have st1 := vmBlk b_wb_chk (by decide) h hpc trivial
  set h1 := b_wb_chk.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := fun a => hmem a
  by_cases hrd0 : rd = .x0
  · subst hrd0
    have h1_pc : h1.pc = PC_VM_FETCH := by
      change (if (h.getReg .x28 == 0#64) = true then _ else _) = _
      rw [ht3]; simp only [E.eval]; decide
    refine ⟨h1, 1, by decide, st1,
      { pc := h1_pc, s0 := hs0, s1 := hs1, s2 := hs2, s3 := hs3, s4 := hs4,
        uopsH := fun i hi => (h1_mem _).trans (hm.uopsH i hi),
        jtabH := fun k hk => by
          simp only [MachineState.getByte, h1_mem]
          exact hm.jtabH k hk,
        regsH := fun r => by
          have : h1.getMem (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g.getReg r :=
            (h1_mem _).trans (hm.regsH r)
          rw [this]; cases r <;> rfl,
        memH := fun a ha => (h1_mem a).trans (hm.memH a ha) }⟩
  · have hrd_nz : (BitVec.ofNat 64 (8 * rd.toNat) == 0#64) = false := by
      cases rd <;> first | exact absurd rfl hrd0 | decide
    have h1_pc : h1.pc = PV 159 := by
      change (if (h.getReg .x28 == 0#64) = true then _ else _) = _
      rw [ht3, hrd_nz]; simp only [E.eval]; decide
    have hobl2 : b_wb_st.res.obligs h1 := by
      simp only [Result.obligs, b_wb_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, BitVec.add_zero]
      change accessValid (h.getReg .x9 + h.getReg .x28) 8 = true
      rw [hs1, ht3]; exact reg_ptr_valid rd
    have st2 := vmBlk b_wb_st (by decide) h1 h1_pc hobl2
    set h2 := b_wb_st.res.toState h1
    have h2_mem : ∀ a, h2.getMem a =
        if a = VM_REGS + BitVec.ofNat 64 (8 * rd.toNat)
        then val else h0.getMem a := by
      intro a
      simp only [h2, Result.toState_getMem, b_wb_st.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero]
      have h1_s1 : h1.getReg .x9 = VM_REGS := hs1
      have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) := ht3
      have h1_a0 : h1.getReg .x10 = val := ha0
      rw [h1_s1, h1_t3, h1_a0, h1_mem a]
    refine ⟨h2, 4, le_rfl, st1.trans st2,
      { pc := rfl, s0 := hs0, s1 := hs1, s2 := hs2, s3 := hs3, s4 := hs4,
        uopsH := fun i hi => by
          have hne : VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_REGS + BitVec.ofNat 64 (8 * rd.toNat) := by
            have h := uop_align_ne_reg i (by rw [← kgUops_len]; exact hi) rd
            rw [uop_ptr_align i (by rw [← kgUops_len]; exact hi), reg_ptr_align rd] at h
            exact h
          rw [h2_mem, if_neg hne]
          exact hm.uopsH i hi,
        jtabH := fun k hk => by
          have hne : alignToDword (VM_JTAB + BitVec.ofNat 64 k) ≠ VM_REGS + BitVec.ofNat 64 (8 * rd.toNat) := by
            have h := jtab_align_ne_reg k hk rd
            rw [reg_ptr_align rd] at h
            exact h
          simp only [MachineState.getByte]
          rw [h2_mem, if_neg hne]
          exact hm.jtabH k hk,
        regsH := fun r => by
          rw [h2_mem]
          by_cases hrr : r = rd
          · subst hrr; rw [if_pos rfl]
            rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0]
          · have hne : VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ VM_REGS + BitVec.ofNat 64 (8 * rd.toNat) := by
              have h := reg_align_ne_reg hrr
              rw [reg_ptr_align r, reg_ptr_align rd] at h
              exact h
            rw [if_neg hne, hm.regsH r, MachineState.getReg_setPC]
            simp [MachineState.setReg, MachineState.getReg, hrr],
        memH := fun a ha => by
          have hne : a ≠ VM_REGS + BitVec.ofNat 64 (8 * rd.toNat) := by
            intro heq
            have := congrArg alignToDword heq
            exact reg_align_ne_safe a ha rd this
          rw [h2_mem, if_neg hne, hm.memH a ha, setReg_setPC_getMem] }⟩

theorem step_vm_br_taken {h h0 g : MachineState} {imm : Word}
    (hm : HostMatches kgUops64 vmKgJtab h0 g)
    (hpc : h.pc = PC_VM_BR_TAKEN)
    (hs0 : h.getReg .x8  = 0xdfe000#64)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs3 : h.getReg .x19 = VM_JTAB)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (ht6 : h.getReg .x31 = imm)
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h', Steps emuKeygenImage h 2 2 h' ∧
      HostMatches kgUops64 vmKgJtab h' (g.setPC (g.pc + (imm + 4#64))) := by
  have st := vmBlk b_br_taken (by decide) h hpc trivial
  set h' := b_br_taken.res.toState h
  have h'_mem : ∀ a, h'.getMem a = h0.getMem a := fun a => hmem a
  refine ⟨h', st,
    { pc := rfl, s0 := hs0, s1 := hs1,
      s2 := by
        change h.getReg .x18 + h.getReg .x31 = g.pc + (imm + 4#64)
        rw [hs2, ht6]; bv_omega,
      s3 := hs3, s4 := hs4,
      uopsH := fun i hi => (h'_mem _).trans (hm.uopsH i hi),
      jtabH := fun k hk => by
        simp only [MachineState.getByte, h'_mem]
        exact hm.jtabH k hk,
      regsH := fun r => (h'_mem _).trans (hm.regsH r),
      memH := fun a ha => (h'_mem a).trans (hm.memH a ha) }⟩

/-! ### Generic handler helpers (ALU, Load, Store, Branch) -/

theorem step_j_at {k : Nat} {w : BitVec 32} {tgt : Word} {off : BitVec 21} {h : MachineState}
    (hw : vmKgCode[k]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (hpc : h.pc = PV k) (htgt : PV k + signExtend21 off = tgt) :
    Steps emuKeygenImage h 1 1 (h.setPC tgt) := by
  have hf : fetch emuKeygenImage h = some (.base (.JAL .x0 off)) := by
    rw [vm_fetch_word k w hw h hpc, hd]
  have hm : (Micro.jal .x0 (signExtend21 off)).exec h = some (h.setPC tgt) := by
    simp [Micro.exec, MachineState.setReg, hpc, htgt]
  exact Steps.of_micro hf rfl hm

def aluHandlerOk (k : Nat) (op : BinOp) (cyc : Nat) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some w, some wj =>
    match decodeInstruction w, decodeInstruction wj with
    | some i, some (.base (.JAL .x0 off)) =>
      match classify i with
      | some (.alu .x10 op' (.reg .x10) (.reg .x11)) =>
        op' == op && instructionCycles i + 1 == cyc &&
          PV (k + 1) + signExtend21 off == PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_alu_op {k cyc : Nat} {op : BinOp} {h : MachineState}
    (hok : aluHandlerOk k op cyc = true) (hpc : h.pc = PV k) :
    Steps emuKeygenImage h 2 cyc
      ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC PC_VM_WB) := by
  unfold aluHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i w wj hw hwj
  split at hok; case h_2 => cases hok
  rename_i i off hd hdj
  split at hok; case h_2 => cases hok
  rename_i op' hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, rfl⟩, htgt⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := by rw [vm_fetch_word k w hw h hpc, hd]
  have st1 := Steps.of_micro hf1 hc (show (Micro.alu .x10 op' (.reg .x10) (.reg .x11)).exec h = _ from rfl)
  set h1 := (h.setReg .x10 (op'.eval (h.getReg .x10) (h.getReg .x11))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1)
    rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at hwj hdj h1_pc htgt
  exact Steps.of_eq (st1.trans st2) rfl rfl

def loadHandlerOk (k : Nat) (lk : LoadKind) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]?, vmKgCode[k + 2]? with
  | some wa, some wl, some wj =>
    wa == 0x01f50533#32 &&
    match decodeInstruction wl, decodeInstruction wj with
    | some il, some (.base (.JAL .x0 off)) =>
      match classify il with
      | some (.load lk' .x10 .x10 0#64) =>
        lk' == lk && instructionCycles il == 1 &&
          PV (k + 2) + signExtend21 off == PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _, _ => false

theorem step_load_op {k : Nat} {lk : LoadKind} {h : MachineState}
    (hok : loadHandlerOk k lk = true) (hpc : h.pc = PV k)
    (hv : accessValid (h.getReg .x10 + h.getReg .x31) lk.width = true) :
    Steps emuKeygenImage h 3 3
      ((h.setReg .x10 (lk.read h (h.getReg .x10 + h.getReg .x31))).setPC PC_VM_WB) := by
  unfold loadHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wa wl wj hwa hwl hwj
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, hok⟩ := hok
  split at hok; case h_2 => cases hok
  rename_i il off hdl hdj
  split at hok; case h_2 => cases hok
  rename_i lk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
  have hf0 : fetch emuKeygenImage h = some (.base (.ADD .x10 .x10 .x31)) := by
    rw [vm_fetch_word k 0x01f50533#32 hwa h hpc]; rfl
  have st0 := Steps.of_micro hf0 rfl
    (show (Micro.alu .x10 .add (.reg .x10) (.reg .x31)).exec h = _ from rfl)
  set h1 := (h.setReg .x10 (h.getReg .x10 + h.getReg .x31)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1_a0 : h1.getReg .x10 = h.getReg .x10 + h.getReg .x31 := by
    rw [show h1.getReg .x10 = (h.setReg .x10 (h.getReg .x10 + h.getReg .x31)).getReg .x10 from rfl]
    exact MachineState.getReg_setReg_eq (by decide)
  have hf1 : fetch emuKeygenImage h1 = some il := by rw [vm_fetch_word (k + 1) wl hwl h1 h1_pc, hdl]
  have hm1 : (Micro.load lk' .x10 .x10 0#64).exec h1 =
      some ((h1.setReg .x10 (lk'.read h1 (h1.getReg .x10 + 0#64))).setPC (h1.pc + 4#64)) := by
    simp only [Micro.exec, h1_a0, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_micro hf1 hcl hm1
  rw [hcyc] at st1
  set h2 := (h1.setReg .x10 (lk'.read h1 (h1.getReg .x10 + 0#64))).setPC (h1.pc + 4#64)
  have h2_pc : h2.pc = PV (k + 2) := by
    change h1.pc + 4#64 = PV (k + 2); rw [h1_pc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at hwj hdj h2_pc htgt
  have hfinal : h2.setPC PC_VM_WB =
      (h.setReg .x10 (lk'.read h (h.getReg .x10 + h.getReg .x31))).setPC PC_VM_WB := by
    have hread : lk'.read h1 (h1.getReg .x10 + 0#64) = lk'.read h (h.getReg .x10 + h.getReg .x31) := by
      rw [h1_a0, BitVec.add_zero]
      cases lk' <;> rfl
    dsimp only [h2]; rw [hread]
    apply MachineState.ext' <;> try rfl
    funext r
    simp only [h1, MachineState.setPC, MachineState.setReg]
    by_cases hr : r = .x10 <;> simp [hr]
  rw [hfinal] at st2
  exact Steps.of_eq ((st0.trans st1).trans st2) rfl rfl

def branchHandlerOk (k : Nat) (op : CmpOp) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some wb, some wj =>
    match decodeInstruction wb, decodeInstruction wj with
    | some ib, some (.base (.JAL .x0 offj)) =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 &&
          PV k + off == PC_VM_BR_TAKEN &&
          PV (k + 1) + signExtend21 offj == PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_branch_op {k : Nat} {op : CmpOp} {h : MachineState}
    (hok : branchHandlerOk k op = true) (hpc : h.pc = PV k) :
    if op.eval (h.getReg .x10) (h.getReg .x11) then
      Steps emuKeygenImage h 1 1 (h.setPC PC_VM_BR_TAKEN)
    else
      Steps emuKeygenImage h 2 2 (h.setPC PC_VM_FETCH) := by
  unfold branchHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wb wj hwb hwj
  split at hok; case h_2 => cases hok
  rename_i ib offj hdb hdj
  split at hok; case h_2 => cases hok
  rename_i op' off hcb
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨rfl, hcycb⟩, htgtb⟩, htgtj⟩ := hok
  have hf1 : fetch emuKeygenImage h = some ib := by rw [vm_fetch_word k wb hwb h hpc, hdb]
  have st1 := Steps.of_micro hf1 hcb
    (show (Micro.branch op' .x10 .x11 off).exec h = _ from rfl)
  rw [hcycb] at st1
  split_ifs with hcond
  · simp only [hcond, ↓reduceIte, hpc, htgtb] at st1
    exact st1
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 1) := by
      change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have st2 := step_j_at hwj hdj h1_pc htgtj
    exact Steps.of_eq (st1.trans st2) rfl rfl

theorem alu_dispatch_ok :
    ∀ b < 12, ∀ op, uopBinOp b = some op →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * (vmKgJtab.getD b 0#8).toNat)) &&& ~~~1#64) = PV (164 + 2 * b) ∧
      ∃ cyc ≤ 5, aluHandlerOk (164 + 2 * b) op cyc = true := by
  intro b hb op hop
  interval_cases b <;> simp only [uopBinOp, Option.some.injEq] at hop <;> subst hop <;>
    refine ⟨by decide, ?_⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩

theorem load_dispatch_ok :
    ∀ b, 13 ≤ b → b < 17 → ∀ lk, uopLoadKind b = some lk →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * (vmKgJtab.getD b 0#8).toNat)) &&& ~~~1#64) = PV (188 + 3 * (b - 13)) ∧
      loadHandlerOk (188 + 3 * (b - 13)) lk = true := by
  intro b h1 h2 lk hlk
  interval_cases b <;> simp only [uopLoadKind, Option.some.injEq] at hlk <;> subst hlk <;>
    exact ⟨by decide, by decide⟩


def storeHandlerOk (k : Nat) (sk : StoreKind) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]?, vmKgCode[k + 2]? with
  | some 0x01f50533#32, some w, some wj =>
    match decodeInstruction w, decodeInstruction wj with
    | some i, some (.base (.JAL .x0 off)) =>
      match classify i with
      | some (.store sk' .x10 .x11 0#64) =>
        (sk' == sk) && (instructionCycles i == 1) &&
          PV (k + 2) + signExtend21 off == PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _, _ => false

theorem step_store_op {k : Nat} {sk : StoreKind} {h : MachineState}
    (hok : storeHandlerOk k sk = true) (hpc : h.pc = PV k)
    (hv : accessValid (h.getReg .x10 + h.getReg .x31) sk.width = true) :
    ∃ h', Steps emuKeygenImage h 3 3 h' ∧
      h'.pc = PC_VM_FETCH ∧
      (∀ r : Reg, r ≠ .x10 → h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x10 + h.getReg .x31) (h.getReg .x11)).getMem a) := by
  unfold storeHandlerOk at hok
  split at hok
  · rename_i w wj hk0 hk1 hk2
    split at hok
    · rename_i i off hdec hdecj
      split at hok
      · rename_i sk' hcl
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨hsk_eq, hcyc⟩, hpcj⟩ := hok; rw [hsk_eq] at hcl
        have hf0 : fetch emuKeygenImage h = some (.base (.ADD .x10 .x10 .x31)) := by
          rw [vm_fetch_word k 0x01f50533#32 hk0 h hpc]; rfl
        have st0 := Steps.of_micro hf0 rfl
          (show (Micro.alu .x10 .add (.reg .x10) (.reg .x31)).exec h = _ from rfl)
        set h1 := (h.setReg .x10 (h.getReg .x10 + h.getReg .x31)).setPC (h.pc + 4#64)
        have h1_pc : h1.pc = PV (k + 1) := by
          change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
          simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hf1 : fetch emuKeygenImage h1 = some i :=
          (vm_fetch_word (k + 1) w hk1 h1 h1_pc).trans hdec
        have h1_a0 : h1.getReg .x10 = h.getReg .x10 + h.getReg .x31 :=
          setReg_x10_setPC_getReg_eq _ _ _
        have h1_a1 : h1.getReg .x11 = h.getReg .x11 :=
          setReg_x10_setPC_getReg_ne _ _ _ (by decide)
        have hm1 : (Micro.store sk .x10 .x11 0#64).exec h1 =
            some ((sk.write h1 (h.getReg .x10 + h.getReg .x31) (h.getReg .x11)).setPC (h1.pc + 4#64)) := by
          simp only [Micro.exec, h1_a0, h1_a1, BitVec.add_zero, hv, ↓reduceIte]; rfl
        have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
        set h2 := (sk.write h1 (h.getReg .x10 + h.getReg .x31) (h.getReg .x11)).setPC (h1.pc + 4#64)
        have h2_pc : h2.pc = PV (k + 2) := by
          change h1.pc + 4#64 = PV (k + 2); rw [h1_pc]; apply BitVec.eq_of_toNat_eq
          simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have st2 := step_j_at hk2 hdecj h2_pc hpcj
        have hreg_sw : ∀ (s : MachineState) (a v : Word) (r : Reg), (sk.write s a v).getReg r = s.getReg r := by
          intro s a v r; cases sk <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
        have hmem_sw : ∀ (a : Word), (sk.write h1 (h.getReg .x10 + h.getReg .x31) (h.getReg .x11)).getMem a =
            (sk.write h (h.getReg .x10 + h.getReg .x31) (h.getReg .x11)).getMem a := by
          intro a; cases sk <;> rfl
        refine ⟨h2.setPC PC_VM_FETCH, Steps.of_eq ((st0.trans st1).trans st2) rfl rfl, rfl,
          fun r hr => ?_, fun a => hmem_sw a⟩
        change (sk.write h1 (h.getReg .x10 + h.getReg .x31) (h.getReg .x11)).getReg r = h.getReg r
        rw [hreg_sw]; exact setReg_x10_setPC_getReg_ne _ _ _ hr
      · cases hok
    · cases hok
  · cases hok

def storeSlot (b : Nat) : Nat := if b = 18 then 200 else if b = 19 then 203 else 206

theorem store_dispatch_ok :
    ∀ b < 32, ∀ sk : StoreKind, uopStoreKind b = some sk →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * (vmKgJtab.getD b 0#8).toNat)) &&& ~~~1#64) = PV (storeSlot b) ∧
      storeHandlerOk (storeSlot b) sk = true := by
  decide +kernel

theorem branch_dispatch_ok :
    ∀ b, 20 ≤ b → b < 25 → ∀ op, uopCmpOp b = some op →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * (vmKgJtab.getD b 0#8).toNat)) &&& ~~~1#64) = PV (209 + 2 * (b - 20)) ∧
      branchHandlerOk (209 + 2 * (b - 20)) op = true := by
  intro b h1 h2 op hop
  interval_cases b <;> simp only [uopCmpOp, Option.some.injEq] at hop <;> subst hop <;>
    exact ⟨by decide, by decide⟩

/-! ### Main VM simulation theorems: ordinary step, `HASH`, `HALT` -/


theorem emu_ordinary_step {h g g' : MachineState} {i : Instruction}
    (hm : HostMatches kgUops64 vmKgJtab h g)
    (hf : fetch keygenImage g = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i) :
    ∃ h' k c, k ≤ 30 ∧ c ≤ 30 ∧ Steps emuKeygenImage h k c h' ∧
      HostMatches kgUops64 vmKgJtab h' g' := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : keygenImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < keygenCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hw_eq : keygenCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx
    rw [hw_eq] at hok
    set u := kgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    have hne_ecall : i ≠ .base .ECALL := ordinaryStep_ne_ecall hs
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    cases hcl : classify i with
    | none =>
      cases i with
      | base j =>
        cases j <;> first | exact absurd rfl hne_ecall | (simp [hcl] at hok)
      | word _ _ _ _ => simp [hcl] at hok
      | sraiw _ _ _ => simp [hcl] at hok
    | some m =>
      have hm_match : uopMatchesMicro u m = true := by
        cases i with
        | base j =>
          cases j <;> first | exact absurd rfl hne_ecall | (simpa [hcl] using hok)
        | word _ _ _ _ => simpa [hcl] using hok
        | sraiw _ _ _ => simpa [hcl] using hok
      have hm_exec : m.exec g = some g' := (classify_sound hcl g).symm.trans hs
      cases m with
      | alu rd op a b =>
        simp only [Micro.exec, Option.some.injEq] at hm_exec
        subst hm_exec
        cases a <;> cases b <;> simp [uopMatchesMicro] at hm_match
        case reg.reg rs1 rs2 =>
          obtain ⟨⟨⟨⟨hbop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩ := hm_match
          have hb13 : uopBase u < 12 := by
            unfold uopBinOp at hbop
            match h : uopBase u with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
            | n + 12 => simp [h] at hbop
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
                  hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
          rw [hnu] at hd_a1
          simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok (uopBase u) hb13 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc
          rw [hd_a0, hd_a1] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) (g.getReg rs2))).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s3)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3)
              hd_mem
          exact ⟨hf', kd + 2 + kw, kd + cyc + kw, by omega, by omega,
            (std.trans sta).trans stw, hmf⟩
        case reg.imm rs1 v =>
          obtain ⟨⟨⟨⟨⟨hbop, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          have hb13 : uopBase u < 12 := by
            unfold uopBinOp at hbop
            match h : uopBase u with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
            | n + 12 => simp [h] at hbop
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
                  hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
          rw [hu, himm] at hd_a1
          simp only [↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok (uopBase u) hb13 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc
          rw [hd_a0, hd_a1] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) v)).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s3)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3)
              hd_mem
          exact ⟨hf', kd + 2 + kw, kd + cyc + kw, by omega, by omega,
            (std.trans sta).trans stw, hmf⟩
        case imm.imm v v0 =>
          cases op <;> simp at hm_match
          obtain ⟨⟨⟨⟨⟨⟨hv0, hbase0⟩, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          subst hv0
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
                  hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
          rw [hbase0] at hd_pc
          have hd_pc' : hd.pc = PV 164 := hd_pc.trans (by decide)
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          have sta := step_alu_op (k := 164) (op := .add) (cyc := 2) (by decide) hd_pc'
          have hval : BinOp.eval .add (hd.getReg .x10) (hd.getReg .x11) = v + 0#64 := by
            rw [hd_a0, hd_a1]; simp [BinOp.eval, getReg_x0_eq_zero]
          set ha := (hd.setReg .x10 (BinOp.eval .add (hd.getReg .x10) (hd.getReg .x11))).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s3)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              ((setReg_x10_setPC_getReg_eq _ _ _).trans hval)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3)
              hd_mem
          exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega,
            (std.trans sta).trans stw, hmf⟩
      | load lk rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hlk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        by_cases hv : accessValid (g.getReg rs + off) lk.width = true
        case neg => simp [hv] at hm_exec
        simp only [hv, ↓reduceIte, Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_addr : SafeWord (g.getReg rs + off) := by
          cases i with
          | base j =>
            cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl <;>
              (injection hcl with h1 h2 h3 h4; subst h1 h2 h3 h4;
               simpa [SafeInstr, memAccess] using hsafe)
          | word _ _ _ _ => simp [classify] at hcl
          | sraiw _ _ _ => simp [classify] at hcl
        have hb_rng : 13 ≤ uopBase u ∧ uopBase u < 17 := by
          unfold uopLoadKind at hlk
          match h : uopBase u with
          | 13 | 14 | 15 | 16 => omega
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | n + 17 => simp [h] at hlk
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
                hd_a0, _, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
        rw [himm] at hd_t6
        have hread_eq : lk.read hd (hd.getReg .x10 + hd.getReg .x31) = lk.read g (g.getReg rs + off) := by
          rw [hd_a0, hd_t6]
          have : lk.read hd (g.getReg rs + off) = lk.read h (g.getReg rs + off) := by
            cases lk <;> simp [LoadKind.read, MachineState.getWord32, MachineState.getHalfword,
              MachineState.getByte, hd_mem]
          rw [this, hm.read_eq hsafe_addr lk]
        obtain ⟨hpc_ld, hldok⟩ := load_dispatch_ok (uopBase u) hb_rng.1 hb_rng.2 lk hlk
        rw [hpc_ld] at hd_pc
        have hstep_ld := step_load_op hldok hd_pc (by rw [hd_a0, hd_t6]; exact hv)
        set hl := (hd.setReg .x10 (lk.read hd (hd.getReg .x10 + hd.getReg .x31))).setPC PC_VM_WB
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hl) hm rfl
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s3)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
            ((setReg_x10_setPC_getReg_eq _ _ _).trans hread_eq)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3)
            hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega,
          (std.trans hstep_ld).trans stw, hmf⟩
      | store sk rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hsk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        have hb32 : uopBase u < 32 := by
          unfold uopStoreKind at hsk
          match h : uopBase u with
          | 18 | 19 | 29 => omega
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
          | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | n + 30 => simp [h] at hsk
        simp only [Micro.exec] at hm_exec
        by_cases hv : accessValid (g.getReg rs1 + off) sk.width = true
        case neg => simp [hv] at hm_exec
        simp only [hv, ↓reduceIte, Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_addr : SafeWord (g.getReg rs1 + off) := by
          cases i with
          | base j =>
            cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
            all_goals
              (injection hcl with h1 h2 h3 h4
               cases h1 <;> (subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe))
          | word _ _ _ _ => simp [classify] at hcl
          | sraiw _ _ _ => simp [classify] at hcl
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
                hd_a0, hd_a1, _, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 hb32
        obtain ⟨hdisp, hst_ok⟩ := store_dispatch_ok (uopBase u) hb32 sk hsk
        have hd_pc' : hd.pc = PV (storeSlot (uopBase u)) := hd_pc.trans hdisp
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        rw [himm] at hd_t6
        have hv_hd : accessValid (hd.getReg .x10 + hd.getReg .x31) sk.width = true := by
          rw [hd_a0, hd_t6]; exact hv
        obtain ⟨hf', st_sw, hf_pc, hf_reg, hf_mem⟩ := step_store_op hst_ok hd_pc' hv_hd
        have hmem_write : ∀ a : Word, hf'.getMem a = (sk.write hd (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a => by
          rw [hf_mem a, hd_a0, hd_a1, hd_t6]
        have halign_d : sk = .d → alignToDword (g.getReg rs1 + off) = g.getReg rs1 + off := by
          intro hskd; subst hskd
          have hv8 : accessValid (g.getReg rs1 + off) 8 = true := hv
          unfold accessValid at hv8; simp only [Bool.and_eq_true] at hv8
          have hm8 : (g.getReg rs1 + off).toNat % 8 = 0 := by
            have := hv8.2; simp only [decide_eq_true_eq] at this; exact this
          apply BitVec.eq_of_toNat_eq
          rw [alignToDword_toNat]; omega
        have hwrite_ne' : ∀ a : Word, a ≠ alignToDword (g.getReg rs1 + off) →
            hf'.getMem a = hd.getMem a := fun a hne => by
          rw [hmem_write a]
          cases sk with
          | d =>
            simp only [StoreKind.write]
            have hne' : a ≠ g.getReg rs1 + off := by rw [← halign_d rfl]; exact hne
            exact setMem_getMem_ne hd _ hne'
          | w => simp only [StoreKind.write, MachineState.setWord32]; exact setMem_getMem_ne hd _ hne
          | h => simp only [StoreKind.write, MachineState.setHalfword]; exact setMem_getMem_ne hd _ hne
          | b => simp only [StoreKind.write, MachineState.setByte]; exact setMem_getMem_ne hd _ hne
        have hwrite_eq : ∀ a : Word, SafeWord a →
            hf'.getMem a = (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a hsa => by
          rw [hmem_write a]
          have haddr_mem : hd.getMem (alignToDword (g.getReg rs1 + off)) = g.getMem (alignToDword (g.getReg rs1 + off)) := by
            rw [hd_mem]; exact hm.memH _ (safeWord_alignToDword hsafe_addr)
          have ha_mem : hd.getMem a = g.getMem a := by rw [hd_mem]; exact hm.memH a hsa
          cases sk with
          | d =>
            simp only [StoreKind.write]
            by_cases he : a = g.getReg rs1 + off
            · subst he; simp only [setMem_getMem_self]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | w =>
            simp only [StoreKind.write, MachineState.setWord32]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | h =>
            simp only [StoreKind.write, MachineState.setHalfword]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | b =>
            simp only [StoreKind.write, MachineState.setByte]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
        refine ⟨hf', kd + 3, kd + 3, by omega, by omega, std.trans st_sw,
          { pc := hf_pc,
            s0 := (hf_reg .x8 (by decide)).trans hd_s0,
            s1 := (hf_reg .x9 (by decide)).trans hd_s1,
            s2 := (hf_reg .x18 (by decide)).trans hd_s2,
            s3 := (hf_reg .x19 (by decide)).trans hd_s3,
            s4 := (hf_reg .x20 (by decide)).trans hd_s4,
            uopsH := fun idx' hi' => by
              have hi_kg : idx' < keygenCode.length := by rw [← kgUops_len]; exact hi'
              have hne : VM_UOPS + BitVec.ofNat 64 (8 * idx') ≠ alignToDword (g.getReg rs1 + off) := by
                intro heq
                exact safe_align_ne_uop _ hsafe_addr idx' hi_kg (by rw [uop_ptr_align idx' hi_kg]; exact heq)
              rw [hwrite_ne' _ hne, hd_mem]; exact hm.uopsH idx' hi',
            jtabH := fun j hj => by
              simp only [MachineState.getByte]
              have hne : alignToDword (VM_JTAB + BitVec.ofNat 64 j) ≠ alignToDword (g.getReg rs1 + off) :=
                safe_align_ne_jtab _ hsafe_addr j hj
              rw [hwrite_ne' _ hne, hd_mem]; exact hm.jtabH j hj,
            regsH := fun r => by
              have hne : VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ alignToDword (g.getReg rs1 + off) := by
                intro heq
                exact reg_align_ne_safe _ hsafe_addr r (by rw [reg_ptr_align]; exact heq.symm)
              rw [hwrite_ne' _ hne, hd_mem]
              have hrg : (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getReg r = g.getReg r := by
                cases sk <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
              rw [hm.regsH r, MachineState.getReg_setPC, hrg],
            memH := fun a hsa => hwrite_eq a hsa }⟩
      | branch op rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        have hb_rng : 20 ≤ uopBase u ∧ uopBase u < 25 := by
          unfold uopCmpOp at hop
          match h : uopBase u with
          | 20 | 21 | 22 | 23 | 24 => omega
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | n + 25 =>
            simp [h] at hop
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
                hd_a0, hd_a1, _, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        obtain ⟨hpc_br, hbrok⟩ := branch_dispatch_ok (uopBase u) hb_rng.1 hb_rng.2 op hop
        rw [hpc_br] at hd_pc
        have hbr := step_branch_op hbrok hd_pc
        rw [hd_a0, hd_a1] at hbr
        split_ifs at hbr ⊢ with hcond
        · obtain ⟨hf', stbt, hmf⟩ :=
            step_vm_br_taken (h := hd.setPC PC_VM_BR_TAKEN) hm rfl hd_s0 hd_s1 hd_s2 hd_s3 hd_s4 hd_t6 hd_mem
          rw [himm] at hmf
          exact ⟨hf', kd + 3, kd + 3, by omega, by omega,
            Steps.of_eq ((std.trans hbr).trans stbt) (by omega) (by omega), hmf⟩
        · exact ⟨hd.setPC PC_VM_FETCH, kd + 2, kd + 2, by omega, by omega, std.trans hbr,
            { pc := rfl, s0 := hd_s0, s1 := hd_s1, s2 := hd_s2, s3 := hd_s3, s4 := hd_s4,
              uopsH := fun i hi => (hd_mem _).trans (hm.uopsH i hi),
              jtabH := fun k hk => by
                simp only [MachineState.getByte, MachineState.getMem_setPC, hd_mem]
                exact hm.jtabH k hk,
              regsH := fun r => (hd_mem _).trans (hm.regsH r),
              memH := fun a ha => (hd_mem a).trans (hm.memH a ha) }⟩
      | jal rd off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hb26, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
                _, _, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
        rw [hb26] at hd_pc
        have hd_pc' : hd.pc = PV 219 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jal (by decide) hd hd_pc' trivial
        set hj := b_h_jal.res.toState hd
        have hj_s2 : hj.getReg .x18 = g.pc + off := by
          change hd.getReg .x18 + hd.getReg .x31 = g.pc + off
          rw [hd_s2, hd_t6, ← himm, BitVec.add_assoc, BitVec.add_comm 4#64 (uopImm u)]
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s3 hd_s4 hd_s2 hd_t3 hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega,
          (std.trans stj).trans stw, hmf⟩
      | jalr rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hb27, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
                hd_a0, _, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
        rw [hb27] at hd_pc
        have hd_pc' : hd.pc = PV 222 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jalr (by decide) hd hd_pc' trivial
        set hj := b_h_jalr.res.toState hd
        have hj_s2 : hj.getReg .x18 = (g.getReg rs + off) &&& ~~~1#64 := by
          change (hd.getReg .x10 + hd.getReg .x31) &&& 0xfffffffffffffffe#64 = _
          rw [hd_a0, hd_t6, himm]; rfl
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s3 hd_s4 hd_s2 hd_t3 hd_mem
        exact ⟨hf', kd + 5 + kw, kd + 5 + kw, by omega, by omega,
          (std.trans stj).trans stw, hmf⟩

/-- Reaching the host `ecall` instruction from `vm_fetch` when the guest is at `ECALL`. -/
theorem emu_ecall_pre {h g : MachineState}
    (hm : HostMatches kgUops64 vmKgJtab h g)
    (hf : fetch keygenImage g = some (.base .ECALL)) :
    ∃ h' k, k ≤ 25 ∧ Steps emuKeygenImage h k k h' ∧
      fetch emuKeygenImage h' = some (.base .ECALL) ∧
      h'.pc = PV 231 ∧
      h'.getReg .x8  = 0xdfe000#64 ∧
      h'.getReg .x9  = VM_REGS ∧
      h'.getReg .x18 = g.pc + 4#64 ∧
      h'.getReg .x19 = VM_JTAB ∧
      h'.getReg .x20 = PC_HANDLERS_BASE ∧
      h'.getReg .x5  = g.getReg .x5 ∧
      h'.getReg .x10 = g.getReg .x10 ∧
      h'.getReg .x11 = g.getReg .x11 ∧
      h'.getReg .x12 = g.getReg .x12 ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : keygenImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < keygenCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hw_eq : keygenCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx
    rw [hw_eq] at hok
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hop, hrd⟩, hrs1⟩, hrs2⟩, _⟩ := hok
    have hbase : uopBase (kgUops64[idx]'(by rw [kgUops_len]; exact hidx)) = 28 := by
      unfold uopBase; rw [hop]
    obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s3, hd_s4,
            _, _, _, _, hd_mem⟩ :=
      step_fetch_disp (rd := .x0) (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hrd hrs1 hrs2 (by rw [hbase]; decide)
    rw [hbase] at hd_pc
    have hd_pc' : hd.pc = PV 227 := hd_pc.trans (by decide)
    have hobl : b_h_ecall_ld.res.obligs hd := by
      simp only [Result.obligs, b_h_ecall_ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd_s1]
      exact ⟨reg_ptr_valid .x12, reg_ptr_valid .x11, reg_ptr_valid .x10, reg_ptr_valid .x5⟩
    have ste := vmBlk b_h_ecall_ld (by decide) hd hd_pc' hobl
    set he := b_h_ecall_ld.res.toState hd
    have hfe : fetch emuKeygenImage he = some (.base .ECALL) := by
      rw [vm_fetch_word 231 0x00000073#32 (by decide) he rfl]; rfl
    refine ⟨he, kd + 4, by omega, std.trans ste, hfe, rfl,
      hd_s0, hd_s1, hd_s2, hd_s3, hd_s4, ?_, ?_, ?_, ?_, hd_mem⟩
    · change hd.getMem (hd.getReg .x9 + 40#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x5
    · change hd.getMem (hd.getReg .x9 + 80#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x10
    · change hd.getMem (hd.getReg .x9 + 88#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x11
    · change hd.getMem (hd.getReg .x9 + 96#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x12

/-- Complete `HASH` ecall simulation across `writeHash` + `j vm_fetch`. -/
theorem emu_hash_post {h h0 g : MachineState} (ans : BitVec 256)
    (hm : HostMatches kgUops64 vmKgJtab h0 g)
    (hpc : h.pc = PV 231)
    (hs0 : h.getReg .x8  = 0xdfe000#64)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs3 : h.getReg .x19 = VM_JTAB)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (ha2 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    ∃ h', Steps emuKeygenImage (writeHash h ans) 1 1 h' ∧
      HostMatches kgUops64 vmKgJtab h' (writeHash g ans) := by
  have hpc' : (writeHash h ans).pc = PV 232 := by
    change h.pc + 4#64 = PV 232; rw [hpc]; decide
  have stj := vmBlk b_h_ecall_j (by decide) (writeHash h ans) hpc' trivial
  have hdst_rng : (g.getReg .x12).toNat + 32 ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  have hdst_safe : ∀ j < 4, SafeWord (g.getReg .x12 + BitVec.ofNat 64 (8 * j)) := by
    intro j hj
    unfold SafeWord
    have hto : (g.getReg .x12 + BitVec.ofNat 64 (8 * j)).toNat = (g.getReg .x12).toNat + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at hdst_rng ⊢; omega
    rw [hto]
    rcases hsafe.2 with h1 | h2 <;> omega
  have hwrite_ne : ∀ a : Word, (∀ j < 4, a ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j)) →
      (writeHash h ans).getMem a = h0.getMem a := by
    intro a hne
    unfold writeHash
    rw [MachineState.getMem_setPC, ha2]
    have hstep : ∀ (st : MachineState) (base : Word) (ws : List Word),
        (∀ j < ws.length, a ≠ base + BitVec.ofNat 64 (8 * j)) →
        (st.writeWords base ws).getMem a = st.getMem a := by
      intro st base ws
      induction ws generalizing st base with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hne'
        simp only [MachineState.writeWords]
        rw [ih _ (base + 8) (fun j hj => by
          have := hne' (j + 1) (by simp; omega)
          have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [heq]; exact this)]
        exact setMem_getMem_ne _ _ (by simpa using hne' 0 (by simp))
    rw [hstep h (g.getReg .x12) _ (by simpa using hne), hmem a]
  have hwrite_eq : ∀ a : Word, SafeWord a → (writeHash h ans).getMem a = (writeHash g ans).getMem a := by
    intro a ha
    unfold writeHash
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, ha2]
    have hgo : ∀ (s1 s2 : MachineState) (base : Word) (ws : List Word),
        s1.getMem a = s2.getMem a →
        (s1.writeWords base ws).getMem a = (s2.writeWords base ws).getMem a := by
      intro s1 s2 base ws
      induction ws generalizing s1 s2 base with
      | nil => intro heq; exact heq
      | cons w ws ih =>
        intro heq
        simp only [MachineState.writeWords]
        apply ih
        by_cases hhit : a = base
        · subst hhit; simp [MachineState.setMem, MachineState.getMem]
        · rw [setMem_getMem_ne _ _ hhit, setMem_getMem_ne _ _ hhit, heq]
    exact hgo h g (g.getReg .x12) _ ((hmem a).trans (hm.memH a ha))
  set h' := b_h_ecall_j.res.toState (writeHash h ans)
  have h'_mem : ∀ a, h'.getMem a = (writeHash h ans).getMem a := fun _ => rfl
  refine ⟨h', stj,
    { pc := rfl, s0 := hs0, s1 := hs1, s2 := hs2, s3 := hs3, s4 := hs4,
      uopsH := fun i hi => by
        rw [h'_mem, hwrite_ne _ (fun j hj heq => safe_align_ne_uop _ (hdst_safe j hj) i (by rw [← kgUops_len]; exact hi) (congrArg alignToDword heq))]
        exact hm.uopsH i hi,
      jtabH := fun k hk => by
        simp only [MachineState.getByte, h'_mem]
        rw [hwrite_ne _ (fun j hj heq => by
          have := congrArg alignToDword heq
          rw [alignToDword_idemp] at this
          exact safe_align_ne_jtab _ (hdst_safe j hj) k hk this)]
        exact hm.jtabH k hk,
      regsH := fun r => by
        rw [h'_mem, hwrite_ne _ (fun j hj heq => reg_align_ne_safe _ (hdst_safe j hj) r (congrArg alignToDword heq.symm)),
            writeHash_getReg, hm.regsH r],
      memH := fun a ha => (h'_mem a).trans (hwrite_eq a ha) }⟩

theorem emu_hash_input_eq {h h0 g : MachineState}
    (hm : HostMatches kgUops64 vmKgJtab h0 g)
    (ha0 : h.getReg .x10 = g.getReg .x10)
    (ha1 : h.getReg .x11 = g.getReg .x11)
    (ha2 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    hashArgumentsValid h = true ∧ hashInput h = hashInput g := by
  have hv' : hashArgumentsValid h = true := by
    unfold hashArgumentsValid at hv ⊢
    rw [ha0, ha1, ha2]; exact hv
  refine ⟨hv', ?_⟩
  have hrng : (g.getReg .x10).toNat + (g.getReg .x11).toNat ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  have hdiv : 64 * ((g.getReg .x11).toNat / 64 - 1 + 1) = (g.getReg .x11).toNat := by
    unfold hashArgumentsValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    omega
  have hrb : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
      readBuffer g (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
    have h1 : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
        readBuffer h0 (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
      unfold readBuffer; congr 1; apply Finset.sum_congr rfl
      intro i _; simp only [MachineState.getByte, hmem]
    rw [h1]
    apply hm.readBuffer_eq
    rw [hdiv]
    rcases hsafe.1 with h1 | h2
    · exact .inl h1
    · exact .inr ⟨h2, by simp only [MEMORY_BYTES] at hrng; omega⟩
  unfold hashInput
  dsimp only
  have h10 : (h.getReg .x10).toNat = (g.getReg .x10).toNat := congrArg BitVec.toNat ha0
  have h11 : (h.getReg .x11).toNat = (g.getReg .x11).toNat := congrArg BitVec.toNat ha1
  generalize (h.getReg .x10).toNat = a10 at h10 ⊢
  generalize (h.getReg .x11).toNat = a11 at h11 ⊢
  subst h10 h11
  exact congrArg (fun b => (⟨(g.getReg .x11).toNat / 64 - 1, b⟩ : Query)) hrb

end ShrincsGolfCandidate.S2769.Machine.Vm
