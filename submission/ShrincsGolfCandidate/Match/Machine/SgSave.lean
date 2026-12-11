import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.S2795.Machine.MemPreds
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-!
# Shared register-save block of the sign image (`SgSave.lean`)

[zG] Ported from our own k90 tree (same block, same proof) to this sign image.

One copy of the callee-save stores, shared by the sign routines whose frames keep `ra, s0, .., s11` at
`0, 8, .., 96` (the slot layout of `restore`):

```
save + 4 i (i = 0..12): sd R_i, (96 - 8 i)(sp)     R = [s11, s10, .., s1, s0, ra]
save + 52:              jalr x0, 0(t4)
```

A routine enters at slot `j` (it saves `R_j .. R_12`, a superset of what it needs):
`addi sp, sp, -N ; jal t4, save + 4 j`. `t4` is dead at the entry of every such routine (it is caller-clobbered).
`pro_spec` gives the effect of those two words together with the shared stores.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgSave

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Register of save slot `i` (`0..12`): `s11, s10, .., s1, s0, ra`; its frame offset is `96 - 8 i`. -/
def saveRegs : List Reg := [.x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19, .x18, .x9, .x8, .x1]
def saveReg (i : Nat) : Reg := saveRegs.getD i .x1

theorem saveReg_ne_x2 : ∀ i < 13, saveReg i ≠ .x2 := by decide
theorem saveReg_ne_x29 : ∀ i < 13, saveReg i ≠ .x29 := by decide

/-! ### Single-instruction steps -/

theorem sv_getReg_setMem (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

theorem sv_sd {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem sv_addi {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI rd rs1 imm))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) =
      some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem sv_jal {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem sv_jr {image : Image} {s : MachineState} {rs : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-! ### Words of `CODE_save` -/

theorem save_sd_word : ∀ j < 13, ∃ w, CODE_save[j]? = some w ∧
    decodeInstruction w = some (.base (.SD .x2 (saveReg j) (BitVec.ofNat 12 (96 - 8 * j)))) := by
  intro j hj; interval_cases j <;> exact ⟨_, rfl, rfl⟩

theorem save_sext : ∀ j < 13, signExtend12 (BitVec.ofNat 12 (96 - 8 * j)) = BitVec.ofNat 64 (96 - 8 * j) := by
  intro j hj; interval_cases j <;> rfl

theorem save_slot_toNat (sp : Word) (c : Nat) (h : sp.toNat + c < 2 ^ 64) :
    (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem save_slot_ne (sp : Word) (hsp : sp.toNat + 104 ≤ 2 ^ 64) {i i' : Nat} (hi : i < 13) (hi' : i' < 13)
    (hne : i ≠ i') : sp + BitVec.ofNat 64 (96 - 8 * i) ≠ sp + BitVec.ofNat 64 (96 - 8 * i') := by
  intro h
  have h' := congrArg BitVec.toNat h
  rw [save_slot_toNat sp _ (by omega), save_slot_toNat sp _ (by omega)] at h'
  omega

theorem save_pc_next (M : Word) (j : Nat) :
    M + BitVec.ofNat 64 (4 * j) + 4#64 = M + BitVec.ofNat 64 (4 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### The store loop (slots `j..12`) -/

theorem save_loop :
    ∀ n j, j + n = 13 → ∀ s : MachineState,
      s.pc = SG_PC_save + BitVec.ofNat 64 (4 * j) →
      (s.getReg .x2).toNat % 8 = 0 → (s.getReg .x2).toNat + (104 - 8 * j) ≤ MEMORY_BYTES →
      ∃ t, Steps signImage s n n t ∧
        t.pc = SG_PC_save + BitVec.ofNat 64 (4 * 13) ∧
        (∀ r, t.getReg r = s.getReg r) ∧
        (∀ i, j ≤ i → i < 13 →
          t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (saveReg i)) ∧
        (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) →
          t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro n
  induction n with
  | zero =>
    intro j hj s hpc _ _
    have hj13 : j = 13 := by omega
    subst hj13
    exact ⟨s, Steps.refl _, hpc, fun _ => rfl, fun i hi hi' => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro j hj s hpc hal hhi
    have hj13 : j < 13 := by omega
    obtain ⟨w, hw, hdec⟩ := save_sd_word j hj13
    have hf : fetch signImage s = some (.base (.SD .x2 (saveReg j) (BitVec.ofNat 12 (96 - 8 * j)))) := by
      rw [CodeAt.fetch_at codeAt_SG_save j w hw s hpc, hdec]
    have hse := save_sext j hj13
    have haddr : (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)).toNat = (s.getReg .x2).toNat + (96 - 8 * j) :=
      save_slot_toNat _ _ (by omega)
    have hv : accessValid (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (96 - 8 * j))) 8 = true := by
      rw [hse]; exact accessValid_of_nat _ 8 (by rw [haddr]; omega) (by rw [haddr]; omega)
    have hst1 := sv_sd hf hv
    rw [hse] at hst1
    set s1 := (s.setMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)) (s.getReg (saveReg j))).setPC
      (s.pc + 4#64) with hs1
    have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => by
      rw [hs1, MachineState.getReg_setPC, sv_getReg_setMem]
    have hs1pc : s1.pc = SG_PC_save + BitVec.ofNat 64 (4 * (j + 1)) := by
      change s.pc + 4#64 = _; rw [hpc, save_pc_next]
    obtain ⟨t, hst, htpc, hreg, hslot, hmem⟩ :=
      ih (j + 1) (by omega) s1 hs1pc (by rw [hs1r]; exact hal) (by rw [hs1r]; omega)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc,
      fun r => (hreg r).trans (hs1r r), ?_, ?_⟩
    · intro i hi hi'
      rcases Nat.eq_or_lt_of_le hi with hij | hij
      · subst hij
        rw [hmem _ (fun i' hi1 hi2 => by
            rw [hs1r]; exact save_slot_ne _ (by omega) hj13 hi2 (by omega))]
        rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setMem_eq]
      · have := hslot i hij hi'
        rw [hs1r, hs1r] at this; exact this
    · intro a ha
      rw [hmem a (fun i hi hi' => by rw [hs1r]; exact ha i (by omega) hi'), hs1,
        MachineState.getMem_setPC, MachineState.getMem_setMem_ne (ha j le_rfl hj13)]

/-- The shared stores from slot `j`, then the return through `t4`. -/
theorem save_spec (j : Nat) (hj : j ≤ 12) (s : MachineState)
    (hpc : s.pc = SG_PC_save + BitVec.ofNat 64 (4 * j))
    (hal : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + (104 - 8 * j) ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s (14 - j) (14 - j) t ∧
      t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 →
        t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (saveReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) →
        t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, htpc, hreg, hslot, hmem⟩ := save_loop (13 - j) j (by omega) s hpc hal hhi
  have hf : fetch signImage t = some (.base (.JALR .x0 .x29 0#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_save 13 0x000e8067#32 rfl t htpc]; rfl
  have hjr := sv_jr hf
  refine ⟨_, Steps.of_eq (hst.trans hjr) (by omega) (by omega), ?_, fun r => ?_, fun i hi hi' => ?_, fun a ha => ?_⟩
  · show t.getReg .x29 &&& ~~~1#64 = _; rw [hreg]
  · rw [MachineState.getReg_setPC, hreg]
  · rw [MachineState.getMem_setPC]; exact hslot i hi hi'
  · rw [MachineState.getMem_setPC]; exact hmem a ha

/-! ### Routine-side prologue -/

/-- `sp - N` for a frame of `N` bytes at `F`. -/
theorem sp_sub {x : Word} {F : Nat} (N : Nat) (imm : BitVec 12) (hx : x = BitVec.ofNat 64 (F + N))
    (himm : signExtend12 imm = BitVec.ofNat 64 (2 ^ 64 - N)) (hN : 0 < N) (hF : F + N < 2 ^ 64) :
    x + signExtend12 imm = BitVec.ofNat 64 F := by
  rw [hx, himm, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A slot of the shared stores written at `F + o` holds the register of slot `i`. -/
theorem slot_at {t s : MachineState} {F j : Nat}
    (h : ∀ i, j ≤ i → i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (saveReg i))
    (i o : Nat) (hi : j ≤ i) (hi' : i < 13) (ho : o = 96 - 8 * i) :
    t.getMem (BitVec.ofNat 64 (F + o)) = s.getReg (saveReg i) := by
  subst ho; exact h i hi hi'

/-- Memory outside the frame `[F, F + N)` is not touched by the shared stores from slot `j`. -/
theorem save_out {t s : MachineState} {F j : Nat} (hF : F + 104 < 2 ^ 64)
    (h : ∀ a, (∀ i, j ≤ i → i < 13 → a ≠ BitVec.ofNat 64 (F + (96 - 8 * i))) → t.getMem a = s.getMem a)
    (N : Nat) (hN : 104 ≤ N + 8 * j) : MemEqOutside [(F, F + N)] s t := by
  intro a ha
  have ha := ha _ (List.mem_singleton.mpr rfl)
  refine h a fun i hji hi e => ?_
  rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha
  simp only at ha
  omega

/-- Prologue `addi sp, sp, -N ; jal t4, save + 4 j` at `B`, together with the shared stores. The frame is at `F`. -/
theorem pro_spec {B : Word} {code : List (BitVec 32)} (hc : CodeAt signImage B code)
    (j : Nat) (hj : j ≤ 12) (immN : BitVec 12) (offJ : BitVec 21)
    (hw0 : ∃ w, code[0]? = some w ∧ decodeInstruction w = some (.base (.ADDI .x2 .x2 immN)))
    (hw1 : ∃ w, code[1]? = some w ∧ decodeInstruction w = some (.base (.JAL .x29 offJ)))
    (htgt : B + BitVec.ofNat 64 (4 * 1) + signExtend21 offJ = SG_PC_save + BitVec.ofNat 64 (4 * j))
    (s : MachineState) (hpc : s.pc = B) (F : Nat)
    (hF : s.getReg .x2 + signExtend12 immN = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (hFhi : F + (104 - 8 * j) ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s (16 - j) (16 - j) t ∧
      t.pc = B + BitVec.ofNat 64 (4 * 2) ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (saveReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ BitVec.ofNat 64 (F + (96 - 8 * i))) → t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨w0, hw0, hd0⟩ := hw0
  obtain ⟨w1, hw1, hd1⟩ := hw1
  have hf0 : fetch signImage s = some (.base (.ADDI .x2 .x2 immN)) := by
    rw [CodeAt.fetch_at hc 0 w0 hw0 s (by rw [hpc]; simp), hd0]
  have hst0 := sv_addi hf0
  set s1 := (s.setReg .x2 (s.getReg .x2 + signExtend12 immN)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = B + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]; try rfl
  have hs1r : ∀ r, r ≠ .x2 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1sp : s1.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hF]
  have hf1 : fetch signImage s1 = some (.base (.JAL .x29 offJ)) := by
    rw [CodeAt.fetch_at hc 1 w1 hw1 s1 hs1pc, hd1]
  have hst1 := sv_jal hf1
  set s2 := (s1.setReg .x29 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 offJ) with hs2
  have hs2pc : s2.pc = SG_PC_save + BitVec.ofNat 64 (4 * j) := by
    change s1.pc + signExtend21 offJ = _; rw [hs1pc]; exact htgt
  have hs2r : ∀ r, r ≠ .x29 → s2.getReg r = s1.getReg r := fun r hr => by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs2t4 : s2.getReg .x29 = B + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc, BitVec.add_assoc]; rfl
  have hs2sp : s2.getReg .x2 = BitVec.ofNat 64 F := by rw [hs2r _ (by decide), hs1sp]
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hs1, MachineState.getMem_setPC,
      MachineState.getMem_setReg]
  have hFn : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨s3, hst3, hs3pc, hs3r, hs3slot, hs3m⟩ :=
    save_spec j hj s2 hs2pc (by rw [hs2sp, hFn]; exact hF8) (by rw [hs2sp, hFn]; omega)
  have hadd : ∀ i, BitVec.ofNat 64 F + BitVec.ofNat 64 (96 - 8 * i) = BitVec.ofNat 64 (F + (96 - 8 * i)) := fun i => bv_ofNat_add _ _
  refine ⟨s3, Steps.of_eq ((hst0.trans hst1).trans hst3) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs3pc, hs2t4]; exact bv_ret_align hc 2
  · rw [hs3r, hs2sp]
  · intro r h2 h29
    rw [hs3r, hs2r r h29, hs1r r h2]
  · intro i hi hi'
    rw [← hadd, ← hs2sp, hs3slot i hi hi', hs2r _ (saveReg_ne_x29 i hi'), hs1r _ (saveReg_ne_x2 i hi')]
  · intro a ha
    rw [hs3m a (fun i hi hi' => by rw [hs2sp, hadd]; exact ha i hi hi'), hs2m]


private theorem sv_sd_safe {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true)
    (hsafe : SafeWord (s.getReg rs1 + signExtend12 off)) :
    SafeSteps image s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact SafeSteps.step hf hs (by simpa [SafeInstr, memAccess] using hsafe) (SafeSteps.refl _)

private theorem sv_addi_safe {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI rd rs1 imm))) :
    SafeSteps image s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) =
      some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

private theorem sv_jal_safe {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    SafeSteps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

private theorem sv_jr_safe {image : Image} {s : MachineState} {rs : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs 0#12))) :
    SafeSteps image s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

private theorem save_loop_safe :
    ∀ k j, j + k = 13 → ∀ s : MachineState, s.pc = SG_PC_save + BitVec.ofNat 64 (4 * j) →
      (s.getReg .x2).toNat % 8 = 0 → (s.getReg .x2).toNat + (104 - 8 * j) ≤ MEMORY_BYTES →
      (∀ i, j ≤ i → i < 13 → SafeWord (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i))) →
      ∃ t, SafeSteps signImage s k k t ∧
        t.pc = SG_PC_save + BitVec.ofNat 64 (4 * 13) ∧
        (∀ r, t.getReg r = s.getReg r) ∧
        (∀ i, j ≤ i → i < 13 → t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (saveReg i)) ∧
        (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) → t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero =>
    intro j hj s hpc _ _ _
    obtain rfl : j = 13 := by omega
    exact ⟨s, SafeSteps.refl s, hpc, fun _ => rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro j hj s hpc hsp8 hsphi hsafe
    have hj13 : j < 13 := by omega
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    obtain ⟨w, hw, hdec⟩ := save_sd_word j hj13
    have hf : fetch signImage s = some (.base (.SD .x2 (saveReg j) (BitVec.ofNat 12 (96 - 8 * j)))) := by
      rw [CodeAt.fetch_at codeAt_SG_save j w hw s hpc, hdec]
    have hse := save_sext j hj13
    have hslot_toNat : (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)).toNat = (s.getReg .x2).toNat + (96 - 8 * j) :=
      save_slot_toNat (s.getReg .x2) (96 - 8 * j) (by omega)
    have hv : accessValid (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (96 - 8 * j))) 8 = true := by
      rw [hse]
      exact accessValid_of_nat _ 8 (by rw [hslot_toNat]; omega) (by rw [hslot_toNat]; omega)
    have hst1 := sv_sd_safe hf hv (by rw [hse]; exact hsafe j le_rfl hj13)
    set s1 := (s.setMem (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (96 - 8 * j))) (s.getReg (saveReg j))).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = SG_PC_save + BitVec.ofNat 64 (4 * (j + 1)) := by
      change s.pc + 4#64 = _; rw [hpc]; exact save_pc_next SG_PC_save j
    have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => by
      rw [hs1, MachineState.getReg_setPC, sv_getReg_setMem]
    have hs1m : ∀ a, s1.getMem a = if a = s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j) then s.getReg (saveReg j) else s.getMem a := fun a => by
      rw [hs1, MachineState.getMem_setPC, hse]
      by_cases h : a = s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)
      · rw [if_pos h, h]; simp [MachineState.setMem, MachineState.getMem]
      · rw [if_neg h]; simp [MachineState.setMem, MachineState.getMem, h]
    obtain ⟨t, hst2, htpc, htr, htslot, htm⟩ :=
      ih (j + 1) (by omega) s1 hs1pc (by rw [hs1r]; exact hsp8) (by rw [hs1r]; omega)
        (fun i h1 h2 => by rw [hs1r]; exact hsafe i (by omega) h2)
    refine ⟨t, SafeSteps.of_eq (hst1.trans hst2) (by omega) (by omega), htpc, fun r => (htr r).trans (hs1r r), fun i h1 h2 => ?_, fun a ha => ?_⟩
    · by_cases hij : i = j
      · subst i
        have hne : ∀ i', j + 1 ≤ i' → i' < 13 →
            s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j) ≠ s1.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i') := fun i' h1' h2' => by
          rw [hs1r]; exact save_slot_ne (s.getReg .x2) (by omega) hj13 h2' (by omega)
        rw [htm _ hne, hs1m, if_pos rfl]
      · have hslot := htslot i (by omega) h2
        rw [hs1r, hs1r] at hslot; exact hslot
    · have hne1 : ∀ i', j + 1 ≤ i' → i' < 13 → a ≠ s1.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i') := fun i' h1' h2' => by
        rw [hs1r]; exact ha i' (by omega) h2'
      rw [htm a hne1, hs1m, if_neg (ha j le_rfl hj13)]

theorem pro_spec_safe {B : Word} {code : List (BitVec 32)} (hc : CodeAt signImage B code)
    (j : Nat) (hj : j ≤ 12) (immN : BitVec 12) (offJ : BitVec 21)
    (hw0 : ∃ w, code[0]? = some w ∧ decodeInstruction w = some (.base (.ADDI .x2 .x2 immN)))
    (hw1 : ∃ w, code[1]? = some w ∧ decodeInstruction w = some (.base (.JAL .x29 offJ)))
    (htgt : B + BitVec.ofNat 64 (4 * 1) + signExtend21 offJ = SG_PC_save + BitVec.ofNat 64 (4 * j))
    (s : MachineState) (hpc : s.pc = B) (F : Nat)
    (hF : s.getReg .x2 + signExtend12 immN = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (hFhi : F + (104 - 8 * j) ≤ MEMORY_BYTES)
    (hFsafe : ∀ i, j ≤ i → i < 13 → SafeWord (BitVec.ofNat 64 (F + (96 - 8 * i)))) :
    ∃ t, SafeSteps signImage s (16 - j) (16 - j) t ∧
      t.pc = B + BitVec.ofNat 64 (4 * 2) ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (saveReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ BitVec.ofNat 64 (F + (96 - 8 * i))) → t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨w0, hw0, hd0⟩ := hw0
  obtain ⟨w1, hw1, hd1⟩ := hw1
  have hf0 : fetch signImage s = some (.base (.ADDI .x2 .x2 immN)) := by
    rw [CodeAt.fetch_at hc 0 w0 hw0 s (by rw [hpc]; simp), hd0]
  have hst0 := sv_addi_safe hf0
  set s1 := (s.setReg .x2 (s.getReg .x2 + signExtend12 immN)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = B + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]; try rfl
  have hs1r : ∀ r, r ≠ .x2 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1sp : s1.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hF]
  have hf1 : fetch signImage s1 = some (.base (.JAL .x29 offJ)) := by
    rw [CodeAt.fetch_at hc 1 w1 hw1 s1 hs1pc, hd1]
  have hst1 := sv_jal_safe hf1
  set s2 := (s1.setReg .x29 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 offJ) with hs2
  have hs2pc : s2.pc = SG_PC_save + BitVec.ofNat 64 (4 * j) := by
    change s1.pc + signExtend21 offJ = _; rw [hs1pc]; exact htgt
  have hs2r : ∀ r, r ≠ .x29 → s2.getReg r = s1.getReg r := fun r hr => by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs2t4 : s2.getReg .x29 = B + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc, BitVec.add_assoc]; rfl
  have hs2sp : s2.getReg .x2 = BitVec.ofNat 64 F := by rw [hs2r _ (by decide), hs1sp]
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hFn : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have hadd : ∀ i, BitVec.ofNat 64 F + BitVec.ofNat 64 (96 - 8 * i) = BitVec.ofNat 64 (F + (96 - 8 * i)) := fun i => bv_ofNat_add _ _
  obtain ⟨s3, hstL, hs3pc, hs3r, hs3slot, hs3m⟩ :=
    save_loop_safe (13 - j) j (by omega) s2 hs2pc (by rw [hs2sp, hFn]; exact hF8) (by rw [hs2sp, hFn]; omega)
      (fun i h1 h2 => by rw [hs2sp, hadd]; exact hFsafe i h1 h2)
  have hfjr : fetch signImage s3 = some (.base (.JALR .x0 .x29 0#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_save 13 0x000e8067#32 rfl s3 hs3pc]; rfl
  have hstJ := sv_jr_safe hfjr
  refine ⟨s3.setPC (s3.getReg .x29 &&& ~~~1#64), SafeSteps.of_eq (((hst0.trans hst1).trans hstL).trans hstJ) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · change s3.getReg .x29 &&& ~~~1#64 = _; rw [hs3r, hs2t4]; exact bv_ret_align hc 2
  · rw [MachineState.getReg_setPC, hs3r, hs2sp]
  · intro r h2 h29; rw [MachineState.getReg_setPC, hs3r, hs2r r h29, hs1r r h2]
  · intro i hi hi'; rw [MachineState.getMem_setPC, ← hadd, ← hs2sp, hs3slot i hi hi', hs2r _ (saveReg_ne_x29 i hi'), hs1r _ (saveReg_ne_x2 i hi')]
  · intro a ha; rw [MachineState.getMem_setPC, hs3m a (fun i hi hi' => by rw [hs2sp, hadd]; exact ha i hi hi'), hs2m]

end ShrincsGolfCandidate.S2769.Machine.SgSave
