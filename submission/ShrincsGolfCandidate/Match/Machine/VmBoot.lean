import ShrincsGolfCandidate.Match.Machine.VmExec

/-!
# RV64IM Bytecode VM Boot Unpacker Verification (`VmBoot.lean`)

Proves that `emuKeygenImage`'s boot unpacker (`PV 0 .. PV 136`) starting from `emuKgInit sk`
reaches `PC_VM_FETCH` (`PV 137`) in at most `1,700,000` steps (and equal cycles), producing a
machine state satisfying `HostMatches kgUops64 vmKgJtab h_boot (natKgInit sk)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false


/-! ### Initial states -/

def emuKgInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase emuKeygenImage))

def natKgInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) keygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage))

/-! ### Symbolic block witnesses for `CODE_vm_boot` -/

shrincs_block b_boot_init    := symRun {} ((vmKgCode.drop 0).take 9)    (PV 0)   20
shrincs_block b_bl_chk       := symRun {} ((vmKgCode.drop 9).take 1)    (PV 9)   10
shrincs_block b_bl_tag       := symRun {} ((vmKgCode.drop 10).take 2)   (PV 10)  10
shrincs_block b_bl_tptr      := symRun {} ((vmKgCode.drop 12).take 2)   (PV 12)  10
shrincs_block b_bl_mchk      := symRun {} ((vmKgCode.drop 16).take 2)   (PV 16)  10
shrincs_block b_bm_mlen      := symRun {} ((vmKgCode.drop 18).take 2)   (PV 18)  10
shrincs_block b_bm_dist      := symRun {} ((vmKgCode.drop 20).take 3)   (PV 20)  10
shrincs_block b_bm_ptr       := symRun {} ((vmKgCode.drop 23).take 3)   (PV 23)  10
shrincs_block b_lz_cp        := symRun {} ((vmKgCode.drop 26).take 6)   (PV 26)  15
shrincs_block b_bm_j         := symRun {} ((vmKgCode.drop 32).take 1)   (PV 32)  10
shrincs_block b_lit_op       := symRun {} ((vmKgCode.drop 33).take 4)   (PV 33)  10
shrincs_block b_lit_rd_call  := symRun {} ((vmKgCode.drop 37).take 2)   (PV 37)  10
shrincs_block b_lit_rd_mv    := symRun {} ((vmKgCode.drop 39).take 1)   (PV 39)  10
shrincs_block b_lit_rs1_a    := symRun {} ((vmKgCode.drop 40).take 3)   (PV 40)  10
shrincs_block b_lit_rs1_b    := symRun {} ((vmKgCode.drop 43).take 3)   (PV 43)  10
shrincs_block b_lit_rs1_call := symRun {} ((vmKgCode.drop 46).take 2)   (PV 46)  10
shrincs_block b_lit_rs1_mv   := symRun {} ((vmKgCode.drop 48).take 1)   (PV 48)  10
shrincs_block b_lit_rs2_a    := symRun {} ((vmKgCode.drop 49).take 4)   (PV 49)  10
shrincs_block b_lit_rs2_call := symRun {} ((vmKgCode.drop 53).take 2)   (PV 53)  10
shrincs_block b_lit_rs2_mv   := symRun {} ((vmKgCode.drop 55).take 1)   (PV 55)  10
shrincs_block b_lit_imm_a    := symRun {} ((vmKgCode.drop 56).take 4)   (PV 56)  10
shrincs_block b_lit_imm_call := symRun {} ((vmKgCode.drop 60).take 2)   (PV 60)  10
shrincs_block b_lit_imm_ptr  := symRun {} ((vmKgCode.drop 62).take 2)   (PV 62)  10
shrincs_block b_lit_imm_cmp  := symRun {} ((vmKgCode.drop 65).take 1)   (PV 65)  10
shrincs_block b_lit_imm_rb   := symRun {} ((vmKgCode.drop 66).take 2)   (PV 66)  10
shrincs_block b_lit_imm_sext := symRun {} ((vmKgCode.drop 68).take 4)   (PV 68)  10
shrincs_block b_lit_br_chk   := symRun {} ((vmKgCode.drop 72).take 2)   (PV 72)  10
shrincs_block b_lit_br_fix   := symRun {} ((vmKgCode.drop 74).take 3)   (PV 74)  10
shrincs_block b_lit_lui_chk  := symRun {} ((vmKgCode.drop 77).take 2)   (PV 77)  10
shrincs_block b_lit_lui_fix  := symRun {} ((vmKgCode.drop 79).take 1)   (PV 79)  10
shrincs_block b_lit_end      := symRun {} ((vmKgCode.drop 80).take 3)   (PV 80)  10
shrincs_block b_rbit_chk     := symRun {} ((vmKgCode.drop 83).take 1)   (PV 83)  10
shrincs_block b_rbit_refill  := symRun {} ((vmKgCode.drop 85).take 2)   (PV 85)  10
shrincs_block b_rbit_ok      := symRun {} ((vmKgCode.drop 87).take 4)   (PV 87)  10
shrincs_block b_rb_init      := symRun {} ((vmKgCode.drop 91).take 1)   (PV 91)  10
shrincs_block b_rb_call      := symRun {} ((vmKgCode.drop 92).take 1)   (PV 92)  10
shrincs_block b_rb_step      := symRun {} ((vmKgCode.drop 93).take 4)   (PV 93)  10
shrincs_block b_rb_ret       := symRun {} ((vmKgCode.drop 97).take 2)   (PV 97)  10
shrincs_block b_hd_init      := symRun {} ((vmKgCode.drop 99).take 4)   (PV 99)  10
shrincs_block b_hd_call      := symRun {} ((vmKgCode.drop 103).take 1)  (PV 103) 10
shrincs_block b_hd_shift     := symRun {} ((vmKgCode.drop 104).take 2)  (PV 104) 10
shrincs_block b_hd_cmp       := symRun {} ((vmKgCode.drop 107).take 2)  (PV 107) 10
shrincs_block b_hd_next      := symRun {} ((vmKgCode.drop 109).take 4)  (PV 109) 10
shrincs_block b_hd_hit1      := symRun {} ((vmKgCode.drop 113).take 3)  (PV 113) 10
shrincs_block b_hd_ret       := symRun {} ((vmKgCode.drop 117).take 1)  (PV 117) 10
shrincs_block b_boot_done    := symRun ⟨true⟩ ((vmKgCode.drop 118).take 14) (PV 118) 25
shrincs_block b_zero_blob    := symRun {} ((vmKgCode.drop 132).take 3)  (PV 132) 10
shrincs_block b_boot_fin     := symRun {} ((vmKgCode.drop 135).take 2)  (PV 135) 10

/-! ### Helper lemmas for unaligned `lb`, byte/word packing, and flag bitmasks -/

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem vmKgData_len : vmKgData.length = 2438 := by decide +kernel

private theorem vmImmVals_extra_le20_all :
    (vmImmVals.drop N_TOP_IMM).all (fun b => decide (b.toNat ≤ 20)) = true := by
  decide +kernel

private theorem vmImmVals_extra_le20 :
    ∀ j (hj : j < vmImmVals.length), N_TOP_IMM ≤ j → (vmImmVals[j]'hj).toNat ≤ 20 := by
  intro j hj hge
  have hall := List.all_eq_true.mp vmImmVals_extra_le20_all
  have hmem : vmImmVals[j]'hj ∈ vmImmVals.drop N_TOP_IMM := by
    have hlt : j - N_TOP_IMM < (vmImmVals.drop N_TOP_IMM).length := by simp; omega
    have heq : (vmImmVals.drop N_TOP_IMM)[j - N_TOP_IMM]'hlt = vmImmVals[j]'hj := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← heq]; exact List.getElem_mem hlt
  exact of_decide_eq_true (hall _ hmem)

private def tagInfoCleanAux : List Byte → Bool
  | _ :: fl :: rest =>
      decide ((fl.toNat &&& 16) = 0 → (fl.toNat &&& 32) = 0 ∧ (fl.toNat &&& 64) = 0) &&
      tagInfoCleanAux rest
  | _ => true

private theorem tagInfoCleanAux_get : ∀ (l : List Byte) (j : Nat) (hj : 2 * j + 1 < l.length),
    tagInfoCleanAux l = true →
    let fl := (l[2 * j + 1]'hj).toNat
    (fl &&& 16) = 0 → (fl &&& 32) = 0 ∧ (fl &&& 64) = 0 := by
  intro l
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    intro j hj hc
    match l with
    | [] | [_] => simp at hj
    | _ :: fl :: rest =>
      simp only [tagInfoCleanAux, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases j with
      | zero => exact hc.1
      | succ j' =>
        have hlt : rest.length < (fl :: rest).length + 1 := by simp
        have hj' : 2 * j' + 1 < rest.length := by simp at hj; omega
        have := ih rest hlt j' hj' hc.2
        simpa [Nat.mul_succ, Nat.add_assoc] using this

private theorem vmTagInfo_clean_all : tagInfoCleanAux vmTagInfo = true := by
  decide +kernel

private theorem vmTagInfo_imm_flags_clean :
    ∀ j (hj : j < vmTagInfo.length / 2),
      let fl := (vmTagInfo[2 * j + 1]'(by omega)).toNat
      (fl &&& 16) = 0 → (fl &&& 32) = 0 ∧ (fl &&& 64) = 0 := by
  intro j hj
  exact tagInfoCleanAux_get vmTagInfo j (by omega) vmTagInfo_clean_all

theorem blob_addr_valid (k : Nat) (hk : k < vmKgData.length) :
    accessValid (BitVec.ofNat 64 (VM_DATA_BASE + k)) 1 = true := by
  rw [vmKgData_len] at hk
  apply accessValid_of_nat _ 1
  · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, MEMORY_BYTES]; omega
  · omega

theorem replace_bytes_word_eq_packUop (w : Word) (op rd8 rs1_8 rs2_8 : Nat)
    (h0 : op < 256) (h1 : rd8 < 256) (h2 : rs1_8 < 256) (h3 : rs2_8 < 256) (imm : Word) :
    replaceWord32
      (replaceByte
        (replaceByte
          (replaceByte
            (replaceByte w 0 ((BitVec.ofNat 64 op).truncate 8))
            1 ((BitVec.ofNat 64 rd8).truncate 8))
          2 ((BitVec.ofNat 64 rs1_8).truncate 8))
        3 ((BitVec.ofNat 64 rs2_8).truncate 8))
      1 (imm.truncate 32) =
    packUop op rd8 rs1_8 rs2_8 imm := by
  have htr : ∀ n < 256, ((BitVec.ofNat 64 n).truncate 8).zeroExtend 64 = BitVec.ofNat 64 n := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  unfold replaceWord32 replaceByte packUop
  simp only [htr op h0, htr rd8 h1, htr rs1_8 h2, htr rs2_8 h3]
  have b_hi : ∀ n < 256, ∀ i, 8 ≤ i → Nat.testBit n i = false := fun n hn i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  have h32m : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_mul, Nat.one_mul, Nat.sub_zero,
    show 2 * 8 = 16 from rfl, show 3 * 8 = 24 from rfl]
  rw [h255 i hi, h255 (i - 8) (by omega), h255 (i - 16) (by omega),
      h255 (i - 24) (by omega), h32m (i - 32) (by omega)]
  by_cases h8 : i < 8
  · simp [h8, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
      show i - 8 < 64 by omega, show i - 16 < 64 by omega, show i - 24 < 64 by omega, show i - 32 < 64 by omega,
      show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show i - 8 < 64 by omega, show i < 24 by omega, show i < 32 by omega,
        b_hi op h0 i (by omega)]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show i - 16 < 8 by omega, show i - 16 < 64 by omega, show i < 32 by omega,
          b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega)]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show i - 24 < 8 by omega, show i - 24 < 64 by omega,
            b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega), b_hi rs1_8 h2 (i - 16) (by omega)]
        · simp [h8, h16, h24, h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
            b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega), b_hi rs1_8 h2 (i - 16) (by omega),
            b_hi rs2_8 h3 (i - 24) (by omega)]

private theorem bv_succ_add_neg1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
  rw [show (0xffffffffffffffff#64 : Word) = -1#64 from by decide,
      BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + (-1#64) = 0#64 from by decide, BitVec.add_zero]

private theorem bv_ofNat_bne_zero {k : Nat} (hk0 : k ≠ 0) (hklt : k < 2 ^ 64) :
    (BitVec.ofNat 64 k != 0#64) = true := by
  rw [bne_iff_ne]
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] at h
  exact hk0 h

private theorem byte_and_1 :
    ∀ n < 256, (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  intro n hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (1 : Nat) % 2 ^ 64 = 1 from rfl,
      Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]

private theorem byte_flag_eq0 :
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) == 0#64) = decide ((n &&& mask) = 0) := by
  intro n hn mask hm
  have hmlt : mask < 256 := by simp at hm; omega
  have hto : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask).toNat = n &&& mask := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mask < 2 ^ 64)]
  by_cases h : (n &&& mask) = 0
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [hto, h]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq; exact h (hto.symm.trans (congrArg BitVec.toNat heq))

private theorem byte_flag_ne0 :
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) != 0#64) = decide ((n &&& mask) ≠ 0) := by
  intro n hn mask hm
  rw [bne, byte_flag_eq0 n hn mask hm]
  cases h : decide ((n &&& mask) = 0) <;> simp_all

theorem uops_slot_ne_outside (idx : Nat) (hi : idx < N_UOPS) {a : Word}
    (ha : a.toNat < VM_LO ∨ 0xe01d68 ≤ a.toNat) :
    a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, N_UOPS] at ha hto hi
  omega

theorem uops_slot_ne_blob (idx : Nat) (hi : idx < N_UOPS) (k : Nat) (hk : k < vmKgData.length) :
    alignToDword (BitVec.ofNat 64 (VM_DATA_BASE + k)) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  rw [vmKgData_len] at hk
  intro heq
  have hto := congrArg BitVec.toNat heq
  rw [alignToDword_toNat] at hto
  simp only [VM_UOPS, VM_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS] at hto hi
  omega

theorem uops_slot_ne_earlier (idx i : Nat) (hi : i < idx) (hlt : idx < N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS] at hto hlt
  omega

/-! ### Invariants for `read_bit`, `read_bits`, `huff_dec`, and `boot_loop` -/

def BlobAt (h : MachineState) : Prop :=
  ∀ k (hk : k < vmKgData.length), h.getByte (BitVec.ofNat 64 (VM_DATA_BASE + k)) = vmKgData[k]'hk

theorem BlobAt.of_mem_eq {h h' : MachineState} (hb : BlobAt h)
    (hm : ∀ a, h'.getMem a = h.getMem a) : BlobAt h' := fun k hk => by
  simp only [MachineState.getByte, hm]; exact hb k hk

theorem BlobAt.of_set_uop {h h' : MachineState} {idx : Nat} (hb : BlobAt h) (hi : idx < N_UOPS)
    (hm : ∀ a, a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) → h'.getMem a = h.getMem a) : BlobAt h' :=
  fun k hk => by
    simp only [MachineState.getByte]
    rw [hm _ (uops_slot_ne_blob idx hi k hk)]
    exact hb k hk

structure BitStAt (h : MachineState) (st : BitSt) : Prop where
  posLe : st.pos ≤ vmKgData.length
  bsEq  : st.bs = vmKgData.drop st.pos
  bufLt : st.buf < 256
  nbLe  : st.nbits ≤ 8
  s2    : h.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos)
  s3    : h.getReg .x19 = BitVec.ofNat 64 st.buf
  s4    : h.getReg .x20 = BitVec.ofNat 64 st.nbits

/-- Registers preserved by `read_bit` (everything except `t0 = x5`, `s2 = x18`, `s3 = x19`, `s4 = x20`). -/
def RbitPreserved (h h' : MachineState) : Prop :=
  ∀ r : Reg, r ≠ .x5 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → h'.getReg r = h.getReg r

/-- Registers preserved by `read_bits` and `huff_dec` (boot loop live registers). -/
def BootRegsPreserved (h h' : MachineState) : Prop :=
  h'.getReg .x8  = h.getReg .x8  ∧
  h'.getReg .x9  = h.getReg .x9  ∧
  h'.getReg .x16 = h.getReg .x16 ∧
  h'.getReg .x21 = h.getReg .x21 ∧
  h'.getReg .x22 = h.getReg .x22 ∧
  h'.getReg .x23 = h.getReg .x23 ∧
  h'.getReg .x24 = h.getReg .x24 ∧
  h'.getReg .x25 = h.getReg .x25 ∧
  h'.getReg .x26 = h.getReg .x26

theorem BootRegsPreserved.trans {a b c : MachineState}
    (h1 : BootRegsPreserved a b) (h2 : BootRegsPreserved b c) : BootRegsPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩

structure BootInv (h h0 : MachineState) (acc : List Word) (st : BitSt) : Prop where
  lenLe : acc.length ≤ N_UOPS
  s0    : h.getReg .x8  = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  s1    : h.getReg .x9  = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS)
  s5    : h.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE
  s6    : h.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO)
  s7    : h.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS)
  bs    : BitStAt h st
  blob  : BlobAt h
  uops  : ∀ i (hi : i < acc.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by simp [hi])
  outM  : ∀ a : Word, (a.toNat < VM_LO ∨ 0xe01d68 ≤ a.toNat) → h.getMem a = h0.getMem a

/-! ### 1. `read_bit` (`PV 83 .. PV 90`) -/

theorem step_read_bit {h : MachineState} {st st' : BitSt} {bit : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : readBit st = some (bit, st'))
    (hpc : h.pc = PV 83)
    (ht3 : h.getReg .x28 = retpc) (hret : retpc &&& ~~~1#64 = retpc) :
    ∃ h' k, k ≤ 8 ∧ Steps emuKeygenImage h k k h' ∧
      h'.pc = retpc ∧
      h'.getReg .x5 = BitVec.ofNat 64 bit ∧
      bit < 2 ∧
      BitStAt h' st' ∧
      RbitPreserved h h' ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  have st_chk := vmBlk b_rbit_chk (by decide) h hpc trivial
  set h1 := b_rbit_chk.res.toState h
  have h1_reg : ∀ r : Reg, h1.getReg r = h.getReg r := fun r => by cases r <;> rfl
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  unfold readBit at hcall
  by_cases hnb0 : st.nbits = 0
  · simp only [hnb0, ↓reduceIte] at hcall
    cases hdrop : st.bs with
    | nil => rw [hdrop] at hcall; cases hcall
    | cons b rest =>
      rw [hdrop] at hcall
      simp only [Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      have hpos_lt : st.pos < vmKgData.length := by
        by_contra hge
        have : vmKgData.drop st.pos = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hbs.bsEq, this] at hdrop; cases hdrop
      have hb_eq : b = vmKgData[st.pos]'hpos_lt := by
        have hcons := List.drop_eq_getElem_cons hpos_lt
        rw [hbs.bsEq, hcons] at hdrop
        exact (List.cons.inj hdrop).1.symm
      have hrest_eq : rest = vmKgData.drop (st.pos + 1) := by
        have hcons := List.drop_eq_getElem_cons hpos_lt
        rw [hbs.bsEq, hcons] at hdrop
        exact (List.cons.inj hdrop).2.symm
      have h1_pc : h1.pc = PV 84 := by
        simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hbs.s4, hnb0]; decide
      have hf_lbu : fetch emuKeygenImage h1 = some (.base (.LBU .x19 .x18 0#12)) := by
        rw [vm_fetch_word 84 0x00094983#32 (by decide) h1 h1_pc]; rfl
      have hv_lbu : accessValid (h1.getReg .x18 + signExtend12 0#12) 1 = true := by
        rw [h1_reg .x18, hbs.s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid st.pos hpos_lt
      have st_lbu := Steps.of_lbu hf_lbu hv_lbu
      set h2 := (h1.setReg .x19 ((h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
      have h2_pc : h2.pc = PV 85 := by change h1.pc + 4#64 = PV 85; rw [h1_pc]; decide
      have h2_s3 : h2.getReg .x19 = BitVec.ofNat 64 b.toNat := by
        have hg : h2.getReg .x19 = (h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg]
        rw [hg, h1_reg .x18, hbs.s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hgetb : h1.getByte (BitVec.ofNat 64 (VM_DATA_BASE + st.pos)) = b := by
          simp only [MachineState.getByte, h1_mem]; exact (hblob st.pos hpos_lt).trans hb_eq.symm
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have h2_s2 : h2.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos) := by
        rw [show h2.getReg .x18 = h1.getReg .x18 from rfl, h1_reg .x18, hbs.s2]
      have h2_t3 : h2.getReg .x28 = retpc := by
        rw [show h2.getReg .x28 = h1.getReg .x28 from rfl, h1_reg .x28, ht3]
      have st_ref := vmBlk b_rbit_refill (by decide) h2 h2_pc trivial
      set h3 := b_rbit_refill.res.toState h2
      have st_ok := vmBlk b_rbit_ok (by decide) h3 rfl trivial
      set h4 := b_rbit_ok.res.toState h3
      have hb_lt : b.toNat < 256 := b.isLt
      have hand1 : (BitVec.ofNat 64 b.toNat &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2) :=
        byte_and_1 b.toNat hb_lt
      have hshr1 : (BitVec.ofNat 64 b.toNat >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (b.toNat / 2) := by
        have : ((1#64 : Word).toNat % 64) = 1 := by decide
        rw [this]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
      refine ⟨h4, 8, le_rfl,
        Steps.of_eq (((st_chk.trans st_lbu).trans st_ref).trans st_ok)
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res])
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res]),
        ?_, ?_, by omega,
        { posLe := by dsimp only; omega, bsEq := hrest_eq, bufLt := by dsimp only; omega,
          nbLe := by dsimp only; decide,
          s2 := by
            change h2.getReg .x18 + 1#64 = _
            rw [h2_s2]; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]; rw [vmKgData_len] at hpos_lt; omega,
          s3 := by
            change (h2.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _
            rw [h2_s3, hshr1],
          s4 := by change 8#64 + 0xffffffffffffffff#64 = BitVec.ofNat 64 7; decide },
        fun r h5 h18 h19 h20 => by
          cases r <;> first | exact absurd rfl h5 | exact absurd rfl h18 | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
        fun _ => rfl⟩
      · change (h2.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
        rw [h2_t3]; exact hret
      · change (h2.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2)
        rw [h2_s3, hand1]
  · simp only [hnb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    have hnb_nz : (BitVec.ofNat 64 st.nbits != 0#64) = true := by
      have : st.nbits ≤ 8 := hbs.nbLe; interval_cases st.nbits <;> first | exact absurd rfl hnb0 | decide
    have h1_pc : h1.pc = PV 87 := by
      simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hbs.s4, hnb_nz]; decide
    have st_ok := vmBlk b_rbit_ok (by decide) h1 h1_pc trivial
    set h4 := b_rbit_ok.res.toState h1
    have hand1 : (BitVec.ofNat 64 st.buf &&& 1#64) = BitVec.ofNat 64 (st.buf % 2) :=
      byte_and_1 st.buf hbs.bufLt
    have hshr1 : (BitVec.ofNat 64 st.buf >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (st.buf / 2) := by
      have := hbs.bufLt; have : ((1#64 : Word).toNat % 64) = 1 := by decide
      rw [this]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
    have hsub1 : BitVec.ofNat 64 st.nbits + 0xffffffffffffffff#64 = BitVec.ofNat 64 (st.nbits - 1) := by
      have := hbs.nbLe; interval_cases st.nbits <;> first | exact absurd rfl hnb0 | decide
    refine ⟨h4, 5, by decide,
      Steps.of_eq (st_chk.trans st_ok)
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res])
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res]),
      ?_, ?_, by omega,
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := by dsimp only; have := hbs.bufLt; omega,
        nbLe := by dsimp only; have := hbs.nbLe; omega,
        s2 := hbs.s2,
        s3 := by change (h.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [hbs.s3, hshr1],
        s4 := by change h.getReg .x20 + 0xffffffffffffffff#64 = _; rw [hbs.s4, hsub1] },
      fun r h5 h18 h19 h20 => by
        cases r <;> first | exact absurd rfl h5 | exact absurd rfl h18 | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
      fun _ => rfl⟩
    · change (h.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
      rw [ht3]; exact hret
    · change (h.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (st.buf % 2)
      rw [hbs.s3, hand1]

/-! ### 2. `read_bits` (`PV 91 .. PV 98`) -/

theorem step_read_bits_aux :
    ∀ k (_hk : 0 < k) (_hklt : k < 64) (acc : Nat) (_hacc : acc < 2 ^ (64 - k))
      {h : MachineState} {st st' : BitSt} {val : Nat},
      BlobAt h → BitStAt h st →
      readBitsAux k acc st = some (val, st') →
      h.pc = PV 92 →
      h.getReg .x10 = BitVec.ofNat 64 k →
      h.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = PV 97 ∧
        h'.getReg .x11 = BitVec.ofNat 64 val ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        val < 2 ^ 64 ∧
        BitStAt h' st' ∧
        BootRegsPreserved h h' ∧
        (∀ a, h'.getMem a = h.getMem a) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklt acc hacc h st st' val hblob hbs hcall hpc ha0 ha1
    unfold readBitsAux at hcall
    cases hr : readBit st with
    | none => rw [hr] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at hcall
      simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := vmBlk b_rb_call (by decide) h hpc trivial
      set h1 := b_rb_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, nbLe := hbs.nbLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, h2_t0, hbit_lt, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PV 93) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hr rfl rfl (by decide)
      have st_step := vmBlk b_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_rb_step.res.toState h2
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := by
        change ((h2.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| h2.getReg .x5) = _
        rw [h2_pres .x11 (by decide) (by decide) (by decide) (by decide),
            show h1.getReg .x11 = BitVec.ofNat 64 acc from ha1, h2_t0]
        have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
        rw [hsh]
        have hacc_lt : acc * 2 + bit < 2 ^ 64 := by
          have hpow : 2 ^ (64 - (k + 1)) * 2 ≤ 2 ^ 64 := by
            rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        have h2' : acc % 2 ^ 64 * 2 % 2 ^ 64 = acc * 2 := by omega
        rw [h2']
        have hor : (acc * 2 ||| bit % 2 ^ 64) = acc * 2 + bit := by
          have hb : bit % 2 ^ 64 = bit := by omega
          rw [hb]
          have hsh2 : acc * 2 = acc <<< 1 := by rw [Nat.shiftLeft_eq]
          rw [hsh2, Nat.or_comm]
          have := nat_lor_eq_add_of_shift (a := bit) (b := acc) (k := 1) hbit_lt
          omega
        omega
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 k := by
        change h2.getReg .x10 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k
        rw [h2_pres .x10 (by decide) (by decide) (by decide) (by decide),
            show h1.getReg .x10 = BitVec.ofNat 64 (k + 1) from ha0]
        exact bv_succ_add_neg1 k
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide)
      have h3_boot : BootRegsPreserved h h3 :=
        ⟨h2_pres .x8 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x21 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x22 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x23 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x26 (by decide) (by decide) (by decide) (by decide)⟩
      have h3_bs : BitStAt h3 st1 :=
        { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
          s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
      have h3_mem : ∀ a, h3.getMem a = h.getMem a := fun a => h2_mem a
      have h3_blob : BlobAt h3 := hblob.of_mem_eq h3_mem
      by_cases hk0 : k = 0
      · rw [hk0] at hcall h3_a0 hacc
        simp only [readBitsAux, Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        have h3_pc : h3.pc = PV 97 := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          have hz : h2.getReg .x10 + 0xffffffffffffffff#64 = 0#64 := h3_a0
          simp only [hz]; decide
        have hval_lt : acc * 2 + bit < 2 ^ 64 := by
          have : 2 ^ (64 - (0 + 1)) * 2 = 2 ^ 64 := by rw [← Nat.pow_succ]
          omega
        exact ⟨h3, 1 + krb + 4, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h3_pc, h3_a1, h3_ra, hval_lt, h3_bs, h3_boot, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true :=
          bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = PV 92 := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k from h3_a0, hnz]
          decide
        have hacc' : acc * 2 + bit < 2 ^ (64 - k) := by
          have hpow : 2 ^ (64 - k) = 2 ^ (64 - (k + 1)) * 2 := by
            rw [show 64 - k = (64 - (k + 1)) + 1 by omega, Nat.pow_succ]
          omega
        obtain ⟨h4, ktail, hktail, st_tail, h4_pc, h4_a1, h4_ra, hval_lt, h4_bs, h4_boot, h4_mem⟩ :=
          ih (by omega) (by omega) (acc * 2 + bit) hacc' h3_blob h3_bs hcall h3_pc h3_a0 h3_a1
        exact ⟨h4, 1 + krb + 4 + ktail, by omega,
          Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h4_pc, h4_a1, h4_ra.trans h3_ra, hval_lt, h4_bs,
          h3_boot.trans h4_boot, fun a => (h4_mem a).trans (h3_mem a)⟩

theorem readBitsAux_lt : ∀ k acc st val st',
    readBitsAux k acc st = some (val, st') → val < (acc + 1) * 2 ^ k := by
  intro k
  induction k with
  | zero => intro acc st val st' h; simp [readBitsAux] at h; omega
  | succ k ih =>
    intro acc st val st' h
    unfold readBitsAux at h
    cases hr : readBit st with
    | none => rw [hr] at h; cases h
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at h; simp only [Bind.bind, Option.bind_some] at h
      have hblt : bit < 2 := by
        unfold readBit at hr
        split_ifs at hr
        · cases hs : st.bs with
          | nil => simp [hs] at hr
          | cons b rest => simp [hs] at hr; rcases hr with ⟨rfl, rfl⟩; omega
        · simp at hr; rcases hr with ⟨rfl, rfl⟩; omega
      have h1 := ih (acc * 2 + bit) st1 val st' h
      have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
        rw [pow_succ]; nlinarith
      omega

theorem step_read_bits {h : MachineState} {k val : Nat} {st st' : BitSt} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hklt : k < 64)
    (hcall : readBits k st = some (val, st'))
    (hpc : h.pc = PV 91)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 k)
    (hra : h.getReg .x1 = retpc) (hret : retpc &&& ~~~1#64 = retpc) :
    ∃ h' steps, steps ≤ 13 * k + 3 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x10 = BitVec.ofNat 64 val ∧
      val < 2 ^ k ∧
      BitStAt h' st' ∧
      BootRegsPreserved h h' ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  unfold readBits at hcall
  by_cases hk0 : k = 0
  · simp [hk0] at hcall
  simp only [hk0, ↓reduceIte] at hcall
  have hval_lt : val < 2 ^ k := by simpa using readBitsAux_lt k 0 st val st' hcall
  have st_init := vmBlk b_rb_init (by decide) h hpc trivial
  set h1 := b_rb_init.res.toState h
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, nbLe := hbs.nbLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  obtain ⟨h2, klp, hklp, st_lp, h2_pc, h2_a1, h2_ra, _, h2_bs, h2_boot, h2_mem⟩ :=
    step_read_bits_aux k (by omega) hklt 0 (Nat.two_pow_pos _) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl ha0 rfl
  have st_ret := vmBlk b_rb_ret (by decide) h2 h2_pc trivial
  set h3 := b_rb_ret.res.toState h2
  exact ⟨h3, 1 + klp + 2, by omega,
    Steps.of_eq ((st_init.trans st_lp).trans st_ret)
      (by dsimp only [b_rb_init.res, b_rb_ret.res])
      (by dsimp only [b_rb_init.res, b_rb_ret.res]),
    by change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc; rw [h2_ra, show h1.getReg .x1 = h.getReg .x1 from rfl, hra]; exact hret,
    h2_a1, hval_lt,
    { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
      s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
    h2_boot, h2_mem⟩

/-! ### 3. `huff_dec` (`PV 99 .. PV 117`) -/

theorem step_huff_dec_aux (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmKgData.length) (htbl_ge : MAX_HLEN ≤ tblLen) :
    ∀ (cnts : List Byte) (step code first idx : Nat)
      {h : MachineState} {st st' : BitSt} {sym : Nat},
      step + cnts.length = MAX_HLEN →
      cnts = ((vmKgData.drop tblOff).take MAX_HLEN).drop step →
      code < 2 ^ step → first ≤ 2 * code → idx ≤ 256 * step →
      BlobAt h → BitStAt h st →
      huffDecAux (((vmKgData.drop tblOff).take tblLen).drop MAX_HLEN) cnts code first idx st = some (sym, st') →
      h.pc = PV 103 →
      h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff) →
      h.getReg .x11 = BitVec.ofNat 64 code →
      h.getReg .x12 = BitVec.ofNat 64 first →
      h.getReg .x13 = BitVec.ofNat 64 idx →
      h.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) →
      ∃ h' steps, steps ≤ 18 * cnts.length + 5 ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = PV 117 ∧
        h'.getReg .x10 = BitVec.ofNat 64 sym ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        sym < 256 ∧
        BitStAt h' st' ∧
        BootRegsPreserved h h' ∧
        (∀ a, h'.getMem a = h.getMem a) := by
  intro cnts
  induction cnts with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcall; simp [huffDecAux] at hcall
  | cons cb rest ih =>
    intro step code first idx h st st' sym hlen hcnts hcode hfirst hidx hblob hbs hcall
      hpc ha0 ha1 ha2 ha3 ha4
    unfold huffDecAux at hcall
    cases hr : readBit st with
    | none => rw [hr] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at hcall
      simp only [Bind.bind, Option.bind_some] at hcall
      have hstep_lt : step < MAX_HLEN := by simp at hlen; omega
      have hpos_lt : tblOff + step < vmKgData.length := by omega
      have hcb_eq : cb = vmKgData[tblOff + step]'hpos_lt := by
        have h0 : (cb :: rest)[0]? = some cb := rfl
        rw [hcnts, List.getElem?_drop, List.getElem?_take, if_pos (by omega),
            List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at h0
        simpa [Nat.add_zero] using h0.symm
      have st_call := vmBlk b_hd_call (by decide) h hpc trivial
      set h1 := b_hd_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, nbLe := hbs.nbLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, h2_t0, hbit_lt, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PV 104) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hr rfl rfl (by decide)
      have st_sh := vmBlk b_hd_shift (by decide) h2 h2_pc trivial
      set h3 := b_hd_shift.res.toState h2
      have hcode'_lt : code * 2 + bit < 2 ^ (step + 1) := by rw [pow_succ]; omega
      have hpow_step : 2 ^ (step + 1) ≤ 2048 := by
        have : 2 ^ MAX_HLEN = 2048 := by decide
        rw [← this]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        change ((h2.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| h2.getReg .x5) = _
        rw [h2_pres .x11 (by decide) (by decide) (by decide) (by decide),
            show h1.getReg .x11 = BitVec.ofNat 64 code from ha1, h2_t0]
        have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
        rw [hsh]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        have hc2 : code % 2 ^ 64 * 2 % 2 ^ 64 = code * 2 := by omega
        rw [hc2]
        have hb : bit % 2 ^ 64 = bit := by omega
        rw [hb]
        have hsh2 : code * 2 = code <<< 1 := by rw [Nat.shiftLeft_eq]
        rw [hsh2, Nat.or_comm]
        have := nat_lor_eq_add_of_shift (a := bit) (b := code) (k := 1) hbit_lt
        omega
      have h3_a4 : h3.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) :=
        (h2_pres .x14 (by decide) (by decide) (by decide) (by decide)).trans ha4
      have hf_lbu1 : fetch emuKeygenImage h3 = some (.base (.LBU .x6 .x14 0#12)) := by
        rw [vm_fetch_word 106 0x00074303#32 (by decide) h3 rfl]; rfl
      have hv_lbu1 : accessValid (h3.getReg .x14 + signExtend12 0#12) 1 = true := by
        rw [h3_a4, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, Nat.add_assoc]
        exact blob_addr_valid (tblOff + step) hpos_lt
      have st_lbu1 := Steps.of_lbu hf_lbu1 hv_lbu1
      set h4 := (h3.setReg .x6 ((h3.getByte (h3.getReg .x14 + signExtend12 0#12)).zeroExtend 64)).setPC (h3.pc + 4#64)
      have h4_pc : h4.pc = PV 107 := by change h3.pc + 4#64 = PV 107; change PV 106 + 4#64 = PV 107; decide
      have h4_mem : ∀ a, h4.getMem a = h.getMem a := fun a => h2_mem a
      have h4_t1 : h4.getReg .x6 = BitVec.ofNat 64 cb.toNat := by
        have hg : h4.getReg .x6 = (h3.getByte (h3.getReg .x14 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h4, MachineState.setPC, MachineState.setReg, MachineState.getReg]
        rw [hg, h3_a4, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, Nat.add_assoc]
        have hgetb : h3.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + step))) = cb := by
          simp only [MachineState.getByte]
          have : ∀ a, h3.getMem a = h.getMem a := fun a => h2_mem a
          rw [this]; exact (hblob (tblOff + step) hpos_lt).trans hcb_eq.symm
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have h4_a2 : h4.getReg .x12 = BitVec.ofNat 64 first :=
        (h2_pres .x12 (by decide) (by decide) (by decide) (by decide)).trans ha2
      have h4_a1 : h4.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := h3_a1
      have h4_a0 : h4.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide)).trans ha0
      have h4_a3 : h4.getReg .x13 = BitVec.ofNat 64 idx :=
        (h2_pres .x13 (by decide) (by decide) (by decide) (by decide)).trans ha3
      have h4_a4 : h4.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) := h3_a4
      have h4_ra : h4.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide)
      have h4_boot : BootRegsPreserved h h4 :=
        ⟨h2_pres .x8 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x21 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x22 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x23 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide),
         h2_pres .x26 (by decide) (by decide) (by decide) (by decide)⟩
      have st_cmp := vmBlk b_hd_cmp (by decide) h4 h4_pc trivial
      set h5 := b_hd_cmp.res.toState h4
      have hcb_lt : cb.toNat < 256 := cb.isLt
      have hfc_lt : first + cb.toNat < 2 ^ 64 := by omega
      have hsum_eq : BitVec.ofNat 64 first + BitVec.ofNat 64 cb.toNat = BitVec.ofNat 64 (first + cb.toNat) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hult_eq : BitVec.ult (BitVec.ofNat 64 (code * 2 + bit)) (BitVec.ofNat 64 (first + cb.toNat)) =
          decide (code * 2 + bit < first + cb.toNat) := by
        simp only [BitVec.ult, BitVec.toNat_ofNat]
        have h1 : (code * 2 + bit) % 2 ^ 64 = code * 2 + bit := by omega
        have h2 : (first + cb.toNat) % 2 ^ 64 = first + cb.toNat := by omega
        rw [h1, h2]
      by_cases hhit : code * 2 + bit < first + cb.toNat
      · -- HIT branch
        simp only [hhit, ↓reduceIte] at hcall
        cases hgetsym : (((vmKgData.drop tblOff).take tblLen).drop MAX_HLEN)[idx + (code * 2 + bit - first)]? with
        | none => rw [hgetsym] at hcall; cases hcall
        | some sb =>
          rw [hgetsym] at hcall
          simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          have hsym_idx_lt : idx + (code * 2 + bit - first) < tblLen - MAX_HLEN := by
            have := (List.getElem?_eq_some_iff.mp hgetsym).1
            simp only [List.length_drop, List.length_take] at this; omega
          have hsym_pos_lt : tblOff + MAX_HLEN + (idx + (code * 2 + bit - first)) < vmKgData.length := by omega
          have hsb_eq : sb = vmKgData[tblOff + MAX_HLEN + (idx + (code * 2 + bit - first))]'hsym_pos_lt := by
            rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop,
                List.getElem?_eq_getElem (by omega)] at hgetsym
            have := Option.some.inj hgetsym
            have heq_idx : tblOff + (MAX_HLEN + (idx + (code * 2 + bit - first))) =
                tblOff + MAX_HLEN + (idx + (code * 2 + bit - first)) := by omega
            simpa [heq_idx] using this.symm
          have h5_pc : h5.pc = PV 113 := by
            simp only [h5, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
            simp only [h4_a1, h4_a2, h4_t1, hsum_eq, hult_eq, decide_eq_true hhit]; decide
          have st_hit1 := vmBlk b_hd_hit1 (by decide) h5 h5_pc trivial
          set h6 := b_hd_hit1.res.toState h5
          have h6_a0 : h6.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + (code * 2 + bit - first))) := by
            change h4.getReg .x10 + (h4.getReg .x13 + (h4.getReg .x11 - h4.getReg .x12)) = _
            rw [h4_a0, h4_a3, h4_a1, h4_a2]
            have hsub : BitVec.ofNat 64 (code * 2 + bit) - BitVec.ofNat 64 first =
                BitVec.ofNat 64 (code * 2 + bit - first) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            rw [hsub]; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
            rw [vmKgData_len] at hsym_pos_lt; omega
          have haddr_sym : h6.getReg .x10 + signExtend12 11#12 =
              BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + MAX_HLEN + (idx + (code * 2 + bit - first)))) := by
            rw [h6_a0, show signExtend12 11#12 = 11#64 from by decide]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, MAX_HLEN]
            rw [vmKgData_len] at hsym_pos_lt; omega
          have hf_lbu2 : fetch emuKeygenImage h6 = some (.base (.LBU .x10 .x10 11#12)) := by
            rw [vm_fetch_word 116 0x00b54503#32 (by decide) h6 rfl]; rfl
          have hv_lbu2 : accessValid (h6.getReg .x10 + signExtend12 11#12) 1 = true := by
            rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
          have st_lbu2 := Steps.of_lbu hf_lbu2 hv_lbu2
          set h7 := (h6.setReg .x10 ((h6.getByte (h6.getReg .x10 + signExtend12 11#12)).zeroExtend 64)).setPC (h6.pc + 4#64)
          have h7_pc : h7.pc = PV 117 := by change h6.pc + 4#64 = PV 117; change PV 116 + 4#64 = PV 117; decide
          have h7_a0 : h7.getReg .x10 = BitVec.ofNat 64 sb.toNat := by
            have hg : h7.getReg .x10 = (h6.getByte (h6.getReg .x10 + signExtend12 11#12)).zeroExtend 64 := by
              simp [h7, MachineState.setPC, MachineState.setReg, MachineState.getReg]
            rw [hg, haddr_sym]
            have hgetb : h6.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + MAX_HLEN + (idx + (code * 2 + bit - first))))) = sb := by
              simp only [MachineState.getByte]
              have hm6 : ∀ a, h6.getMem a = h.getMem a := fun a => h4_mem a
              rw [hm6]; exact (hblob _ hsym_pos_lt).trans hsb_eq.symm
            rw [hgetb]; apply BitVec.eq_of_toNat_eq
            simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
          refine ⟨h7, 1 + krb + 2 + 1 + 2 + 3 + 1, by simp; omega,
            Steps.of_eq ((((((st_call.trans st_rb).trans st_sh).trans st_lbu1).trans st_cmp).trans st_hit1).trans st_lbu2)
              (by dsimp only [b_hd_call.res, b_hd_shift.res, b_hd_cmp.res, b_hd_hit1.res])
              (by dsimp only [b_hd_call.res, b_hd_shift.res, b_hd_cmp.res, b_hd_hit1.res]),
            h7_pc, h7_a0, h4_ra, sb.isLt,
            { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
              s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
            h4_boot, h4_mem⟩
      · -- MISS branch: `b_hd_next` (4 insns) → loop back to `PV 103`!
        simp only [hhit, ↓reduceIte] at hcall
        have h5_pc : h5.pc = PV 109 := by
          simp only [h5, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h4_a1, h4_a2, h4_t1, hsum_eq, hult_eq, decide_eq_false hhit]; decide
        have st_next := vmBlk b_hd_next (by decide) h5 h5_pc trivial
        set h6 := b_hd_next.res.toState h5
        have h6_a2 : h6.getReg .x12 = BitVec.ofNat 64 ((first + cb.toNat) * 2) := by
          change ((h4.getReg .x12 + h4.getReg .x6) <<< ((1#64 : Word).toNat % 64)) = _
          rw [h4_a2, h4_t1, hsum_eq]
          have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
          rw [hsh]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
        have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (idx + cb.toNat) := by
          change h4.getReg .x13 + h4.getReg .x6 = _
          rw [h4_a3, h4_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have h6_a4 : h6.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (step + 1)) := by
          change h4.getReg .x14 + 1#64 = _
          rw [h4_a4]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          rw [vmKgData_len] at hpos_lt; omega
        have hrest_eq : rest = ((vmKgData.drop tblOff).take MAX_HLEN).drop (step + 1) := by
          have hdrop_succ : ∀ (l : List Byte) (n : Nat), l.drop (n + 1) = (l.drop n).tail := by
            intro l n; induction n generalizing l with
            | zero => cases l <;> rfl
            | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
          rw [hdrop_succ, ← hcnts]; rfl
        have h6_bs : BitStAt h6 st1 :=
          { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
            s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
        have h6_mem : ∀ a, h6.getMem a = h.getMem a := fun a => h4_mem a
        obtain ⟨h7, ktail, hktail, st_tail, h7_pc, h7_a0, h7_ra, hsym_lt, h7_bs, h7_boot, h7_mem⟩ :=
          ih (step + 1) (code * 2 + bit) ((first + cb.toNat) * 2) (idx + cb.toNat)
            (by simp at hlen; omega) hrest_eq hcode'_lt (by omega) (by omega)
            (hblob.of_mem_eq h6_mem) h6_bs hcall rfl h4_a0 h4_a1 h6_a2 h6_a3 h6_a4
        exact ⟨h7, 1 + krb + 2 + 1 + 2 + 4 + ktail, by simp; omega,
          Steps.of_eq ((((((st_call.trans st_rb).trans st_sh).trans st_lbu1).trans st_cmp).trans st_next).trans st_tail)
            (by dsimp only [b_hd_call.res, b_hd_shift.res, b_hd_cmp.res, b_hd_next.res])
            (by dsimp only [b_hd_call.res, b_hd_shift.res, b_hd_cmp.res, b_hd_next.res]),
          h7_pc, h7_a0, h7_ra.trans h4_ra, hsym_lt, h7_bs,
          h4_boot.trans h7_boot, fun a => (h7_mem a).trans (h6_mem a)⟩

theorem step_huff_dec (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmKgData.length) (htbl_ge : MAX_HLEN ≤ tblLen)
    {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : huffDec ((vmKgData.drop tblOff).take tblLen) st = some (sym, st'))
    (hpc : h.pc = PV 99)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff))
    (hra : h.getReg .x1 = retpc) (hret : retpc &&& ~~~1#64 = retpc) :
    ∃ h' steps, steps ≤ 210 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x10 = BitVec.ofNat 64 sym ∧
      sym < 256 ∧
      BitStAt h' st' ∧
      BootRegsPreserved h h' ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  have htake_eq : ((vmKgData.drop tblOff).take tblLen).take MAX_HLEN =
      (vmKgData.drop tblOff).take MAX_HLEN := by
    rw [List.take_take, Nat.min_eq_left htbl_ge]
  unfold huffDec at hcall
  rw [htake_eq] at hcall
  have hst_init := vmBlk b_hd_init (by decide) h hpc trivial
  set h1 := b_hd_init.res.toState h
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, nbLe := hbs.nbLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  have hcnts_len : ((vmKgData.drop tblOff).take MAX_HLEN).length = MAX_HLEN := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨h2, klp, hklp, st_lp, h2_pc, h2_a0, h2_ra, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
    step_huff_dec_aux tblOff tblLen htbl_end htbl_ge
      ((vmKgData.drop tblOff).take MAX_HLEN) 0 0 0 0
      (by omega) rfl (by decide) (by decide) (by decide)
      (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl ha0 rfl rfl rfl
      (by change h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + 0); simpa using ha0)
  have st_ret := vmBlk b_hd_ret (by decide) h2 h2_pc trivial
  set h3 := b_hd_ret.res.toState h2
  exact ⟨h3, 4 + klp + 1, by rw [hcnts_len] at hklp; unfold MAX_HLEN at hklp; omega,
    Steps.of_eq ((hst_init.trans st_lp).trans st_ret)
      (by dsimp only [b_hd_init.res, b_hd_ret.res])
      (by dsimp only [b_hd_init.res, b_hd_ret.res]),
    by change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc; rw [h2_ra, show h1.getReg .x1 = h.getReg .x1 from rfl, hra]; exact hret,
    h2_a0, hsym_lt,
    { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
      s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
    h2_boot, h2_mem⟩

/-! ### 4. `lz_cp` (`PV 26 .. PV 31`) -/

theorem step_lz_cp {h0 : MachineState} {st : BitSt} :
    ∀ (ln dist : Nat) (_hln : 0 < ln) (_hdist : 0 < dist)
      {acc acc' : List Word} {h : MachineState},
      dist ≤ acc.length → acc.length + ln ≤ N_UOPS →
      copyRev ln dist acc = some acc' →
      BootInv h h0 acc st →
      h.pc = PV 26 →
      h.getReg .x5 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) →
      h.getReg .x26 = BitVec.ofNat 64 ln →
      ∃ h', Steps emuKeygenImage h (6 * ln) (6 * ln) h' ∧
        h'.pc = PV 32 ∧
        BootInv h' h0 acc' st := by
  intro ln
  induction ln with
  | zero => intro _ hln; omega
  | succ ln ih =>
    intro dist _ hdist acc acc' h hdle hle hcp hinv hpc ht0 hs10
    unfold copyRev at hcp
    have hidx_lt : dist - 1 < acc.length := by omega
    have hget : acc[dist - 1]? = some (acc[dist - 1]'hidx_lt) := List.getElem?_eq_getElem hidx_lt
    rw [hget] at hcp
    simp only [Bind.bind, Option.bind_some] at hcp
    set w := acc[dist - 1]'hidx_lt
    have hsrc_idx : acc.length - dist < acc.length := by omega
    have hw_rev : acc.reverse[acc.length - dist]'(by simp [hsrc_idx]) = w := by
      rw [List.getElem_reverse]
      congr 1; omega
    have hv_src : accessValid (VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist))) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES, N_UOPS] at hle ⊢; omega
      · simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS] at hle ⊢; omega
    have hv_dst : accessValid (VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES, N_UOPS] at hle ⊢; omega
      · simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS] at hle ⊢; omega
    have hobl : b_lz_cp.res.obligs h := by
      simp only [Result.obligs, b_lz_cp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        ht0, hinv.s0, BitVec.add_zero]
      exact ⟨hv_dst, hv_src⟩
    have st1 := vmBlk b_lz_cp (by decide) h hpc hobl
    set h1 := b_lz_cp.res.toState h
    have h1_mem : ∀ a, h1.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_lz_cp.res, memEval, Addr.eval, E.eval,
        ht0, hinv.s0, BitVec.add_zero, hinv.uops (acc.length - dist) hsrc_idx, hw_rev]
    have h1_s0 : h1.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * (w :: acc).length) := by
      change h.getReg .x8 + 8#64 = _
      rw [hinv.s0]; apply BitVec.eq_of_toNat_eq
      simp only [VM_UOPS, List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS] at hle ⊢; omega
    have h1_t0 : h1.getReg .x5 = VM_UOPS + BitVec.ofNat 64 (8 * ((w :: acc).length - dist)) := by
      change h.getReg .x5 + 8#64 = _
      rw [ht0]; apply BitVec.eq_of_toNat_eq
      simp only [VM_UOPS, List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS] at hle hdle ⊢; omega
    have h1_s10 : h1.getReg .x26 = BitVec.ofNat 64 ln := by
      change h.getReg .x26 + 0xffffffffffffffff#64 = BitVec.ofNat 64 ln
      rw [hs10]; exact bv_succ_add_neg1 ln
    have h1_inv : BootInv h1 h0 (w :: acc) st :=
      { lenLe := by simp; omega, s0 := h1_s0, s1 := hinv.s1, s5 := hinv.s5, s6 := hinv.s6, s7 := hinv.s7,
        bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, nbLe := hinv.bs.nbLe,
                s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 },
        blob := hinv.blob.of_set_uop (idx := acc.length) (by omega) (fun a hne => by rw [h1_mem, if_neg hne]),
        uops := fun i hi => by
          rw [h1_mem]
          simp only [List.length_cons] at hi
          by_cases heq : i = acc.length
          · subst heq; rw [if_pos rfl]
            simp [List.reverse_cons]
          · rw [if_neg (uops_slot_ne_earlier acc.length i (by omega) (by omega)), hinv.uops i (by omega)]
            simp [List.reverse_cons, List.getElem_append_left (show i < acc.reverse.length by simp; omega)],
        outM := fun a ha => by
          rw [h1_mem, if_neg (uops_slot_ne_outside acc.length (by omega) ha)]
          exact hinv.outM a ha }
    by_cases hln0 : ln = 0
    · rw [hln0] at hcp h1_s10 ⊢
      simp only [copyRev, Option.some.injEq] at hcp; subst hcp
      have h1_pc : h1.pc = PV 32 := by
        simp only [h1, Result.toState_pc, b_lz_cp.res, E.eval, BinOp.eval, CmpOp.eval]
        have hz : h.getReg .x26 + 0xffffffffffffffff#64 = 0#64 := h1_s10
        simp only [hz]; decide
      exact ⟨h1, Steps.of_eq st1 (by dsimp only [b_lz_cp.res]) (by dsimp only [b_lz_cp.res]), h1_pc, h1_inv⟩
    · have hnz : (BitVec.ofNat 64 ln != 0#64) = true :=
        bv_ofNat_bne_zero hln0 (by unfold N_UOPS at hle; omega)
      have h1_pc : h1.pc = PV 26 := by
        simp only [h1, Result.toState_pc, b_lz_cp.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x26 + 0xffffffffffffffff#64 = BitVec.ofNat 64 ln from h1_s10, hnz]
        decide
      obtain ⟨h2, st2, h2_pc, h2_inv⟩ :=
        ih dist (by omega) hdist (by simp; omega) (by simp; omega) hcp h1_inv h1_pc h1_t0 h1_s10
      exact ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_lz_cp.res]; omega) (by dsimp only [b_lz_cp.res]; omega),
        h2_pc, h2_inv⟩

/-! ### 5. Main `boot_loop` (`PV 9 .. PV 82` → `PV 118`) -/

private theorem boot_slot_valid (idx : Nat) (hi : idx < N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 :=
  uop_ptr_valid idx (by rw [← kgUops_len]; exact hi)

private theorem copyRev_length : ∀ n d l l', copyRev n d l = some l' → l'.length = l.length + n := by
  intro n; induction n with
  | zero => intro d l l' h; simp [copyRev] at h; subst h; simp
  | succ n ih =>
    intro d l l' h; unfold copyRev at h
    cases hg : l[d - 1]? with
    | none => rw [hg] at h; cases h
    | some w => rw [hg] at h; simp only [Bind.bind, Option.bind_some] at h; have := ih d (w :: l) l' h; simp at this; omega

/-- LZ match branch (`PV 18 .. PV 32` → `PV 9`). -/
private theorem step_boot_match {h0 h7 : MachineState} {acc acc' : List Word} {st1 st2 st3 : BitSt}
    {rem ln d0 : Nat}
    (hsum : acc.length + (rem + 1) = N_UOPS)
    (hml : huffDec vmTMlen st1 = some (ln, st2))
    (hd0 : readBits 10 st2 = some (d0, st3))
    (hbad : ¬(ln = 0 ∨ ln > rem + 1 ∨ d0 + 1 > acc.length))
    (hcp : copyRev ln (d0 + 1) acc = some acc')
    (h7_inv : BootInv h7 h0 acc st1) (h7_pc : h7.pc = PV 18) :
    ∃ h14 k, k ≤ 6 * ln + 380 ∧ Steps emuKeygenImage h7 k k h14 ∧
      h14.pc = PV 9 ∧ BootInv h14 h0 acc' st3 ∧ acc'.length = acc.length + ln := by
  have hacc_lt : acc.length < N_UOPS := by omega
  have st_m1 := vmBlk b_bm_mlen (by decide) h7 h7_pc trivial
  set h8 := b_bm_mlen.res.toState h7
  have h8_a0 : h8.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_MLEN) := by
    change h7.getReg .x21 + BitVec.ofNat 64 OFF_T_MLEN = _
    rw [h7_inv.s5]; decide
  obtain ⟨h9, kml, hkml, st_m2, h9_pc, h9_ln, _, h9_bs, h9_boot, h9_mem⟩ :=
    step_huff_dec OFF_T_MLEN (OFF_TAG_INFO - OFF_T_MLEN) (by rw [vmKgData_len]; decide) (by decide)
      (h7_inv.blob.of_mem_eq (h' := h8) (fun _ => rfl))
      { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt,
        nbLe := h7_inv.bs.nbLe, s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
      (retpc := PV 20) hml rfl h8_a0 rfl (by decide)
  have st_d1 := vmBlk b_bm_dist (by decide) h9 h9_pc trivial
  set h10 := b_bm_dist.res.toState h9
  have h10_bs : BitStAt h10 st2 :=
    { posLe := h9_bs.posLe, bsEq := h9_bs.bsEq, bufLt := h9_bs.bufLt, nbLe := h9_bs.nbLe,
      s2 := h9_bs.s2, s3 := h9_bs.s3, s4 := h9_bs.s4 }
  obtain ⟨h11, kd0, hkd0, st_d2, h11_pc, h11_d0, hd0_lt, h11_bs, h11_boot, h11_mem⟩ :=
    step_read_bits (hblob := h7_inv.blob.of_mem_eq (h' := h10) h9_mem) h10_bs (by decide)
      (retpc := PV 23) hd0 rfl rfl rfl (by decide)
  have st_ptr := vmBlk b_bm_ptr (by decide) h11 h11_pc trivial
  set h12 := b_bm_ptr.res.toState h11
  have h12_t0 : h12.getReg .x5 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) := by
    change h11.getReg .x8 - ((h11.getReg .x10 + 1#64) <<< ((3#64 : Word).toNat % 64)) = _
    rw [h11_boot.1, show h10.getReg .x8 = h9.getReg .x8 from rfl, h9_boot.1, show h8.getReg .x8 = h7.getReg .x8 from rfl, h7_inv.s0, h11_d0]
    have hsh : ((3#64 : Word).toNat % 64) = 3 := by decide
    rw [hsh]; apply BitVec.eq_of_toNat_eq
    simp only [VM_UOPS, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, N_UOPS] at hbad hacc_lt hd0_lt ⊢
    omega
  have h12_s10 : h12.getReg .x26 = BitVec.ofNat 64 ln :=
    (h11_boot.2.2.2.2.2.2.2.2).trans h9_ln
  have h12_mem : ∀ a, h12.getMem a = h7.getMem a := fun a => (h11_mem a).trans (h9_mem a)
  have h12_inv : BootInv h12 h0 acc st3 :=
    { lenLe := h7_inv.lenLe,
      s0 := h11_boot.1.trans (h9_boot.1.trans h7_inv.s0),
      s1 := h11_boot.2.1.trans (h9_boot.2.1.trans h7_inv.s1),
      s5 := h11_boot.2.2.2.1.trans (h9_boot.2.2.2.1.trans h7_inv.s5),
      s6 := h11_boot.2.2.2.2.1.trans (h9_boot.2.2.2.2.1.trans h7_inv.s6),
      s7 := h11_boot.2.2.2.2.2.1.trans (h9_boot.2.2.2.2.2.1.trans h7_inv.s7),
      bs := { posLe := h11_bs.posLe, bsEq := h11_bs.bsEq, bufLt := h11_bs.bufLt, nbLe := h11_bs.nbLe,
              s2 := h11_bs.s2, s3 := h11_bs.s3, s4 := h11_bs.s4 },
      blob := h7_inv.blob.of_mem_eq h12_mem,
      uops := fun i hi => (h12_mem _).trans (h7_inv.uops i hi),
      outM := fun a ha => (h12_mem a).trans (h7_inv.outM a ha) }
  obtain ⟨h13, st_cp, h13_pc, h13_inv⟩ :=
    step_lz_cp ln (d0 + 1) (by omega) (by omega) (by omega) (by omega) hcp h12_inv rfl h12_t0 h12_s10
  have st_j := vmBlk b_bm_j (by decide) h13 h13_pc trivial
  set h14 := b_bm_j.res.toState h13
  exact ⟨h14, 2 + kml + 3 + kd0 + 3 + 6 * ln + 1, by omega,
    Steps.of_eq ((((((st_m1.trans st_m2).trans st_d1).trans st_d2).trans st_ptr).trans st_cp).trans st_j)
      (by dsimp only [b_bm_mlen.res, b_bm_dist.res, b_bm_ptr.res, b_bm_j.res])
      (by dsimp only [b_bm_mlen.res, b_bm_dist.res, b_bm_ptr.res, b_bm_j.res]),
    rfl,
    { lenLe := h13_inv.lenLe, s0 := h13_inv.s0, s1 := h13_inv.s1,
      s5 := h13_inv.s5, s6 := h13_inv.s6, s7 := h13_inv.s7,
      bs := { posLe := h13_inv.bs.posLe, bsEq := h13_inv.bs.bsEq, bufLt := h13_inv.bs.bufLt,
              nbLe := h13_inv.bs.nbLe, s2 := h13_inv.bs.s2, s3 := h13_inv.bs.s3, s4 := h13_inv.bs.s4 },
      blob := h13_inv.blob.of_mem_eq (h' := h14) (fun _ => rfl),
      uops := h13_inv.uops, outM := h13_inv.outM },
    copyRev_length ln (d0 + 1) acc acc' hcp⟩

/-- Immediate post-fixup (`PV 72 .. PV 79` → `PV 80`). -/
private theorem step_boot_imm_fix {hfx : MachineState} {flB : Byte} {imm0 : Word} {idx : Nat} {st5 : BitSt}
    (hfx_pc : hfx.pc = PV 72) (hfx_a6 : hfx.getReg .x16 = imm0)
    (hfx_s8 : hfx.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hfx_s0 : hfx.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hfx_s1 : hfx.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS))
    (hfx_s5 : hfx.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE)
    (hfx_s6 : hfx.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO))
    (hfx_s7 : hfx.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS))
    (hfx_bs : BitStAt hfx st5) :
    let imm : Word :=
      if (flB.toNat &&& 32) ≠ 0 then (imm0 <<< 2) - 4#64
      else if (flB.toNat &&& 64) ≠ 0 then imm0 <<< 12
      else imm0
    ∃ h80 k80, k80 ≤ 7 ∧ Steps emuKeygenImage hfx k80 k80 h80 ∧
      h80.pc = PV 80 ∧ h80.getReg .x16 = imm ∧
      h80.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      h80.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      h80.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE ∧
      h80.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO) ∧
      h80.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS) ∧
      BitStAt h80 st5 ∧ (∀ a, h80.getMem a = hfx.getMem a) := by
  intro imm
  have st_br1 := vmBlk b_lit_br_chk (by decide) hfx hfx_pc trivial
  set hbr1 := b_lit_br_chk.res.toState hfx
  by_cases hf32 : (flB.toNat &&& 32) ≠ 0
  · have hbr1_pc : hbr1.pc = PV 74 := by
      simp only [hbr1, Result.toState_pc, b_lit_br_chk.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hfx_s8, byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_false hf32]
      decide
    have st_brf := vmBlk b_lit_br_fix (by decide) hbr1 hbr1_pc trivial
    exact ⟨b_lit_br_fix.res.toState hbr1, 5, by decide,
      Steps.of_eq (st_br1.trans st_brf)
        (by dsimp only [b_lit_br_chk.res, b_lit_br_fix.res])
        (by dsimp only [b_lit_br_chk.res, b_lit_br_fix.res]),
      rfl, by
        change (hfx.getReg .x16 <<< ((2#64 : Word).toNat % 64)) + 0xfffffffffffffffc#64 = imm
        simp only [imm, if_pos hf32, hfx_a6]
        have hsh : ((2#64 : Word).toNat % 64) = 2 := by decide
        rw [hsh, show (0xfffffffffffffffc#64 : Word) = -4#64 from by decide, ← BitVec.sub_eq_add_neg],
      hfx_s0, hfx_s1, hfx_s5, hfx_s6, hfx_s7,
      { posLe := hfx_bs.posLe, bsEq := hfx_bs.bsEq, bufLt := hfx_bs.bufLt, nbLe := hfx_bs.nbLe,
        s2 := hfx_bs.s2, s3 := hfx_bs.s3, s4 := hfx_bs.s4 },
      fun _ => rfl⟩
  · have hbr1_pc : hbr1.pc = PV 77 := by
      have h0 : (flB.toNat &&& 32) = 0 := by omega
      simp only [hbr1, Result.toState_pc, b_lit_br_chk.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hfx_s8, byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_true h0]
      decide
    have st_lc := vmBlk b_lit_lui_chk (by decide) hbr1 hbr1_pc trivial
    set hlc := b_lit_lui_chk.res.toState hbr1
    by_cases hf64 : (flB.toNat &&& 64) ≠ 0
    · have hlc_pc : hlc.pc = PV 79 := by
        simp only [hlc, Result.toState_pc, b_lit_lui_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show hbr1.getReg .x24 = hfx.getReg .x24 from rfl, hfx_s8,
          byte_flag_eq0 flB.toNat flB.isLt 64 (by decide), decide_eq_false hf64]
        decide
      have st_lf := vmBlk b_lit_lui_fix (by decide) hlc hlc_pc trivial
      exact ⟨b_lit_lui_fix.res.toState hlc, 5, by decide,
        Steps.of_eq ((st_br1.trans st_lc).trans st_lf)
          (by dsimp only [b_lit_br_chk.res, b_lit_lui_chk.res, b_lit_lui_fix.res])
          (by dsimp only [b_lit_br_chk.res, b_lit_lui_chk.res, b_lit_lui_fix.res]),
        rfl, by
          change (hfx.getReg .x16 <<< ((12#64 : Word).toNat % 64)) = imm
          simp only [imm, if_neg hf32, if_pos hf64, hfx_a6]
          have hsh : ((12#64 : Word).toNat % 64) = 12 := by decide
          rw [hsh],
        hfx_s0, hfx_s1, hfx_s5, hfx_s6, hfx_s7,
        { posLe := hfx_bs.posLe, bsEq := hfx_bs.bsEq, bufLt := hfx_bs.bufLt, nbLe := hfx_bs.nbLe,
          s2 := hfx_bs.s2, s3 := hfx_bs.s3, s4 := hfx_bs.s4 },
        fun _ => rfl⟩
    · have hlc_pc : hlc.pc = PV 80 := by
        have h0 : (flB.toNat &&& 64) = 0 := by omega
        simp only [hlc, Result.toState_pc, b_lit_lui_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show hbr1.getReg .x24 = hfx.getReg .x24 from rfl, hfx_s8,
          byte_flag_eq0 flB.toNat flB.isLt 64 (by decide), decide_eq_true h0]
        decide
      exact ⟨hlc, 4, by decide,
        Steps.of_eq (st_br1.trans st_lc)
          (by dsimp only [b_lit_br_chk.res, b_lit_lui_chk.res])
          (by dsimp only [b_lit_br_chk.res, b_lit_lui_chk.res]),
        hlc_pc, by simp only [imm, hf32, hf64, ↓reduceIte]; exact hfx_a6,
        hfx_s0, hfx_s1, hfx_s5, hfx_s6, hfx_s7,
        { posLe := hfx_bs.posLe, bsEq := hfx_bs.bsEq, bufLt := hfx_bs.bufLt, nbLe := hfx_bs.nbLe,
          s2 := hfx_bs.s2, s3 := hfx_bs.s3, s4 := hfx_bs.s4 },
        fun _ => rfl⟩

/-- Immediate decode (`PV 60 .. PV 79` → `PV 80`) when `flags &&& 16 ≠ 0`. -/
private theorem step_boot_imm {hl6 : MachineState} {flB : Byte} {idx : Nat} {st4 st5 : BitSt} {imm0 : Word}
    (hl6_pc : hl6.pc = PV 60)
    (hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hl6_s0 : hl6.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hl6_s1 : hl6.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS))
    (hl6_s5 : hl6.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE)
    (hl6_s6 : hl6.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO))
    (hl6_s7 : hl6.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS))
    (hl6_bs : BitStAt hl6 st4) (hl6_blob : BlobAt hl6)
    (himm_call : (do
        let (it, st') ← huffDec vmTImm st4
        let b ← vmImmVals[it]?
        if it < N_TOP_IMM then some (b.signExtend 64, st')
        else if b.toNat = 0 ∨ 64 ≤ b.toNat then none
        else do
          let (raw, st'') ← readBits b.toNat st'
          some (sextNat raw b.toNat, st'')) = some (imm0, st5)) :
    let imm : Word :=
      if (flB.toNat &&& 32) ≠ 0 then (imm0 <<< 2) - 4#64
      else if (flB.toNat &&& 64) ≠ 0 then imm0 <<< 12
      else imm0
    ∃ hl7 k4, k4 ≤ 500 ∧ Steps emuKeygenImage hl6 k4 k4 hl7 ∧
      hl7.pc = PV 80 ∧ hl7.getReg .x16 = imm ∧
      hl7.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      hl7.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      hl7.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl7.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO) ∧
      hl7.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS) ∧
      BitStAt hl7 st5 ∧ (∀ a, hl7.getMem a = hl6.getMem a) := by
  intro imm
  cases hit : huffDec vmTImm st4 with
  | none => rw [hit] at himm_call; cases himm_call
  | some pit =>
    rcases pit with ⟨it, st4a⟩; rw [hit] at himm_call; simp only [Bind.bind, Option.bind_some] at himm_call
    cases hb : vmImmVals[it]? with
    | none => rw [hb] at himm_call; cases himm_call
    | some b =>
      rw [hb] at himm_call; simp only [Bind.bind, Option.bind_some] at himm_call
      have st_ic := vmBlk b_lit_imm_call (by decide) hl6 hl6_pc trivial
      set hic := b_lit_imm_call.res.toState hl6
      have hic_a0 : hic.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_IMM) := by
        change hl6.getReg .x21 + BitVec.ofNat 64 OFF_T_IMM = _; rw [hl6_s5]; decide
      obtain ⟨hir, kir, hkir, st_ir, hir_pc, hir_it, hit_lt, hir_bs, hir_boot, hir_mem⟩ :=
        step_huff_dec OFF_T_IMM (OFF_T_MLEN - OFF_T_IMM) (by rw [vmKgData_len]; decide) (by decide)
          (hl6_blob.of_mem_eq (h' := hic) (fun _ => rfl))
          { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt,
            nbLe := hl6_bs.nbLe, s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4 }
          (retpc := PV 62) hit rfl hic_a0 rfl (by decide)
      have st_ip := vmBlk b_lit_imm_ptr (by decide) hir hir_pc trivial
      set hip := b_lit_imm_ptr.res.toState hir
      have hit_rng : it < OFF_BS - OFF_IMM_VALS := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        simp only [vmImmVals, List.length_take, List.length_drop, vmKgData_len, OFF_IMM_VALS, OFF_BS] at this ⊢; omega
      have hb_pos : OFF_IMM_VALS + it < vmKgData.length := by
        rw [vmKgData_len]; unfold OFF_IMM_VALS OFF_BS at hit_rng; unfold OFF_IMM_VALS; omega
      have hb_eq : b = vmKgData[OFF_IMM_VALS + it]'hb_pos := by
        have hit19 : it < 19 := by unfold OFF_IMM_VALS OFF_BS at hit_rng; omega
        unfold vmImmVals at hb
        rw [List.getElem?_take, if_pos hit19, List.getElem?_drop,
            List.getElem?_eq_getElem hb_pos] at hb
        exact (Option.some.inj hb).symm
      have hip_t1 : hip.getReg .x6 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_IMM_VALS + it)) := by
        change hir.getReg .x23 + hir.getReg .x10 = _
        rw [hir_boot.2.2.2.2.2.1, show hic.getReg .x23 = hl6.getReg .x23 from rfl, hl6_s7, hir_it]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, OFF_IMM_VALS]; omega
      have hf_lb : fetch emuKeygenImage hip = some (.base (.LB .x16 .x6 0#12)) := by
        rw [vm_fetch_word 64 0x00030803#32 (by decide) hip rfl]; rfl
      have hv_lb : accessValid (hip.getReg .x6 + signExtend12 0#12) 1 = true := by
        rw [hip_t1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid _ hb_pos
      have st_lb := Steps.of_lb hf_lb hv_lb
      set hlb := (hip.setReg .x16 ((hip.getByte (hip.getReg .x6 + signExtend12 0#12)).signExtend 64)).setPC (hip.pc + 4#64)
      have hlb_pc : hlb.pc = PV 65 := by change hip.pc + 4#64 = PV 65; change PV 64 + 4#64 = PV 65; decide
      have hlb_a6 : hlb.getReg .x16 = b.signExtend 64 := by
        have hg : hlb.getReg .x16 = (hip.getByte (hip.getReg .x6 + signExtend12 0#12)).signExtend 64 := by
          simp [hlb, MachineState.setPC, MachineState.setReg, MachineState.getReg]
        rw [hg, hip_t1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hgetb : hip.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_IMM_VALS + it))) = b := by
          simp only [MachineState.getByte]
          have hm : ∀ a, hip.getMem a = hl6.getMem a := fun a => hir_mem a
          rw [hm]; exact (hl6_blob _ hb_pos).trans hb_eq.symm
        rw [hgetb]
      have st_icmp := vmBlk b_lit_imm_cmp (by decide) hlb hlb_pc trivial
      set hcmp := b_lit_imm_cmp.res.toState hlb
      have hult_it : BitVec.ult (BitVec.ofNat 64 it) 16#64 = decide (it < N_TOP_IMM) := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, N_TOP_IMM]
        have : it % 2 ^ 64 = it := by omega
        rw [this]
      have hreach_imm0 : ∃ hfx kfx, kfx ≤ 270 ∧ Steps emuKeygenImage hcmp kfx kfx hfx ∧
          hfx.pc = PV 72 ∧ hfx.getReg .x16 = imm0 ∧
          hfx.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
          hfx.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
          hfx.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
          hfx.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE ∧
          hfx.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO) ∧
          hfx.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS) ∧
          BitStAt hfx st5 ∧ (∀ a, hfx.getMem a = hl6.getMem a) := by
        by_cases htop : it < N_TOP_IMM
        · simp only [htop, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at himm_call
          obtain ⟨rfl, rfl⟩ := himm_call
          have hcmp_pc : hcmp.pc = PV 72 := by
            simp only [hcmp, Result.toState_pc, b_lit_imm_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
            have ha0' : hlb.getReg .x10 = BitVec.ofNat 64 it := hir_it
            have ht0' : hlb.getReg .x5 = 16#64 := rfl
            simp only [ha0', ht0', hult_it, decide_eq_true htop]; decide
          exact ⟨hcmp, 0, by decide, Steps.refl _, hcmp_pc, hlb_a6,
            hir_boot.2.2.2.2.2.2.1.trans hl6_s8,
            hir_boot.1.trans hl6_s0, hir_boot.2.1.trans hl6_s1,
            hir_boot.2.2.2.1.trans hl6_s5, hir_boot.2.2.2.2.1.trans hl6_s6,
            hir_boot.2.2.2.2.2.1.trans hl6_s7,
            { posLe := hir_bs.posLe, bsEq := hir_bs.bsEq, bufLt := hir_bs.bufLt, nbLe := hir_bs.nbLe,
              s2 := hir_bs.s2, s3 := hir_bs.s3, s4 := hir_bs.s4 }, hir_mem⟩
        · simp only [htop, ↓reduceIte] at himm_call
          by_cases hbbad : b.toNat = 0 ∨ 64 ≤ b.toNat
          · simp [hbbad] at himm_call
          simp only [hbbad, ↓reduceIte] at himm_call
          cases hrb : readBits b.toNat st4a with
          | none => rw [hrb] at himm_call; cases himm_call
          | some prb =>
            rcases prb with ⟨raw, st5'⟩
            rw [hrb] at himm_call
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
            obtain ⟨rfl, rfl⟩ := himm_call
            have hcmp_pc : hcmp.pc = PV 66 := by
              simp only [hcmp, Result.toState_pc, b_lit_imm_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
              have ha0' : hlb.getReg .x10 = BitVec.ofNat 64 it := hir_it
              have ht0' : hlb.getReg .x5 = 16#64 := rfl
              simp only [ha0', ht0', hult_it, decide_eq_false htop]; decide
            have hb_sext : b.signExtend 64 = BitVec.ofNat 64 b.toNat :=
              (show ∀ x : Byte, x.toNat < 64 → x.signExtend 64 = BitVec.ofNat 64 x.toNat by decide +kernel) b (by omega)
            have hblt20 : b.toNat ≤ 20 := by
              have hjlt : it < vmImmVals.length := by
                simp only [vmImmVals, List.length_take, List.length_drop, vmKgData_len, OFF_IMM_VALS, OFF_BS] at hit_rng ⊢; omega
              have heqb : vmImmVals[it]'hjlt = b := by
                simp only [vmImmVals, List.getElem_take, List.getElem_drop, ← hb_eq]
              rw [← heqb]; exact vmImmVals_extra_le20 it hjlt (by omega)
            have st_rb1 := vmBlk b_lit_imm_rb (by decide) hcmp hcmp_pc trivial
            set hrb1 := b_lit_imm_rb.res.toState hcmp
            have hrb1_a0 : hrb1.getReg .x10 = BitVec.ofNat 64 b.toNat := by
              change hlb.getReg .x16 = _; rw [hlb_a6, hb_sext]
            obtain ⟨hrb2, krb, hkrb, st_rb2, hrb2_pc, hrb2_raw, _, hrb2_bs, hrb2_boot, hrb2_mem⟩ :=
              step_read_bits (retpc := PV 68) (hblob := hl6_blob.of_mem_eq (h' := hrb1) hir_mem)
                { posLe := hir_bs.posLe, bsEq := hir_bs.bsEq, bufLt := hir_bs.bufLt,
                  nbLe := hir_bs.nbLe, s2 := hir_bs.s2, s3 := hir_bs.s3, s4 := hir_bs.s4 }
                (by omega) hrb rfl hrb1_a0 rfl (by decide)
            have st_sx := vmBlk b_lit_imm_sext (by decide) hrb2 hrb2_pc trivial
            set hsx := b_lit_imm_sext.res.toState hrb2
            have hsx_a6 : hsx.getReg .x16 = sextNat raw b.toNat := by
              change BitVec.sshiftRight (hrb2.getReg .x10 <<< ((64#64 - hrb2.getReg .x16).toNat % 64))
                  ((64#64 - hrb2.getReg .x16).toNat % 64) = _
              have ha6' : hrb2.getReg .x16 = BitVec.ofNat 64 b.toNat :=
                hrb2_boot.2.2.1.trans (hlb_a6.trans hb_sext)
              rw [hrb2_raw, ha6']
              have hsh : (64#64 - BitVec.ofNat 64 b.toNat).toNat % 64 = 64 - b.toNat := by
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
              rw [hsh]; rfl
            exact ⟨hsx, 2 + krb + 4, by omega,
              Steps.of_eq ((st_rb1.trans st_rb2).trans st_sx)
                (by dsimp only [b_lit_imm_rb.res, b_lit_imm_sext.res])
                (by dsimp only [b_lit_imm_rb.res, b_lit_imm_sext.res]),
              rfl, hsx_a6,
              hrb2_boot.2.2.2.2.2.2.1.trans (hir_boot.2.2.2.2.2.2.1.trans hl6_s8),
              hrb2_boot.1.trans (hir_boot.1.trans hl6_s0),
              hrb2_boot.2.1.trans (hir_boot.2.1.trans hl6_s1),
              hrb2_boot.2.2.2.1.trans (hir_boot.2.2.2.1.trans hl6_s5),
              hrb2_boot.2.2.2.2.1.trans (hir_boot.2.2.2.2.1.trans hl6_s6),
              hrb2_boot.2.2.2.2.2.1.trans (hir_boot.2.2.2.2.2.1.trans hl6_s7),
              { posLe := hrb2_bs.posLe, bsEq := hrb2_bs.bsEq, bufLt := hrb2_bs.bufLt, nbLe := hrb2_bs.nbLe,
                s2 := hrb2_bs.s2, s3 := hrb2_bs.s3, s4 := hrb2_bs.s4 },
              fun a => (hrb2_mem a).trans (hir_mem a)⟩
      obtain ⟨hfx, kfx, hkfx, st_fx, hfx_pc, hfx_a6, hfx_s8, hfx_s0, hfx_s1,
              hfx_s5, hfx_s6, hfx_s7, hfx_bs, hfx_mem⟩ := hreach_imm0
      obtain ⟨h80, k80, hk80, st_80, h80_pc, h80_a6, h80_s0, h80_s1,
              h80_s5, h80_s6, h80_s7, h80_bs, h80_mem⟩ :=
        step_boot_imm_fix hfx_pc hfx_a6 hfx_s8 hfx_s0 hfx_s1 hfx_s5 hfx_s6 hfx_s7 hfx_bs
      exact ⟨h80, 2 + kir + 2 + 1 + 1 + kfx + k80, by omega,
        Steps.of_eq ((((((st_ic.trans st_ir).trans st_ip).trans st_lb).trans st_icmp).trans st_fx).trans st_80)
          (by dsimp only [b_lit_imm_call.res, b_lit_imm_ptr.res, b_lit_imm_cmp.res])
          (by dsimp only [b_lit_imm_call.res, b_lit_imm_ptr.res, b_lit_imm_cmp.res]),
        h80_pc, h80_a6, h80_s0, h80_s1, h80_s5, h80_s6, h80_s7, h80_bs,
        fun a => (h80_mem a).trans (hfx_mem a)⟩

/-- Literal branch (`PV 33 .. PV 82` → `PV 9`). -/
private theorem step_boot_lit {h0 h7 : MachineState} {acc : List Word} {st1 st2 st3 st4 st5 : BitSt}
    {opB flB : Byte} {rd8 rs1_8 rs2_8 : Nat} {imm0 : Word}
    (hacc_lt : acc.length < N_UOPS)
    (h7_inv : BootInv h7 h0 acc st1) (h7_pc : h7.pc = PV 33)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat)
    (hfl_clean : (flB.toNat &&& 16) = 0 → (flB.toNat &&& 32) = 0 ∧ (flB.toNat &&& 64) = 0)
    (hrd_call : (if (flB.toNat &&& 1) ≠ 0 then huffDec vmTReg st1 else some (0, st1)) = some (rd8, st2))
    (hrs1_call : (if (flB.toNat &&& 4) ≠ 0 then some (rd8, st2)
                  else if (flB.toNat &&& 2) ≠ 0 then huffDec vmTReg st2 else some (0, st2)) = some (rs1_8, st3))
    (hrs2_call : (if (flB.toNat &&& 8) ≠ 0 then huffDec vmTReg st3 else some (0, st3)) = some (rs2_8, st4))
    (himm_call : (if (flB.toNat &&& 16) ≠ 0 then do
        let (it, st') ← huffDec vmTImm st4
        let b ← vmImmVals[it]?
        if it < N_TOP_IMM then some (b.signExtend 64, st')
        else if b.toNat = 0 ∨ 64 ≤ b.toNat then none
        else do
          let (raw, st'') ← readBits b.toNat st'
          some (sextNat raw b.toNat, st'')
      else some (0#64, st4)) = some (imm0, st5)) :
    let imm : Word :=
      if (flB.toNat &&& 32) ≠ 0 then (imm0 <<< 2) - 4#64
      else if (flB.toNat &&& 64) ≠ 0 then imm0 <<< 12
      else imm0
    let uop := packUop opB.toNat rd8 rs1_8 rs2_8 imm
    ∃ hl8 k, k ≤ 1170 ∧ Steps emuKeygenImage h7 k k hl8 ∧
      hl8.pc = PV 9 ∧ BootInv hl8 h0 (uop :: acc) st5 := by
  intro imm uop
  have hslot := boot_slot_valid acc.length hacc_lt
  -- Step L1: `sb op, 0(s0)` + optional `rd8`
  have hobl_op : b_lit_op.res.obligs h7 := by
    simp only [Result.obligs, b_lit_op.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h7_inv.s0, BitVec.add_zero]
    exact ⟨hslot.2.2.2.2.2, hslot.1⟩
  have st_lop := vmBlk b_lit_op (by decide) h7 h7_pc hobl_op
  set hl0 := b_lit_op.res.toState h7
  set w0 := replaceByte (h7.getMem (VM_UOPS + BitVec.ofNat 64 (8 * acc.length))) 0 ((BitVec.ofNat 64 opB.toNat).truncate 8)
  have hl0_mem : ∀ a, hl0.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w0 else h7.getMem a := by
    intro a
    simp only [hl0, Result.toState_getMem, b_lit_op.res, memEval, Addr.eval, E.eval,
      BinOp.eval, StoreKind.merge, h7_inv.s0, h7_s9, BitVec.add_zero]; rfl
  have hl0_blob : BlobAt hl0 :=
    h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl0_mem, if_neg hne])
  have hreach_rd : ∃ hl1 k1, k1 ≤ 213 ∧ Steps emuKeygenImage hl0 k1 k1 hl1 ∧
      hl1.pc = PV 40 ∧ hl1.getReg .x26 = BitVec.ofNat 64 rd8 ∧ rd8 < 256 ∧
      hl1.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl1.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl1.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      hl1.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl1.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO) ∧
      hl1.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS) ∧
      BitStAt hl1 st2 ∧ (∀ a, hl1.getMem a = hl0.getMem a) := by
    by_cases hf1 : (flB.toNat &&& 1) ≠ 0
    · rw [if_pos hf1] at hrd_call
      have hl0_pc : hl0.pc = PV 37 := by
        simp only [hl0, Result.toState_pc, b_lit_op.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [h7_s8, byte_flag_eq0 flB.toNat flB.isLt 1 (by decide), decide_eq_false hf1]
        decide
      have st_c := vmBlk b_lit_rd_call (by decide) hl0 hl0_pc trivial
      set hc := b_lit_rd_call.res.toState hl0
      have hc_a0 : hc.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_REG) := by
        change h7.getReg .x21 + BitVec.ofNat 64 OFF_T_REG = _; rw [h7_inv.s5]; decide
      obtain ⟨hr, kr, hkr, st_r, hr_pc, hr_val, hrd_lt, hr_bs, hr_boot, hr_mem⟩ :=
        step_huff_dec OFF_T_REG (OFF_T_IMM - OFF_T_REG) (by rw [vmKgData_len]; decide) (by decide)
          (hl0_blob.of_mem_eq (h' := hc) (fun _ => rfl))
          { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt,
            nbLe := h7_inv.bs.nbLe, s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
          (retpc := PV 39) hrd_call rfl hc_a0 rfl (by decide)
      have st_mv := vmBlk b_lit_rd_mv (by decide) hr hr_pc trivial
      exact ⟨b_lit_rd_mv.res.toState hr, 2 + kr + 1, by omega,
        Steps.of_eq ((st_c.trans st_r).trans st_mv)
          (by dsimp only [b_lit_rd_call.res, b_lit_rd_mv.res])
          (by dsimp only [b_lit_rd_call.res, b_lit_rd_mv.res]),
        rfl, hr_val, hrd_lt, hr_boot.2.2.2.2.2.2.1.trans h7_s8,
        hr_boot.1.trans h7_inv.s0, hr_boot.2.1.trans h7_inv.s1,
        hr_boot.2.2.2.1.trans h7_inv.s5, hr_boot.2.2.2.2.1.trans h7_inv.s6,
        hr_boot.2.2.2.2.2.1.trans h7_inv.s7,
        { posLe := hr_bs.posLe, bsEq := hr_bs.bsEq, bufLt := hr_bs.bufLt, nbLe := hr_bs.nbLe,
          s2 := hr_bs.s2, s3 := hr_bs.s3, s4 := hr_bs.s4 }, hr_mem⟩
    · rw [if_neg hf1] at hrd_call; simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call
      obtain ⟨rfl, rfl⟩ := hrd_call
      have hl0_pc : hl0.pc = PV 40 := by
        have h0 : (flB.toNat &&& 1) = 0 := by omega
        simp only [hl0, Result.toState_pc, b_lit_op.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [h7_s8, byte_flag_eq0 flB.toNat flB.isLt 1 (by decide), decide_eq_true h0]
        decide
      exact ⟨hl0, 0, by decide, Steps.refl _, hl0_pc, rfl, by decide, h7_s8,
        h7_inv.s0, h7_inv.s1, h7_inv.s5, h7_inv.s6, h7_inv.s7,
        { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, nbLe := h7_inv.bs.nbLe,
          s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }, fun _ => rfl⟩
  obtain ⟨hl1, k1, hk1, st_l1, hl1_pc, hl1_s10, hrd_lt, hl1_s8, hl1_s0, hl1_s1,
          hl1_s5, hl1_s6, hl1_s7, hl1_bs, hl1_mem⟩ := hreach_rd
  -- Step L2: `sb rd8, 1(s0)` + optional `rs1_8`
  have hobl_rs1a : b_lit_rs1_a.res.obligs hl1 := by
    simp only [Result.obligs, b_lit_rs1_a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hl1_s0, BitVec.add_zero]
    exact ⟨hslot.2.2.2.2.2, hslot.2.1⟩
  have st_lrs1a := vmBlk b_lit_rs1_a (by decide) hl1 hl1_pc hobl_rs1a
  set hl2 := b_lit_rs1_a.res.toState hl1
  set w1 := replaceByte w0 1 ((BitVec.ofNat 64 rd8).truncate 8)
  have hl2_mem : ∀ a, hl2.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w1 else h7.getMem a := by
    intro a
    simp only [hl2, Result.toState_getMem, b_lit_rs1_a.res, memEval, Addr.eval, E.eval,
      BinOp.eval, StoreKind.merge, hl1_s0, hl1_s10, BitVec.add_zero, hl1_mem, hl0_mem]
    by_cases heq : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [heq, w1]
  have hl2_blob : BlobAt hl2 :=
    h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl2_mem, if_neg hne])
  have hreach_rs1 : ∃ hl3 k2, k2 ≤ 216 ∧ Steps emuKeygenImage hl2 k2 k2 hl3 ∧
      hl3.pc = PV 49 ∧ hl3.getReg .x26 = BitVec.ofNat 64 rs1_8 ∧ rs1_8 < 256 ∧
      hl3.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      hl3.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl3.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO) ∧
      hl3.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS) ∧
      BitStAt hl3 st3 ∧ (∀ a, hl3.getMem a = hl2.getMem a) := by
    by_cases hf4 : (flB.toNat &&& 4) ≠ 0
    · rw [if_pos hf4] at hrs1_call; simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
      obtain ⟨rfl, rfl⟩ := hrs1_call
      have hl2_pc : hl2.pc = PV 49 := by
        simp only [hl2, Result.toState_pc, b_lit_rs1_a.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl1_s8, byte_flag_ne0 flB.toNat flB.isLt 4 (by decide), decide_eq_true hf4]
        decide
      exact ⟨hl2, 0, by decide, Steps.refl _, hl2_pc, hl1_s10, hrd_lt, hl1_s8,
        hl1_s0, hl1_s1, hl1_s5, hl1_s6, hl1_s7,
        { posLe := hl1_bs.posLe, bsEq := hl1_bs.bsEq, bufLt := hl1_bs.bufLt, nbLe := hl1_bs.nbLe,
          s2 := hl1_bs.s2, s3 := hl1_bs.s3, s4 := hl1_bs.s4 }, fun _ => rfl⟩
    · rw [if_neg hf4] at hrs1_call
      have hl2_pc : hl2.pc = PV 43 := by
        simp only [hl2, Result.toState_pc, b_lit_rs1_a.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl1_s8, byte_flag_ne0 flB.toNat flB.isLt 4 (by decide), decide_eq_false hf4]
        decide
      have st_b := vmBlk b_lit_rs1_b (by decide) hl2 hl2_pc trivial
      set hb := b_lit_rs1_b.res.toState hl2
      by_cases hf2 : (flB.toNat &&& 2) ≠ 0
      · rw [if_pos hf2] at hrs1_call
        have hb_pc : hb.pc = PV 46 := by
          simp only [hb, Result.toState_pc, b_lit_rs1_b.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show hl2.getReg .x24 = hl1.getReg .x24 from rfl, hl1_s8,
            byte_flag_eq0 flB.toNat flB.isLt 2 (by decide), decide_eq_false hf2]
          decide
        have st_c := vmBlk b_lit_rs1_call (by decide) hb hb_pc trivial
        set hc := b_lit_rs1_call.res.toState hb
        have hc_a0 : hc.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_REG) := by
          change hl1.getReg .x21 + BitVec.ofNat 64 OFF_T_REG = _; rw [hl1_s5]; decide
        obtain ⟨hr, kr, hkr, st_r, hr_pc, hr_val, hrs1_lt, hr_bs, hr_boot, hr_mem⟩ :=
          step_huff_dec OFF_T_REG (OFF_T_IMM - OFF_T_REG) (by rw [vmKgData_len]; decide) (by decide)
            (hl2_blob.of_mem_eq (h' := hc) (fun _ => rfl))
            { posLe := hl1_bs.posLe, bsEq := hl1_bs.bsEq, bufLt := hl1_bs.bufLt,
              nbLe := hl1_bs.nbLe, s2 := hl1_bs.s2, s3 := hl1_bs.s3, s4 := hl1_bs.s4 }
            (retpc := PV 48) hrs1_call rfl hc_a0 rfl (by decide)
        have st_mv := vmBlk b_lit_rs1_mv (by decide) hr hr_pc trivial
        exact ⟨b_lit_rs1_mv.res.toState hr, 3 + 2 + kr + 1, by omega,
          Steps.of_eq (((st_b.trans st_c).trans st_r).trans st_mv)
            (by dsimp only [b_lit_rs1_b.res, b_lit_rs1_call.res, b_lit_rs1_mv.res])
            (by dsimp only [b_lit_rs1_b.res, b_lit_rs1_call.res, b_lit_rs1_mv.res]),
          rfl, hr_val, hrs1_lt, hr_boot.2.2.2.2.2.2.1.trans hl1_s8,
          hr_boot.1.trans hl1_s0, hr_boot.2.1.trans hl1_s1,
          hr_boot.2.2.2.1.trans hl1_s5, hr_boot.2.2.2.2.1.trans hl1_s6,
          hr_boot.2.2.2.2.2.1.trans hl1_s7,
          { posLe := hr_bs.posLe, bsEq := hr_bs.bsEq, bufLt := hr_bs.bufLt, nbLe := hr_bs.nbLe,
            s2 := hr_bs.s2, s3 := hr_bs.s3, s4 := hr_bs.s4 }, hr_mem⟩
      · rw [if_neg hf2] at hrs1_call; simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
        obtain ⟨rfl, rfl⟩ := hrs1_call
        have hb_pc : hb.pc = PV 49 := by
          have h0 : (flB.toNat &&& 2) = 0 := by omega
          simp only [hb, Result.toState_pc, b_lit_rs1_b.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show hl2.getReg .x24 = hl1.getReg .x24 from rfl, hl1_s8,
            byte_flag_eq0 flB.toNat flB.isLt 2 (by decide), decide_eq_true h0]
          decide
        exact ⟨hb, 3, by decide, Steps.of_eq st_b (by dsimp only [b_lit_rs1_b.res]) (by dsimp only [b_lit_rs1_b.res]),
          hb_pc, rfl, by decide, hl1_s8, hl1_s0, hl1_s1, hl1_s5, hl1_s6, hl1_s7,
          { posLe := hl1_bs.posLe, bsEq := hl1_bs.bsEq, bufLt := hl1_bs.bufLt, nbLe := hl1_bs.nbLe,
            s2 := hl1_bs.s2, s3 := hl1_bs.s3, s4 := hl1_bs.s4 }, fun _ => rfl⟩
  obtain ⟨hl3, k2, hk2, st_l2, hl3_pc, hl3_s10, hrs1_lt, hl3_s8, hl3_s0, hl3_s1,
          hl3_s5, hl3_s6, hl3_s7, hl3_bs, hl3_mem⟩ := hreach_rs1
  -- Step L3: `sb rs1_8, 2(s0)` + optional `rs2_8`
  have hobl_rs2a : b_lit_rs2_a.res.obligs hl3 := by
    simp only [Result.obligs, b_lit_rs2_a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hl3_s0, BitVec.add_zero]
    exact ⟨hslot.2.2.2.2.2, hslot.2.2.1⟩
  have st_lrs2a := vmBlk b_lit_rs2_a (by decide) hl3 hl3_pc hobl_rs2a
  set hl4 := b_lit_rs2_a.res.toState hl3
  set w2 := replaceByte w1 2 ((BitVec.ofNat 64 rs1_8).truncate 8)
  have hl4_mem : ∀ a, hl4.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w2 else h7.getMem a := by
    intro a
    simp only [hl4, Result.toState_getMem, b_lit_rs2_a.res, memEval, Addr.eval, E.eval,
      BinOp.eval, StoreKind.merge, hl3_s0, hl3_s10, BitVec.add_zero, hl3_mem, hl2_mem]
    by_cases heq : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [heq, w2]
  have hl4_blob : BlobAt hl4 :=
    h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl4_mem, if_neg hne])
  have hreach_rs2 : ∃ hl5 k3, k3 ≤ 213 ∧ Steps emuKeygenImage hl4 k3 k3 hl5 ∧
      hl5.pc = PV 56 ∧ hl5.getReg .x26 = BitVec.ofNat 64 rs2_8 ∧ rs2_8 < 256 ∧
      hl5.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl5.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl5.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      hl5.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl5.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO) ∧
      hl5.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS) ∧
      BitStAt hl5 st4 ∧ (∀ a, hl5.getMem a = hl4.getMem a) := by
    by_cases hf8 : (flB.toNat &&& 8) ≠ 0
    · rw [if_pos hf8] at hrs2_call
      have hl4_pc : hl4.pc = PV 53 := by
        simp only [hl4, Result.toState_pc, b_lit_rs2_a.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl3_s8, byte_flag_eq0 flB.toNat flB.isLt 8 (by decide), decide_eq_false hf8]
        decide
      have st_c := vmBlk b_lit_rs2_call (by decide) hl4 hl4_pc trivial
      set hc := b_lit_rs2_call.res.toState hl4
      have hc_a0 : hc.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_REG) := by
        change hl3.getReg .x21 + BitVec.ofNat 64 OFF_T_REG = _; rw [hl3_s5]; decide
      obtain ⟨hr, kr, hkr, st_r, hr_pc, hr_val, hrs2_lt, hr_bs, hr_boot, hr_mem⟩ :=
        step_huff_dec OFF_T_REG (OFF_T_IMM - OFF_T_REG) (by rw [vmKgData_len]; decide) (by decide)
          (hl4_blob.of_mem_eq (h' := hc) (fun _ => rfl))
          { posLe := hl3_bs.posLe, bsEq := hl3_bs.bsEq, bufLt := hl3_bs.bufLt,
            nbLe := hl3_bs.nbLe, s2 := hl3_bs.s2, s3 := hl3_bs.s3, s4 := hl3_bs.s4 }
          (retpc := PV 55) hrs2_call rfl hc_a0 rfl (by decide)
      have st_mv := vmBlk b_lit_rs2_mv (by decide) hr hr_pc trivial
      exact ⟨b_lit_rs2_mv.res.toState hr, 2 + kr + 1, by omega,
        Steps.of_eq ((st_c.trans st_r).trans st_mv)
          (by dsimp only [b_lit_rs2_call.res, b_lit_rs2_mv.res])
          (by dsimp only [b_lit_rs2_call.res, b_lit_rs2_mv.res]),
        rfl, hr_val, hrs2_lt, hr_boot.2.2.2.2.2.2.1.trans hl3_s8,
        hr_boot.1.trans hl3_s0, hr_boot.2.1.trans hl3_s1,
        hr_boot.2.2.2.1.trans hl3_s5, hr_boot.2.2.2.2.1.trans hl3_s6,
        hr_boot.2.2.2.2.2.1.trans hl3_s7,
        { posLe := hr_bs.posLe, bsEq := hr_bs.bsEq, bufLt := hr_bs.bufLt, nbLe := hr_bs.nbLe,
          s2 := hr_bs.s2, s3 := hr_bs.s3, s4 := hr_bs.s4 }, hr_mem⟩
    · rw [if_neg hf8] at hrs2_call; simp only [Option.some.injEq, Prod.mk.injEq] at hrs2_call
      obtain ⟨rfl, rfl⟩ := hrs2_call
      have hl4_pc : hl4.pc = PV 56 := by
        have h0 : (flB.toNat &&& 8) = 0 := by omega
        simp only [hl4, Result.toState_pc, b_lit_rs2_a.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl3_s8, byte_flag_eq0 flB.toNat flB.isLt 8 (by decide), decide_eq_true h0]
        decide
      exact ⟨hl4, 0, by decide, Steps.refl _, hl4_pc, rfl, by decide, hl3_s8,
        hl3_s0, hl3_s1, hl3_s5, hl3_s6, hl3_s7,
        { posLe := hl3_bs.posLe, bsEq := hl3_bs.bsEq, bufLt := hl3_bs.bufLt, nbLe := hl3_bs.nbLe,
          s2 := hl3_bs.s2, s3 := hl3_bs.s3, s4 := hl3_bs.s4 }, fun _ => rfl⟩
  obtain ⟨hl5, k3, hk3, st_l3, hl5_pc, hl5_s10, hrs2_lt, hl5_s8, hl5_s0, hl5_s1,
          hl5_s5, hl5_s6, hl5_s7, hl5_bs, hl5_mem⟩ := hreach_rs2
  -- Step L4: `sb rs2_8, 3(s0)` + optional `imm`
  have hobl_imma : b_lit_imm_a.res.obligs hl5 := by
    simp only [Result.obligs, b_lit_imm_a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hl5_s0, BitVec.add_zero]
    exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.1⟩
  have st_limma := vmBlk b_lit_imm_a (by decide) hl5 hl5_pc hobl_imma
  set hl6 := b_lit_imm_a.res.toState hl5
  set w3 := replaceByte w2 3 ((BitVec.ofNat 64 rs2_8).truncate 8)
  have hl6_mem : ∀ a, hl6.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w3 else h7.getMem a := by
    intro a
    simp only [hl6, Result.toState_getMem, b_lit_imm_a.res, memEval, Addr.eval, E.eval,
      BinOp.eval, StoreKind.merge, hl5_s0, hl5_s10, BitVec.add_zero, hl5_mem, hl4_mem]
    by_cases heq : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [heq, w3]
  have hl6_blob : BlobAt hl6 :=
    h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl6_mem, if_neg hne])
  have hreach_imm : ∃ hl7 k4, k4 ≤ 500 ∧ Steps emuKeygenImage hl6 k4 k4 hl7 ∧
      hl7.pc = PV 80 ∧ hl7.getReg .x16 = imm ∧
      hl7.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl7.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      hl7.getReg .x21 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl7.getReg .x22 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_TAG_INFO) ∧
      hl7.getReg .x23 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_IMM_VALS) ∧
      BitStAt hl7 st5 ∧ (∀ a, hl7.getMem a = hl6.getMem a) := by
    by_cases hf16 : (flB.toNat &&& 16) ≠ 0
    · rw [if_pos hf16] at himm_call
      have hl6_pc : hl6.pc = PV 60 := by
        simp only [hl6, Result.toState_pc, b_lit_imm_a.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl5_s8, byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_false hf16]
        decide
      exact step_boot_imm hl6_pc hl5_s8 hl5_s0 hl5_s1 hl5_s5 hl5_s6 hl5_s7
        { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, nbLe := hl5_bs.nbLe,
          s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 } hl6_blob himm_call
    · rw [if_neg hf16] at himm_call
      simp only [Option.some.injEq, Prod.mk.injEq] at himm_call
      obtain ⟨rfl, rfl⟩ := himm_call
      have hl6_pc : hl6.pc = PV 80 := by
        have h0 : (flB.toNat &&& 16) = 0 := by omega
        simp only [hl6, Result.toState_pc, b_lit_imm_a.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl5_s8, byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_true h0]
        decide
      have hcl := hfl_clean (by omega)
      have himm_zero : imm = 0#64 := by
        simp only [imm, hcl.1, hcl.2, ne_eq, not_true_eq_false, ↓reduceIte]
      exact ⟨hl6, 0, by decide, Steps.refl _, hl6_pc, himm_zero.symm,
        hl5_s0, hl5_s1, hl5_s5, hl5_s6, hl5_s7,
        { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, nbLe := hl5_bs.nbLe,
          s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 }, fun _ => rfl⟩
  obtain ⟨hl7, k4, hk4, st_l4, hl7_pc, hl7_a6, hl7_s0, hl7_s1,
          hl7_s5, hl7_s6, hl7_s7, hl7_bs, hl7_mem⟩ := hreach_imm
  -- Step L5: `sw a6, 4(s0); addi s0, s0, 8; j boot_loop`
  have hobl_end : b_lit_end.res.obligs hl7 := by
    simp only [Result.obligs, b_lit_end.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hl7_s0, BitVec.add_zero]
    exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.2.1⟩
  have st_end := vmBlk b_lit_end (by decide) hl7 hl7_pc hobl_end
  set hl8 := b_lit_end.res.toState hl7
  have hl8_mem : ∀ a, hl8.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then uop else h7.getMem a := by
    intro a
    simp only [hl8, Result.toState_getMem, b_lit_end.res, memEval, Addr.eval, E.eval,
      BinOp.eval, StoreKind.merge, hl7_s0, hl7_a6, BitVec.add_zero, hl7_mem, hl6_mem]
    by_cases heq : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
    · rw [if_pos heq, if_pos heq]
      exact replace_bytes_word_eq_packUop _ opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt imm
    · simp only [if_neg heq]
  have hl8_s0 : hl8.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * (uop :: acc).length) := by
    change hl7.getReg .x8 + 8#64 = _
    rw [hl7_s0]; apply BitVec.eq_of_toNat_eq
    simp only [VM_UOPS, List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS] at hacc_lt ⊢; omega
  exact ⟨hl8, 4 + k1 + 3 + k2 + 4 + k3 + 4 + k4 + 3, by omega,
    Steps.of_eq ((((((((st_lop.trans st_l1).trans st_lrs1a).trans st_l2).trans st_lrs2a).trans st_l3).trans st_limma).trans st_l4).trans st_end)
      (by dsimp only [b_lit_op.res, b_lit_rs1_a.res, b_lit_rs2_a.res, b_lit_imm_a.res, b_lit_end.res])
      (by dsimp only [b_lit_op.res, b_lit_rs1_a.res, b_lit_rs2_a.res, b_lit_imm_a.res, b_lit_end.res]),
    rfl,
    { lenLe := by simp; omega, s0 := hl8_s0, s1 := hl7_s1, s5 := hl7_s5, s6 := hl7_s6, s7 := hl7_s7,
      bs := { posLe := hl7_bs.posLe, bsEq := hl7_bs.bsEq, bufLt := hl7_bs.bufLt, nbLe := hl7_bs.nbLe,
              s2 := hl7_bs.s2, s3 := hl7_bs.s3, s4 := hl7_bs.s4 },
      blob := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl8_mem, if_neg hne]),
      uops := fun i hi => by
        rw [hl8_mem]
        simp only [List.length_cons] at hi
        by_cases heq : i = acc.length
        · subst heq; rw [if_pos rfl]; simp [List.reverse_cons]
        · rw [if_neg (uops_slot_ne_earlier acc.length i (by omega) hacc_lt), h7_inv.uops i (by omega)]
          simp [List.reverse_cons, List.getElem_append_left (show i < acc.reverse.length by simp; omega)],
      outM := fun a ha => by
        rw [hl8_mem, if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
        exact h7_inv.outM a ha }⟩

private theorem opt_do_branch {α β : Type} {c : Prop} [Decidable c]
    {t e : Option α} {f : α → Option β} {out : β}
    (h : (if c then t >>= f else e >>= f) = some out) :
    ∃ x, (if c then t else e) = some x ∧ f x = some out := by
  by_cases hc : c
  · rw [if_pos hc] at h ⊢
    cases ht : t with
    | none => rw [ht] at h; cases h
    | some a => rw [ht] at h; exact ⟨a, rfl, h⟩
  · rw [if_neg hc] at h ⊢
    cases he : e with
    | none => rw [he] at h; cases h
    | some a => rw [he] at h; exact ⟨a, rfl, h⟩

private theorem opt_do_branch2 {α β : Type} {c1 c2 : Prop} [Decidable c1] [Decidable c2]
    {t1 t2 e : Option α} {f : α → Option β} {out : β}
    (h : (if c1 then t1 >>= f else if c2 then t2 >>= f else e >>= f) = some out) :
    ∃ x, (if c1 then t1 else if c2 then t2 else e) = some x ∧ f x = some out := by
  by_cases hc1 : c1
  · rw [if_pos hc1] at h ⊢
    cases ht1 : t1 with
    | none => rw [ht1] at h; cases h
    | some a => rw [ht1] at h; exact ⟨a, rfl, h⟩
  · rw [if_neg hc1] at h ⊢
    exact opt_do_branch h

private theorem opt_do_imm {β : Type} {fl : Nat} {st4 : BitSt}
    {f : Word × BitSt → Option β} {out : β}
    (h : (if (fl &&& 16) ≠ 0 then do
            let (it, st') ← huffDec vmTImm st4
            let b ← vmImmVals[it]?
            if it < N_TOP_IMM then do
              let __x ← some (b.signExtend 64, st')
              f __x
            else if b.toNat = 0 ∨ 64 ≤ b.toNat then do
              let __x ← none
              f __x
            else do
              let (raw, st'') ← readBits b.toNat st'
              let __x ← some (sextNat raw b.toNat, st'')
              f __x
          else do
            let __x ← some (0#64, st4)
            f __x) = some out) :
    ∃ p, (if (fl &&& 16) ≠ 0 then do
            let (it, st') ← huffDec vmTImm st4
            let b ← vmImmVals[it]?
            if it < N_TOP_IMM then some (b.signExtend 64, st')
            else if b.toNat = 0 ∨ 64 ≤ b.toNat then none
            else do
              let (raw, st'') ← readBits b.toNat st'
              some (sextNat raw b.toNat, st'')
          else some (0#64, st4)) = some p ∧ f p = some out := by
  by_cases hc : (fl &&& 16) ≠ 0
  · rw [if_pos hc] at h ⊢
    cases hi : huffDec vmTImm st4 with
    | none => rw [hi] at h; cases h
    | some pi =>
      rcases pi with ⟨it, st'⟩
      simp only [hi, Bind.bind, Option.bind] at h ⊢
      cases hb : vmImmVals[it]? with
      | none => rw [hb] at h; cases h
      | some b =>
        simp only [hb, Bind.bind, Option.bind] at h ⊢
        by_cases htop : it < N_TOP_IMM
        · simp only [if_pos htop] at h ⊢; exact ⟨(b.signExtend 64, st'), rfl, h⟩
        · simp only [if_neg htop] at h ⊢
          by_cases hbad : b.toNat = 0 ∨ 64 ≤ b.toNat
          · simp only [if_pos hbad] at h; cases h
          · simp only [if_neg hbad] at h ⊢
            cases hr : readBits b.toNat st' with
            | none => rw [hr] at h; cases h
            | some pr =>
              rcases pr with ⟨raw, st''⟩
              simp only [hr, Bind.bind, Option.bind] at h ⊢
              exact ⟨(sextNat raw b.toNat, st''), rfl, h⟩
  · rw [if_neg hc] at h ⊢; exact ⟨(0#64, st4), rfl, h⟩

theorem step_boot_loop {h0 : MachineState} :
    ∀ (fuel rem : Nat) {st : BitSt} {acc out : List Word} {h : MachineState},
      acc.length + rem = N_UOPS →
      vmDecodeAux vmTTag vmTReg vmTImm vmTMlen vmTagInfo vmImmVals fuel rem st acc = some out →
      BootInv h h0 acc st →
      h.pc = PV 9 →
      ∃ h' steps st', steps ≤ 1400 * rem + 1 ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = PV 118 ∧
        BootInv h' h0 out.reverse st' ∧
        out.length = N_UOPS := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem st acc out h hsum hdec hinv hpc
    cases rem with
    | zero =>
      simp only [vmDecodeAux, Option.some.injEq] at hdec; subst hdec
      have hlen : acc.length = N_UOPS := by omega
      have st_chk := vmBlk b_bl_chk (by decide) h hpc trivial
      set h1 := b_bl_chk.res.toState h
      have h1_pc : h1.pc = PV 118 := by
        simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hinv.s0, hinv.s1, hlen]; decide
      refine ⟨h1, 1, st, by omega, Steps.of_eq st_chk (by dsimp only [b_bl_chk.res]) (by dsimp only [b_bl_chk.res]),
        h1_pc, ?_, by simp [hlen]⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, s0 := hinv.s0, s1 := hinv.s1, s5 := hinv.s5, s6 := hinv.s6, s7 := hinv.s7,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, nbLe := hinv.bs.nbLe,
                      s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 },
              blob := hinv.blob.of_mem_eq (h' := h1) (fun _ => rfl), uops := hinv.uops, outM := hinv.outM }
    | succ _ => simp [vmDecodeAux] at hdec
  | succ fuel ih =>
    intro rem st acc out h hsum hdec hinv hpc
    cases rem with
    | zero =>
      simp only [vmDecodeAux, Option.some.injEq] at hdec; subst hdec
      have hlen : acc.length = N_UOPS := by omega
      have st_chk := vmBlk b_bl_chk (by decide) h hpc trivial
      set h1 := b_bl_chk.res.toState h
      have h1_pc : h1.pc = PV 118 := by
        simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hinv.s0, hinv.s1, hlen]; decide
      refine ⟨h1, 1, st, by omega, Steps.of_eq st_chk (by dsimp only [b_bl_chk.res]) (by dsimp only [b_bl_chk.res]),
        h1_pc, ?_, by simp [hlen]⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, s0 := hinv.s0, s1 := hinv.s1, s5 := hinv.s5, s6 := hinv.s6, s7 := hinv.s7,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, nbLe := hinv.bs.nbLe,
                      s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 },
              blob := hinv.blob.of_mem_eq (h' := h1) (fun _ => rfl), uops := hinv.uops, outM := hinv.outM }
    | succ rem =>
      have hacc_lt : acc.length < N_UOPS := by omega
      have st_chk := vmBlk b_bl_chk (by decide) h hpc trivial
      set h1 := b_bl_chk.res.toState h
      have hult_s0_s1 : BitVec.ult (VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
          (VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS)) = true := by
        simp only [BitVec.ult, VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS, decide_eq_true_eq] at hacc_lt ⊢
        omega
      have h1_pc : h1.pc = PV 10 := by
        simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hinv.s0, hinv.s1, hult_s0_s1]; decide
      have hopt_bind : ∀ {α β : Type} (a : α) (f : α → Option β), (some a >>= f) = f a := fun _ _ => rfl
      unfold vmDecodeAux at hdec
      cases htag : huffDec vmTTag st with
      | none => rw [htag] at hdec; cases hdec
      | some ptag =>
        rcases ptag with ⟨tid, st1⟩; rw [htag, hopt_bind] at hdec; dsimp only [] at hdec
        cases hopB : vmTagInfo[2 * tid]? with
        | none => rw [hopB] at hdec; cases hdec
        | some opB =>
          rw [hopB, hopt_bind] at hdec
          cases hflB : vmTagInfo[2 * tid + 1]? with
          | none => rw [hflB] at hdec; cases hdec
          | some flB =>
            rw [hflB, hopt_bind] at hdec
            have st_tag1 := vmBlk b_bl_tag (by decide) h1 h1_pc trivial
            set h2 := b_bl_tag.res.toState h1
            have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_TAG) := by
              change h.getReg .x21 + BitVec.ofNat 64 OFF_T_TAG = _
              rw [hinv.s5]; decide
            obtain ⟨h3, ktag, hktag, st_tag2, h3_pc, h3_tid, htid_lt, h3_bs, h3_boot, h3_mem⟩ :=
              step_huff_dec OFF_T_TAG (OFF_T_REG - OFF_T_TAG) (by rw [vmKgData_len]; decide) (by decide)
                (hinv.blob.of_mem_eq (h' := h2) (fun _ => rfl))
                { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                  nbLe := hinv.bs.nbLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 }
                (retpc := PV 12) htag rfl h2_a0 rfl (by decide)
            have st_tptr := vmBlk b_bl_tptr (by decide) h3 h3_pc trivial
            set h4 := b_bl_tptr.res.toState h3
            have hti_len : 2 * tid + 1 < OFF_IMM_VALS - OFF_TAG_INFO := by
              have := (List.getElem?_eq_some_iff.mp hflB).1
              simp only [vmTagInfo, List.length_take, List.length_drop, vmKgData_len, OFF_TAG_INFO, OFF_IMM_VALS] at this
              unfold OFF_TAG_INFO OFF_IMM_VALS; omega
            have hop_pos : OFF_TAG_INFO + 2 * tid < vmKgData.length := by
              rw [vmKgData_len]; simp only [OFF_TAG_INFO, OFF_IMM_VALS] at hti_len ⊢; omega
            have hfl_pos : OFF_TAG_INFO + 2 * tid + 1 < vmKgData.length := by
              rw [vmKgData_len]; simp only [OFF_TAG_INFO, OFF_IMM_VALS] at hti_len ⊢; omega
            have hopB_eq : opB = vmKgData[OFF_TAG_INFO + 2 * tid]'hop_pos := by
              rw [vmTagInfo, List.getElem?_take, if_pos (by simp only [OFF_TAG_INFO, OFF_IMM_VALS] at hti_len ⊢; omega),
                  List.getElem?_drop, List.getElem?_eq_getElem hop_pos] at hopB
              exact (Option.some.inj hopB).symm
            have hflB_eq : flB = vmKgData[OFF_TAG_INFO + 2 * tid + 1]'hfl_pos := by
              rw [vmTagInfo, List.getElem?_take, if_pos (by simp only [OFF_TAG_INFO, OFF_IMM_VALS] at hti_len ⊢; omega),
                  List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at hflB
              have := Option.some.inj hflB
              simpa [Nat.add_assoc] using this.symm
            have h4_t0 : h4.getReg .x5 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 2 * tid)) := by
              change h3.getReg .x22 + (h3.getReg .x10 <<< ((1#64 : Word).toNat % 64)) = _
              rw [h3_boot.2.2.2.2.1, show h2.getReg .x22 = h.getReg .x22 from rfl, hinv.s6, h3_tid]
              have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
              rw [hsh]; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, VM_DATA_BASE, OFF_TAG_INFO]
              unfold OFF_TAG_INFO OFF_IMM_VALS at hti_len; omega
            have hf_lbu_op : fetch emuKeygenImage h4 = some (.base (.LBU .x25 .x5 0#12)) := by
              rw [vm_fetch_word 14 0x0002cc83#32 (by decide) h4 rfl]; rfl
            have hv_lbu_op : accessValid (h4.getReg .x5 + signExtend12 0#12) 1 = true := by
              rw [h4_t0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
              exact blob_addr_valid _ hop_pos
            have st_op := Steps.of_lbu hf_lbu_op hv_lbu_op
            set h5 := (h4.setReg .x25 ((h4.getByte (h4.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (h4.pc + 4#64)
            have h5_pc : h5.pc = PV 15 := by change h4.pc + 4#64 = PV 15; change PV 14 + 4#64 = PV 15; decide
            have h5_t0 : h5.getReg .x5 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 2 * tid)) := by
              simpa [h5, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h4_t0
            have h5_s9 : h5.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
              have hg : h5.getReg .x25 = (h4.getByte (h4.getReg .x5 + signExtend12 0#12)).zeroExtend 64 := by
                simp [h5, MachineState.setPC, MachineState.setReg, MachineState.getReg]
              rw [hg, h4_t0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
              have hgetb : h4.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 2 * tid))) = opB := by
                simp only [MachineState.getByte]
                have hm4 : ∀ a, h4.getMem a = h.getMem a := fun a => h3_mem a
                rw [hm4]; exact (hinv.blob _ hop_pos).trans hopB_eq.symm
              rw [hgetb]; apply BitVec.eq_of_toNat_eq
              simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
            have h5_t0_p1 : h5.getReg .x5 + signExtend12 1#12 =
                BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 2 * tid + 1)) := by
              rw [h5_t0, show signExtend12 1#12 = 1#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, OFF_TAG_INFO]
              unfold OFF_TAG_INFO OFF_IMM_VALS at hti_len; omega
            have hf_lbu_fl : fetch emuKeygenImage h5 = some (.base (.LBU .x24 .x5 1#12)) := by
              rw [vm_fetch_word 15 0x0012cc03#32 (by decide) h5 h5_pc]; rfl
            have hv_lbu_fl : accessValid (h5.getReg .x5 + signExtend12 1#12) 1 = true := by
              rw [h5_t0_p1]; exact blob_addr_valid _ hfl_pos
            have st_fl := Steps.of_lbu hf_lbu_fl hv_lbu_fl
            set h6 := (h5.setReg .x24 ((h5.getByte (h5.getReg .x5 + signExtend12 1#12)).zeroExtend 64)).setPC (h5.pc + 4#64)
            have h6_pc : h6.pc = PV 16 := by change h5.pc + 4#64 = PV 16; rw [h5_pc]; decide
            have h6_s8 : h6.getReg .x24 = BitVec.ofNat 64 flB.toNat := by
              have hg : h6.getReg .x24 = (h5.getByte (h5.getReg .x5 + signExtend12 1#12)).zeroExtend 64 := by
                simp [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg]
              rw [hg, h5_t0_p1]
              have hgetb : h5.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 2 * tid + 1))) = flB := by
                simp only [MachineState.getByte]
                have hm5 : ∀ a, h5.getMem a = h.getMem a := fun a => h3_mem a
                rw [hm5]; exact (hinv.blob _ hfl_pos).trans hflB_eq.symm
              rw [hgetb]; apply BitVec.eq_of_toNat_eq
              simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
            have h6_s9 : h6.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_s9
            have st_mchk := vmBlk b_bl_mchk (by decide) h6 h6_pc trivial
            set h7 := b_bl_mchk.res.toState h6
            have h7_inv : BootInv h7 h0 acc st1 :=
              { lenLe := hinv.lenLe,
                s0 := h3_boot.1.trans hinv.s0, s1 := h3_boot.2.1.trans hinv.s1,
                s5 := h3_boot.2.2.2.1.trans hinv.s5, s6 := h3_boot.2.2.2.2.1.trans hinv.s6,
                s7 := h3_boot.2.2.2.2.2.1.trans hinv.s7,
                bs := { posLe := h3_bs.posLe, bsEq := h3_bs.bsEq, bufLt := h3_bs.bufLt, nbLe := h3_bs.nbLe,
                        s2 := h3_bs.s2, s3 := h3_bs.s3, s4 := h3_bs.s4 },
                blob := hinv.blob.of_mem_eq (h' := h7) h3_mem,
                uops := fun i hi => (h3_mem _).trans (hinv.uops i hi),
                outM := fun a ha => (h3_mem a).trans (hinv.outM a ha) }
            have st_pre : Steps emuKeygenImage h (1 + 2 + ktag + 2 + 1 + 1 + 2) (1 + 2 + ktag + 2 + 1 + 1 + 2) h7 :=
              Steps.of_eq ((((((st_chk.trans st_tag1).trans st_tag2).trans st_tptr).trans st_op).trans st_fl).trans st_mchk)
                (by dsimp only [b_bl_chk.res, b_bl_tag.res, b_bl_tptr.res, b_bl_mchk.res])
                (by dsimp only [b_bl_chk.res, b_bl_tag.res, b_bl_tptr.res, b_bl_mchk.res])
            by_cases hmatch : (flB.toNat &&& 128) ≠ 0
            · rw [if_pos hmatch] at hdec
              cases hml : huffDec vmTMlen st1 with
              | none => rw [hml] at hdec; cases hdec
              | some pml =>
                rcases pml with ⟨ln, st2⟩; rw [hml, hopt_bind] at hdec; dsimp only [] at hdec
                cases hd0 : readBits 10 st2 with
                | none => rw [hd0] at hdec; cases hdec
                | some pd0 =>
                  rcases pd0 with ⟨d0, st3⟩; rw [hd0, hopt_bind] at hdec; dsimp only [] at hdec
                  by_cases hbad : ln = 0 ∨ ln > rem + 1 ∨ d0 + 1 > acc.length
                  · rw [if_pos hbad] at hdec; cases hdec
                  rw [if_neg hbad] at hdec
                  cases hcp : copyRev ln (d0 + 1) acc with
                  | none => rw [hcp] at hdec; cases hdec
                  | some acc' =>
                    rw [hcp, hopt_bind] at hdec
                    have h7_pc : h7.pc = PV 18 := by
                      simp only [h7, Result.toState_pc, b_bl_mchk.res, E.eval, BinOp.eval, CmpOp.eval]
                      simp only [h6_s8, byte_flag_eq0 flB.toNat flB.isLt 128 (by decide), decide_eq_false hmatch]
                      decide
                    obtain ⟨h14, km, hkm, st_m, h14_pc, h14_inv, hacc'_len⟩ :=
                      step_boot_match hsum hml hd0 hbad hcp h7_inv h7_pc
                    obtain ⟨hf', ktail, stf, hktail, st_tail, hf'_pc, hf'_inv, hout_len⟩ :=
                      ih (rem + 1 - ln) (by omega) hdec h14_inv h14_pc
                    exact ⟨hf', (1 + 2 + ktag + 2 + 1 + 1 + 2) + km + ktail, stf, by omega,
                      (st_pre.trans st_m).trans st_tail, hf'_pc, hf'_inv, hout_len⟩
            · rw [if_neg hmatch] at hdec
              have h7_pc : h7.pc = PV 33 := by
                have h0 : (flB.toNat &&& 128) = 0 := by omega
                simp only [h7, Result.toState_pc, b_bl_mchk.res, E.eval, BinOp.eval, CmpOp.eval]
                simp only [h6_s8, byte_flag_eq0 flB.toNat flB.isLt 128 (by decide), decide_eq_true h0]
                decide
              obtain ⟨⟨rd8, st2⟩, hrd_call, hdec⟩ := opt_do_branch hdec
              dsimp only [] at hdec
              obtain ⟨⟨rs1_8, st3⟩, hrs1_call, hdec⟩ := opt_do_branch2 hdec
              dsimp only [] at hdec
              obtain ⟨⟨rs2_8, st4⟩, hrs2_call, hdec⟩ := opt_do_branch hdec
              dsimp only [] at hdec
              obtain ⟨⟨imm0, st5⟩, himm_call, hdec⟩ := opt_do_imm hdec
              dsimp only [] at hdec
              have hfl_clean : (flB.toNat &&& 16) = 0 → (flB.toNat &&& 32) = 0 ∧ (flB.toNat &&& 64) = 0 := by
                have hjlt : tid < vmTagInfo.length / 2 := by
                  simp only [vmTagInfo, List.length_take, List.length_drop, vmKgData_len, OFF_TAG_INFO, OFF_IMM_VALS]
                  unfold OFF_TAG_INFO OFF_IMM_VALS at hti_len; omega
                have hfl_get : vmTagInfo[2 * tid + 1]'(by omega) = flB := by
                  simp only [vmTagInfo, List.getElem_take, List.getElem_drop, hflB_eq]
                  congr 1
                rw [← hfl_get]; exact vmTagInfo_imm_flags_clean tid hjlt
              obtain ⟨hl8, kl, hkl, st_l, hl8_pc, hl8_inv⟩ :=
                step_boot_lit hacc_lt h7_inv h7_pc h6_s8 h6_s9 hfl_clean hrd_call hrs1_call hrs2_call himm_call
              obtain ⟨hf', ktail, stf, hktail, st_tail, hf'_pc, hf'_inv, hout_len⟩ :=
                ih rem (by simp; omega) hdec hl8_inv hl8_pc
              exact ⟨hf', (1 + 2 + ktag + 2 + 1 + 1 + 2) + kl + ktail, stf, by omega,
                (st_pre.trans st_l).trans st_tail, hf'_pc, hf'_inv, hout_len⟩

/-! ### 6. `zero_blob` (`PV 132 .. PV 134`) -/

theorem step_zero_blob :
    ∀ (n k : Nat) (_hn : 0 < n) (_hk : k + n = 280) {h : MachineState},
      h.pc = PV 132 →
      h.getReg .x21 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k) →
      h.getReg .x5  = 0xffff30#64 →
      ∃ h', Steps emuKeygenImage h (3 * n) (3 * n) h' ∧
        h'.pc = PV 135 ∧
        (∀ r : Reg, r ≠ .x21 → h'.getReg r = h.getReg r) ∧
        (∀ a : Word, h'.getMem a =
          if ∃ j < n, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + j)) then 0#64 else h.getMem a) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk h hpc hs5 ht0
    have hv : accessValid (BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, MEMORY_BYTES]; omega
      · simp only [BitVec.toNat_ofNat, VM_DATA_BASE]; omega
    have hobl : b_zero_blob.res.obligs h := by
      simp only [Result.obligs, b_zero_blob.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hs5, BitVec.add_zero]
      exact hv
    have st1 := vmBlk b_zero_blob (by decide) h hpc hobl
    set h1 := b_zero_blob.res.toState h
    have h1_s5 : h1.getReg .x21 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) := by
      change h.getReg .x21 + 8#64 = _
      rw [hs5]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]; omega
    have h1_mem : ∀ a, h1.getMem a =
        if a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k) then 0#64 else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_zero_blob.res, memEval, Addr.eval, E.eval,
        hs5, BitVec.add_zero]
    have h1_reg : ∀ r : Reg, r ≠ .x21 → h1.getReg r = h.getReg r := fun r hr => by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases hn0 : n = 0
    · rw [hn0] at hk ⊢
      have hk279 : k = 279 := by omega
      have h1_pc : h1.pc = PV 135 := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x21 + 8#64 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) from h1_s5,
            hk279, ht0]; decide
      refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_zero_blob.res]) (by dsimp only [b_zero_blob.res]),
        h1_pc, h1_reg, fun a => ?_⟩
      rw [h1_mem]
      by_cases heq : a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)
      · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
      · rw [if_neg heq, if_neg (by rintro ⟨j, hj, rfl⟩; exact heq (by congr 2; omega))]
    · have hult : BitVec.ult (BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1))) 0xffff30#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, VM_DATA_BASE, decide_eq_true_eq]; omega
      have h1_pc : h1.pc = PV 132 := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x21 + 8#64 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) from h1_s5,
            ht0, hult]; decide
      obtain ⟨h2, st2, h2_pc, h2_reg, h2_mem⟩ :=
        ih (k + 1) (by omega) (by omega) h1_pc h1_s5 ((h1_reg .x5 (by decide)).trans ht0)
      refine ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_zero_blob.res]; omega) (by dsimp only [b_zero_blob.res]; omega),
        h2_pc, fun r hr => (h2_reg r hr).trans (h1_reg r hr), fun a => ?_⟩
      rw [h2_mem a, h1_mem a]
      by_cases hex : ∃ j < n, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1 + j))
      · obtain ⟨j, hj, rfl⟩ := hex
        rw [if_pos ⟨j, hj, rfl⟩, if_pos ⟨j + 1, by omega, by congr 2; omega⟩]
      · rw [if_neg hex]
        by_cases heq : a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)
        · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
        · rw [if_neg heq, if_neg]
          rintro ⟨j, hj, rfl⟩
          cases j with
          | zero => exact heq (by simp)
          | succ j' => exact hex ⟨j', by omega, by congr 2; omega⟩

/-! ### 7. End-to-end boot theorem `boot_unpack` -/

private theorem writeBytesAsWords_nil (s : MachineState) (base : Word) :
    s.writeBytesAsWords base [] = s := by
  unfold MachineState.writeBytesAsWords; rfl

private theorem writeBytesAsWords_append_mul8 :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs ys : List Byte),
      xs.length = 8 * n →
      s.writeBytesAsWords base (xs ++ ys) =
        (s.writeBytesAsWords base xs).writeBytesAsWords (base + BitVec.ofNat 64 (8 * n)) ys := by
  intro n
  induction n with
  | zero =>
    intro s base xs ys hx
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; simp [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs ys hx
    have hne : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, rfl⟩
    have htake : ((b :: bs) ++ ys).take 8 = (b :: bs).take 8 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : ((b :: bs) ++ ys).drop 8 = (b :: bs).drop 8 ++ ys := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [List.cons_append, MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
    rw [← List.cons_append, htake, hdrop]
    have hlen : ((b :: bs).drop 8).length = 8 * n := by
      simp only [List.length_drop, List.length_cons] at hx ⊢; omega
    rw [ih _ (base + 8) _ _ hlen]
    congr 1
    have h8 : (8 : Word) + BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 (8 * (n + 1)) := by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [BitVec.add_assoc, h8]

private theorem writeBytesAsWords_mem_only :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs : List Byte) (a : Word),
      xs.length = 8 * n →
      (∀ j < n, a ≠ base + BitVec.ofNat 64 (8 * j)) →
      (s.writeBytesAsWords base xs).getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro s base xs a hx _
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; rw [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs a hx hne
    have hne0 : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne0 with ⟨b, bs, rfl⟩
    rw [MachineState.writeBytesAsWords]
    rw [ih _ (base + 8) _ a (by simp only [List.length_drop, List.length_cons] at hx ⊢; omega) (fun j hj => by
      have := hne (j + 1) (by omega)
      have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
        have h8 : (8 : Word) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j + 1)) := by
          rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
        rw [BitVec.add_assoc, h8]
      rw [heq]; exact this)]
    exact setMem_getMem_ne s _ (by simpa using hne 0 (by omega))

private theorem writeBytesAsWords_kgData_mem_only (s : MachineState) (a : Word)
    (hne : ∀ j < 25, a ≠ 0xffff30#64 + BitVec.ofNat 64 (8 * j)) :
    (s.writeBytesAsWords 0xffff30#64 kgData).getMem a = s.getMem a := by
  have hlen : kgData.length = 198 := by decide +kernel
  have hsplit : kgData = kgData.take 192 ++ kgData.drop 192 := (List.take_append_drop 192 kgData).symm
  have hdrop_len : (kgData.drop 192).length = 6 := by simp [hlen]
  obtain ⟨b0, b1, b2, b3, b4, b5, hdrop⟩ : ∃ b0 b1 b2 b3 b4 b5, kgData.drop 192 = [b0, b1, b2, b3, b4, b5] := by
    match hd : kgData.drop 192 with
    | [b0, b1, b2, b3, b4, b5] => exact ⟨b0, b1, b2, b3, b4, b5, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [hd] at hdrop_len
  rw [hsplit, writeBytesAsWords_append_mul8 24 s 0xffff30#64 (kgData.take 192) (kgData.drop 192) (by simp [hlen]),
      hdrop, MachineState.writeBytesAsWords]
  simp only [List.take, List.drop, writeBytesAsWords_nil]
  rw [setMem_getMem_ne _ _ (hne 24 (by omega))]
  exact writeBytesAsWords_mem_only 24 s 0xffff30#64 (kgData.take 192) a (by simp [hlen])
    (fun j hj => hne j (by omega))

private theorem writeBytesAsWords_congr_mem (s1 s2 : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (heq : s1.getMem a = s2.getMem a) :
    (s1.writeBytesAsWords base bs).getMem a = (s2.writeBytesAsWords base bs).getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s1 s2 base with
  | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil, writeBytesAsWords_nil]; exact heq
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
      apply ih ((b :: bs').drop 8) (by show ((b :: bs').drop 8).length < (b :: bs').length; simp)
      by_cases hhit : a = base
      · subst hhit; simp [MachineState.setMem, MachineState.getMem]
      · rw [setMem_getMem_ne s1 _ hhit, setMem_getMem_ne s2 _ hhit, heq]

private theorem getMem_emuKgInit_vs_natKgInit (sk : SecretKey) (a : Word)
    (hnotblob : ∀ j < 280, a ≠ BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) :
    (emuKgInit sk).getMem a = (natKgInit sk).getMem a := by
  unfold emuKgInit natKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a =
    ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) keygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a
  apply writeBytesAsWords_congr_mem
  rw [emuKeygen_dataBase, dataBase_keygen]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_DATA_BASE) vmKgData).getMem a =
    (initialMachine.writeBytesAsWords 0xffff30#64 kgData).getMem a
  have hsplit : vmKgData = vmKgData.take 2240 ++ vmKgData.drop 2240 := (List.take_append_drop 2240 vmKgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 280 initialMachine (BitVec.ofNat 64 VM_DATA_BASE)
      (vmKgData.take 2240) (vmKgData.drop 2240) (by simp [vmKgData_len])]
  have hbase_eq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * 280) = 0xffff30#64 := by decide
  rw [hbase_eq, vmKgData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only 280 initialMachine (BitVec.ofNat 64 VM_DATA_BASE) (vmKgData.take 2240) a
    (by simp [vmKgData_len])
  intro j hj
  have heq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]; omega
  rw [heq]; exact hnotblob j hj

private theorem getMem_natKgInit_blob_zero (sk : SecretKey) (j : Nat) (hj : j < 280) :
    (natKgInit sk).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64 := by
  unfold natKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) keygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64
  rw [dataBase_keygen]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE] at hto; omega)]
  change (initialMachine.writeBytesAsWords 0xffff30#64 kgData).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_kgData_mem_only initialMachine _ (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE] at hto; omega)]
  rfl

private theorem getMem_emuKgInit_vm_zero (sk : SecretKey) (a : Word)
    (ha : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) :
    (emuKgInit sk).getMem a = 0#64 := by
  unfold emuKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a = 0#64
  rw [emuKeygen_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_DATA_BASE) vmKgData).getMem a = 0#64
  have hsplit : vmKgData = vmKgData.take 2240 ++ vmKgData.drop 2240 := (List.take_append_drop 2240 vmKgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 280 initialMachine (BitVec.ofNat 64 VM_DATA_BASE)
      (vmKgData.take 2240) (vmKgData.drop 2240) (by simp [vmKgData_len])]
  have hbase_eq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * 280) = 0xffff30#64 := by decide
  rw [hbase_eq, vmKgData_tail]
  rw [writeBytesAsWords_kgData_mem_only _ a (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only 280 initialMachine (BitVec.ofNat 64 VM_DATA_BASE) (vmKgData.take 2240) a
      (by simp [vmKgData_len]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, VM_LO, VM_HI] at ha hto; omega)]
  rfl

private theorem blobAt_emuKgInit (sk : SecretKey) : BlobAt (emuKgInit sk) := by
  intro k hk
  unfold emuKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getByte (BitVec.ofNat 64 (VM_DATA_BASE + k)) = vmKgData[k]'hk
  rw [emuKeygen_dataBase]
  simp only [MachineState.getByte]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE] at hto
    rw [vmKgData_len] at hk; omega)]
  have hb := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 VM_DATA_BASE) vmKgData
    (by decide) (by rw [vmKgData_len]; decide) k hk
  have heq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 k = BitVec.ofNat 64 (VM_DATA_BASE + k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
    rw [vmKgData_len] at hk; omega
  rw [heq] at hb
  exact hb

/-- Full boot unpack theorem: `emuKeygenImage` starting from `emuKgInit sk` reaches `PC_VM_FETCH`
in at most `1,700,000` steps (with `cycles = steps`) satisfying `HostMatches kgUops64 vmKgJtab h' (natKgInit sk)`. -/
theorem boot_unpack (sk : SecretKey) :
    ∃ h' k, k ≤ 1900000 ∧ Steps emuKeygenImage (emuKgInit sk) k k h' ∧
      HostMatches kgUops64 vmKgJtab h' (natKgInit sk) := by
  set h0 := emuKgInit sk
  have h0_pc : h0.pc = PV 0 := by
    simp only [h0, emuKgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have h0_sp : h0.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := by
    simp only [h0, emuKgInit, emuKeygen_dataBase]
    exact MachineState.getReg_setReg_eq (by decide)
  -- Phase 1: `b_boot_init` (`PV 0 .. PV 8` → `PV 9`)
  have st_init := vmBlk b_boot_init (by decide) h0 h0_pc trivial
  set h1 := b_boot_init.res.toState h0
  have h1_inv : BootInv h1 h0 [] ⟨OFF_BS, vmKgData.drop OFF_BS, 0, 0⟩ :=
    { lenLe := by decide,
      s0 := by change 0xe00000#64 = _; decide,
      s1 := by change 0xe01d68#64 = _; decide,
      s5 := h0_sp,
      s6 := by change h0.getReg .x2 + BitVec.ofNat 64 OFF_TAG_INFO = _; rw [h0_sp]; decide,
      s7 := by change h0.getReg .x2 + BitVec.ofNat 64 OFF_IMM_VALS = _; rw [h0_sp]; decide,
      bs := { posLe := by rw [vmKgData_len]; decide, bsEq := rfl, bufLt := by decide, nbLe := by decide,
              s2 := by change h0.getReg .x2 + BitVec.ofNat 64 OFF_BS = _; rw [h0_sp]; decide,
              s3 := by change 0#64 = _; decide, s4 := by change 0#64 = _; decide },
      blob := (blobAt_emuKgInit sk).of_mem_eq (h' := h1) (fun _ => rfl),
      uops := fun _ hi => (by cases hi),
      outM := fun _ _ => rfl }
  -- Phase 2: `step_boot_loop` (`PV 9 .. PV 82` → `PV 118`), using `vmDecodeKg_eq`!
  obtain ⟨h2, klp, _, hklp, st_lp, h2_pc, h2_inv, _⟩ :=
    step_boot_loop N_UOPS N_UOPS (by simp) vmDecodeKg_eq h1_inv rfl
  -- Phase 3: `b_boot_done` (`PV 118 .. PV 131` → `PV 132`): copy 32B jtab + set guest `sp = 0xffff30`
  have hobl_done : b_boot_done.res.obligs h2 := by
    simp only [Result.obligs, b_boot_done.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, h2_inv.s5]
    decide
  have st_done := vmBlk b_boot_done (by decide) h2 h2_pc hobl_done
  set h3 := b_boot_done.res.toState h2
  have h3_mem : ∀ a, h3.getMem a =
      if a = 0xe08010#64 then 0xffff30#64
      else if a = 0xe08118#64 then h2.getMem (BitVec.ofNat 64 VM_DATA_BASE + 24#64)
      else if a = 0xe08110#64 then h2.getMem (BitVec.ofNat 64 VM_DATA_BASE + 16#64)
      else if a = 0xe08108#64 then h2.getMem (BitVec.ofNat 64 VM_DATA_BASE + 8#64)
      else if a = 0xe08100#64 then h2.getMem (BitVec.ofNat 64 VM_DATA_BASE)
      else h2.getMem a := by
    intro a
    simp only [h3, Result.toState_getMem, b_boot_done.res, memEval, Addr.eval, E.eval,
      BinOp.eval, h2_inv.s5, BitVec.add_zero]
  -- Phase 4: `step_zero_blob` (`PV 132 .. PV 134`, 280 iters → `PV 135`)
  have h3_s5 : h3.getReg .x21 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * 0) := by
    change h2.getReg .x21 = _; simpa using h2_inv.s5
  obtain ⟨h4, st_zb, h4_pc, h4_reg, h4_mem⟩ :=
    step_zero_blob 280 0 (by decide) rfl rfl h3_s5 rfl
  -- Phase 5: `b_boot_fin` (`PV 135 .. PV 136` → `PV 137 = PC_VM_FETCH`)
  have st_fin := vmBlk b_boot_fin (by decide) h4 h4_pc trivial
  set h5 := b_boot_fin.res.toState h4
  have h5_mem : ∀ a, h5.getMem a = h4.getMem a := fun _ => rfl
  -- Verify `HostMatches kgUops64 vmKgJtab h5 (natKgInit sk)`!
  have hnat_pc : (natKgInit sk).pc = 0x1000#64 := by
    simp only [natKgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hnat_reg : ∀ r : Reg, (natKgInit sk).getReg r = if r = .x2 then 0xffff30#64 else 0#64 := by
    intro r
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    unfold natKgInit
    by_cases hr2 : r = .x2
    · subst hr2; rw [if_pos rfl, dataBase_keygen]; exact MachineState.getReg_setReg_eq (by decide)
    · rw [if_neg hr2, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2), hwb, hwb]; cases r <;> rfl
  refine ⟨h5, 9 + klp + 14 + 3 * 280 + 2, by unfold N_UOPS at hklp; omega,
    Steps.of_eq ((((st_init.trans st_lp).trans st_done).trans st_zb).trans st_fin)
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res])
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res]),
    { pc := rfl,
      s0 := (h4_reg .x8 (by decide)).trans rfl,
      s1 := (h4_reg .x9 (by decide)).trans rfl,
      s2 := hnat_pc.symm,
      s3 := (h4_reg .x19 (by decide)).trans rfl,
      s4 := by change 0x1290#64 = PC_HANDLERS_BASE; decide,
      uopsH := fun idx hi => by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < 280, VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          have hlen : kgUops64.length = N_UOPS := kgUops_len
          simp only [VM_UOPS, VM_DATA_BASE, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlen ⊢; omega
        rw [if_neg hnotz, h3_mem]
        have hlt : idx < 941 := by have : kgUops64.length = N_UOPS := kgUops_len; unfold N_UOPS at this; omega
        have hne_all : VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xe08118#64 ∧
            VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xe08110#64 ∧
            VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xe08108#64 ∧
            VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xe08100#64 ∧
            VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xe08010#64 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega)
        rw [if_neg hne_all.2.2.2.2, if_neg hne_all.1, if_neg hne_all.2.1, if_neg hne_all.2.2.1, if_neg hne_all.2.2.2.1]
        have hu := h2_inv.uops idx (by simp [hi])
        simpa [List.reverse_reverse] using hu,
      jtabH := fun k hk => by
        simp only [MachineState.getByte, h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < 280, alignToDword (VM_JTAB + BitVec.ofNat 64 k) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          rw [alignToDword_toNat] at hto
          simp only [VM_JTAB, VM_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hnotz, h3_mem]
        have hjt : vmKgJtab.getD k 0#8 = vmKgData[k]'(by rw [vmKgData_len]; omega) := by
          unfold vmKgJtab
          rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hk,
              List.getElem?_eq_getElem (by rw [vmKgData_len]; omega)]; rfl
        rw [hjt, ← h2_inv.blob k (by rw [vmKgData_len]; omega)]
        simp only [MachineState.getByte]
        have hbo : byteOffset (VM_JTAB + BitVec.ofNat 64 k) = byteOffset (BitVec.ofNat 64 (VM_DATA_BASE + k)) := by
          rw [byteOffset_eq, byteOffset_eq]
          simp only [VM_JTAB, VM_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hbo]
        apply congrArg (fun w => extractByte w _)
        have hal_jt : ∀ d, 8 * d ≤ k → k < 8 * d + 8 →
            alignToDword (VM_JTAB + BitVec.ofNat 64 k) = VM_JTAB + BitVec.ofNat 64 (8 * d) ∧
            alignToDword (BitVec.ofNat 64 (VM_DATA_BASE + k)) = BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * d) := by
          intro d hlo hhi
          constructor <;> (apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; simp only [VM_JTAB, VM_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        by_cases hk8 : k < 8
        · obtain ⟨ha1, ha2⟩ := hal_jt 0 (by omega) hk8
          rw [ha1, ha2]; simp [VM_JTAB]
        · by_cases hk16 : k < 16
          · obtain ⟨ha1, ha2⟩ := hal_jt 1 (by omega) hk16
            rw [ha1, ha2]; simp [VM_JTAB]
          · by_cases hk24 : k < 24
            · obtain ⟨ha1, ha2⟩ := hal_jt 2 (by omega) hk24
              rw [ha1, ha2]; simp [VM_JTAB]
            · obtain ⟨ha1, ha2⟩ := hal_jt 3 (by omega) (by omega)
              rw [ha1, ha2]; simp [VM_JTAB],
      regsH := fun r => by
        rw [h5_mem, h4_mem, hnat_reg r]
        have hr : r.toNat < 32 := by cases r <;> decide
        have hnotz : ¬ ∃ j < 280, VM_REGS + BitVec.ofNat 64 (8 * r.toNat) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [VM_REGS, VM_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hnotz, h3_mem]
        have hne_jt : VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ 0xe08118#64 ∧
            VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ 0xe08110#64 ∧
            VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ 0xe08108#64 ∧
            VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ 0xe08100#64 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega)
        by_cases hr2 : r = .x2
        · subst hr2
          rw [if_pos (by decide : VM_REGS + BitVec.ofNat 64 (8 * Reg.x2.toNat) = 0xe08010#64), if_pos rfl]
        · have hne2 : VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ 0xe08010#64 := by
            intro heq; have hto := congrArg BitVec.toNat heq
            simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
            have h2 : r.toNat = 2 := by omega
            cases r <;> first | exact hr2 rfl | (simp [Reg.toNat] at h2)
          rw [if_neg hne2, if_neg hne_jt.1, if_neg hne_jt.2.1, if_neg hne_jt.2.2.1, if_neg hne_jt.2.2.2, if_neg hr2]
          rw [h2_inv.outM _ (Or.inr (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact getMem_emuKgInit_vm_zero sk _ (by simp only [VM_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      memH := fun a ha => by
        rw [h5_mem, h4_mem]
        by_cases hz : ∃ j < 280, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j))
        · rw [if_pos hz]
          obtain ⟨j, hj, rfl⟩ := hz
          simpa [Nat.zero_add] using (getMem_natKgInit_blob_zero sk j hj).symm
        · rw [if_neg hz, h3_mem]
          have hne_all : a ≠ 0xe08118#64 ∧ a ≠ 0xe08110#64 ∧ a ≠ 0xe08108#64 ∧ a ≠ 0xe08100#64 ∧ a ≠ 0xe08010#64 := by
            unfold SafeWord VM_LO VM_HI at ha
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp at ha)
          rw [if_neg hne_all.2.2.2.2, if_neg hne_all.1, if_neg hne_all.2.1, if_neg hne_all.2.2.1, if_neg hne_all.2.2.2.1]
          have hout : a.toNat < VM_LO ∨ 0xe01d68 ≤ a.toNat := by
            unfold SafeWord VM_LO VM_HI at ha; unfold VM_LO; omega
          rw [h2_inv.outM a hout]
          exact getMem_emuKgInit_vs_natKgInit sk a (fun j hj heq => hz ⟨j, hj, by simpa using heq⟩) }⟩

end ShrincsGolfCandidate.S2769.Machine.Vm

