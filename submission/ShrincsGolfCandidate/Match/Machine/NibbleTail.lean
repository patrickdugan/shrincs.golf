import ShrincsGolfCandidate.Match.Machine.Rod

/-! # Boot common helpers + LZ77 suffix expander (`TailLZ`, dwords `103..177`, 600 bytes from 120 bytes) -/

namespace ShrincsGolfCandidate.S2769.Machine.NibbleTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Fast shared bitvector / memory / step lemmas -/

@[simp] theorem getReg_setPC_simp (s : MachineState) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := MachineState.getReg_setPC

@[simp] theorem getReg_setReg_simp (s : MachineState) (r1 r2 : Reg) (v : Word) :
    (s.setReg r1 v).getReg r2 = if r2 = r1 ∧ r1 ≠ .x0 then v else s.getReg r2 := by
  by_cases h : r2 = r1 ∧ r1 ≠ .x0
  · rw [if_pos h, h.1, MachineState.getReg_setReg_eq h.2]
  · rw [if_neg h]
    by_cases h1 : r1 = .x0
    · subst h1; simp [MachineState.setReg, MachineState.getReg]
    · exact MachineState.getReg_setReg_ne s r1 r2 v (fun he => h ⟨he.symm, h1⟩)

@[simp] theorem getReg_setByte (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := rfl

@[simp] theorem pc_setPC_simp (s : MachineState) (pc : Word) : (s.setPC pc).pc = pc := rfl

@[simp] theorem getReg_setMem_simp (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

@[simp] theorem memEval_nil (s : MachineState) (a : Word) : memEval s [] a = s.getMem a := rfl

@[simp] theorem toNat_zext64 (b : BitVec 8) : (b.zeroExtend 64).toNat = b.toNat := by
  have hlt : b.toNat < 256 := b.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega

theorem trunc8_zext64 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem trunc8_sext64 (b : BitVec 8) : (b.signExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

theorem pc_add_const (R : Word) (a b c : Word) (h : a + b = c) : R + a + b = R + c := by
  rw [BitVec.add_assoc, h]

theorem pc_reloc (R : Word) (a b c : Word) (h : a + (b - 0x1000#64) = c) :
    a + (R + b - 0x1000#64) = R + c := by
  have h1 : R + b - 0x1000#64 = R + (b - 0x1000#64) := by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [h1, BitVec.add_comm a (R + (b - 0x1000#64)), BitVec.add_assoc, BitVec.add_comm (b - 0x1000#64) a, h]

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem getByte_setPC (s : MachineState) (pc a : Word) : (s.setPC pc).getByte a = s.getByte a := rfl
theorem getByte_setReg (s : MachineState) (r : Reg) (v a : Word) : (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setReg]

theorem accessValid_1 {a : Word} (h : a.toNat < MEMORY_BYTES) : accessValid a 1 = true :=
  accessValid_of_nat a 1 (by omega) (by omega)

theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro he; have h1 := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h1; exact h h1

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1 ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

theorem mem_outside_setByte {s : MachineState} {p : Word} {b : BitVec 8} {lo hi : Nat}
    (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (hp : lo ≤ p.toNat ∧ p.toNat < hi)
    (wa : Word) (hwa : wa.toNat < lo ∨ hi ≤ wa.toNat) :
    (s.setByte p b).getMem wa = s.getMem wa := by
  apply getMem_setByte_ne; intro he
  have h1 := congrArg BitVec.toNat he
  rw [alignToDword_toNat] at h1; omega

theorem wordOfBytes (s : MachineState) (a : Nat) (hal : a % 8 = 0) (hra : a + 8 < 2 ^ 64) (w : Word)
    (h : ∀ b < 8, s.getByte (BitVec.ofNat 64 (a + b)) = extractByte w b) :
    s.getMem (BitVec.ofNat 64 a) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let addr := BitVec.ofNat 64 a
  have ha : addr.toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have he := getByte_aligned_eq s addr (by rw [ha]; exact hal) 0 (k / 8) (by omega) (by rw [ha]; omega)
  rw [ha, Nat.mul_zero, Nat.zero_add, show (BitVec.ofNat 64 (8 * 0)) = 0#64 from rfl, BitVec.add_zero] at he
  have hh : extractByte (s.getMem addr) (k / 8) = extractByte w (k / 8) := he.symm.trans (h _ (by omega))
  have eq := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) hh
  change (extractByte (s.getMem addr) (k / 8)).getLsbD (k % 8) = (extractByte w (k / 8)).getLsbD (k % 8) at eq
  rw [extractByte_getLsbD, extractByte_getLsbD, show (k / 8) * 8 + k % 8 = k by omega,
    decide_eq_true (show k % 8 < 8 by omega)] at eq
  simpa using eq

private theorem toInt_sext64 (b : BitVec 8) : (b.signExtend 64).toInt = b.toInt := by
  have hlt : b.toNat < 256 := b.isLt
  have hle : -128 ≤ b.toInt ∧ b.toInt < 128 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  simp only [BitVec.toInt_signExtend, show min 64 8 = 8 from rfl, show (2 ^ 8 : Nat) = 256 from rfl]
  unfold Int.bmod; dsimp; omega

theorem slt_sext64_zero_false (b : BitVec 8) (h : b.toNat < 128) :
    BitVec.slt (b.signExtend 64) 0#64 = false := by
  have hlt : b.toNat < 256 := b.isLt
  have h3 : b.toInt = (b.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  simp only [BitVec.slt, toInt_sext64, h3, show (0#64 : Word).toInt = 0 from rfl]
  exact decide_eq_false (by omega)

theorem slt_sext64_zero_true (b : BitVec 8) (h : 128 ≤ b.toNat) :
    BitVec.slt (b.signExtend 64) 0#64 = true := by
  have hlt : b.toNat < 256 := b.isLt
  have h3 : b.toInt = (b.toNat : Int) - 256 := by rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]; rfl
  simp only [BitVec.slt, toInt_sext64, h3, show (0#64 : Word).toInt = 0 from rfl]
  exact decide_eq_true (by omega)

theorem sext64_neg_of_ge128 (b : BitVec 8) (h : 128 ≤ b.toNat) :
    b.signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - (256 - b.toNat)) := by
  have hlt : b.toNat < 256 := b.isLt
  apply BitVec.eq_of_toInt_eq
  have h1 : (b.signExtend 64).toInt = (b.toNat : Int) - 256 := by
    rw [toInt_sext64, BitVec.toInt_eq_toNat_cond, if_neg (by omega)]; rfl
  have h2 : (BitVec.ofNat 64 (2 ^ 64 - (256 - b.toNat))).toInt = (b.toNat : Int) - 256 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    have h64 : 2 ^ 64 = 18446744073709551616 := by decide
    have h63 : 2 ^ 63 = 9223372036854775808 := by decide
    rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]; omega
  rw [h1, h2]

/-! ### LZ77 stream data facts (`vfData[256..375]` -> `roWords[103..177]`, 600 bytes) -/

def lzData (i : Nat) : Byte := vfData.getD (288 + i) 0#8
def roByte (m : Nat) : Byte := extractByte (roWords.getD (m / 8) 0) (m % 8)

def lzSrcOffs : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 37, 38, 40, 42, 43, 44, 45, 46,
  47, 49, 51, 52, 53, 55, 57, 59, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74,
  75, 76, 78, 79, 81, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99,
  101, 103, 104, 105, 107, 108, 110, 111, 112, 114, 116, 118, 120, 122, 124
]
def lzDstOffs : List Nat := [
  824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843,
  864, 865, 866, 867, 868, 869, 870, 871, 874, 897, 905, 906, 929, 930, 960, 965, 966, 967, 968, 969,
  970, 997, 1000, 1001, 1002, 1024, 1033, 1066, 1095, 1096, 1097, 1098, 1127, 1191, 1192, 1193, 1194, 1195, 1196, 1197,
  1198, 1199, 1204, 1205, 1217, 1236, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1289, 1290, 1291, 1292, 1293, 1294, 1295,
  1302, 1307, 1308, 1309, 1312, 1313, 1316, 1317, 1318, 1330, 1354, 1383, 1390, 1403, 1424
]

def lzSrc (t : Nat) : Nat := lzSrcOffs.getD t 0
def lzDst (t : Nat) : Nat := lzDstOffs.getD t 824

def lzVfSteps (t : Nat) : Nat :=
  let b := (lzData (lzSrc t)).toNat
  if b < 128 then 7 else 7 + 6 * (256 - b)

def lzSgSteps (t : Nat) : Nat :=
  let b := (lzData (lzSrc t)).toNat
  if b < 128 then 6 else 8 + 6 * (256 - b)

def lzVfStepsFrom (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => lzVfSteps t + lzVfStepsFrom (t + 1) n

def lzSgStepsFrom (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => lzSgSteps t + lzSgStepsFrom (t + 1) n

theorem lzVfSteps_all : lzVfStepsFrom 0 94 = 3874 := by decide +kernel
theorem lzSgSteps_all : lzSgStepsFrom 0 94 = 3840 := by decide +kernel

/-- Validity and in-place non-overlap certificate for token `t < 94` (valid for any `srcBase ≥ 0xffff7a`). -/
abbrev LzTokOk (t : Nat) : Prop :=
  let k := lzSrc t
  let k' := lzSrc (t + 1)
  let o := lzDst t
  let o' := lzDst (t + 1)
  let b := (lzData k).toNat
  k < 124 ∧ k' ≤ 124 ∧ 824 ≤ o ∧ o < o' ∧ o' ≤ 1424 ∧
  (if b < 128 then
    k' = k + 1 ∧ o' = o + 1 ∧ roByte o = lzData k
  else
    k + 1 < 124 ∧ k' = k + 2 ∧
    let len := 256 - b
    let d := (lzData (k + 1)).toNat
    0 < d ∧ d ≤ o ∧ o' = o + len ∧
    ∀ j ∈ List.range len, roByte (o + j) = roByte (o + j - d)) ∧
  (t + 1 < 94 → 0xfffa70 + o' ≤ 0xffff7a + k') ∧
  (t + 1 = 94 → k' = 124 ∧ o' = 1424)

theorem lzTokOk_all : ∀ t < 94, LzTokOk t := by decide +kernel

/-- Convert 103 dwords of `roWords` at `0xfffa70` into byte-level prefix hypothesis for `TailLZ`. -/
theorem roPreBytes_of_words {s : MachineState}
    (h : ∀ k < 103, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = roWords.getD k 0) :
    ∀ m < 824, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m := by
  intro m hm
  have he := getByte_aligned_eq s (BitVec.ofNat 64 0xfffa70) (by decide) (m / 8) (m % 8) (by omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  rw [bv_ofNat_add, show (BitVec.ofNat 64 0xfffa70).toNat = 0xfffa70 from rfl, show 0xfffa70 + (8 * (m / 8) + m % 8) = 0xfffa70 + m by omega] at he
  rw [he, h (m / 8) (by omega)]; rfl

/-! ### Shared 6-word copy loop (`lbu x28, 0(x7); addi x7, 1; sb x28, 0(x6); addi x6, 1; addi x5, 1; bne x5, x0, -20`) -/

def cpLoopWords : List (BitVec 32) := [0x0003ce03#32, 0x00138393#32, 0x01c30023#32, 0x00130313#32, 0x00128293#32, 0xfe0296e3#32]

private def cpInc7Words : List (BitVec 32) := (cpLoopWords.drop 1).take 1
private def cpNextWords : List (BitVec 32) := (cpLoopWords.drop 3).take 3

shrincs_block cpSymInc7 := symRun {} cpInc7Words 0x1000#64 2
shrincs_block cpSymNext := symRun {} cpNextWords 0x1000#64 4
private theorem cpIndepInc7 : allPcIndep cpInc7Words = true := rfl
private theorem cpIndepNext : allPcIndep cpNextWords = true := rfl
private theorem cpPresInc7 : regFilePreserved [.x7] cpSymInc7.res.st.regs = true := rfl
private theorem cpPresNext : regFilePreserved [.x5, .x6] cpSymNext.res.st.regs = true := rfl

private theorem lz_copy_loop {img : Image} {R : Word} (hcode : CodeAt img R cpLoopWords)
    {d oEnd : Nat} (hd : 0 < d) (hoEnd : oEnd ≤ 1424) :
    ∀ n ≤ oEnd, ∀ (s : MachineState),
      n > 0 → d ≤ oEnd - n → 824 ≤ oEnd - n →
      s.pc = R →
      s.getReg .x5 = BitVec.ofNat 64 (2 ^ 64 - n) →
      s.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + (oEnd - n) - d) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + (oEnd - n)) →
      (∀ m < oEnd - n, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) →
      (∀ m, oEnd - n ≤ m → m < oEnd → roByte m = roByte (m - d)) →
      ∃ t, Steps img s (6 * n) (6 * n) t ∧
        t.pc = R + 24#64 ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + oEnd) ∧
        RegsPreserved [.x5, .x6, .x7, .x28] s t ∧
        (∀ m < oEnd, t.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) ∧
        (∀ a : Word, a.toNat < 0xfffa70 + (oEnd - n) ∨ 0xfffa70 + oEnd ≤ a.toNat → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, wa.toNat < 0xfffda8 → t.getMem wa = s.getMem wa) := by
  intro n
  induction n with
  | zero => intro _ _ hgt; omega
  | succ n ih =>
    intro hn s _ hdo h824 hpc hx5 hx7 hx6 hout hrec
    set pos := oEnd - (n + 1)
    have hf0 : fetch img s = some (.base (.LBU .x28 .x7 0#12)) := by
      rw [CodeAt.fetch_at hcode 0 _ rfl s (by rw [hpc]; simp)]; rfl
    have ha0 : s.getReg .x7 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + (pos - d)) := by
      rw [hx7, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; congr 1; omega
    have st0 := Steps.of_lbu hf0 (by rw [ha0]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s1 := (s.setReg .x28 ((s.getByte (s.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have hs1r : RegsPreserved [.x28] s s1 := fun r hr => by
      have hne : r ≠ .x28 := fun he => hr (by simp [he]); simp [s1, hne]
    have st1 := symRun_reloc cpSymInc7 cpIndepInc7 (CodeAt.sub hcode 1 1 (by decide)) s1 (by simp [s1, hpc]) trivial
    set s2 := cpSymInc7.res.st.toState s1 (cpSymInc7.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 1)) - 0x1000#64))
    have hs2r : RegsPreserved [.x7, .x28] s s2 :=
      hs1r.trans (SymState.regsPreserved cpPresInc7 s1 _) (by decide) (by decide)
    have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by simp [s2, SymState.toState_getMem, cpSymInc7.res, s1]
    have hs2_pc : s2.pc = R + 8#64 := by simp only [s2, SymState.toState_pc, cpSymInc7.res, E.eval]; exact pc_reloc R 4100#64 4#64 8#64 (by decide)
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + pos) := (hs2r .x6 (by decide)).trans hx6
    have hs2_x28 : (s2.getReg .x28).truncate 8 = roByte pos := by
      have h28 : s2.getReg .x28 = (s.getByte (BitVec.ofNat 64 (0xfffa70 + (pos - d)))).zeroExtend 64 := by
        simp [s2, SymState.toState_getReg, cpSymInc7.res, RegFile.get, E.eval, s1, ha0]
      rw [h28, trunc8_zext64, hout (pos - d) (by omega), ← hrec pos (by omega) (by omega)]
    have hf2 : fetch img s2 = some (.base (.SB .x6 .x28 0#12)) := by
      rw [CodeAt.fetch_at hcode 2 _ rfl s2 hs2_pc]; rfl
    have ha2 : s2.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + pos) := by
      rw [hs2_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have st2 := Steps.of_sb hf2 (by rw [ha2]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 0#12) ((s2.getReg .x28).truncate 8)).setPC (s2.pc + 4#64)
    have st3 := symRun_reloc cpSymNext cpIndepNext (CodeAt.sub hcode 3 3 (by decide)) s3
      (by simp only [s3, pc_setPC_simp, hs2_pc]; exact pc_add_const R 8#64 4#64 12#64 (by decide)) trivial
    set s4 := cpSymNext.res.st.toState s3 (cpSymNext.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
    have hs4r : RegsPreserved [.x5, .x6, .x7, .x28] s s4 := by
      have hr3 : RegsPreserved [.x7, .x28] s s3 := fun r hr => by simpa [s3] using hs2r r hr
      exact hr3.trans (SymState.regsPreserved cpPresNext s3 _) (by decide) (by decide)
    have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by simp [s4, SymState.toState_getMem, cpSymNext.res]
    have hstep6 : Steps img s 6 6 s4 := ((st0.trans st1).trans st2).trans st3
    have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + (pos + 1)) := by
      simp [s4, SymState.toState_getReg, cpSymNext.res, RegFile.get, E.eval, BinOp.eval, s3, hs2_x6, ← BitVec.ofNat_add,
        show 0xfffa70 + pos + 1 = 0xfffa70 + (pos + 1) by omega]
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + (pos + 1) - d) := by
      simp [s4, SymState.toState_getReg, cpSymNext.res, RegFile.get, E.eval, s3, s2, cpSymInc7.res, BinOp.eval, s1, hx7, ← BitVec.ofNat_add]
      congr 1; omega
    have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (2 ^ 64 - n) := by
      have h5 : s4.getReg .x5 = BitVec.ofNat 64 (2 ^ 64 - (n + 1)) + 1#64 := by
        simp [s4, SymState.toState_getReg, cpSymNext.res, RegFile.get, E.eval, BinOp.eval, s3, s2, cpSymInc7.res, s1, hx5]
      rw [h5]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : n + 1 ≤ 1424 := by omega
      have h64 : 2 ^ 64 = 18446744073709551616 := by decide
      omega
    have hs4_out : ∀ m < pos + 1, s4.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m := by
      intro m hm
      rw [getByte_of_memEq hs4_mem]; simp only [s3, getByte_setPC]
      by_cases heq : m = pos
      · subst heq; rw [← ha2, getByte_setByte_eq, hs2_x28]
      · rw [getByte_setByte_ne _ _ _ _ (by rw [ha2]; exact ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hs2_mem]
        exact hout m (by omega)
    have hs4_bpres : ∀ a : Word, a.toNat < 0xfffa70 + pos ∨ 0xfffa70 + (pos + 1) ≤ a.toNat → s4.getByte a = s.getByte a := by
      intro a ha
      rw [getByte_of_memEq hs4_mem]; simp only [s3, getByte_setPC]
      rw [getByte_setByte_ne _ _ _ _ (fun h => by rw [h, ha2, bv_ofNat_toNat_of_lt (by omega)] at ha; omega), getByte_of_memEq hs2_mem]
    have hs4_mpres : ∀ wa : Word, wa.toNat < 0xfffda8 → s4.getMem wa = s.getMem wa := by
      intro wa hwa
      rw [hs4_mem]; simp only [s3, MachineState.getMem_setPC]
      rw [mem_outside_setByte (lo := 0xfffda8) (hi := 0x1000000) (by decide) (by decide)
        (by rw [ha2, bv_ofNat_toNat_of_lt (by omega)]; omega) wa (Or.inl hwa), hs2_mem]
    cases n with
    | zero =>
      have hpc4 : s4.pc = R + 24#64 := by
        have h : s4.pc = (if (BitVec.ofNat 64 (2 ^ 64 - 1) + 1#64 != 0#64) = true then 4084#64 else 4108#64) + (R + BitVec.ofNat 64 (4 * 3) - 0x1000#64) := by
          simp [s4, SymState.toState_pc, SymState.toState_getReg, cpSymNext.res, E.eval, BinOp.eval, CmpOp.eval, s3, s2, cpSymInc7.res, RegFile.get, s1, hx5]
        have hzero : BitVec.ofNat 64 (2 ^ 64 - 1) + 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
        rw [h, hzero, bne_self_eq_false, if_neg (by decide)]
        exact pc_reloc R 4108#64 12#64 24#64 (by decide)
      have hpos_end : pos + 1 = oEnd := by omega
      rw [hpos_end] at hs4_x6 hs4_out hs4_bpres
      exact ⟨s4, hstep6, hpc4, hs4_x6, hs4r, hs4_out, hs4_bpres, hs4_mpres⟩
    | succ n' =>
      have hpc4 : s4.pc = R := by
        have h : s4.pc = (if (BitVec.ofNat 64 (2 ^ 64 - (n' + 1 + 1)) + 1#64 != 0#64) = true then 4084#64 else 4108#64) + (R + BitVec.ofNat 64 (4 * 3) - 0x1000#64) := by
          simp [s4, SymState.toState_pc, SymState.toState_getReg, cpSymNext.res, E.eval, BinOp.eval, CmpOp.eval, s3, s2, cpSymInc7.res, RegFile.get, s1, hx5]
        have hne : BitVec.ofNat 64 (2 ^ 64 - (n' + 1 + 1)) + 1#64 ≠ 0#64 := by
          intro h0; have h1 := congrArg BitVec.toNat h0
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
          have : n' + 1 + 1 ≤ 1424 := by omega
          have h64 : 2 ^ 64 = 18446744073709551616 := by decide
          omega
        rw [h, if_pos (bne_iff_ne.mpr hne)]
        have h0 := pc_reloc R 4084#64 12#64 0#64 (by decide)
        simpa using h0
      have hpos1 : pos + 1 = oEnd - (n' + 1) := by omega
      rw [hpos1] at hs4_x6 hs4_x7 hs4_out
      obtain ⟨t, stT, pT, t6, tr, tout, tbpres, tmpres⟩ :=
        ih (by omega) s4 (by omega) (by omega) (by omega) hpc4 hs4_x5 hs4_x7 hs4_x6 hs4_out
          (fun m hm1 hm2 => hrec m (by omega) hm2)
      refine ⟨t, by simpa [show 6 + 6 * (n' + 1) = 6 * (n' + 1 + 1) by omega] using hstep6.trans stT,
        pT, t6, hs4r.trans tr (fun _ h => h) (fun _ h => h), tout,
        fun a ha => (tbpres a (by omega)).trans (hs4_bpres a (by omega)),
        fun wa hwa => (tmpres wa hwa).trans (hs4_mpres wa hwa)⟩

/-! ### Verify contiguous 16-word `TailLZ` (`vfWords`) -/

def vfWords : List (BitVec 32) := [0x00010283#32, 0x00110113#32, 0x0002c863#32, 0x00530023#32, 0x00130313#32, 0x0280006f#32, 0x00014383#32, 0x00110113#32, 0x407303b3#32, 0x0003ce03#32, 0x00138393#32, 0x01c30023#32, 0x00130313#32, 0x00128293#32, 0xfe0296e3#32, 0xfc4312e3#32]

private def vfDispWords : List (BitVec 32) := (vfWords.drop 1).take 2
private def vfLitEndWords : List (BitVec 32) := (vfWords.drop 4).take 2
private def vfCpPrepWords : List (BitVec 32) := (vfWords.drop 7).take 2
private def vfChkWords : List (BitVec 32) := (vfWords.drop 15).take 1

shrincs_block vfSymDisp := symRun {} vfDispWords 0x1000#64 3
shrincs_block vfSymLitEnd := symRun {} vfLitEndWords 0x1000#64 3
shrincs_block vfSymCpPrep := symRun {} vfCpPrepWords 0x1000#64 3
shrincs_block vfSymChk := symRun {} vfChkWords 0x1000#64 2

private theorem vfIndepDisp : allPcIndep vfDispWords = true := rfl
private theorem vfIndepLitEnd : allPcIndep vfLitEndWords = true := rfl
private theorem vfIndepCpPrep : allPcIndep vfCpPrepWords = true := rfl
private theorem vfIndepChk : allPcIndep vfChkWords = true := rfl
private theorem vfPresDisp : regFilePreserved [.x2] vfSymDisp.res.st.regs = true := rfl
private theorem vfPresLitEnd : regFilePreserved [.x6] vfSymLitEnd.res.st.regs = true := rfl
private theorem vfPresCpPrep : regFilePreserved [.x2, .x7] vfSymCpPrep.res.st.regs = true := rfl
private theorem vfPresChk : regFilePreserved [] vfSymChk.res.st.regs = true := rfl

private theorem vf_tok_step {img : Image} {R : Word} (hcode : CodeAt img R vfWords)
    (srcBase : Nat) (hsb_lo : 0xffff7a ≤ srcBase) (hsb_hi : srcBase + 124 ≤ 0x1000000)
    (t : Nat) (ht : t < 94) (s : MachineState)
    (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (srcBase + lzSrc t))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst t))
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (hsrc : ∀ j, lzSrc t ≤ j → j < 124 → s.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j)
    (hout : ∀ m < lzDst t, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) :
    ∃ u, Steps img s (lzVfSteps t) (lzVfSteps t) u ∧
      u.pc = R + (if t + 1 < 94 then 0#64 else 64#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (srcBase + lzSrc (t + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28] s u ∧
      (∀ j, lzSrc (t + 1) ≤ j → j < 124 → u.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j) ∧
      (∀ m < lzDst (t + 1), u.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) ∧
      (∀ wa : Word, wa.toNat < 0xfffda8 → u.getMem wa = s.getMem wa) := by
  have hok := lzTokOk_all t ht
  dsimp only [LzTokOk] at hok
  obtain ⟨hklt, hk'le, h824, hlt, hoEnd, hbody, hgap, hfinal⟩ := hok
  set b := lzData (lzSrc t)
  have hdisp : ∃ s2, Steps img s 3 3 s2 ∧
      s2.pc = R + (if b.toNat < 128 then 12#64 else 24#64) ∧
      s2.getReg .x5 = b.signExtend 64 ∧
      s2.getReg .x2 = BitVec.ofNat 64 (srcBase + (lzSrc t + 1)) ∧
      RegsPreserved [.x2, .x5] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
    have hf0 : fetch img s = some (.base (.LB .x5 .x2 0#12)) := by
      rw [CodeAt.fetch_at hcode 0 _ rfl s (by rw [hpc]; simp)]; rfl
    have ha0 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + lzSrc t) := by
      rw [hx2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have st0 := Steps.of_lb hf0 (by rw [ha0]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s1 := (s.setReg .x5 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC (s.pc + 4#64)
    have hr1 : RegsPreserved [.x5] s s1 := fun r hr => by
      have hne : r ≠ .x5 := fun he => hr (by simp [he]); simp [s1, hne]
    have st1 := symRun_reloc vfSymDisp vfIndepDisp (CodeAt.sub hcode 1 2 (by decide)) s1 (by simp [s1, hpc]) trivial
    set s2 := vfSymDisp.res.st.toState s1 (vfSymDisp.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 1)) - 0x1000#64))
    refine ⟨s2, st0.trans st1, ?_,
      by simp [s2, SymState.toState_getReg, vfSymDisp.res, RegFile.get, E.eval, s1, ha0, hsrc (lzSrc t) le_rfl hklt, b],
      by simp [s2, SymState.toState_getReg, vfSymDisp.res, RegFile.get, E.eval, BinOp.eval, s1, hx2, ← BitVec.ofNat_add, show srcBase + lzSrc t + 1 = srcBase + (lzSrc t + 1) by omega],
      hr1.trans (SymState.regsPreserved vfPresDisp s1 _) (by decide) (by decide),
      fun a => by simp [s2, SymState.toState_getMem, vfSymDisp.res, s1]⟩
    have hpc_raw : s2.pc = (if BitVec.slt (b.signExtend 64) 0#64 = true then 4116#64 else 4104#64) + (R + BitVec.ofNat 64 (4 * 1) - 0x1000#64) := by
      simp [s2, SymState.toState_pc, vfSymDisp.res, E.eval, CmpOp.eval, s1, ha0, hsrc (lzSrc t) le_rfl hklt, b]
    rw [hpc_raw]
    by_cases hlt' : b.toNat < 128
    · rw [if_pos hlt', slt_sext64_zero_false b hlt']; exact pc_reloc R 4104#64 4#64 12#64 (by decide)
    · rw [if_neg hlt', slt_sext64_zero_true b (by omega)]; exact pc_reloc R 4116#64 4#64 24#64 (by decide)
  obtain ⟨s2, st01, hs2_pc, hs2_x5, hs2_x2, hs2r, hs2_mem⟩ := hdisp
  have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst t) := (hs2r .x6 (by decide)).trans hx6
  have hs2_x15 : s2.getReg .x4 = 0x1000000#64 := (hs2r .x4 (by decide)).trans hx15
  have hChk : ∀ (w : MachineState), w.pc = R + 60#64 →
      w.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) →
      w.getReg .x4 = 0x1000000#64 →
      ∃ u, Steps img w 1 1 u ∧
        u.pc = R + (if t + 1 < 94 then 0#64 else 64#64) ∧
        RegsPreserved [] w u ∧ (∀ a, u.getMem a = w.getMem a) := by
    intro w hwpc hw6 hw15
    have st15 := symRun_reloc vfSymChk vfIndepChk (CodeAt.sub hcode 15 1 (by decide)) w hwpc trivial
    set u := vfSymChk.res.st.toState w (vfSymChk.res.pc.eval w + ((R + BitVec.ofNat 64 (4 * 15)) - 0x1000#64))
    refine ⟨u, st15, ?_, SymState.regsPreserved vfPresChk w _, fun a => by simp [u, SymState.toState_getMem, vfSymChk.res]⟩
    have hpcu : u.pc = (if (w.getReg .x6 != w.getReg .x4) = true then 4036#64 else 4100#64) + (R + 60#64 - 0x1000#64) := by
      simp [u, SymState.toState_pc, vfSymChk.res, E.eval, CmpOp.eval]
    rw [hpcu, hw6, hw15]
    by_cases hmore : t + 1 < 94
    · rw [if_pos hmore]
      have h1 := hgap hmore
      rw [if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide)))]
      exact pc_reloc R 4036#64 60#64 0#64 (by decide)
    · rw [if_neg hmore]
      have ⟨_, h1424⟩ := hfinal (by omega)
      have heq : BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) = 0x1000000#64 := by congr 1; omega
      rw [heq, bne_self_eq_false, if_neg (by decide)]
      exact pc_reloc R 4100#64 60#64 64#64 (by decide)
  by_cases hlit : b.toNat < 128
  · rw [if_pos hlit] at hbody hs2_pc
    obtain ⟨hk', ho', hval⟩ := hbody
    have hf3 : fetch img s2 = some (.base (.SB .x6 .x5 0#12)) := by rw [CodeAt.fetch_at hcode 3 _ rfl s2 hs2_pc]; rfl
    have ha3 : s2.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + lzDst t) := by
      rw [hs2_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have st3 := Steps.of_sb hf3 (by rw [ha3]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 0#12) ((s2.getReg .x5).truncate 8)).setPC (s2.pc + 4#64)
    have st4 := symRun_reloc vfSymLitEnd vfIndepLitEnd (CodeAt.sub hcode 4 2 (by decide)) s3
      (by simp only [s3, pc_setPC_simp, hs2_pc]; exact pc_add_const R 12#64 4#64 16#64 (by decide)) trivial
    set s4 := vfSymLitEnd.res.st.toState s3 (vfSymLitEnd.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64))
    have hs4r : RegsPreserved [.x2, .x5, .x6] s s4 := by
      have hr3 : RegsPreserved [.x2, .x5] s s3 := fun r hr => by simpa [s3] using hs2r r hr
      exact hr3.trans (SymState.regsPreserved vfPresLitEnd s3 _) (by decide) (by decide)
    have hs4_pc : s4.pc = R + 60#64 := by simp only [s4, SymState.toState_pc, vfSymLitEnd.res, E.eval]; exact pc_reloc R 4140#64 16#64 60#64 (by decide)
    have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) := by
      simp [s4, SymState.toState_getReg, vfSymLitEnd.res, RegFile.get, E.eval, BinOp.eval, s3, hs2_x6, ← BitVec.ofNat_add, ho', show 0xfffa70 + lzDst t + 1 = 0xfffa70 + (lzDst t + 1) by omega]
    have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by simp [s4, SymState.toState_getMem, vfSymLitEnd.res]
    obtain ⟨u, st5, upc, ur, umem⟩ := hChk s4 hs4_pc hs4_x6 ((hs4r .x4 (by decide)).trans hx15)
    have hsteps : lzVfSteps t = 7 := by unfold lzVfSteps; rw [if_pos hlit]
    rw [hsteps]
    refine ⟨u, ((st01.trans st3).trans st4).trans st5, upc,
      by rw [ur .x2 (by simp), (SymState.regsPreserved vfPresLitEnd s3 _) .x2 (by decide)]; simp [s3, hs2_x2, hk'],
      (ur .x6 (by simp)).trans hs4_x6,
      hs4r.trans ur (by decide) (by decide), ?_, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hmore : t + 1 < 94
      · have h1 := hgap hmore
        rw [getByte_of_memEq umem, getByte_of_memEq hs4_mem]; simp only [s3, getByte_setPC]
        rw [getByte_setByte_ne _ _ _ _ (by rw [ha3]; exact ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hs2_mem]
        exact hsrc j (by omega) hj2
      · have ⟨h120, _⟩ := hfinal (by omega); omega
    · intro m hm
      rw [getByte_of_memEq umem, getByte_of_memEq hs4_mem]; simp only [s3, getByte_setPC]
      by_cases heq : m = lzDst t
      · subst heq; rw [← ha3, getByte_setByte_eq, hs2_x5, trunc8_sext64, hval]
      · rw [getByte_setByte_ne _ _ _ _ (by rw [ha3]; exact ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hs2_mem]
        exact hout m (by omega)
    · intro wa hwa
      rw [umem, hs4_mem]; simp only [s3, MachineState.getMem_setPC]
      rw [mem_outside_setByte (lo := 0xfffda8) (hi := 0x1000000) (by decide) (by decide)
        (by rw [ha3, bv_ofNat_toNat_of_lt (by omega)]; omega) wa (Or.inl hwa), hs2_mem]
  · rw [if_neg hlit] at hbody hs2_pc
    obtain ⟨hk1, hk', hd0, hdle, ho', hrec⟩ := hbody
    set len := 256 - b.toNat
    set d := (lzData (lzSrc t + 1)).toNat
    have hprep : ∃ s4, Steps img s2 3 3 s4 ∧
        s4.pc = R + 36#64 ∧
        s4.getReg .x5 = BitVec.ofNat 64 (2 ^ 64 - len) ∧
        s4.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + (lzDst (t + 1) - len) - d) ∧
        s4.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + (lzDst (t + 1) - len)) ∧
        s4.getReg .x2 = BitVec.ofNat 64 (srcBase + lzSrc (t + 1)) ∧
        RegsPreserved [.x2, .x7] s2 s4 ∧ (∀ a, s4.getMem a = s.getMem a) := by
      have hf6 : fetch img s2 = some (.base (.LBU .x7 .x2 0#12)) := by rw [CodeAt.fetch_at hcode 6 _ rfl s2 hs2_pc]; rfl
      have ha6 : s2.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + (lzSrc t + 1)) := by
        rw [hs2_x2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have st6 := Steps.of_lbu hf6 (by rw [ha6]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
      set s3 := (s2.setReg .x7 ((s2.getByte (s2.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
      have hr3 : RegsPreserved [.x7] s2 s3 := fun r hr => by
        have hne : r ≠ .x7 := fun he => hr (by simp [he]); simp [s3, hne]
      have st7 := symRun_reloc vfSymCpPrep vfIndepCpPrep (CodeAt.sub hcode 7 2 (by decide)) s3
        (by simp only [s3, pc_setPC_simp, hs2_pc]; exact pc_add_const R 24#64 4#64 28#64 (by decide)) trivial
      set s4 := vfSymCpPrep.res.st.toState s3 (vfSymCpPrep.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 7)) - 0x1000#64))
      refine ⟨s4, st6.trans st7,
        by simp only [s4, SymState.toState_pc, vfSymCpPrep.res, E.eval]; exact pc_reloc R 4104#64 28#64 36#64 (by decide),
        by have h5 : s4.getReg .x5 = b.signExtend 64 := by simp [s4, SymState.toState_getReg, vfSymCpPrep.res, RegFile.get, E.eval, s3, hs2_x5]
           rw [h5]; exact sext64_neg_of_ge128 b (by omega),
        ?_,
        by simp [s4, SymState.toState_getReg, vfSymCpPrep.res, RegFile.get, E.eval, s3, hs2_x6, show lzDst (t + 1) - len = lzDst t by omega],
        by simp [s4, SymState.toState_getReg, vfSymCpPrep.res, RegFile.get, E.eval, BinOp.eval, s3, hs2_x2, ← BitVec.ofNat_add, hk', show srcBase + (lzSrc t + 1) + 1 = srcBase + (lzSrc t + 2) by omega],
        hr3.trans (SymState.regsPreserved vfPresCpPrep s3 _) (by decide) (by decide),
        fun a => by simp [s4, SymState.toState_getMem, vfSymCpPrep.res, s3, hs2_mem]⟩
      have h7 : s4.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + lzDst t) - (lzData (lzSrc t + 1)).zeroExtend 64 := by
        simp [s4, SymState.toState_getReg, vfSymCpPrep.res, RegFile.get, E.eval, BinOp.eval, s3, hs2_x6, ha6, getByte_of_memEq hs2_mem, hsrc (lzSrc t + 1) (by omega) hk1]
      have hd_eq : (lzData (lzSrc t + 1)).zeroExtend 64 = BitVec.ofNat 64 d := by apply BitVec.eq_of_toNat_eq; simp [d]
      rw [h7, hd_eq, bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
    obtain ⟨s4, stP, hs4_pc, hs4_x5, hs4_x7, hs4_x6, hs4_x2, hs4r, hs4_mem⟩ := hprep
    have hcpC : CodeAt img (R + 36#64) cpLoopWords := by
      have h := CodeAt.sub hcode 9 6 (by decide)
      have he : (vfWords.drop 9).take 6 = cpLoopWords := by decide +kernel
      rw [he] at h; exact h
    have hlen_pos : len > 0 := by have := b.isLt; omega
    obtain ⟨s5, stL, p5, r6, rL, m5, bpres5, mpres5⟩ :=
      lz_copy_loop hcpC hd0 hoEnd len (by omega) s4 hlen_pos (by omega) (by omega)
        hs4_pc hs4_x5 hs4_x7 hs4_x6
        (fun m hm => (getByte_of_memEq hs4_mem _).trans (hout m (by omega)))
        (fun m hm1 hm2 => by
          have hmem : m - lzDst t ∈ List.range len := List.mem_range.mpr (by omega)
          simpa [show lzDst t + (m - lzDst t) = m by omega] using hrec (m - lzDst t) hmem)
    have h5r : RegsPreserved [.x2, .x5, .x6, .x7, .x28] s s5 :=
      (RegsPreserved.trans (c := [.x2, .x5, .x7]) hs2r hs4r (by decide) (by decide)).trans rL (by decide) (by decide)
    obtain ⟨u, st15, upc, ur, umem⟩ := hChk s5
      (by rw [p5]; exact pc_add_const R 36#64 24#64 60#64 (by decide)) r6 ((h5r .x4 (by decide)).trans hx15)
    have hsteps : lzVfSteps t = 7 + 6 * len := by unfold lzVfSteps; rw [if_neg hlit]
    rw [hsteps]
    have hcomb : Steps img s (7 + 6 * len) (7 + 6 * len) u := by
      have h1 := ((st01.trans stP).trans stL).trans st15
      have hs : 3 + 3 + 6 * len + 1 = 7 + 6 * len := by omega
      rw [hs] at h1; exact h1
    refine ⟨u, hcomb, upc,
      (ur .x2 (by simp)).trans ((rL .x2 (by decide)).trans hs4_x2),
      (ur .x6 (by simp)).trans r6,
      h5r.trans ur (fun _ h => h) (by decide), ?_, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hmore : t + 1 < 94
      · have h1 := hgap hmore
        rw [getByte_of_memEq umem, bpres5 _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), getByte_of_memEq hs4_mem]
        exact hsrc j (by omega) hj2
      · have ⟨h120, _⟩ := hfinal (by omega); omega
    · intro m hm; rw [getByte_of_memEq umem]; exact m5 m hm
    · intro wa hwa; rw [umem, mpres5 wa hwa, hs4_mem]

/-- Full specification of contiguous 16-word `TailLZ` (used in `verifyImage`). -/
theorem run_vf {img : Image} {R : Word} (hcode : CodeAt img R vfWords)
    (srcBase : Nat) (hsb_lo : 0xffff7a ≤ srcBase) (hsb_hi : srcBase + 124 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xfffda8#64)
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (hsrc : ∀ j < 124, s.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j)
    (hpre : ∀ m < 824, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) :
    ∃ t, Steps img s 3874 3874 t ∧
      t.pc = R + 64#64 ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t ∧
      RodataAt t ∧
      (∀ wa : Word, wa.toNat < 0xfffda8 → t.getMem wa = s.getMem wa) := by
  have hloop : ∀ n ≤ 94, ∀ (u : MachineState), n > 0 →
      u.pc = R →
      u.getReg .x2 = BitVec.ofNat 64 (srcBase + lzSrc (94 - n)) →
      u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst (94 - n)) →
      u.getReg .x4 = 0x1000000#64 →
      (∀ j, lzSrc (94 - n) ≤ j → j < 124 → u.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j) →
      (∀ m < lzDst (94 - n), u.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) →
      ∃ v, Steps img u (lzVfStepsFrom (94 - n) n) (lzVfStepsFrom (94 - n) n) v ∧
        v.pc = R + 64#64 ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x28] u v ∧
        (∀ m < 1424, v.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) ∧
        (∀ wa : Word, wa.toNat < 0xfffda8 → v.getMem wa = u.getMem wa) := by
    intro n
    induction n with
    | zero => intro _ _ hgt; omega
    | succ n ih =>
      intro hn u _ upc u2 u6 u15 usrc uout
      set t0 := 94 - (n + 1)
      obtain ⟨v1, st1, p1, r2, r6, hr1, ssrc1, sout1, mpres1⟩ :=
        vf_tok_step hcode srcBase hsb_lo hsb_hi t0 (by omega) u upc u2 u6 u15 usrc uout
      cases n with
      | zero =>
        simp only [t0, show 94 - (0 + 1) + 1 = 94 by omega, lt_self_iff_false, ↓reduceIte] at p1 sout1
        have h1424 : lzDst 94 = 1424 := by decide
        rw [h1424] at sout1
        exact ⟨v1, by simpa [lzVfStepsFrom] using st1, p1, hr1, sout1, mpres1⟩
      | succ n' =>
        have hlt : t0 + 1 < 94 := by omega
        rw [if_pos hlt] at p1
        have hpc1 : v1.pc = R := by simpa using p1
        have ht1 : t0 + 1 = 94 - (n' + 1) := by omega
        rw [ht1] at r2 r6 ssrc1 sout1
        obtain ⟨v2, st2, p2, hr2, sout2, mpres2⟩ :=
          ih (by omega) v1 (by omega) hpc1 r2 r6 ((hr1 .x4 (by decide)).trans u15) ssrc1 sout1
        refine ⟨v2, by simpa [lzVfStepsFrom, ← ht1] using st1.trans st2, p2,
          hr1.trans hr2 (fun _ h => h) (fun _ h => h), sout2,
          fun wa hwa => (mpres2 wa hwa).trans (mpres1 wa hwa)⟩
  obtain ⟨t, st, tp, tr, tout, tmem⟩ := hloop 94 le_rfl s (by decide) hpc
    (by simpa [lzSrc, lzSrcOffs] using hx2)
    (by change s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 824); exact hx6) hx15
    (fun j _ hj => hsrc j hj) (fun m hm => hpre m hm)
  rw [lzVfSteps_all] at st
  refine ⟨t, st, tp, tr, ?_, tmem⟩
  intro k hk
  change t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = roWords.getD k 0
  refine wordOfBytes t (0xfffa70 + 8 * k) (by omega) (by omega) (roWords.getD k 0) fun b hb => ?_
  have h1 := tout (8 * k + b) (by omega)
  rw [show 0xfffa70 + 8 * k + b = 0xfffa70 + (8 * k + b) by omega, h1, roByte,
    show (8 * k + b) / 8 = k by omega, show (8 * k + b) % 8 = b by omega]

end ShrincsGolfCandidate.S2769.Machine.NibbleTail
