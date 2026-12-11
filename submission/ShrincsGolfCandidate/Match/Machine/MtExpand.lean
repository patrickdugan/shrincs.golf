import ShrincsGolfCandidate.Match.Machine.NibbleTail
import ShrincsGolfCandidate.Match.Machine.Rod

/-! # 38-word relocatable bitstep + r14-patch expander for all 4 weighted FTS tables (`r0`, `r1`, `r14`, `mt`) -/

namespace ShrincsGolfCandidate.S2769.Machine.MtExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.NibbleTail

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Full 38-word expander (`verifyImage`): 5-word init + 33-word relocatable body. -/
def words : List (BitVec 32) := [0x01000237#32, 0x00ffe337#32, 0x4f030313#32, 0x00400f93#32, 0x00100e93#32, 0x00000e13#32, 0x02000f13#32, 0x00014283#32, 0x00110113#32, 0x1002e293#32, 0x0012f393#32, 0x007e0e33#32, 0x01c30023#32, 0x00130313#32, 0x0012d293#32, 0xffd296e3#32, 0xffff0f13#32, 0xfc0f1ce3#32, 0xfe030fa3#32, 0xffff8f93#32, 0x040f8463#32, 0xfddf90e3#32, 0xfff30f13#32, 0xf0030313#32, 0x00500293#32, 0x00014383#32, 0x00114e03#32, 0x00210113#32, 0x007303b3#32, 0x0003c503#32, 0x01c50533#32, 0x00a38023#32, 0x00138393#32, 0xffe398e3#32, 0xfff28293#32, 0xfc029ce3#32, 0x97020313#32, 0xf81ff06f#32]
def initWords : List (BitVec 32) := [0x01000237#32, 0x00ffe337#32, 0x4f030313#32, 0x00400f93#32, 0x00100e93#32]
def bodyWords : List (BitVec 32) := [0x00000e13#32, 0x02000f13#32, 0x00014283#32, 0x00110113#32, 0x1002e293#32, 0x0012f393#32, 0x007e0e33#32, 0x01c30023#32, 0x00130313#32, 0x0012d293#32, 0xffd296e3#32, 0xffff0f13#32, 0xfc0f1ce3#32, 0xfe030fa3#32, 0xffff8f93#32, 0x040f8463#32, 0xfddf90e3#32, 0xfff30f13#32, 0xf0030313#32, 0x00500293#32, 0x00014383#32, 0x00114e03#32, 0x00210113#32, 0x007303b3#32, 0x0003c503#32, 0x01c50533#32, 0x00a38023#32, 0x00138393#32, 0xffe398e3#32, 0xfff28293#32, 0xfc029ce3#32, 0x97020313#32, 0xf81ff06f#32]

/-! ### Pure specification of 1-bit-per-step decoding + 5-segment `r14` patch -/

def maskBit (off i : Nat) : Nat :=
  ((mtPacked.getD (off + i / 8) 0#8).toNat >>> (i % 8)) &&& 1

def bitAcc (off : Nat) : Nat → Word
  | 0 => 0#64
  | k + 1 => bitAcc off k + BitVec.ofNat 64 (maskBit off k)

def bitTabByte (off i : Nat) : Byte :=
  if i = 255 then 0#8 else (bitAcc off (i + 1)).truncate 8

def patchStart (p : Nat) : Nat := (mtPacked.getD (96 + 2 * p) 0#8).toNat
def patchDelta (p : Nat) : Word := (mtPacked.getD (96 + 2 * p + 1) 0#8).zeroExtend 64

def r14After : Nat → Nat → Byte
  | 0, i => bitTabByte 64 i
  | p + 1, i =>
    let cur := r14After p i
    if patchStart p ≤ i ∧ i < 255 then (cur.zeroExtend 64 + patchDelta p).truncate 8 else cur

theorem mtTables_ok :
    (∀ k < 32, ∀ b < 8, bitTabByte 0 (8 * k + b) = extractByte (bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) b) ∧
    (∀ k < 32, ∀ b < 8, bitTabByte 32 (8 * k + b) = extractByte (bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) b) ∧
    (∀ k < 32, ∀ b < 8, r14After 5 (8 * k + b) = extractByte (bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) b) ∧
    (∀ k < 32, ∀ b < 8, bitTabByte 106 (8 * k + b) = extractByte (bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) b) ∧
    patchStart 0 = 24 ∧ patchStart 1 = 178 ∧ patchStart 2 = 202 ∧ patchStart 3 = 223 ∧ patchStart 4 = 240 := by
  decide +kernel

/-! ### Symbolic basic blocks of `initWords` (5w) and `bodyWords` (33w) -/

private abbrev clobAll : List Reg := [.x2, .x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31]

private def bTabInit : List (BitVec 32) := (bodyWords.drop 0).take 2
private def bBytePrep : List (BitVec 32) := (bodyWords.drop 3).take 2
private def bBitA : List (BitVec 32) := (bodyWords.drop 5).take 2
private def bBitB : List (BitVec 32) := (bodyWords.drop 8).take 3
private def bByteNext : List (BitVec 32) := (bodyWords.drop 11).take 2
private def bTabBne : List (BitVec 32) := (bodyWords.drop 16).take 1
private def bTabBeq : List (BitVec 32) := (bodyWords.drop 14).take 2
private def bPatchInit : List (BitVec 32) := (bodyWords.drop 17).take 3
private def bPatchPrep : List (BitVec 32) := (bodyWords.drop 22).take 2
private def bPatchAdd : List (BitVec 32) := (bodyWords.drop 25).take 1
private def bPatchINext : List (BitVec 32) := (bodyWords.drop 27).take 2
private def bPatchONext : List (BitVec 32) := (bodyWords.drop 29).take 2
private def bMtJump : List (BitVec 32) := (bodyWords.drop 31).take 2

shrincs_block symInit := symRun {} initWords 0x1000#64 6
shrincs_block symTabInit := symRun {} bTabInit 0x1000#64 3
shrincs_block symBytePrep := symRun {} bBytePrep 0x1000#64 3
shrincs_block symBitA := symRun {} bBitA 0x1000#64 3
shrincs_block symBitB := symRun {} bBitB 0x1000#64 4
shrincs_block symByteNext := symRun {} bByteNext 0x1000#64 3
shrincs_block symTabBne := symRun {} bTabBne 0x1000#64 2
shrincs_block symTabBeq := symRun {} bTabBeq 0x1000#64 3
shrincs_block symPatchInit := symRun {} bPatchInit 0x1000#64 4
shrincs_block symPatchPrep := symRun {} bPatchPrep 0x1000#64 3
shrincs_block symPatchAdd := symRun {} bPatchAdd 0x1000#64 2
shrincs_block symPatchINext := symRun {} bPatchINext 0x1000#64 3
shrincs_block symPatchONext := symRun {} bPatchONext 0x1000#64 3
shrincs_block symMtJump := symRun {} bMtJump 0x1000#64 3

private theorem indInit : allPcIndep initWords = true := rfl
private theorem indTabInit : allPcIndep bTabInit = true := rfl
private theorem indBytePrep : allPcIndep bBytePrep = true := rfl
private theorem indBitA : allPcIndep bBitA = true := rfl
private theorem indBitB : allPcIndep bBitB = true := rfl
private theorem indByteNext : allPcIndep bByteNext = true := rfl
private theorem indTabBne : allPcIndep bTabBne = true := rfl
private theorem indTabBeq : allPcIndep bTabBeq = true := rfl
private theorem indPatchInit : allPcIndep bPatchInit = true := rfl
private theorem indPatchPrep : allPcIndep bPatchPrep = true := rfl
private theorem indPatchAdd : allPcIndep bPatchAdd = true := rfl
private theorem indPatchINext : allPcIndep bPatchINext = true := rfl
private theorem indPatchONext : allPcIndep bPatchONext = true := rfl
private theorem indMtJump : allPcIndep bMtJump = true := rfl

private theorem presInit : regFilePreserved [.x6, .x4, .x29, .x31] symInit.res.st.regs = true := rfl
private theorem presTabInit : regFilePreserved [.x28, .x30] symTabInit.res.st.regs = true := rfl
private theorem presBytePrep : regFilePreserved [.x2, .x5] symBytePrep.res.st.regs = true := rfl
private theorem presBitA : regFilePreserved [.x7, .x28] symBitA.res.st.regs = true := rfl
private theorem presBitB : regFilePreserved [.x5, .x6] symBitB.res.st.regs = true := rfl
private theorem presByteNext : regFilePreserved [.x30] symByteNext.res.st.regs = true := rfl
private theorem presTabBne : regFilePreserved [] symTabBne.res.st.regs = true := rfl
private theorem presTabBeq : regFilePreserved [.x31] symTabBeq.res.st.regs = true := rfl
private theorem presPatchInit : regFilePreserved [.x5, .x6, .x30] symPatchInit.res.st.regs = true := rfl
private theorem presPatchPrep : regFilePreserved [.x2, .x7] symPatchPrep.res.st.regs = true := rfl
private theorem presPatchAdd : regFilePreserved [.x10] symPatchAdd.res.st.regs = true := rfl
private theorem presPatchINext : regFilePreserved [.x7] symPatchINext.res.st.regs = true := rfl
private theorem presPatchONext : regFilePreserved [.x5] symPatchONext.res.st.regs = true := rfl
private theorem presMtJump : regFilePreserved [.x6] symMtJump.res.st.regs = true := rfl

private theorem zext_ori_256 (b : BitVec 8) :
    (b.zeroExtend 64 ||| 0x100#64) = BitVec.ofNat 64 (b.toNat + 256) := by
  have hb : b.toNat < 256 := b.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, toNat_zext64, BitVec.toNat_ofNat]
  rw [show (256 : Nat) % 2 ^ 64 = 256 from rfl, Nat.mod_eq_of_lt (by omega : b.toNat + 256 < 2 ^ 64)]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 8
  · have h256 : (256 : Nat).testBit k = false := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h256, Bool.or_false]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 256 = 2 ^ k * (2 * 2 ^ (7 - k)) := by
      have : k + (1 + (7 - k)) = 8 := by omega
      calc 256 = 2 ^ 8 := rfl
        _ = 2 ^ (k + (1 + (7 - k))) := by rw [this]
        _ = 2 ^ k * (2 ^ 1 * 2 ^ (7 - k)) := by rw [Nat.pow_add, Nat.pow_add]
        _ = 2 ^ k * (2 * 2 ^ (7 - k)) := rfl
    have hdiv : (b.toNat + 256) / 2 ^ k = b.toNat / 2 ^ k + 2 * 2 ^ (7 - k) := by
      rw [hpow, show 2 ^ k * (2 * 2 ^ (7 - k)) = (2 * 2 ^ (7 - k)) * 2 ^ k by ring_nf,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · have hb0 : b.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (show 2 ^ 8 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hb0, Bool.false_or]
    by_cases hk8 : k = 8
    · subst hk8; simp [Nat.testBit_eq_decide_div_mod_eq]; omega
    · have hge9 : 9 ≤ k := by omega
      have h256_0 : (256 : Nat).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 256 < 512) (Nat.pow_le_pow_right (by decide : 0 < 2) hge9))
      have hsum_0 : (b.toNat + 256).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : b.toNat + 256 < 512) (Nat.pow_le_pow_right (by decide : 0 < 2) hge9))
      rw [h256_0, hsum_0]

/-! ### Bit loop (8 bits per mask byte = 48 steps) -/

private theorem bit_loop {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (off dstBase j : Nat) (hd8 : dstBase % 8 = 0) (hdhi : dstBase + 256 ≤ 0x1000000) (hj : j < 32) :
    ∀ n ≤ 8, ∀ (s : MachineState), n > 0 →
      s.pc = R + 20#64 →
      s.getReg .x5 = BitVec.ofNat 64 (((mtPacked.getD (off + j) 0#8).toNat + 256) / 2 ^ (8 - n)) →
      s.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * j + (8 - n)) →
      s.getReg .x28 = bitAcc off (8 * j + (8 - n)) →
      s.getReg .x29 = 1#64 →
      (∀ m < 8 * j + (8 - n), s.getByte (BitVec.ofNat 64 (dstBase + m)) = (bitAcc off (m + 1)).truncate 8) →
      ∃ t, Steps img s (6 * n) (6 * n) t ∧
        t.pc = R + 44#64 ∧
        t.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * (j + 1)) ∧
        t.getReg .x28 = bitAcc off (8 * (j + 1)) ∧
        RegsPreserved [.x5, .x6, .x7, .x28] s t ∧
        (∀ m < 8 * (j + 1), t.getByte (BitVec.ofNat 64 (dstBase + m)) = (bitAcc off (m + 1)).truncate 8) ∧
        (∀ wa : Word, wa.toNat < dstBase ∨ dstBase + 256 ≤ wa.toNat → t.getMem wa = s.getMem wa) := by
  intro n
  induction n with
  | zero => intro _ _ hgt; omega
  | succ n ih =>
    intro hn s _ hpc hx5 hx6 hx28 hx29 hout
    set k := 8 - (n + 1)
    set mv := (mtPacked.getD (off + j) 0#8).toNat
    have hmv : mv < 256 := (mtPacked.getD (off + j) 0#8).isLt
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hval_lt : (mv + 256) / 2 ^ k < 512 :=
      Nat.div_lt_of_lt_mul (by have := Nat.le_mul_of_pos_right 512 hpow_pos; omega)
    have stA := symRun_reloc symBitA indBitA (CodeAt.sub hcode 5 2 (by decide)) s hpc trivial
    set s1 := symBitA.res.st.toState s (symBitA.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64))
    have hs1r : RegsPreserved [.x7, .x28] s s1 := SymState.regsPreserved presBitA s _
    have hs1_m : ∀ a, s1.getMem a = s.getMem a := fun a => by simp [s1, SymState.toState_getMem, symBitA.res]
    have hs1_pc : s1.pc = R + 28#64 := by simp only [s1, SymState.toState_pc, symBitA.res, E.eval]; exact pc_reloc R 4104#64 20#64 28#64 (by decide)
    have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * j + k) := (hs1r .x6 (by decide)).trans hx6
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 ((mv + 256) / 2 ^ k) := (hs1r .x5 (by decide)).trans hx5
    have hs1_x29 : s1.getReg .x29 = 1#64 := (hs1r .x29 (by decide)).trans hx29
    have hbit_eq : BitVec.ofNat 64 ((mv + 256) / 2 ^ k) &&& 1#64 = BitVec.ofNat 64 (maskBit off (8 * j + k)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, maskBit, show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
      rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), show (1 : Nat) % 2 ^ 64 = 1 from rfl,
        Nat.and_one_is_mod, Nat.and_one_is_mod]
      have hpow : 256 = 2 ^ k * (2 * 2 ^ (7 - k)) := by
        have : k + (1 + (7 - k)) = 8 := by omega
        calc 256 = 2 ^ 8 := rfl
          _ = 2 ^ (k + (1 + (7 - k))) := by rw [this]
          _ = 2 ^ k * (2 ^ 1 * 2 ^ (7 - k)) := by rw [Nat.pow_add, Nat.pow_add]
          _ = 2 ^ k * (2 * 2 ^ (7 - k)) := rfl
      have hdiv : (mv + 256) / 2 ^ k = mv / 2 ^ k + 2 * 2 ^ (7 - k) := by
        rw [hpow, show 2 ^ k * (2 * 2 ^ (7 - k)) = (2 * 2 ^ (7 - k)) * 2 ^ k by ring_nf,
          Nat.add_mul_div_right _ _ hpow_pos]
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : mv / 2 ^ k % 2 < 2 ^ 64)]
    have hs1_x28 : s1.getReg .x28 = bitAcc off (8 * j + k + 1) := by
      have h28 : s1.getReg .x28 = bitAcc off (8 * j + k) + (BitVec.ofNat 64 ((mv + 256) / 2 ^ k) &&& 1#64) := by
        simp [s1, SymState.toState_getReg, symBitA.res, RegFile.get, E.eval, BinOp.eval, hx28, hx5]
      rw [h28, hbit_eq]; rfl
    have hf7 : fetch img s1 = some (.base (.SB .x6 .x28 0#12)) := by rw [CodeAt.fetch_at hcode 7 _ rfl s1 hs1_pc]; rfl
    have ha7 : s1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (dstBase + (8 * j + k)) := by
      rw [hs1_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; congr 1; omega
    have st7 := Steps.of_sb hf7 (by rw [ha7]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s2 := (s1.setByte (s1.getReg .x6 + signExtend12 0#12) ((s1.getReg .x28).truncate 8)).setPC (s1.pc + 4#64)
    have stB := symRun_reloc symBitB indBitB (CodeAt.sub hcode 8 3 (by decide)) s2
      (by simp only [s2, pc_setPC_simp, hs1_pc]; exact pc_add_const R 28#64 4#64 32#64 (by decide)) trivial
    set s3 := symBitB.res.st.toState s2 (symBitB.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 8)) - 0x1000#64))
    have hs3r : RegsPreserved [.x5, .x6, .x7, .x28] s s3 := by
      have hr2 : RegsPreserved [.x7, .x28] s s2 := fun r hr => by simpa [s2] using hs1r r hr
      exact hr2.trans (SymState.regsPreserved presBitB s2 _) (by decide) (by decide)
    have hs3_m : ∀ a, s3.getMem a = s2.getMem a := fun a => by simp [s3, SymState.toState_getMem, symBitB.res]
    have hstep6 : Steps img s 6 6 s3 := (stA.trans st7).trans stB
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * j + (k + 1)) := by
      simp [s3, SymState.toState_getReg, symBitB.res, RegFile.get, E.eval, BinOp.eval, s2, hs1_x6, ← BitVec.ofNat_add,
        show dstBase + 8 * j + k + 1 = dstBase + 8 * j + (k + 1) by omega]
    have hs3_x28 : s3.getReg .x28 = bitAcc off (8 * j + (k + 1)) := by
      simp [s3, SymState.toState_getReg, symBitB.res, RegFile.get, E.eval, s2, hs1_x28, show 8 * j + (k + 1) = 8 * j + k + 1 by omega]
    have hs3_x29 : s3.getReg .x29 = 1#64 := (hs3r .x29 (by decide)).trans hx29
    have hsh : BitVec.ofNat 64 ((mv + 256) / 2 ^ k) >>> 1 = BitVec.ofNat 64 ((mv + 256) / 2 ^ (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_succ, Nat.mod_eq_of_lt (by
        have : (mv + 256) / 2 ^ (k + 1) < 512 := Nat.div_lt_of_lt_mul (by have := Nat.le_mul_of_pos_right 512 (Nat.two_pow_pos (k + 1)); omega)
        omega)]
    have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 ((mv + 256) / 2 ^ (k + 1)) := by
      have h5 : s3.getReg .x5 = BitVec.ofNat 64 ((mv + 256) / 2 ^ k) >>> 1 := by
        simp [s3, SymState.toState_getReg, symBitB.res, RegFile.get, E.eval, BinOp.eval, s2, hs1_x5]
      rw [h5, hsh]
    have hs3_out : ∀ m < 8 * j + (k + 1), s3.getByte (BitVec.ofNat 64 (dstBase + m)) = (bitAcc off (m + 1)).truncate 8 := by
      intro m hm
      rw [getByte_of_memEq hs3_m]; simp only [s2, getByte_setPC]
      by_cases heq : m = 8 * j + k
      · subst heq; rw [← ha7, getByte_setByte_eq, hs1_x28]
      · rw [getByte_setByte_ne _ _ _ _ (by rw [ha7]; exact ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hs1_m]
        exact hout m (by omega)
    have hs3_mpres : ∀ wa : Word, wa.toNat < dstBase ∨ dstBase + 256 ≤ wa.toNat → s3.getMem wa = s.getMem wa := by
      intro wa hwa
      rw [hs3_m]; simp only [s2, MachineState.getMem_setPC]
      rw [mem_outside_setByte hd8 (by omega) (by rw [ha7, bv_ofNat_toNat_of_lt (by omega)]; omega) wa hwa, hs1_m]
    have hpc_raw : s3.pc = (if (BitVec.ofNat 64 ((mv + 256) / 2 ^ (k + 1)) != 1#64) = true then 4084#64 else 4108#64) + (R + 32#64 - 0x1000#64) := by
      have h0 : s3.pc = (if (s2.getReg .x5 >>> 1 != s2.getReg .x29) = true then 4084#64 else 4108#64) + (R + 32#64 - 0x1000#64) := by
        simp [s3, SymState.toState_pc, symBitB.res, E.eval, BinOp.eval, CmpOp.eval]
      rw [h0]; simp only [s2, getReg_setPC_simp, getReg_setByte, hs1_x5, hs1_x29, hsh]
    cases n with
    | zero =>
      have hk7 : k + 1 = 8 := by omega
      have hdiv1 : (mv + 256) / 2 ^ (k + 1) = 1 := by rw [hk7]; omega
      have hpc3 : s3.pc = R + 44#64 := by
        rw [hpc_raw, hdiv1, show (BitVec.ofNat 64 1 != 1#64) = false by decide, if_neg (by decide)]
        exact pc_reloc R 4108#64 32#64 44#64 (by decide)
      have he1 : dstBase + 8 * j + (k + 1) = dstBase + 8 * (j + 1) := by omega
      have he2 : 8 * j + (k + 1) = 8 * (j + 1) := by omega
      rw [he1] at hs3_x6; rw [he2] at hs3_x28 hs3_out
      exact ⟨s3, hstep6, hpc3, hs3_x6, hs3_x28, hs3r, hs3_out, hs3_mpres⟩
    | succ n' =>
      have hle7 : k + 1 ≤ 7 := by omega
      have hpow_le : 2 ^ (k + 1) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) hle7
      have hdiv_ge2 : 2 ≤ (mv + 256) / 2 ^ (k + 1) := by rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]; omega
      have hdiv_lt : (mv + 256) / 2 ^ (k + 1) < 512 :=
        Nat.div_lt_of_lt_mul (by have := Nat.le_mul_of_pos_right 512 (Nat.two_pow_pos (k + 1)); omega)
      have hpc3 : s3.pc = R + 20#64 := by
        rw [hpc_raw, if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide)))]
        exact pc_reloc R 4084#64 32#64 20#64 (by decide)
      have hk_eq : k + 1 = 8 - (n' + 1) := by omega
      rw [hk_eq] at hs3_x5 hs3_x6 hs3_x28 hs3_out
      obtain ⟨t, stT, pT, t6, t28, tr, tout, tmpres⟩ :=
        ih (by omega) s3 (by omega) hpc3 hs3_x5 hs3_x6 hs3_x28 hs3_x29 hs3_out
      refine ⟨t, by simpa [show 6 + 6 * (n' + 1) = 6 * (n' + 1 + 1) by omega] using hstep6.trans stT,
        pT, t6, t28, hs3r.trans tr (fun _ h => h) (fun _ h => h), tout,
        fun wa hwa => (tmpres wa hwa).trans (hs3_mpres wa hwa)⟩

/-! ### Byte loop (32 bytes = 1,696 steps) -/

private theorem byte_loop {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (srcBase off dstBase : Nat) (hsb_hi : srcBase + 138 ≤ 0x1000000) (hoff : off + 32 ≤ 138)
    (hd8 : dstBase % 8 = 0) (hdhi : dstBase + 256 ≤ 0x1000000) (hdisj : dstBase + 256 ≤ srcBase) :
    ∀ n ≤ 32, ∀ (s : MachineState), n > 0 →
      s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (srcBase + off + (32 - n)) →
      s.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * (32 - n)) →
      s.getReg .x28 = bitAcc off (8 * (32 - n)) →
      s.getReg .x29 = 1#64 →
      s.getReg .x30 = BitVec.ofNat 64 n →
      (∀ i < 138, s.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8) →
      (∀ m < 8 * (32 - n), s.getByte (BitVec.ofNat 64 (dstBase + m)) = (bitAcc off (m + 1)).truncate 8) →
      ∃ t, Steps img s (53 * n) (53 * n) t ∧
        t.pc = R + 52#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (srcBase + off + 32) ∧
        t.getReg .x6 = BitVec.ofNat 64 (dstBase + 256) ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30] s t ∧
        (∀ m < 256, t.getByte (BitVec.ofNat 64 (dstBase + m)) = (bitAcc off (m + 1)).truncate 8) ∧
        (∀ wa : Word, wa.toNat < dstBase ∨ dstBase + 256 ≤ wa.toNat → t.getMem wa = s.getMem wa) := by
  intro n
  induction n with
  | zero => intro _ _ hgt; omega
  | succ n ih =>
    intro hn s _ hpc hx2 hx6 hx28 hx29 hx30 hsrc hout
    set j := 32 - (n + 1)
    have hprep : ∃ s2, Steps img s 3 3 s2 ∧
        s2.pc = R + 20#64 ∧
        s2.getReg .x2 = BitVec.ofNat 64 (srcBase + off + (j + 1)) ∧
        s2.getReg .x5 = BitVec.ofNat 64 (((mtPacked.getD (off + j) 0#8).toNat + 256) / 2 ^ (8 - 8)) ∧
        RegsPreserved [.x2, .x5] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
      have hf2 : fetch img s = some (.base (.LBU .x5 .x2 0#12)) := by rw [CodeAt.fetch_at hcode 2 _ rfl s hpc]; rfl
      have ha2 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + (off + j)) := by
        rw [hx2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; congr 1; omega
      have st2 := Steps.of_lbu hf2 (by rw [ha2]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
      set s1 := (s.setReg .x5 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
      have hr1 : RegsPreserved [.x5] s s1 := fun r hr => by
        have hne : r ≠ .x5 := fun he => hr (by simp [he]); simp [s1, hne]
      have st3 := symRun_reloc symBytePrep indBytePrep (CodeAt.sub hcode 3 2 (by decide)) s1
        (by simp only [s1, pc_setPC_simp, hpc]; exact pc_add_const R 8#64 4#64 12#64 (by decide)) trivial
      set s2 := symBytePrep.res.st.toState s1 (symBytePrep.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
      refine ⟨s2, st2.trans st3,
        by simp only [s2, SymState.toState_pc, symBytePrep.res, E.eval]; exact pc_reloc R 4104#64 12#64 20#64 (by decide),
        by simp [s2, SymState.toState_getReg, symBytePrep.res, RegFile.get, E.eval, BinOp.eval, s1, hx2, ← BitVec.ofNat_add, show srcBase + off + j + 1 = srcBase + off + (j + 1) by omega],
        by have h5 : s2.getReg .x5 = (mtPacked.getD (off + j) 0#8).zeroExtend 64 ||| 0x100#64 := by
             simp [s2, SymState.toState_getReg, symBytePrep.res, RegFile.get, E.eval, BinOp.eval, s1, ha2, hsrc (off + j) (by omega)]
           rw [h5, zext_ori_256]; simp,
        hr1.trans (SymState.regsPreserved presBytePrep s1 _) (by decide) (by decide),
        fun a => by simp [s2, SymState.toState_getMem, symBytePrep.res, s1]⟩
    obtain ⟨s2, stP, hs2_pc, hs2_x2, hs2_x5, hs2r, hs2_m⟩ := hprep
    obtain ⟨s3, stB, hs3_pc, hs3_x6, hs3_x28, hs3r, hs3_out, hs3_mp⟩ :=
      bit_loop hcode off dstBase j hd8 hdhi (by omega) 8 le_rfl s2 (by decide) hs2_pc hs2_x5
        (by rw [hs2r .x6 (by decide), hx6]; simp)
        (by rw [hs2r .x28 (by decide), hx28]; simp)
        ((hs2r .x29 (by decide)).trans hx29)
        (fun m hm => (getByte_of_memEq hs2_m _).trans (hout m (by omega)))
    have h23r : RegsPreserved [.x2, .x5, .x6, .x7, .x28] s s3 := hs2r.trans hs3r (by decide) (by decide)
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (n + 1) := (h23r .x30 (by decide)).trans hx30
    -- w11..w12: addi x30, x30, -1; bne x30, x0, -40
    have stN := symRun_reloc symByteNext indByteNext (CodeAt.sub hcode 11 2 (by decide)) s3 hs3_pc trivial
    set s4 := symByteNext.res.st.toState s3 (symByteNext.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64))
    have hs4r : RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30] s s4 :=
      h23r.trans (SymState.regsPreserved presByteNext s3 _) (by decide) (by decide)
    have hs4_m : ∀ a, s4.getMem a = s3.getMem a := fun a => by simp [s4, SymState.toState_getMem, symByteNext.res]
    have hstep53 : Steps img s 53 53 s4 := (stP.trans stB).trans stN
    have hsub1 : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
        show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega)]; simp
    have hpc_raw : s4.pc = (if (BitVec.ofNat 64 n != 0#64) = true then 4060#64 else 4104#64) + (R + 44#64 - 0x1000#64) := by
      have h0 : s4.pc = (if (s3.getReg .x30 + 0xffffffffffffffff#64 != 0#64) = true then 4060#64 else 4104#64) + (R + 44#64 - 0x1000#64) := by
        simp [s4, SymState.toState_pc, symByteNext.res, E.eval, BinOp.eval, CmpOp.eval]
      rw [h0, hs3_x30, hsub1]
    have hs4_x2 : s4.getReg .x2 = BitVec.ofNat 64 (srcBase + off + (j + 1)) :=
      (SymState.regsPreserved presByteNext s3 _ .x2 (by decide)).trans ((hs3r .x2 (by decide)).trans hs2_x2)
    have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * (j + 1)) :=
      (SymState.regsPreserved presByteNext s3 _ .x6 (by decide)).trans hs3_x6
    have hs4_x28 : s4.getReg .x28 = bitAcc off (8 * (j + 1)) :=
      (SymState.regsPreserved presByteNext s3 _ .x28 (by decide)).trans hs3_x28
    have hs4_x30 : s4.getReg .x30 = BitVec.ofNat 64 n := by
      have h30 : s4.getReg .x30 = s3.getReg .x30 + 0xffffffffffffffff#64 := by
        simp [s4, SymState.toState_getReg, symByteNext.res, RegFile.get, E.eval, BinOp.eval]
      rw [h30, hs3_x30, hsub1]
    have hs4_mp : ∀ wa : Word, wa.toNat < dstBase ∨ dstBase + 256 ≤ wa.toNat → s4.getMem wa = s.getMem wa :=
      fun wa hwa => (hs4_m wa).trans ((hs3_mp wa hwa).trans (hs2_m wa))
    have hs4_out : ∀ m < 8 * (j + 1), s4.getByte (BitVec.ofNat 64 (dstBase + m)) = (bitAcc off (m + 1)).truncate 8 :=
      fun m hm => (getByte_of_memEq hs4_m _).trans (hs3_out m hm)
    cases n with
    | zero =>
      have hj31 : j + 1 = 32 := by omega
      have hpc4 : s4.pc = R + 52#64 := by
        rw [hpc_raw, show (BitVec.ofNat 64 0 != 0#64) = false by decide, if_neg (by decide)]
        exact pc_reloc R 4104#64 44#64 52#64 (by decide)
      rw [hj31] at hs4_x2 hs4_x6 hs4_out
      exact ⟨s4, hstep53, hpc4, hs4_x2, hs4_x6, hs4r, hs4_out, hs4_mp⟩
    | succ n' =>
      have hpc4 : s4.pc = R + 8#64 := by
        rw [hpc_raw, if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide)))]
        exact pc_reloc R 4060#64 44#64 8#64 (by decide)
      have hj_eq : j + 1 = 32 - (n' + 1) := by omega
      rw [hj_eq] at hs4_x2 hs4_x6 hs4_x28 hs4_out
      have hs4_src : ∀ i < 138, s4.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8 := by
        intro i hi; rw [← hsrc i hi]; unfold MachineState.getByte; rw [hs4_mp]
        right; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
      obtain ⟨t, stT, pT, t2, t6, tr, tout, tmp⟩ :=
        ih (by omega) s4 (by omega) hpc4 hs4_x2 hs4_x6 hs4_x28 ((hs4r .x29 (by decide)).trans hx29) hs4_x30 hs4_src hs4_out
      refine ⟨t, by simpa [show 53 + 53 * (n' + 1) = 53 * (n' + 1 + 1) by omega] using hstep53.trans stT,
        pT, t2, t6, hs4r.trans tr (fun _ h => h) (fun _ h => h), tout,
        fun wa hwa => (tmp wa hwa).trans (hs4_mp wa hwa)⟩

/-! ### One full 256-byte table (`tab_one`: words 0..16, `1702` steps if `tab > 1`, `1701` if `tab = 1`) -/

private theorem tab_one {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (srcBase off dstBase tab : Nat) (hsb_hi : srcBase + 138 ≤ 0x1000000) (hoff : off + 32 ≤ 138)
    (hd8 : dstBase % 8 = 0) (hdhi : dstBase + 256 ≤ 0x1000000) (hdisj : dstBase + 256 ≤ srcBase)
    (htab1 : 1 ≤ tab) (htab4 : tab ≤ 4)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (srcBase + off))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 dstBase)
    (hx29 : s.getReg .x29 = 1#64)
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 tab)
    (hsrc : ∀ i < 138, s.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8) :
    ∃ t, Steps img s (if tab = 1 then 1701 else 1702) (if tab = 1 then 1701 else 1702) t ∧
      t.pc = R + (if tab = 1 then 132#64 else if tab = 2 then 68#64 else 0#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (srcBase + off + 32) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dstBase + 256) ∧
      t.getReg .x31 = BitVec.ofNat 64 (tab - 1) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30, .x31] s t ∧
      (∀ m < 256, t.getByte (BitVec.ofNat 64 (dstBase + m)) = bitTabByte off m) ∧
      (∀ wa : Word, wa.toNat < dstBase ∨ dstBase + 256 ≤ wa.toNat → t.getMem wa = s.getMem wa) := by
  have st0 := symRun_reloc symTabInit indTabInit (CodeAt.sub hcode 0 2 (by decide)) s (by simp [hpc]) trivial
  set s1 := symTabInit.res.st.toState s (symTabInit.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64))
  have hs1r : RegsPreserved [.x28, .x30] s s1 := SymState.regsPreserved presTabInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by simp [s1, SymState.toState_getMem, symTabInit.res]
  obtain ⟨s2, stB, hs2_pc, hs2_x2, hs2_x6, hs2r, hs2_out, hs2_mp⟩ :=
    byte_loop hcode srcBase off dstBase hsb_hi hoff hd8 hdhi hdisj 32 le_rfl s1 (by decide)
      (by simp only [s1, SymState.toState_pc, symTabInit.res, E.eval]; exact pc_reloc R 4104#64 0#64 8#64 (by decide))
      (by rw [hs1r .x2 (by decide), hx2]; simp)
      (by rw [hs1r .x6 (by decide), hx6]; simp)
      (by simp [s1, SymState.toState_getReg, symTabInit.res, RegFile.get, E.eval, BinOp.eval, bitAcc])
      ((hs1r .x29 (by decide)).trans hx29)
      (by simp [s1, SymState.toState_getReg, symTabInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => (getByte_of_memEq hs1m _).trans (hsrc i hi))
      (fun m hm => by omega)
  have h12r : RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30] s s2 := hs1r.trans hs2r (by decide) (by decide)
  -- w13: sb x0, -1(x6)
  have hf13 : fetch img s2 = some (.base (.SB .x6 .x0 0xfff#12)) := by rw [CodeAt.fetch_at hcode 13 _ rfl s2 hs2_pc]; rfl
  have ha13 : s2.getReg .x6 + signExtend12 0xfff#12 = BitVec.ofNat 64 (dstBase + 255) := by
    rw [hs2_x6, show signExtend12 0xfff#12 = -1#64 by decide, ← BitVec.sub_eq_add_neg,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega)]; simp
  have st13 := Steps.of_sb hf13 (by rw [ha13]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
  set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 0xfff#12) ((s2.getReg .x0).truncate 8)).setPC (s2.pc + 4#64)
  have hs3_pc : s3.pc = R + 56#64 := by simp only [s3, pc_setPC_simp, hs2_pc]; exact pc_add_const R 52#64 4#64 56#64 (by decide)
  have hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 tab := by simpa [s3] using (h12r .x31 (by decide)).trans hx31
  have hs3_x29 : s3.getReg .x29 = 1#64 := by simpa [s3] using (h12r .x29 (by decide)).trans hx29
  have hs3_out : ∀ m < 256, s3.getByte (BitVec.ofNat 64 (dstBase + m)) = bitTabByte off m := by
    intro m hm
    simp only [s3, getByte_setPC, bitTabByte]
    by_cases h255 : m = 255
    · subst h255; rw [if_pos rfl, ← ha13, getByte_setByte_eq]; rfl
    · rw [if_neg h255, getByte_setByte_ne _ _ _ _ (by rw [ha13]; exact ofNat_ne (by omega) (by omega) (by omega))]
      exact hs2_out m hm
  have hs3_mp : ∀ wa : Word, wa.toNat < dstBase ∨ dstBase + 256 ≤ wa.toNat → s3.getMem wa = s.getMem wa := by
    intro wa hwa; simp only [s3, MachineState.getMem_setPC]
    rw [mem_outside_setByte hd8 (by omega) (by rw [ha13, bv_ofNat_toNat_of_lt (by omega)]; omega) wa hwa, hs2_mp wa hwa, hs1m]
  have hsub1 : BitVec.ofNat 64 tab + 0xffffffffffffffff#64 = BitVec.ofNat 64 (tab - 1) := by
    rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega)]
  by_cases ht1 : tab = 1
  · rw [if_pos ht1]
    have stN := symRun_reloc symTabBeq indTabBeq (CodeAt.sub hcode 14 2 (by decide)) s3 hs3_pc trivial
    set t := symTabBeq.res.st.toState s3 (symTabBeq.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 14)) - 0x1000#64))
    have ht_m : ∀ a, t.getMem a = s3.getMem a := fun a => by simp [t, SymState.toState_getMem, symTabBeq.res]
    have htr : RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30, .x31] s t := by
      have hr3 : RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30] s s3 := fun r hr => by simpa [s3] using h12r r hr
      exact hr3.trans (SymState.regsPreserved presTabBeq s3 _) (by decide) (by decide)
    refine ⟨t, ((st0.trans stB).trans st13).trans stN, ?_,
      (SymState.regsPreserved presTabBeq s3 _ .x2 (by decide)).trans (by simpa [s3] using hs2_x2),
      (SymState.regsPreserved presTabBeq s3 _ .x6 (by decide)).trans (by simpa [s3] using hs2_x6),
      by have h31 : t.getReg .x31 = s3.getReg .x31 + 0xffffffffffffffff#64 := by simp [t, SymState.toState_getReg, symTabBeq.res, RegFile.get, E.eval, BinOp.eval]
         rw [h31, hs3_x31, hsub1],
      htr, fun m hm => (getByte_of_memEq ht_m _).trans (hs3_out m hm), fun wa hwa => (ht_m wa).trans (hs3_mp wa hwa)⟩
    have hpc0 : t.pc = (if (s3.getReg .x31 + 0xffffffffffffffff#64 == 0#64) = true then 4172#64 else 4104#64) + (R + 56#64 - 0x1000#64) := by
      simp [t, SymState.toState_pc, symTabBeq.res, E.eval, BinOp.eval, CmpOp.eval]
    rw [hpc0, hs3_x31, ht1, show (BitVec.ofNat 64 1 + 0xffffffffffffffff#64 == 0#64) = true by decide, if_pos rfl]
    exact pc_reloc R 4172#64 56#64 132#64 (by decide)
  · rw [if_neg ht1]
    have hs4_ex : ∃ s4, Steps img s3 2 2 s4 ∧ s4.pc = R + 64#64 ∧
        s4.getReg .x2 = BitVec.ofNat 64 (srcBase + off + 32) ∧
        s4.getReg .x6 = BitVec.ofNat 64 (dstBase + 256) ∧
        s4.getReg .x29 = 1#64 ∧ s4.getReg .x31 = BitVec.ofNat 64 (tab - 1) ∧
        RegsPreserved [.x31] s3 s4 ∧ (∀ a, s4.getMem a = s3.getMem a) := by
      have stN1 := symRun_reloc symTabBeq indTabBeq (CodeAt.sub hcode 14 2 (by decide)) s3 hs3_pc trivial
      set s4 := symTabBeq.res.st.toState s3 (symTabBeq.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 14)) - 0x1000#64))
      have hpc0 : s4.pc = (if (s3.getReg .x31 + 0xffffffffffffffff#64 == 0#64) = true then 4172#64 else 4104#64) + (R + 56#64 - 0x1000#64) := by
        simp [s4, SymState.toState_pc, symTabBeq.res, E.eval, BinOp.eval, CmpOp.eval]
      refine ⟨s4, stN1, ?_,
        (SymState.regsPreserved presTabBeq s3 _ .x2 (by decide)).trans (by simpa [s3] using hs2_x2),
        (SymState.regsPreserved presTabBeq s3 _ .x6 (by decide)).trans (by simpa [s3] using hs2_x6),
        (SymState.regsPreserved presTabBeq s3 _ .x29 (by decide)).trans hs3_x29,
        by have h31 : s4.getReg .x31 = s3.getReg .x31 + 0xffffffffffffffff#64 := by simp [s4, SymState.toState_getReg, symTabBeq.res, RegFile.get, E.eval, BinOp.eval]
           rw [h31, hs3_x31, hsub1],
        SymState.regsPreserved presTabBeq s3 _, fun a => by simp [s4, SymState.toState_getMem, symTabBeq.res]⟩
      rw [hpc0, hs3_x31, hsub1, beq_eq_false_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide)), if_neg (by decide)]
      exact pc_reloc R 4104#64 56#64 64#64 (by decide)
    obtain ⟨s4, stN1, hs4_pc, hs4_x2, hs4_x6, hs4_x29, hs4_x31, hs4r_step, hs4_m⟩ := hs4_ex
    have stN2 := symRun_reloc symTabBne indTabBne (CodeAt.sub hcode 16 1 (by decide)) s4 hs4_pc trivial
    set t := symTabBne.res.st.toState s4 (symTabBne.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64))
    have ht_m : ∀ a, t.getMem a = s3.getMem a := fun a => by simp [t, SymState.toState_getMem, symTabBne.res, hs4_m]
    have htr : RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30, .x31] s t := by
      have hr3 : RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30] s s3 := fun r hr => by simpa [s3] using h12r r hr
      have hr4 : RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30, .x31] s s4 := hr3.trans hs4r_step (by decide) (by decide)
      exact hr4.trans (SymState.regsPreserved presTabBne s4 _) (fun _ h => h) (by decide)
    refine ⟨t, (((st0.trans stB).trans st13).trans stN1).trans stN2, ?_,
      (SymState.regsPreserved presTabBne s4 _ .x2 (by simp)).trans hs4_x2,
      (SymState.regsPreserved presTabBne s4 _ .x6 (by simp)).trans hs4_x6,
      (SymState.regsPreserved presTabBne s4 _ .x31 (by simp)).trans hs4_x31,
      htr, fun m hm => (getByte_of_memEq ht_m _).trans (hs3_out m hm), fun wa hwa => (ht_m wa).trans (hs3_mp wa hwa)⟩
    rw [if_neg ht1]
    have hpc1 : t.pc = (if (s4.getReg .x31 != s4.getReg .x29) = true then 4032#64 else 4100#64) + (R + 64#64 - 0x1000#64) := by
      simp [t, SymState.toState_pc, symTabBne.res, E.eval, CmpOp.eval]
    rw [hpc1, hs4_x31, hs4_x29]
    by_cases ht2 : tab = 2
    · rw [if_pos ht2, ht2, show (BitVec.ofNat 64 (2 - 1) != 1#64) = false by decide, if_neg (by decide)]
      exact pc_reloc R 4100#64 64#64 68#64 (by decide)
    · rw [if_neg ht2, if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide)))]
      exact pc_reloc R 4032#64 64#64 0#64 (by decide)

/-! ### `r14` 5-segment patch (words 17..30 = 2,073 steps) -/

private theorem patch_inner {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (delta : Word) (orig : Nat → Byte) :
    ∀ n ≤ 255, ∀ (s : MachineState), n > 0 →
      s.pc = R + 96#64 →
      s.getReg .x7 = BitVec.ofNat 64 (0xffe6f0 + (255 - n)) →
      s.getReg .x28 = delta →
      s.getReg .x30 = 0xffe7ef#64 →
      (∀ m, 255 - n ≤ m → m < 255 → s.getByte (BitVec.ofNat 64 (0xffe6f0 + m)) = orig m) →
      ∃ t, Steps img s (5 * n) (5 * n) t ∧
        t.pc = R + 116#64 ∧
        RegsPreserved [.x7, .x10] s t ∧
        (∀ m, 255 - n ≤ m → m < 255 → t.getByte (BitVec.ofNat 64 (0xffe6f0 + m)) = ((orig m).zeroExtend 64 + delta).truncate 8) ∧
        (∀ a : Word, a.toNat < 0xffe6f0 + (255 - n) ∨ 0xffe7ef ≤ a.toNat → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, wa.toNat < 0xffe6f0 ∨ 0xffe7f0 ≤ wa.toNat → t.getMem wa = s.getMem wa) := by
  intro n
  induction n with
  | zero => intro _ _ hgt; omega
  | succ n ih =>
    intro hn s _ hpc hx7 hx28 hx30 horig
    set pos := 255 - (n + 1)
    -- w24: lbu x10, 0(x7)
    have hf24 : fetch img s = some (.base (.LBU .x10 .x7 0#12)) := by rw [CodeAt.fetch_at hcode 24 _ rfl s hpc]; rfl
    have ha24 : s.getReg .x7 + signExtend12 0#12 = BitVec.ofNat 64 (0xffe6f0 + pos) := by
      rw [hx7, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have st24 := Steps.of_lbu hf24 (by rw [ha24]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s1 := (s.setReg .x10 ((s.getByte (s.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have hr1 : RegsPreserved [.x10] s s1 := fun r hr => by have hne : r ≠ .x10 := fun he => hr (by simp [he]); simp [s1, hne]
    -- w25: add x10, x10, x28
    have st25 := symRun_reloc symPatchAdd indPatchAdd (CodeAt.sub hcode 25 1 (by decide)) s1
      (by simp only [s1, pc_setPC_simp, hpc]; exact pc_add_const R 96#64 4#64 100#64 (by decide)) trivial
    set s2 := symPatchAdd.res.st.toState s1 (symPatchAdd.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 25)) - 0x1000#64))
    have hr2 : RegsPreserved [.x10] s s2 := hr1.trans (SymState.regsPreserved presPatchAdd s1 _) (fun _ h => h) (fun _ h => h)
    have hs2_m : ∀ a, s2.getMem a = s.getMem a := fun a => by simp [s2, SymState.toState_getMem, symPatchAdd.res, s1]
    have hs2_pc : s2.pc = R + 104#64 := by simp only [s2, SymState.toState_pc, symPatchAdd.res, E.eval]; exact pc_reloc R 4100#64 100#64 104#64 (by decide)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (0xffe6f0 + pos) := (hr2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = (orig pos).zeroExtend 64 + delta := by
      simp [s2, SymState.toState_getReg, symPatchAdd.res, RegFile.get, E.eval, BinOp.eval, s1, ha24, horig pos le_rfl (by omega), hx28]
    -- w26: sb x10, 0(x7)
    have hf26 : fetch img s2 = some (.base (.SB .x7 .x10 0#12)) := by rw [CodeAt.fetch_at hcode 26 _ rfl s2 hs2_pc]; rfl
    have ha26 : s2.getReg .x7 + signExtend12 0#12 = BitVec.ofNat 64 (0xffe6f0 + pos) := by
      rw [hs2_x7, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have st26 := Steps.of_sb hf26 (by rw [ha26]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s3 := (s2.setByte (s2.getReg .x7 + signExtend12 0#12) ((s2.getReg .x10).truncate 8)).setPC (s2.pc + 4#64)
    -- w27..w28: addi x7, 1; bne x7, x30, -16
    have st27 := symRun_reloc symPatchINext indPatchINext (CodeAt.sub hcode 27 2 (by decide)) s3
      (by simp only [s3, pc_setPC_simp, hs2_pc]; exact pc_add_const R 104#64 4#64 108#64 (by decide)) trivial
    set s4 := symPatchINext.res.st.toState s3 (symPatchINext.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 27)) - 0x1000#64))
    have hr4 : RegsPreserved [.x7, .x10] s s4 := by
      have hr3 : RegsPreserved [.x10] s s3 := fun r hr => by simpa [s3] using hr2 r hr
      exact hr3.trans (SymState.regsPreserved presPatchINext s3 _) (by decide) (by decide)
    have hs4_m : ∀ a, s4.getMem a = s3.getMem a := fun a => by simp [s4, SymState.toState_getMem, symPatchINext.res]
    have hstep5 : Steps img s 5 5 s4 := ((st24.trans st25).trans st26).trans st27
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (0xffe6f0 + (pos + 1)) := by
      simp [s4, SymState.toState_getReg, symPatchINext.res, RegFile.get, E.eval, BinOp.eval, s3, hs2_x7, ← BitVec.ofNat_add,
        show 0xffe6f0 + pos + 1 = 0xffe6f0 + (pos + 1) by omega]
    have hs4_bpres : ∀ a : Word, a.toNat < 0xffe6f0 + pos ∨ 0xffe6f0 + (pos + 1) ≤ a.toNat → s4.getByte a = s.getByte a := by
      intro a ha
      rw [getByte_of_memEq hs4_m]; simp only [s3, getByte_setPC]
      rw [getByte_setByte_ne _ _ _ _ (fun h => by rw [h, ha26, bv_ofNat_toNat_of_lt (by omega)] at ha; omega), getByte_of_memEq hs2_m]
    have hs4_pos : s4.getByte (BitVec.ofNat 64 (0xffe6f0 + pos)) = ((orig pos).zeroExtend 64 + delta).truncate 8 := by
      rw [getByte_of_memEq hs4_m]; simp only [s3, getByte_setPC]; rw [← ha26, getByte_setByte_eq, hs2_x10]
    have hs4_mp : ∀ wa : Word, wa.toNat < 0xffe6f0 ∨ 0xffe7f0 ≤ wa.toNat → s4.getMem wa = s.getMem wa := by
      intro wa hwa; rw [hs4_m]; simp only [s3, MachineState.getMem_setPC]
      rw [mem_outside_setByte (lo := 0xffe6f0) (hi := 0xffe7f0) (by decide) (by decide)
        (by rw [ha26, bv_ofNat_toNat_of_lt (by omega)]; omega) wa hwa, hs2_m]
    have hpc_raw : s4.pc = (if (BitVec.ofNat 64 (0xffe6f0 + (pos + 1)) != 0xffe7ef#64) = true then 4084#64 else 4104#64) + (R + 108#64 - 0x1000#64) := by
      have h0 : s4.pc = (if (s3.getReg .x7 + 1#64 != s3.getReg .x30) = true then 4084#64 else 4104#64) + (R + 108#64 - 0x1000#64) := by
        simp [s4, SymState.toState_pc, symPatchINext.res, E.eval, BinOp.eval, CmpOp.eval]
      have h30 : s3.getReg .x30 = 0xffe7ef#64 := by simpa [s3] using (hr2 .x30 (by decide)).trans hx30
      have h7' : s3.getReg .x7 + 1#64 = BitVec.ofNat 64 (0xffe6f0 + (pos + 1)) := by
        simp [s3, hs2_x7, ← BitVec.ofNat_add, show 0xffe6f0 + pos + 1 = 0xffe6f0 + (pos + 1) by omega]
      rw [h0, h7', h30]
    cases n with
    | zero =>
      have hpos254 : pos = 254 := by omega
      have hpc4 : s4.pc = R + 116#64 := by
        rw [hpc_raw, hpos254, show (BitVec.ofNat 64 (0xffe6f0 + (254 + 1)) != 0xffe7ef#64) = false by decide, if_neg (by decide)]
        exact pc_reloc R 4104#64 108#64 116#64 (by decide)
      refine ⟨s4, hstep5, hpc4, hr4, fun m hm1 hm2 => by have heq : m = pos := (by omega); rw [heq]; exact hs4_pos,
        fun a ha => hs4_bpres a (by omega), hs4_mp⟩
    | succ n' =>
      have hpc4 : s4.pc = R + 96#64 := by
        rw [hpc_raw, if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide)))]
        exact pc_reloc R 4084#64 108#64 96#64 (by decide)
      have hp1 : pos + 1 = 255 - (n' + 1) := by omega
      rw [hp1] at hs4_x7
      obtain ⟨t, stT, pT, tr, tout, tbpres, tmp⟩ :=
        ih (by omega) s4 (by omega) hpc4 hs4_x7 ((hr4 .x28 (by decide)).trans hx28) ((hr4 .x30 (by decide)).trans hx30)
          (fun m hm1 hm2 => (hs4_bpres _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (horig m (by omega) hm2))
      refine ⟨t, by simpa [show 5 + 5 * (n' + 1) = 5 * (n' + 1 + 1) by omega] using hstep5.trans stT,
        pT, hr4.trans tr (fun _ h => h) (fun _ h => h), ?_, ?_, fun wa hwa => (tmp wa hwa).trans (hs4_mp wa hwa)⟩
      · intro m hm1 hm2
        by_cases heq : m = pos
        · subst heq; rw [tbpres _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hs4_pos
        · exact tout m (by omega) hm2
      · intro a ha; exact (tbpres a (by omega)).trans (hs4_bpres a (by omega))

private theorem patch_step {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (srcBase p : Nat) (hsb_lo : 0xfffa70 ≤ srcBase) (hsb_hi : srcBase + 138 ≤ 0x1000000) (hp : p < 5)
    (s : MachineState) (hpc : s.pc = R + 80#64)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (srcBase + 96 + 2 * p))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (5 - p))
    (hx6 : s.getReg .x6 = 0xffe6f0#64)
    (hx30 : s.getReg .x30 = 0xffe7ef#64)
    (hsrc : ∀ i < 138, s.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8)
    (hr14 : ∀ m < 256, s.getByte (BitVec.ofNat 64 (0xffe6f0 + m)) = r14After p m) :
    ∃ t, Steps img s (6 + 5 * (255 - patchStart p)) (6 + 5 * (255 - patchStart p)) t ∧
      t.pc = R + (if p + 1 < 5 then 80#64 else 124#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (srcBase + 96 + 2 * (p + 1)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (5 - (p + 1)) ∧
      RegsPreserved [.x2, .x5, .x7, .x10, .x28] s t ∧
      (∀ m < 256, t.getByte (BitVec.ofNat 64 (0xffe6f0 + m)) = r14After (p + 1) m) ∧
      (∀ wa : Word, wa.toNat < 0xffe6f0 ∨ 0xffe7f0 ≤ wa.toNat → t.getMem wa = s.getMem wa) := by
  have hst_lt : patchStart p < 255 := by
    have ⟨_, _, _, _, h0, h1, h2, h3, h4⟩ := mtTables_ok
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  -- w20..w23: lbu x7, 0(x2); lbu x28, 1(x2); addi x2, 2; add x7, x6, x7
  have hprep : ∃ s3, Steps img s 4 4 s3 ∧
      s3.pc = R + 96#64 ∧
      s3.getReg .x2 = BitVec.ofNat 64 (srcBase + 96 + 2 * (p + 1)) ∧
      s3.getReg .x7 = BitVec.ofNat 64 (0xffe6f0 + (255 - (255 - patchStart p))) ∧
      s3.getReg .x28 = patchDelta p ∧
      RegsPreserved [.x2, .x7, .x28] s s3 ∧ (∀ a, s3.getMem a = s.getMem a) := by
    have hf20 : fetch img s = some (.base (.LBU .x7 .x2 0#12)) := by rw [CodeAt.fetch_at hcode 20 _ rfl s hpc]; rfl
    have ha20 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + (96 + 2 * p)) := by
      rw [hx2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; congr 1; omega
    have st20 := Steps.of_lbu hf20 (by rw [ha20]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s1 := (s.setReg .x7 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have hr1 : RegsPreserved [.x7] s s1 := fun r hr => by have hne : r ≠ .x7 := fun he => hr (by simp [he]); simp [s1, hne]
    have hs1_pc : s1.pc = R + 84#64 := by simp only [s1, pc_setPC_simp, hpc]; exact pc_add_const R 80#64 4#64 84#64 (by decide)
    have hf21 : fetch img s1 = some (.base (.LBU .x28 .x2 1#12)) := by rw [CodeAt.fetch_at hcode 21 _ rfl s1 hs1_pc]; rfl
    have ha21' : s.getReg .x2 + signExtend12 1#12 = BitVec.ofNat 64 (srcBase + (96 + 2 * p + 1)) := by
      rw [hx2, show signExtend12 1#12 = 1#64 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    have ha21 : s1.getReg .x2 + signExtend12 1#12 = BitVec.ofNat 64 (srcBase + (96 + 2 * p + 1)) := by simpa [s1] using ha21'
    have st21 := Steps.of_lbu hf21 (by rw [ha21]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega))
    set s2 := (s1.setReg .x28 ((s1.getByte (s1.getReg .x2 + signExtend12 1#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
    have hr2 : RegsPreserved [.x7, .x28] s s2 := fun r hr => by
      have h28 : r ≠ .x28 := fun he => hr (by simp [he])
      have h7 : r ≠ .x7 := fun he => hr (by simp [he])
      simp [s2, s1, h28, h7]
    have st22 := symRun_reloc symPatchPrep indPatchPrep (CodeAt.sub hcode 22 2 (by decide)) s2
      (by simp only [s2, pc_setPC_simp, hs1_pc]; exact pc_add_const R 84#64 4#64 88#64 (by decide)) trivial
    set s3 := symPatchPrep.res.st.toState s2 (symPatchPrep.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 22)) - 0x1000#64))
    refine ⟨s3, (st20.trans st21).trans st22,
      by simp only [s3, SymState.toState_pc, symPatchPrep.res, E.eval]; exact pc_reloc R 4104#64 88#64 96#64 (by decide),
      by simp [s3, SymState.toState_getReg, symPatchPrep.res, RegFile.get, E.eval, BinOp.eval, s2, s1, hx2, ← BitVec.ofNat_add, show srcBase + 96 + 2 * p + 2 = srcBase + 96 + 2 * (p + 1) by omega],
      ?_,
      by simp [s3, SymState.toState_getReg, symPatchPrep.res, RegFile.get, E.eval, s2, s1, ha21', getByte_setPC, getByte_setReg, hsrc (96 + 2 * p + 1) (by omega), patchDelta],
      hr2.trans (SymState.regsPreserved presPatchPrep s2 _) (by decide) (by decide),
      fun a => by simp [s3, SymState.toState_getMem, symPatchPrep.res, s2, s1]⟩
    have h7 : s3.getReg .x7 = 0xffe6f0#64 + (mtPacked.getD (96 + 2 * p) 0#8).zeroExtend 64 := by
      simp [s3, SymState.toState_getReg, symPatchPrep.res, RegFile.get, E.eval, BinOp.eval, s2, s1, hx6, ha20, hsrc (96 + 2 * p) (by omega)]
    have hz : (mtPacked.getD (96 + 2 * p) 0#8).zeroExtend 64 = BitVec.ofNat 64 (patchStart p) := by
      apply BitVec.eq_of_toNat_eq; simp [patchStart]
    rw [h7, hz, show (0xffe6f0#64 : Word) = BitVec.ofNat 64 0xffe6f0 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  obtain ⟨s3, stP, hs3_pc, hs3_x2, hs3_x7, hs3_x28, hs3r, hs3_m⟩ := hprep
  obtain ⟨s4, stI, hs4_pc, hs4r, hs4_out, hs4_bp, hs4_mp⟩ :=
    patch_inner hcode (patchDelta p) (r14After p) (255 - patchStart p) (by omega) s3 (by omega) hs3_pc hs3_x7 hs3_x28
      ((hs3r .x30 (by decide)).trans hx30)
      (fun m hm1 hm2 => (getByte_of_memEq hs3_m _).trans (hr14 m (by omega)))
  have h34r : RegsPreserved [.x2, .x7, .x10, .x28] s s4 := hs3r.trans hs4r (by decide) (by decide)
  -- w29..w30: addi x5, -1; bne x5, x0, -40
  have stN := symRun_reloc symPatchONext indPatchONext (CodeAt.sub hcode 29 2 (by decide)) s4 hs4_pc trivial
  set t := symPatchONext.res.st.toState s4 (symPatchONext.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 29)) - 0x1000#64))
  have ht_m : ∀ a, t.getMem a = s4.getMem a := fun a => by simp [t, SymState.toState_getMem, symPatchONext.res]
  have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (5 - p) := (h34r .x5 (by decide)).trans hx5
  have hsub1 : BitVec.ofNat 64 (5 - p) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (5 - (p + 1)) := by
    rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega)]; congr 1
  have hcomb : Steps img s (6 + 5 * (255 - patchStart p)) (6 + 5 * (255 - patchStart p)) t := by
    have h1 := (stP.trans stI).trans stN
    have hs : 4 + 5 * (255 - patchStart p) + symPatchONext.res.steps = 6 + 5 * (255 - patchStart p) := by change 4 + _ + 2 = _; omega
    have hc : 4 + 5 * (255 - patchStart p) + symPatchONext.res.cycles = 6 + 5 * (255 - patchStart p) := by change 4 + _ + 2 = _; omega
    rw [hs, hc] at h1; exact h1
  refine ⟨t, hcomb, ?_,
    (SymState.regsPreserved presPatchONext s4 _ .x2 (by decide)).trans ((hs4r .x2 (by decide)).trans hs3_x2),
    by have h5 : t.getReg .x5 = s4.getReg .x5 + 0xffffffffffffffff#64 := by simp [t, SymState.toState_getReg, symPatchONext.res, RegFile.get, E.eval, BinOp.eval]
       rw [h5, hs4_x5, hsub1],
    h34r.trans (SymState.regsPreserved presPatchONext s4 _) (by decide) (by decide), ?_,
    fun wa hwa => (ht_m wa).trans ((hs4_mp wa hwa).trans (hs3_m wa))⟩
  · have hpc0 : t.pc = (if (s4.getReg .x5 + 0xffffffffffffffff#64 != 0#64) = true then 4060#64 else 4104#64) + (R + 116#64 - 0x1000#64) := by
      simp [t, SymState.toState_pc, symPatchONext.res, E.eval, BinOp.eval, CmpOp.eval]
    rw [hpc0, hs4_x5, hsub1]
    by_cases hm : p + 1 < 5
    · rw [if_pos hm, if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide)))]
      exact pc_reloc R 4060#64 116#64 80#64 (by decide)
    · rw [if_neg hm, show 5 - (p + 1) = 0 by omega, show (BitVec.ofNat 64 0 != 0#64) = false by decide, if_neg (by decide)]
      exact pc_reloc R 4104#64 116#64 124#64 (by decide)
  · intro m hm
    rw [getByte_of_memEq ht_m]; dsimp only [r14After]
    by_cases hrg : patchStart p ≤ m ∧ m < 255
    · rw [if_pos hrg]; exact hs4_out m (by omega) hrg.2
    · rw [if_neg hrg, hs4_bp _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), getByte_of_memEq hs3_m]; exact hr14 m hm

/-! ### Complete 33-word relocatable body (`run_body`, shared by verify & sign!) + 38-word verify wrapper (`run`) -/

/-- Relocatable 33-word body (`8,882` cycles): expands `r0`, `r1`, `r14` (patched), and `mt` from `srcBase`. -/
theorem run_body {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (srcBase : Nat) (hsb_lo : 0xfffa70 ≤ srcBase) (hsb_hi : srcBase + 138 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xffe4f0#64)
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (hx29 : s.getReg .x29 = 1#64)
    (hx31 : s.getReg .x31 = 4#64)
    (hsrc : ∀ i < 138, s.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8) :
    ∃ t, Steps img s 8882 8882 t ∧
      t.pc = R + 132#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (srcBase + 138) ∧
      t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved clobAll s t := by
  have ⟨hr0Ok, hr1Ok, hr14Ok, hmtOk, hp0, hp1, hp2, hp3, hp4⟩ := mtTables_ok
  -- Table 0: r0 (0xffe4f0, off 0, tab 4 -> 1702 steps)
  obtain ⟨s1, st1, p1, s1_2, s1_6, s1_31, s1r, s1_r0, s1_mp⟩ :=
    tab_one hcode srcBase 0 0xffe4f0 4 hsb_hi (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
      s hpc (by simpa using hx2) hx6 hx29 hx31 hsrc
  have hs1_src : ∀ i < 138, s1.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8 := fun i hi => by
    rw [← hsrc i hi]; unfold MachineState.getByte; rw [s1_mp]; right; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
  -- Table 1: r1 (0xffe5f0, off 32, tab 3 -> 1702 steps)
  obtain ⟨s2, st2, p2, s2_2, s2_6, s2_31, s2r, s2_r1, s2_mp⟩ :=
    tab_one hcode srcBase 32 0xffe5f0 3 hsb_hi (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
      s1 (by simpa using p1) (by simpa using s1_2) s1_6 ((s1r .x29 (by decide)).trans hx29) s1_31 hs1_src
  have hs2_src : ∀ i < 138, s2.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8 := fun i hi => by
    rw [← hs1_src i hi]; unfold MachineState.getByte; rw [s2_mp]; right; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
  -- Table 2: r14 base (0xffe6f0, off 64, tab 2 -> 1702 steps)
  obtain ⟨s3, st3, p3, s3_2, s3_6, s3_31, s3r, s3_r14, s3_mp⟩ :=
    tab_one hcode srcBase 64 0xffe6f0 2 hsb_hi (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
      s2 (by simpa using p2) (by simpa using s2_2) s2_6 ((s2r .x29 (by decide)).trans ((s1r .x29 (by decide)).trans hx29)) s2_31 hs2_src
  have hs3_src : ∀ i < 138, s3.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8 := fun i hi => by
    rw [← hs2_src i hi]; unfold MachineState.getByte; rw [s3_mp]; right; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hr123 : RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x30, .x31] s s3 :=
    (s1r.trans s2r (fun _ h => h) (fun _ h => h)).trans s3r (fun _ h => h) (fun _ h => h)
  -- Patch init: w17..w19 (3 steps)
  have stPI := symRun_reloc symPatchInit indPatchInit (CodeAt.sub hcode 17 3 (by decide)) s3 (by simpa using p3) trivial
  set q0 := symPatchInit.res.st.toState s3 (symPatchInit.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 17)) - 0x1000#64))
  have hq0r : RegsPreserved [.x5, .x6, .x30] s3 q0 := SymState.regsPreserved presPatchInit s3 _
  have hq0m : ∀ a, q0.getMem a = s3.getMem a := fun a => by simp [q0, SymState.toState_getMem, symPatchInit.res]
  have hq0_pc : q0.pc = R + 80#64 := by simp only [q0, SymState.toState_pc, symPatchInit.res, E.eval]; exact pc_reloc R 4108#64 68#64 80#64 (by decide)
  have hq0_x2 : q0.getReg .x2 = BitVec.ofNat 64 (srcBase + 96 + 2 * 0) := by rw [hq0r .x2 (by decide), s3_2]
  have hq0_x5 : q0.getReg .x5 = BitVec.ofNat 64 (5 - 0) := by simp [q0, SymState.toState_getReg, symPatchInit.res, RegFile.get, E.eval, BinOp.eval]
  have hq0_x6 : q0.getReg .x6 = 0xffe6f0#64 := by simp [q0, SymState.toState_getReg, symPatchInit.res, RegFile.get, E.eval, BinOp.eval, s3_6]
  have hq0_x30 : q0.getReg .x30 = 0xffe7ef#64 := by simp [q0, SymState.toState_getReg, symPatchInit.res, RegFile.get, E.eval, BinOp.eval, s3_6]
  have hq0_src : ∀ i < 138, q0.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8 := fun i hi => (getByte_of_memEq hq0m _).trans (hs3_src i hi)
  have hq0_r14 : ∀ m < 256, q0.getByte (BitVec.ofNat 64 (0xffe6f0 + m)) = r14After 0 m := fun m hm => (getByte_of_memEq hq0m _).trans (s3_r14 m hm)
  -- 5 patch iterations: p = 0, 1, 2, 3, 4
  have keepSrc : ∀ {u v : MachineState}, (∀ wa : Word, wa.toNat < 0xffe6f0 ∨ 0xffe7f0 ≤ wa.toNat → v.getMem wa = u.getMem wa) →
      (∀ i < 138, u.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8) →
      (∀ i < 138, v.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8) := fun hm hu i hi => by
    rw [← hu i hi]; unfold MachineState.getByte; rw [hm]; right; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
  obtain ⟨q1, stP0, pq1, q1_2, q1_5, q1r, q1_r14, q1_mp⟩ := patch_step hcode srcBase 0 hsb_lo hsb_hi (by decide) q0 hq0_pc hq0_x2 hq0_x5 hq0_x6 hq0_x30 hq0_src hq0_r14
  obtain ⟨q2, stP1, pq2, q2_2, q2_5, q2r, q2_r14, q2_mp⟩ := patch_step hcode srcBase 1 hsb_lo hsb_hi (by decide) q1 (by simpa using pq1) q1_2 q1_5 ((q1r .x6 (by decide)).trans hq0_x6) ((q1r .x30 (by decide)).trans hq0_x30) (keepSrc q1_mp hq0_src) q1_r14
  obtain ⟨q3, stP2, pq3, q3_2, q3_5, q3r, q3_r14, q3_mp⟩ := patch_step hcode srcBase 2 hsb_lo hsb_hi (by decide) q2 (by simpa using pq2) q2_2 q2_5 ((q2r .x6 (by decide)).trans ((q1r .x6 (by decide)).trans hq0_x6)) ((q2r .x30 (by decide)).trans ((q1r .x30 (by decide)).trans hq0_x30)) (keepSrc q2_mp (keepSrc q1_mp hq0_src)) q2_r14
  obtain ⟨q4, stP3, pq4, q4_2, q4_5, q4r, q4_r14, q4_mp⟩ := patch_step hcode srcBase 3 hsb_lo hsb_hi (by decide) q3 (by simpa using pq3) q3_2 q3_5 ((q3r .x6 (by decide)).trans ((q2r .x6 (by decide)).trans ((q1r .x6 (by decide)).trans hq0_x6))) ((q3r .x30 (by decide)).trans ((q2r .x30 (by decide)).trans ((q1r .x30 (by decide)).trans hq0_x30))) (keepSrc q3_mp (keepSrc q2_mp (keepSrc q1_mp hq0_src))) q3_r14
  obtain ⟨q5, stP4, pq5, q5_2, q5_5, q5r, q5_r14, q5_mp⟩ := patch_step hcode srcBase 4 hsb_lo hsb_hi (by decide) q4 (by simpa using pq4) q4_2 q4_5 ((q4r .x6 (by decide)).trans ((q3r .x6 (by decide)).trans ((q2r .x6 (by decide)).trans ((q1r .x6 (by decide)).trans hq0_x6)))) ((q4r .x30 (by decide)).trans ((q3r .x30 (by decide)).trans ((q2r .x30 (by decide)).trans ((q1r .x30 (by decide)).trans hq0_x30)))) (keepSrc q4_mp (keepSrc q3_mp (keepSrc q2_mp (keepSrc q1_mp hq0_src)))) q4_r14
  have hq5r : RegsPreserved [.x2, .x5, .x7, .x10, .x28] q0 q5 :=
    (((q1r.trans q2r (fun _ h => h) (fun _ h => h)).trans q3r (fun _ h => h) (fun _ h => h)).trans q4r (fun _ h => h) (fun _ h => h)).trans q5r (fun _ h => h) (fun _ h => h)
  have hq5_mp : ∀ wa : Word, wa.toNat < 0xffe6f0 ∨ 0xffe7f0 ≤ wa.toNat → q5.getMem wa = s3.getMem wa :=
    fun wa hwa => (q5_mp wa hwa).trans ((q4_mp wa hwa).trans ((q3_mp wa hwa).trans ((q2_mp wa hwa).trans ((q1_mp wa hwa).trans (hq0m wa)))))
  -- mt_jump: w31..w32 (2 steps: x6 = 0xfff970, j R)
  have stMJ := symRun_reloc symMtJump indMtJump (CodeAt.sub hcode 31 2 (by decide)) q5 (by simpa using pq5) trivial
  set s4 := symMtJump.res.st.toState q5 (symMtJump.res.pc.eval q5 + ((R + BitVec.ofNat 64 (4 * 31)) - 0x1000#64))
  have hs4r : RegsPreserved [.x6] q5 s4 := SymState.regsPreserved presMtJump q5 _
  have hs4m : ∀ a, s4.getMem a = q5.getMem a := fun a => by simp [s4, SymState.toState_getMem, symMtJump.res]
  have hr_s4 : RegsPreserved clobAll s s4 := by
    have hq : RegsPreserved clobAll s q0 := hr123.trans hq0r (by decide) (by decide)
    have hq' : RegsPreserved clobAll s q5 := hq.trans hq5r (fun _ h => h) (by decide)
    exact hq'.trans hs4r (fun _ h => h) (by decide)
  have hs4_x15 : s4.getReg .x4 = 0x1000000#64 := (hr_s4 .x4 (by decide)).trans hx15
  have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 0xfff970 := by
    have hq5_15 : q5.getReg .x4 = 0x1000000#64 := (hq5r .x4 (by decide)).trans ((hq0r .x4 (by decide)).trans ((hr123 .x4 (by decide)).trans hx15))
    simp [s4, SymState.toState_getReg, symMtJump.res, RegFile.get, E.eval, BinOp.eval, hq5_15]
  have hs4_pc : s4.pc = R := by
    simp only [s4, SymState.toState_pc, symMtJump.res, E.eval]
    have h0 := pc_reloc R 3972#64 124#64 0#64 (by decide); simpa using h0
  have hs4_x2 : s4.getReg .x2 = BitVec.ofNat 64 (srcBase + 106) := by
    rw [hs4r .x2 (by decide), q5_2]
  have hs4_x29 : s4.getReg .x29 = 1#64 := (hs4r .x29 (by decide)).trans ((hq5r .x29 (by decide)).trans ((hq0r .x29 (by decide)).trans ((hr123 .x29 (by decide)).trans hx29)))
  have hs4_x31 : s4.getReg .x31 = BitVec.ofNat 64 1 := (hs4r .x31 (by decide)).trans ((hq5r .x31 (by decide)).trans ((hq0r .x31 (by decide)).trans s3_31))
  have hs4_src : ∀ i < 138, s4.getByte (BitVec.ofNat 64 (srcBase + i)) = mtPacked.getD i 0#8 :=
    fun i hi => (getByte_of_memEq hs4m _).trans (keepSrc q5_mp (keepSrc q4_mp (keepSrc q3_mp (keepSrc q2_mp (keepSrc q1_mp hq0_src)))) i hi)
  -- Table 3: mt (0xfff970, off 106, tab 1 -> 1701 steps)
  obtain ⟨t, st4, pt, t_2, t_6, _, tr, t_mt, t_mp⟩ :=
    tab_one hcode srcBase 106 0xfff970 1 hsb_hi (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
      s4 hs4_pc hs4_x2 hs4_x6 hs4_x29 hs4_x31 hs4_src
  have hcomb : Steps img s 8882 8882 t := by
    have h1 := (((((((((st1.trans st2).trans st3).trans stPI).trans stP0).trans stP1).trans stP2).trans stP3).trans stP4).trans stMJ).trans st4
    have hs : (if 4 = 1 then 1701 else 1702) + (if 3 = 1 then 1701 else 1702) + (if 2 = 1 then 1701 else 1702) +
        symPatchInit.res.steps + (6 + 5 * (255 - patchStart 0)) + (6 + 5 * (255 - patchStart 1)) +
        (6 + 5 * (255 - patchStart 2)) + (6 + 5 * (255 - patchStart 3)) + (6 + 5 * (255 - patchStart 4)) +
        symMtJump.res.steps + (if 1 = 1 then 1701 else 1702) = 8882 := by
      change 1702 + 1702 + 1702 + 3 + _ + _ + _ + _ + _ + 2 + 1701 = 8882; rw [hp0, hp1, hp2, hp3, hp4]
    have hc : (if 4 = 1 then 1701 else 1702) + (if 3 = 1 then 1701 else 1702) + (if 2 = 1 then 1701 else 1702) +
        symPatchInit.res.cycles + (6 + 5 * (255 - patchStart 0)) + (6 + 5 * (255 - patchStart 1)) +
        (6 + 5 * (255 - patchStart 2)) + (6 + 5 * (255 - patchStart 3)) + (6 + 5 * (255 - patchStart 4)) +
        symMtJump.res.cycles + (if 1 = 1 then 1701 else 1702) = 8882 := by
      change 1702 + 1702 + 1702 + 3 + _ + _ + _ + _ + _ + 2 + 1701 = 8882; rw [hp0, hp1, hp2, hp3, hp4]
    rw [hs, hc] at h1; exact h1
  have htr_all : RegsPreserved clobAll s t := hr_s4.trans tr (fun _ h => h) (by decide)
  have hmem_pres : ∀ wa : Word, (wa.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ wa.toNat ∧ wa.toNat < 0xfff970) ∨ 0xfffa70 ≤ wa.toNat) → t.getMem wa = s.getMem wa := by
    intro wa hwa
    rw [t_mp wa (by omega), hs4m, hq5_mp wa (by omega), s3_mp wa (by omega), s2_mp wa (by omega), s1_mp wa (by omega)]
  refine ⟨t, hcomb, by simpa using pt, by simpa [show srcBase + 106 + 32 = srcBase + 138 by omega] using t_2,
    t_6, (tr .x4 (by decide)).trans hs4_x15, ?_, ?_, ?_, ?_, hmem_pres, htr_all⟩
  · intro k hk
    refine wordOfBytes t (0xffe4f0 + 8 * k) (by omega) (by omega) _ fun b hb => ?_
    have hkeep : t.getByte (BitVec.ofNat 64 (0xffe4f0 + 8 * k + b)) = s1.getByte (BitVec.ofNat 64 (0xffe4f0 + 8 * k + b)) := by
      unfold MachineState.getByte
      have ha : (alignToDword (BitVec.ofNat 64 (0xffe4f0 + 8 * k + b))).toNat < 0xffe5f0 := by
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [t_mp _ (Or.inl (by omega)), hs4m, hq5_mp _ (Or.inl (by omega)), s3_mp _ (Or.inl (by omega)), s2_mp _ (Or.inl (by omega))]
    rw [hkeep, show 0xffe4f0 + 8 * k + b = 0xffe4f0 + (8 * k + b) by omega, s1_r0 (8 * k + b) (by omega), hr0Ok k hk b hb]
  · intro k hk
    refine wordOfBytes t (0xffe5f0 + 8 * k) (by omega) (by omega) _ fun b hb => ?_
    have hkeep : t.getByte (BitVec.ofNat 64 (0xffe5f0 + 8 * k + b)) = s2.getByte (BitVec.ofNat 64 (0xffe5f0 + 8 * k + b)) := by
      unfold MachineState.getByte
      have ha : (alignToDword (BitVec.ofNat 64 (0xffe5f0 + 8 * k + b))).toNat < 0xffe6f0 := by
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [t_mp _ (Or.inl (by omega)), hs4m, hq5_mp _ (Or.inl (by omega)), s3_mp _ (Or.inl (by omega))]
    rw [hkeep, show 0xffe5f0 + 8 * k + b = 0xffe5f0 + (8 * k + b) by omega, s2_r1 (8 * k + b) (by omega), hr1Ok k hk b hb]
  · intro k hk
    refine wordOfBytes t (0xffe6f0 + 8 * k) (by omega) (by omega) _ fun b hb => ?_
    have hkeep : t.getByte (BitVec.ofNat 64 (0xffe6f0 + 8 * k + b)) = q5.getByte (BitVec.ofNat 64 (0xffe6f0 + 8 * k + b)) := by
      unfold MachineState.getByte
      have ha : (alignToDword (BitVec.ofNat 64 (0xffe6f0 + 8 * k + b))).toNat < 0xffe7f0 := by
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [t_mp _ (Or.inl (by omega)), hs4m]
    rw [hkeep, show 0xffe6f0 + 8 * k + b = 0xffe6f0 + (8 * k + b) by omega, q5_r14 (8 * k + b) (by omega), hr14Ok k hk b hb]
  · intro k hk
    refine wordOfBytes t (0xfff970 + 8 * k) (by omega) (by omega) _ fun b hb => ?_
    rw [show 0xfff970 + 8 * k + b = 0xfff970 + (8 * k + b) by omega, t_mt (8 * k + b) (by omega), hmtOk k hk b hb]

/-- Verify wrapper: 5-word init + 33-word body (`8,887` cycles, `BootAt s` -> `LebAt t` + all 4 FTS tables). -/
theorem run {img : Image} {R : Word} (hcode : CodeAt img R words)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffdd0#64) (hin : BootAt s) :
    ∃ t, Steps img s 8887 8887 t ∧
      t.pc = R + 152#64 ∧
      t.getReg .x2 = 0xfffe5a#64 ∧
      t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      LebAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved (.x4 :: clobAll) s t := by
  have hmt_len : mtPacked.length = 138 := by decide +kernel
  have hmt_boot : ∀ i < 138, bootData.getD i 0#8 = mtPacked.getD i 0#8 := fun i hi => by
    unfold bootData; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < mtPacked.length)]
  have hvf_boot : ∀ i < 412, bootData.getD (138 + i) 0#8 = vfData.getD i 0#8 := fun i hi => by
    unfold bootData; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : mtPacked.length ≤ 138 + i), hmt_len, show 138 + i - 138 = i by omega]
  have hinitC : CodeAt img R initWords := by
    have h := CodeAt.sub hcode 0 5 (by decide)
    have he : (words.drop 0).take 5 = initWords := by decide +kernel
    rw [he] at h; simpa using h
  have hbodyC : CodeAt img (R + 20#64) bodyWords := by
    have h := CodeAt.sub hcode 5 33 (by decide)
    have he : (words.drop 5).take 33 = bodyWords := by decide +kernel
    rw [he] at h; exact h
  have st0 := symRun_reloc symInit indInit hinitC s hpc trivial
  set s1 := symInit.res.st.toState s (symInit.res.pc.eval s + (R - 0x1000#64))
  have hs1r : RegsPreserved [.x6, .x4, .x29, .x31] s s1 := SymState.regsPreserved presInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by simp [s1, SymState.toState_getMem, symInit.res]
  obtain ⟨t, stB, pt, t2, t6, t15, tr0, tr1, tr14, tmt, tmem, tr⟩ :=
    run_body hbodyC 0xfffdd0 (by decide) (by decide) s1
      (by simp only [s1, SymState.toState_pc, symInit.res, E.eval]; have h0 := pc_reloc R 4116#64 0#64 20#64 (by decide); simpa using h0)
      ((hs1r .x2 (by decide)).trans hsp)
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by rw [getByte_of_memEq hs1m, hin i (by omega), hmt_boot i hi])
  refine ⟨t, st0.trans stB, by rw [pt]; exact pc_add_const R 20#64 132#64 152#64 (by decide), t2, t6, t15, ?_,
    tr0, tr1, tr14, tmt, fun a ha => (tmem a ha).trans (hs1m a), hs1r.trans tr (by decide) (by decide)⟩
  intro i hi
  have hkeep : t.getByte (BitVec.ofNat 64 (0xfffe5a + i)) = s.getByte (BitVec.ofNat 64 (0xfffe5a + i)) := by
    unfold MachineState.getByte
    rw [tmem _ (.inr (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))), hs1m]
  rw [hkeep, show 0xfffe5a + i = 0xfffdd0 + (138 + i) by omega, hin (138 + i) (by omega), hvf_boot i hi]

end ShrincsGolfCandidate.S2769.Machine.MtExpand
