import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-!
# [zK] Start-up decoder of the keygen image (`kg_rodec`)

`keygenImage` carries `kgData` (198 bytes) instead of the 768-byte table: a stream for the 79 dwords of `kroWords`.
The stored stream starts at `0xffff10`. The entry code restores the first sixteen bytes and sets `sp` to `0xffff30`. `kg_rodec` sits at `0x1c1c`, decodes the stream in place to `0xfffd80`, sets `sp` there and jumps back to the second instruction of `kg_start`.
Each word is stored as big-endian base-128 groups. The last byte has its high bit set and is read as
a signed byte. The decoder adds 129 to the accumulator. When the last byte's low nibble is
zero, it drops the accumulator's four low bits and shifts the remaining bits left by seven.
-/

namespace ShrincsGolfCandidate.S2769.Machine.KgDec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

theorem kg_len : kgData.length = 198 := by decide +kernel

/-- The stream at `dataBase`. -/
def LebAt (s : MachineState) : Prop := ∀ i < 198, s.getByte (BitVec.ofNat 64 (0xffff30 + i)) = kgData.getD i 0#8

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s) (heq : ∀ a : Word, 0xffff30 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

/-! ### Stream data facts -/

/-- Stream offset of dword `d` (`lebOff 79 = 198`). -/
def lebOffs : List Nat := [
  0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 17, 20, 30, 31, 35, 45, 48, 51, 53,
  55, 58, 59, 63, 66, 70, 73, 75, 76, 79, 80, 84, 87, 91, 93, 95, 96, 99, 100, 104,
  107, 111, 113, 115, 116, 119, 120, 124, 127, 131, 133, 134, 135, 138, 139, 143, 146, 150, 152, 153,
  154, 157, 158, 162, 165, 169, 171, 172, 173, 176, 177, 187, 191, 192, 193, 194, 195, 196, 197, 198
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (kgData.getD j 0#8).signExtend 64

/-- One `slli`/`add` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- The dwords the decoder writes: the table. -/
abbrev decWord (d : Nat) : Word := kroWords.getD (16 + d) 0

/-- `t1` after the bytes of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d)

/-- A zero low nibble in the terminating byte marks a shifted quotient. -/
def dwQuot (d : Nat) : Bool := (sbyte (lebOff (d + 1) - 1) &&& 15#64) == 0#64

/-- Dword `d`: last-byte marks, the decoded word, and the in-place and exit conditions. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 198 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = true ∧
  (if dwQuot d = true then ((dwAcc d + 129#64) >>> 4) <<< 7 else dwAcc d + 129#64) = decWord d ∧
  (if d + 1 < 79 then 0xfffd80 + 8 * (d + 1) < 0xffff30 + lebOff (d + 1) else 0xffff30 + lebOff (d + 1) ≤ 0xfffd80 + 8 * (d + 1))

theorem dwOk_all : ∀ d < 79, DwOk d := by decide +kernel

theorem lebOff_0 : lebOff 0 = 0 := by decide
theorem lebOff_end : lebOff 79 = 198 := by decide

/-- SafeSteps for dword `d`, and for dwords `d .. d + n - 1`. -/
def dwValueSteps (d : Nat) : Nat := 3 + (if dwQuot d = true then 2 else 0)

def dwSteps (d : Nat) : Nat := 4 + 5 * (lebOff (d + 1) - lebOff d) + dwValueSteps d

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 79 = 1609 := by decide +kernel

/-! ### Helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem ofNat_ne' {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

theorem SafeSteps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : safeAccessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    SafeSteps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, safeAccessValid_accessValid hv, LoadKind.read, LoadKind.width]
  exact SafeSteps.step hf hs (by simpa [SafeInstr, memAccess] using safeAccessValid_safeWord hv) (SafeSteps.refl _)

/-! ### The decoder words and their blocks -/

def rodecCode : List (BitVec 32) := [0xe5010293#32, 0x00000313#32, 0x00010383#32, 0x00110113#32, 0x00731313#32, 0x00730333#32, 0xfe03d8e3#32, 0x08130e13#32, 0x00f3f393#32, 0x00039663#32, 0x004e5e13#32, 0x007e1e13#32, 0x01c2b023#32, 0x00828293#32, 0xfc22e6e3#32, 0xd8828113#32]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 1
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 1).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 3).take 4
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 7).take 3
private def rdBlkQ : List (BitVec 32) := (rodecCode.drop 10).take 2
private def rdBlkW : List (BitVec 32) := (rodecCode.drop 12).take 3
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 15).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 2
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 4
shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 3
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x5] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x6] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x6] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x7, .x28] rdSymT.res.st.regs = true := rfl
private theorem rdPresQ : regFilePreserved [.x28] rdSymQ.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x5] rdSymW.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilT : rdSymT.res.st.mem = [] := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### The dword stream -/

/-- One stream byte: `lb t2, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 198) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xffff30 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xffff30 + j)) = kgData.getD j 0#8) :
    ∃ t, SafeSteps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 28#64 else R + 8#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xffff30 + (j + 1)) ∧
      t.getReg .x6 = accStep (s.getReg .x6) j ∧
      t.getReg .x7 = sbyte j ∧
      RegsPreserved [.x2, .x6, .x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x7 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 2 0x00010383#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xffff30 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : safeAccessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply safeAccessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
    · right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega
  have hlb := SafeSteps.of_lb hf hv
  set s1 := (s.setReg .x7 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 3) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_7 : s1.getReg .x7 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_safe_reloc rdSymB rdIndepB (CodeAt.sub hcode 3 4 (by decide)) s1 hs1pc
    (by simp [Result.obligsSafe, rdSymB.res, Oblig.allSafe])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x6] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, SafeSteps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_7]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x6 (by decide), hs1_7]
    rfl
  · rw [hregB .x7 (by decide), hs1_7]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 198) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 8#64 → s.getReg .x2 = BitVec.ofNat 64 (0xffff30 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xffff30 + i)) = kgData.getD i 0#8) →
      ∃ t, SafeSteps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 28#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xffff30 + e) ∧
        t.getReg .x6 = accFrom (s.getReg .x6) j (n + 1) ∧
        t.getReg .x7 = sbyte (e - 1) ∧
        RegsPreserved [.x2, .x6, .x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht6, ht7, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht6]; rfl,
      by rw [ht7, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht16, _, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 8#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht6', ht7, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, SafeSteps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht7,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht6', ht16]; rfl

/-- Restore the literal or shifted quotient before storing it. -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 79) (s : MachineState) (hpc : s.pc = R + 28#64)
    (ha2 : s.getReg .x6 = dwAcc d) (ha4 : s.getReg .x7 = sbyte (lebOff (d + 1) - 1)) :
    ∃ t, SafeSteps image s (dwValueSteps d) (dwValueSteps d) t ∧ t.pc = R + 48#64 ∧
      t.getReg .x28 = decWord d ∧ RegsPreserved [.x7, .x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval, _⟩ := dwOk_all d hd
  have hstT := symRun_safe_reloc rdSymT rdIndepT (CodeAt.sub hcode 7 3 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligsSafe, rdSymT.res, Oblig.allSafe])
  set u := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hu
  have hu28 : u.getReg .x28 = dwAcc d + 129#64 := by
    rw [hu, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hregT : RegsPreserved [.x7, .x28] s u := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hupc : u.pc = if dwQuot d = true then R + 40#64 else R + 48#64 := by
    rw [hu, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha4]
    change (if !(dwQuot d) then 0x1014#64 else 0x100c#64) + (R + 28#64 - 0x1000#64) = _
    by_cases hq : dwQuot d = true
    · simp only [hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
    · have hq' : dwQuot d = false := by simpa only [Bool.not_eq_true] using hq
      simp only [hq', Bool.not_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  by_cases hq : dwQuot d = true
  · rw [if_pos hq] at hval hupc
    have hstQ := symRun_safe_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 10 2 (by decide)) u
      (by rw [hupc]) (by simp [Result.obligsSafe, rdSymQ.res, Oblig.allSafe])
    set t := rdSymQ.res.st.toState u (rdSymQ.res.pc.eval u + ((R + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with ht
    have hregQ : RegsPreserved [.x28] u t := SymState.regsPreserved rdPresQ u _
    refine ⟨t, SafeSteps.of_eq (hstT.trans hstQ)
      (by simp [rdSymT.res, rdSymQ.res, dwValueSteps, hq]) (by simp [rdSymT.res, rdSymQ.res, dwValueSteps, hq]),
      ?_, ?_, hregT.trans hregQ (fun _ h => h) (by decide), ?_⟩
    · rw [ht, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
    · rw [ht, SymState.toState_getReg]
      simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hu28]
      exact hval
    · intro a; rw [SymState.memEq_of_nil rdMemNilQ u _ a, hmemT]
  · rw [if_neg hq] at hval hupc
    refine ⟨u, SafeSteps.of_eq hstT (by simp [rdSymT.res, dwValueSteps, hq]) (by simp [rdSymT.res, dwValueSteps, hq]),
      hupc, hu28.trans hval, hregT, hmemT⟩

/-- One dword: `li t1, 0`, its bytes, its value, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 79) (s : MachineState) (hpc : s.pc = R + 4#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xffff30 + lebOff d))
    (ha1 : s.getReg .x5 = BitVec.ofNat 64 (0xfffd80 + 8 * d))
    (hbytes : ∀ i, lebOff d ≤ i → i < 198 →
      s.getByte (BitVec.ofNat 64 (0xffff30 + i)) = kgData.getD i 0#8) :
    ∃ t, SafeSteps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 79 then R + 4#64 else R + 60#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xffff30 + lebOff (d + 1)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0xfffd80 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffd80 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfffd80 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _, hexit⟩ := dwOk_all d hd
  -- `li t1, 0`
  have hstD := symRun_safe_reloc rdSymD rdIndepD (CodeAt.sub hcode 1 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligsSafe, rdSymD.res, Oblig.allSafe])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_6 : s1.getReg .x6 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x6] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_6, hs2_7, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_6, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega] at hs2_6
  have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 (0xfffd80 + 8 * d) := by
    rw [hregB .x5 (by decide), hregD .x5 (by decide), ha1]
  -- the value
  obtain ⟨s3, hstV, hs3pc, hs3_28, hregV, hmemV⟩ := rd_value hcode d hd s2 hs2pc hs2_6 hs2_7
  have hs3_5 : s3.getReg .x5 = BitVec.ofNat 64 (0xfffd80 + 8 * d) := by rw [hregV .x5 (by decide), hs2_5]
  have hs3_2 : s3.getReg .x2 = BitVec.ofNat 64 (0xffff30 + lebOff (d + 1)) := by rw [hregV .x2 (by decide), hs2_2]
  -- `[sd t3, 0(t0); addi t0, t0, 8; bltu t0, sp, dw]`
  have hstW := symRun_safe_reloc rdSymW rdIndepW (CodeAt.sub hcode 12 3 (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligsSafe, rdSymW.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hs3_5, BitVec.add_zero]
      apply safeAccessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega)
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x5] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, SafeSteps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_5, hs3_2, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffd80 + 8 * d + 8)) (BitVec.ofNat 64 (0xffff30 + lebOff (d + 1))) =
        decide (d + 1 < 79) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hc : d + 1 < 79
      · rw [if_pos hc] at hexit
        exact decide_eq_decide.mpr ⟨fun _ => hc, fun _ => by omega⟩
      · rw [if_neg hc] at hexit
        exact decide_eq_decide.mpr ⟨fun _ => by omega, fun h => absurd h hc⟩
    by_cases hc : d + 1 < 79
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregW .x2 (by decide), hs3_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_5, bv_ofNat_add]
    congr 1
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_5, BitVec.add_zero, ↓reduceIte, hs3_28]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_5, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x2, .x5, .x6, .x7, .x28]) (by decide) (by decide)).trans hregW (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 79) (hk' : k < 79) :
    BitVec.ofNat 64 (0xfffd80 + 8 * k) ≠ BitVec.ofNat 64 (0xfffd80 + 8 * d) :=
  ofNat_ne' (by omega) (by omega) (by omega)

/-- The store of dword `d` leaves the stream bytes from `lebOff (d + 1)` on alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d + 1 < 79)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfffd80 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : lebOff (d + 1) ≤ i)
    (hi' : i < 198) :
    t.getByte (BitVec.ofNat 64 (0xffff30 + i)) = s.getByte (BitVec.ofNat 64 (0xffff30 + i)) := by
  obtain ⟨_, _, _, _, _, hexit⟩ := dwOk_all d (by omega)
  rw [if_pos hd] at hexit
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 78`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 78 → s.pc = R + 4#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xffff30 + lebOff d) →
      s.getReg .x5 = BitVec.ofNat 64 (0xfffd80 + 8 * d) →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffd80 + 8 * k)) = decWord k) →
      (∀ i, lebOff d ≤ i → i < 198 →
        s.getByte (BitVec.ofNat 64 (0xffff30 + i)) = kgData.getD i 0#8) →
      ∃ t, SafeSteps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 60#64 ∧ t.getReg .x5 = BitVec.ofNat 64 (0xfffd80 + 8 * 79) ∧
        (∀ k < 79, t.getMem (BitVec.ofNat 64 (0xfffd80 + 8 * k)) = decWord k) ∧
        (∀ a : Word, (a.toNat < 0xfffd80 ∨ 0xfffd80 + 8 * 79 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 hwords hbytes
    obtain rfl : d = 78 := by omega
    obtain ⟨t, hst, htpc, _, ht5, htw, htm, hreg⟩ := rd_dword hcode 78 (by decide) s hpc hsp ha1 hbytes
    refine ⟨t, hst, by rw [htpc]; rfl, ht5, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 78
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 hwords hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht15, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 hbytes
    have ht1pc' : t1.pc = R + 4#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht5, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht15
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h1 h2]
        exact hbytes i (Nat.le_trans (Nat.le_of_lt (dwOk_all d (by omega)).1) h1) h2)
    refine ⟨t, hst1.trans hst, htpc, ht5, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]


/-- The decoder from `rodec` to its tail word (`1614` steps). -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xffff30#64) (hleb : LebAt s) :
    ∃ t, SafeSteps image s 1611 1611 t ∧ t.pc = R + 64#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xfffd80 ∧ (∀ k < 79, t.getMem (BitVec.ofNat 64 (0xfffd80 + 8 * k)) = decWord k) ∧
      (∀ a : Word, (a.toNat < 0xfffd80 ∨ 0xfffd80 + 8 * 79 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t := by
  -- `addi t0, sp, -512`
  have hstP := symRun_safe_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 1 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligsSafe, rdSymP.res, Oblig.allSafe])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 4#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x5] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 (0xfffd80 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_5, hs2w, hs2m, hregL⟩ :=
    rd_loop hcode 78 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_5 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  -- `addi sp, t0, -768`
  have hstX := symRun_safe_reloc rdSymX rdIndepX (CodeAt.sub hcode 15 1 (by decide)) s2
    hs2pc (by simp [Result.obligsSafe, rdSymX.res, Oblig.allSafe])
  set t := rdSymX.res.st.toState s2 (rdSymX.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s2 t := SymState.regsPreserved rdPresX s2 _
  have hmemX : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilX s2 _
  refine ⟨t, SafeSteps.of_eq ((hstP.trans hstL).trans hstX)
    (by rw [dwStepsFrom_all]; rfl) (by rw [dwStepsFrom_all]; rfl), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs2_5]; rfl
  · intro k hk
    rw [hmemX]; exact hs2w k hk
  · intro a ha
    rw [hmemX, hs2m a ha, hmemP]
  · exact RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28])
      (RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28]) hregP hregL (by decide) (by decide))
      hregX (by decide) (by decide)


/-! ### Decoder entry and return jump -/

shrincs_block kgEntry := symRun {} ((CODE_kg_start.drop 0).take 1) 0x1000#64 2
shrincs_block kgExit := symRun {} ((CODE_kg_rodec.drop 16).take 2) 0x15e4#64 3

theorem codeAt_rodec : CodeAt keygenImage 0x15a4#64 rodecCode :=
  CodeAt.sub codeAt_KG_kg_rodec 0 16 (by decide)

theorem kg_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xffff30#64) (hleb : LebAt s) :
    ∃ t, SafeSteps keygenImage s 1614 1614 t ∧ t.pc = 0x1004#64 ∧
      t.getReg .x2 = 0xfffd80#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      (∀ k < 79, t.getMem (BitVec.ofNat 64 (0xfffd80 + 8 * k)) = kroWords.getD (16 + k) 0) ∧
      (∀ a : Word, (a.toNat < 0xfffd80 ∨ 0xfffd80 + 8 * 79 ≤ a.toNat) → t.getMem a = s.getMem a) := by
  have hj := symRun_safe_sound kgEntry (CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)) s hpc trivial
  let v := kgEntry.res.toState s
  have hp : v.pc = KG_PC_kg_rodec := rfl
  obtain ⟨u, h, p, r2, ro, m, _⟩ := rd_run codeAt_rodec v hp hsp hleb
  have he := symRun_safe_sound kgExit (CodeAt.sub codeAt_KG_kg_rodec 16 2 (by decide)) u p trivial
  let t := kgExit.res.toState u
  have t2 : t.getReg .x2 = 0xfffd80#64 := r2
  have t3 : t.getReg .x3 = 0x1000#64 := rfl
  exact ⟨t, (hj.trans h).trans he, rfl, t2, t3, ro, fun a ha => m a ha⟩

end ShrincsGolfCandidate.S2769.Machine.KgDec
