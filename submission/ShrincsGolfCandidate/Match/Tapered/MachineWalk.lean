import ShrincsGolfCandidate.Match.Tapered.MachineDigits

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace RingWalk
open Routing Limbs Contest

/-- 10 instructions, 16 ordinary cycles. -/
def signChainCode : List (BitVec 32) := [
  0x03e2f2b3#32, 0x00729293#32, 0x00c2e633#32, 0x0015d293#32, 0x00560633#32,
  0x03f59593#32, 0x43f5d593#32, 0x0445f593#32, 0x00b605b3#32, 0x03e5f633#32]

shrincs_block signChainRun := symRun {noAlias := true} signChainCode 0x1000#64 10

theorem signChain_at : CodeAt signImage 0x6ca0#64 signChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 20 ordinary cycles. -/
def specialCode : List (BitVec 32) := [
  0x0292f2b3#32, 0x00729293#32, 0x00c2e633#32, 0x0295f5b3#32, 0x032585b3#32,
  0x00c585b3#32, 0x0295f633#32, 0xf3dff06f#32]

shrincs_block specialRun := symRun {noAlias := true} specialCode 0x1000#64 8

theorem special_at : CodeAt signImage 0x6d70#64 specialCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 16 ordinary cycles. -/
def verifyChainCode : List (BitVec 32) := [
  0x03d2f2b3#32, 0x00729293#32, 0x00c2e633#32, 0x0015d293#32, 0x00560633#32,
  0x03f59593#32, 0x43f5d593#32, 0x0445f593#32, 0x00b605b3#32, 0x03d5f633#32]

shrincs_block verifyChainRun := symRun {noAlias := true} verifyChainCode 0x1000#64 10

theorem verifyChain_at : CodeAt verifyImage 0x2e68#64 verifyChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem special_verify : CodeAt verifyImage 0x2f38#64 specialCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- The shift/sign-extension pair replicates just the parity bit. -/
theorem parity (x : Word) : BitVec.sshiftRight (x <<< 63) 63 = -(x &&& 1) := by
  have h : x <<< 63 = (x &&& 1) <<< 63 := by
    rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,BitVec.toNat_and,
      show (1 : Word).toNat = 1 from rfl,Nat.and_one_is_mod,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      show 2^64 = 2 * (2^63 : ℕ) by decide,Nat.mul_mod_mul_right,Nat.mul_mod_mul_right,
      Nat.mod_mod]
  have hh : (x &&& 1).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and,show (1 : Word).toNat = 1 from rfl,Nat.and_one_is_mod]
  have he : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
    rw [BitVec.toNat_eq,BitVec.toNat_eq (y := 1),hh,show (0 : Word).toNat = 0 from rfl,
      show (1 : Word).toNat = 1 from rfl];omega
  rw [h];rcases he with e|e <;> rw [e] <;> rfl

theorem guard_add (x : Answer) :
    (rv64_remu (c x) 143 <<< 7) ||| (b x >>> 57) =
      (b x >>> 57) + (rv64_remu (c x) 143 <<< 7) := by
  have ha : (b x >>> 57).toNat < 2^7 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have := (b x).isLt;omega
  have hb : (rv64_remu (c x) 143).toNat < 143 := by
    rw [rv64_remu_toNat _ _ (by decide)]
    exact Nat.mod_lt _ (by decide)
  rw [BitVec.or_comm,BitVec.toNat_eq,BitVec.toNat_or,BitVec.toNat_add,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift ha,Nat.shiftLeft_eq]

def chainPC : Caller → Word
  | .signer => 0x6ca0
  | .verifier => 0x2e68
def specialPC : Caller → Word
  | .signer => 0x6d70
  | .verifier => 0x2f38

def modulus : Caller → Reg
  | .signer => .x30
  | .verifier => .x29

theorem guard_steps (k : Caller) (s : MachineState) (x : Answer)
    (hp : s.pc = specialPC k) (h5 : s.getReg .x5 = c x)
    (h9 : s.getReg .x9 = 143) (h11 : s.getReg .x11 = d x)
    (h12 : s.getReg .x12 = b x >>> 57) (h18 : s.getReg .x18 = 46) :
    ∃ u, Steps k.img s 8 20 u ∧ u.pc = chainPC k + 40 ∧
      u.getReg .x12 = guardHigh x ∧ RegsPreserved [.x5,.x11,.x12] s u ∧ u.mem = s.mem := by
  have code : CodeAt k.img (specialPC k) specialCode := by
    cases k
    · exact special_at
    · exact special_verify
  have h := symRun_reloc specialRun rfl code s hp (by trivial)
  refine ⟨_,h,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,specialRun.res,E.eval]
    cases k <;> rfl
  · simp only [SymState.toState_getReg,specialRun.res,RegFile.get,E.eval,BinOp.eval,
      h5,h9,h11,h12,h18,show (7#64).toNat % 64 = 7 from rfl,guard_add,guardHigh]
    rw [BitVec.mul_comm,BitVec.add_comm]

theorem chain_steps (k : Caller) (s : MachineState) (x : Answer)
    (hp : s.pc = chainPC k) (h5 : s.getReg .x5 = c x) (h11 : s.getReg .x11 = d x)
    (h12 : s.getReg .x12 = b x >>> 57) (hm : s.getReg (modulus k) = 135) :
    ∃ u, Steps k.img s 10 16 u ∧ u.pc = chainPC k + 40 ∧
      u.getReg .x12 = chainHigh x ∧ RegsPreserved [.x5,.x11,.x12] s u ∧ u.mem = s.mem := by
  cases k with
  | signer =>
    have h := symRun_reloc signChainRun rfl signChain_at s hp (by trivial)
    refine ⟨_,h,rfl,?_,SymState.regsPreserved rfl s _,rfl⟩
    change s.getReg .x30 = _ at hm
    simp only [SymState.toState_getReg,signChainRun.res,RegFile.get,E.eval,BinOp.eval,
      h5,h11,h12,hm,show (7#64).toNat % 64 = 7 from rfl,show (1#64).toNat % 64 = 1 from rfl,
      show (63#64).toNat % 64 = 63 from rfl,parity,chainHigh]
    rw [add_right_comm];rfl
  | verifier =>
    have h := symRun_reloc verifyChainRun rfl verifyChain_at s hp (by trivial)
    refine ⟨_,h,rfl,?_,SymState.regsPreserved rfl s _,rfl⟩
    change s.getReg .x29 = _ at hm
    simp only [SymState.toState_getReg,verifyChainRun.res,RegFile.get,E.eval,BinOp.eval,
      h5,h11,h12,hm,show (7#64).toNat % 64 = 7 from rfl,show (1#64).toNat % 64 = 1 from rfl,
      show (63#64).toNat % 64 = 63 from rfl,parity,chainHigh]
    rw [add_right_comm];rfl

/-- 5 instructions, 5 ordinary cycles. -/
def signReadCode : List (BitVec 32) := [
  0xfc043503#32, 0xfc843283#32, 0xfd043583#32, 0x03955613#32, 0xf3d69ce3#32]

shrincs_block signReadRun := symRun {noAlias := true} signReadCode 0x1000#64 5

theorem signRead_at : CodeAt signImage 0x6d58#64 signReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def parityTestCode : List (BitVec 32) := [
  0xf2071ae3#32]

shrincs_block parityTestRun := symRun {noAlias := true} parityTestCode 0x1000#64 1

theorem parityTest_at : CodeAt signImage 0x6d6c#64 parityTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def verifyReadCode : List (BitVec 32) := [
  0xfc043503#32, 0xfc843283#32, 0xfd043583#32, 0x03955613#32, 0xf3c69ce3#32]

shrincs_block verifyReadRun := symRun {noAlias := true} verifyReadCode 0x1000#64 5

theorem verifyRead_at : CodeAt verifyImage 0x2f20#64 verifyReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem parityTest_verify : CodeAt verifyImage 0x2f34#64 parityTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def readPC : Caller → Word
  | .signer => 0x6d58
  | .verifier => 0x2f20

def two : Caller → Reg
  | .signer => .x29
  | .verifier => .x28

def readTemps : List Reg := [.x5,.x10,.x11,.x12]

def back (fp : Word) (n : ℕ) : Word := fp + BitVec.ofNat 64 (2^64-n)

structure Reply (s : MachineState) (fp : Word) (x : Answer) : Prop where
  frame : s.getReg .x8 = fp
  v0 : accessValid (back fp 72) 8 = true
  v1 : accessValid (back fp 64) 8 = true
  v2 : accessValid (back fp 56) 8 = true
  v3 : accessValid (back fp 48) 8 = true
  w0 : s.getMem (back fp 72) = x.extractLsb' 0 64
  w1 : s.getMem (back fp 64) = b x
  w2 : s.getMem (back fp 56) = c x
  w3 : s.getMem (back fp 48) = d x

theorem read_steps (k : Caller) (s : MachineState) (fp : Word) (x : Answer)
    (hp : s.pc = readPC k) (hr : Reply s fp x) (ht : s.getReg (two k) = 2) :
    ∃ u, Steps k.img s 5 5 u ∧
      u.pc = (if s.getReg .x13 = 2 then readPC k + 20 else chainPC k) ∧
      u.getReg .x5 = c x ∧ u.getReg .x10 = b x ∧ u.getReg .x11 = d x ∧
      u.getReg .x12 = b x >>> 57 ∧ RegsPreserved readTemps s u ∧ u.mem = s.mem := by
  cases k with
  | signer =>
    change s.getReg .x29 = 2 at ht
    have ho : signReadRun.res.obligs s := by
      simp only [Result.obligs,signReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.frame]
      exact ⟨hr.v3,hr.v2,hr.v1⟩
    have h := symRun_reloc signReadRun rfl signRead_at s hp ho
    refine ⟨_,h,?_,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
    · simp only [SymState.toState_pc,signReadRun.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ht]
      split_ifs <;> first | contradiction | rfl
    · simp only [SymState.toState_getReg,signReadRun.res,RegFile.get,E.eval,hr.frame];exact hr.w2
    · simp only [SymState.toState_getReg,signReadRun.res,RegFile.get,E.eval,hr.frame];exact hr.w1
    · simp only [SymState.toState_getReg,signReadRun.res,RegFile.get,E.eval,hr.frame];exact hr.w3
    · simp only [SymState.toState_getReg,signReadRun.res,RegFile.get,E.eval,BinOp.eval,hr.frame]
      exact congrArg (fun w : Word => w >>> 57) hr.w1
  | verifier =>
    change s.getReg .x28 = 2 at ht
    have ho : verifyReadRun.res.obligs s := by
      simp only [Result.obligs,verifyReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.frame]
      exact ⟨hr.v3,hr.v2,hr.v1⟩
    have h := symRun_reloc verifyReadRun rfl verifyRead_at s hp ho
    refine ⟨_,h,?_,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
    · simp only [SymState.toState_pc,verifyReadRun.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ht]
      split_ifs <;> first | contradiction | rfl
    · simp only [SymState.toState_getReg,verifyReadRun.res,RegFile.get,E.eval,hr.frame];exact hr.w2
    · simp only [SymState.toState_getReg,verifyReadRun.res,RegFile.get,E.eval,hr.frame];exact hr.w1
    · simp only [SymState.toState_getReg,verifyReadRun.res,RegFile.get,E.eval,hr.frame];exact hr.w3
    · simp only [SymState.toState_getReg,verifyReadRun.res,RegFile.get,E.eval,BinOp.eval,hr.frame]
      exact congrArg (fun w : Word => w >>> 57) hr.w1

theorem step_test (k : Caller) (s : MachineState) (hp : s.pc = readPC k + 20) :
    ∃ u, Steps k.img s 1 1 u ∧
      u.pc = (if s.getReg .x14 = 0 then specialPC k else chainPC k) ∧
      RegsPreserved [] s u ∧ u.mem = s.mem := by
  have code : CodeAt k.img (readPC k + 20) parityTestCode := by
    cases k
    · exact parityTest_at
    · exact parityTest_verify
  have h := symRun_reloc parityTestRun rfl code s hp (by trivial)
  refine ⟨_,h,?_,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_pc,parityTestRun.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,
    show 0#64 = (0 : Word) from rfl]
  cases k <;> split_ifs <;> first | contradiction | rfl


def pickHigh (s : MachineState) (x : Answer) :=
  if s.getReg .x13 = 2 ∧ s.getReg .x14 = 0 then guardHigh x else chainHigh x

theorem compute (k : Caller) (s : MachineState) (fp : Word) (x : Answer)
    (hp : s.pc = readPC k) (hr : Reply s fp x) (ht : s.getReg (two k) = 2)
    (hm : s.getReg (modulus k) = 135) (h9 : s.getReg .x9 = 143) (h18 : s.getReg .x18 = 46) :
    ∃ u n cy, Steps k.img s n cy u ∧ n ≤ 16 ∧ cy ≤ 26 ∧ u.pc = chainPC k + 40 ∧
      u.getReg .x10 = b x ∧ u.getReg .x12 = pickHigh s x ∧
      RegsPreserved readTemps s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,pv,v5,v10,v11,v12,rv,mv⟩ := read_steps k s fp x hp hr ht
  have vm := (rv (modulus k) (by cases k <;> decide)).trans hm
  by_cases ho : s.getReg .x13 = 2
  · rw [if_pos ho] at pv
    obtain ⟨w,hw,pw,rw',mw⟩ := step_test k v pv
    rw [rv .x14 (by decide)] at pw
    have r1 := rv.trans rw' (c := readTemps) (fun _ e => e) (by simp)
    have w5 := (rw' .x5 (by decide)).trans v5
    have w11 := (rw' .x11 (by decide)).trans v11
    have w12 := (rw' .x12 (by decide)).trans v12
    by_cases hz : s.getReg .x14 = 0
    · rw [if_pos hz] at pw
      obtain ⟨u,hu,pu,u12,ru,mu⟩ := guard_steps k w x pw w5 ((r1 _ (by decide)).trans h9)
        w11 w12 ((r1 _ (by decide)).trans h18)
      have regs := r1.trans ru (c := readTemps) (fun _ e => e) (by simp [readTemps])
      refine ⟨u,_,_,(hv.trans hw).trans hu,by decide,by decide,pu,?_,?_,regs,mu.trans (mw.trans mv)⟩
      · rw [ru .x10 (by decide),rw' .x10 (by decide),v10]
      · rw [pickHigh,if_pos ⟨ho,hz⟩,u12]
    · rw [if_neg hz] at pw
      obtain ⟨u,hu,pu,u12,ru,mu⟩ := chain_steps k w x pw w5 w11 w12
        ((rw' _ (by simp)).trans vm)
      have regs := r1.trans ru (c := readTemps) (fun _ e => e) (by simp [readTemps])
      refine ⟨u,_,_,(hv.trans hw).trans hu,by decide,by decide,pu,?_,?_,regs,mu.trans (mw.trans mv)⟩
      · rw [ru .x10 (by decide),rw' .x10 (by decide),v10]
      · rw [pickHigh,if_neg (fun e => hz e.2),u12]
  · rw [if_neg ho] at pv
    obtain ⟨u,hu,pu,u12,ru,mu⟩ := chain_steps k v x pv v5 v11 v12 vm
    refine ⟨u,_,_,hv.trans hu,by decide,by decide,pu,?_,?_,
      rv.trans ru (fun _ e => e) (by simp [readTemps]),mu.trans mv⟩
    · rw [ru .x10 (by decide),v10]
    · rw [pickHigh,if_neg (fun e => ho e.1),u12]

/-- 12 instructions, 12 ordinary cycles. -/
def signBumpCode : List (BitVec 32) := [
  0x00751513#32, 0xfb843583#32, 0x00755513#32, 0x03961293#32, 0x00a2e533#32,
  0x00b83023#32, 0x00a83423#32, 0x00765613#32, 0x00c83823#32, 0x00170713#32,
  0x01fe0e33#32, 0x08e78e63#32]

shrincs_block signBumpRun := symRun {noAlias := true} signBumpCode 0x1000#64 12

theorem signBump_at : CodeAt signImage 0x6cc8#64 signBumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def verifyBumpCode : List (BitVec 32) := [
  0x00751513#32, 0xfb843583#32, 0x00755513#32, 0x03961293#32, 0x00a2e533#32,
  0x00b7b023#32, 0x00a7b423#32, 0x00765613#32, 0x00c7b823#32, 0x00170713#32,
  0x01e383b3#32, 0x09f70e63#32]

shrincs_block verifyBumpRun := symRun {noAlias := true} verifyBumpCode 0x1000#64 12

theorem verifyBump_at : CodeAt verifyImage 0x2e90#64 verifyBumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def nodeReg : Caller → Reg
  | .signer => .x16
  | .verifier => .x15

def stopReg : Caller → Reg
  | .signer => .x15
  | .verifier => .x31

def indexReg : Caller → Reg
  | .signer => .x28
  | .verifier => .x7

def delta : Caller → Reg
  | .signer => .x31
  | .verifier => .x30

def condPC (k : Caller) (s : MachineState) :=
  if s.getReg .x14 + 1#64 = s.getReg (stopReg k) then chainPC k + 240 else chainPC k + 88

def bumpTemps (k : Caller) := indexReg k :: Reg.x14 :: readTemps

def accessible (p : Word) : Prop :=
  accessValid p 8 = true ∧ accessValid (p+8#64) 8 = true ∧ accessValid (p+16#64) 8 = true

def assembled (s : MachineState) : Node := registers (s.getReg .x11) (s.getReg .x10) (s.getReg .x12)

def mid (s : MachineState) :=
  (s.getReg .x12 <<< 57) ||| ((s.getReg .x10 <<< 7) >>> 7)

def updated (u s : MachineState) (p a : Word) : Word :=
  if a = p+16#64 then u.getReg .x12 else
  if a = p+8#64 then u.getReg .x10 else
  if a = p then u.getReg .x11 else s.getMem a

structure Bumped (k : Caller) (s u : MachineState) : Prop where
  pc : u.pc = condPC k s
  step : u.getReg .x14 = s.getReg .x14 + 1#64
  offset : u.getReg (indexReg k) = s.getReg (indexReg k) + s.getReg (delta k)
  low : u.getReg .x11 = s.getMem (back (s.getReg .x8) 72)
  middle : u.getReg .x10 = mid s
  high : u.getReg .x12 = s.getReg .x12 >>> 7
  regs : RegsPreserved (bumpTemps k) s u
  mem : ∀ a, u.getMem a = updated u s (s.getReg (nodeReg k)) a

theorem bump (k : Caller) (s : MachineState) (hp : s.pc = chainPC k + 40)
    (hv : accessValid (back (s.getReg .x8) 72) 8 = true)
    (hn : accessible (s.getReg (nodeReg k))) :
    ∃ u, Steps k.img s 12 12 u ∧ Bumped k s u := by
  cases k with
  | signer =>
    have ho : signBumpRun.res.obligs s := by
      simp only [Result.obligs,signBumpRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        show 0#64 = (0 : Word) from rfl,add_zero]
      exact ⟨hn.2.2,hn.2.1,hn.1,hv⟩
    have h := symRun_reloc signBumpRun rfl signBump_at s hp ho
    refine ⟨_,h,⟨?_,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,?_⟩⟩
    · simp only [SymState.toState_pc,signBumpRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,
        condPC,stopReg]
      simp only [eq_comm (a := s.getReg .x15)];split <;> rfl
    · intro a
      simp only [updated,SymState.toState_getMem,signBumpRun.res,memEval,Addr.eval,E.eval,
        show 0#64 = (0 : Word) from rfl,add_zero]
      rfl
  | verifier =>
    have ho : verifyBumpRun.res.obligs s := by
      simp only [Result.obligs,verifyBumpRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        show 0#64 = (0 : Word) from rfl,add_zero]
      exact ⟨hn.2.2,hn.2.1,hn.1,hv⟩
    have h := symRun_reloc verifyBumpRun rfl verifyBump_at s hp ho
    refine ⟨_,h,⟨?_,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,?_⟩⟩
    · simp only [SymState.toState_pc,verifyBumpRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,
        condPC,stopReg]
      split <;> rfl
    · intro a
      simp only [updated,SymState.toState_getMem,verifyBumpRun.res,memEval,Addr.eval,E.eval,
        show 0#64 = (0 : Word) from rfl,add_zero]
      rfl

theorem mask_low (w : Word) :
    (w <<< 7) >>> 7 = w &&& 0x01ffffffffffffff := by
  rw [BitVec.toNat_eq,bv_shl_shr_toNat _ _ (by decide),BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod w.toNat 57).symm

def walkRadix (s : MachineState) :=
  if s.getReg .x13 = 2 ∧ s.getReg .x14 = 0 then guardRadix else chainRadix

theorem pack_result (s : MachineState) (x : Answer) :
    registers (x.extractLsb' 0 64) ((pickHigh s x <<< 57) ||| ((b x <<< 7) >>> 7))
      (pickHigh s x >>> 7) = reduce (walkRadix s) x ∧ (pickHigh s x >>> 7).toNat < 2 := by
  rw [BitVec.or_comm,mask_low,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  unfold pickHigh walkRadix
  split
  · refine ⟨Limbs.guard x,?_⟩
    rw [guard_high];omega
  · refine ⟨Limbs.chain x,?_⟩
    rw [chain_high];omega

theorem back_add (fp : Word) (a n : ℕ) (h : n ≤ a) (ha : a ≤ 144) :
    back fp a + BitVec.ofNat 64 n = back fp (a-n) := by
  unfold back
  rw [add_assoc,bv_ofNat_add,show 2^64-a+n = 2^64-(a-n) by omega]

theorem reply_hash (s : MachineState) (fp : Word) (x : Answer) (hv : hashArgumentsValid s = true)
    (h8 : s.getReg .x8 = fp) (h12 : s.getReg .x12 = back fp 72) :
    Reply (writeHash s x) fp x := by
  have valid (n : ℕ) (hn : n ≤ 24) (ha : n % 8 = 0) :
      accessValid (back fp (72-n)) 8 = true := by
    rw [← back_add fp 72 n (by omega) (by decide),← h12]
    simp only [hashArgumentsValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hh := hv.1.2
    have he := hv.2
    unfold MEMORY_BYTES at he
    apply accessValid_of_nat <;>
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
        Nat.mod_eq_of_lt (show (s.getReg .x12).toNat+n < 2^64 by omega)]
    · unfold MEMORY_BYTES;omega
    · omega
  obtain ⟨h0,h1,h2,h3⟩ := writeHash_getMem_words s x
  rw [h12] at h0 h1 h2 h3
  refine ⟨(writeHash_getReg _ _ _).trans h8,valid 0 (by decide) rfl,valid 8 (by decide) rfl,
    valid 16 (by decide) rfl,valid 24 (by decide) rfl,h0,?_,?_,?_⟩
  · rw [← back_add fp 72 8 (by decide) (by decide)];exact h1
  · rw [← back_add fp 72 16 (by decide) (by decide)];exact h2
  · rw [← back_add fp 72 24 (by decide) (by decide)];exact h3

structure Constants (k : Caller) (s : MachineState) : Prop where
  test : s.getReg (two k) = 2
  base : s.getReg (modulus k) = 135
  limit : s.getReg .x9 = 143
  factor : s.getReg .x18 = 46
  ptr : accessible (s.getReg (nodeReg k))

structure After (k : Caller) (s u : MachineState) (x : Answer) : Prop where
  pc : u.pc = condPC k s
  step : u.getReg .x14 = s.getReg .x14 + 1#64
  offset : u.getReg (indexReg k) = s.getReg (indexReg k) + s.getReg (delta k)
  node : assembled u = reduce (walkRadix s) x
  high : (u.getReg .x12).toNat < 2
  regs : RegsPreserved (bumpTemps k) s u
  mem : ∀ a, u.getMem a = updated u s (s.getReg (nodeReg k)) a

theorem after_steps (k : Caller) (s : MachineState) (x : Answer) (hp : s.pc = readPC k)
    (hr : Reply s (s.getReg .x8) x) (h : Constants k s) :
    ∃ u n cy, Steps k.img s n cy u ∧ n ≤ 28 ∧ cy ≤ 38 ∧ After k s u x := by
  obtain ⟨v,n,cy,hv,hn,hc,pv,v10,v12,rv,mv⟩ :=
    compute k s _ x hp hr h.test h.base h.limit h.factor
  have v8 := rv .x8 (by decide)
  have vp := rv (nodeReg k) (by cases k <;> decide)
  obtain ⟨u,hu,cu⟩ := bump k v pv (by rw [v8];exact hr.v0) (by rw [vp];exact h.ptr)
  have mm : v.getMem = s.getMem := by unfold MachineState.getMem;rw [mv]
  refine ⟨u,_,_,hv.trans hu,by omega,by omega,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [cu.pc,condPC,condPC,rv .x14 (by decide),rv (stopReg k) (by cases k <;> decide)]
  · rw [cu.step,rv .x14 (by decide)]
  · rw [cu.offset,rv (indexReg k) (by cases k <;> decide),rv (delta k) (by cases k <;> decide)]
  · rw [assembled,cu.low,cu.middle,cu.high,mid,v8,mm,hr.w0,v10,v12]
    exact (pack_result s x).1
  · rw [cu.high,v12];exact (pack_result s x).2
  · exact rv.trans cu.regs (fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
      (fun _ e => e)
  · intro a
    rw [cu.mem,vp,updated,updated,mm]

/-- 23 instructions, 23 ordinary cycles. -/
def signSendCode : List (BitVec 32) := [
  0x01c3e2b3#32, 0x0f436983#32, 0x04028293#32, 0xf6543c23#32, 0x00859293#32,
  0x0059e2b3#32, 0xf8543023#32, 0x0385d593#32, 0x00851293#32, 0x00b2e5b3#32,
  0xf8b43423#32, 0x03855513#32, 0x00861613#32, 0x00a66533#32, 0xf8a43823#32,
  0xf8043c23#32, 0xfa043023#32, 0xfa043423#32, 0xfa043823#32, 0xf7840513#32,
  0x04000593#32, 0xfb840613#32, 0x00000293#32]

shrincs_block signSendRun := symRun {noAlias := true} signSendCode 0x1000#64 23

theorem signSend_at : CodeAt signImage 0x6cf8#64 signSendCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 23 instructions, 23 ordinary cycles. -/
def verifySendCode : List (BitVec 32) := [
  0x007362b3#32, 0xd8c8e983#32, 0x04028293#32, 0xf6543c23#32, 0x00859293#32,
  0x0059e2b3#32, 0xf8543023#32, 0x0385d593#32, 0x00851293#32, 0x00b2e5b3#32,
  0xf8b43423#32, 0x03855513#32, 0x00861613#32, 0x00a66533#32, 0xf8a43823#32,
  0xf8043c23#32, 0xfa043023#32, 0xfa043423#32, 0xfa043823#32, 0xf7840513#32,
  0x04000593#32, 0xfb840613#32, 0x00000293#32]

shrincs_block verifySendRun := symRun {noAlias := true} verifySendCode 0x1000#64 23

theorem verifySend_at : CodeAt verifyImage 0x2ec0#64 verifySendCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def globalReg : Caller → Reg
  | .signer => .x6
  | .verifier => .x17
def headerReg : Caller → Reg
  | .signer => .x7
  | .verifier => .x6
def globalBase : Caller → Word
  | .signer => 0xc1f000
  | .verifier => 0x12000
def posAddr : Caller → Word
  | .signer => 0xc1f0f0
  | .verifier => 0x11d88

def FrameOK (fp : Word) : Prop :=
  144 ≤ fp.toNat ∧ fp.toNat ≤ MEMORY_BYTES ∧ fp.toNat % 8 = 0

theorem address_valid {fp : Word} (h : FrameOK fp) (i : ℕ)
    (hi : i ≤ 144) (hl : 8 ≤ i) (ha : i % 8 = 0) : accessValid (back fp i) 8 = true := by
  unfold FrameOK MEMORY_BYTES at h
  apply accessValid_of_nat <;> simp only [back,BitVec.toNat_add,BitVec.toNat_ofNat]
  · unfold MEMORY_BYTES;omega
  · omega

def hashPC (k : Caller) := readPC k - 4
def currentPC (k : Caller) := chainPC k + 88
def sent (k : Caller) (s : MachineState) : MachineState :=
  match k with
  | .signer => signSendRun.res.st.toState s (hashPC .signer)
  | .verifier => verifySendRun.res.st.toState s (hashPC .verifier)

def sendTemps : List Reg := [.x5,.x10,.x11,.x12,.x19]

theorem prepare (k : Caller) (s : MachineState) (hp : s.pc = currentPC k)
    (hg : s.getReg (globalReg k) = globalBase k) (hf : FrameOK (s.getReg .x8)) :
    Steps k.img s 23 23 (sent k s) ∧ RegsPreserved sendTemps s (sent k s) ∧
      (sent k s).getReg .x10 = back (s.getReg .x8) 136 ∧ (sent k s).getReg .x11 = 64 ∧
      (sent k s).getReg .x12 = back (s.getReg .x8) 72 ∧ (sent k s).getReg .x5 = 0 := by
  cases k with
  | signer =>
    change s.getReg .x6 = 0xc1f000 at hg
    have ho : signSendRun.res.obligs s := by
      simp only [Result.obligs,signSendRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hg]
      exact ⟨address_valid hf 80 (by decide) (by decide) rfl,
        address_valid hf 88 (by decide) (by decide) rfl,
        address_valid hf 96 (by decide) (by decide) rfl,
        address_valid hf 104 (by decide) (by decide) rfl,
        address_valid hf 112 (by decide) (by decide) rfl,
        address_valid hf 120 (by decide) (by decide) rfl,
        address_valid hf 128 (by decide) (by decide) rfl,
        address_valid hf 136 (by decide) (by decide) rfl,by decide⟩
    have h := symRun_reloc signSendRun rfl signSend_at s hp ho
    have he : signSendRun.res.pc.eval s + (0x6cf8#64 - 0x1000#64) = hashPC .signer := by
      simp only [signSendRun.res,E.eval];decide
    rw [he] at h
    exact ⟨h.of_eq rfl rfl,SymState.regsPreserved (st := signSendRun.res.st) rfl s _,rfl,rfl,rfl,rfl⟩
  | verifier =>
    change s.getReg .x17 = 0x12000 at hg
    have ho : verifySendRun.res.obligs s := by
      simp only [Result.obligs,verifySendRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hg]
      exact ⟨address_valid hf 80 (by decide) (by decide) rfl,
        address_valid hf 88 (by decide) (by decide) rfl,
        address_valid hf 96 (by decide) (by decide) rfl,
        address_valid hf 104 (by decide) (by decide) rfl,
        address_valid hf 112 (by decide) (by decide) rfl,
        address_valid hf 120 (by decide) (by decide) rfl,
        address_valid hf 128 (by decide) (by decide) rfl,
        address_valid hf 136 (by decide) (by decide) rfl,by decide⟩
    have h := symRun_reloc verifySendRun rfl verifySend_at s hp ho
    have he : verifySendRun.res.pc.eval s + (0x2ec0#64 - 0x1000#64) = hashPC .verifier := by
      simp only [verifySendRun.res,E.eval];decide
    rw [he] at h
    exact ⟨h.of_eq rfl rfl,SymState.regsPreserved (st := verifySendRun.res.st) rfl s _,rfl,rfl,rfl,rfl⟩

def firstWord (k : Caller) (s : MachineState) :=
  (s.getReg (headerReg k) ||| s.getReg (indexReg k)) + 64#64
def secondWord (k : Caller) (s : MachineState) :=
  (extractWord32 (s.getMem (posAddr k)) 1).zeroExtend 64 ||| (s.getReg .x11 <<< 8)
def blend (x y : Word) := (y <<< 8) ||| (x >>> 56)
def queryMem (k : Caller) (s : MachineState) (a : Word) : Word :=
  let fp := s.getReg .x8
  if a = back fp 80 then 0 else if a = back fp 88 then 0 else
  if a = back fp 96 then 0 else if a = back fp 104 then 0 else
  if a = back fp 112 then blend (s.getReg .x10) (s.getReg .x12) else
  if a = back fp 120 then blend (s.getReg .x11) (s.getReg .x10) else
  if a = back fp 128 then secondWord k s else
  if a = back fp 136 then firstWord k s else s.getMem a

theorem sent_mem (k : Caller) (s : MachineState) (hg : s.getReg (globalReg k) = globalBase k)
    (a : Word) : (sent k s).getMem a = queryMem k s a := by
  cases k <;> simp only [globalReg,globalBase] at hg
  · simp only [sent,SymState.toState_getMem,signSendRun.res,memEval,Addr.eval,E.eval,hg]
    rfl
  · simp only [sent,SymState.toState_getMem,verifySendRun.res,memEval,Addr.eval,E.eval,hg]
    rfl

def siteTag (d : Site) : ℕ := 256*d.layer + 16384*d.idx + 67108864*d.op
def header (d : Site) : Word :=
  BitVec.ofNat 64 (siteTag d) ||| (BitVec.ofNat 64 d.pos.val <<< 32)
def stepWord (i : ℕ) : Word := BitVec.ofNat 64 i <<< 29

theorem concatenate (a b : Word) (m n : ℕ) (h : m+n = 64) (ha : a.toNat < 2^m) :
    (a ||| (b <<< m)).toNat = a.toNat + b.toNat % 2^n * 2^m := by
  have he : (b <<< m).toNat = (b.toNat % 2^n) <<< m := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      show (2:ℕ)^64 = 2^n * 2^m by rw [← pow_add,Nat.add_comm,h],Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or,he,nat_lor_eq_add_of_shift ha]

theorem first_spec (k : Caller) (s : MachineState) (d : Site) (i : ℕ)
    (hd : d.Valid) (hi : i < 6) (hh : s.getReg (headerReg k) = header d)
    (hs : s.getReg (indexReg k) = stepWord i) :
    (firstWord k s).toNat = 64 + siteTag d + i * 2^29 + d.pos.val % 2^32 * 2^32 := by
  have h : siteTag d < 2^29 := by unfold siteTag;unfold Site.Valid RING_M at hd;omega
  have ht : d.pos.val < 2^37 := lt_trans d.pos.isLt (by decide)
  have ha : (BitVec.ofNat 64 (siteTag d) ||| stepWord i).toNat = siteTag d + i * 2^29 := by
    rw [stepWord,concatenate _ _ 29 35 rfl (by rw [BitVec.toNat_ofNat];omega),
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show siteTag d < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  rw [firstWord,hh,hs,header,BitVec.or_assoc,BitVec.or_comm _ (stepWord i),← BitVec.or_assoc,
    BitVec.toNat_add,concatenate _ _ 32 32 rfl (by omega),ha,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d.pos.val < 2^64 by omega),show (64#64).toNat = 64 from rfl]
  unfold siteTag at *;omega

theorem second_spec (k : Caller) (s : MachineState) (d : Site)
    (hp : (s.getMem (posAddr k)).toNat = d.pos.val) :
    (secondWord k s).toNat =
      d.pos.val / 2^32 + (s.getReg .x11).toNat % 2^56 * 2^8 := by
  have ht : d.pos.val < 2^37 := lt_trans d.pos.isLt (by decide)
  have ha : ((extractWord32 (s.getMem (posAddr k)) 1).zeroExtend 64).toNat = d.pos.val / 2^32 := by
    simp only [extractWord32,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,hp];omega
  rw [secondWord,concatenate _ _ 8 56 rfl (by omega),ha]

theorem blend_spec (x y : Word) :
    (blend x y).toNat = x.toNat / 2^56 + y.toNat % 2^56 * 2^8 := by
  have h : (x >>> 56).toNat < 2^8 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have := x.isLt;omega
  rw [blend,BitVec.or_comm,concatenate _ _ 8 56 rfl h,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]


def wireWord (k : Caller) (s : MachineState) : ℕ → Word
  | 0 => firstWord k s
  | 1 => secondWord k s
  | 2 => blend (s.getReg .x11) (s.getReg .x10)
  | 3 => blend (s.getReg .x10) (s.getReg .x12)
  | _ => 0

theorem stored (k : Caller) (s : MachineState) (hg : s.getReg (globalReg k) = globalBase k)
    (j : ℕ) (hj : j < 8) :
    (sent k s).getMem (back (s.getReg .x8) 136 + BitVec.ofNat 64 (8*j)) = wireWord k s j := by
  rw [sent_mem k s hg,back_add _ _ _ (by omega) (by decide)]
  interval_cases j <;> simp [queryMem,wireWord,back]

structure InputWords (k : Caller) (s : MachineState) (d : Site) (i : ℕ) (x : Node) : Prop where
  pos : (s.getMem (posAddr k)).toNat = d.pos.val
  base : s.getReg (headerReg k) = header d
  step : s.getReg (indexReg k) = stepWord i
  high : (s.getReg .x12).toNat < 2
  node : assembled s = x

theorem packed (k : Caller) (s : MachineState) (d : Site) (i : ℕ) (x : Node)
    (hd : d.Valid) (hi : i < 6) (h : InputWords k s d i x) :
    S2795.Wire.packWords 8 (wireWord k s) = chainStep d i x := by
  have he : (S2795.Wire.packWords 8 (wireWord k s)).toNat =
      (firstWord k s).toNat + (secondWord k s).toNat * 2^64 +
      (blend (s.getReg .x11) (s.getReg .x10)).toNat * 2^128 +
      (blend (s.getReg .x10) (s.getReg .x12)).toNat * 2^192 := by
    simp only [S2795.Wire.packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num [wireWord,show (0 : Word).toNat = 0 from rfl]
  have hnode : x.toNat = (s.getReg .x11).toNat +
      ((s.getReg .x10).toNat + (s.getReg .x12).toNat * 2^64) * 2^64 := by
    rw [← h.node,assembled,registers,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have := h.high; have := (s.getReg .x10).isLt;have := (s.getReg .x11).isLt
    omega
  have hvalid : Site.Valid {d with step := i} := ⟨hd.1,hd.2.1,hd.2.2.1,hi⟩
  apply BitVec.eq_of_toNat_eq
  rw [he,first_spec k s d i hd hi h.base h.step,second_spec k s d h.pos,
    blend_spec,blend_spec,chainStep,wire_exact hvalid,blockNum,Site.addr,hnode]
  have := h.high
  simp only [siteTag,show (0 : Node).toNat = 0 from rfl]
  omega

theorem back_nat {fp : Word} (h : FrameOK fp) (i : ℕ) (hi : i ≤ 144) (hl : 0 < i) :
    (back fp i).toNat = fp.toNat - i := by
  unfold FrameOK MEMORY_BYTES at h
  simp only [back,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem query_ready (k : Caller) (s : MachineState) (d : Site) (i : ℕ) (x : Node)
    (hd : d.Valid) (hi : i < 6) (h : InputWords k s d i x) (hp : s.pc = currentPC k)
    (hg : s.getReg (globalReg k) = globalBase k) (hf : FrameOK (s.getReg .x8)) :
    hashArgumentsValid (sent k s) = true ∧ hashInput (sent k s) = asQuery (chainStep d i x) := by
  obtain ⟨_,_,a,b,c,_⟩ := prepare k s hp hg hf
  have hh := back_nat hf 136 (by decide) (by decide)
  have hh' := back_nat hf 72 (by decide) (by decide)
  have hal : (back (s.getReg .x8) 136).toNat % 8 = 0 := by unfold FrameOK at hf;omega
  have hr : (back (s.getReg .x8) 136).toNat + 64 ≤ MEMORY_BYTES := by unfold FrameOK at hf;omega
  have hv := hashArgumentsValid_of (sent k s) _ _ 1 a b c (by decide) hal hr
    (by unfold FrameOK at hf;omega) (by unfold FrameOK at hf;omega)
  refine ⟨hv,?_⟩
  unfold hashInput
  rw [b,a]
  apply congrArg (fun block : Block => asQuery block)
  apply BitVec.eq_of_toNat_eq
  have he := readBuffer_eq_packWords (sent k s) (back (s.getReg .x8) 136) 8 hal
    (by unfold MEMORY_BYTES at hr;omega)
  change (readBuffer _ _ (8*8)).toNat = _
  rw [he,BitVec.toNat_cast,← packed k s d i x hd hi h]
  rw [S2795.Wire.packWords_toNat,S2795.Wire.packWords_toNat]
  apply Finset.sum_congr rfl
  intro j hj
  rw [stored _ _ hg j (Finset.mem_range.mp hj)]

def answerState (k : Caller) (s : MachineState) (x : Answer) := writeHash (sent k s) x

theorem ecall_at (k : Caller) (s : MachineState) :
    fetch k.img (sent k s) = some (.base .ECALL) := by
  have h1 : CodeAt signImage 0x6d54#64 [0x00000073#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 : CodeAt verifyImage 0x2f1c#64 [0x00000073#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  cases k
  · exact CodeAt.fetch_at h1 0 _ rfl _ rfl
  · exact CodeAt.fetch_at h2 0 _ rfl _ rfl

theorem answer_regs {k : Caller} {s : MachineState} (x : Answer)
    (hr : RegsPreserved sendTemps s (sent k s)) :
    RegsPreserved sendTemps s (answerState k s x) := fun r h =>
  (writeHash_getReg _ _ _).trans (hr r h)

theorem rest_constants {k : Caller} {s u : MachineState} (h : Constants k s)
    (hr : RegsPreserved sendTemps s u) : Constants k u := by
  refine ⟨(hr _ (by cases k <;> decide)).trans h.test,(hr _ (by cases k <;> decide)).trans h.base,
    (hr _ (by decide)).trans h.limit,(hr _ (by decide)).trans h.factor,?_⟩
  rw [hr (nodeReg k) (by cases k <;> decide)]
  exact h.ptr

theorem iteration (k : Caller) (s : MachineState) (d : Site) (i : ℕ) (x : Node)
    (hd : d.Valid) (hi : i < 6) (h : InputWords k s d i x) (hp : s.pc = currentPC k)
    (hg : s.getReg (globalReg k) = globalBase k) (hf : FrameOK (s.getReg .x8))
    (hc : Constants k s) :
    SimRun k.img s (ask (chainStep d i x)) 52
      (fun u ans cost => After k (answerState k s ans) u ans ∧
        cost.blocks = 1 ∧ cost.calls = 1 ∧ cost.cycles ≤ 191) := by
  obtain ⟨hs,hr,_,_,r12,r5⟩ := prepare k s hp hg hf
  obtain ⟨hv,hq⟩ := query_ready k s d i x hd hi h hp hg hf
  have hh := SimRun.of_hash (ecall_at k s) r5 hv hq
  have ht := hh.then_steps_var (M := 28)
    (Q := fun u ans cost => After k (answerState k s ans) u ans ∧
      cost.blocks = 1 ∧ cost.calls = 1 ∧ cost.cycles ≤ 168) (by
      rintro _ ans _ ⟨rfl,rfl⟩ _
      have hr' := answer_regs ans hr
      have ha := reply_hash (sent k s) _ ans hv (hr .x8 (by decide)) r12
      rw [← hr' .x8 (by decide)] at ha
      have pc : (answerState k s ans).pc = readPC k := by
        unfold answerState
        rw [writeHash_pc];cases k <;> rfl
      obtain ⟨u,n,cy,hu,hn,hy,cu⟩ :=
        after_steps k _ ans pc ha (rest_constants hc hr')
      exact ⟨n,cy,u,hn,hu,cu,rfl,rfl,by change 130+cy ≤ 168;omega⟩)
  refine (SimRun.steps_then hs ht).conseq le_rfl ?_
  rintro u ans c ⟨c',⟨hu,hb,ht',hc'⟩,_,rfl⟩ _
  exact ⟨hu,by simp [ExecCost.add,hb],by simp [ExecCost.add,ht'],
    by change 23+c'.cycles ≤ 191;omega⟩

def temps (k : Caller) := Reg.x19 :: bumpTemps k

def clear (fp p a : Word) : Prop :=
  (∀ n, 48 ≤ n → n ≤ 136 → a ≠ back fp n) ∧
  a ≠ p ∧ a ≠ p+8#64 ∧ a ≠ p+16#64

def kept (k : Caller) (s u : MachineState) : Prop :=
  ∀ a, clear (s.getReg .x8) (s.getReg (nodeReg k)) a → u.getMem a = s.getMem a

theorem after_keeps {k : Caller} {s u : MachineState} {x : Answer}
    (h : After k (answerState k s x) u x) (hp : s.pc = currentPC k)
    (hg : s.getReg (globalReg k) = globalBase k) (hf : FrameOK (s.getReg .x8)) :
    RegsPreserved (temps k) s u ∧ kept k s u := by
  obtain ⟨_,hr,_,_,h12,_⟩ := prepare k s hp hg hf
  have hr' := answer_regs x hr
  refine ⟨hr'.trans h.regs (by simp [temps,bumpTemps,readTemps,sendTemps])
    (fun _ e => List.mem_cons_of_mem _ e),?_⟩
  intro a ha
  obtain ⟨hh,h0,h1,h2⟩ := ha
  rw [h.mem,updated,hr' (nodeReg k) (by cases k <;> decide),if_neg h2,if_neg h1,if_neg h0,
    answerState,writeHash_getMem_ne,sent_mem k s hg,queryMem]
  · repeat' first | rfl | rw [if_neg (hh _ (by decide) (by decide))]
  · rw [h12];exact hh 72 (by decide) (by decide)
  · rw [h12,show 8#64 = BitVec.ofNat 64 8 from rfl,back_add _ _ _ (by decide) (by decide)]
    exact hh _ (by decide) (by decide)
  · rw [h12,show 16#64 = BitVec.ofNat 64 16 from rfl,back_add _ _ _ (by decide) (by decide)]
    exact hh _ (by decide) (by decide)
  · rw [h12,show 24#64 = BitVec.ofNat 64 24 from rfl,back_add _ _ _ (by decide) (by decide)]
    exact hh _ (by decide) (by decide)

theorem kept_trans {k : Caller} {s t u : MachineState} (r : RegsPreserved (temps k) s t)
    (h : kept k s t) (h' : kept k t u) : kept k s u := by
  intro a ha
  refine (h' a ?_).trans (h a ha)
  rw [r .x8 (by cases k <;> decide),r (nodeReg k) (by cases k <;> decide)]
  exact ha

structure Active (k : Caller) (s : MachineState) (d : Site) (i last : ℕ) (x : Node)
    extends InputWords k s d i x where
  config : Constants k s
  pc : s.pc = if i = last then chainPC k + 240 else currentPC k
  ctr : (s.getReg .x14).toNat = i
  endVal : (s.getReg (stopReg k)).toNat = last
  op : (s.getReg .x13).toNat = d.op
  stride : s.getReg (delta k) = 0x20000000
  data : s.getReg (globalReg k) = globalBase k
  frameOK : FrameOK (s.getReg .x8)
  disjoint : clear (s.getReg .x8) (s.getReg (nodeReg k)) (posAddr k)

def result (d : Site) (i : ℕ) (x : Answer) :=
  reduce (if d.op = 2 ∧ i = 0 then guardRadix else chainRadix) x

theorem next_word (i : ℕ) : stepWord i + 0x20000000 = stepWord (i+1) := by
  rw [stepWord,stepWord,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.shiftLeft_eq,show (0x20000000 : Word).toNat = 536870912 from rfl]
  omega

theorem reduced {k : Caller} {s u : MachineState} {d : Site} {i last : ℕ} {x : Node}
    {ans : Answer} (h : Active k s d i last x) (hi : i < last) (hl : last ≤ 6)
    (ha : After k (answerState k s ans) u ans) :
    Active k u d (i+1) last (result d i ans) ∧ RegsPreserved (temps k) s u ∧ kept k s u := by
  have hp := h.pc
  rw [if_neg hi.ne] at hp
  obtain ⟨ru,mu⟩ := after_keeps ha hp h.data h.frameOK
  have ra := answer_regs ans (prepare k s hp h.data h.frameOK).2.1
  have i14 : (s.getReg .x14 + 1#64).toNat = i+1 := by
    rw [BitVec.toNat_add,h.ctr,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  have he : s.getReg .x14 + 1#64 = s.getReg (stopReg k) ↔ i+1 = last := by
    rw [BitVec.toNat_eq,i14,h.endVal]
  have hb : walkRadix (answerState k s ans) = if d.op = 2 ∧ i = 0 then guardRadix else chainRadix := by
    have a : s.getReg .x13 = 2 ↔ d.op = 2 := by rw [BitVec.toNat_eq,h.op];rfl
    have b : s.getReg .x14 = 0 ↔ i = 0 := by rw [BitVec.toNat_eq,h.ctr];rfl
    simp only [walkRadix,ra .x13 (by decide),ra .x14 (by decide),a,b]
  have r8 := ru .x8 (by cases k <;> decide)
  have rp := ru (nodeReg k) (by cases k <;> decide)
  refine ⟨⟨⟨(congrArg BitVec.toNat (mu _ h.disjoint)).trans h.pos,
    (ru _ (by cases k <;> decide)).trans h.base,?_,ha.high,?_⟩,
    ⟨(ru _ (by cases k <;> decide)).trans h.config.test,
      (ru _ (by cases k <;> decide)).trans h.config.base,
      (ru _ (by cases k <;> decide)).trans h.config.limit,
      (ru _ (by cases k <;> decide)).trans h.config.factor,by rw [rp];exact h.config.ptr⟩,?_,?_,?_,?_,
    (ru _ (by cases k <;> decide)).trans h.stride,
    (ru _ (by cases k <;> decide)).trans h.data,
    by rw [r8];exact h.frameOK,by rw [r8,rp];exact h.disjoint⟩,ru,mu⟩
  · rw [ha.offset,ra (indexReg k) (by cases k <;> decide),ra (delta k) (by cases k <;> decide),
      h.step,h.stride,next_word]
  · rw [ha.node,hb,result]
  · rw [ha.pc,condPC,ra .x14 (by decide),ra (stopReg k) (by cases k <;> decide)]
    simp only [he,currentPC]
  · rw [ha.step,ra .x14 (by decide),i14]
  · rw [ru (stopReg k) (by cases k <;> decide),h.endVal]
  · rw [ru .x13 (by cases k <;> decide),h.op]


def copied (k : Caller) (s : MachineState) : Prop :=
  let p := s.getReg (nodeReg k)
  s.getMem p = s.getReg .x11 ∧ s.getMem (p+8#64) = s.getReg .x10 ∧
    s.getMem (p+16#64) = s.getReg .x12

theorem after_copied {k : Caller} {s u : MachineState} {ans : Answer} (h : After k s u ans) :
    copied k u := by
  let p := s.getReg (nodeReg k)
  have a : p ≠ p+16#64 := by simp
  have b : p ≠ p+8#64 := by simp
  have c : p+8#64 ≠ p+16#64 := by rw [ne_eq,BitVec.add_right_inj];decide
  unfold copied
  rw [h.regs (nodeReg k) (by cases k <;> decide)]
  exact ⟨by rw [h.mem,updated,if_neg a,if_neg b,if_pos rfl],
    by rw [h.mem,updated,if_neg c,if_pos rfl],by rw [h.mem,updated,if_pos rfl]⟩

structure Finished (k : Caller) (s : MachineState) (d : Site) (last n : ℕ)
    (u : MachineState) (x : Node) (cost : ExecCost) : Prop where
  out : Active k u d last last x
  written : copied k u
  regs : RegsPreserved (temps k) s u
  mem : kept k s u
  calls : cost.calls = n
  blocks : cost.blocks = n
  cycles : cost.cycles ≤ 191*n

/-- Run the ring-chain loop on either linked program. Its caller chooses
the end step for signing. Verification always uses the end step six. -/
theorem walk_loop (k : Caller) (d : Site) (hd : d.Valid) (last : ℕ) (hl : last ≤ 6)
    (n i : ℕ) (s : MachineState) (x : Node) (hi : i+n = last)
    (h : Active k s d i last x) (hc : copied k s) :
    SimRun k.img s (walk ask d n i x) (52*n) (Finished k s d last n) := by
  induction n generalizing i s x with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    rw [walk]
    refine (SimRun.of_steps_val x (Steps.refl _)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨h,hc,RegsPreserved.refl _ _,fun _ _ => rfl,rfl,rfl,by decide⟩
  | succ n ih =>
    have ht : i < last := by omega
    have hp := h.pc
    rw [if_neg ht.ne] at hp
    have hs := iteration k s d i x hd (by omega) h.toInputWords hp h.data h.frameOK h.config
    rw [walk]
    refine (SimRun.bind (m₂ := 52*n)
      (P₂ := fun t _ _ => Finished k t d last n) hs ?_).conseq (by omega) ?_
    · rintro t ans _ ⟨ha,_⟩ _
      exact ih (i+1) t (result d i ans) (by omega) (reduced h ht hl ha).1 (after_copied ha)
    · rintro t y c ⟨v,ans,c₁,c₂,⟨ha,hb,hq,hy⟩,_,hd',_,rfl⟩ _
      obtain ⟨_,r,m⟩ := reduced h ht hl ha
      refine ⟨hd'.out,hd'.written,r.trans hd'.regs (fun _ e => e) (fun _ e => e),
        kept_trans r m hd'.mem,?_,?_,?_⟩
      · simp only [ExecCost.add,hq,hd'.calls];omega
      · simp only [ExecCost.add,hb,hd'.blocks];omega
      · have := hd'.cycles
        simp only [ExecCost.add];omega

end RingWalk
end ShrincsGolfCandidate.Match.Tapered.Native
