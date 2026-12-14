import ShrincsGolfCandidate.Match.Tapered.MachineDecode

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 5 instructions, 5 ordinary cycles. -/
def shiftInitCode : List (BitVec 32) := [
  0x03f37a93#32, 0x00335b13#32, 0xff8b7b13#32, 0xe9840b93#32, 0x0100006f#32]

shrincs_block shiftInitRun := symRun {noAlias := true} shiftInitCode 0x1000#64 5

theorem shiftInit_at : CodeAt verifyImage 0x1b6c#64 shiftInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def shiftLeftWordCode : List (BitVec 32) := [
  0x016b8cb3#32, 0x000cbc03#32, 0xfe0a86e3#32]

shrincs_block shiftLeftWordRun := symRun {noAlias := true} shiftLeftWordCode 0x1000#64 3

theorem shiftLeftWord_at : CodeAt verifyImage 0x1b8c#64 shiftLeftWordCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def shiftPairCode : List (BitVec 32) := [
  0x008cbc83#32, 0x006c5c33#32, 0x001c9c93#32, 0x014c9cb3#32, 0x018cec33#32,
  0xfd5ff06f#32]

shrincs_block shiftPairRun := symRun {noAlias := true} shiftPairCode 0x1000#64 6

theorem shiftPair_at : CodeAt verifyImage 0x1b98#64 shiftPairCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def shiftStoreCode : List (BitVec 32) := [
  0x018bb023#32, 0x008b8b93#32, 0x02cb8463#32]

shrincs_block shiftStoreRun := symRun {noAlias := true} shiftStoreCode 0x1000#64 3

theorem shiftStore_at : CodeAt verifyImage 0x1b80#64 shiftStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! Each nonzero shift takes a word from the following two limbs. The forward
write cursor stays strictly below both source addresses. -/
def moveRegs : List Reg := [.x21,.x22,.x23,.x24,.x25]

theorem limb_next (i : ℕ) : limbCell i + 8#64 = limbCell (i+1) := by
  rw [limbCell,limbCell,show 8#64 = BitVec.ofNat 64 8 by rfl,bv_ofNat_add,Nat.mul_succ,Nat.add_assoc]

theorem shift_result (n i b : ℕ) (ha : 64 < b) (hb : b < 128) {x : Word} (hx : x.toNat = b) :
    ((limbAt n (i+2) <<< 1) <<< ((~~~x).toNat % 64)) |||
      (limbAt n (i+1) >>> (x.toNat % 64)) = limbAt (n/2^b) i := by
  have hh : limbAt n (i+2) = hi64 (chunk n (i+1)) := by
    rw [limbAt,chunk_next];rfl
  rw [hh,limbAt,join_dynamic hx,chunk,slice_add,limbAt,chunk,Nat.div_div_eq_div_mul,← pow_add]
  change slice n _ = slice n _
  congr 1;omega

structure ShiftBase (s : MachineState) (b : ℕ) : Prop where
  bits : s.getReg .x6 = BitVec.ofNat 64 b
  neg : s.getReg .x20 = ~~~(BitVec.ofNat 64 b)
  bound : s.getReg .x12 = limbCell 31

structure ShiftAt (s : MachineState) (b i : ℕ) : Prop extends ShiftBase s b where
  pc : s.pc = if i = 31 then 0x1bb0 else 0x1b8c
  test : s.getReg .x21 ≠ 0
  step : s.getReg .x22 = 8#64
  ptr : s.getReg .x23 = limbCell i

theorem shift_begin {s : MachineState} {b : ℕ} (ha : 64 < b) (hb : b < 128)
    (hp : s.pc = 0x1b6c) (hf : s.getReg .x8 = 16320336) (h : ShiftBase s b) :
    ∃ u, Steps verifyImage s 5 5 u ∧ ShiftAt u b 0 ∧ RegsPreserved moveRegs s u ∧
      u.mem = s.mem := by
  have hv := symRun_reloc shiftInitRun rfl shiftInit_at s hp (by trivial)
  refine ⟨_,hv,⟨⟨h.bits,h.neg,h.bound⟩,rfl,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,rfl⟩
  · change s.getReg .x6 &&& 63#64 ≠ 0
    rw [ne_eq,BitVec.toNat_eq,mod64 (j:=b) (by rw [h.bits,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]),show (0 : Word).toNat = 0 by rfl];omega
  · change (s.getReg .x6 >>> 3) &&& 18446744073709551608#64 = 8#64
    rw [h.bits];interval_cases b <;> decide
  · change s.getReg .x8 + 18446744073709551256#64 = _
    rw [hf];rfl

theorem shift_load {s : MachineState} {b i : ℕ} (hi : i < 31) (h : ShiftAt s b i) :
    ∃ u, Steps verifyImage s 3 3 u ∧ u.pc = 0x1b98 ∧ u.getReg .x25 = limbCell (i+1) ∧
      u.getReg .x24 = s.getMem (limbCell (i+1)) ∧ RegsPreserved [.x24,.x25] s u ∧ u.mem = s.mem := by
  have hv := limb_valid (i:=i+1) (by omega)
  have ho : shiftLeftWordRun.res.obligs s := by
    simp only [Result.obligs,shiftLeftWordRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h.ptr,h.step,limb_next,show 0#64 = (0 : Word) by rfl,add_zero,hv]
  have hu := symRun_reloc shiftLeftWordRun rfl shiftLeftWord_at s
    (h.pc.trans (if_neg hi.ne)) ho
  refine ⟨_,hu,?_,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,shiftLeftWordRun.res,E.eval,CmpOp.eval,beq_iff_eq,
      show 0#64 = (0 : Word) by rfl,if_neg h.test]
    rfl
  · change s.getReg .x23 + s.getReg .x22 = _
    rw [h.ptr,h.step,limb_next]
  · simp only [SymState.toState_getReg,shiftLeftWordRun.res,RegFile.get,E.eval,BinOp.eval,
      h.ptr,h.step,limb_next,show 0#64 = (0 : Word) by rfl]


def pairMoves : List Reg := [.x24,.x25]
theorem shifted_pair {s : MachineState} {b i n : ℕ}
    (ha : 64 < b) (hb : b < 128) (hi : i < 31) (h : ShiftAt s b i)
    (h1 : s.getMem (limbCell (i+1)) = limbAt n (i+1))
    (h2 : s.getMem (limbCell (i+2)) = limbAt n (i+2)) :
    ∃ u, Steps verifyImage s 9 9 u ∧ u.pc = 0x1b80 ∧ u.getReg .x24 = limbAt (n/2^b) i ∧
      RegsPreserved pairMoves s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,pv,av,bv,gv,mv⟩ := shift_load hi h
  have hu := limb_valid (i:=i+2) (by omega)
  have ho : shiftPairRun.res.obligs v := by
    simp only [Result.obligs,shiftPairRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,av,limb_next,hu]
  have hx := symRun_reloc shiftPairRun rfl shiftPair_at v pv ho
  refine ⟨_,hv.trans hx,rfl,?_,gv.trans (SymState.regsPreserved (clob:=pairMoves) rfl _ _)
    (fun _ g => g) (fun _ g => g),mv⟩
  have hd : v.getMem (limbCell (i+2)) = limbAt n (i+2) := (congrFun mv _).trans h2
  have he : v.getReg .x20 = ~~~(v.getReg .x6) := by
    rw [gv _ (by decide),gv .x6 (by decide),h.bits,h.neg]
  have ht : (v.getReg .x6).toNat = b := by
    rw [gv _ (by decide),h.bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp only [SymState.toState_getReg,shiftPairRun.res,RegFile.get,E.eval,BinOp.eval,av,
    limb_next,hd,bv,h1,he]
  exact shift_result n i b ha hb ht

theorem shift_one {s : MachineState} {b i n : ℕ}
    (ha : 64 < b) (hb : b < 128) (hi : i < 31) (h : ShiftAt s b i)
    (h1 : s.getMem (limbCell (i+1)) = limbAt n (i+1))
    (h2 : s.getMem (limbCell (i+2)) = limbAt n (i+2)) :
    ∃ u, Steps verifyImage s 12 12 u ∧ ShiftAt u b (i+1) ∧ RegsPreserved moveRegs s u ∧
      ∀ a, u.getMem a = if a = limbCell i then limbAt (n/2^b) i else s.getMem a := by
  obtain ⟨v,hv,pv,xv,gv,mv⟩ := shifted_pair ha hb hi h h1 h2
  have hp := (gv .x23 (by decide)).trans h.ptr
  have hd := (gv .x12 (by decide)).trans h.bound
  have hu := limb_valid (i:=i) (by omega)
  have ho : shiftStoreRun.res.obligs v := by
    simp only [Result.obligs,shiftStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hp,
      show 0#64 = (0 : Word) from rfl,add_zero,hu]
  have hx := symRun_reloc shiftStoreRun rfl shiftStore_at v pv ho
  refine ⟨_,hv.trans hx,⟨⟨(gv _ (by decide)).trans h.bits,(gv _ (by decide)).trans h.neg,
    hd⟩,?_,?_,(gv _ (by decide)).trans h.step,?_⟩,gv.trans
      (SymState.regsPreserved (clob:=moveRegs) rfl _ _) (by simp [pairMoves,moveRegs])
      (fun _ g => g),?_⟩
  · have he : limbCell (i+1) = limbCell 31 ↔ i+1=31 := by
      rw [BitVec.toNat_eq,limb_nat (by omega),limb_nat (by decide)];omega
    simp only [SymState.toState_pc,shiftStoreRun.res,E.eval,BinOp.eval,CmpOp.eval,hp,hd,
      limb_next,beq_iff_eq,he]
    split <;> rfl
  · change v.getReg .x21 ≠ 0
    rw [gv _ (by decide)];exact h.test
  · change v.getReg .x23 + 8#64 = _
    rw [hp,limb_next]
  · intro a
    simp only [SymState.toState_getMem,shiftStoreRun.res,memEval,Addr.eval,E.eval,hp,xv,
      show 0#64 = (0 : Word) from rfl,add_zero,show v.getMem a = s.getMem a from congrFun mv _]


theorem shift_loop {s : MachineState} {b n : ℕ}
    (ha : 64 < b) (hb : b < 128) (h : ShiftAt s b 0) (hx : vectorAt s n 33)
    (i : ℕ) (hi : i ≤ 31) :
    ∃ u, Steps verifyImage s (12*i) (12*i) u ∧ ShiftAt u b i ∧ RegsPreserved moveRegs s u ∧
      vectorAt u (n/2^b) i ∧ beyond s u i := by
  induction i with
  | zero =>
    exact ⟨s,.refl _,h,fun _ _ => rfl,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,gv,xv,mv⟩ := ih (by omega)
    have hread (j : ℕ) (hj : i < j) (hk : j < 33) : v.getMem (limbCell j) = limbAt n j := by
      rw [mv _ (Or.inr (by rw [limb_nat (by omega)];omega)),hx _ hk]
    obtain ⟨u,hu,cu,gu,mu⟩ := shift_one ha hb hi cv (hread (i+1) (by omega) (by omega))
      (hread (i+2) (by omega) (by omega))
    refine ⟨u,(hv.trans hu).of_eq (by omega) (by omega),cu,gv.trans gu
      (fun _ g => g) (fun _ g => g),?_,?_⟩
    · intro j hj
      rw [mu]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · rw [if_neg (limb_ne (by omega) (by omega) (by omega)),xv _ lt]
      · rw [if_pos rfl]
    · intro a he
      unfold outBuffer at he
      rw [mu,if_neg,mv _ (by unfold outBuffer;omega)]
      intro e
      rw [e,limb_nat (by omega)] at he
      omega

theorem shift_all {s : MachineState} {b n : ℕ} (ha : 64 < b) (hb : b < 128)
    (hp : s.pc = 0x1b6c) (hf : s.getReg .x8 = 16320336) (h : ShiftBase s b)
    (hx : vectorAt s n 33) :
    ∃ u, Steps verifyImage s 377 377 u ∧ u.pc = 0x1bb0 ∧
      RegsPreserved moveRegs s u ∧ vectorAt u (n/2^b) 31 ∧ beyond s u 31 := by
  obtain ⟨v,hv,cv,gv,mv⟩ := shift_begin ha hb hp hf h
  have xv : vectorAt v n 33 := fun i hi => (congrFun mv _).trans (hx i hi)
  obtain ⟨u,hu,cu,gu,xu,mu⟩ := shift_loop ha hb cv xv 31 le_rfl
  exact ⟨_,hv.trans hu,cu.pc.trans (if_pos rfl),gv.trans gu (fun _ g => g) (fun _ g => g),
    xu,fun a he => (mu a he).trans (congrFun mv _)⟩

theorem vector_short {s : MachineState} {n k : ℕ} (h : vectorAt s n k) {l : ℕ}
    (hl : l ≤ k) : vectorAt s n l := fun i hi => h i (by omega)

theorem zero_limb {n i k : ℕ} (hn : n < 2^(64*k)) (hi : k ≤ i) : limbAt n i = 0 := by
  have h : n < 2^(64*i) := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))
  rw [limbAt,chunk,Nat.div_eq_of_lt h];rfl

theorem vector_pad {s u : MachineState} {m n : ℕ} (hx : vectorAt s m 33)
    (hy : vectorAt u n 31) (hm : beyond s u 31)
    (hl : m < 2^(64*31)) (hr : n < 2^(64*31)) : vectorAt u n 33 := by
  intro i hi
  by_cases h : i < 31
  · exact hy i h
  rw [hm _ (Or.inr (by rw [limb_nat (by omega)];omega)),hx _ hi,
    zero_limb hl (by omega),zero_limb hr (by omega)]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 230000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 6 instructions, 6 ordinary cycles. -/
def wideIndexCode : List (BitVec 32) := [
  0x0026b313#32, 0xfff30313#32, 0x03137393#32, 0x007683b3#32, 0x00239e13#32,
  0x01c80e33#32]

shrincs_block wideIndexRun := symRun {noAlias := true} wideIndexCode 0x1000#64 6

theorem wideIndex_at : CodeAt verifyImage 0x1b24#64 wideIndexCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def wideTestCode : List (BitVec 32) := [
  0x00671eb3#32, 0xfc030f13#32, 0xfff34a13#32, 0x000f4663#32]

shrincs_block wideTestRun := symRun {noAlias := true} wideTestCode 0x1000#64 4

theorem wideTest_at : CodeAt verifyImage 0x1b40#64 wideTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def wideYesCode : List (BitVec 32) := [
  0x000e8f93#32, 0x00c0006f#32]

shrincs_block wideYesRun := symRun {noAlias := true} wideYesCode 0x1000#64 2

theorem wideYes_at : CodeAt verifyImage 0x1b50#64 wideYesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def wideNoCode : List (BitVec 32) := [
  0x0148dfb3#32, 0x01feefb3#32]

shrincs_block wideNoRun := symRun {noAlias := true} wideNoCode 0x1000#64 2

theorem wideNo_at : CodeAt verifyImage 0x1b58#64 wideNoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def wideLoadCode : List (BitVec 32) := [
  0xe9843903#32, 0xea043983#32, 0x04030463#32]

shrincs_block wideLoadRun := symRun {noAlias := true} wideLoadCode 0x1000#64 3

theorem wideLoad_at : CodeAt verifyImage 0x1b60#64 wideLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def wideZeroCode : List (BitVec 32) := [
  0x00000a93#32]

shrincs_block wideZeroRun := symRun {noAlias := true} wideZeroCode 0x1000#64 1

theorem wideZero_at : CodeAt verifyImage 0x1bb0#64 wideZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def wideSplitCode : List (BitVec 32) := [
  0x43ff5e13#32, 0x01de7e33#32, 0xffffcf13#32, 0xfffe4e13#32, 0x01c97eb3#32,
  0x01e9fe33#32, 0x00078f13#32]

shrincs_block wideSplitRun := symRun {noAlias := true} wideSplitCode 0x1000#64 7

theorem wideSplit_at : CodeAt verifyImage 0x1bb8#64 wideSplitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 20 instructions, 20 ordinary cycles. -/
def wideStoreCode : List (BitVec 32) := [
  0x00133f13#32, 0x00339f93#32, 0x00539393#32, 0x41f383b3#32, 0x007483b3#32,
  0x41e00fb3#32, 0x015fffb3#32, 0x01dfeeb3#32, 0x006a9fb3#32, 0xffff0f13#32,
  0x01ff7fb3#32, 0x01cfee33#32, 0x4060033b#32, 0x006ad333#32, 0x006f7333#32,
  0x01d3b023#32, 0x01c3b423#32, 0x00168693#32, 0x0063b823#32, 0xec5692e3#32]

shrincs_block wideStoreRun := symRun {noAlias := true} wideStoreCode 0x1000#64 20

theorem wideStore_at : CodeAt verifyImage 0x1c14#64 wideStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def wideInitCode : List (BitVec 32) := [
  0x00000693#32, 0xfff00713#32, 0x02075513#32, 0xf8840793#32, 0xe9040593#32,
  0x00f91837#32, 0xa6080813#32, 0x00175893#32, 0x00800293#32]

shrincs_block wideInitRun := symRun {noAlias := true} wideInitCode 0x1000#64 9

theorem wideInit_at : CodeAt verifyImage 0x1b00#64 wideInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def wideId (j : ℕ) := if j < 2 then j else j+49
def wideAddr (j : ℕ) := FtsVerify.digit (wideId j)
def tableLoc (j : ℕ) := BitVec.ofNat 64 (16321120 + 4*wideId j)
def rowBits : ℕ → Word
  | 0 | 1 => 0x8f007900870078
  | 2 => 0x3390000000870079
  | 3 | 4 => 0x9e0068009c0068
  | 5 | 6 => 0x9e006800b60068
  | _ => 0x870079072f0050
def UnpackTables (s : MachineState) :=
  ∀ a : Word, 16320816 ≤ a.toNat → s.getMem a = Caller.verifier.loaded.getMem a

theorem read_wide {s : MachineState} (h : UnpackTables s) (j : ℕ) (hj : j < 8) :
    s.getMem (alignToDword (tableLoc j)) = rowBits j := by
  rw [h _ (by interval_cases j <;> decide)]
  apply image_word .verifier (38+wideId j/2) _ _ (by interval_cases j <;> decide)
    (by change _ ≤ verifyData.length;rw [verifyData_length];interval_cases j <;> decide)
  interval_cases j <;> decide +kernel

theorem wide_entries {s : MachineState} (h : UnpackTables s) (j : ℕ) (hj : j < 8) :
    (s.getHalfword (tableLoc j)).zeroExtend 64 = BitVec.ofNat 64 (wideBits j) ∧
    (s.getHalfword (tableLoc j+2#64)).zeroExtend 64 = BitVec.ofNat 64 (wideFactor j) := by
  have he : alignToDword (tableLoc j+2#64) = alignToDword (tableLoc j) := by
    interval_cases j <;> decide
  unfold MachineState.getHalfword
  rw [he,read_wide h j hj]
  interval_cases j <;> decide

theorem wide_small {j : ℕ} (hj : j < 8) :
    (wideBits j = 0 ∨ 64 < wideBits j ∧ wideBits j < 128) ∧
      0 < wideFactor j ∧ wideFactor j ≤ 2^32 := by
  interval_cases j <;> decide

def wideTemps : List Reg := [.x6,.x7,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x28,.x29,.x30,.x31]

structure WFixed (s : MachineState) : Prop where
  sp : s.getReg .x2 = 16319968
  fp : s.getReg .x8 = 16320336
  first : s.getReg .x9 = 65552#64
  mask : s.getReg .x10 = 0xffffffff
  bottom : s.getReg .x11 = 16319968
  limit : s.getReg .x12 = limbCell 31
  ones : s.getReg .x14 = 0xffffffffffffffff
  top : s.getReg .x15 = divPtr 31
  tab : s.getReg .x16 = 16321120
  sign : s.getReg .x17 = 0x7fffffffffffffff
  stop : s.getReg .x5 = 8

structure WSource (s : MachineState) (j : ℕ) : Prop extends WFixed s where
  idx : s.getReg .x13 = BitVec.ofNat 64 j

theorem WSource.keep {s u : MachineState} {j : ℕ} (h : WSource s j)
    (g : RegsPreserved wideTemps s u) : WSource u j :=
  ⟨⟨(g _ (by decide)).trans h.sp,(g _ (by decide)).trans h.fp,
    (g _ (by decide)).trans h.first,(g _ (by decide)).trans h.mask,
    (g _ (by decide)).trans h.bottom,(g _ (by decide)).trans h.limit,
    (g _ (by decide)).trans h.ones,(g _ (by decide)).trans h.top,
    (g _ (by decide)).trans h.tab,(g _ (by decide)).trans h.sign,
    (g _ (by decide)).trans h.stop⟩,(g _ (by decide)).trans h.idx⟩

theorem wideHalf_at : CodeAt verifyImage 0x1b3c#64 [0x000e5303#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem factorHalf_at : CodeAt verifyImage 0x1bb4#64 [0x002e5a03#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


theorem wide_address {s : MachineState} {j : ℕ} (hj : j < 8) (hp : s.pc = 0x1b24)
    (h : WSource s j) :
    ∃ v, Steps verifyImage s 6 6 v ∧ v.pc = 0x1b3c ∧
      v.getReg .x7 = BitVec.ofNat 64 (wideId j) ∧ v.getReg .x28 = tableLoc j ∧
      RegsPreserved wideTemps s v ∧ v.mem = s.mem := by
  have hu := symRun_reloc wideIndexRun rfl wideIndex_at s hp (by trivial)
  refine ⟨_,hu,rfl,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  all_goals
    simp only [SymState.toState_getReg,wideIndexRun.res,RegFile.get,E.eval,BinOp.eval,h.idx,h.tab]
    interval_cases j <;> decide

theorem fetch_bits {t : MachineState} {j : ℕ} (hj : j < 8) (hp : t.pc = 0x1b3c)
    (he : t.getReg .x28 = tableLoc j) (ht : UnpackTables t) :
    ∃ v, Steps verifyImage t 1 1 v ∧ v.pc = 0x1b40 ∧ v.getReg .x6 = BitVec.ofNat 64 (wideBits j) ∧
      RegsPreserved [.x6] t v ∧ v.mem = t.mem := by
  have hf : fetch verifyImage t = some (.base (.LHU .x6 .x28 0)) := by
    rw [CodeAt.fetch_at wideHalf_at 0 0x000e5303#32 rfl t (by rw [hp];rfl)];rfl
  have hv := load_half hf (by rw [he];interval_cases j <;> decide)
  refine ⟨_,hv,?_,?_,?_,rfl⟩
  · change t.pc+4#64 = _;rw [hp];rfl
  · rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),he]
    exact (wide_entries ht j hj).1
  · intro r hr
    have hn : r ≠ .x6 := by simpa using hr
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hn.symm]

theorem wide_lookup {s : MachineState} {j : ℕ} (hj : j < 8) (hp : s.pc = 0x1b24)
    (h : WSource s j) (ht : UnpackTables s) :
    ∃ v, Steps verifyImage s 7 7 v ∧ v.pc = 0x1b40 ∧ v.getReg .x6 = BitVec.ofNat 64 (wideBits j) ∧
      v.getReg .x7 = BitVec.ofNat 64 (wideId j) ∧ v.getReg .x28 = tableLoc j ∧
      RegsPreserved wideTemps s v ∧ v.mem = s.mem := by
  obtain ⟨t,hu,pt,h7,h28,gu,mu⟩ := wide_address hj hp h
  have ts : UnpackTables t := fun a ha => (congrFun mu a).trans (ht _ ha)
  obtain ⟨v,hv,pv,h6,gv,mv⟩ := fetch_bits hj pt h28 ts
  exact ⟨_,hu.trans hv,pv,h6,(gv _ (by decide)).trans h7,(gv _ (by decide)).trans h28,
    gu.trans gv (fun _ g => g) (by simp [wideTemps]),mv.trans mu⟩

def wideWord (j : ℕ) := BitVec.ofNat 64 (wideBits j)
def highMask (j : ℕ) := ~~~(BitVec.ofNat 64 (2^(wideBits j-64)-1))
def wideDiff (j : ℕ) := wideWord j + 18446744073709551552#64
def maskRegs : List Reg := [.x20,.x29,.x30,.x31]

structure WTest (s : MachineState) (j : ℕ) : Prop where
  pc : s.pc = if wideBits j = 0 then 0x1b58 else 0x1b50
  neg : s.getReg .x20 = ~~~(wideWord j)
  word : s.getReg .x29 = highMask j
  diff : s.getReg .x30 = wideDiff j

theorem wide_test {s : MachineState} {j : ℕ} (hj : j < 8) (hp : s.pc = 0x1b40)
    (ho : s.getReg .x14 = 0xffffffffffffffff) (hx : s.getReg .x6 = wideWord j) :
    ∃ u, Steps verifyImage s 4 4 u ∧ WTest u j ∧ RegsPreserved maskRegs s u ∧ u.mem = s.mem := by
  have ht := symRun_reloc wideTestRun rfl wideTest_at s hp (by trivial)
  refine ⟨_,ht,⟨?_,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,wideTestRun.res,E.eval,BinOp.eval,CmpOp.eval,hx]
    interval_cases j <;> decide
  all_goals
    simp only [SymState.toState_getReg,wideTestRun.res,RegFile.get,E.eval,BinOp.eval,hx]
  · rw [show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,BitVec.xor_allOnes]
  · simp only [ho];interval_cases j <;> decide
  · rfl

theorem wide_test_second {s : MachineState} {j : ℕ} (h : WTest s j)
    (hs : s.getReg .x17 = 0x7fffffffffffffff) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = 0x1b60 ∧ u.getReg .x31 = highMask j ∧
      RegsPreserved [.x31] s u ∧ u.mem = s.mem := by
  by_cases hz : wideBits j = 0
  · have hu := symRun_reloc wideNoRun rfl wideNo_at s (h.pc.trans (if_pos hz)) (by trivial)
    refine ⟨_,hu,rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
    simp only [SymState.toState_getReg,wideNoRun.res,RegFile.get,E.eval,BinOp.eval,h.word,h.neg,
      hs,highMask,wideWord,hz]
    decide
  · have hu := symRun_reloc wideYesRun rfl wideYes_at s (h.pc.trans (if_neg hz)) (by trivial)
    exact ⟨_,hu,rfl,h.word,SymState.regsPreserved rfl _ _,rfl⟩

def shiftPC (j : ℕ) : Word := if wideBits j = 0 then 0x1bb0 else 0x1b6c

theorem prefetch_low {s : MachineState} {j n : ℕ} (hp : s.pc = 0x1b60)
    (hf : s.getReg .x8 = 16320336) (hx : s.getReg .x6 = wideWord j) (hj : j < 8)
    (hv : vectorAt s n 33) :
    ∃ u, Steps verifyImage s 3 3 u ∧ u.pc = shiftPC j ∧
      u.getReg .x18 = lo64 n ∧ u.getReg .x19 = hi64 n ∧
      RegsPreserved [.x18,.x19] s u ∧ u.mem = s.mem := by
  have ho : wideLoadRun.res.obligs s := by
    simp only [Result.obligs,wideLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    decide
  have hu := symRun_reloc wideLoadRun rfl wideLoad_at s hp ho
  refine ⟨_,hu,?_,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,wideLoadRun.res,E.eval,CmpOp.eval,hx]
    interval_cases j <;> decide
  · change s.getMem (s.getReg .x8 + 18446744073709551256#64) = _
    rw [hf]
    have hh := hv 0 (by decide)
    simp only [limbAt,chunk,Nat.mul_zero,pow_zero,Nat.div_one] at hh
    exact hh
  · change s.getMem (s.getReg .x8 + 18446744073709551264#64) = _
    rw [hf]
    exact hv 1 (by decide)


structure WMasks (s : MachineState) (j n : ℕ) : Prop extends WSource s j where
  bits : s.getReg .x6 = wideWord j
  slot : s.getReg .x7 = BitVec.ofNat 64 (wideId j)
  neg : s.getReg .x20 = ~~~(wideWord j)
  entry : s.getReg .x28 = tableLoc j
  left : s.getReg .x29 = highMask j
  diff : s.getReg .x30 = wideDiff j
  right : s.getReg .x31 = highMask j
  lo : s.getReg .x18 = lo64 n
  hi : s.getReg .x19 = hi64 n

theorem wide_prefetch {s : MachineState} {n j : ℕ} (hj : j < 8) (hp : s.pc = 0x1b24)
    (h : WSource s j) (ht : UnpackTables s) (hx : vectorAt s n 33) :
    ∃ u, Steps verifyImage s 16 16 u ∧ u.pc = shiftPC j ∧ WMasks u j n ∧ u.mem = s.mem := by
  obtain ⟨v,hv,pv,bv,iv,tv,gv,mv⟩ := wide_lookup hj hp h ht
  have cv := h.keep gv
  obtain ⟨t,hu,ct,gt,mt⟩ := wide_test hj pv cv.ones bv
  obtain ⟨w,hw,pw,rw1,gw,mw⟩ := wide_test_second ct ((gt _ (by decide)).trans cv.sign)
  have gl : RegsPreserved maskRegs v w :=
    gt.trans gw (fun _ g => g) (by simp [maskRegs])
  have mm := (mw.trans mt).trans mv
  have hwx : vectorAt w n 33 := fun i hi => (congrFun mm _).trans (hx i hi)
  obtain ⟨u,hs,pu,lu,ru,gu,mu⟩ := prefetch_low pw ((gl _ (by decide)).trans cv.fp)
    ((gl _ (by decide)).trans bv) hj hwx
  have g : RegsPreserved [.x18,.x19,.x20,.x29,.x30,.x31] v u :=
    gl.trans gu (by simp [maskRegs]) (by simp)
  have gt1 : RegsPreserved [.x18,.x19,.x31] t u := gw.trans gu (by simp) (by simp)
  refine ⟨_,((hv.trans hu).trans hw).trans hs,pu,⟨cv.keep (g.mono (by simp [wideTemps])),
    (g _ (by decide)).trans bv,(g _ (by decide)).trans iv,(gt1 _ (by decide)).trans ct.neg,
    (g _ (by decide)).trans tv,(gt1 _ (by decide)).trans ct.word,(gt1 _ (by decide)).trans ct.diff,
    (gu _ (by decide)).trans rw1,lu,ru⟩,mu.trans mm⟩

theorem WMasks.keep {s u : MachineState} {j n : ℕ} (h : WMasks s j n)
    (g : RegsPreserved moveRegs s u) : WMasks u j n :=
  ⟨h.toWSource.keep (g.mono (by simp [moveRegs,wideTemps])),(g _ (by decide)).trans h.bits,
    (g _ (by decide)).trans h.slot,(g _ (by decide)).trans h.neg,(g _ (by decide)).trans h.entry,
    (g _ (by decide)).trans h.left,(g _ (by decide)).trans h.diff,(g _ (by decide)).trans h.right,
    (g _ (by decide)).trans h.lo,(g _ (by decide)).trans h.hi⟩

theorem wide_shift {s : MachineState} {j n : ℕ} (hj : j < 8) (hp : s.pc = shiftPC j)
    (h : WMasks s j n) (hx : vectorAt s n 33) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 377 ∧ u.pc = 0x1bb0 ∧ WMasks u j n ∧
      vectorAt u (n/2^wideBits j) 31 ∧ beyond s u 31 := by
  rcases (wide_small hj).1 with hz|⟨ha,hb⟩
  · refine ⟨s,0,.refl _,by decide,hp.trans (if_pos hz),h,?_,fun _ _ => rfl⟩
    rw [hz,pow_zero,Nat.div_one];exact vector_short hx (by decide)
  · obtain ⟨u,hu,pu,gu,xu,mu⟩ := shift_all ha hb (hp.trans (if_neg (by omega)))
      h.fp ⟨h.bits,h.neg,h.limit⟩ hx
    exact ⟨_,377,hu,le_rfl,pu,h.keep gu,xu,mu⟩

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

def factorWord (j : ℕ) := BitVec.ofNat 64 (wideFactor j)

theorem factor_word {j : ℕ} (hj : j < 8) :
    (factorWord j).toNat = wideFactor j ∧ 0 < (factorWord j).toNat ∧
      (factorWord j).toNat ≤ 2^32 := by
  interval_cases j <;> decide

theorem read_factor {s : MachineState} {j : ℕ} (hj : j < 8) (hp : s.pc = 0x1bb4)
    (he : s.getReg .x28 = tableLoc j) (ht : UnpackTables s) :
    ∃ u, Steps verifyImage s 1 1 u ∧ u.pc = 0x1bb8 ∧ u.getReg .x20 = factorWord j ∧
      RegsPreserved [.x20] s u ∧ u.mem = s.mem := by
  have hv : accessValid (s.getReg .x28 + 2#64) 2 = true := by
    rw [he];interval_cases j <;> decide
  have hf : fetch verifyImage s = some (.base (.LHU .x20 .x28 2)) := by
    rw [CodeAt.fetch_at factorHalf_at 0 0x002e5a03#32 rfl s (by rw [hp];rfl)];rfl
  let v := (s.setReg .x20 ((s.getHalfword (s.getReg .x28 + 2#64)).zeroExtend 64)).setPC (s.pc + 4#64)
  have hs : ordinaryStep s (.base (.LHU .x20 .x28 2)) = some v := by
    simp [v,ordinaryStep,memoryArgumentsValid,memAccess,show signExtend12 2#12 = 2#64 from rfl,
      hv,execInstrBr]
  refine ⟨v,Steps.step hf hs (.refl _),?_,?_,?_,rfl⟩
  · change s.pc+4#64 = _;rw [hp];rfl
  · unfold v
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),he]
    exact (wide_entries ht j hj).2
  · intro r hr
    have hn : r ≠ .x20 := by simpa using hr
    unfold v
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hn.symm]

theorem wide_factor {s : MachineState} {j : ℕ} (hj : j < 8) (hp : s.pc = 0x1bb0)
    (he : s.getReg .x28 = tableLoc j) (ht : UnpackTables s) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = 0x1bb8 ∧ u.getReg .x20 = factorWord j ∧
      u.getReg .x21 = 0 ∧ RegsPreserved [.x20,.x21] s u ∧ u.mem = s.mem := by
  let v := wideZeroRun.res.st.toState s 0x1bb4
  have hv : Steps verifyImage s 1 1 v := symRun_reloc wideZeroRun rfl wideZero_at s hp (by trivial)
  have gv : RegsPreserved [.x20,.x21] s v := SymState.regsPreserved rfl _ _
  obtain ⟨u,hu,pu,fu,gu,mu⟩ := read_factor (s:=v) hj rfl he (fun a ha => ht _ ha)
  exact ⟨_,hv.trans hu,pu,fu,(gu _ (by decide)).trans (by rfl),
    gv.trans gu (fun _ g => g) (by simp),mu⟩

def lowerMask (j : ℕ) :=
  ~~~((wideDiff j).sshiftRight 63 &&& highMask j)

theorem lower_mask {j : ℕ} (hj : j < 8) :
    lowerMask j = BitVec.ofNat 64 (2^(min 64 (wideBits j))-1) := by
  interval_cases j <;> decide

theorem mask_mod (x : Word) (b : ℕ) (hb : b ≤ 64) :
    (x &&& BitVec.ofNat 64 (2^b-1)).toNat = x.toNat % 2^b := by
  have hh : 2^b ≤ (2:ℕ)^64 := Nat.pow_le_pow_right (by decide) hb
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem wide_mask {j : ℕ} (hj : j < 8) (n : ℕ) :
    lo64 n &&& lowerMask j = lo64 (n % 2^wideBits j) ∧
    hi64 n &&& ~~~(highMask j) = hi64 (n % 2^wideBits j) := by
  constructor
  · rw [lower_mask hj,BitVec.toNat_eq,mask_mod _ _ (min_le_left ..),lo_nat,lo_nat]
    rcases (wide_small hj).1 with hz|⟨ha,_⟩
    · rw [hz,Nat.min_eq_right (by decide),pow_zero,Nat.mod_one,Nat.mod_one];rfl
    · rw [Nat.min_eq_left ha.le,Nat.mod_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ ha.le)]
  · have hb : wideBits j - 64 ≤ 64 := by have := (wide_small hj).1;omega
    rw [highMask,BitVec.not_not,BitVec.toNat_eq,mask_mod _ _ hb,hi_nat,hi_nat,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hb)]
    rcases (wide_small hj).1 with hz|⟨ha,_⟩
    · simp [hz,Nat.mod_one]
    · have hh : (2:ℕ)^wideBits j = 2^64 * 2^(wideBits j-64) := by
        rw [← pow_add,Nat.add_sub_of_le ha.le]
      rw [hh,Nat.mod_mul_right_div_self]
      exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
        (Nat.pow_le_pow_right (by decide) hb))).symm


structure PartsAt (s : MachineState) (j n : ℕ) : Prop extends WSource s j where
  bits : s.getReg .x6 = wideWord j
  slot : s.getReg .x7 = BitVec.ofNat 64 (wideId j)
  low : s.getReg .x29 = lo64 (n % 2^wideBits j)
  high : s.getReg .x28 = hi64 (n % 2^wideBits j)

structure LongStart (s : MachineState) (j n : ℕ) : Prop extends PartsAt s j n where
  pc : s.pc = 0x1bd4
  scale : s.getReg .x20 = factorWord j
  zero : s.getReg .x21 = 0
  ptr : s.getReg .x30 = divPtr 31

theorem wide_split {s v : MachineState} {j n : ℕ} (hj : j < 8) (h : WMasks s j n)
    (hp : v.pc = 0x1bb8) (hf : v.getReg .x20 = factorWord j) (hz : v.getReg .x21 = 0)
    (g : RegsPreserved [.x20,.x21] s v) :
    ∃ u, Steps verifyImage v 7 7 u ∧ LongStart u j n ∧ u.mem = v.mem := by
  have hu := symRun_reloc wideSplitRun rfl wideSplit_at v hp (by trivial)
  have gu : RegsPreserved wideTemps v (wideSplitRun.res.st.toState v 0x1bd4) :=
    SymState.regsPreserved rfl _ _
  have hv : WSource v j := h.toWSource.keep (g.mono (by simp [wideTemps]))
  obtain ⟨ha,hb⟩ := wide_mask hj n
  refine ⟨_,hu,⟨⟨hv.keep gu,(g _ (by decide)).trans h.bits,(g _ (by decide)).trans h.slot,
    ?_,?_⟩,rfl,hf,hz,hv.top⟩,rfl⟩
  · simp only [SymState.toState_getReg,wideSplitRun.res,RegFile.get,E.eval,BinOp.eval,
      g .x18 (by decide),g .x30 (by decide),g .x29 (by decide),h.lo,h.diff,h.left,
      show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,BitVec.xor_allOnes]
    exact ha
  · simp only [SymState.toState_getReg,wideSplitRun.res,RegFile.get,E.eval,BinOp.eval,
      g .x19 (by decide),g .x31 (by decide),h.hi,h.right,
      show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,BitVec.xor_allOnes]
    exact hb

theorem before_long {s : MachineState} {j n : ℕ} (hj : j < 8) (hp : s.pc = 0x1b24)
    (h : WSource s j) (ht : UnpackTables s) (hx : vectorAt s n 33) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 402 ∧ LongStart u j n ∧
      vectorAt u (n/2^wideBits j) 31 ∧ beyond s u 31 := by
  obtain ⟨v,hv,pv,cv,mv⟩ := wide_prefetch hj hp h ht hx
  have xv : vectorAt v n 33 := fun i hi => (congrFun mv _).trans (hx i hi)
  obtain ⟨t,k,hk,ek,pt,ct,xt,mt⟩ := wide_shift hj pv cv xv
  have tt : UnpackTables t := by
    intro a ha
    rw [mt _ (Or.inr (by omega)),show v.getMem a = s.getMem a from congrFun mv a,ht _ ha]
  obtain ⟨w,hw,pw,fw,zw,gw,mw⟩ := wide_factor hj pt ct.entry tt
  obtain ⟨u,hu,cu,mu⟩ := wide_split hj ct pw fw zw gw
  have mm := mu.trans mw
  exact ⟨_,_,((hv.trans hk).trans hw).trans hu,by omega,cu,fun i hi =>
    (congrFun mm _).trans (xt i hi),fun a ha =>
      (congrFun mm _).trans ((mt _ ha).trans (congrFun mv _))⟩


def splitUpper (j n : ℕ) := n / 2^wideBits j % wideFactor j

structure LongEnd (s : MachineState) (j n : ℕ) : Prop extends PartsAt s j n where
  pc : s.pc = 0x1c14
  rem : (s.getReg .x21).toNat = splitUpper j n

theorem wide_bound (sig : Sig) (j : ℕ) : wideInput sig.toNat j < 2^(64*31) := by
  apply lt_of_le_of_lt (Nat.div_le_self _ (wideProd j))
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact lt_of_lt_of_le sig.isLt (by decide +kernel)

theorem wide_next (n j : ℕ) :
    wideInput n j / 2^wideBits j / wideFactor j = wideInput n (j+1) := by
  rw [wideInput,wideInput,wideProd,wideBase,Nat.div_div_eq_div_mul _ (2^wideBits j),
    Nat.div_div_eq_div_mul _ (wideProd j)]

set_option exponentiation.threshold 24000 in
theorem long_run {s : MachineState} {j : ℕ} {sig : Sig} (hj : j < 8) (hp : s.pc = 0x1b24)
    (h : WSource s j) (ht : UnpackTables s) (hx : vectorAt s (wideInput sig.toNat j) 33) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 898 ∧ c ≤ 1270 ∧
      LongEnd u j (wideInput sig.toNat j) ∧ vectorAt u (wideInput sig.toNat (j+1)) 33 ∧
      beyond s u 31 := by
  obtain ⟨v,k,hv,hk,cv,xv,mv⟩ := before_long hj hp h ht hx
  obtain ⟨hn,ha,hb⟩ := factor_word hj
  have hlt := lt_of_le_of_lt (Nat.div_le_self (wideInput sig.toNat j) (2^wideBits j))
    (wide_bound sig j)
  obtain ⟨u,hu,pu,ru,gu,xu,mu⟩ := run_division (w:=true) (i:=31)
    (by decide) le_rfl ha hb hlt cv.pc cv.mask cv.bottom cv.scale cv.ptr cv.zero xv
  have cu := cv.toWSource.keep (gu.mono (by simp [divWrites,wideTemps]))
  have hm : beyond s u 31 := fun a h1 => (mu _ h1).trans (mv _ h1)
  rw [hn,wide_next] at xu
  rw [hn] at ru
  exact ⟨_,_,_,hv.trans hu,by omega,by omega,⟨⟨cu,(gu _ (by decide)).trans cv.bits,
    (gu _ (by decide)).trans cv.slot,(gu _ (by decide)).trans cv.low,
    (gu _ (by decide)).trans cv.high⟩,pu,ru⟩,
    vector_pad hx xu hm (wide_bound sig j) (wide_bound sig (j+1)),hm⟩

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

theorem wide_location {j : ℕ} (hj : j < 8) :
    65552#64 + scaled (BitVec.ofNat 64 (wideId j)) = wideAddr j := by
  interval_cases j <;> decide


def isSmall (j : ℕ) : Word := if (wideWord j).ult 1#64 then 1 else 0
def enabled (j : ℕ) := isSmall j + 18446744073709551615#64
def negShift (j : ℕ) := (BitVec.signExtend 64
    (wordResult WordOp.sub (BitVec.truncate 32 0#64) (BitVec.truncate 32 (wideWord j)))).toNat % 64

def fieldLow (j n : ℕ) (r : Word) :=
  ((0#64 - isSmall j) &&& r) ||| lo64 (n % 2^wideBits j)
def fieldMid (j n : ℕ) (r : Word) :=
  (enabled j &&& (r <<< ((wideWord j).toNat % 64))) ||| hi64 (n % 2^wideBits j)
def fieldTop (j : ℕ) (r : Word) := enabled j &&& (r >>> negShift j)
def wideWrite (s : MachineState) (j n : ℕ) (r a : Word) :=
  if a = wideAddr j + 16#64 then fieldTop j r
  else if a = wideAddr j + 8#64 then fieldMid j n r
  else if a = wideAddr j then fieldLow j n r else s.getMem a

theorem wide_store_mem {s : MachineState} {j n : ℕ} (hj : j < 8) (h : LongEnd s j n)
    (pc a : Word) : (wideStoreRun.res.st.toState s pc).getMem a =
      wideWrite s j n (s.getReg .x21) a := by
  have hd := wide_location hj
  unfold scaled at hd
  simp only [SymState.toState_getMem,wideStoreRun.res,memEval,Addr.eval,E.eval,
    BinOp.eval,h.first,h.slot,h.bits,h.low,h.high,show (5#64).toNat % 64 = 5 by rfl,
    show (3#64).toNat % 64 = 3 by rfl,hd,show 0#64 = (0 : Word) from rfl,add_zero]
  rfl

def widePC (j : ℕ) : Word := if j = 8 then 0x1c64 else 0x1b24

theorem wide_store {s : MachineState} {j n : ℕ} (hj : j < 8) (h : LongEnd s j n) :
    ∃ u, Steps verifyImage s 20 20 u ∧ u.pc = widePC (j+1) ∧ WSource u (j+1) ∧
      ∀ a, u.getMem a = wideWrite s j n (s.getReg .x21) a := by
  have hd := wide_location hj
  unfold scaled at hd
  have ho : wideStoreRun.res.obligs s := by
    simp only [Result.obligs,wideStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h.first,h.slot,show (5#64).toNat % 64 = 5 by rfl,
      show (3#64).toNat % 64 = 3 by rfl,hd]
    interval_cases j <;> decide
  have hu := symRun_reloc wideStoreRun rfl wideStore_at s h.pc ho
  refine ⟨_,hu,?_,⟨⟨h.sp,h.fp,h.first,h.mask,h.bottom,h.limit,h.ones,h.top,h.tab,h.sign,h.stop⟩,
    ?_⟩,wide_store_mem hj h _⟩
  · simp only [SymState.toState_pc,wideStoreRun.res,E.eval,BinOp.eval,CmpOp.eval,h.idx,h.stop]
    interval_cases j <;> decide
  · change s.getReg .x13 + 1#64 = _
    rw [h.idx];exact bv_ofNat_add ..

theorem wide_disabled {j : ℕ} (hz : wideBits j = 0) (n : ℕ) (r : Word) :
    fieldLow j n r = r ∧ fieldMid j n r = 0 ∧ fieldTop j r = 0 := by
  have hs : isSmall j = 1 := by rw [isSmall,wideWord,hz];rfl
  have he : enabled j = 0#64 := by rw [enabled,hs];rfl
  simp only [fieldLow,fieldMid,fieldTop,he,hs,BitVec.zero_and,
    show 0#64 - (1 : Word) = BitVec.allOnes 64 from rfl,BitVec.allOnes_and,hz,pow_zero,
    Nat.mod_one,show lo64 0 = 0#64 by rfl,show hi64 0 = 0#64 by rfl,
    BitVec.or_zero]
  repeat' constructor

theorem wide_enabled {j : ℕ} (hj : j < 8) (hz : 64 < wideBits j) (n : ℕ) (r : Word) :
    fieldLow j n r = lo64 (n % 2^wideBits j) ∧
    fieldMid j n r = (r <<< (wideBits j-64)) ||| hi64 (n % 2^wideBits j) ∧
    fieldTop j r = r >>> (128-wideBits j) := by
  have ht : isSmall j = 0#64 ∧ enabled j = BitVec.allOnes 64 ∧
      (wideWord j).toNat % 64 = wideBits j - 64 ∧ negShift j = 128-wideBits j := by
    interval_cases j <;> first | decide | exact absurd hz (by decide)
  simp only [fieldLow,fieldMid,fieldTop,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,
    show 0#64 - 0#64 = 0#64 by rfl,BitVec.zero_and,BitVec.zero_or,BitVec.allOnes_and]
  exact ⟨trivial,trivial,trivial⟩


def fieldNum (j n : ℕ) (r : Word) :=
  (fieldLow j n r).toNat + ((fieldMid j n r).toNat + (fieldTop j r).toNat * 2^64) * 2^64

theorem join_wide {j : ℕ} (hj : j < 8) (n : ℕ) {r : Word} (hr : r.toNat = splitUpper j n) :
    fieldNum j n r = n % wideBase j := by
  have hm : n % wideBase j = n % 2^wideBits j + 2^wideBits j * r.toNat := by
    rw [hr,splitUpper,wideBase,Nat.mod_mul]
  rw [hm,fieldNum]
  rcases (wide_small hj).1 with hz|⟨ha,hb⟩
  · obtain ⟨hl,hc,ht⟩ := wide_disabled hz n r
    rw [hl,hc,ht,hz,pow_zero,Nat.mod_one,show (0 : Word).toNat = 0 by rfl];omega
  obtain ⟨hl,hc,ht⟩ := wide_enabled hj ha n r
  have hm : (hi64 (n % 2^wideBits j)).toNat < 2^(wideBits j-64) := by
    rw [hi_nat]
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    rw [Nat.div_lt_iff_lt_mul (by decide),← pow_add,Nat.sub_add_cancel ha.le]
    apply Nat.mod_lt;exact Nat.two_pow_pos _
  rw [hl,hc,ht,BitVec.or_comm,concatenate _ _ (wideBits j-64) (128-wideBits j)
      (by omega) hm,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,lo_nat,hi_nat]
  have hh := Nat.mod_lt n (Nat.two_pow_pos (wideBits j))
  have hx : (2:ℕ)^wideBits j ≤ 2^128 := Nat.pow_le_pow_right (by decide) hb.le
  rw [Nat.mod_eq_of_lt (show n % 2^wideBits j / 2^64 < 2^64 by omega)]
  have he := Nat.mod_add_div r.toNat (2^(128-wideBits j))
  have hpow : (2:ℕ)^64 = 2^(128-wideBits j)*2^(wideBits j-64) := by
    rw [← pow_add,show 128-wideBits j+(wideBits j-64)=64 by omega]
  have add : r.toNat % 2^(128-wideBits j) * 2^(wideBits j-64) +
      r.toNat / 2^(128-wideBits j) * 2^64 = r.toNat * 2^(wideBits j-64) := by
    rw [hpow,← Nat.mul_assoc,Nat.mul_comm (r.toNat / _),← Nat.add_mul,he]
  rw [Nat.add_assoc (_ / _),add,Nat.add_mul,Nat.mul_assoc _ (2^(wideBits j-64)),
    ← pow_add,Nat.sub_add_cancel ha.le,Nat.mul_comm r.toNat]
  omega

structure ValueAt (s : MachineState) (a : Word) (x : ℕ) : Prop where
  low : s.getMem a = lo64 x
  mid : s.getMem (a+8#64) = hi64 x
  high : (s.getMem (a+16#64)).toNat = x / 2^128

theorem sum_value {s : MachineState} {a : Word} {x : ℕ}
    (h : (s.getMem a).toNat + ((s.getMem (a+8#64)).toNat +
      (s.getMem (a+16#64)).toNat * 2^64) * 2^64 = x) : ValueAt s a x := by
  have hl := (s.getMem a).isLt
  have hm := (s.getMem (a+8#64)).isLt
  constructor
  · rw [BitVec.toNat_eq,lo_nat];omega
  · rw [BitVec.toNat_eq,hi_nat];omega
  · omega

theorem store_value {s u : MachineState} {j n : ℕ} (hj : j < 8) (h : LongEnd s j n)
    (hm : ∀ a, u.getMem a = wideWrite s j n (s.getReg .x21) a) :
    ValueAt u (wideAddr j) (n % wideBase j) := by
  apply sum_value
  have he : wideAddr j ≠ wideAddr j + 16#64 ∧ wideAddr j ≠ wideAddr j + 8#64 ∧
      wideAddr j + 8#64 ≠ wideAddr j + 16#64 := by interval_cases j <;> decide
  simp only [hm,wideWrite,if_neg he.1,if_neg he.2.1,if_neg he.2.2,↓reduceIte]
  exact join_wide hj _ h.rem

theorem ValueAt.node {s : MachineState} {a : Word} {x : ℕ} (h : ValueAt s a x) (hx : x < 2^129) :
    NodeAt s a (BitVec.ofNat 129 x) := by
  constructor
  · rw [h.low,h.mid,registers,h.high,lo_nat,hi_nat];congr 1;omega
  · rw [h.high];omega

theorem ValueAt.keep {s u : MachineState} {a : Word} {x : ℕ} (h : ValueAt s a x)
    (hm : ∀ b : Word, b.toNat < 24 → u.getMem (a+b) = s.getMem (a+b)) : ValueAt u a x := by
  refine ⟨?_,(hm _ (by decide)).trans h.mid,?_⟩
  · simpa using (hm 0 (by decide)).trans (by simpa using h.low : s.getMem (a+0) = lo64 x)
  · rw [hm _ (by decide),h.high]

def outsideWide (a : Word) := a.toNat < 65552 ∨ 65600 ≤ a.toNat ∧ a.toNat < 66776 ∨
  66920 ≤ a.toNat
def keepWide (s u : MachineState) :=
  ∀ a, outsideWide a → outBuffer 31 a → u.getMem a = s.getMem a

theorem keepWide.trans {s v u : MachineState} (h : keepWide s v) (g : keepWide v u) :
    keepWide s u := fun a e f => (g a e f).trans (h a e f)

theorem wide_addr_nat {j : ℕ} (hj : j < 8) (a : Word) (ha : a.toNat < 24) :
    (wideAddr j+a).toNat = 65552+24*wideId j+a.toNat := by
  rw [BitVec.toNat_add,wideAddr,FtsVerify.digit,BitVec.toNat_ofNat]
  unfold wideId;split <;> omega

theorem wide_separate {j i : ℕ} (hj : j < 8) (hi : i < j)
    (a b : Word) (ha : a.toNat < 24) (hb : b.toNat < 24) :
    wideAddr i+a ≠ wideAddr j+b := by
  rw [ne_eq,BitVec.toNat_eq,wide_addr_nat (by omega) a ha,wide_addr_nat hj b hb]
  unfold wideId;split_ifs <;> omega

theorem wide_kept {s u : MachineState} {j n : ℕ} {r : Word} (hj : j < 8)
    (hm : ∀ a, u.getMem a = wideWrite s j n r a) :
    ∀ a, outsideWide a → u.getMem a = s.getMem a := by
  intro a ha
  have he (b : Word) (hb : b.toNat < 24) : a ≠ wideAddr j+b := by
    intro e
    unfold outsideWide at ha
    rw [e,wide_addr_nat hj b hb] at ha
    unfold wideId at ha;split at ha <;> omega
  have hz : a ≠ wideAddr j := by simpa using he 0 (by decide)
  rw [hm,wideWrite,if_neg (he _ (by decide)),if_neg (he _ (by decide)),if_neg hz]

def wideDigit (n j : ℕ) := wideInput n j % wideBase j
def WideData (s : MachineState) (n j : ℕ) :=
  ∀ i, i < j → ValueAt s (wideAddr i) (wideDigit n i)

structure WideState (s : MachineState) (sig : Sig) (j : ℕ) : Prop extends WSource s j where
  pc : s.pc = widePC j
  tables : UnpackTables s
  words : vectorAt s (wideInput sig.toNat j) 33
  data : WideData s sig.toNat j

theorem wide_step {s : MachineState} {sig : Sig} {j : ℕ} (hj : j < 8)
    (h : WideState s sig j) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 918 ∧ c ≤ 1290 ∧
      WideState u sig (j+1) ∧ keepWide s u := by
  obtain ⟨v,k,c,hv,hk,hc,cv,xv,mv⟩ := long_run hj (h.pc.trans (if_neg hj.ne))
    h.toWSource h.tables h.words
  obtain ⟨u,hu,pu,cu,mu⟩ := wide_store hj cv
  have he := wide_kept hj mu
  have mg : keepWide s u := fun a e f => (he a e).trans (mv a f)
  refine ⟨_,_,_,hv.trans hu,by omega,by omega,⟨cu,pu,?_,?_,?_⟩,mg⟩
  · intro a ha
    rw [mg a (by unfold outsideWide;omega) (by unfold outBuffer;omega),h.tables _ ha]
  · intro i hi
    rw [he _ (Or.inr (Or.inr (by rw [limb_nat (by omega)];omega))),xv _ hi]
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · apply (h.data _ lt).keep
      intro a ha
      have hn := fun b hb => wide_separate hj lt a b ha hb
      have hz : wideAddr i+a ≠ wideAddr j := by simpa using hn 0 (by decide)
      rw [mu,wideWrite,if_neg (hn _ (by decide)),if_neg (hn _ (by decide)),if_neg hz]
      apply mv;left
      rw [wide_addr_nat (by omega) _ ha];unfold wideId;split <;> omega
    · exact store_value hj cv mu

theorem wide_loop {s : MachineState} {sig : Sig} (h : WideState s sig 0)
    (j : ℕ) (hj : j ≤ 8) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 918*j ∧ c ≤ 1290*j ∧
      WideState u sig j ∧ keepWide s u := by
  induction j with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,h,fun _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨v,a,b,hv,ha,hb,cv,mv⟩ := ih (by omega)
    obtain ⟨u,k,c,hu,hk,hc,cu,mu⟩ := wide_step hj cv
    exact ⟨_,_,_,hv.trans hu,by omega,by omega,cu,mv.trans mu⟩


structure BeforeWide (s : MachineState) (sig : Sig) : Prop where
  pc : s.pc = 0x1b00
  frame : UnpackFrame s
  first : s.getReg .x9 = 65552#64
  limit : s.getReg .x12 = limbCell 31
  words : vectorAt s (sig.toNat/2^20002) 33
  tables : UnpackTables s
  low : ∀ i, i < 134 → lowPair s sig.toNat i

theorem wide_begin {s : MachineState} {sig : Sig} (h : BeforeWide s sig) :
    ∃ u, Steps verifyImage s 9 9 u ∧ WideState u sig 0 ∧ u.mem = s.mem := by
  have hu := symRun_reloc wideInitRun rfl wideInit_at s h.pc (by trivial)
  refine ⟨_,hu,⟨⟨⟨h.frame.sp,h.frame.fp,h.first,rfl,?_,h.limit,rfl,?_,rfl,rfl,rfl⟩,rfl⟩,
    rfl,fun a ha => h.tables a ha,?_,fun i hi => False.elim (by omega)⟩,rfl⟩
  · change s.getReg .x8 + 18446744073709551248#64 = _
    rw [h.frame.fp];rfl
  · change s.getReg .x8 + 18446744073709551496#64 = _
    rw [h.frame.fp];rfl
  · rw [wideInput,wideProd,Nat.div_one]
    intro i hi;exact h.words i hi

theorem wide_complete {s : MachineState} {sig : Sig} (h : BeforeWide s sig) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 7353 ∧ c ≤ 10329 ∧
      BeforeHeads u sig ∧ WideData u sig.toNat 8 ∧ keepWide s u := by
  obtain ⟨v,hv,cv,mv⟩ := wide_begin h
  obtain ⟨u,k,c,hu,hk,hc,cu,mu⟩ := wide_loop cv 8 le_rfl
  have hg : keepWide s u := fun a ha hb => (mu a ha hb).trans (congrFun mv _)
  have hf : UnpackFrame u := by
    refine ⟨cu.sp,cu.fp,?_,?_,?_⟩
    · rw [hg _ (by unfold outsideWide;decide) (by unfold outBuffer;decide),h.frame.link]
    · rw [hg _ (by unfold outsideWide;decide) (by unfold outBuffer;decide),h.frame.saved]
    · rw [hg _ (by unfold outsideWide;decide) (by unfold outBuffer;decide),h.frame.outer]
  refine ⟨_,_,_,hv.trans hu,by omega,by omega,
    ⟨cu.pc,hf,cu.first,cu.mask,cu.bottom,?_,?_⟩,cu.data,hg⟩
  · rw [headInput,pow_zero,Nat.div_one]
    exact vector_short cu.words (by decide)
  · intro i hi
    have he (a : Word) (ha : a.toNat < 24) :
        u.getMem (headAddr i+a) = s.getMem (headAddr i+a) := by
      apply hg <;> simp only [outsideWide,outBuffer] <;> rw [headAddr_inc (by omega) a ha] <;>
        unfold headSlot <;> split <;> omega
    have hz : u.getMem (headAddr i) = s.getMem (headAddr i) := by simpa using he 0 (by decide)
    rw [lowPair,hz,he _ (by decide)]
    exact h.low i hi

def initialFields (a : Word) :=
  a.toNat < 65552 ∨ 69728 ≤ a.toNat ∧ a.toNat < 16319976 ∨ 16320336 ≤ a.toNat

theorem wide_then_heads {s : MachineState} {sig : Sig} (h : BeforeWide s sig) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 25059 ∧ c ≤ 39123 ∧ u.pc = 0x10dc ∧
      Frame .verify u ∧ u.getReg .x8 = 16320800 ∧ (u.getReg .x10 ≠ 0 ↔ sig.toNat < layout.size) ∧
      WideData u sig.toNat 8 ∧ HeadData u sig.toNat 166 ∧
      ∀ a, initialFields a → u.getMem a = s.getMem a := by
  obtain ⟨v,a,b,hv,ha,hb,cv,dv,mv⟩ := wide_complete h
  obtain ⟨u,k,c,hu,hk,hc,pu,fu,gu,zu,du,mu⟩ := unpack_heads cv
  refine ⟨u,_,_,hv.trans hu,by omega,by omega,pu,fu,gu,zu,?_,du,?_⟩
  · intro i hi
    apply (dv _ hi).keep
    intro x hx
    apply mu
    · unfold keepHead;rw [wide_addr_nat hi _ hx];unfold wideId;split <;> omega
    · left;rw [wide_addr_nat hi _ hx];unfold wideId;split <;> omega
  · intro x hx
    unfold initialFields at hx
    rw [mu _ (by unfold keepHead;omega) (by unfold outBuffer;omega),
      mv _ (by unfold outsideWide;omega) (by unfold outBuffer;omega)]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 1 instruction, 1 ordinary cycle. -/
def fillInitCode : List (BitVec 32) := [
  0x02060a63#32]

shrincs_block fillInitRun := symRun {noAlias := true} fillInitCode 0x1000#64 1

theorem fillInit_at : CodeAt verifyImage 0x1060#64 fillInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def fillPushCode : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32, 0x00c50633#32,
  0x00050693#32]

shrincs_block fillPushRun := symRun {noAlias := true} fillPushCode 0x1000#64 6

theorem fillPush_at : CodeAt verifyImage 0x1064#64 fillPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def fillNextCode : List (BitVec 32) := [
  0x00168693#32, 0xfec69ce3#32]

shrincs_block fillNextRun := symRun {noAlias := true} fillNextCode 0x1000#64 2

theorem fillNext_at : CodeAt verifyImage 0x1080#64 fillNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def fillPopCode : List (BitVec 32) := [
  0x00813083#32, 0x00013403#32, 0x01010113#32]

shrincs_block fillPopRun := symRun {noAlias := true} fillPopCode 0x1000#64 3

theorem fillPop_at : CodeAt verifyImage 0x1088#64 fillPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def fillCallCode : List (BitVec 32) := [
  0xe9840513#32, 0x11000613#32, 0xe9840993#32, 0x00000593#32]

shrincs_block fillCallRun := symRun {noAlias := true} fillCallCode 0x1000#64 4

theorem fillCall_at : CodeAt verifyImage 0x1ab8#64 fillCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def tailStartCode : List (BitVec 32) := [
  0x7ff90513#32, 0x1c950513#32, 0xf9040613#32]

shrincs_block tailStartRun := symRun {noAlias := true} tailStartCode 0x1000#64 3

theorem tailStart_at : CodeAt verifyImage 0x1ad0#64 tailStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def tailFillCode : List (BitVec 32) := [
  0xff853583#32, 0x00053683#32, 0x0225d593#32, 0x01e69693#32, 0x00b6e5b3#32,
  0x00b9b023#32, 0x00898993#32, 0x00850513#32, 0xfec990e3#32]

shrincs_block tailFillRun := symRun {noAlias := true} tailFillCode 0x1000#64 9

theorem tailFill_at : CodeAt verifyImage 0x1adc#64 tailFillCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def fillAddr (i : ℕ) : Word := BitVec.ofNat 64 (16319976+i)
def clearPC (i : ℕ) : Word := if i = 272 then 0x1088 else 0x107c
structure ClearAt (s : MachineState) (i : ℕ) : Prop where
  pc : s.pc = clearPC i
  zero : s.getReg .x11 = 0
  stop : s.getReg .x12 = 16320248
  cursor : s.getReg .x13 = fillAddr i

theorem fill_nat {i : ℕ} (hi : i ≤ 272) : (fillAddr i).toNat = 16319976+i := by
  rw [fillAddr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem fill_step {s : MachineState} {i : ℕ} (hi : i < 272) (h : ClearAt s i) :
    ∃ u, Steps verifyImage s 3 3 u ∧ ClearAt u (i+1) ∧
      RegsPreserved [.x13] s u ∧ u.mem = (s.setByte (fillAddr i) 0).mem := by
  have hp := h.pc.trans (if_neg hi.ne)
  have hf : fetch verifyImage s = some (.base (.SB .x13 .x11 0)) := by
    unfold fetch;rw [hp];rfl
  have ha : s.getReg .x13 + signExtend12 0 = fillAddr i := by
    rw [h.cursor,show signExtend12 0 = (0 : Word) by rfl,add_zero]
  have hv : accessValid (fillAddr i) 1 = true := by
    apply accessValid_of_nat <;> rw [fill_nat hi.le]
    · unfold MEMORY_BYTES;omega
    · omega
  let v := (s.setByte (fillAddr i) 0).setPC 0x1080
  have hu : Steps verifyImage s 1 1 v := by
    have he := Steps.of_sb hf (by rw [ha];exact hv)
    rw [ha,h.zero,hp] at he
    exact he
  have hg : RegsPreserved [.x13] s v := fun _ _ => rfl
  have hw := symRun_reloc fillNextRun rfl fillNext_at v rfl (by trivial)
  have he : v.getReg .x13 + 1#64 = fillAddr (i+1) := by
    change s.getReg .x13 + 1#64 = _
    rw [h.cursor,fillAddr,fillAddr,show 1#64 = BitVec.ofNat 64 1 by rfl,bv_ofNat_add,Nat.add_assoc]
  have hn : v.getReg .x13 + 1#64 = v.getReg .x12 ↔ i+1=272 := by
    rw [he,hg _ (by decide),h.stop,BitVec.toNat_eq,fill_nat hi,
      show (16320248 : Word).toNat = 16320248 by rfl];omega
  refine ⟨_,hu.trans hw,⟨?_,h.zero,h.stop,he⟩,hg.trans
    (SymState.regsPreserved (clob:=[.x13]) rfl _ _) (fun _ g => g) (fun _ g => g),rfl⟩
  simp only [SymState.toState_pc,fillNextRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,
    hn,clearPC]
  by_cases heq : i+1 = 272
  · rw [if_neg (not_not.mpr heq),if_pos heq];rfl
  · rw [if_pos heq,if_neg heq];rfl

theorem fill_bytes {s : MachineState} (h : ClearAt s 0) (i : ℕ) (hi : i ≤ 272) :
    ∃ u, Steps verifyImage s (3*i) (3*i) u ∧ ClearAt u i ∧ RegsPreserved [.x13] s u ∧
      (∀ j, j < i → u.getByte (fillAddr j) = 0) ∧ beyond s u 34 := by
  induction i with
  | zero =>
    exact ⟨s,.refl _,h,fun _ _ => rfl,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,gv,bv,mv⟩ := ih (by omega)
    obtain ⟨u,hu,cu,gu,mu⟩ := fill_step hi cv
    refine ⟨u,(hv.trans hu).of_eq (by omega) (by omega),cu,gv.trans gu
      (fun _ g => g) (fun _ g => g),?_,?_⟩
    · intro j hj
      have he : u.getByte (fillAddr j) = (v.setByte (fillAddr i) 0).getByte (fillAddr j) := by
        unfold MachineState.getByte MachineState.getMem;rw [mu]
      rw [he]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · rw [getByte_setByte_ne,bv j lt]
        rw [ne_eq,BitVec.toNat_eq,fill_nat (by omega),fill_nat (by omega)];omega
      · exact getByte_setByte_eq ..
    · intro a ha
      rw [show u.getMem a = (v.setByte (fillAddr i) 0).getMem a from congrFun mu a,
        getMem_setByte_ne,mv _ ha]
      unfold outBuffer at ha
      rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,fill_nat (by omega)]
      omega

theorem fill_words {s : MachineState} (h : ClearAt s 0) :
    ∃ u, Steps verifyImage s 816 816 u ∧ ClearAt u 272 ∧ RegsPreserved [.x13] s u ∧
      (∀ j, j < 34 → u.getMem (limbCell j) = 0) ∧ beyond s u 34 := by
  obtain ⟨u,hu,cu,gu,bu,mu⟩ := fill_bytes h 272 le_rfl
  refine ⟨_,hu,cu,gu,?_,mu⟩
  intro j hj
  have hb (i : ℕ) (hi : i < 272) :
      u.getByte (BitVec.ofNat 64 16319976 + BitVec.ofNat 64 i) =
        (0 : Bytes 272).extractLsb' (8*i) 8 := by
    rw [bv_ofNat_add,← fillAddr,bu _ hi];simp
  have he := getMem_of_getByte _ _ _ (by decide) (by decide) hb j (by omega)
  rw [bv_ofNat_add] at he
  simpa [limbCell] using he

def offWork (a : Word) := a.toNat < 16319952 ∨ 16320248 ≤ a.toNat
def keepWork (s u : MachineState) := ∀ a, offWork a → u.getMem a = s.getMem a

theorem keepWork.frame {s u : MachineState} (h : keepWork s u) (hf : UnpackFrame s)
    (hs : u.getReg .x2 = 16319968) (hp : u.getReg .x8 = 16320336) : UnpackFrame u :=
  ⟨hs,hp,(h _ (by unfold offWork;decide)).trans hf.link,
    (h _ (by unfold offWork;decide)).trans hf.saved,(h _ (by unfold offWork;decide)).trans hf.outer⟩

structure ClearArgs (s : MachineState) : Prop where
  pc : s.pc = 0x1060
  ra : s.getReg .x1 = 0x1ad0
  sp : s.getReg .x2 = 16319968
  fp : s.getReg .x8 = 16320336
  start : s.getReg .x10 = 16319976
  zero : s.getReg .x11 = 0
  size : s.getReg .x12 = 272

theorem fill_jump {s : MachineState} (hp : s.pc = 0x1ac8) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = 0x1060 ∧ u.getReg .x1 = 0x1ad0 ∧
      RegsPreserved [.x1] s u ∧ u.mem = s.mem := by
  let v := execInstrBr s (.AUIPC .x1 0xfffff)
  have hf : fetch verifyImage s = some (.base (.AUIPC .x1 0xfffff)) := by unfold fetch;rw [hp];rfl
  have h : Steps verifyImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x1acc := by change s.pc + 4 = _;rw [hp];rfl
  have hv : fetch verifyImage v = some (.base (.JALR .x1 .x1 0x598)) := by unfold fetch;rw [pv];rfl
  have h2 : Steps verifyImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0x598)) :=
    Steps.step hv rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,rfl⟩
  · simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),hp]
    rfl
  · change v.pc + 4 = _
    rw [pv];rfl
  · intro r hr
    have ne : r ≠ .x1 := by simpa using hr
    simp only [v,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ ne.symm]

def WireRegs (s : MachineState) :=
  s.getReg .x9 = 65552#64 ∧ s.getReg .x18 = 70296

theorem prepare_clear {s : MachineState} (hp : s.pc = 0x1ab8) (hf : UnpackFrame s)
    (hw : WireRegs s) :
    ∃ u, Steps verifyImage s 6 6 u ∧ ClearArgs u ∧ WireRegs u ∧ u.getReg .x19 = 16319976 ∧
      u.mem = s.mem := by
  let v := fillCallRun.res.st.toState s 0x1ac8
  have hv : Steps verifyImage s 4 4 v := symRun_reloc fillCallRun rfl fillCall_at s hp (by trivial)
  have he : v.getReg .x10 = 16319976 := by
    change s.getReg .x8 + 18446744073709551256#64 = _
    rw [hf.fp];rfl
  obtain ⟨u,hu,pu,ru,gu,mu⟩ := fill_jump (s:=v) rfl
  exact ⟨_,hv.trans hu,⟨pu,ru,(gu _ (by decide)).trans hf.sp,(gu _ (by decide)).trans hf.fp,
    (gu _ (by decide)).trans he,gu _ (by decide),(gu _ (by decide)).trans (by rfl)⟩,
    ⟨(gu _ (by decide)).trans hw.1,(gu _ (by decide)).trans hw.2⟩,(gu _ (by decide)).trans he,mu⟩

theorem enter_clear {s : MachineState} (h : ClearArgs s) :
    ∃ u, Steps verifyImage s 7 7 u ∧ ClearAt u 0 ∧ u.getReg .x2 = 16319952 ∧
      u.getMem 16319960 = 0x1ad0 ∧ u.getMem 16319952 = 16320336 ∧
      RegsPreserved [.x2,.x8,.x12,.x13] s u ∧ keepWork s u := by
  have ha := symRun_reloc fillInitRun rfl fillInit_at s h.pc (by trivial)
  let v := fillInitRun.res.st.toState s 0x1064
  have hv : Steps verifyImage s 1 1 v := by
    simp only [fillInitRun.res,E.eval,CmpOp.eval,h.size] at ha
    exact ha
  have hs : v.getReg .x2 = 16319968 := h.sp
  have ho : fillPushRun.res.obligs v := by
    simp only [Result.obligs,fillPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have hu := symRun_reloc fillPushRun rfl fillPush_at v rfl ho
  have hm (a : Word) :
      (fillPushRun.res.st.toState v 0x107c).getMem a =
        if a = 16319952 then 16320336 else if a = 16319960 then 0x1ad0 else s.getMem a := by
    have hr : v.getReg .x1 = 0x1ad0 := h.ra
    have hf : v.getReg .x8 = 16320336 := h.fp
    simp only [SymState.toState_getMem,fillPushRun.res,memEval,Addr.eval,E.eval,hs,hf,hr]
    rfl
  refine ⟨_,hv.trans hu,⟨rfl,h.zero,?_,h.start⟩,?_,?_,?_,?_,?_⟩
  · change s.getReg .x10+s.getReg .x12 = _
    rw [h.start,h.size];rfl
  · change s.getReg .x2 + 18446744073709551600#64 = _
    rw [h.sp];rfl
  · exact (hm _).trans (by rw [if_neg (by decide),if_pos rfl])
  · exact (hm _).trans (if_pos rfl)
  · have gv : RegsPreserved [.x2,.x8,.x12,.x13] s v := SymState.regsPreserved rfl _ _
    exact gv.trans (SymState.regsPreserved (clob:=[.x2,.x8,.x12,.x13]) rfl v _) (fun _ g => g) (fun _ g => g)
  · intro a he
    exact (hm _).trans (by
      rw [if_neg (by intro e;subst a;exact absurd he (by unfold offWork;decide)),
        if_neg (by intro e;subst a;exact absurd he (by unfold offWork;decide))])


theorem fillReturn_at : CodeAt verifyImage 0x1094#64 [0x00008067#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem leave_clear {s : MachineState} (hp : s.pc = 0x1088) (hs : s.getReg .x2 = 16319952)
    (hr : s.getMem 16319960 = 0x1ad0) (hf : s.getMem 16319952 = 16320336) :
    ∃ u, Steps verifyImage s 4 4 u ∧ u.pc = 0x1ad0 ∧ u.getReg .x2 = 16319968 ∧
      u.getReg .x8 = 16320336 ∧ RegsPreserved [.x1,.x2,.x8] s u ∧ u.mem = s.mem := by
  let v := fillPopRun.res.st.toState s 0x1094
  have ho : fillPopRun.res.obligs s := by
    simp only [Result.obligs,fillPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have hv : Steps verifyImage s 3 3 v := symRun_reloc fillPopRun rfl fillPop_at s hp ho
  have hu := Steps.of_ret fillReturn_at 0 rfl v rfl
  have gv : RegsPreserved [.x1,.x2,.x8] s v := SymState.regsPreserved rfl _ _
  refine ⟨_,hv.trans hu,?_,?_,?_,fun r h => MachineState.getReg_setPC.trans (gv r h),rfl⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    simp only [v,SymState.toState_getReg,fillPopRun.res,RegFile.get,E.eval,hs]
    change s.getMem 16319960 &&& ~~~1#64 = _
    rw [hr];rfl
  · change s.getReg .x2 + 16#64 = _
    rw [hs];rfl
  · change v.getReg .x8 = _
    simp only [v,SymState.toState_getReg,fillPopRun.res,RegFile.get,E.eval,hs]
    exact hf

theorem clear_work {s : MachineState} (hp : s.pc = 0x1ab8) (hf : UnpackFrame s)
    (hw : WireRegs s) :
    ∃ u, Steps verifyImage s 833 833 u ∧ u.pc = 0x1ad0 ∧ UnpackFrame u ∧ WireRegs u ∧
      u.getReg .x19 = 16319976 ∧ (∀ j, j < 34 → u.getMem (limbCell j) = 0) ∧ keepWork s u := by
  obtain ⟨v,hv,cv,wv,xv,mv⟩ := prepare_clear hp hf hw
  obtain ⟨t,ht,ct,st,rt,ft,gt,mt⟩ := enter_clear cv
  obtain ⟨y,hy,cy,gy,zy,my⟩ := fill_words ct
  have py : y.pc = 0x1088 := cy.pc
  obtain ⟨u,hu,pu,su,fu,gu,mu⟩ := leave_clear py ((gy _ (by decide)).trans st)
    ((my _ (by unfold outBuffer;decide)).trans rt)
    ((my _ (by unfold outBuffer;decide)).trans ft)
  have hm : keepWork s u := by
    intro a ha
    have e : outBuffer 34 a := by unfold offWork at ha;unfold outBuffer;omega
    exact (congrFun mu a).trans ((my a e).trans ((mt a ha).trans (congrFun mv a)))
  refine ⟨u,((hv.trans ht).trans hy).trans hu,pu,hm.frame hf su fu,⟨?_,?_⟩,?_,
    fun j hj => (congrFun mu _).trans (zy j hj),hm⟩
  · rw [gu _ (by decide),gy _ (by decide),gt _ (by decide),wv.1]
  · rw [gu _ (by decide),gy _ (by decide),gt _ (by decide),wv.2]
  · rw [gu _ (by decide),gy _ (by decide),gt _ (by decide),xv]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

def wireBase : Word := 70296
def wireCell (i : ℕ) := cell wireBase i
def WireCopy (s : MachineState) (n : ℕ) := ∀ i, i < 344 → s.getMem (wireCell i) = limbAt n i

theorem wire_room : room wireBase 344 := by unfold room;decide

theorem wire_cell {i : ℕ} (hi : i ≤ 344) : (wireCell i).toNat = 70296 + 8*i :=
  cell_nat wire_room hi

theorem wire_valid {i : ℕ} (hi : i < 344) : accessValid (wireCell i) 8 = true :=
  cell_valid wire_room hi

theorem WireCopy.preserve {s u : MachineState} {n : ℕ} (h : WireCopy s n) (hm : keepWork s u) :
    WireCopy u n := by
  intro i hi
  rw [hm _ (Or.inl (by rw [wire_cell hi.le];omega)),h i hi]

def tailPC (i : ℕ) : Word := if i = 31 then 0x1b00 else 0x1adc

structure TailAt (s : MachineState) (i : ℕ) : Prop where
  pc : s.pc = tailPC i
  limit : s.getReg .x12 = limbCell 31
  dst : s.getReg .x19 = limbCell i
  src : s.getReg .x10 = wireCell (312+i+1)

def tailRegs : List Reg := [.x10,.x11,.x13,.x19]

theorem begin_tail {s : MachineState} (hp : s.pc = 0x1ad0) (hf : UnpackFrame s)
    (hw : WireRegs s) (hd : s.getReg .x19 = 16319976) :
    ∃ u, Steps verifyImage s 3 3 u ∧ TailAt u 0 ∧ UnpackFrame u ∧
      u.getReg .x9 = 65552#64 ∧ u.mem = s.mem := by
  have hv := symRun_reloc tailStartRun rfl tailStart_at s hp (by trivial)
  refine ⟨_,hv,⟨rfl,?_,hd,?_⟩,⟨hf.sp,hf.fp,hf.link,hf.saved,hf.outer⟩,hw.1,rfl⟩
  · change s.getReg .x8 + 18446744073709551504#64 = _
    rw [hf.fp];rfl
  · simp only [SymState.toState_getReg,tailStartRun.res,RegFile.get,E.eval,BinOp.eval,hw.2]
    rfl

theorem tail_join (n i : ℕ) :
    (limbAt n (312+i+1) <<< 30) ||| (limbAt n (312+i) >>> 34) = limbAt (n/2^20002) i := by
  have he : limbAt n (312+i+1) = hi64 (chunk n (312+i)) := by
    rw [limbAt,chunk_next];rfl
  rw [he,limbAt,show 30 = 64-34 by rfl,join_slice _ _ (by decide),chunk,slice_add,
    limbAt,chunk,Nat.div_div_eq_div_mul,← pow_add]
  change slice n _ = slice n _
  congr 1;omega

theorem tail_step {s : MachineState} {i n : ℕ} (hi : i < 31) (h : TailAt s i)
    (hx : WireCopy s n) :
    ∃ u, Steps verifyImage s 9 9 u ∧ TailAt u (i+1) ∧ RegsPreserved tailRegs s u ∧
      ∀ a, u.getMem a = if a = limbCell i then limbAt (n/2^20002) i else s.getMem a := by
  have hd := limb_valid (i:=i) (by omega)
  have hl := wire_valid (i:=312+i) (by omega)
  have hr := wire_valid (i:=312+i+1) (by omega)
  have hp : wireCell (312+i+1) + 18446744073709551608#64 = wireCell (312+i) := cell_prev _ _
  have ho : tailFillRun.res.obligs s := by
    simp only [Result.obligs,tailFillRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.src,h.dst,
      hp,show 0#64 = (0 : Word) by rfl,add_zero,hd,hl,hr,and_self]
  have hv := symRun_reloc tailFillRun rfl tailFill_at s (h.pc.trans (if_neg hi.ne)) ho
  refine ⟨_,hv,⟨?_,h.limit,?_,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
  · have he : limbCell (i+1) = limbCell 31 ↔ i+1=31 := by
      rw [BitVec.toNat_eq,limb_nat (by omega),limb_nat (by decide)];omega
    simp only [SymState.toState_pc,tailFillRun.res,E.eval,BinOp.eval,CmpOp.eval,h.limit,h.dst,
      limb_next,bne_iff_ne,ne_eq,he,tailPC]
    by_cases eh : i+1=31
    · rw [if_neg (not_not.mpr eh),if_pos eh];rfl
    · rw [if_pos eh,if_neg eh];rfl
  · change s.getReg .x19 + 8#64 = _
    rw [h.dst,limb_next]
  · change s.getReg .x10 + 8#64 = _
    rw [h.src,wireCell,wireCell,cell_next]
    rfl
  · intro a
    simp only [SymState.toState_getMem,tailFillRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.src,h.dst,hp,show 0#64 = (0 : Word) by rfl,add_zero,hx (312+i) (by omega),
      hx (312+i+1) (by omega),show (30#64).toNat % 64 = 30 by rfl,
      show (34#64).toNat % 64 = 34 by rfl,tail_join]


theorem tail_loop {s : MachineState} {n : ℕ} (h : TailAt s 0) (hx : WireCopy s n)
    (i : ℕ) (hi : i ≤ 31) :
    ∃ u, Steps verifyImage s (9*i) (9*i) u ∧ TailAt u i ∧ RegsPreserved tailRegs s u ∧
      vectorAt u (n/2^20002) i ∧ beyond s u i := by
  induction i with
  | zero =>
    exact ⟨s,.refl _,h,fun _ _ => rfl,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,gv,xv,mv⟩ := ih (by omega)
    have hvx : WireCopy v n := by
      intro j hj
      rw [mv _ (Or.inl (by rw [wire_cell hj.le];omega)),hx _ hj]
    obtain ⟨u,hu,cu,gu,mu⟩ := tail_step hi cv hvx
    refine ⟨_,(hv.trans hu).of_eq (by omega) (by omega),cu,
      gv.trans gu (fun _ g => g) (fun _ g => g),?_,?_⟩
    · intro j hj
      rw [mu]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · rw [if_neg (limb_ne (by omega) (by omega) (by omega)),xv _ lt]
      · rw [if_pos rfl]
    · intro a ha
      unfold outBuffer at ha
      rw [mu,if_neg,mv _ (by unfold outBuffer;omega)]
      intro he
      rw [he,limb_nat (by omega)] at ha
      omega

structure BeforeTail (s : MachineState) (sig : Sig) : Prop where
  pc : s.pc = 0x1ab8
  frame : UnpackFrame s
  ptrs : WireRegs s
  copy : WireCopy s sig.toNat
  tables : UnpackTables s
  low : ∀ i, i < 134 → lowPair s sig.toNat i

set_option exponentiation.threshold 24000 in
theorem load_tail {s : MachineState} {sig : Sig} (h : BeforeTail s sig) :
    ∃ u, Steps verifyImage s 1115 1115 u ∧ BeforeWide u sig ∧ keepWork s u := by
  obtain ⟨v,hv,pv,fv,wv,dv,zv,mv⟩ := clear_work h.pc h.frame h.ptrs
  obtain ⟨t,ht,ct,ft,gt,mt⟩ := begin_tail pv fv wv dv
  have mm : keepWork s t := fun a ha => (congrFun mt a).trans (mv a ha)
  obtain ⟨u,hu,cu,gu,xu,mu⟩ := tail_loop ct (h.copy.preserve mm) 31 le_rfl
  have hm : keepWork s u := by
    intro a ha
    rw [mu _ (by unfold offWork at ha;unfold outBuffer;omega),mm _ ha]
  refine ⟨_,(hv.trans ht).trans hu,⟨cu.pc,hm.frame h.frame ((gu _ (by decide)).trans ft.sp)
    ((gu _ (by decide)).trans ft.fp),(gu _ (by decide)).trans gt,cu.limit,?_,?_,?_⟩,hm⟩
  · intro i hi
    by_cases he : i < 31
    · exact xu _ he
    have hn : sig.toNat / 2^20002 < 2^(64*31) := by
      rw [Nat.div_lt_iff_lt_mul (by decide +kernel)]
      exact lt_of_lt_of_le sig.isLt (by decide +kernel)
    rw [mu _ (Or.inr (by rw [limb_nat (by omega)];omega)),
      show t.getMem (limbCell i) = v.getMem _ from congrFun mt _,zv _ (by omega),
      zero_limb hn (by omega)]
  · intro a ha
    rw [hm _ (Or.inr (by omega)),h.tables _ ha]
  · intro i hi
    rw [lowPair,hm _ (Or.inl (by rw [headAddr_nat (by omega)];unfold headSlot;split <;> omega)),
      hm _ (Or.inl (by rw [headAddr_inc (by omega) _ (by decide),
        show (8#64).toNat = 8 by rfl];unfold headSlot;split <;> omega))]
    exact h.low _ hi

theorem unpack_tail {s : MachineState} {sig : Sig} (h : BeforeTail s sig) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 26174 ∧ c ≤ 40238 ∧ u.pc = 0x10dc ∧
      Frame .verify u ∧ u.getReg .x8 = 16320800 ∧ (u.getReg .x10 ≠ 0 ↔ sig.toNat < layout.size) ∧
      WideData u sig.toNat 8 ∧ HeadData u sig.toNat 166 ∧
      ∀ a, initialFields a → offWork a → u.getMem a = s.getMem a := by
  obtain ⟨v,hv,cv,mv⟩ := load_tail h
  obtain ⟨u,k,c,hu,hk,hc,pu,fu,gu,zu,dw,dh,mu⟩ := wide_then_heads cv
  exact ⟨_,_,_,hv.trans hu,by omega,by omega,pu,fu,gu,zu,dw,dh,
    fun a e f => (mu a e).trans (mv a f)⟩

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 2 instructions, 2 ordinary cycles. -/
def lowBiasCode : List (BitVec 32) := [
  0x00200713#32, 0x00c56463#32]

shrincs_block lowBiasRun := symRun {noAlias := true} lowBiasCode 0x1000#64 2

theorem lowBias_at : CodeAt verifyImage 0x1a44#64 lowBiasCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def lowEightCode : List (BitVec 32) := [
  0x00800713#32]

shrincs_block lowEightRun := symRun {noAlias := true} lowEightCode 0x1000#64 1

theorem lowEight_at : CodeAt verifyImage 0x1a4c#64 lowEightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def lowReadCode : List (BitVec 32) := [
  0xfc058813#32, 0x00385793#32, 0xff87f793#32, 0x00f908b3#32, 0x0008b783#32,
  0x03f87293#32, 0x00028e63#32]

shrincs_block lowReadRun := symRun {noAlias := true} lowReadCode 0x1000#64 7

theorem lowRead_at : CodeAt verifyImage 0x1a50#64 lowReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def lowMixCode : List (BitVec 32) := [
  0x0088b883#32, 0x0107d7b3#32, 0xfff84813#32, 0x00189893#32, 0x01089833#32,
  0x00f867b3#32]

shrincs_block lowMixRun := symRun {noAlias := true} lowMixCode 0x1000#64 6

theorem lowMix_at : CodeAt verifyImage 0x1a6c#64 lowMixCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def highReadCode : List (BitVec 32) := [
  0x0035d813#32, 0xff887893#32, 0x011908b3#32, 0x0008b803#32, 0x03f5f293#32,
  0xf6028ce3#32]

shrincs_block highReadRun := symRun {noAlias := true} highReadCode 0x1000#64 6

theorem highRead_at : CodeAt verifyImage 0x1a84#64 highReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def highMixCode : List (BitVec 32) := [
  0x0088b883#32, 0x00b85833#32, 0xfff5c293#32, 0x00189893#32, 0x005898b3#32,
  0x0108e833#32, 0xf5dff06f#32]

shrincs_block highMixRun := symRun {noAlias := true} highMixCode 0x1000#64 7

theorem highMix_at : CodeAt verifyImage 0x1a9c#64 highMixCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def lowStoreCode : List (BitVec 32) := [
  0x00a70733#32, 0x00371893#32, 0x00571713#32, 0x41170733#32, 0x00e48733#32,
  0x00781813#32, 0x00785813#32, 0x00f73023#32, 0x01073423#32, 0x00073823#32,
  0x00150513#32, 0x07958593#32, 0x06d50c63#32]

shrincs_block lowStoreRun := symRun {noAlias := true} lowStoreCode 0x1000#64 13

theorem lowStore_at : CodeAt verifyImage 0x1a10#64 lowStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem wire_offset {a : Word} {j : ℕ} (ha : a.toNat = j) :
    wireBase + ((a >>> 3) &&& 18446744073709551608#64) = wireCell (j/64) := by
  change wireBase + alignedOffset a = _
  rw [window_offset ha];rfl

theorem wire_join {a : Word} {j : ℕ} (ha : a.toNat = j) (n : ℕ) :
    ((limbAt n (j/64+1) <<< 1) <<< ((~~~a).toNat % 64)) |||
      (limbAt n (j/64) >>> (a.toNat % 64)) = slice n j := by
  have he : limbAt n (j/64+1) = hi64 (chunk n (j/64)) := by
    rw [limbAt,chunk_next];rfl
  rw [he,limbAt,join_dynamic ha,chunk,slice_add]
  congr 1;omega

theorem wire_aligned {j : ℕ} (h : j % 64 = 0) (n : ℕ) :
    limbAt n (j/64) = slice n j := by
  change slice n (64*(j/64)) = _
  congr 1;omega

def lowOff (i : ℕ) := 3788+121*i
def startLow (i : ℕ) : Word := if i = 134 then 0x1ab8 else 0x1a44

structure LowRegs (s : MachineState) (i : ℕ) : Prop where
  base : s.getReg .x18 = wireBase
  first : s.getReg .x9 = 65552#64
  idx : s.getReg .x10 = BitVec.ofNat 64 i
  offset : (s.getReg .x11).toNat = lowOff i + 64
  split : s.getReg .x12 = 49
  stop : s.getReg .x13 = 134

theorem pick_low {s : MachineState} {i : ℕ} (hi : i < 134) (h : LowRegs s i)
    (hp : s.pc = startLow i) : ∃ u k, Steps verifyImage s k k u ∧ k ≤ 3 ∧ u.pc = 0x1a50 ∧
      u.getReg .x14 = headBias i ∧ RegsPreserved [.x14] s u ∧ u.mem = s.mem := by
  have hv := symRun_reloc lowBiasRun rfl lowBias_at s (hp.trans (if_neg hi.ne)) (by trivial)
  have he : ((s.getReg .x10).ult (s.getReg .x12) = true) ↔ i < 49 := by
    rw [h.idx,h.split,BitVec.ult_iff_toNat_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  by_cases hlt : i < 49
  · refine ⟨_,2,hv,by decide,?_,by rw [headBias,if_pos hlt];rfl,SymState.regsPreserved rfl _ _,rfl⟩
    simp only [SymState.toState_pc,lowBiasRun.res,E.eval,CmpOp.eval,he,if_pos hlt]
    rfl
  · let t := lowBiasRun.res.st.toState s 0x1a4c
    have ht : Steps verifyImage s 2 2 t := by
      simp only [lowBiasRun.res,E.eval,CmpOp.eval,he,if_neg hlt] at hv
      exact hv
    have hu := symRun_reloc lowEightRun rfl lowEight_at t rfl (by trivial)
    have hg : RegsPreserved [.x14] s t := SymState.regsPreserved rfl _ _
    exact ⟨_,3,ht.trans hu,by decide,rfl,by rw [headBias,if_neg hlt];rfl,
      hg.trans (SymState.regsPreserved (clob:=[.x14]) rfl _ _) (fun _ g => g) (fun _ g => g),rfl⟩

def wireTemps : List Reg := [.x5,.x15,.x16,.x17]
def firstMixPC (j : ℕ) : Word := if j%64=0 then 0x1a84 else 0x1a6c
def secondMixPC (j : ℕ) : Word := if j%64=0 then 0x1a10 else 0x1a9c

theorem low_read {s : MachineState} {n j : ℕ} (hj : j < 20002) (hp : s.pc = 0x1a50)
    (hb : s.getReg .x18 = wireBase) (ho : (s.getReg .x11).toNat = j+64) (hw : WireCopy s n) :
    ∃ u, Steps verifyImage s 7 7 u ∧ u.pc = firstMixPC j ∧ (u.getReg .x16).toNat = j ∧
      u.getReg .x17 = wireCell (j/64) ∧ u.getReg .x15 = limbAt n (j/64) ∧
      RegsPreserved wireTemps s u ∧ u.mem = s.mem := by
  have he : (s.getReg .x11 + 18446744073709551552#64).toNat = j := by
    rw [BitVec.toNat_add,ho,show (18446744073709551552#64).toNat = 18446744073709551552 by rfl]
    omega
  have ha := wire_offset he
  have hv := wire_valid (i:=j/64) (by omega)
  have hx : lowReadRun.res.obligs s := by
    simp only [Result.obligs,lowReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      hb,show (3#64).toNat%64=3 by rfl,ha,show 0#64 = (0 : Word) from rfl,add_zero,hv]
  have hu := symRun_reloc lowReadRun rfl lowRead_at s hp hx
  have hz : (s.getReg .x11 + 18446744073709551552#64) &&& 63#64 = 0#64 ↔ j%64=0 := by
    rw [BitVec.toNat_eq,mod64 he];rfl
  refine ⟨_,hu,?_,he,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,lowReadRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,
      hz,firstMixPC]
    split <;> rfl
  · simp only [SymState.toState_getReg,lowReadRun.res,RegFile.get,E.eval,BinOp.eval,hb,
      show (3#64).toNat%64=3 by rfl,ha]
  · simp only [SymState.toState_getReg,lowReadRun.res,RegFile.get,E.eval,BinOp.eval,hb,
      show (3#64).toNat%64=3 by rfl,ha,show 0#64 = (0 : Word) by rfl]
    exact hw _ (by omega)


theorem low_half {s : MachineState} {n j : ℕ} (hj : j < 20002) (hp : s.pc = 0x1a50)
    (hb : s.getReg .x18 = wireBase) (ho : (s.getReg .x11).toNat = j+64) (hw : WireCopy s n) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 13 ∧ u.pc = 0x1a84 ∧
      u.getReg .x15 = slice n j ∧ RegsPreserved wireTemps s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,pv,rv,av,lv,gv,mv⟩ := low_read hj hp hb ho hw
  by_cases hz : j%64 = 0
  · exact ⟨_,7,hv,by decide,pv.trans (if_pos hz),lv.trans (wire_aligned hz n),gv,mv⟩
  have he : v.getReg .x17 + 8#64 = wireCell (j/64+1) := by
    rw [av,wireCell,cell_next];rfl
  have hh : v.getMem (wireCell (j/64+1)) = limbAt n (j/64+1) :=
    (congrFun mv _).trans (hw _ (by omega))
  have hs : lowMixRun.res.obligs v := by
    simp only [Result.obligs,lowMixRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,he]
    exact wire_valid (by omega)
  have hu := symRun_reloc lowMixRun rfl lowMix_at v (pv.trans (if_neg hz)) hs
  refine ⟨_,13,hv.trans hu,le_rfl,rfl,?_,gv.trans (SymState.regsPreserved
    (clob:=wireTemps) rfl _ _) (fun _ g => g) (fun _ g => g),mv⟩
  simp only [SymState.toState_getReg,lowMixRun.res,RegFile.get,E.eval,BinOp.eval,he,hh,lv,
    show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,BitVec.xor_allOnes]
  exact wire_join rv n

def upperTemps : List Reg := [.x5,.x16,.x17]

theorem high_read {s : MachineState} {n j : ℕ} (hj : j < 20066) (hp : s.pc = 0x1a84)
    (hb : s.getReg .x18 = wireBase) (ho : (s.getReg .x11).toNat = j) (hw : WireCopy s n) :
    ∃ u, Steps verifyImage s 6 6 u ∧ u.pc = secondMixPC j ∧
      u.getReg .x17 = wireCell (j/64) ∧ u.getReg .x16 = limbAt n (j/64) ∧
      RegsPreserved upperTemps s u ∧ u.mem = s.mem := by
  have ha := wire_offset ho
  have hv := wire_valid (i:=j/64) (by omega)
  have hx : highReadRun.res.obligs s := by
    simp only [Result.obligs,highReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      hb,show (3#64).toNat%64=3 by rfl,ha,show 0#64 = (0 : Word) from rfl,add_zero,hv]
  have hu := symRun_reloc highReadRun rfl highRead_at s hp hx
  have hz : s.getReg .x11 &&& 63#64 = 0#64 ↔ j%64=0 := by
    rw [BitVec.toNat_eq,mod64 ho];rfl
  refine ⟨_,hu,?_,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,highReadRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,
      hz,secondMixPC]
    split <;> rfl
  · simp only [SymState.toState_getReg,highReadRun.res,RegFile.get,E.eval,BinOp.eval,hb,
      show (3#64).toNat%64=3 by rfl,ha]
  · simp only [SymState.toState_getReg,highReadRun.res,RegFile.get,E.eval,BinOp.eval,hb,
      show (3#64).toNat%64=3 by rfl,ha,show 0#64 = (0 : Word) by rfl]
    exact hw _ (by omega)

theorem high_half {s : MachineState} {n j : ℕ} (hj : j < 20066) (hp : s.pc = 0x1a84)
    (hb : s.getReg .x18 = wireBase) (ho : (s.getReg .x11).toNat = j) (hw : WireCopy s n) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 13 ∧ u.pc = 0x1a10 ∧
      u.getReg .x16 = slice n j ∧ RegsPreserved upperTemps s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,pv,av,lv,gv,mv⟩ := high_read hj hp hb ho hw
  by_cases hz : j%64 = 0
  · exact ⟨_,6,hv,by decide,pv.trans (if_pos hz),lv.trans (wire_aligned hz n),gv,mv⟩
  have he : v.getReg .x17 + 8#64 = wireCell (j/64+1) := by
    rw [av,wireCell,cell_next];rfl
  have hh : v.getMem (wireCell (j/64+1)) = limbAt n (j/64+1) :=
    (congrFun mv _).trans (hw _ (by omega))
  have hs : highMixRun.res.obligs v := by
    simp only [Result.obligs,highMixRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,he]
    exact wire_valid (by omega)
  have hu := symRun_reloc highMixRun rfl highMix_at v (pv.trans (if_neg hz)) hs
  refine ⟨_,13,hv.trans hu,le_rfl,rfl,?_,gv.trans (SymState.regsPreserved
    (clob:=upperTemps) rfl _ _) (fun _ g => g) (fun _ g => g),mv⟩
  simp only [SymState.toState_getReg,highMixRun.res,RegFile.get,E.eval,BinOp.eval,he,hh,lv,
    show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,BitVec.xor_allOnes]
  exact wire_join (j:=j) (a:=v.getReg .x11) (by rw [gv _ (by decide),ho]) n

theorem low_part (n i : ℕ) : slice n (lowOff i) = lo64 (headLow n i) := by
  rw [slice,BitVec.toNat_eq,lo_nat,lo_nat,headLow,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 64 ≤ 121))];rfl

theorem high_part (n i : ℕ) :
    (slice n (lowOff i+64) <<< 7) >>> 7 = hi64 (headLow n i) := by
  rw [← slice_add,slice,BitVec.toNat_eq,hi_nat,headLow,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,lo_nat,lowOff]
  omega

def readRegs : List Reg := [.x5,.x14,.x15,.x16,.x17]

structure LowRead (s : MachineState) (n i : ℕ) : Prop extends LowRegs s i where
  pc : s.pc = 0x1a10
  bias : s.getReg .x14 = headBias i
  low : s.getReg .x15 = lo64 (headLow n i)
  high : (s.getReg .x16 <<< 7) >>> 7 = hi64 (headLow n i)

theorem read_low {s : MachineState} {n i : ℕ} (hi : i < 134) (h : LowRegs s i)
    (hp : s.pc = startLow i) (hw : WireCopy s n) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 29 ∧ LowRead u n i ∧
      RegsPreserved readRegs s u ∧ u.mem = s.mem := by
  have ho : lowOff i < 20002 := by unfold lowOff;omega
  obtain ⟨v,k,hv,hk,pv,bv,gv,mv⟩ := pick_low hi h hp
  have cv : WireCopy v n := fun j hj => (congrFun mv _).trans (hw j hj)
  obtain ⟨t,a,ht,ha,pt,lt,gt,mt⟩ := low_half ho pv ((gv _ (by decide)).trans h.base)
    (by rw [gv _ (by decide),h.offset]) cv
  have g : RegsPreserved readRegs s t := gv.trans gt (by simp [readRegs])
    (by simp [readRegs,wireTemps])
  have ct : WireCopy t n := fun j hj => (congrFun mt _).trans (cv j hj)
  obtain ⟨u,b,hu,hb,pu,ru,gu,mu⟩ := high_half (j:=lowOff i+64) (by omega) pt
    ((g _ (by decide)).trans h.base) (by rw [g _ (by decide),h.offset]) ct
  have ge : RegsPreserved readRegs s u := g.trans gu (fun _ e => e) (by simp [readRegs,upperTemps])
  refine ⟨_,_,(hv.trans ht).trans hu,by omega,
    ⟨⟨(ge _ (by decide)).trans h.base,(ge _ (by decide)).trans h.first,
      (ge _ (by decide)).trans h.idx,?_,(ge _ (by decide)).trans h.split,
      (ge _ (by decide)).trans h.stop⟩,pu,?_,?_,?_⟩,ge,(mu.trans mt).trans mv⟩
  · rw [ge _ (by decide),h.offset]
  · rw [gu _ (by decide),gt _ (by decide),bv]
  · rw [gu _ (by decide),lt,low_part]
  · rw [ru,high_part]

def lowWrite (s : MachineState) (n i : ℕ) (a : Word) :=
  if a = headAddr i + 16#64 then 0 else
  if a = headAddr i + 8#64 then hi64 (headLow n i) else
  if a = headAddr i then lo64 (headLow n i) else s.getMem a

def lowTemps : List Reg := [.x5,.x10,.x11,.x14,.x15,.x16,.x17]

theorem low_store {s : MachineState} {n i : ℕ} (hi : i < 134) (h : LowRead s n i) :
    ∃ u, Steps verifyImage s 13 13 u ∧ u.pc = startLow (i+1) ∧ LowRegs u (i+1) ∧
      RegsPreserved lowTemps s u ∧ ∀ a, u.getMem a = lowWrite s n i a := by
  have ha := head_address (i:=i) (by omega)
  unfold scaled at ha
  have hv (x : Word) (hx : x.toNat < 24) (he : x.toNat % 8 = 0) :=
    head_valid (i:=i) (by omega) x hx he
  have ho : lowStoreRun.res.obligs s := by
    simp only [Result.obligs,lowStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.idx,h.first,h.bias,show (5#64).toNat%64=5 by rfl,show (3#64).toNat%64=3 by rfl,ha,
      hv 0#64 (by decide) (by decide),hv 8#64 (by decide) (by decide),
      hv 16#64 (by decide) (by decide),and_self]
  have hu := symRun_reloc lowStoreRun rfl lowStore_at s h.pc ho
  have hn : s.getReg .x10 + 1#64 = BitVec.ofNat 64 (i+1) := by rw [h.idx];exact bv_ofNat_add ..
  have he : s.getReg .x10+1#64 = s.getReg .x13 ↔ i+1=134 := by
    rw [hn,h.stop,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  refine ⟨_,hu,?_,⟨h.base,h.first,hn,?_,h.split,h.stop⟩,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [SymState.toState_pc,lowStoreRun.res,E.eval,BinOp.eval,CmpOp.eval,
      beq_iff_eq,he,startLow]
    split <;> rfl
  · change (s.getReg .x11+121#64).toNat = _
    rw [BitVec.toNat_add,h.offset,show (121#64).toNat=121 by rfl];unfold lowOff;omega
  · intro a
    simp only [SymState.toState_getMem,lowStoreRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.idx,h.first,h.bias,show (5#64).toNat%64=5 by rfl,show (3#64).toNat%64=3 by rfl,ha,
      show (7#64).toNat%64=7 by rfl,h.high,h.low,show 0#64 = (0 : Word) by rfl,add_zero,lowWrite]


def LowData (s : MachineState) (n i : ℕ) := ∀ j, j < i → lowPair s n j

theorem low_next {s u : MachineState} {n i : ℕ} (hi : i < 134) (hd : LowData s n i)
    (hm : ∀ a, u.getMem a = lowWrite s n i a) : LowData u n (i+1) ∧ sameHead s u := by
  have hk : i < 166 := by omega
  constructor
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · have he (a : Word) (ha : a.toNat < 24) :
          u.getMem (headAddr j+a) = s.getMem (headAddr j+a) := by
        have hn (b : Word) (hb : b.toNat < 24) := head_ne (i:=j) (j:=i) (by omega) hk lt.ne ha hb
        have hz : headAddr j+a ≠ headAddr i := by simpa using hn 0 (by decide)
        rw [hm,lowWrite,if_neg (hn _ (by decide)),if_neg (hn _ (by decide)),if_neg hz]
      have hz : u.getMem (headAddr j) = s.getMem (headAddr j) := by simpa using he 0 (by decide)
      rw [lowPair,hz,he _ (by decide)]
      exact hd j lt
    · have he (a : Word) : a ≠ a + 16#64 ∧ a ≠ a + 8#64 ∧ a + 8#64 ≠ a + 16#64 := by
        simp only [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,show (8#64).toNat = 8 by rfl,
          show (16#64).toNat = 16 by rfl]
        have := a.isLt;omega
      obtain ⟨e,f,g⟩ := he (headAddr j)
      simp only [lowPair,hm,lowWrite,if_neg e,if_neg f,if_neg g,↓reduceIte,and_self]
  · intro a ha
    have hn (b : Word) (hb : b.toNat < 24) : a ≠ headAddr i+b :=
      fun e => head_keep hk b hb (e ▸ ha)
    have hz : a ≠ headAddr i := by simpa using hn 0 (by decide)
    rw [hm,lowWrite,if_neg (hn _ (by decide)),if_neg (hn _ (by decide)),if_neg hz]

structure LowState (s : MachineState) (n i : ℕ) : Prop extends LowRegs s i where
  pc : s.pc = startLow i
  wire : WireCopy s n
  done : LowData s n i

theorem low_step {s : MachineState} {n i : ℕ} (hi : i < 134) (h : LowState s n i) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 42 ∧ LowState u n (i+1) ∧
      RegsPreserved lowTemps s u ∧ sameHead s u := by
  obtain ⟨v,k,hv,hk,cv,gv,mv⟩ := read_low hi h.toLowRegs h.pc h.wire
  obtain ⟨u,hu,pu,cu,gu,mu⟩ := low_store hi cv
  have hm (a : Word) : u.getMem a = lowWrite s n i a := by
    rw [mu];simp only [lowWrite,MachineState.getMem,mv]
  obtain ⟨hd,he⟩ := low_next hi h.done hm
  refine ⟨_,_,hv.trans hu,by omega,⟨cu,pu,?_,hd⟩,gv.trans gu
    (by simp [readRegs,lowTemps]) (fun _ e => e),he⟩
  intro j hj
  rw [he _ (Or.inr (Or.inr (by rw [wire_cell hj.le];omega))),h.wire _ hj]

theorem low_loop {s : MachineState} {n : ℕ} (h : LowState s n 0) (i : ℕ) (hi : i ≤ 134) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 42*i ∧ LowState u n i ∧
      RegsPreserved lowTemps s u ∧ sameHead s u := by
  induction i with
  | zero => exact ⟨s,0,.refl _,le_rfl,h,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,k,hv,hk,cv,gv,mv⟩ := ih (by omega)
    obtain ⟨u,a,hu,ha,cu,gu,mu⟩ := low_step hi cv
    exact ⟨_,_,hv.trans hu,by omega,cu,gv.trans gu (fun _ e => e) (fun _ e => e),
      fun x hx => (mu x hx).trans (mv x hx)⟩

structure BeforeLow (s : MachineState) (sig : Sig) : Prop extends LowState s sig.toNat 0 where
  frame : UnpackFrame s
  tables : UnpackTables s

theorem all_lower {s : MachineState} {sig : Sig} (h : BeforeLow s sig) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 5628 ∧ BeforeTail u sig ∧ sameHead s u := by
  obtain ⟨u,k,hu,hk,cu,gu,mu⟩ := low_loop h.toLowState 134 le_rfl
  refine ⟨_,_,hu,hk,⟨cu.pc,⟨(gu _ (by decide)).trans h.frame.sp,(gu _ (by decide)).trans h.frame.fp,
    ?_,?_,?_⟩,⟨cu.first,cu.base⟩,cu.wire,?_,cu.done⟩,mu⟩
  · rw [mu _ (by unfold keepHead;decide),h.frame.link]
  · rw [mu _ (by unfold keepHead;decide),h.frame.saved]
  · rw [mu _ (by unfold keepHead;decide),h.frame.outer]
  · intro a ha
    rw [mu _ (by unfold keepHead;omega),h.tables _ ha]

theorem unpack_low {s : MachineState} {sig : Sig} (h : BeforeLow s sig) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 31802 ∧ c ≤ 45866 ∧ u.pc = 0x10dc ∧
      Frame .verify u ∧ u.getReg .x8 = 16320800 ∧ (u.getReg .x10 ≠ 0 ↔ sig.toNat < layout.size) ∧
      WideData u sig.toNat 8 ∧ HeadData u sig.toNat 166 ∧
      ∀ a, initialFields a → offWork a → u.getMem a = s.getMem a := by
  obtain ⟨v,a,hv,ha,cv,mv⟩ := all_lower h
  obtain ⟨u,k,c,hu,hk,hc,pu,fu,gu,zu,dw,dh,mu⟩ := unpack_tail cv
  refine ⟨_,_,_,hv.trans hu,by omega,by omega,pu,fu,gu,zu,dw,dh,?_⟩
  intro x hx hy
  rw [mu x hx hy,mv x (by unfold initialFields at hx;unfold keepHead;omega)]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 9 instructions, 9 ordinary cycles. -/
def streamLoopCode : List (BitVec 32) := [
  0xff853683#32, 0x00053703#32, 0x0396d693#32, 0x00771713#32, 0x00d766b3#32,
  0x00d5b023#32, 0x00858593#32, 0x00850513#32, 0xfec590e3#32]

shrincs_block streamLoopRun := symRun {noAlias := true} streamLoopCode 0x1000#64 9

theorem streamLoop_at : CodeAt verifyImage 0x19b0#64 streamLoopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def streamFinalCode : List (BitVec 32) := [
  0x000115b7#32, 0x2485b603#32, 0x00000513#32, 0x02d61613#32, 0x02d65613#32,
  0x24c5b423#32, 0x000015b7#32, 0xf0c5859b#32, 0x03100613#32, 0x000104b7#32,
  0x01048493#32, 0x00011937#32, 0x29890913#32, 0x08600693#32, 0x0380006f#32]

shrincs_block streamFinalRun := symRun {noAlias := true} streamFinalCode 0x1000#64 15

theorem streamFinal_at : CodeAt verifyImage 0x19d4#64 streamFinalCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def wireStream (n : ℕ) := n / 2^121 % 2^3667
def streamPC (i : ℕ) : Word := if i=58 then 0x19d4 else 0x19b0
def streamPtr (i : ℕ) := cell streamBase i
def offStream (a : Word) := a.toNat < 69760 ∨ 70224 ≤ a.toNat
def keepStream (s u : MachineState) := ∀ a, offStream a → u.getMem a = s.getMem a

theorem stream_room : room streamBase 62 := by unfold room;decide
theorem stream_addr {i : ℕ} (hi : i ≤ 62) :
    (streamPtr i).toNat = 69760 + 8*i := cell_nat stream_room hi

theorem stream_join (n i : ℕ) :
    (limbAt n (i+2) <<< 7) ||| (limbAt n (i+1) >>> 57) = limbAt (n/2^121) i := by
  have hh : limbAt n (i+2) = hi64 (chunk n (i+1)) := by rw [limbAt,chunk_next];rfl
  rw [hh,limbAt,show 7 = 64-57 by rfl,join_slice _ _ (by decide),chunk,slice_add,
    limbAt,chunk,Nat.div_div_eq_div_mul,← pow_add]
  change slice n _ = slice n _
  congr 1;omega

structure StreamState (s : MachineState) (n i : ℕ) : Prop where
  pc : s.pc = streamPC i
  src : s.getReg .x10 = wireCell (i+2)
  dst : s.getReg .x11 = streamPtr i
  limit : s.getReg .x12 = streamPtr 58
  frame : UnpackFrame s
  copy : WireCopy s n
  done : ∀ j, j < i → s.getMem (streamPtr j) = limbAt (n/2^121) j

theorem keepStream.frame {s u : MachineState} (hm : keepStream s u) (h : UnpackFrame s)
    (hs : u.getReg .x2 = s.getReg .x2) (hf : u.getReg .x8 = s.getReg .x8) : UnpackFrame u :=
  ⟨hs.trans h.sp,hf.trans h.fp,(hm _ (Or.inr (by decide))).trans h.link,
    (hm _ (Or.inr (by decide))).trans h.saved,(hm _ (Or.inr (by decide))).trans h.outer⟩

theorem keepStream.wire {s u : MachineState} {n : ℕ} (hm : keepStream s u)
    (h : WireCopy s n) : WireCopy u n := by
  intro i hi
  rw [hm _ (Or.inr (by rw [wire_cell hi.le];omega)),h _ hi]

theorem stream_step {s : MachineState} {n i : ℕ} (hi : i < 58) (h : StreamState s n i) :
    ∃ u, Steps verifyImage s 9 9 u ∧ StreamState u n (i+1) ∧ keepStream s u := by
  have he : wireCell (i+2) + 18446744073709551608#64 = wireCell (i+1) := cell_prev _ _
  have hl := wire_valid (i:=i+1) (by omega)
  have hr := wire_valid (i:=i+2) (by omega)
  have hd : accessValid (streamPtr i) 8 = true := source_valid i (by omega)
  have ho : streamLoopRun.res.obligs s := by
    simp only [Result.obligs,streamLoopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.src,h.dst,
      he,show 0#64 = (0 : Word) by rfl,add_zero,hl,hr,hd,and_self]
  have hu := symRun_reloc streamLoopRun rfl streamLoop_at s (h.pc.trans (if_neg hi.ne)) ho
  let u := streamLoopRun.res.st.toState s (streamPC (i+1))
  have pc : E.eval s streamLoopRun.res.pc + (0x19b0#64 - 0x1000#64) = streamPC (i+1) := by
    have hn : s.getReg .x11 + 8#64 = s.getReg .x12 ↔ i+1 = 58 := by
      rw [h.dst,h.limit,streamPtr,cell_next]
      change streamPtr (i+1) = streamPtr 58 ↔ _
      rw [BitVec.toNat_eq,stream_addr (by omega),stream_addr (by decide)];omega
    simp only [streamLoopRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,hn,streamPC]
    by_cases e : i+1 = 58
    · rw [if_neg (not_not.mpr e),if_pos e];rfl
    · rw [if_pos e,if_neg e];rfl
  rw [pc] at hu
  have hm (a : Word) : u.getMem a =
      if a = streamPtr i then limbAt (n/2^121) i else s.getMem a := by
    simp only [u,SymState.toState_getMem,streamLoopRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.src,h.dst,he,show 0#64 = (0 : Word) by rfl,add_zero,h.copy (i+1) (by omega),
      h.copy (i+2) (by omega),show (7#64).toNat%64=7 by rfl,show (57#64).toNat%64=57 by rfl,
      stream_join]
  have hg : keepStream s u := by
    intro a ha
    rw [hm,if_neg]
    intro eq
    unfold offStream at ha
    rw [eq,stream_addr (by omega)] at ha;omega
  refine ⟨u,hu,⟨rfl,?_,?_,h.limit,hg.frame h.frame rfl rfl,hg.wire h.copy,?_⟩,hg⟩
  · change s.getReg .x10+8#64 = _
    rw [h.src,wireCell,cell_next];rfl
  · change s.getReg .x11+8#64 = _
    rw [h.dst,streamPtr,cell_next];rfl
  · intro j hj
    rw [hm]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [if_neg (show streamPtr j ≠ streamPtr i from cell_ne stream_room (by omega : j ≤ 62) (by omega : i ≤ 62) lt.ne),h.done j lt]
    · rw [if_pos rfl]


theorem stream_loop {s : MachineState} {n : ℕ} (h : StreamState s n 0)
    (i : ℕ) (hi : i ≤ 58) :
    ∃ u, Steps verifyImage s (9*i) (9*i) u ∧ StreamState u n i ∧ keepStream s u := by
  induction i with
  | zero => exact ⟨s,.refl _,h,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,mv⟩ := ih (by omega)
    obtain ⟨u,hu,cu,mu⟩ := stream_step hi cv
    exact ⟨_,(hv.trans hu).of_eq (by omega) (by omega),cu,
      fun a ha => (mu a ha).trans (mv a ha)⟩

set_option exponentiation.threshold 5000
theorem stream_full (n i : ℕ) (hi : i < 57) :
    limbAt (n/2^121) i = limbAt (wireStream n) i := by
  have h : (2:ℕ)^3667 = 2^(64*i)*2^(3667-64*i) := by rw [← pow_add];congr 1;omega
  rw [limbAt,limbAt,BitVec.toNat_eq,lo_nat,lo_nat,wireStream,chunk,chunk,h,
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

theorem stream_last (n : ℕ) :
    (limbAt (n/2^121) 57 <<< 45) >>> 45 = limbAt (wireStream n) 57 := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,limbAt,limbAt,lo_nat,lo_nat,chunk,chunk,wireStream,
    show (2:ℕ)^3667 = 2^(64*57)*2^19 by rw [← pow_add],Nat.mod_mul_right_div_self]
  generalize n/2^121/2^(64*57) = x
  omega

theorem stream_ext (n i : ℕ) (hi : 58 ≤ i) : limbAt (wireStream n) i = 0 := by
  exact zero_limb (k:=58) (lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2^3667))
    (by decide +kernel)) hi

def StreamWords (s : MachineState) (n : ℕ) :=
  ∀ j, j < 62 → s.getMem (streamPtr j) = limbAt (wireStream n) j

def zeroExt (s : MachineState) :=
  ∀ j, 58 ≤ j → j < 62 → s.getMem (streamPtr j) = 0

theorem stream_finish {s : MachineState} {n : ℕ} (h : StreamState s n 58)
    (hz : zeroExt s) :
    ∃ u, Steps verifyImage s 15 15 u ∧ LowState u n 0 ∧ UnpackFrame u ∧
      StreamWords u n ∧ keepStream s u := by
  have ho : streamFinalRun.res.obligs s := by
    simp only [Result.obligs,streamFinalRun.res,Oblig.all]
  let u := streamFinalRun.res.st.toState s 0x1a44
  have hu : Steps verifyImage s 15 15 u :=
    symRun_reloc streamFinalRun rfl streamFinal_at s h.pc ho
  have hm (a : Word) : u.getMem a = if a = streamPtr 57 then
      limbAt (wireStream n) 57 else s.getMem a := by
    rw [← stream_last,← h.done _ (by decide)]
    simp only [u,SymState.toState_getMem,streamFinalRun.res,memEval,Addr.eval,E.eval]
    rfl
  have hg : keepStream s u := by
    intro a ha
    rw [hm,if_neg (by intro e;subst a;exact absurd ha (by unfold offStream;decide))]
  refine ⟨u,hu,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,hg.wire h.copy,fun i hi =>
    False.elim (by omega)⟩,hg.frame h.frame rfl rfl,?_,hg⟩
  intro j hj
  rw [hm]
  by_cases he : j = 57
  · subst j;rw [if_pos rfl]
  rw [if_neg (show streamPtr j ≠ streamPtr 57 from cell_ne stream_room hj.le (by decide) he)]
  by_cases hl : j < 57
  · rw [h.done j (by omega),stream_full _ _ hl]
  · rw [hz j (by omega) hj,stream_ext _ _ (by omega)]


structure StreamStart (s : MachineState) (sig : Sig) : Prop extends StreamState s sig.toNat 0 where
  pad : zeroExt s
  tables : UnpackTables s

theorem read_stream {s : MachineState} {sig : Sig} (h : StreamStart s sig) :
    ∃ u, Steps verifyImage s 537 537 u ∧ BeforeLow u sig ∧
      StreamWords u sig.toNat ∧ keepStream s u := by
  obtain ⟨v,hv,cv,mv⟩ := stream_loop h.toStreamState 58 le_rfl
  have hp : zeroExt v := by
    intro j hj hk
    rw [mv _ (Or.inr (by rw [stream_addr hk.le];omega)),h.pad _ hj hk]
  obtain ⟨u,hu,cu,fu,xu,mu⟩ := stream_finish cv hp
  have hm : keepStream s u := fun a ha => (mu a ha).trans (mv a ha)
  exact ⟨_,hv.trans hu,⟨cu,fu,fun a ha => (hm a (Or.inr (by omega))).trans (h.tables a ha)⟩,xu,hm⟩

structure RawDigits (s : MachineState) (sig : Sig) : Prop where
  pc : s.pc = 0x10dc
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  valid : s.getReg .x10 ≠ 0 ↔ sig.toNat < layout.size
  wide : WideData s sig.toNat 8
  heads : HeadData s sig.toNat 166
  path : StreamWords s sig.toNat
  tables : UnpackTables s

def fixedData (a : Word) := a.toNat < 65552 ∨ 70224 ≤ a.toNat ∧ a.toNat < 16319952

theorem from_stream {s : MachineState} {sig : Sig} (h : StreamStart s sig) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 32339 ∧ c ≤ 46403 ∧ RawDigits u sig ∧
      ∀ a, fixedData a → u.getMem a = s.getMem a := by
  obtain ⟨v,hv,cv,xv,mv⟩ := read_stream h
  obtain ⟨u,k,c,hu,hk,hc,pu,fu,gu,zu,dw,dh,mu⟩ := unpack_low cv
  refine ⟨_,_,_,hv.trans hu,by omega,by omega,⟨pu,fu,gu,zu,dw,dh,?_,?_⟩,?_⟩
  · intro i hi
    have ha := stream_addr hi.le
    rw [mu _ (by unfold initialFields;omega) (by unfold offWork;omega),xv _ hi]
  · intro a ha
    rw [mu _ (by unfold initialFields;omega) (by unfold offWork;omega),cv.tables _ ha]
  · intro a ha
    unfold fixedData at ha
    rw [mu _ (by unfold initialFields;omega) (by unfold offWork;omega),mv _ (by unfold offStream;omega)]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 28 instructions, 28 ordinary cycles. -/
def unpackHeaderCode : List (BitVec 32) := [
  0x0185d513#32, 0x02869713#32, 0x00a76733#32, 0x02859593#32, 0x0285d593#32,
  0x0076d793#32, 0x03000837#32, 0x0107f7b3#32, 0x02675713#32, 0x01a51513#32,
  0x00b56533#32, 0x00f56533#32, 0x00269593#32, 0x07f00793#32, 0x01a79793#32,
  0x00f5f5b3#32, 0x00b765b3#32, 0x00010737#32, 0x00b73423#32, 0x00a73023#32,
  0x00769693#32, 0x0286d693#32, 0x00011537#32, 0x28d53823#32, 0x01060513#32,
  0x000115b7#32, 0x08058593#32, 0x1d058613#32]

shrincs_block unpackHeaderRun := symRun {noAlias := true} unpackHeaderCode 0x1000#64 28

theorem unpackHeader_at : CodeAt verifyImage 0x1940#64 unpackHeaderCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def nonceLow (x y : Word) :=
  (((x >>> 24) <<< 26) ||| ((x <<< 40) >>> 40)) ||| ((y >>> 7) &&& 0x3000000#64)
def nonceHigh (x y : Word) :=
  (((y <<< 40) ||| (x >>> 24)) >>> 38) ||| ((y <<< 2) &&& (127#64 <<< 26))
def nonceCtr (y : Word) := (y <<< 7) >>> 40

theorem shift_select (w v : Word) (k : ℕ) :
    w &&& (v <<< k) = ((w >>> k) &&& v) <<< k := by
  rw [BitVec.shiftLeft_and_distrib,BitVec.shiftLeft_ushiftRight,BitVec.and_assoc,
    BitVec.allOnes_shiftLeft_and_shiftLeft]

theorem nonce_low_value (x y : Word) :
    (nonceLow x y).toNat = x.toNat % 2^24 + (y.toNat / 2^31 % 4) * 2^24 +
      (x.toNat / 2^24 % 2^38) * 2^26 := by
  let w := ((y >>> 7) >>> 24) &&& 3#64
  have hw : w.toNat = y.toNat / 2^31 % 4 := by
    rw [show w = ((y >>> 7) >>> 24) &&& 3#64 from rfl,BitVec.toNat_and,
      show (3#64).toNat = 2^2-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    omega
  have he : (y >>> 7) &&& 0x3000000#64 = w <<< 24 := shift_select _ 3#64 24
  have hl : ((x <<< 40) >>> 40).toNat = x.toNat % 2^24 :=
    bv_shl_shr_toNat x 40 (by decide)
  have hm : (((x <<< 40) >>> 40) ||| (w <<< 24)).toNat =
      x.toNat % 2^24 + (y.toNat / 2^31 % 4) * 2^24 := by
    rw [concatenate _ _ 24 40 rfl (by rw [hl];omega),hw,hl,Nat.mod_eq_of_lt (show y.toNat / 2^31 % 4 < 2^40 by omega)]
  rw [nonceLow,he,BitVec.or_assoc,BitVec.or_comm,concatenate _ _ 26 38 rfl (by rw [hm];omega),
    hm,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem nonce_high_value (x y : Word) :
    (nonceHigh x y).toNat = (x.toNat / 2^24 + (y.toNat % 2^24)*2^40) / 2^38 +
      (y.toNat / 2^24 % 128) * 2^26 := by
  have hl : (x >>> 24).toNat = x.toNat / 2^24 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have h1 := x.isLt
  have h2 : (((y <<< 40) ||| (x >>> 24)) >>> 38).toNat =
      (x.toNat / 2^24 + (y.toNat % 2^24)*2^40) / 2^38 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.or_comm,
      concatenate _ _ 40 24 rfl (by rw [hl];omega),hl]
  have hm : (((y <<< 2) >>> 26) &&& 127#64).toNat = y.toNat / 2^24 % 128 := by
    rw [BitVec.toNat_and,show (127#64).toNat = 2^7-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    omega
  rw [nonceHigh,shift_select,concatenate _ _ 26 38 rfl (by rw [h2];omega),
    h2,hm,Nat.mod_eq_of_lt (show y.toNat / 2^24 % 128 < 2^38 by omega)]

def wireNonce (n : ℕ) :=
  n % 2^24 + 2^24 * (n / 2^95 % 4) + 2^26 * ((n % 2^95) / 2^24)

theorem nonce_value (n : ℕ) :
    (nonceLow (lo64 n) (hi64 n)).toNat +
      (nonceHigh (lo64 n) (hi64 n)).toNat * 2^64 = wireNonce n ∧
    (nonceCtr (hi64 n)).toNat = n / 2^97 % 2^24 := by
  rw [nonce_low_value,nonce_high_value,nonceCtr,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,lo_nat,hi_nat,wireNonce]
  constructor <;> omega


structure BeforeHeader (s : MachineState) (sig : Sig) : Prop where
  pc : s.pc = 0x1940
  frame : UnpackFrame s
  base : s.getReg .x12 = wireBase
  low : s.getReg .x11 = lo64 sig.toNat
  high : s.getReg .x13 = hi64 sig.toNat
  copy : WireCopy s sig.toNat
  pad : zeroExt s
  tables : UnpackTables s

def headerMem (s : MachineState) (n : ℕ) (a : Word) :=
  if a = 70288 then nonceCtr (hi64 n) else
  if a = 65536 then nonceLow (lo64 n) (hi64 n) else
  if a = 65544 then nonceHigh (lo64 n) (hi64 n) else s.getMem a

def sentHeader (s : MachineState) := unpackHeaderRun.res.st.toState s 0x19b0
theorem header_store {s : MachineState} {sig : Sig} (h : BeforeHeader s sig) (a : Word) :
    (sentHeader s).getMem a = headerMem s sig.toNat a := by
  simp only [sentHeader,SymState.toState_getMem,unpackHeaderRun.res,memEval,Addr.eval,E.eval,
    BinOp.eval,h.low,h.high]
  rfl

def offHeader (a : Word) := a.toNat < 65536 ∨ 65552 ≤ a.toNat ∧ a.toNat < 70288 ∨ 70296 ≤ a.toNat
theorem header_keep {s : MachineState} {sig : Sig} (h : BeforeHeader s sig) (a : Word)
    (ha : offHeader a) : (sentHeader s).getMem a = s.getMem a := by
  rw [header_store h,headerMem]
  repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold offHeader;decide))]

theorem header_steps {s : MachineState} {sig : Sig} (h : BeforeHeader s sig) :
    Steps verifyImage s 28 28 (sentHeader s) ∧ StreamStart (sentHeader s) sig := by
  have ho : unpackHeaderRun.res.obligs s := by
    simp only [Result.obligs,unpackHeaderRun.res,Oblig.all]
  have hv := symRun_reloc unpackHeaderRun rfl unpackHeader_at s h.pc ho
  have hm := header_keep h
  refine ⟨hv,⟨⟨rfl,?_,rfl,rfl,⟨h.frame.sp,h.frame.fp,?_,?_,?_⟩,?_,
    fun i hi => False.elim (by omega)⟩,?_,?_⟩⟩
  · change s.getReg .x12 + 16#64 = _
    rw [h.base];rfl
  · rw [hm _ (by unfold offHeader;decide),h.frame.link]
  · rw [hm _ (by unfold offHeader;decide),h.frame.saved]
  · rw [hm _ (by unfold offHeader;decide),h.frame.outer]
  · intro i hi
    rw [hm _ (by unfold offHeader;rw [wire_cell hi.le];omega),h.copy _ hi]
  · intro i hi hk
    rw [hm _ (by unfold offHeader;rw [stream_addr hk.le];omega),h.pad _ hi hk]
  · intro a ha
    rw [hm _ (by unfold offHeader;omega),h.tables _ ha]

structure RawWire (s : MachineState) (sig : Sig) : Prop extends RawDigits s sig where
  nonce : (s.getMem 65536).toNat + (s.getMem 65544).toNat * 2^64 = wireNonce sig.toNat
  ctr : (s.getMem 70288).toNat = sig.toNat / 2^97 % 2^24

def beforeFields (a : Word) := a.toNat < 65536 ∨ 70296 ≤ a.toNat ∧ a.toNat < 16319952

theorem from_header {s : MachineState} {sig : Sig} (h : BeforeHeader s sig) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 32367 ∧ c ≤ 46431 ∧ RawWire u sig ∧
      ∀ a, beforeFields a → u.getMem a = s.getMem a := by
  obtain ⟨hv,cv⟩ := header_steps h
  obtain ⟨u,k,c,hu,hk,hc,cu,mu⟩ := from_stream cv
  refine ⟨_,_,_,hv.trans hu,by omega,by omega,⟨cu,?_,?_⟩,?_⟩
  · rw [mu _ (by unfold fixedData;decide),mu _ (by unfold fixedData;decide),
      header_store h,header_store h]
    exact (nonce_value _).1
  · rw [mu _ (by unfold fixedData;decide),header_store h]
    exact (nonce_value _).2
  · intro a ha
    unfold beforeFields at ha
    rw [mu a (by unfold fixedData;omega),header_keep h a (by unfold offHeader;omega)]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 18 instructions, 18 ordinary cycles. -/
def unpackPushCode : List (BitVec 32) := [
  0xe9010113#32, 0x16113423#32, 0x16813023#32, 0x14913c23#32, 0x15213823#32,
  0x15313423#32, 0x15413023#32, 0x13513c23#32, 0x13613823#32, 0x13713423#32,
  0x13813023#32, 0x11913c23#32, 0x17010413#32, 0x00011537#32, 0x29850513#32,
  0x05000593#32, 0x7ff50613#32, 0x2b960613#32]

shrincs_block unpackPushRun := symRun {noAlias := true} unpackPushCode 0x1000#64 18

theorem unpackPush_at : CodeAt verifyImage 0x18c4#64 unpackPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def copyLoopCode : List (BitVec 32) := [
  0x0005b683#32, 0x00d53023#32, 0x00850513#32, 0x00858593#32, 0xfec518e3#32]

shrincs_block copyLoopRun := symRun {noAlias := true} copyLoopCode 0x1000#64 5

theorem copyLoop_at : CodeAt verifyImage 0x190c#64 copyLoopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def lastCopyCode : List (BitVec 32) := [
  0x00001537#32, 0xb0856503#32, 0x000115b7#32, 0x29858613#32, 0x2985b583#32,
  0x00863683#32, 0x7ff60713#32, 0x2aa73ca3#32]

shrincs_block lastCopyRun := symRun {noAlias := true} lastCopyCode 0x1000#64 8

theorem lastCopy_at : CodeAt verifyImage 0x1920#64 lastCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def sigPtr (i : ℕ) := cell 80 i
theorem sig_room : room 80 344 := by unfold room;decide
theorem sig_addr {i : ℕ} (hi : i ≤ 344) : (sigPtr i).toNat = 80 + 8*i := cell_nat sig_room hi
def copyPC (i : ℕ) : Word := if i = 343 then 0x1920 else 0x190c
def offWire (a : Word) := a.toNat < 70296 ∨ 73048 ≤ a.toNat
def keepWire (s u : MachineState) := ∀ a, offWire a → u.getMem a = s.getMem a

structure CopyState (s : MachineState) (n i : ℕ) : Prop where
  pc : s.pc = copyPC i
  dst : s.getReg .x10 = wireCell i
  src : s.getReg .x11 = sigPtr i
  limit : s.getReg .x12 = wireCell 343
  frame : UnpackFrame s
  input : ∀ j, j < 343 → s.getMem (sigPtr j) = limbAt n j
  done : ∀ j, j < i → s.getMem (wireCell j) = limbAt n j

theorem keepWire.frame {s u : MachineState} (hm : keepWire s u) (h : UnpackFrame s)
    (hs : u.getReg .x2 = s.getReg .x2) (hf : u.getReg .x8 = s.getReg .x8) : UnpackFrame u :=
  ⟨hs.trans h.sp,hf.trans h.fp,(hm _ (Or.inr (by decide))).trans h.link,
    (hm _ (Or.inr (by decide))).trans h.saved,(hm _ (Or.inr (by decide))).trans h.outer⟩

theorem copy_step {s : MachineState} {n i : ℕ} (hi : i < 343) (h : CopyState s n i) :
    ∃ u, Steps verifyImage s 5 5 u ∧ CopyState u n (i+1) ∧ keepWire s u := by
  have hd := wire_valid (i:=i) (by omega)
  have hl : accessValid (sigPtr i) 8 = true := cell_valid sig_room (by omega)
  have ho : copyLoopRun.res.obligs s := by
    simp only [Result.obligs,copyLoopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.src,h.dst,
      show 0#64 = (0 : Word) by rfl,add_zero,hl,hd,and_self]
  have hu := symRun_reloc copyLoopRun rfl copyLoop_at s (h.pc.trans (if_neg hi.ne)) ho
  let u := copyLoopRun.res.st.toState s (copyPC (i+1))
  have pc : E.eval s copyLoopRun.res.pc + (0x190c#64 - 0x1000#64) = copyPC (i+1) := by
    have hn : s.getReg .x10 + 8#64 = s.getReg .x12 ↔ i+1 = 343 := by
      rw [h.dst,h.limit,wireCell,cell_next]
      change wireCell (i+1) = wireCell 343 ↔ _
      rw [BitVec.toNat_eq,wire_cell (by omega),wire_cell (by decide)];omega
    simp only [copyLoopRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,hn,copyPC]
    by_cases e : i+1 = 343
    · rw [if_neg (not_not.mpr e),if_pos e];rfl
    · rw [if_pos e,if_neg e];rfl
  rw [pc] at hu
  have hm (a : Word) : u.getMem a =
      if a = wireCell i then limbAt n i else s.getMem a := by
    simp only [u,SymState.toState_getMem,copyLoopRun.res,memEval,Addr.eval,E.eval,
      h.src,h.dst,show 0#64 = (0 : Word) by rfl,add_zero,h.input i hi]
  have hg : keepWire s u := by
    intro a ha
    rw [hm,if_neg]
    intro eq
    unfold offWire at ha
    rw [eq,wire_cell (by omega)] at ha;omega
  refine ⟨u,hu,⟨rfl,?_,?_,h.limit,hg.frame h.frame rfl rfl,?_,?_⟩,hg⟩
  · change s.getReg .x10+8#64 = _
    rw [h.dst,wireCell,cell_next];rfl
  · change s.getReg .x11+8#64 = _
    rw [h.src,sigPtr,cell_next];rfl
  · intro j hj
    rw [hg _ (Or.inl (by rw [sig_addr (by omega)];omega)),h.input _ hj]
  · intro j hj
    rw [hm]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [if_neg (show wireCell j ≠ wireCell i from cell_ne wire_room (by omega : j ≤ 344)
        (by omega : i ≤ 344) lt.ne),h.done j lt]
    · rw [if_pos rfl]

theorem copy_loop {s : MachineState} {n : ℕ} (h : CopyState s n 0)
    (i : ℕ) (hi : i ≤ 343) :
    ∃ u, Steps verifyImage s (5*i) (5*i) u ∧ CopyState u n i ∧ keepWire s u := by
  induction i with
  | zero => exact ⟨s,.refl _,h,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,mv⟩ := ih (by omega)
    obtain ⟨u,hu,cu,mu⟩ := copy_step hi cv
    exact ⟨_,(hv.trans hu).of_eq (by omega) (by omega),cu,
      fun a ha => (mu a ha).trans (mv a ha)⟩

def lastWord (s : MachineState) := (extractWord32 (s.getMem 2824) 0).zeroExtend 64
def copied (s : MachineState) := lastCopyRun.res.st.toState s 0x1940
theorem copy_store (s : MachineState) (a : Word) : (copied s).getMem a =
    if a = wireCell 343 then lastWord s else s.getMem a := by
  simp only [copied,SymState.toState_getMem,lastCopyRun.res,memEval,Addr.eval,E.eval]
  rfl


structure CopyExtra (s : MachineState) (n : ℕ) : Prop where
  last : lastWord s = limbAt n 343
  pad : zeroExt s
  tables : UnpackTables s

theorem copy_finish {s : MachineState} {sig : Sig} (h : CopyState s sig.toNat 343)
    (ex : CopyExtra s sig.toNat) :
    Steps verifyImage s 8 8 (copied s) ∧ BeforeHeader (copied s) sig ∧ keepWire s (copied s) := by
  have ho : lastCopyRun.res.obligs s := by
    simp only [Result.obligs,lastCopyRun.res,Oblig.all]
  have hu := symRun_reloc lastCopyRun rfl lastCopy_at s h.pc ho
  have hg : keepWire s (copied s) := by
    intro a ha
    rw [copy_store,if_neg]
    intro eq
    rw [eq] at ha
    exact absurd ha (by unfold offWire;decide)
  refine ⟨hu,⟨rfl,hg.frame h.frame rfl rfl,rfl,?_,?_,?_,?_,?_⟩,hg⟩
  · change s.getMem (wireCell 0) = _
    have h0 := h.done 0 (by decide)
    simp only [limbAt,chunk,Nat.mul_zero,pow_zero,Nat.div_one] at h0
    exact h0
  · exact h.done 1 (by decide)
  · intro i hi
    rw [copy_store]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · rw [if_neg (show wireCell i ≠ wireCell 343 from cell_ne wire_room hi.le
        (by decide : 343 ≤ 344) lt.ne),h.done i lt]
    · rw [if_pos rfl,ex.last]
  · intro i hi hk
    rw [hg _ (Or.inl (by rw [stream_addr hk.le];omega)),ex.pad _ hi hk]
  · intro a ha
    rw [hg _ (Or.inr (by omega)),ex.tables _ ha]

def pushed (s : MachineState) := unpackPushRun.res.st.toState s 0x190c
def offPush (a : Word) := a.toNat < 16319968 ∨ 16320336 ≤ a.toNat
def keepPush (s u : MachineState) := ∀ a, offPush a → u.getMem a = s.getMem a


theorem pushed_keep {s : MachineState} (hs : s.getReg .x2 = 16320336) : keepPush s (pushed s) := by
    intro a ha
    simp only [pushed,SymState.toState_getMem,unpackPushRun.res,memEval,Addr.eval,E.eval,hs]
    repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold offPush;decide))]

theorem pushed_word {s : MachineState} (hs : s.getReg .x2 = 16320336)
    (a : Word) (ha : a = 16320328 ∨ a = 16320320) :
    (pushed s).getMem a = if a = 16320320 then s.getReg .x8 else s.getReg .x1 := by
  simp only [pushed,SymState.toState_getMem,unpackPushRun.res,memEval,Addr.eval,E.eval,hs]
  iterate 9 rw [if_neg (by rcases ha with rfl|rfl <;> decide)]
  rw [show (16320336:Word) + 18446744073709551600#64 = 16320320 by decide]
  split
  · rfl
  · rw [if_pos ((ha.resolve_right (by assumption)).trans (by decide))]

theorem copy_push {s : MachineState} (hp : s.pc = 0x18c4) (hr : s.getReg .x1 = 0x10dc)
    (hf : s.getReg .x8 = 16320800) (fr : Frame .verify s) :
    Steps verifyImage s 18 18 (pushed s) ∧ UnpackFrame (pushed s) ∧ keepPush s (pushed s) := by
  have hs : s.getReg .x2 = 16320336 := fr.1
  have ho : unpackPushRun.res.obligs s := by
    simp only [Result.obligs,unpackPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    repeat' constructor <;> decide
  have hu := symRun_reloc unpackPushRun rfl unpackPush_at s hp ho
  have hm := pushed_keep hs
  refine ⟨hu,⟨?_,hs,?_,?_,(hm _ (Or.inr (by decide))).trans fr.2⟩,hm⟩
  · simp only [pushed,SymState.toState_getReg,unpackPushRun.res,RegFile.get,E.eval,BinOp.eval,hs]
    decide
  · rw [pushed_word hs _ (Or.inl rfl),if_neg (by decide),hr]
  · rw [pushed_word hs _ (Or.inr rfl),if_pos rfl,hf]


def awayScratch (a : Word) := a.toNat < 65536 ∨ 73048 ≤ a.toNat ∧ a.toNat < 16319952

structure Source (s : MachineState) (sig : Sig) : Prop extends CopyExtra s sig.toNat where
  full : ∀ i, i < 343 → s.getMem (sigPtr i) = limbAt sig.toNat i

theorem from_source {s : MachineState} {sig : Sig} (hp : s.pc = 0x18c4)
    (hr : s.getReg .x1 = 0x10dc) (hf : s.getReg .x8 = 16320800) (fr : Frame .verify s)
    (src : Source s sig) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 34108 ∧ c ≤ 48172 ∧ RawWire u sig ∧
      ∀ a, awayScratch a → u.getMem a = s.getMem a := by
  obtain ⟨hp0,fp0,mp⟩ := copy_push hp hr hf fr
  have p : CopyState (pushed s) sig.toNat 0 := by
    refine ⟨rfl,rfl,rfl,rfl,fp0,?_,fun _ hj => False.elim (by omega)⟩
    intro i hi
    rw [mp _ (Or.inl (by rw [sig_addr (by omega)];omega)),src.full _ hi]
  obtain ⟨v,hv,cv,mv⟩ := copy_loop p 343 le_rfl
  have ex : CopyExtra v sig.toNat := by
    constructor
    · rw [lastWord,mv _ (Or.inl (by decide)),mp _ (Or.inl (by decide))]
      exact src.last
    · intro i hi hk
      rw [mv _ (Or.inl (by rw [stream_addr hk.le];omega)),
        mp _ (Or.inl (by rw [stream_addr hk.le];omega)),src.pad _ hi hk]
    · intro a ha
      rw [mv _ (Or.inr (by omega)),mp _ (Or.inr (by omega)),src.tables _ ha]
  obtain ⟨hw,cw,mw⟩ := copy_finish (sig:=sig) cv ex
  obtain ⟨u,k,c,hu,hk,hc,cu,mu⟩ := from_header cw
  refine ⟨_,_,_,((hp0.trans hv).trans hw).trans hu,by omega,by omega,cu,?_⟩
  intro a ha
  unfold awayScratch at ha
  have ha' : offWire a := by unfold offWire;omega
  rw [mu _ (by unfold beforeFields;omega),mw _ ha',mv _ ha',mp _ (Or.inl (by omega))]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

set_option exponentiation.threshold 24000

theorem loaded_limb {n : ℕ} (v : Bytes n) (i : ℕ) :
    v.extractLsb' (64*i) 64 = limbAt v.toNat i := by
  rw [BitVec.toNat_eq,BitVec.extractLsb',BitVec.toNat_ofNat,limbAt,lo_nat,chunk,Nat.shiftRight_eq_div_pow]

theorem last_limb (s : MachineState) (sig : Sig) :
    lastWord (s.writeBytesAsWords 80 (bytes sig)) = limbAt sig.toNat 343 := by
  rw [← loaded_limb (n:=SZ) sig]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lastWord,extractWord32,BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',hi,decide_true,
    Bool.true_and,Nat.zero_mul,Nat.zero_add]
  by_cases h : i < 32
  · have hb : i / 8 < 8 := by omega
    have hp := getByte_aligned_eq (s.writeBytesAsWords 80 (bytes sig)) 80 (by decide)
      343 (i/8) hb (by change 80 + 8*343 + i/8 < 2^64;omega)
    have e (j : ℕ) : BitVec.ofNat 64 ((80:Word).toNat + j) = 80 + BitVec.ofNat 64 j :=
      (bv_ofNat_add 80 j).symm
    rw [e,getByte_writeBytesAsWords_bytes (n:=SZ) s 80 sig (by decide) (by decide)
      _ (by unfold SZ;omega)] at hp
    have hb' := congrArg (fun w : BitVec 8 => w.getLsbD (i%8)) hp
    rw [extractByte_getLsbD] at hb'
    simp only [BitVec.getLsbD_extractLsb',show i%8 < 8 by omega,decide_true,Bool.true_and,
      show i/8*8+i%8=i by omega,show 8*(8*343+i/8)+i%8=64*343+i by omega] at hb'
    simp only [h,decide_true,Bool.true_and]
    exact hb'.symm
  · rw [BitVec.getLsbD_of_ge sig _ (by unfold SZ;omega)]
    simp [h]

theorem bytes_except {n : ℕ} (s : MachineState) (b : ℕ) (v : Bytes n) (a : Word)
    (hb : b + n + 8 < 2^64) (ha : a.toNat < b ∨ b + n ≤ a.toNat) :
    (s.writeBytesAsWords (BitVec.ofNat 64 b) (bytes v)).getMem a = s.getMem a := by
  refine getMem_writeBytesAsWords_ne _ _ _ _ ?_
  intro i hi e
  have hk : (bytes v).length = n := by simp [bytes]
  rw [e,bv_ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at ha
  omega

theorem read_input {n : ℕ} (s : MachineState) (b : Word) (v : Bytes n)
    (ha : b.toNat % 8 = 0) (hb : b.toNat + n + 8 < 2^64) (i : ℕ) (hi : 8*i+8 ≤ n) :
    (s.writeBytesAsWords b (bytes v)).getMem (cell b i) = v.extractLsb' (64*i) 64 :=
  getMem_of_getByte _ _ v ha (by omega) (getByte_writeBytesAsWords_bytes _ _ v ha hb) i hi

def withMessage (msg : Answer) := Caller.verifier.loaded.writeBytesAsWords (BitVec.ofNat 64 48) (bytes (n:=32) msg)
def withKey (msg : Answer) (pk : PublicKey) := (withMessage msg).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)
def withWire (msg : Answer) (pk : PublicKey) (sig : Sig) :=
  (withKey msg pk).writeBytesAsWords (BitVec.ofNat 64 80) (bytes (n:=SZ) sig)


def loadAt (b : ℕ) (data : List Byte) (xs : List (ℕ × List Byte)) :=
  (xs.foldl (fun state (off,bs) => state.writeBytesAsWords (BitVec.ofNat 64 off) bs)
    (initialMachine.writeBytesAsWords (BitVec.ofNat 64 b) data)).setReg .x2 (BitVec.ofNat 64 b)

theorem load_base (c : Submission) (p : Program) (i : Input c.sizes p) (b : ℕ)
    (h : dataBase (c.image p) = b) :
    initialState c p i = loadAt b (c.image p).data (inputBuffers c.sizes c.layout p i) := by
  subst b
  rfl

theorem load_three (data msg pk sig : List Byte) :
    loadAt 16320816 data [(48,msg),(32,pk),(80,sig)] =
      ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 16320816) data).writeBytesAsWords
        (BitVec.ofNat 64 48) msg).writeBytesAsWords (BitVec.ofNat 64 32) pk).writeBytesAsWords
        (BitVec.ofNat 64 80) sig).setReg .x2 16320816 := rfl

theorem verify_init (msg : Answer) (pk : PublicKey) (sig : Sig) :
    initialState candidate .verify (msg,pk,sig) =
      (withWire msg pk sig).setReg .x2 16320816 := by
  exact (load_base candidate .verify (msg,pk,sig) 16320816 verify_base).trans
    (load_three verifyData (bytes (n:=32) msg) (bytes pk) (bytes (n:=SZ) sig))

theorem after_input (msg : Answer) (pk : PublicKey) (sig : Sig) (a : Word)
    (ha : 2828 ≤ a.toNat) :
    (withWire msg pk sig).getMem a = Caller.verifier.loaded.getMem a := by
  unfold withWire withKey withMessage
  rw [bytes_except (n:=SZ) _ 80 sig a (by decide) (Or.inr (by unfold SZ;omega)),
    bytes_except _ 32 pk a (by decide) (Or.inr (by omega)),
    bytes_except (n:=32) _ 48 msg a (by decide) (Or.inr (by omega))]

theorem input_zero (msg : Answer) (pk : PublicKey) (sig : Sig) (a : Word)
    (ha : 2828 ≤ a.toNat) (hb : a.toNat < 16320816) :
    (withWire msg pk sig).getMem a = 0 := by
  rw [after_input msg pk sig _ ha]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 16320816) verifyData).getMem a = _
  rw [getMem_writeBytesAsWords_ne]
  · rfl
  · intro i hi e
    rw [verifyData_length] at hi
    rw [e,bv_ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hb
    omega

theorem input_key (msg : Answer) (pk : PublicKey) (sig : Sig) :
    PublicKeyAt (withWire msg pk sig) pk := by
  have h (i : ℕ) (hi : i < 2) :
      (withWire msg pk sig).getMem (cell 32 i) = pk.extractLsb' (64*i) 64 := by
    unfold withWire withKey
    rw [bytes_except (n:=SZ) _ 80 sig (cell 32 i) (by decide) (Or.inl (by
      rw [cell_nat (show room 32 2 by unfold room;decide) hi.le]
      change 32+8*i < 80;omega))]
    exact read_input _ 32 pk (by decide) (by decide) i (by omega)
  exact ⟨h 0 (by decide),h 1 (by decide)⟩

theorem input_word (msg : Answer) (pk : PublicKey) (sig : Sig) (i : ℕ) (hi : i < 4) :
    (withWire msg pk sig).getMem (cell 48 i) = limbAt msg.toNat i := by
  have he : (cell 48 i).toNat = 48+8*i :=
    cell_nat (show room 48 4 by unfold room;decide) hi.le
  unfold withWire withKey withMessage
  rw [bytes_except (n:=SZ) _ 80 sig (cell 48 i) (by decide) (Or.inl (by omega)),
    bytes_except _ 32 pk (cell 48 i) (by decide) (Or.inr (by omega)),← loaded_limb (n:=32) msg]
  exact read_input (n:=32) Caller.verifier.loaded 48 msg (by decide) (by decide) i (by omega)

theorem input_message (msg : Answer) (pk : PublicKey) (sig : Sig) :
    Scan.message (withWire msg pk sig) msg := by
  have h := input_word msg pk sig
  let s := withWire msg pk sig
  change (s.getMem (cell 48 0)).toNat + (s.getMem (cell 48 1)).toNat * 2^64 +
    (s.getMem (cell 48 2)).toNat * 2^128 + (s.getMem (cell 48 3)).toNat * 2^192 = _
  unfold s
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  simp only [limbAt,lo_nat,chunk]
  have hl := msg.isLt
  omega


def outsideSetup (a : Word) := a.toNat < 16320336 ∨ 16320816 ≤ a.toNat

def spare (ops : List Instr) (sp : Word) :=
  ∀ (s : MachineState), s.getReg .x2 = sp → ∀ a, outsideSetup a →
    (ops.foldl execInstrBr s).getMem a = s.getMem a

theorem spare_store {ops : List Instr} {sp : Word} {r : Reg} {off : BitVec 12}
    (ha : ¬ outsideSetup (sp + signExtend12 off)) (h : spare ops sp) :
    spare (.SD .x2 r off :: ops) sp := by
  intro s hs a h1
  rw [List.foldl_cons,h (execInstrBr s (.SD .x2 r off)) hs a h1]
  change (if (a == s.getReg .x2 + signExtend12 off) then s.getReg r else s.getMem a) = _
  rw [hs,if_neg (by intro e;exact ha ((beq_iff_eq.mp e) ▸ h1))]

theorem spare_dec {ops : List Instr} {sp : Word} {off : BitVec 12}
    (h : spare ops (sp + signExtend12 off)) :
    spare (.ADDI .x2 .x2 off :: ops) sp := by
  intro s hs a h1
  rw [List.foldl_cons,h (execInstrBr s (.ADDI .x2 .x2 off)) (congrArg (· + signExtend12 off) hs) _ h1]
  rfl

theorem setup_untouched (s : MachineState) (a : Word) (ha : outsideSetup a) :
    (setup .verify s).getMem a = s.getMem a := by
  have h : spare (setupOps .verify) (stack .verify - 16) := by
    rw [setupOps]
    refine spare_dec ?_
    repeat refine spare_store (by unfold outsideSetup;decide) ?_
    intro u hu b hb
    rfl
  exact h (station (bodyPC .verify) (stack .verify - 16) s) rfl a ha

theorem enter_untouched (s : MachineState) (hs : s.getReg .x2 = stack .verify)
    (a : Word) (ha : outsideSetup a) :
    (enter .verify s).getMem a = s.getMem a := by
  have h : spare [.ADDI .x2 .x2 4080,.SD .x2 .x1 8,.SD .x2 .x8 0,
      .ADDI .x8 .x2 16,.AUIPC .x1 0,.JALR .x1 .x1 (callOffset .verify)] (stack .verify) := by
    refine spare_dec ?_
    repeat refine spare_store (by unfold outsideSetup;decide) ?_
    intro u hu b hb
    rfl
  exact h s hs a ha

theorem keep_init {s u : MachineState} (he : s = u.setReg .x2 16320816) (a : Word) :
    s.getMem a = u.getMem a := by subst s;rfl

theorem inner_mem (msg : Answer) (pk : PublicKey) (sig : Sig) (a : Word)
    (ha : outsideSetup a) :
    (innerStart .verify (msg,pk,sig)).getMem a = (withWire msg pk sig).getMem a := by
  rw [innerStart,setup_untouched _ a ha,bodyStart,
    enter_untouched _ (initial_regs .verify _).2 a ha]
  exact keep_init (verify_init msg pk sig) a



theorem source_of_mem {s : MachineState} {msg : Answer} {pk : PublicKey} {sig : Sig}
    (h : ∀ a, outsideSetup a → s.getMem a = (withWire msg pk sig).getMem a) :
    Source s sig := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [lastWord,h _ (Or.inl (by decide))]
    exact last_limb (withKey msg pk) sig
  · intro i hi hk
    have he := stream_addr hk.le
    rw [h _ (Or.inl (by omega)),input_zero _ _ _ _ (by omega) (by omega)]
  · intro a ha
    rw [h _ (Or.inr ha),after_input _ _ _ _ (by omega)]
  · intro i hi
    rw [h _ (Or.inl (by rw [sig_addr (by omega)];omega)),← loaded_limb (n:=SZ) sig]
    exact read_input (n:=SZ) (withKey msg pk) 80 sig (by decide) (by decide) i (by unfold SZ;omega)

structure ReadyWire (s : MachineState) (msg : Answer) (pk : PublicKey) (sig : Sig) :
    Prop extends RawWire s sig where
  key : PublicKeyAt s pk
  message : Scan.message s msg
  slot : s.getMem slotPtr = 0
  off : s.getMem offPtr = 0

theorem ready_of_mem {s : MachineState} {msg : Answer} {pk : PublicKey} {sig : Sig}
    (hw : RawWire s sig)
    (h : ∀ a, awayScratch a → s.getMem a = (withWire msg pk sig).getMem a) :
    ReadyWire s msg pk sig := by
  have hk := input_key msg pk sig
  refine ⟨hw,⟨(h _ (Or.inl (by decide))).trans hk.low,(h _ (Or.inl (by decide))).trans hk.high⟩,?_,?_,?_⟩
  · rw [Scan.message,h 48 (Or.inl (by decide)),h 56 (Or.inl (by decide)),
      h 64 (Or.inl (by decide)),h 72 (Or.inl (by decide))]
    exact input_message msg pk sig
  · rw [h _ (Or.inr (by decide)),input_zero _ _ _ _ (by decide) (by decide)]
  · rw [h _ (Or.inr (by decide)),input_zero _ _ _ _ (by decide) (by decide)]

theorem unpack_native (msg : Message) (pk : PublicKey) (sig : Sig) :
    ∃ u k c, Steps verifyImage (innerStart .verify (msg,pk,sig)) k c u ∧
      k ≤ 34108 ∧ c ≤ 48172 ∧ ReadyWire u msg pk sig := by
  obtain ⟨_,hp,hr,hf,fr⟩ := setup_steps .verify (msg,pk,sig)
  have hm := inner_mem msg pk sig
  obtain ⟨u,k,c,hu,hk,hc,cu,mu⟩ := from_source hp hr hf fr (source_of_mem hm)
  refine ⟨_,_,_,hu,hk,hc,ready_of_mem cu ?_⟩
  intro a ha
  exact (mu a ha).trans (hm a (Or.inl (by unfold awayScratch at ha;omega)))

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- The low digit of the remaining integer in a product encoding. -/
def Packed {α : Type} (n : ℕ) (r : Radix α) (x : α) := n % r.size = (r.pack x).val

theorem Packed.left {α β : Type} {a : Radix α} {b : Radix β}
    {n : ℕ} {x : α × β} (h : Packed n (a.prod b) x) : Packed n a x.1 := by
  change n % (a.size*b.size) = (a.pack x.1).val + a.size * (b.pack x.2).val at h
  unfold Packed
  rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a.size b.size),h,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a.pack x.1).isLt]

theorem Packed.right {α β : Type} {a : Radix α} {b : Radix β}
    {n : ℕ} {x : α × β} (h : Packed n (a.prod b) x) : Packed (n/a.size) b x.2 := by
  change n % (a.size*b.size) = (a.pack x.1).val + a.size * (b.pack x.2).val at h
  have ha := (a.pack x.1).isLt
  unfold Packed
  rw [← Nat.mod_mul_right_div_self,h,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ha,Nat.zero_add]

theorem Packed.digit {n r : ℕ} {x : Fin r} (h : Packed n (Radix.digit r) x) :
    n % r = x.val := h

theorem Packed.index {n r k : ℕ} {f : Fin k → Fin r} (h : Packed n (Radix.vec r k) f)
    (i : ℕ) (hi : i < k) : n / r^i % r = (f ⟨i,hi⟩).val := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    have hs : Packed n ((Radix.digit r).prod (Radix.vec r k))
        (f 0,fun j => f j.succ) := h
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one]
      exact hs.left.digit
    | succ i =>
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul]
      exact ih hs.right i (by omega)

theorem wire_packed {sig : Sig} {x : ParsedSig} (h : decode sig = some x) :
    Packed sig.toNat wireFields (partitionFields x) := by
  change Packed sig.toNat layout x
  rw [← encode_decode h,encode,Radix.toBits,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (layout.pack x).isLt wire_size.1),Packed,
    Nat.mod_eq_of_lt (layout.pack x).isLt]

theorem header_packed {n : ℕ} {x : Header} (h : Packed n header x) :
    wireNonce n = nonceNum (x.1,x.2.1) ∧ n / 2^97 % 2^24 = x.2.2.val := by
  unfold header at h
  have ha : n % 2^95 = x.1.val := h.left.digit
  have hb : n / 2^95 % 4 = x.2.1.val := h.right.left.digit
  have hc : n / 2^95 / 4 % 2^24 = x.2.2.val := h.right.right.digit
  simp only [nonceNum,wireNonce,← ha,← hb,← hc]
  constructor <;> omega


theorem Packed.next {α β : Type} {a : Radix α} {b : Radix β}
    {n v : ℕ} {x : α × β} (h : Packed n (a.prod b) x) (e : n/a.size = v) :
    Packed v b x.2 := e ▸ h.right

def highVectors :=
  (Radix.vec A 49).prod ((Radix.vec A htChains).prod (Radix.vec A authSlots))

def wideFields :=
  (Radix.digit merkleRadix).prod ((Radix.digit guardRadix).prod
    ((four R_nonce).prod ((four authRadix).prod ((Radix.digit (THI * 2^TLO)).prod highVectors))))

def highParts (x : ParsedSig) := (heads x.2.1.2.2,heads x.2.2.2.2.2.1,x.2.2.2.2.2.2.1)
def wideParts (x : ParsedSig) :=
  (x.2.1.1,x.2.1.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,highParts x)

structure PackedFront (n : ℕ) (x : ParsedSig) : Prop where
  nonce : wireNonce n = nonceNum (signedNonce x)
  ctr : n / 2^97 % 2^24 = x.1.2.2.val
  stream : wireStream n = HT.stream x.2.2
  edges : Packed (n / 2^3788) (Radix.vec (2^121) 49) (limbs x.2.1.2.2)
  cuts : Packed (n / 2^9717) (Radix.vec (2^121) htChains) (limbs x.2.2.2.2.2.1)
  large : Packed (wideInput n 0) wideFields (wideParts x)

set_option exponentiation.threshold 24000 in
theorem packed_front {n : ℕ} {x : ParsedSig} (h : Packed n wireFields (partitionFields x)) :
    PackedFront n x := by
  unfold wireFields at h
  have hp := header_packed h.left
  have h₁ := h.next (v:=n/2^121) (by rfl)
  have h₂ := h₁.next (v:=n/2^3788) (by rw [Nat.div_div_eq_div_mul];rfl)
  have h₃ := h₂.next (v:=n/2^9717) (by rw [Radix.vec_size,Nat.div_div_eq_div_mul];rfl)
  have h₄ := h₃.next (v:=wideInput n 0) (by
    rw [Radix.vec_size,Nat.div_div_eq_div_mul,wideInput,wideProd,Nat.div_one];rfl)
  exact ⟨hp.1,hp.2,h₁.left.digit,h₂.left,h₃.left,h₄⟩


theorem wide_step_eq (n j : ℕ) : wideInput n j / wideBase j = wideInput n (j+1) := by
  rw [wideInput,wideInput,wideProd,Nat.div_div_eq_div_mul _ (wideProd j)]

theorem packed_auth {n : ℕ} {z : HTFields}
    (h : Packed (wideInput n 3) (four authRadix) z.2.1) :
    ∀ l, l < 4 → wideDigit n (3+l) = HT.rem0 z l := by
  unfold four at h
  have h₁ := h.next (v:=wideInput n 4) (wide_step_eq _ 3)
  have h₂ := h₁.next (v:=wideInput n 5) (wide_step_eq _ 4)
  intro l hl
  interval_cases l
  · exact h.left.digit
  · exact h₁.left.digit
  · exact h₂.left.digit
  · have he : Packed (wideInput n 6) (Radix.digit (authRadix 3)) z.2.1.2.2.2 :=
      h₂.next (wide_step_eq _ 5)
    exact he.digit

theorem wide_auth_size (n : ℕ) :
    wideInput n 3 / (four authRadix).size = wideInput n 7 := by
  rw [wideInput,wideInput,Nat.div_div_eq_div_mul _ (wideProd 3)]
  rfl

structure PackedBack (n : ℕ) (x : ParsedSig) : Prop where
  peer : wideDigit n 0 = x.2.1.1.val
  cut : wideDigit n 1 = x.2.1.2.1.val
  salt : wideDigit n 2 = salts x.2.2 0
  rem : ∀ l, l < 4 → wideDigit n (3+l) = HT.rem0 x.2.2 l
  top : wideDigit n 7 = x.2.2.2.2.1.val
  high : Packed (wideInput n 8) highVectors (highParts x)

theorem packed_back {n : ℕ} {x : ParsedSig} (h : PackedFront n x) :
    PackedBack n x := by
  have he := h.large
  unfold wideFields at he
  have h₁ := he.next (v:=wideInput n 1) (wide_step_eq _ 0)
  have h₂ := h₁.next (v:=wideInput n 2) (wide_step_eq _ 1)
  have h₃ := h₂.next (v:=wideInput n 3) (wide_step_eq _ 2)
  have h₇ := h₃.next (wide_auth_size n)
  have h₈ := h₇.next (v:=wideInput n 8) (wide_step_eq _ 7)
  exact ⟨he.left.digit,h₁.left.digit,h₂.left,packed_auth h₃.left,h₇.left.digit,h₈⟩


theorem low_coord {k n d j : ℕ} {xs : Fin k → Fin chainRadix}
    (h : Packed (n / 2^(3788+121*d)) (Radix.vec (2^121) k) (limbs xs)) (hj : j < k) :
    headLow n (d+j) = (xs ⟨j,hj⟩).val % 2^121 := by
  have ht := h.index j hj
  rw [Nat.div_div_eq_div_mul,← pow_mul,← pow_add,
    show 3788+121*d+121*j=3788+121*(d+j) by omega] at ht
  exact ht

theorem high_coord {k n d j : ℕ} {xs : Fin k → Fin A}
    (h : Packed (headInput n d) (Radix.vec A k) xs) (hj : j < k) :
    headDigit n (d+j) = (xs ⟨j,hj⟩).val := by
  have ht := h.index j hj
  change wideInput n 8 / 135^d / 135^j % 135 = (xs ⟨j,hj⟩).val at ht
  rw [Nat.div_div_eq_div_mul _ (135^d),← pow_add] at ht
  exact ht

theorem head_coord {k n d j : ℕ} {xs : Fin k → Fin chainRadix}
    (hl : Packed (n / 2^(3788+121*d)) (Radix.vec (2^121) k) (limbs xs))
    (hh : Packed (headInput n d) (Radix.vec A k) (heads xs)) (hj : j < k) :
    headNode n (d+j) = BitVec.ofNat 129 (xs ⟨j,hj⟩).val := by
  rw [headNode,low_coord hl hj,high_coord hh hj]
  have e : (heads xs ⟨j,hj⟩).val = (xs ⟨j,hj⟩).val / 2^121 := rfl
  rw [e,Nat.mod_add_div]

structure PackedHeads (n : ℕ) (x : ParsedSig) : Prop where
  edges : ∀ j, j < 49 → headNode n j = x.2.1.opening.edge j
  cuts : ∀ l, l < 4 → ∀ j, j < L l → headNode n (49+(HT.chainOff l+j)) = HT.cut x.2.2 l j
  path : ∀ j, j < 32 → headDigit n (134+j) = HT.hi x.2.2 j

set_option exponentiation.threshold 24000 in
theorem packed_heads {n : ℕ} {x : ParsedSig} (hf : PackedFront n x) (hb : PackedBack n x) :
    PackedHeads n x := by
  have h := hb.high
  unfold highVectors at h
  have h₁ := h.next (v:=headInput n 49) (by rw [Radix.vec_size];rfl)
  have h₂ := h₁.next (v:=headInput n 134) (by
    rw [Radix.vec_size,headInput,headInput,Nat.div_div_eq_div_mul _ (135^49)];rfl)
  constructor
  · intro j hj
    have he := head_coord (n:=n) (d:=0) (xs:=x.2.1.2.2) hf.edges
      (by rw [headInput,pow_zero,Nat.div_one];exact h.left) hj
    rw [Nat.zero_add] at he
    rw [he,FtsFields.opening]
    simp only [dif_pos hj]
  · intro l hl j hj
    have he : HT.chainOff l+j < htChains := chain_bound hl hj
    rw [HT.cut,dif_pos he]
    exact head_coord (d:=49) (xs:=x.2.2.2.2.2.1) hf.cuts h₁.left he
  · intro j hj
    have he : j < authSlots := hj
    rw [HT.hi,dif_pos he]
    exact high_coord h₂ he


theorem edge_values {s : MachineState} {n : ℕ} {x : ParsedSig}
    (h : HeadData s n 166) (hp : PackedHeads n x) (j : ℕ) (hj : j < 49) :
    NodeAt s (FtsVerify.digit (j+2)) (x.2.1.opening.edge j) := by
  have he := (h j (by omega)).1 (by omega)
  rw [digitDone,if_pos (by omega),headAddr,headSlot,if_pos hj,hp.edges j hj] at he
  exact he

theorem cut_values {s : MachineState} {n : ℕ} {x : ParsedSig}
    (h : HeadData s n 166) (hp : PackedHeads n x) (l : ℕ) (hl : l < 4)
    (j : ℕ) (hj : j < L l) : NodeAt s (cutAddr l j) (HT.cut x.2.2 l j) := by
  have hb := chain_bound hl hj
  have he := (h (49+(HT.chainOff l+j)) (by omega)).1 (by omega)
  rw [digitDone,if_pos (by omega),headAddr,headSlot,if_neg (by omega),
    show 49+(HT.chainOff l+j)+8 = 57+(HT.chainOff l+j) by omega,hp.cuts l hl j hj] at he
  exact he

theorem path_values {s : MachineState} {n : ℕ} {x : ParsedSig} (h : HeadData s n 166)
    (hs : StreamWords s n) (hf : PackedFront n x) (hp : PackedHeads n x) : PackedPath s x.2.2 := by
  constructor
  · intro j hj
    have he := hs j hj
    rw [hf.stream] at he
    exact he
  · intro j hj
    have he := (h (134+j) (by omega)).1 (by omega)
    rw [digitDone,if_neg (by omega),headAddr,headSlot,if_neg (by omega),
      show 134+j+8=142+j by omega,hp.path j hj] at he
    exact he

theorem rem_values {s : MachineState} {n : ℕ} {x : ParsedSig}
    (h : WideData s n 8) (hb : PackedBack n x) (l : ℕ) (hl : l < 4) :
    remData s x.2.2 l := by
  have he := h (3+l) (by omega)
  rw [hb.rem l hl,wideAddr,wideId,if_neg (by omega),show 3+l+49=52+l by omega] at he
  exact ⟨he.low,he.mid⟩

theorem decoded_input {s : MachineState} {sig : Sig} {msg : Message} {pk : PublicKey}
    (h : ReadyWire s msg pk sig) (x : ParsedSig) (hd : decode sig = some x) :
    Unpacked s pk msg x := by
  have hf := packed_front (wire_packed hd)
  have hb := packed_back hf
  have hp := packed_heads hf hb
  have h0 := h.wide 0 (by decide)
  have h1 := h.wide 1 (by decide)
  have h2 := h.wide 2 (by decide)
  have h7 := h.wide 7 (by decide)
  rw [hb.peer] at h0
  rw [hb.cut] at h1
  rw [hb.top] at h7
  refine ⟨h.frame,h.fp,⟨h.key,h.ctr.trans hf.ctr,?_,?_,edge_values h.heads hp,?_,
    rem_values h.wide hb,cut_values h.heads hp,path_values h.heads h.path hf hp,
    h.slot,h.off,h.tables⟩,⟨h7.low,h7.mid⟩,h.nonce.trans hf.nonce,h.message⟩
  · exact h0.node (lt_of_lt_of_le x.2.1.1.isLt (by decide))
  · exact h1.node (lt_of_lt_of_le x.2.1.2.1.isLt (by decide))
  · have hx : wideDigit sig.toNat 2 < 13200 := Nat.mod_lt _ (by decide : 0 < wideBase 2)
    change (s.getMem (wideAddr 2)).toNat = _
    rw [h2.low,lo_nat,Nat.mod_eq_of_lt (by omega),hb.salt]

/-- Includes the noncanonical and all early rejection paths. -/
theorem verify_body (i : Input candidate.sizes .verify) : Body .verify i := by
  obtain ⟨msg,pk,sig⟩ := i
  obtain ⟨u,k,c,hu,hk,hc,h⟩ := unpack_native msg pk sig
  exact after_unpack msg pk sig hu h.pc h.frame h.valid (decoded_input h) (by omega) (by omega)

theorem verify_refines (i : Input candidate.sizes .verify) (h : Hash) : Refines .verify i h :=
  refinement .verify i (verify_body i) h

theorem verify_cycles (i : Input candidate.sizes .verify) (h : Hash) :
    (evalWithAnswerFn h (candidate.run .verify i)).cycles ≤ 549600 :=
  (verify_refines i h).2.2.2.2 rfl

theorem verify_compressions (i : Input candidate.sizes .verify) (h : Hash) :
    (evalWithAnswerFn h (candidate.run .verify i)).compressions ≤ 2254 :=
  (verify_refines i h).2.1.trans_le (verify_blocks h i)

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native
