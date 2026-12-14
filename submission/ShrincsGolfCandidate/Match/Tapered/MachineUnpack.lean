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
