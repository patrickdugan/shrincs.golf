import ShrincsGolfCandidate.Match.Tapered.MachineChains

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace PathVerify
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains

/-- 15 instructions, 15 ordinary cycles. -/
def savePathCode : List (BitVec 32) := [
  0xc9010113#32, 0x36113423#32, 0x36813023#32, 0x34913c23#32, 0x35213823#32,
  0x35313423#32, 0x35413023#32, 0x33513c23#32, 0x33613823#32, 0x33713423#32,
  0x33813023#32, 0x31913c23#32, 0x31a13823#32, 0x31b13423#32, 0x37010413#32]

shrincs_block savePathRun := symRun {noAlias := true} savePathCode 0x1000#64 15

theorem savePath_at : CodeAt verifyImage 0x2704#64 savePathCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 30 instructions, 30 ordinary cycles. -/
def pathArgsCode : List (BitVec 32) := [
  0xcce43c23#32, 0xccd43823#32, 0xcac43423#32, 0x00058913#32, 0xcea43023#32,
  0x00359613#32, 0x00f91537#32, 0x96050513#32, 0x00c50533#32, 0x00053783#32,
  0x00012537#32, 0xdd050513#32, 0x00c50533#32, 0x00f915b7#32, 0xa2058593#32,
  0x00c585b3#32, 0x0005b683#32, 0x00011c37#32, 0x060c0c13#32, 0x00cc0c33#32,
  0x000c3703#32, 0x00f915b7#32, 0x9e058593#32, 0x00c585b3#32, 0x0005bb83#32,
  0x00012d37#32, 0xd90d0d13#32, 0x00200593#32, 0x02a00d93#32, 0x00b90463#32]

shrincs_block pathArgsRun := symRun {noAlias := true} pathArgsCode 0x1000#64 30

theorem pathArgs_at : CodeAt verifyImage 0x2740#64 pathArgsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def otherOffCode : List (BitVec 32) := [
  0x03f00d93#32]

shrincs_block otherOffRun := symRun {noAlias := true} otherOffCode 0x1000#64 1

theorem otherOff_at : CodeAt verifyImage 0x27b8#64 otherOffCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 20 instructions, 20 ordinary cycles. -/
def pathLoopCode : List (BitVec 32) := [
  0x00000b13#32, 0x00053503#32, 0xcaa43023#32, 0xccd43023#32, 0xcae43c23#32,
  0x40e686b3#32, 0xcad43823#32, 0xccc43423#32, 0x00cd0d33#32, 0xfffb8b93#32,
  0x0017ba13#32, 0xc8f43c23#32, 0x01478a33#32, 0x00012ab7#32, 0x428a8a93#32,
  0xd2840993#32, 0x00010cb7#32, 0x010c8c93#32, 0x00100493#32, 0x0840006f#32]

shrincs_block pathLoopRun := symRun {noAlias := true} pathLoopCode 0x1000#64 20

theorem pathLoop_at : CodeAt verifyImage 0x27bc#64 pathLoopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 17 instructions, 26 ordinary cycles. -/
def loadSiblingCode : List (BitVec 32) := [
  0x027308b3#32, 0x0272b333#32, 0x011308b3#32, 0x027282b3#32, 0xca843f03#32,
  0x01e28f33#32, 0x005f3fb3#32, 0x000c3e83#32, 0x000112b7#32, 0x27028293#32,
  0x00d282b3#32, 0x0002be03#32, 0x01f88fb3#32, 0xca043883#32, 0x0018f293#32,
  0x0018d893#32, 0x00029863#32]

shrincs_block loadSiblingRun := symRun {noAlias := true} loadSiblingCode 0x1000#64 17

theorem loadSibling_at : CodeAt verifyImage 0x2a0c#64 loadSiblingCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def afterEvenCode : List (BitVec 32) := [
  0x000f0393#32, 0x000f8313#32, 0x01c0006f#32]

shrincs_block afterEvenRun := symRun {noAlias := true} afterEvenCode 0x1000#64 3

theorem afterEven_at : CodeAt verifyImage 0x2a50#64 afterEvenCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def afterOddCode : List (BitVec 32) := [
  0x00050393#32, 0x00058313#32, 0x00060293#32, 0x000f0513#32, 0x000f8593#32,
  0x00000613#32]

shrincs_block afterOddRun := symRun {noAlias := true} afterOddCode 0x1000#64 6

theorem afterOdd_at : CodeAt verifyImage 0x2a5c#64 afterOddCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def parentTagCode : List (BitVec 32) := [
  0x0007bf03#32, 0x00af1f13#32, 0x02f89f93#32, 0x039e9e93#32, 0x03ee1493#32,
  0x01dfeeb3#32, 0x009eeeb3#32, 0x010f6f33#32, 0x01eeeeb3#32, 0x007e8e93#32,
  0x002e5e13#32]

shrincs_block parentTagRun := symRun {noAlias := true} parentTagCode 0x1000#64 11

theorem parentTag_at : CodeAt verifyImage 0x2a74#64 parentTagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 28 instructions, 28 ordinary cycles. -/
def parentQueryCode : List (BitVec 32) := [
  0xf3d43c23#32, 0x02851e93#32, 0x01ceee33#32, 0xf5c43023#32, 0x01855513#32,
  0x02859e13#32, 0x00ae6533#32, 0xf4a43423#32, 0x0185d593#32, 0x02861613#32,
  0x02939513#32, 0x00a66533#32, 0x00b56533#32, 0xf4a43823#32, 0x0173d513#32,
  0x02931593#32, 0x00a5e533#32, 0xf4a43c23#32, 0x01735513#32, 0x02929293#32,
  0x00a2e533#32, 0xf6a43023#32, 0xf6043423#32, 0xf6043823#32, 0xf3840513#32,
  0x04000593#32, 0xd0840613#32, 0x00000293#32]

shrincs_block parentQueryRun := symRun {noAlias := true} parentQueryCode 0x1000#64 28

theorem parentQuery_at : CodeAt verifyImage 0x2aa0#64 parentQueryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def heightPtr (l : ℕ) := cell 16321056 l
def shPtr (l : ℕ) := cell 69728 l
def idxPtr (l : ℕ) := cell 73168 l

structure Geometry (s : MachineState) (p : Pos) (l : ℕ) : Prop where
  height : s.getMem (heightPtr l) = BitVec.ofNat 64 (ht l)
  sh : s.getMem (shPtr l) = BitVec.ofNat 64 (HT.shallow p l)
  idx : s.getMem (idxPtr l) = BitVec.ofNat 64 (HT.index p l)

theorem loaded_heights {l : ℕ} (hl : l < 4) :
    Caller.verifier.loaded.getMem (heightPtr l) = BitVec.ofNat 64 (ht l) := by
  apply image_word .verifier (30+l) _ _ (by interval_cases l <;> decide)
    (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
  interval_cases l <;> decide +kernel

theorem Geometry.keep {s u : MachineState} {p : Pos} {l : ℕ} (h : Geometry s p l)
    (hl : l < 4) (hm : PathChains.constants s u) : Geometry u p l := by
  constructor <;> rw [hm _ (by interval_cases l <;> unfold constantAddr <;> decide)]
  exact h.height
  exact h.sh
  exact h.idx

def saveAt : Reg → Word
  | .x1 => 16320328
  | .x8 => 16320320
  | .x9 => 16320312
  | .x18 => 16320304
  | .x19 => 16320296
  | .x20 => 16320288
  | .x21 => 16320280
  | .x22 => 16320272
  | .x23 => 16320264
  | .x24 => 16320256
  | .x25 => 16320248
  | .x26 => 16320240
  | .x27 => 16320232
  | _ => 0

def pathRegs : List Reg := [.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def Original (s v : MachineState) := ∀ r ∈ pathRegs, v.getMem (saveAt r) = s.getReg r

def framedPath (s : MachineState) := savePathRun.res.st.toState s 0x2740
def spilled (s : MachineState) (a : Word) :=
  if a = 16320232 then s.getReg .x27 else
  if a = 16320240 then s.getReg .x26 else
  if a = 16320248 then s.getReg .x25 else
  if a = 16320256 then s.getReg .x24 else
  if a = 16320264 then s.getReg .x23 else
  if a = 16320272 then s.getReg .x22 else
  if a = 16320280 then s.getReg .x21 else
  if a = 16320288 then s.getReg .x20 else
  if a = 16320296 then s.getReg .x19 else
  if a = 16320304 then s.getReg .x18 else
  if a = 16320312 then s.getReg .x9 else
  if a = 16320320 then s.getReg .x8 else
  if a = 16320328 then s.getReg .x1 else
  s.getMem a

theorem frame_path {s : MachineState} (hp : s.pc = 0x2704) (hs : s.getReg .x2 = 16320336) :
    Steps verifyImage s 15 15 (framedPath s) ∧ (framedPath s).getReg .x2 = PathChains.stack ∧
      (framedPath s).getReg .x8 = 16320336 ∧ RegsPreserved [.x2,.x8] s (framedPath s) ∧
      Original s (framedPath s) ∧ PathChains.constants s (framedPath s) := by
  have ho : savePathRun.res.obligs s := by
    simp only [Result.obligs,savePathRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_reloc savePathRun rfl savePath_at s hp ho
  have hm (a : Word) : (framedPath s).getMem a = spilled s a := by
    rw [framedPath,SymState.toState_getMem]
    simp only [savePathRun.res,memEval,E.eval,Addr.eval,hs];rfl
  refine ⟨hh,?_,?_,SymState.regsPreserved rfl _ _,?_,?_⟩
  · simp only [framedPath,SymState.toState_getReg,savePathRun.res,RegFile.get,E.eval,BinOp.eval,hs];rfl
  · simp only [framedPath,SymState.toState_getReg,savePathRun.res,RegFile.get,E.eval,hs]
  · intro r hr
    rw [hm]
    simp only [pathRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro a ha
    rw [hm,spilled]
    repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold constantAddr;decide))]

def invariantAddr (a : Word) := a.toNat < 16319184 ∨ 16320232 ≤ a.toNat
def InvariantMem (s u : MachineState) := ∀ a, invariantAddr a → u.getMem a = s.getMem a

theorem Original.keep {s v u : MachineState} (h : Original s v) (hm : InvariantMem v u) :
    Original s u := by
  intro r hr
  refine (hm _ ?_).trans (h r hr)
  simp only [pathRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold invariantAddr <;> decide

theorem InvariantMem.constant {s u : MachineState} (h : InvariantMem s u) :
    PathChains.constants s u := by
  intro a ha
  apply h;unfold invariantAddr;unfold constantAddr at ha;omega

structure Args (s : MachineState) (top q : ℕ) : Prop where
  dest : s.getMem 16319536 = firstOut
  lo : s.getMem 16319520 = lo64 top
  hi : s.getMem 16319528 = hi64 top
  carry : (s.getMem 16319480).toNat = q

structure Fetches (s : MachineState) (p : Pos) (l : ℕ) : Prop where
  sp : s.getReg .x2 = PathChains.stack
  fp : s.getReg .x8 = 16320336
  index : s.getReg .x10 = idxPtr l
  off : s.getReg .x12 = BitVec.ofNat 64 (8*l)
  height : s.getReg .x13 = BitVec.ofNat 64 (ht l)
  sh : s.getReg .x14 = BitVec.ofNat 64 (HT.shallow p l)
  len : s.getReg .x15 = BitVec.ofNat 64 (L l)
  layer : s.getReg .x18 = BitVec.ofNat 64 l
  width : s.getReg .x23 = BitVec.ofNat 64 (w l)
  shPtr : s.getReg .x24 = cell 69728 l
  leaf : s.getReg .x26 = 73104

def argsPC (l : ℕ) : Word := if l = 2 then 0x27bc else 0x27b8
def fetchArgs (s : MachineState) (l : ℕ) := pathArgsRun.res.st.toState s (argsPC l)

theorem fetch_steps {s : MachineState} {l : ℕ} (hl : l < 4)
    (hp : s.pc = 0x2740) (hf : s.getReg .x8 = 16320336)
    (ha : s.getReg .x11 = BitVec.ofNat 64 l) :
    Steps verifyImage s 30 30 (fetchArgs s l) := by
  have ho : pathArgsRun.res.obligs s := by
    simp only [Result.obligs,pathArgsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hf,ha]
    interval_cases l <;> decide
  have hh := symRun_reloc pathArgsRun rfl pathArgs_at s hp ho
  have he : pathArgsRun.res.pc.eval s + (0x2740#64 - 0x1000#64) = argsPC l := by
    simp only [pathArgsRun.res,E.eval,CmpOp.eval,ha]
    interval_cases l <;> rfl
  rw [he] at hh
  exact hh

theorem fetch_values {s : MachineState} {l : ℕ} {p : Pos} (hl : l < 4)
    (hs : s.getReg .x2 = PathChains.stack) (hf : s.getReg .x8 = 16320336)
    (ha : s.getReg .x11 = BitVec.ofNat 64 l) (ht : Parameters s l) (hg : Geometry s p l) :
    Fetches (fetchArgs s l) p l := by
  refine ⟨hs,hf,?_,?_,?_,?_,?_,ha,?_,?_,rfl⟩
  all_goals simp only [fetchArgs,SymState.toState_getReg,pathArgsRun.res,RegFile.get,E.eval,BinOp.eval,ha]
  · interval_cases l <;> rfl
  · interval_cases l <;> rfl
  · interval_cases l <;> exact hg.height
  · interval_cases l <;> exact hg.sh
  · interval_cases l <;> exact ht.len
  · interval_cases l <;> exact ht.width
  · interval_cases l <;> rfl

def argStore (s : MachineState) (a : Word) :=
  if a = 16319536 then s.getReg .x10 else if a = 16319480 then s.getReg .x12 else
  if a = 16319520 then s.getReg .x13 else if a = 16319528 then s.getReg .x14 else s.getMem a

theorem fetch_mem {s : MachineState} {l top q : ℕ} (hf : s.getReg .x8 = 16320336)
    (ho : s.getReg .x10 = firstOut) (ha : s.getReg .x13 = lo64 top)
    (hb : s.getReg .x14 = hi64 top) (hc : (s.getReg .x12).toNat = q) :
    Args (fetchArgs s l) top q ∧ InvariantMem s (fetchArgs s l) := by
  have hm (a : Word) : (fetchArgs s l).getMem a = argStore s a := by
    rw [fetchArgs,SymState.toState_getMem]
    simp only [pathArgsRun.res,memEval,Addr.eval,E.eval,hf];rfl
  constructor
  · constructor <;> rw [hm]
    exact ho
    exact ha
    exact hb
    exact hc
  · intro a h
    rw [hm,argStore]
    repeat' rw [if_neg (by intro he;subst a;exact absurd h (by unfold invariantAddr;decide))]

theorem choose_offset (s : MachineState) {p : Pos} {l : ℕ} (h : Fetches (fetchArgs s l) p l) :
    ∃ u n, Steps verifyImage (fetchArgs s l) n n u ∧ n ≤ 1 ∧ u.pc = 0x27bc ∧
      u.getReg .x27 = startIndex l ∧ Fetches u p l ∧ u.mem = (fetchArgs s l).mem := by
  by_cases hl : l = 2
  · subst l
    exact ⟨_,_,Steps.refl _,by decide,rfl,rfl,h,rfl⟩
  have hp : (fetchArgs s l).pc = 0x27b8 := by
    simp only [fetchArgs,SymState.toState_pc,argsPC,if_neg hl]
  have hh := symRun_reloc otherOffRun rfl otherOff_at (fetchArgs s l) hp (by trivial)
  rw [startIndex,if_neg hl]
  exact ⟨_,_,hh,le_rfl,rfl,rfl,⟨h.sp,h.fp,h.index,h.off,h.height,h.sh,h.len,h.layer,
    h.width,h.shPtr,h.leaf⟩,rfl⟩

def started (s : MachineState) := pathLoopRun.res.st.toState s 0x288c

theorem loop_steps {s : MachineState} {p : Pos} {l : ℕ} (hl : l < 4)
    (hp : s.pc = 0x27bc) (h : Fetches s p l) (hi : s.getReg .x27 = startIndex l) :
    Steps verifyImage s 20 20 (started s) ∧ LoopRegs (started s) l 0 := by
  have ho : pathLoopRun.res.obligs s := by
    simp only [Result.obligs,pathLoopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp,h.index]
    interval_cases l <;> decide
  have hh := symRun_reloc pathLoopRun rfl pathLoop_at s hp ho
  refine ⟨hh,h.sp,h.fp,rfl,h.layer,?_,?_,rfl,rfl,?_,h.shPtr,rfl,?_,hi⟩
  all_goals simp only [started,SymState.toState_getReg,pathLoopRun.res,RegFile.get,E.eval,
    BinOp.eval,h.fp,h.len,h.width,h.leaf,h.off]
  · rfl
  all_goals interval_cases l <;> rfl

def locals (s : MachineState) (a : Word) :=
  if a = 16319464 then s.getReg .x15 else if a = 16319512 then s.getReg .x12 else
  if a = 16319488 then s.getReg .x13 - s.getReg .x14 else
  if a = 16319496 then s.getReg .x14 else if a = 16319504 then s.getReg .x13 else
  if a = 16319472 then s.getMem (s.getReg .x10) else s.getMem a

structure PathData (s : MachineState) (p : Pos) (l top q : ℕ) : Prop where
  args : Args s top q
  idx : s.getMem 16319472 = BitVec.ofNat 64 (HT.index p l)
  len : s.getMem 16319488 = BitVec.ofNat 64 (HT.pathLen p l)
  sh : s.getMem 16319496 = BitVec.ofNat 64 (HT.shallow p l)
  height : s.getMem 16319504 = BitVec.ofNat 64 (ht l)

theorem length_value {p : Pos} {l : ℕ} (hl : l < 4) :
    BitVec.ofNat 64 (ht l) - BitVec.ofNat 64 (HT.shallow p l) = BitVec.ofNat 64 (HT.pathLen p l) := by
  unfold HT.pathLen HT.shallow
  split <;> interval_cases l <;> rfl

theorem local_mem {s : MachineState} {l top q : ℕ} {p : Pos} (hl : l < 4)
    (h : Fetches s p l) (ha : Args s top q) (hg : Geometry s p l) :
    PathData (started s) p l top q ∧ prefixRegs (started s) l ∧ InvariantMem s (started s) := by
  have hm (a : Word) : (started s).getMem a = locals s a := by
    rw [started,SymState.toState_getMem]
    simp only [pathLoopRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,
      show 0#64 = (0 : Word) by rfl];rfl
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · constructor <;> rw [hm]
    exact ha.dest
    exact ha.lo
    exact ha.hi
    exact ha.carry
  · rw [hm];change s.getMem (s.getReg .x10) = _;rw [h.index,hg.idx]
  · rw [hm];change s.getReg .x13 - s.getReg .x14 = _
    rw [h.height,h.sh,length_value hl]
  · rw [hm];exact h.sh
  · rw [hm];exact h.height
  · constructor <;> rw [hm]
    exact h.len
    exact h.off
  · intro a ha
    rw [hm,locals]
    repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold invariantAddr;decide))]

structure StackInfo (s u : MachineState) (p : Pos) (l top : ℕ) : Prop where
  saved : Original s u
  fields : PathData u p l top (s.getReg .x12).toNat
  mem : PathChains.constants s u

structure ToChains (s u : MachineState) (p : Pos) (l top : ℕ) : Prop extends StackInfo s u p l top where
  pc : u.pc = 0x288c
  regs : LoopRegs u l 0
  pre : prefixRegs u l

theorem setup_path {r s : MachineState} {z : HTFields} {p : Pos} {l top : ℕ}
    {ds : List ℕ} {sib : Node} (h : AtPath r s z l top ds sib)
    (hl : l < 4) (ht : Parameters s l) (hg : Geometry s p l) :
    ∃ u n, Steps verifyImage s n n u ∧ n ≤ 66 ∧ ToChains s u p l top := by
  obtain ⟨hv,sv,fv,gv,ov,mv⟩ := frame_path h.pc h.regs.sp
  have av : (framedPath s).getReg .x11 = BitVec.ofNat 64 l := by
    rw [gv _ (by decide),BitVec.toNat_eq,h.layer,bv_ofNat_toNat_of_lt (by omega : l < 2^64)]
  have hw := fetch_steps hl rfl fv av
  have cw := fetch_values hl sv fv av (mv.params hl ht) (hg.keep hl mv)
  obtain ⟨aw,mw⟩ := fetch_mem (l:=l) fv ((gv _ (by decide)).trans h.out)
    ((gv _ (by decide)).trans h.low) ((gv _ (by decide)).trans h.high)
    (congrArg BitVec.toNat (gv .x12 (by decide)))
  obtain ⟨t,n,ht',hn,pt,it,ct,mt⟩ := choose_offset _ cw
  have te (a : Word) : t.getMem a = (fetchArgs (framedPath s) l).getMem a := congrFun mt a
  have at' : Args t top (s.getReg .x12).toNat := by
    constructor <;> rw [te]
    exact aw.dest
    exact aw.lo
    exact aw.hi
    exact aw.carry
  have ms : InvariantMem (framedPath s) t := fun a ha => (te a).trans (mw a ha)
  have hm : PathChains.constants s t := fun a ha => (ms.constant a ha).trans (mv a ha)
  obtain ⟨hu,gu⟩ := loop_steps hl pt ct it
  obtain ⟨du,pu,mu⟩ := local_mem hl ct at' (hg.keep hl hm)
  exact ⟨_,_,((hv.trans hw).trans ht').trans hu,by omega,
    ⟨(ov.keep ms).keep mu,du,fun a ha => (mu.constant a ha).trans (hm a ha)⟩,rfl,gu,pu⟩

theorem StackInfo.keep {s u v : MachineState} {p : Pos} {l top : ℕ}
    (h : StackInfo s u p l top) (hm : Still u v) : StackInfo s v p l top := by
  have hi : InvariantMem u v := by
    intro a ha;apply hm;unfold invariantAddr at ha;unfold resting;omega
  refine ⟨h.saved.keep hi,?_,fun a ha => (hm.constant a ha).trans (h.mem a ha)⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> rw [hm _ (by unfold resting;decide)]
    exact h.fields.args.dest
    exact h.fields.args.lo
    exact h.fields.args.hi
    exact h.fields.args.carry
  all_goals rw [hm _ (by unfold resting;decide)]
  exact h.fields.idx
  exact h.fields.len
  exact h.fields.sh
  exact h.fields.height

structure ToParent (s u : MachineState) (p : Pos) (z : HTFields) (l top : ℕ) (x : Node) :
    Prop extends StackInfo s u p l top where
  pc : u.pc = 0x2a0c
  regs : LoopRegs u l (L l)
  node : (leafResult u).Holds x
  off : u.getReg .x13 = BitVec.ofNat 64 (8*l)
  mask : u.getReg .x14 = 0x00ffffffffffffff
  parent : ParentRegs u l
  low : u.getReg .x5 = lo64 (HT.rem0 z l)
  high : u.getReg .x6 = hi64 (HT.rem0 z l)
  ct : u.getReg .x7 = BitVec.ofNat 64 (CT l)

theorem to_parent {r s : MachineState} {z : HTFields} {p : Pos} {l top : ℕ}
    {ds : List ℕ} {sib : Node} (h : AtPath r s z l top ds sib)
    (hl : l < 4) (hn : ds.length = L l) (hs : ds.sum = V l)
    (ht : PathChains.Inputs s p z l) (hg : Geometry s p l) (hc : CarryWord.Constants s l) :
    SimRun verifyImage s (HT.leafM ask p z l ds) (chainFuel l+156)
      (fun u x fee => ToParent s u p z l top x ∧ fee.calls = V l+1 ∧ fee.blocks = V l+1 ∧
        fee.cycles ≤ chainTime l+294) := by
  obtain ⟨v,n,hv,hn',cv⟩ := setup_path h hl ht.params hg
  have := smallL hl
  have hd : Segment s l 0 ds := by
    intro k hk;rw [Nat.zero_add];exact h.read k (by omega)
  have hr : remData v z l := by
    unfold remData
    rw [cv.mem _ (by interval_cases l <;> unfold constantAddr <;> decide),
      cv.mem _ (by interval_cases l <;> unfold constantAddr <;> decide)]
    exact h.auth
  have hv' := run_leaf hl hn hs cv.pc cv.regs (ht.keep hl cv.mem)
    (hd.keep (by omega) cv.mem) cv.pre hr (hc.keep hl (fun a ha => cv.mem a (Or.inr (by omega))))
  refine (SimRun.steps_then hv hv').conseq (by omega) ?_
  rintro u x fee ⟨cost,⟨cu,hc,hb,hy⟩,_,rfl⟩ _
  refine ⟨⟨cv.toStackInfo.keep cu.mem,cu.pc,cu.regs,cu.node,cu.off,cu.mask,cu.parent,cu.low,cu.high,cu.ct⟩,?_,?_,?_⟩
    <;> simp only [ExecCost.add] <;> omega

theorem index_bound (p : Pos) {l : ℕ} (_hl : l < 4) : HT.index p l < 1024 := by
  have := Address.leaf_lt p l
  rw [HT.index]
  split <;> omega

theorem short_node {n : ℕ} (hn : n < 2^128) :
    FtsVerify.Triple.Holds ⟨lo64 n,hi64 n,0⟩ (BitVec.ofNat 129 n) := by
  refine ⟨?_,by change (0 : Word).toNat < 2;decide⟩
  change registers (lo64 n) (hi64 n) 0 = _
  rw [registers,lo_nat,hi_nat,show (0 : Word).toNat = 0 by rfl,
    Nat.mod_eq_of_lt (by omega : n / 2^64 < 2^64)]
  congr 1;omega

theorem restored_sibling {z : HTFields} {l : ℕ} {sib : Node} {w q : Word}
    (hl : l < 4) (hw : w.toNat = CT l) (hq : q.toNat < CT l)
    (hj : HT.joinLeaf z l q.toNat = some sib) :
    FtsVerify.Triple.Holds ⟨lo64 (HT.rem0 z l) * w + q,joinHi (HT.rem0 z l) w q,0⟩ sib := by
  have hb := join_bound z l hl hq
  rw [HT.joinLeaf] at hj
  split at hj <;> try contradiction
  cases hj
  have he : lo64 (HT.rem0 z l) * w + q = lo64 (HT.rem0 z l * CT l + q.toNat) := by
    rw [mul_comm,(mul128 w _ hb.1).1,hw,mul_comm (CT l)]
    rw [BitVec.toNat_eq,BitVec.toNat_add,lo_nat,lo_nat,Nat.mod_add_mod]
  rw [join_hi hb.1,hw,he]
  exact short_node hb.2

theorem low_bit {a : Word} {i : ℕ} (ha : a.toNat = i) :
    (a &&& 1#64 = 0#64) ↔ i.testBit 0 = false := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,ha,show (1#64).toNat = 1 by rfl,
    show (0#64).toNat = 0 by rfl,Nat.and_one_is_mod,Nat.testBit_eq_decide_div_mod_eq]
  simp

def leftChild (s : MachineState) : FtsVerify.Triple :=
  ⟨s.getReg .x10,s.getReg .x11,s.getReg .x12⟩
def rightChild (s : MachineState) : FtsVerify.Triple :=
  ⟨s.getReg .x7,s.getReg .x6,s.getReg .x5⟩

def pairPC (bit : Bool) : Word := if bit then 0x2a5c else 0x2a50

structure PairRegs (s : MachineState) (p : Pos) (z : HTFields) (l : ℕ) : Prop where
  sp : s.getReg .x2 = PathChains.stack
  side : s.getReg .x24 = shPtr l
  fp : s.getReg .x8 = 16320336
  off : s.getReg .x13 = BitVec.ofNat 64 (8*l)
  mask : s.getReg .x14 = 0x00ffffffffffffff
  parent : ParentRegs s l
  layer : s.getReg .x18 = BitVec.ofNat 64 l
  fields : s.getReg .x25 = 65552
  sh : (s.getReg .x29).toNat = HT.shallow p l
  nonce : (s.getReg .x28).toNat = HT.nonce z l
  idx : (s.getReg .x17).toNat = HT.index p l / 2


def paired (s : MachineState) (bit : Bool) := loadSiblingRun.res.st.toState s (pairPC bit)

def siblingRegs (s : MachineState) : FtsVerify.Triple :=
  ⟨s.getReg .x30,s.getReg .x31,0⟩

theorem sibling_node {r s u : MachineState} {p : Pos} {z : HTFields} {l top : ℕ}
    {ds : List ℕ} {sib x : Node} (hl : l < 4)
    (h : AtPath r s z l top ds sib) (hu : ToParent s u p z l top x) (bit : Bool) :
    (siblingRegs (paired u bit)).Holds sib := by
  have hq := hu.fields.args.carry
  have he := restored_sibling (q:=u.getMem 16319480) (w:=u.getReg .x7) (z:=z) (sib:=sib)
    hl (by rw [hu.ct,bv_ofNat_toNat_of_lt (nx_bounds _ hl).2.2.2.2])
    (by rw [hq];exact h.bound) (by rw [hq];exact h.join)
  simp only [siblingRegs,paired,SymState.toState_getReg,loadSiblingRun.res,RegFile.get,
    E.eval,BinOp.eval,hu.regs.fp,hu.low,hu.high]
  exact he

theorem sibling_step {r s u : MachineState} {p : Pos} {z : HTFields} {l top : ℕ}
    {ds : List ℕ} {sib x : Node} (hl : l < 4) (hg : Geometry s p l)
    (h : AtPath r s z l top ds sib) (hu : ToParent s u p z l top x) :
    let bit := (HT.index p l).testBit 0
    ∃ v, Steps verifyImage u 17 26 v ∧ v.pc = pairPC bit ∧ PairRegs v p z l ∧
      (leftChild v).Holds x ∧ (siblingRegs v).Holds sib ∧
      (bit = false → v.getReg .x5 = 0) ∧ v.mem = u.mem := by
  have ho : loadSiblingRun.res.obligs u := by
    simp only [Result.obligs,loadSiblingRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      hu.regs.fp,hu.regs.side,hu.off]
    interval_cases l <;> decide
  have hh := symRun_reloc loadSiblingRun rfl loadSibling_at u hu.pc ho
  let bit := (HT.index p l).testBit 0
  have hs := hg.keep hl hu.mem
  have hm : (u.getMem (nonceAddr l)).toNat = HT.nonce z l := by
    rw [hu.mem _ (by interval_cases l <;> unfold constantAddr <;> decide),h.nonce]
  have ht : (u.getMem (shPtr l)).toNat = HT.shallow p l := by
    rw [hs.sh,bv_ofNat_toNat_of_lt (by unfold HT.shallow;split <;> decide)]
  have hi : (u.getMem 16319472).toNat = HT.index p l := by
    rw [hu.fields.idx,bv_ofNat_toNat_of_lt (by have := index_bound p hl;omega)]
  have hb : u.getMem 16319472 &&& 1#64 = 0#64 ↔ bit = false := low_bit hi
  have ep : loadSiblingRun.res.pc.eval u + (0x2a0c#64-0x1000#64) = pairPC bit := by
    simp only [loadSiblingRun.res,E.eval,BinOp.eval,CmpOp.eval,hu.regs.fp,bne_iff_ne,ne_eq,
      show (16320336 : Word)+18446744073709550752#64 = 16319472 by rfl,hb]
    cases bit <;> rfl
  rw [ep] at hh
  refine ⟨paired u bit,hh,rfl,⟨hu.regs.sp,hu.regs.side,hu.regs.fp,hu.off,hu.mask,⟨hu.parent.treePtr,hu.parent.layerTag⟩,hu.regs.layer,
    hu.regs.fields,?_,?_,?_⟩,hu.node,sibling_node hl h hu bit,?_,rfl⟩
  all_goals simp only [paired,SymState.toState_getReg,loadSiblingRun.res,RegFile.get,
    E.eval,BinOp.eval,hu.regs.fp,hu.regs.side,hu.off,
    show (16320336 : Word)+18446744073709550752#64 = 16319472 by rfl]
  · exact ht
  · interval_cases l <;> exact hm
  · rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hi];rfl
  · exact hb.mpr

theorem order_siblings {u : MachineState} {p : Pos} {z : HTFields} {l : ℕ}
    {x sib : Node} {bit : Bool} (hp : u.pc = pairPC bit) (h : PairRegs u p z l)
    (hx : (leftChild u).Holds x) (hy : (siblingRegs u).Holds sib)
    (hz : bit = false → u.getReg .x5 = 0) :
    ∃ v n, Steps verifyImage u n n v ∧ n ≤ 6 ∧ v.pc = 0x2a74 ∧ PairRegs v p z l ∧
      (leftChild v).Holds (orient bit x sib).1 ∧ (rightChild v).Holds (orient bit x sib).2 ∧
      v.mem = u.mem := by
  cases bit
  · have hh := symRun_reloc afterEvenRun rfl afterEven_at u hp (by trivial)
    refine ⟨_,_,hh,by decide,rfl,⟨h.sp,h.side,h.fp,h.off,h.mask,⟨h.parent.treePtr,h.parent.layerTag⟩,
      h.layer,h.fields,h.sh,h.nonce,h.idx⟩,hx,?_,rfl⟩
    change FtsVerify.Triple.Holds ⟨u.getReg .x30,u.getReg .x31,u.getReg .x5⟩ sib
    rw [hz rfl];exact hy
  · have hh := symRun_reloc afterOddRun rfl afterOdd_at u hp (by trivial)
    exact ⟨_,_,hh,le_rfl,rfl,⟨h.sp,h.side,h.fp,h.off,h.mask,⟨h.parent.treePtr,h.parent.layerTag⟩,
      h.layer,h.fields,h.sh,h.nonce,h.idx⟩,hy,hx,rfl⟩

theorem nonce_size (z : HTFields) {l : ℕ} (hl : l < 4) : HT.nonce z l < 12 := by
  have a : HT.nonce z 0 < 11 := z.1.1.isLt
  have b : HT.nonce z 1 < 10 := z.1.2.1.isLt
  have c : HT.nonce z 2 < 10 := z.1.2.2.1.isLt
  have d : HT.nonce z 3 < 12 := z.1.2.2.2.isLt
  interval_cases l <;> omega

def tag (a b c e f : Word) :=
  ((((a <<< 47) ||| (b <<< 57)) ||| (c <<< 62)) ||| ((e <<< 10) ||| (f <<< 8))) + 7#64

theorem parent_header {a b c e f : Word} {l tr i j salt : ℕ}
    (hl : l < 4) (ht : tr < 2^37) (hi : i < 1024) (hj : j < 32)
    (ha : a.toNat = i) (hb : b.toNat = j) (hc : c.toNat = salt) (he : e.toNat = tr)
    (hf : f.toNat = l) :
    (tag a b c e f).toNat + (c >>> 2).toNat * 2^64 =
      7 + 256*(l + 4*(tr + 2^37*(i+1024*(j+32*(salt+128*0))))) := by
  have hs' : (f <<< 8).toNat = 256*l := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hf];omega
  have hx : ((e <<< 10) ||| (f <<< 8)).toNat = 256*l + tr * 2^10 := by
    rw [BitVec.or_comm,concatenate _ _ 10 54 rfl (by omega),hs',he];omega
  have hy : (((e <<< 10) ||| (f <<< 8)) ||| (a <<< 47)).toNat =
      256*l + tr * 2^10 + i * 2^47 := by
    rw [concatenate _ _ 47 17 rfl (by omega),hx,ha];omega
  have hz : ((((e <<< 10) ||| (f <<< 8)) ||| (a <<< 47)) ||| (b <<< 57)).toNat =
      256*l + tr * 2^10 + i * 2^47 + j * 2^57 := by
    rw [concatenate _ _ 57 7 rfl (by omega),hy,hb];omega
  rw [tag,BitVec.or_comm _ ((e <<< 10) ||| (f <<< 8)),← BitVec.or_assoc,← BitVec.or_assoc,
    BitVec.toNat_add,concatenate _ _ 62 2 rfl (by omega),hz,hc,show (7#64).toNat = 7 by rfl,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hc]
  omega

end PathVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace PathVerify
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains

/-- Registers used again by the parent loop and the final return. -/
structure Across (s : MachineState) (l i : ℕ) : Prop where
  sp : s.getReg .x2 = PathChains.stack
  fp : s.getReg .x8 = 16320336
  side : s.getReg .x24 = shPtr l
  mask : s.getReg .x14 = 0x00ffffffffffffff
  parent : ParentRegs s l
  layer : s.getReg .x18 = BitVec.ofNat 64 l
  fields : s.getReg .x25 = 65552
  idx : (s.getReg .x17).toNat = i

theorem PairRegs.across {s : MachineState} {l : ℕ} {p : Pos} {z : HTFields} (h : PairRegs s p z l) :
    Across s l (HT.index p l/2) := ⟨h.sp,h.fp,h.side,h.mask,h.parent,h.layer,h.fields,h.idx⟩

def tagged (s : MachineState) := parentTagRun.res.st.toState s 0x2aa0
def firstWords (s : MachineState) :=
  Levels.words (s.getReg .x29) (s.getReg .x28) (leftChild s) (rightChild s)

theorem tag_parent {u : MachineState} {p : Pos} {z : HTFields} {l : ℕ}
    (hl : l < 4) (hp : u.pc = 0x2a74) (h : PairRegs u p z l) :
    Steps verifyImage u 11 11 (tagged u) ∧ Across (tagged u) l (HT.index p l/2) ∧
    (tagged u).getReg .x13 = BitVec.ofNat 64 (8*l) ∧ (tagged u).mem = u.mem := by
  have ho : parentTagRun.res.obligs u := by
    simp only [Result.obligs,parentTagRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.parent.treePtr]
    interval_cases l <;> decide
  have hh := symRun_reloc parentTagRun rfl parentTag_at u hp ho
  exact ⟨hh,⟨h.sp,h.fp,h.side,h.mask,⟨h.parent.treePtr,h.parent.layerTag⟩,
    h.layer,h.fields,h.idx⟩,h.off,rfl⟩

theorem tag_value {u : MachineState} {p : Pos} {z : HTFields} {l : ℕ} (h : PairRegs u p z l) :
    (tagged u).getReg .x29 = tag (u.getReg .x17) (u.getReg .x29) (u.getReg .x28)
      (u.getMem (cell 73136 l)) (BitVec.ofNat 64 l) ∧
    (tagged u).getReg .x28 = u.getReg .x28 >>> 2 := by
  simp only [tagged,SymState.toState_getReg,parentTagRun.res,RegFile.get,E.eval,BinOp.eval,
    h.parent.treePtr,h.parent.layerTag,show 0#64 = (0 : Word) from rfl]
  exact ⟨rfl,rfl⟩

theorem first_packet {u : MachineState} {p : Pos} {z : HTFields} {l : ℕ} {pair : Node × Node}
    (hl : l < 4) (h : PairRegs u p z l) (hc : Coordinates u p l)
    (hx : (leftChild u).Holds pair.1) (hy : (rightChild u).Holds pair.2) :
    S2795.Wire.packWords 8 (firstWords (tagged u)) =
      HT.parent l (HT.tree p l) (HT.index p l/2) (HT.shallow p l) (HT.nonce z l) pair := by
  have hh := index_bound p hl
  have hn := nonce_size z hl
  have hi : HT.shallow p l < 32 := by unfold HT.shallow;split <;> decide
  obtain ⟨ha,hb⟩ := tag_value h
  unfold firstWords HT.parent
  rw [ha,hb]
  apply pair_block (a:=leftChild (tagged u)) (b:=rightChild (tagged u)) hx hy
  · rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,h.nonce];omega
  · exact parent_header hl (Address.tree_lt p l) (by omega) hi h.idx h.sh h.nonce hc.tree
      (bv_ofNat_toNat_of_lt (by omega))

def sentParent (s : MachineState) := parentQueryRun.res.st.toState s 0x2b10

theorem first_store {s : MachineState} (hf : s.getReg .x8 = 16320336) (a : Word) :
    (sentParent s).getMem a = storeBlock s cutOut (firstWords s) a := by
  rw [sentParent,SymState.toState_getMem]
  simp only [parentQueryRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf,
    show (41#64).toNat % 64 = 41 by rfl,show (40#64).toNat % 64 = 40 by rfl,
    show (24#64).toNat % 64 = 24 by rfl]
  unfold storeBlock firstWords
  simp only [Levels.words]
  rw [BitVec.or_comm (s.getReg .x12 <<< 40) (s.getReg .x7 <<< 41),BitVec.or_assoc (s.getReg .x7 <<< 41)]
  rfl

def reply : Word := 16319576

theorem first_send {s : MachineState} {l i : ℕ} (hp : s.pc = 0x2aa0) (h : Across s l i) :
    Steps verifyImage s 28 28 (sentParent s) ∧ Across (sentParent s) l i ∧
    (sentParent s).getReg .x5 = 0 ∧ (sentParent s).getReg .x10 = cutOut ∧
    (sentParent s).getReg .x11 = 64 ∧ (sentParent s).getReg .x12 = reply ∧
    (sentParent s).getReg .x13 = s.getReg .x13 := by
  have ho : parentQueryRun.res.obligs s := by
    simp only [Result.obligs,parentQueryRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_reloc parentQueryRun rfl parentQuery_at s hp ho
  refine ⟨hh,⟨h.sp,h.fp,h.side,h.mask,⟨h.parent.treePtr,h.parent.layerTag⟩,
    h.layer,h.fields,h.idx⟩,rfl,?_,rfl,?_,rfl⟩
  all_goals simp only [sentParent,SymState.toState_getReg,parentQueryRun.res,RegFile.get,E.eval,
    BinOp.eval,h.fp];rfl

theorem Across.write {s : MachineState} {l i : ℕ} (h : Across s l i) (ans : Answer) :
    Across (writeHash s ans) l i := by
  constructor
  all_goals first | rw [writeHash_getReg] | constructor <;> rw [writeHash_getReg]
  exact h.sp
  exact h.fp
  exact h.side
  exact h.mask
  exact h.parent.treePtr
  exact h.parent.layerTag
  exact h.layer
  exact h.fields
  exact h.idx

def stable (a : Word) := invariantAddr a ∨ (16319456 ≤ a.toNat ∧ a.toNat < 16319576)
def Stable (s u : MachineState) := ∀ a, stable a → u.getMem a = s.getMem a

theorem Stable.stack {s u v : MachineState} {p : Pos} {l top : ℕ}
    (hm : Stable u v) (h : StackInfo s u p l top) : StackInfo s v p l top := by
  have hi : InvariantMem u v := fun a ha => hm _ (Or.inl ha)
  refine ⟨h.saved.keep hi,?_,fun a ha => (hi.constant a ha).trans (h.mem a ha)⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> rw [hm _ (by unfold stable invariantAddr;decide)]
    exact h.fields.args.dest
    exact h.fields.args.lo
    exact h.fields.args.hi
    exact h.fields.args.carry
  all_goals rw [hm _ (by unfold stable invariantAddr;decide)]
  exact h.fields.idx
  exact h.fields.len
  exact h.fields.sh
  exact h.fields.height

structure Response (s : MachineState) (ans : Answer) : Prop where
  low : s.getMem 16319576 = ans.extractLsb' 0 64
  mid : s.getMem 16319584 = b ans
  high : s.getMem 16319592 = c ans

theorem receive_parent {s u : MachineState} {f : ℕ → Word} (ans : Answer)
    (hm : ∀ a, u.getMem a = storeBlock s cutOut f a) (hd : u.getReg .x12 = reply) :
    Stable s (writeHash u ans) ∧ Response (writeHash u ans) ans := by
  have hw := writeHash_getMem_words u ans
  rw [hd] at hw
  refine ⟨?_,hw.1,hw.2.1,hw.2.2.1⟩
  intro a ha
  rw [writeHash_getMem_ne,hm,storeBlock]
  · repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold stable invariantAddr;decide))]
  all_goals rw [hd];intro he;subst a;exact absurd ha (by unfold stable invariantAddr;decide)

structure ReplyAt (s : MachineState) (l i : ℕ) (ans : Answer) : Prop extends Response s ans where
  pc : s.pc = 0x2b14
  regs : Across s l i
  off : s.getReg .x13 = BitVec.ofNat 64 (8*l)

theorem send_first {s : MachineState} {l i : ℕ} {q : Block} (hp : s.pc = 0x2aa0)
    (h : Across s l i) (ho : s.getReg .x13 = BitVec.ofNat 64 (8*l))
    (hq : S2795.Wire.packWords 8 (firstWords s) = q) :
    SimRun verifyImage s (ask q) 29 (fun u ans c =>
      ReplyAt u l i ans ∧ Stable s u ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 158) := by
  obtain ⟨hs,hr,h₅,h₁,h₂,h₃,h₁₃⟩ := first_send hp h
  have hv : hashArgumentsValid (sentParent s) = true :=
    hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx : hashInput (sentParent s) = asQuery q := by
    rw [read_block (first_store (s:=s) h.fp) (by decide) (by decide) h₁ h₂,hq]
  have he : fetch verifyImage (sentParent s) = some (.base .ECALL) := by
    unfold fetch;rw [show (sentParent s).pc = 0x2b10 from rfl];rfl
  refine (SimRun.steps_then hs (SimRun.of_hash he h₅ hv hx)).conseq le_rfl ?_
  rintro u ans fee ⟨cost,⟨rfl,rfl⟩,_,rfl⟩ _
  obtain ⟨hm,hw⟩ := receive_parent ans (first_store h.fp) h₃
  exact ⟨⟨hw,(writeHash_pc _ _).trans (by rfl),hr.write _,
    (writeHash_getReg _ _ _).trans (h₁₃.trans ho)⟩,hm,rfl,rfl,rfl⟩

def firstParent (p : Pos) (z : HTFields) (l : ℕ) (x sib : Node) : Block :=
  HT.parent l (HT.tree p l) (HT.index p l/2) (HT.shallow p l) (HT.nonce z l)
    (orient ((HT.index p l).testBit 0) x sib)

theorem first_parent {r s u : MachineState} {p : Pos} {z : HTFields} {l top : ℕ}
    {ds : List ℕ} {sib x : Node} (hl : l < 4) (hg : Geometry s p l) (hc : Coordinates s p l)
    (h : AtPath r s z l top ds sib) (hu : ToParent s u p z l top x) :
    SimRun verifyImage u (ask (firstParent p z l x sib)) 63
      (fun v ans fee => ReplyAt v l (HT.index p l/2) ans ∧ StackInfo s v p l top ∧
        fee.calls = 1 ∧ fee.blocks = 1 ∧ fee.cycles ≤ 201) := by
  obtain ⟨v,hv,pv,gv,ax,ay,az,mv⟩ := sibling_step hl hg h hu
  obtain ⟨t,n,ht,hn,pt,gt,tx,ty,mt⟩ := order_siblings pv gv ax ay az
  have hm : PathChains.constants s t :=
    fun a ha => (congrFun (mt.trans mv) a).trans (hu.mem a ha)
  have hq := first_packet (pair:=orient ((HT.index p l).testBit 0) x sib) hl gt (hm.coord hl hc) tx ty
  obtain ⟨hz,gz,oz,mz⟩ := tag_parent hl pt gt
  have hh := send_first (s:=tagged t) rfl gz oz hq
  refine (SimRun.steps_then ((hv.trans ht).trans hz) hh).conseq (by omega) ?_
  rintro a ans cost ⟨fee,⟨ha,hma,hc,hb,hy⟩,_,rfl⟩ _
  have hm' : Stable u a := fun b h =>
    (hma b h).trans (congrFun (mz.trans (mt.trans mv)) b)
  refine ⟨ha,hm'.stack hu.toStackInfo,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

end PathVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace PathVerify
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains

theorem pathLen_bounds (p : Pos) {l : ℕ} (hl : l < 4) :
    8 ≤ HT.pathLen p l ∧ HT.pathLen p l ≤ 10 := by
  unfold HT.pathLen HT.shallow
  split <;> interval_cases l <;> decide

theorem skip_bound (p : Pos) {l j : ℕ} (hl : l < 4) (hj : j < HT.slotCount p l) :
    HT.skip p l j ≤ 19 := by
  have hn := pathLen_bounds p hl
  rw [HT.slotCount] at hj
  rw [HT.skip]
  split
  · decide
  · have h : HT.pathLen p l - j - 2 < 8 := by omega
    generalize HT.pathLen p l - j - 2 = i at *
    interval_cases l <;> interval_cases i <;> decide

theorem slot_offset (p : Pos) {l j : ℕ} (hl : l < 4) (hj : j < HT.slotCount p l) :
    HT.startSlot p l+j < 32 ∧
    HT.streamOff p (HT.startSlot p l+j+1) =
      HT.streamOff p (HT.startSlot p l+j) + (120 - HT.skip p l j) := by
  obtain ⟨hi,hv⟩ := slot_at p hl hj
  refine ⟨lt_of_lt_of_le hi (slot_bounds p).1,?_⟩
  rw [HT.streamOff,List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append,← hv,
    List.getD_eq_getElem _ _ hi]
  rfl

theorem stream_small (p : Pos) {k : ℕ} (hk : k < 32) : HT.streamOff p k ≤ 3720 := by
  have h (xs : List ℕ) : (xs.map (120-·)).sum ≤ 120*xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => rw [List.map_cons,List.sum_cons,List.length_cons];omega
  refine (h ((HT.slotBits p).take k)).trans ?_
  rw [List.length_take];omega

/-- Align two consecutive words to an arbitrary bit offset. -/
def slice (x j : ℕ) : Word := lo64 (x / 2^j)

theorem join_slice (x k : ℕ) (hk : k < 64) :
    (hi64 x <<< (64-k)) ||| (lo64 x >>> k) = slice x k := by
  have e : (2:ℕ)^64 = 2^k * 2^(64-k) := by rw [← pow_add,show k+(64-k)=64 by omega]
  have h : (lo64 x >>> k).toNat = x / 2^k % 2^(64-k) := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,lo_nat,e,Nat.mod_mul_right_div_self]
  have h' : (lo64 x >>> k).toNat < 2^(64-k) := by
    rw [h];apply Nat.mod_lt;exact Nat.two_pow_pos _
  rw [BitVec.toNat_eq,BitVec.or_comm,concatenate _ _ _ k (by omega) h',h,hi_nat,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hk.le),slice,lo_nat]
  conv => rhs;rw [e,Nat.mul_comm (2^k),Nat.mod_mul,Nat.div_div_eq_div_mul,← e]
  rw [Nat.mul_comm (2^(64-k))]

theorem shift_count (a : Word) : (~~~a).toNat % 64 = 63 - a.toNat % 64 := by
  rw [BitVec.toNat_not];have := a.isLt;omega

theorem join_dynamic {a : Word} {j : ℕ} (h : a.toNat = j) (x : ℕ) :
    ((hi64 x <<< 1) <<< ((~~~a).toNat % 64)) ||| (lo64 x >>> (a.toNat % 64)) =
      slice x (j % 64) := by
  rw [shift_count,h,← BitVec.shiftLeft_add,show 1+(63-j%64)=64-j%64 by omega]
  exact join_slice _ _ (by omega)

def streamWord (z : HTFields) (n : ℕ) := slice (HT.stream z) (64*n)

theorem stream_next (z : HTFields) (n : ℕ) :
    streamWord z (n+1) = hi64 (HT.stream z / 2^(64*n)) := by
  rw [streamWord,slice,hi64,lo64,Nat.div_div_eq_div_mul,← pow_add,Nat.mul_succ]

theorem slice_add (x j k : ℕ) : slice (x/2^j) k = slice x (j+k) := by
  rw [slice,slice,Nat.div_div_eq_div_mul,← pow_add]

theorem stream_pair (z : HTFields) {a : Word} {j : ℕ} (h : a.toNat = j) (k : ℕ) :
    ((streamWord z (j/64+k+1) <<< 1) <<< ((~~~a).toNat % 64)) |||
      (streamWord z (j/64+k) >>> (a.toNat % 64)) = slice (HT.stream z) (j+64*k) := by
  rw [stream_next,streamWord,slice,join_dynamic h,slice_add]
  congr 1;omega

/-- 32 instructions, 35 ordinary cycles. -/
def beforeClimbCode : List (BitVec 32) := [
  0xd1043503#32, 0x00000313#32, 0xd1843603#32, 0xd0840593#32, 0x00e57533#32,
  0x08700393#32, 0x02767633#32, 0x03861613#32, 0x00a66533#32, 0xcb043e03#32,
  0xffee0e13#32, 0xcd043603#32, 0x01361e93#32, 0x02d65613#32, 0xcd843283#32,
  0x01329293#32, 0x00566f33#32, 0xcc043603#32, 0x00d60633#32, 0xcb843683#32,
  0x40d60633#32, 0x00f912b7#32, 0xa4028293#32, 0x00560633#32, 0xffe60f93#32,
  0x00300993#32, 0x00012a37#32, 0x00011ab7#32, 0x080a8a93#32, 0x00012b37#32,
  0x0005b583#32, 0x03391c63#32]

shrincs_block beforeClimbRun := symRun {noAlias := true} beforeClimbCode 0x1000#64 32

theorem beforeClimb_at : CodeAt verifyImage 0x2b14#64 beforeClimbCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def testTopCode : List (BitVec 32) := [
  0x026e1a63#32]

shrincs_block testTopRun := symRun {noAlias := true} testTopCode 0x1000#64 1

theorem testTop_at : CodeAt verifyImage 0x2b94#64 testTopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def pickTopCode : List (BitVec 32) := [
  0x02d59613#32, 0x02d65613#32, 0x01d66bb3#32, 0x000f0493#32, 0x0018f613#32,
  0x12061263#32]

shrincs_block pickTopRun := symRun {noAlias := true} pickTopCode 0x1000#64 6

theorem pickTop_at : CodeAt verifyImage 0x2b98#64 pickTopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def testSkipCode : List (BitVec 32) := [
  0x00030663#32]

shrincs_block testSkipRun := symRun {noAlias := true} testSkipCode 0x1000#64 1

theorem testSkip_at : CodeAt verifyImage 0x2bc8#64 testSkipCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def skipJumpCode : List (BitVec 32) := [
  0x0080006f#32]

shrincs_block skipJumpRun := symRun {noAlias := true} skipJumpCode 0x1000#64 1

theorem skipJump_at : CodeAt verifyImage 0x2bd0#64 skipJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def skipZeroCode : List (BitVec 32) := [
  0x00000613#32]

shrincs_block skipZeroRun := symRun {noAlias := true} skipZeroCode 0x1000#64 1

theorem skipZero_at : CodeAt verifyImage 0x2bd4#64 skipZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def windowCode : List (BitVec 32) := [
  0x4d8a3283#32, 0x0032d493#32, 0xff84f493#32, 0x009a8d33#32, 0x000d3483#32,
  0x03f2fd93#32, 0x04028b93#32, 0x040d8263#32]

shrincs_block windowRun := symRun {noAlias := true} windowCode 0x1000#64 8

theorem window_at : CodeAt verifyImage 0x2bd8#64 windowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 16 instructions, 16 ordinary cycles. -/
def movingCode : List (BitVec 32) := [
  0x008d3d03#32, 0x0054d4b3#32, 0x001d1d13#32, 0xfff2cd93#32, 0x003bdb93#32,
  0xff8bfb93#32, 0x017a8bb3#32, 0x000bb083#32, 0x008bbb83#32, 0x01bd1d33#32,
  0x009d64b3#32, 0x0050dd33#32, 0x001b9b93#32, 0x01bb9bb3#32, 0x01abe0b3#32,
  0x0100006f#32]

shrincs_block movingRun := symRun {noAlias := true} movingCode 0x1000#64 16

theorem moving_at : CodeAt verifyImage 0x2bf8#64 movingCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def alignedReadCode : List (BitVec 32) := [
  0x003bdb93#32, 0x017a8bb3#32, 0x000bb083#32]

shrincs_block alignedReadRun := symRun {noAlias := true} alignedReadCode 0x1000#64 3

theorem alignedRead_at : CodeAt verifyImage 0x2c38#64 alignedReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def slotPrepCode : List (BitVec 32) := [
  0x4e0b3d83#32, 0x001d8b93#32, 0x4f7b3023#32, 0xfc060d13#32, 0x00c49bb3#32,
  0x000d4663#32]

shrincs_block slotPrepRun := symRun {noAlias := true} slotPrepCode 0x1000#64 6

theorem slotPrep_at : CodeAt verifyImage 0x2c44#64 slotPrepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def slotMoveCode : List (BitVec 32) := [
  0x00c090b3#32, 0xfff64693#32, 0x0014d493#32, 0x00d4d6b3#32, 0x00d0e4b3#32]

shrincs_block slotMoveRun := symRun {noAlias := true} slotMoveCode 0x1000#64 5

theorem slotMove_at : CodeAt verifyImage 0x2c64#64 slotMoveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 22 instructions, 22 ordinary cycles. -/
def slotJoinCode : List (BitVec 32) := [
  0x08ed8693#32, 0x00369d93#32, 0x00569693#32, 0x41b686b3#32, 0x00dc86b3#32,
  0x0006b683#32, 0x03869693#32, 0x43fd5d13#32, 0x017d7bb3#32, 0x00849493#32,
  0x0084d493#32, 0x0096e4b3#32, 0xfff00693#32, 0x00c696b3#32, 0xfff6c693#32,
  0x00d5f6b3#32, 0x0176ebb3#32, 0x40c28633#32, 0x07860613#32, 0x4cca3c23#32,
  0x0018f613#32, 0xee0602e3#32]

shrincs_block slotJoinRun := symRun {noAlias := true} slotJoinCode 0x1000#64 22

theorem slotJoin_at : CodeAt verifyImage 0x2c78#64 slotJoinCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def slotEvenCode : List (BitVec 32) := [
  0x00048613#32, 0x000b8293#32, 0x00050493#32, 0x00058b93#32, 0x106e1e63#32]

shrincs_block slotEvenRun := symRun {noAlias := true} slotEvenCode 0x1000#64 5

theorem slotEven_at : CodeAt verifyImage 0x2bb0#64 slotEvenCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def doneEvenCode : List (BitVec 32) := [
  0x1d40006f#32]

shrincs_block doneEvenRun := symRun {noAlias := true} doneEvenCode 0x1000#64 1

theorem doneEven_at : CodeAt verifyImage 0x2bc4#64 doneEvenCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def slotOddCode : List (BitVec 32) := [
  0x00050613#32, 0x00058293#32, 0x0c6e0063#32]

shrincs_block slotOddRun := symRun {noAlias := true} slotOddCode 0x1000#64 3

theorem slotOdd_at : CodeAt verifyImage 0x2cd0#64 slotOddCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def mergeTagCode : List (BitVec 32) := [
  0x000c3503#32, 0x0007b583#32, 0x0018d893#32, 0x00130313#32, 0x00a30533#32,
  0x00a59593#32, 0x02f89693#32, 0x03951513#32, 0x00b6e5b3#32, 0x00a5e533#32,
  0x01056533#32, 0x00750513#32]

shrincs_block mergeTagRun := symRun {noAlias := true} mergeTagCode 0x1000#64 12

theorem mergeTag_at : CodeAt verifyImage 0x2cdc#64 mergeTagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 23 instructions, 23 ordinary cycles. -/
def mergeSendCode : List (BitVec 32) := [
  0xf2a43c23#32, 0x028b9513#32, 0xf4a43023#32, 0x018bd513#32, 0x02849593#32,
  0x00a5e533#32, 0xf4a43423#32, 0x0184d493#32, 0x02929513#32, 0x00956533#32,
  0xf4a43823#32, 0x0172d513#32, 0x02961593#32, 0x00a5e533#32, 0xf4a43c23#32,
  0x01765613#32, 0xf6c43023#32, 0xf6043423#32, 0xf6043823#32, 0xf3840513#32,
  0x04000593#32, 0xce840613#32, 0x00000293#32]

shrincs_block mergeSendRun := symRun {noAlias := true} mergeSendCode 0x1000#64 23

theorem mergeSend_at : CodeAt verifyImage 0x2d0c#64 mergeSendCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 13 ordinary cycles. -/
def mergeReadCode : List (BitVec 32) := [
  0xcf043503#32, 0xcf843603#32, 0xce840593#32, 0x00e57533#32, 0x02767633#32,
  0x03861613#32, 0x00a66533#32, 0xffff8f93#32, 0x0005b583#32, 0xe13902e3#32]

shrincs_block mergeReadRun := symRun {noAlias := true} mergeReadCode 0x1000#64 10

theorem mergeRead_at : CodeAt verifyImage 0x2d6c#64 mergeReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def againCode : List (BitVec 32) := [
  0xe35ff06f#32]

shrincs_block againRun := symRun {noAlias := true} againCode 0x1000#64 1

theorem again_at : CodeAt verifyImage 0x2d94#64 againCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def savePairCode : List (BitVec 32) := [
  0xce043503#32, 0x00953423#32, 0x00053823#32, 0x00553c23#32, 0x02c53023#32,
  0x02053423#32, 0x01753023#32]

shrincs_block savePairRun := symRun {noAlias := true} savePairCode 0x1000#64 7

theorem savePair_at : CodeAt verifyImage 0x2d98#64 savePairCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def restorePathCode : List (BitVec 32) := [
  0x36813083#32, 0x36013403#32, 0x35813483#32, 0x35013903#32, 0x34813983#32,
  0x34013a03#32, 0x33813a83#32, 0x33013b03#32, 0x32813b83#32, 0x32013c03#32,
  0x31813c83#32, 0x31013d03#32, 0x30813d83#32, 0x37010113#32]

shrincs_block restorePathRun := symRun {noAlias := true} restorePathCode 0x1000#64 14

theorem restorePath_at : CodeAt verifyImage 0x2db4#64 restorePathCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def streamBase : Word := 69760
def offPtr : Word := 74968
def slotPtr : Word := 74976
def alignedOffset (a : Word) := (a >>> 3) &&& 18446744073709551608#64
def winPC (j : ℕ) : Word := if j % 64 = 0 then 0x2c38 else 0x2bf8

theorem window_offset {a : Word} {j : ℕ} (ha : a.toNat = j) :
    alignedOffset a = BitVec.ofNat 64 (8*(j/64)) := by
  have hh : 18446744073709551608#64 = ~~~7#64 := by decide
  rw [alignedOffset,hh]
  have ht : (a >>> 3) &&& 7#64 = BitVec.ofNat 64 (j/8%8) := by
    rw [BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      ha,show (7#64).toNat = 2^3-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat]
    omega
  have he : (a >>> 3) &&& ~~~7#64 = (a >>> 3) - ((a >>> 3) &&& 7#64) := by
    rw [eq_sub_iff_add_eq,BitVec.add_eq_or_of_and_eq_zero]
    · rw [← BitVec.and_or_distrib_left,BitVec.not_or_self,BitVec.and_allOnes]
    · rw [BitVec.and_assoc,← BitVec.and_assoc (~~~7#64),BitVec.and_comm (~~~7#64),
        BitVec.and_assoc (a >>> 3),show ~~~7#64 &&& 7#64 = 0#64 by decide,BitVec.and_zero,BitVec.and_zero]
  rw [he,ht,BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,ha]
  have := a.isLt;omega

def source (s : MachineState) (z : HTFields) : Prop :=
  ∀ k, k < 62 → s.getMem (cell streamBase k) = streamWord z k

theorem source_valid (k : ℕ) (hk : k < 62) :
    accessValid (cell streamBase k) 8 = true :=
  cell_valid (by unfold room;decide : room streamBase 62) hk

theorem mod64 {a : Word} {j : ℕ} (ha : a.toNat = j) :
    (a &&& 63#64).toNat = j%64 := by
  rw [BitVec.toNat_and,ha,show (63#64).toNat = 2^6-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]

theorem add64 {a : Word} {j : ℕ} (ha : a.toNat = j) (hj : j ≤ 3720) :
    (a + 64#64).toNat = j+64 := by
  rw [BitVec.toNat_add,ha,show (64#64).toNat=64 by rfl];omega

def winRegs : List Reg := [.x5,.x9,.x23,.x26,.x27]

structure Window (s : MachineState) (z : HTFields) (j : ℕ) : Prop where
  pc : s.pc = winPC j
  ptr : s.getReg .x21 = streamBase
  off : (s.getReg .x5).toNat = j
  addr : s.getReg .x26 = cell streamBase (j/64)
  low : s.getReg .x9 = streamWord z (j/64)
  rem : s.getReg .x27 = s.getReg .x5 &&& 63#64
  plus : (s.getReg .x23).toNat = j+64
  data : source s z

theorem window_steps {s : MachineState} {z : HTFields} {j : ℕ}
    (hp : s.pc = 0x2bd8) (hs : source s z) (hj : j ≤ 3720)
    (ha : s.getReg .x20 = 73728) (hb : s.getReg .x21 = streamBase)
    (ho : (s.getMem offPtr).toNat = j) :
    ∃ u, Steps verifyImage s 8 8 u ∧ Window u z j ∧ RegsPreserved winRegs s u ∧ u.mem = s.mem := by
  have hm := window_offset ho
  unfold alignedOffset at hm
  have h1 : (73728 : Word) + 1240#64 = offPtr := rfl
  have hv : windowRun.res.obligs s := by
    simp only [Result.obligs,windowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      ha,hb,h1,show (3#64).toNat % 64 = 3 by rfl,hm,show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨source_valid _ (by omega : j/64 < 62),by decide⟩
  have hh := symRun_reloc windowRun rfl window_at s hp hv
  have hz : s.getMem offPtr &&& 63#64 = 0#64 ↔ j%64 = 0 := by
    rw [BitVec.toNat_eq,mod64 ho];rfl
  refine ⟨_,hh,⟨?_,hb,?_,?_,?_,?_,?_,hs⟩,SymState.regsPreserved rfl _ _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,windowRun.res,RegFile.get,
    E.eval,BinOp.eval,CmpOp.eval,ha,hb,h1,show (3#64).toNat % 64 = 3 by rfl,
    hm,show 0#64 = (0 : Word) by rfl]
  · simp only [beq_iff_eq,show (0 : Word) = 0#64 by rfl,hz,winPC]
    split <;> rfl
  · exact ho
  · rfl
  · exact hs _ (by omega)
  · exact add64 ho hj

def movingRegs : List Reg := [.x1,.x9,.x23,.x26,.x27]

structure Aligned (s : MachineState) (z : HTFields) (j : ℕ) : Prop where
  pc : s.pc = 0x2c44
  low : s.getReg .x9 = slice (HT.stream z) j
  high : s.getReg .x1 = slice (HT.stream z) (j+64)
  off : (s.getReg .x5).toNat = j

theorem across_words {s : MachineState} {z : HTFields} {j : ℕ}
    (h : Window s z j) (hj : j ≤ 3720) (hr : j%64 ≠ 0) :
    ∃ u, Steps verifyImage s 16 16 u ∧ Aligned u z j ∧ RegsPreserved movingRegs s u ∧
      u.mem = s.mem := by
  have hp := h.pc
  rw [winPC,if_neg hr] at hp
  have he := window_offset h.plus
  rw [show (j+64)/64 = j/64+1 by omega] at he
  unfold alignedOffset at he
  have hm : streamBase + BitVec.ofNat 64 (8*(j/64+1)) = cell streamBase (j/64+1) := rfl
  have ho : movingRun.res.obligs s := by
    simp only [Result.obligs,movingRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.addr,h.ptr,show (3#64).toNat % 64 = 3 by rfl,he,hm,show 0#64 = (0 : Word) by rfl,
      add_zero,cell_next]
    exact ⟨source_valid _ (by omega : j/64+1+1 < 62),source_valid _ (by omega : j/64+1 < 62),
      source_valid _ (by omega : j/64+1 < 62)⟩
  have hh := symRun_reloc movingRun rfl moving_at s hp ho
  refine ⟨_,hh,⟨rfl,?_,?_,h.off⟩,SymState.regsPreserved rfl _ _,rfl⟩
  all_goals simp only [SymState.toState_getReg,movingRun.res,RegFile.get,E.eval,BinOp.eval,
    h.addr,h.ptr,h.low,show (3#64).toNat % 64 = 3 by rfl,he,hm,show 0#64 = (0 : Word) by rfl,
    cell_next,h.data _ (by omega : j/64+1 < 62),h.data _ (by omega : j/64+1+1 < 62),
    show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,BitVec.xor_allOnes]
  · exact stream_pair z h.off 0
  · exact stream_pair z h.off 1

theorem whole_words {s : MachineState} {z : HTFields} {j : ℕ}
    (h : Window s z j) (hj : j ≤ 3720) (hr : j%64 = 0) :
    ∃ u, Steps verifyImage s 3 3 u ∧ Aligned u z j ∧ RegsPreserved movingRegs s u ∧
      u.mem = s.mem := by
  have hp := h.pc
  rw [winPC,if_pos hr] at hp
  have he : s.getReg .x23 >>> 3 = BitVec.ofNat 64 (8*(j/64+1)) := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,h.plus,BitVec.toNat_ofNat]
    omega
  have ho : alignedReadRun.res.obligs s := by
    simp only [Result.obligs,alignedReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.ptr,show (3#64).toNat % 64 = 3 by rfl,he,show 0#64 = (0 : Word) by rfl,add_zero]
    exact source_valid _ (by omega : j/64+1 < 62)
  have hh := symRun_reloc alignedReadRun rfl alignedRead_at s hp ho
  refine ⟨_,hh,⟨rfl,?_,?_,h.off⟩,SymState.regsPreserved rfl _ _,rfl⟩
  · change s.getReg .x9 = _
    rw [h.low,streamWord,show 64*(j/64)=j by omega]
  · simp only [SymState.toState_getReg,alignedReadRun.res,RegFile.get,E.eval,BinOp.eval,
      h.ptr,show (3#64).toNat % 64 = 3 by rfl,he]
    have hv := h.data _ (by omega : j/64+1 < 62)
    rw [streamWord,show 64*(j/64+1)=j+64 by omega] at hv
    exact hv

def readWindowRegs : List Reg := .x1 :: winRegs

theorem read_window {s : MachineState} {z : HTFields} {j : ℕ}
    (hp : s.pc = 0x2bd8) (hs : source s z) (hj : j ≤ 3720)
    (ha : s.getReg .x20 = 73728) (hb : s.getReg .x21 = streamBase)
    (ho : (s.getMem offPtr).toNat = j) :
    ∃ u n, Steps verifyImage s n n u ∧ n ≤ 24 ∧ Aligned u z j ∧
      RegsPreserved readWindowRegs s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,cv,gv,mv⟩ := window_steps hp hs hj ha hb ho
  obtain ⟨u,n,hu,hn,cu,gu,mu⟩ : ∃ u n, Steps verifyImage v n n u ∧ n ≤ 16 ∧
      Aligned u z j ∧ RegsPreserved movingRegs v u ∧ u.mem = v.mem := by
    by_cases he : j%64=0
    · obtain ⟨u,hu,cu⟩ := whole_words cv hj he
      exact ⟨u,3,hu,by decide,cu⟩
    · obtain ⟨u,hu,cu⟩ := across_words cv hj he
      exact ⟨u,16,hu,le_rfl,cu⟩
  exact ⟨_,_,hv.trans hu,by omega,cu,gv.trans gu (by simp [readWindowRegs,winRegs])
    (by simp [readWindowRegs,winRegs,movingRegs]),mu.trans mv⟩

end PathVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace PathVerify
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains

def lowMask (k : ℕ) := ~~~(18446744073709551615#64 <<< k)
def spliceHigh (a b : Word) (k : ℕ) := (b <<< k) ||| ((a >>> 1) >>> (63-k))

theorem masked_nat (a : Word) {k : ℕ} (hk : k ≤ 19) :
    (a &&& lowMask k).toNat = a.toNat % 2^k := by
  have he : (lowMask k).toNat = 2^k-1 := by interval_cases k <;> decide
  rw [BitVec.toNat_and,he,Nat.and_two_pow_sub_one_eq_mod]

theorem middle_spec (x : ℕ) {k : ℕ} (hk : k ≤ 19) :
    spliceHigh (lo64 x) (hi64 x) k = slice x (64-k) := by
  have he : ((lo64 x >>> 1) >>> (63-k)) = lo64 x >>> (64-k) := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul,← pow_add,show 1+(63-k)=64-k by omega]
  rw [spliceHigh,he]
  by_cases hn : k = 0
  · subst k
    have hh : lo64 x >>> 64 = 0#64 := by
      rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lo64 x).isLt];rfl
    rw [Nat.sub_zero,hh,BitVec.or_zero,BitVec.shiftLeft_zero];rfl
  · have hh := join_slice x (64-k) (by omega)
    rw [show 64-(64-k) = k by omega] at hh
    exact hh

theorem low_part {a : Word} {x : ℕ} (ha : a.toNat = x % 2^64) {k : ℕ} (hk : k ≤ 19) :
    (a &&& lowMask k).toNat = x % 2^k := by
  rw [masked_nat _ hk,ha,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

theorem low_of_triple {a b c : Word} {x : Node}
    (h : FtsVerify.Triple.Holds ⟨a,b,c⟩ x) : a.toNat = x.toNat % 2^64 := by
  rw [FtsVerify.Triple.value h]
  have := a.isLt
  dsimp;omega

theorem splice_value (n : ℕ) {k : ℕ} (hk : k ≤ 19) (h a : Word) (hh : h.toNat < 256) :
    let u := (a &&& lowMask k) ||| (lo64 n <<< k)
    let v := (h <<< 56) ||| ((spliceHigh (lo64 n) (hi64 n) k) &&& 0x00ffffffffffffff)
    u.toNat + v.toNat * 2^64 =
      h.toNat * 2^120 + (n % 2^(120-k)) * 2^k + (a.toNat % 2^k) := by
  have hm : (a &&& lowMask k).toNat < 2^k := by
    rw [masked_nat _ hk];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have he : ((spliceHigh (lo64 n) (hi64 n) k) &&& 0x00ffffffffffffff).toNat =
      n / 2^(64-k) % 2^56 := by
    rw [middle_spec n hk,BitVec.toNat_and,show (0x00ffffffffffffff : Word).toNat = 2^56-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod,slice,lo_nat,Nat.mod_mod_of_dvd _ (by decide)]
  have hv : ((spliceHigh (lo64 n) (hi64 n) k) &&& 0x00ffffffffffffff).toNat < 2^56 := by
    rw [he];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  dsimp only
  rw [concatenate _ _ k (64-k) (by omega) hm,masked_nat _ hk,lo_nat,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)),BitVec.or_comm (h <<< 56),
    concatenate _ _ 56 8 rfl hv,he,Nat.mod_eq_of_lt (show h.toNat < 2^8 from hh),
    show (2:ℕ)^(120-k) = 2^(64-k)*2^56 by rw [← pow_add,show 64-k+56=120-k by omega],
    Nat.mod_mul (a:=2^(64-k)) (b:=2^56)]
  have hz : (2:ℕ)^64 = 2^(64-k)*2^k := by rw [← pow_add,show 64-k+k=64 by omega]
  rw [hz,show (2:ℕ)^120 = 2^56 * (2^(64-k)*2^k) by rw [← hz];rfl]
  ring

def recovered (w v h a : Word) (k : ℕ) : FtsVerify.Triple :=
  ⟨(a &&& lowMask k) ||| (w <<< k),
   (h <<< 56) ||| ((spliceHigh w v k) &&& 0x00ffffffffffffff),0⟩

theorem sibling_spec {z : HTFields} {p : Pos} {l j : ℕ} {x : Node} {w v h a : Word}
    (hl : l < 4) (hj : j < HT.slotCount p l)
    (hw : w = slice (HT.stream z) (HT.streamOff p (HT.startSlot p l+j)))
    (hv : v = slice (HT.stream z) (HT.streamOff p (HT.startSlot p l+j)+64))
    (hh : h.toNat = HT.hi z (HT.startSlot p l+j)) (ha : a.toNat = x.toNat%2^64) :
    (recovered w v h a (HT.skip p l j)).Holds (HT.sibling p z l j x) := by
  let i := HT.startSlot p l+j
  let n := HT.stream z / 2^(HT.streamOff p i)
  have hk := skip_bound p hl hj
  have hb : h.toNat < 256 := by
    rw [hh,HT.hi]
    split
    · rename_i e
      exact lt_of_lt_of_le (z.2.2.2.2.1 ⟨_,e⟩).isLt (by decide : A ≤ 256)
    · decide
  have he : v = hi64 n := by rw [hv,← slice_add];rfl
  have he' : w = lo64 n := hw
  have hs := splice_value n hk h a hb
  rw [hh,ha,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : HT.skip p l j ≤ 64))] at hs
  rw [he,he']
  refine ⟨?_,by change (0 : Word).toNat < 2;decide⟩
  simp only [recovered,registers,show (0 : Word).toNat=0 by rfl,zero_mul,add_zero]
  exact congrArg (BitVec.ofNat 129) hs

theorem sign_mask {k : Word} (hk : k.toNat ≤ 19) :
    BitVec.sshiftRight (k + 18446744073709551552#64) 63 = BitVec.allOnes 64 := by
  have he : k = BitVec.ofNat 64 k.toNat := by simp
  generalize k.toNat = j at *
  rw [he]
  interval_cases j <;> decide

def staged (s : MachineState) := slotPrepRun.res.st.toState s 0x2c64
def shifted (s : MachineState) := slotMoveRun.res.st.toState (staged s) 0x2c78
def stageRegs : List Reg := [.x1,.x9,.x13,.x23,.x26,.x27]

theorem small_signed {k : Word} (hk : k.toNat ≤ 19) :
    (k + 18446744073709551552#64).slt 0#64 = true := by
  have he : k = BitVec.ofNat 64 k.toNat := by simp
  generalize k.toNat = j at *
  rw [he]
  interval_cases j <;> decide

theorem shift_steps {s : MachineState} (hp : s.pc = 0x2c44)
    (hb : s.getReg .x22 = 73728) (hk : (s.getReg .x12).toNat ≤ 19) :
    Steps verifyImage s 11 11 (shifted s) ∧ RegsPreserved stageRegs s (shifted s) := by
  have ho : slotPrepRun.res.obligs s := by
    simp only [Result.obligs,slotPrepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hb]
    decide
  have hh := symRun_reloc slotPrepRun rfl slotPrep_at s hp ho
  have pc : slotPrepRun.res.pc.eval s + (0x2c44#64 - 0x1000#64) = 0x2c64 := by
    simp only [slotPrepRun.res,E.eval,BinOp.eval,CmpOp.eval,small_signed hk];rfl
  rw [pc] at hh
  have ht := symRun_reloc slotMoveRun rfl slotMove_at (staged s) rfl (by trivial)
  have h₁ : RegsPreserved stageRegs s (staged s) := SymState.regsPreserved rfl _ _
  have h₂ : RegsPreserved stageRegs (staged s) (shifted s) := SymState.regsPreserved rfl _ _
  exact ⟨hh.trans ht,fun r hr => (h₂ r hr).trans (h₁ r hr)⟩

structure Shifted (u : MachineState) (z : HTFields) (i j k : ℕ) : Prop where
  pc : u.pc = 0x2c78
  slot : u.getReg .x27 = BitVec.ofNat 64 i
  off : (u.getReg .x5).toNat = j
  skip : (u.getReg .x12).toNat = k
  neg : u.getReg .x26 = u.getReg .x12 + 18446744073709551552#64
  left : u.getReg .x23 = slice (HT.stream z) j <<< k
  right : u.getReg .x9 = spliceHigh (slice (HT.stream z) j) (slice (HT.stream z) (j+64)) k

theorem shift_values {s : MachineState} {z : HTFields} {i j k : ℕ}
    (h : Aligned s z j) (hb : s.getReg .x22 = 73728) (hs : s.getMem slotPtr = BitVec.ofNat 64 i)
    (hk : (s.getReg .x12).toNat = k) (he : k ≤ 19) :
    Shifted (shifted s) z i j k ∧
    ∀ a, (shifted s).getMem a = if a = slotPtr then BitVec.ofNat 64 (i+1) else s.getMem a := by
  have hh : (s.getReg .x12).toNat % 64 = k := by omega
  have ht : (~~~(s.getReg .x12)).toNat % 64 = 63-k := by rw [shift_count,hh]
  refine ⟨⟨rfl,?_,h.off,hk,rfl,?_,?_⟩,?_⟩
  · simp only [shifted,staged,SymState.toState_getReg,slotMoveRun.res,slotPrepRun.res,
      RegFile.get,E.eval,hb]
    exact hs
  · simp only [shifted,staged,SymState.toState_getReg,slotMoveRun.res,slotPrepRun.res,
      RegFile.get,E.eval,BinOp.eval,hh,h.low]
  · simp only [shifted,staged,SymState.toState_getReg,slotMoveRun.res,slotPrepRun.res,RegFile.get,
      E.eval,BinOp.eval,h.low,h.high,hh,show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,
      BitVec.xor_allOnes,ht];rfl
  · intro a
    simp only [shifted,staged,SymState.toState_getMem,slotMoveRun.res,slotPrepRun.res,memEval,
      Addr.eval,E.eval,BinOp.eval,hb,show (73728 : Word) + 1248#64 = slotPtr by rfl,hs,bv_ofNat_add]

def highAddr (i : ℕ) := FtsVerify.digit (142+i)
def hiOffset (w : Word) := ((w + 142#64) <<< 5) - ((w + 142#64) <<< 3)

theorem high_ptr {i : ℕ} (_hi : i < 32) :
    65552 + hiOffset (BitVec.ofNat 64 i) = highAddr i := by
  have he : BitVec.ofNat 64 i + 142#64 = BitVec.ofNat 64 (142+i) := by
    rw [bv_ofNat_add,Nat.add_comm]
  rw [hiOffset,he,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_sub,
    BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.shiftLeft_eq,highAddr,FtsVerify.digit,BitVec.toNat_ofNat,show (65552 : Word).toNat=65552 by rfl]
  omega

theorem high_bounds {i : ℕ} (hi : i < 32) :
    (highAddr i).toNat = 68960 + 24*i ∧ accessValid (highAddr i) 8 = true := by
  have he : (highAddr i).toNat = 68960 + 24*i := by
    rw [highAddr,FtsVerify.digit,BitVec.toNat_ofNat];omega
  refine ⟨he,accessValid_of_nat _ _ ?_ ?_⟩ <;> rw [he]
  · unfold MEMORY_BYTES;omega
  · omega

def orderPC (n : ℕ) : Word := if n.testBit 0 then 0x2cd0 else 0x2bb0
def completed (s : MachineState) (n : ℕ) := slotJoinRun.res.st.toState s (orderPC n)
def joinTemps : List Reg := [.x9,.x12,.x13,.x23,.x26,.x27]

theorem join_steps {s : MachineState} {z : HTFields} {i j k n : ℕ}
    (h : Shifted s z i j k) (hi : i < 32) (hb : s.getReg .x20 = 73728)
    (hf : s.getReg .x25 = 65552) (hn : (s.getReg .x17).toNat = n) :
    Steps verifyImage s 22 22 (completed s n) ∧ RegsPreserved joinTemps s (completed s n) := by
  have he := high_ptr hi
  unfold hiOffset at he
  have ho : slotJoinRun.res.obligs s := by
    simp only [Result.obligs,slotJoinRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.slot,hf,hb,show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,
      show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨by decide,(high_bounds hi).2⟩
  have hh := symRun_reloc slotJoinRun rfl slotJoin_at s h.pc ho
  have hp : slotJoinRun.res.pc.eval s + (0x2c78#64 - 0x1000#64) = orderPC n := by
    simp only [slotJoinRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,low_bit hn,orderPC]
    cases n.testBit 0 <;> rfl
  rw [hp] at hh
  exact ⟨hh,SymState.regsPreserved rfl _ _⟩

theorem update_offset {s : MachineState} {z : HTFields} {i j k n : ℕ}
    (h : Shifted s z i j k) (hb : s.getReg .x20 = 73728) (_hj : j ≤ 3720) (hk : k ≤ 19)
    (a : Word) :
    (completed s n).getMem a =
      if a = offPtr then BitVec.ofNat 64 (j+(120-k)) else s.getMem a := by
  have he : s.getReg .x5 - s.getReg .x12 + 120#64 = BitVec.ofNat 64 (j+(120-k)) := by
    rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_sub,h.off,h.skip,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat];omega
  rw [completed,SymState.toState_getMem]
  simp only [slotJoinRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hb,he];rfl

def siblingPair (v : MachineState) : FtsVerify.Triple :=
  ⟨v.getReg .x23,v.getReg .x9,0⟩

theorem joined_value {s : MachineState} {z : HTFields} {i j k : ℕ}
    (h : Shifted s z i j k) (hi : i < 32) (hk : k ≤ 19)
    (hf : s.getReg .x25 = 65552) (n : ℕ) :
    siblingPair (completed s n) =
      recovered (slice (HT.stream z) j) (slice (HT.stream z) (j+64))
        (s.getMem (highAddr i)) (s.getReg .x11) k := by
  have he := high_ptr hi
  unfold hiOffset at he
  have hm := sign_mask (show (s.getReg .x12).toNat ≤ 19 by rw [h.skip];exact hk)
  simp only [siblingPair,completed,SymState.toState_getReg,slotJoinRun.res,RegFile.get,E.eval,
    BinOp.eval,h.slot,hf,h.left,h.right,h.neg,show (3#64).toNat % 64 = 3 by rfl,
    show (5#64).toNat % 64 = 5 by rfl,show (8#64).toNat % 64 = 8 by rfl,
    show (63#64).toNat % 64 = 63 by rfl,he,hm,mask_mid,h.skip,Nat.mod_eq_of_lt (by omega : k < 64),
    show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,BitVec.xor_allOnes,BitVec.allOnes_and]
  rfl

structure Cursor (s : MachineState) (p : Pos) (i : ℕ) : Prop where
  slot : s.getMem slotPtr = BitVec.ofNat 64 i
  off : (s.getMem offPtr).toNat = HT.streamOff p i

structure PackedPath (s : MachineState) (z : HTFields) : Prop where
  src : source s z
  high : ∀ i, i < 32 → (s.getMem (highAddr i)).toNat = HT.hi z i

def ExceptCursor (s u : MachineState) :=
  ∀ a, a ≠ offPtr → a ≠ slotPtr → u.getMem a = s.getMem a

def extractRegs : List Reg := [.x1,.x5,.x9,.x12,.x13,.x23,.x26,.x27]

structure Extracted (s u : MachineState) (p : Pos) (z : HTFields) (l j n : ℕ) (x : Node) : Prop where
  pc : u.pc = orderPC n
  node : (siblingPair u).Holds (HT.sibling p z l j x)
  cursor : Cursor u p (HT.startSlot p l+j+1)
  regs : RegsPreserved extractRegs s u
  mem : ExceptCursor s u

theorem extract_sibling {s : MachineState} {p : Pos} {z : HTFields} {l j n : ℕ} {x : Node}
    (hl : l < 4) (hj : j < HT.slotCount p l)
    (hp : s.pc = 0x2bd8) (hr : Cursor s p (HT.startSlot p l+j)) (ht : PackedPath s z)
    (ha : s.getReg .x20 = 73728) (hb : s.getReg .x21 = streamBase)
    (hc : s.getReg .x22 = 73728) (hf : s.getReg .x25 = 65552)
    (hn : (s.getReg .x17).toNat = n) (hx : (s.getReg .x11).toNat = x.toNat%2^64)
    (hk : (s.getReg .x12).toNat = HT.skip p l j) :
    ∃ u m, Steps verifyImage s m m u ∧ m ≤ 57 ∧ Extracted s u p z l j n x := by
  obtain ⟨hi,ho⟩ := slot_offset p hl hj
  have hsmall := stream_small p hi
  have hskip := skip_bound p hl hj
  obtain ⟨v,m,hv,bv,cv,gv,mv⟩ := read_window hp ht.src hsmall ha hb hr.off
  have vc := (gv _ (by decide)).trans hc
  have vk : (v.getReg .x12).toNat = HT.skip p l j := by rw [gv _ (by decide),hk]
  have vs := (show v.getMem slotPtr = s.getMem slotPtr from congrFun mv _).trans hr.slot
  obtain ⟨hw,gw⟩ := shift_steps cv.pc vc (vk.le.trans hskip)
  obtain ⟨cw,mw⟩ := shift_values cv vc vs vk hskip
  have gw' : RegsPreserved extractRegs s (shifted v) :=
    gv.trans gw (by simp [readWindowRegs,winRegs,extractRegs]) (by simp [stageRegs,extractRegs])
  have wa := (gw' _ (by decide)).trans ha
  have wf := (gw' _ (by decide)).trans hf
  have wn : ((shifted v).getReg .x17).toNat = n := by rw [gw' _ (by decide),hn]
  obtain ⟨hu,gu⟩ := join_steps cw hi wa wf wn
  have hn' : highAddr (HT.startSlot p l+j) ≠ slotPtr := by
    rw [Ne,BitVec.toNat_eq,(high_bounds hi).1,show slotPtr.toNat = 74976 by rfl];omega
  have hm (a : Word) : v.getMem a = s.getMem a := congrFun mv a
  have hh : ((shifted v).getMem (highAddr (HT.startSlot p l+j))).toNat =
      HT.hi z (HT.startSlot p l+j) := by
    rw [mw,if_neg hn',hm,ht.high _ hi]
  have mo := update_offset (n:=n) cw wa hsmall hskip
  refine ⟨_,_,(hv.trans hw).trans hu,by omega,rfl,?_,⟨?_,?_⟩,
    gw'.trans gu (fun _ he => he) (by simp [joinTemps,extractRegs]),?_⟩
  · rw [joined_value cw hi hskip wf]
    exact sibling_spec hl hj rfl rfl hh (by rw [gw' _ (by decide),hx])
  · rw [mo,if_neg (by decide),mw,if_pos rfl]
  · rw [mo,if_pos rfl,ho,bv_ofNat_toNat_of_lt (by omega)]
  · intro a h₁ h₂
    rw [mo,if_neg h₁,mw,if_neg h₂,hm]

end PathVerify
end ShrincsGolfCandidate.Match.Tapered.Native
