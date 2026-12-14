import ShrincsGolfCandidate.Match.Tapered.MachineReplay

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

namespace Search
open Init (word rowAddr row_offset row_valid row_nat)
namespace Fill

/-- 13 instructions, 13 ordinary cycles. -/
def saveCode : List (BitVec 32) := [
  0xfa010113#32, 0x04113c23#32, 0x04813823#32, 0x04913423#32, 0x05213023#32,
  0x03313c23#32, 0x03413823#32, 0x03513423#32, 0x03613023#32, 0x01713c23#32,
  0x01813823#32, 0x01913423#32, 0x06010413#32]

shrincs_block saveRun := symRun {noAlias := true} saveCode 0x20cc#64 13

theorem save_at : CodeAt keygenImage 0x20cc#64 saveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 19 ordinary cycles. -/
def initCode : List (BitVec 32) := [
  0xfff00593#32, 0x0205d913#32, 0x00451593#32, 0x00751613#32, 0x40b60633#32,
  0x00130a37#32, 0x498a0a13#32, 0x00ca09b3#32, 0x00151a93#32, 0x0409b683#32,
  0x0014cb37#32, 0x4a8b0b13#32, 0x00014bb7#32, 0x098b8b93#32, 0x006f2c37#32,
  0x9a8c0c13#32, 0x004f6cb7#32, 0xca8c8c93#32, 0x0e069063#32]

shrincs_block initRun := symRun {noAlias := true} initCode 0x2100#64 19

theorem init_at : CodeAt keygenImage 0x2100#64 initCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def enterMoreCode : List (BitVec 32) := [
  0x0309b503#32, 0x00157513#32, 0x015564b3#32, 0x00048513#32, 0x00000097#32,
  0x740080e7#32]

shrincs_block enterMoreRun := symRun {noAlias := true} enterMoreCode 0x214c#64 6

theorem enterMore_at : CodeAt keygenImage 0x214c#64 enterMoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def afterMoreCode : List (BitVec 32) := [
  0x14050463#32]

shrincs_block afterMoreRun := symRun {noAlias := true} afterMoreCode 0x2164#64 1

theorem afterMore_at : CodeAt keygenImage 0x2164#64 afterMoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 17 instructions, 17 ordinary cycles. -/
def comparePrepCode : List (BitVec 32) := [
  0x00068513#32, 0x0489b583#32, 0x0126f633#32, 0x00261693#32, 0x00dc86b3#32,
  0x00361713#32, 0x00561613#32, 0x40e60633#32, 0x00cb0633#32, 0x00063603#32,
  0x0125f733#32, 0x00371793#32, 0x00571713#32, 0x40f70733#32, 0x00eb0733#32,
  0x00073703#32, 0x0089b783#32]

shrincs_block comparePrepRun := symRun {noAlias := true} comparePrepCode 0x222c#64 17

theorem comparePrep_at : CodeAt keygenImage 0x222c#64 comparePrepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def compareLoadCode : List (BitVec 32) := [
  0x0006e683#32]


theorem compareLoad_at : CodeAt keygenImage 0x2270#64 compareLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def compareFinishCode : List (BitVec 32) := [
  0x00c74633#32, 0x00f67633#32, 0x04d9b023#32, 0xfa0614e3#32]

shrincs_block compareFinishRun := symRun {noAlias := true} compareFinishCode 0x2274#64 4

theorem compareFinish_at : CodeAt keygenImage 0x2274#64 compareFinishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def orderChoiceCode : List (BitVec 32) := [
  0x0309c603#32, 0x00167613#32, 0x00060663#32]

shrincs_block orderChoiceRun := symRun {noAlias := true} orderChoiceCode 0x2284#64 3

theorem orderChoice_at : CodeAt keygenImage 0x2284#64 orderChoiceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def orderOddCode : List (BitVec 32) := [
  0x00058613#32, 0x00c0006f#32]

shrincs_block orderOddRun := symRun {noAlias := true} orderOddCode 0x2290#64 2

theorem orderOdd_at : CodeAt keygenImage 0x2290#64 orderOddCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def orderEvenCode : List (BitVec 32) := [
  0x00050613#32, 0x00058513#32]

shrincs_block orderEvenRun := symRun {noAlias := true} orderEvenCode 0x2298#64 2

theorem orderEven_at : CodeAt keygenImage 0x2298#64 orderEvenCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def pairPackCode : List (BitVec 32) := [
  0x02051513#32, 0x012675b3#32, 0x00b56533#32]

shrincs_block pairPackRun := symRun {noAlias := true} pairPackCode 0x22a0#64 3

theorem pairPack_at : CodeAt keygenImage 0x22a0#64 pairPackCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def restoreCode : List (BitVec 32) := [
  0x05813083#32, 0x05013403#32, 0x04813483#32, 0x04013903#32, 0x03813983#32,
  0x03013a03#32, 0x02813a83#32, 0x02013b03#32, 0x01813b83#32, 0x01013c03#32,
  0x00813c83#32, 0x06010113#32, 0x00008067#32]

shrincs_block restoreRun := symRun {noAlias := true} restoreCode 0x22ac#64 13

theorem restore_at : CodeAt keygenImage 0x22ac#64 restoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 18 instructions, 18 ordinary cycles. -/
def appendPrepCode : List (BitVec 32) := [
  0x02051613#32, 0x01d65593#32, 0x01b65693#32, 0x40b686b3#32, 0x00db06b3#32,
  0x00449593#32, 0x00749713#32, 0x40b70733#32, 0x00ea0733#32, 0x06873783#32,
  0x0006b583#32, 0x06073683#32, 0x0309b803#32, 0xfff78793#32, 0x00b7f7b3#32,
  0x00d786b3#32, 0x00269693#32, 0x00db8733#32]

shrincs_block appendPrepRun := symRun {noAlias := true} appendPrepCode 0x2168#64 18

theorem appendPrep_at : CodeAt keygenImage 0x2168#64 appendPrepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def keyTestCode : List (BitVec 32) := [
  0x00072783#32]


theorem keyTest_at : CodeAt keygenImage 0x21b0#64 keyTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def appendCountCode : List (BitVec 32) := [
  0x00180813#32, 0x0309b823#32, 0x02065613#32, 0x04c9b423#32, 0x00078a63#32]

shrincs_block appendCountRun := symRun {noAlias := true} appendCountCode 0x21b4#64 5

theorem appendCount_at : CodeAt keygenImage 0x21b4#64 appendCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def tailAddrCode : List (BitVec 32) := [
  0x00dc0733#32]

shrincs_block tailAddrRun := symRun {noAlias := true} tailAddrCode 0x21c8#64 1

theorem tailAddr_at : CodeAt keygenImage 0x21c8#64 tailAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def tailLoadCode : List (BitVec 32) := [
  0x00076703#32]


theorem tailLoad_at : CodeAt keygenImage 0x21cc#64 tailLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def nextAddrCode : List (BitVec 32) := [
  0x00271713#32, 0x00ec8733#32]

shrincs_block nextAddrRun := symRun {noAlias := true} nextAddrCode 0x21d0#64 2

theorem nextAddr_at : CodeAt keygenImage 0x21d0#64 nextAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def nextStoreCode : List (BitVec 32) := [
  0x00a72023#32]


theorem nextStore_at : CodeAt keygenImage 0x21d8#64 nextStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def hitAddrCode : List (BitVec 32) := [
  0x0014c713#32, 0x00471793#32, 0x00771713#32, 0x40f70733#32, 0x00ea0733#32,
  0x06873783#32, 0x00dc06b3#32, 0x06073703#32]

shrincs_block hitAddrRun := symRun {noAlias := true} hitAddrCode 0x21dc#64 8

theorem hitAddr_at : CodeAt keygenImage 0x21dc#64 hitAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def hitStoreCode : List (BitVec 32) := [
  0x00a6a023#32]


theorem hitStore_at : CodeAt keygenImage 0x21fc#64 hitStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def oppositeAddrCode : List (BitVec 32) := [
  0xfff78793#32, 0x00b7f5b3#32, 0x00e585b3#32, 0x00259593#32, 0x00bb85b3#32]

shrincs_block oppositeAddrRun := symRun {noAlias := true} oppositeAddrCode 0x2200#64 5

theorem oppositeAddr_at : CodeAt keygenImage 0x2200#64 oppositeAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def oppositeLoadCode : List (BitVec 32) := [
  0x0005e683#32]


theorem oppositeLoad_at : CodeAt keygenImage 0x2214#64 oppositeLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def clearAddrCode : List (BitVec 32) := [
  0x00261613#32, 0x00cc8633#32]

shrincs_block clearAddrRun := symRun {noAlias := true} clearAddrCode 0x2218#64 2

theorem clearAddr_at : CodeAt keygenImage 0x2218#64 clearAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def clearStoreCode : List (BitVec 32) := [
  0x00062023#32]


theorem clearStore_at : CodeAt keygenImage 0x2220#64 clearStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def setCursorCode : List (BitVec 32) := [
  0x04d9b023#32, 0xf20680e3#32]

shrincs_block setCursorRun := symRun {noAlias := true} setCursorCode 0x2224#64 2

theorem setCursor_at : CodeAt keygenImage 0x2224#64 setCursorCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 220000

def nextBase : ℕ := 5201064
def hitsBase : ℕ := 7281064
def keysBase : ℕ := 82072

theorem roomNext : room32 nextBase 160000 := by unfold room32 nextBase; decide
theorem roomHits : room32 hitsBase 8110 := by unfold room32 hitsBase; decide

def savedReg (j : ℕ) : Reg :=
  match j with
  | 1 => .x25 | 2 => .x24 | 3 => .x23 | 4 => .x22 | 5 => .x21 | 6 => .x20
  | 7 => .x19 | 8 => .x18 | 9 => .x9 | 10 => .x8 | _ => .x1

def Saved (s u : MachineState) (p : Word) :=
  ∀ j, 1 ≤ j → j ≤ 11 → u.getMem (cell p j) = s.getReg (savedReg j)

def callerLink (a : Word) : Prop := a = 0x28fc ∨ a = 0x136c

def callee (r : Reg) : Prop :=
  r ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

def paused (s u : MachineState) : Prop :=
  u.getReg .x2 = s.getReg .x2 ∧ (∀ r, callee r → u.getReg r = s.getReg r)

structure Control (s : MachineState) (p : Word) (t : ℕ) : Prop where
  sp : s.getReg .x2 = p
  fp : s.getReg .x8 = cell p 12
  lowMask : s.getReg .x18 = 0xffffffff#64
  row : s.getReg .x19 = rowAddr t 0
  rows : s.getReg .x20 = 1246360
  child : s.getReg .x21 = word (2*t)
  vals : s.getReg .x22 = valBase
  keys : s.getReg .x23 = word keysBase
  hits : s.getReg .x24 = word hitsBase
  next : s.getReg .x25 = word nextBase

theorem Control.move {s u : MachineState} {p : Word} {t : ℕ}
    (h : Control s p t) (hr : paused s u) : Control u p t := by
  exact ⟨hr.1.trans h.sp,(hr.2 _ (by unfold callee; decide)).trans h.fp,
    (hr.2 _ (by unfold callee; decide)).trans h.lowMask,
    (hr.2 _ (by unfold callee; decide)).trans h.row,
    (hr.2 _ (by unfold callee; decide)).trans h.rows,
    (hr.2 _ (by unfold callee; decide)).trans h.child,
    (hr.2 _ (by unfold callee; decide)).trans h.vals,
    (hr.2 _ (by unfold callee; decide)).trans h.keys,
    (hr.2 _ (by unfold callee; decide)).trans h.hits,
    (hr.2 _ (by unfold callee; decide)).trans h.next⟩

private theorem rowOff (t j : ℕ) (off : Word) (ho : off = word (8*j)) :
    rowAddr t 0 + off = rowAddr t j := by rw [ho,row_offset]

private theorem rowAddr_const {t : ℕ} (ht : t < 1024) (j : ℕ)
    (off : Word) (ho : off = word (1246360 + 8*j)) :
    ((word t <<< 7) - (word t <<< 4)) + off = rowAddr t j := by
  rw [ho,show word (1246360+8*j) = (1246360:Word) + word (8*j) from
    (bv_ofNat_add _ _).symm,← add_assoc,add_comm _ (1246360:Word)]
  exact (congrArg (· + word (8*j)) (Init.address_math ht)).trans (row_offset _ _)

private theorem sp_down (p : Word) : cell p 12 + 18446744073709551520#64 = p := by
  rw [cell,add_assoc]
  exact add_zero p

def pushed (s : MachineState) := saveRun.res.toState s

private theorem saveOff (p : Word) (j : ℕ) (off : Word)
    (he : off = BitVec.ofNat 64 (2^64-96+8*j)) :
    cell p 12 + off = cell p j := by
  rw [he]
  simp only [cell,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def pushWords (s : MachineState) (p : Word) (a : Word) : Word :=
  if a = cell p 1 then s.getReg .x25 else
  if a = cell p 2 then s.getReg .x24 else
  if a = cell p 3 then s.getReg .x23 else
  if a = cell p 4 then s.getReg .x22 else
  if a = cell p 5 then s.getReg .x21 else
  if a = cell p 6 then s.getReg .x20 else
  if a = cell p 7 then s.getReg .x19 else
  if a = cell p 8 then s.getReg .x18 else
  if a = cell p 9 then s.getReg .x9 else
  if a = cell p 10 then s.getReg .x8 else
  if a = cell p 11 then s.getReg .x1 else s.getMem a

theorem push_mem {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 12) (a : Word) :
    (pushed s).getMem a = pushWords s p a := by
  simp only [pushed,Result.toState,SymState.toState_getMem,saveRun.res,memEval,Addr.eval,E.eval,hs]
  rw [saveOff p 1 18446744073709551528#64 rfl,saveOff p 2 18446744073709551536#64 rfl,
    saveOff p 3 18446744073709551544#64 rfl,saveOff p 4 18446744073709551552#64 rfl,
    saveOff p 5 18446744073709551560#64 rfl,saveOff p 6 18446744073709551568#64 rfl,
    saveOff p 7 18446744073709551576#64 rfl,saveOff p 8 18446744073709551584#64 rfl,
    saveOff p 9 18446744073709551592#64 rfl,saveOff p 10 18446744073709551600#64 rfl,
    saveOff p 11 18446744073709551608#64 rfl]
  rfl

theorem push_saved {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 12) :
    Saved s (pushed s) p := by
  intro j hj hj'
  rw [push_mem hs]
  have he (i j : ℕ) : cell p i = cell p j ↔ (8*i)%2^64 = (8*j)%2^64 := by
    rw [cell,cell,add_right_inj,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  interval_cases j <;> norm_num [pushWords,he,savedReg]

theorem push_keep {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 12)
    (hr : room p 12) : Stable s (pushed s) (p.toNat + 8) (p.toNat + 96) := by
  intro a ha
  have hn (j : ℕ) (hj : 1 ≤ j) (hj' : j < 12) : a ≠ cell p j :=
    outside_ne (lo:=1) (hi:=12) hr ha hj hj' (by omega)
  rw [push_mem hs,pushWords]
  repeat' rw [if_neg (hn _ (by decide) (by decide))]

theorem push_steps {s : MachineState} {p : Word} (hp : s.pc = 0x20cc)
    (hs : s.getReg .x2 = cell p 12) (hr : room p 12) :
    Steps keygenImage s 13 13 (pushed s) ∧
    (pushed s).getReg .x2 = p ∧ (pushed s).getReg .x8 = cell p 12 ∧
    RegsPreserved [.x2,.x8] s (pushed s) ∧ Saved s (pushed s) p ∧
    Stable s (pushed s) (p.toNat+8) (p.toNat+96) := by
  have ho : saveRun.res.obligs s := by
    simp only [Result.obligs,saveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    rw [saveOff p 1 18446744073709551528#64 rfl,saveOff p 2 18446744073709551536#64 rfl,
      saveOff p 3 18446744073709551544#64 rfl,saveOff p 4 18446744073709551552#64 rfl,
      saveOff p 5 18446744073709551560#64 rfl,saveOff p 6 18446744073709551568#64 rfl,
      saveOff p 7 18446744073709551576#64 rfl,saveOff p 8 18446744073709551584#64 rfl,
      saveOff p 9 18446744073709551592#64 rfl,saveOff p 10 18446744073709551600#64 rfl,
      saveOff p 11 18446744073709551608#64 rfl]
    exact ⟨cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide)⟩
  refine ⟨symRun_sound saveRun save_at s hp ho,?_,?_,SymState.regsPreserved rfl _ _,
    push_saved hs,push_keep hs hr⟩
  · simp only [pushed,Result.toState,SymState.toState_getReg,saveRun.res,RegFile.get,
      E.eval,hs]
    exact sp_down p
  · simp only [pushed,Result.toState,SymState.toState_getReg,saveRun.res,RegFile.get,
      E.eval,hs]

def initPC (cursor : Word) : Word := if cursor = 0 then 0x214c else 0x2228

def initialized (s : MachineState) := initRun.res.toState s

theorem init_steps {s : MachineState} {p : Word} {t : ℕ}
    (hp : s.pc = 0x2100) (hs : s.getReg .x2 = p) (hf : s.getReg .x8 = cell p 12)
    (ht : s.getReg .x10 = word t) (hb : t < 1024) :
    Steps keygenImage s 19 19 (initialized s) ∧
    (initialized s).pc = initPC (s.getMem (rowAddr t 8)) ∧
    (initialized s).getReg .x13 = s.getMem (rowAddr t 8) ∧
    Control (initialized s) p t ∧ (initialized s).mem = s.mem := by
  have haddr : ((word t <<< 7) - (word t <<< 4)) + 1246424#64 = rowAddr t 8 :=
    rowAddr_const hb 8 _ rfl
  have hrow : ((word t <<< 7) - (word t <<< 4)) + 1246360#64 = rowAddr t 0 :=
    rowAddr_const hb 0 _ rfl
  have ho : initRun.res.obligs s := by
    simp only [Result.obligs,initRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ht,
      show (7#64).toNat % 64 = 7 from rfl,show (4#64).toNat % 64 = 4 from rfl,haddr]
    exact row_valid hb (by decide)
  refine ⟨symRun_sound initRun init_at s hp ho,?_,?_,⟨hs,hf,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl⟩,rfl⟩
  all_goals simp only [initialized,Result.toState,SymState.toState_pc,SymState.toState_getReg,
    initRun.res,RegFile.get,E.eval,BinOp.eval,CmpOp.eval,ht,
    show (7#64).toNat % 64 = 7 from rfl,show (4#64).toNat % 64 = 4 from rfl,haddr,hrow]
  · unfold initPC
    by_cases he : s.getMem (rowAddr t 8) = 0 <;> simp [he]
  · change word t <<< 1 = word (2 * t)
    simp only [word,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega

def moreCall (s : MachineState) := enterMoreRun.res.toState s

theorem more_call {s : MachineState} {p : Word} {t : ℕ} (h : Control s p t)
    (hp : s.pc = 0x214c) (ht : t < 1024) :
    Steps keygenImage s 6 6 (moreCall s) ∧ (moreCall s).pc = 0x289c ∧
    (moreCall s).getReg .x1 = 0x2164 ∧
    (moreCall s).getReg .x10 = word (2*t) ||| (s.getMem (rowAddr t 6) &&& 1#64) ∧
    (moreCall s).getReg .x9 = (moreCall s).getReg .x10 ∧
    Control (moreCall s) p t ∧ (moreCall s).mem = s.mem ∧
    RegsPreserved [.x1,.x9,.x10] s (moreCall s) := by
  have he := rowOff t 6 48#64 rfl
  have ho : enterMoreRun.res.obligs s := by
    simp only [Result.obligs,enterMoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row,he]
    exact row_valid ht (by decide)
  refine ⟨symRun_sound enterMoreRun enterMore_at s hp ho,rfl,rfl,?_,rfl,
    ⟨h.sp,h.fp,h.lowMask,h.row,h.rows,h.child,h.vals,h.keys,h.hits,h.next⟩,rfl,
    SymState.regsPreserved rfl _ _⟩
  simp only [moreCall,Result.toState,SymState.toState_getReg,enterMoreRun.res,RegFile.get,
    E.eval,BinOp.eval,h.row,h.child,he]
  rw [BitVec.or_comm]

def testedMore (s : MachineState) := afterMoreRun.res.toState s

theorem more_test {s : MachineState} (hp : s.pc = 0x2164) :
    Steps keygenImage s 1 1 (testedMore s) ∧
    (testedMore s).pc = (if s.getReg .x10 = 0 then 0x22ac else 0x2168) ∧
    RegsPreserved [] s (testedMore s) ∧ (testedMore s).mem = s.mem := by
  refine ⟨symRun_sound afterMoreRun afterMore_at s hp (by trivial),?_,
    SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [testedMore,Result.toState,SymState.toState_pc,afterMoreRun.res,E.eval,
      CmpOp.eval,beq_iff_eq]
    by_cases h : s.getReg .x10 = 0 <;> simp [h]

/-- 1 instructions, 1 ordinary cycles. -/
def cursorTestCode : List (BitVec 32) := [
  0xf20680e3#32]

shrincs_block cursorTestRun := symRun {noAlias := true} cursorTestCode 0x2228#64 1

theorem cursorTest_at : CodeAt keygenImage 0x2228#64 cursorTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def restartTestCode : List (BitVec 32) := [
  0x0e069063#32]

shrincs_block restartTestRun := symRun {noAlias := true} restartTestCode 0x2148#64 1

theorem restartTest_at : CodeAt keygenImage 0x2148#64 restartTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def loopPC (y : ℕ) : Word := if y = 0 then 0x2148 else 0x222c
def testedCursor (s : MachineState) := cursorTestRun.res.toState s

private theorem word_zero {i : ℕ} (hi : i < 160000) : word i = 0 ↔ i = 0 := by
  simp only [word,BitVec.toNat_eq,BitVec.toNat_ofNat,show (0:Word).toNat = 0 from rfl]
  omega

theorem cursor_test {s : MachineState} {y : ℕ} (hp : s.pc = 0x2228)
    (hy : s.getReg .x13 = word y) (hb : y < 160000) :
    Steps keygenImage s 1 1 (testedCursor s) ∧
    (testedCursor s).pc = loopPC y ∧
    RegsPreserved [] s (testedCursor s) ∧ (testedCursor s).mem = s.mem := by
  refine ⟨symRun_sound cursorTestRun cursorTest_at s hp (by trivial),?_,
    SymState.regsPreserved rfl _ _,rfl⟩
  simp only [testedCursor,Result.toState,SymState.toState_pc,cursorTestRun.res,
    E.eval,CmpOp.eval,hy,beq_iff_eq]
  unfold loopPC
  by_cases h : y = 0
  · subst y
    rfl
  · have hn : word y ≠ 0#64 := mt (word_zero hb).mp h
    simp [hn,h]

def testedRestart (s : MachineState) := restartTestRun.res.toState s

theorem restart_empty {s : MachineState} (hp : s.pc = 0x2148)
    (hy : s.getReg .x13 = 0) :
    Steps keygenImage s 1 1 (testedRestart s) ∧
    (testedRestart s).pc = 0x214c ∧
    RegsPreserved [] s (testedRestart s) ∧ (testedRestart s).mem = s.mem := by
  refine ⟨symRun_sound restartTestRun restartTest_at s hp (by trivial),?_,
    SymState.regsPreserved rfl _ _,rfl⟩
  simp only [testedRestart,Result.toState,SymState.toState_pc,restartTestRun.res,
    E.eval,CmpOp.eval,hy]
  rfl

def matchBits (s : MachineState) (t x y : ℕ) :=
  ((s.getMem (valPtr x) ^^^ s.getMem (valPtr y)) &&& s.getMem (rowAddr t 1))

def testedPair (s : MachineState) (p : Word) (t x y : ℕ) : Prop :=
  Control s p t ∧ s.getReg .x11 = word x ∧ s.getReg .x10 = word y

def pairTemps : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15]

private theorem word_low {x : ℕ} (hx : x < 160000) : word x &&& 0xffffffff#64 = word x := by
  simp only [word,BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_ofNat,
    show (0xffffffff#64).toNat = 2^32-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  omega

def preparedPair (s : MachineState) := comparePrepRun.res.toState s

theorem compare_prepare {s : MachineState} {p : Word} {t x y : ℕ}
    (h : Control s p t) (ht : t < 1024) (hx : x < 160000) (hy : y < 160000)
    (hp : s.pc = 0x222c) (ha : s.getReg .x13 = word y)
    (hs : s.getMem (rowAddr t 9) = word x) :
    Steps keygenImage s 17 17 (preparedPair s) ∧
    (preparedPair s).pc = 0x2270 ∧
    testedPair (preparedPair s) p t x y ∧
    (preparedPair s).getReg .x12 = s.getMem (valPtr y) ∧
    (preparedPair s).getReg .x14 = s.getMem (valPtr x) ∧
    (preparedPair s).getReg .x15 = s.getMem (rowAddr t 1) ∧
    (preparedPair s).getReg .x13 = ptr32 nextBase y ∧
    (preparedPair s).mem = s.mem ∧ RegsPreserved pairTemps s (preparedPair s) := by
  have h9 := rowOff t 9 72#64 rfl
  have h1 := rowOff t 1 8#64 rfl
  have ho : comparePrepRun.res.obligs s := by
    simp only [Result.obligs,comparePrepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h.row,h.lowMask,h.vals,h9,h1,hs,ha,word_low hx,word_low hy,
      show (3#64).toNat % 64 = 3 from rfl,show (5#64).toNat % 64 = 5 from rfl,
      val_index,show (0#64) = (0:Word) from rfl,add_zero]
    exact ⟨row_valid ht (by decide),(valid_pair hx).1,(valid_pair hy).1,row_valid ht (by decide)⟩
  have hr : RegsPreserved pairTemps s (preparedPair s) := SymState.regsPreserved rfl _ _
  have hc : Control (preparedPair s) p t := by
    apply h.move
    refine ⟨hr .x2 (by decide),?_⟩
    intro r hp
    apply hr
    cases r <;> simp [callee,pairTemps] at hp ⊢
  refine ⟨symRun_sound comparePrepRun comparePrep_at s hp ho,rfl,⟨hc,?_,ha⟩,?_,?_,?_,?_,rfl,hr⟩
  all_goals simp only [preparedPair,Result.toState,SymState.toState_getReg,comparePrepRun.res,
    RegFile.get,E.eval,BinOp.eval,h.row,h.lowMask,h.vals,h.next,h9,h1,hs,ha,word_low hx,word_low hy,
    show (3#64).toNat % 64 = 3 from rfl,show (5#64).toNat % 64 = 5 from rfl,val_index]
  exact index_shift nextBase y

theorem pair_preserved {s u : MachineState} (hr : RegsPreserved pairTemps s u) : paused s u := by
  refine ⟨hr .x2 (by decide),?_⟩
  intro r hp
  apply hr
  cases r <;> simp [callee,pairTemps] at hp ⊢

def afterCompare (s : MachineState) := compareFinishRun.res.toState s

theorem compare_finish {s : MachineState} {p : Word} {t x y z : ℕ} {m a b : Word}
    (h : testedPair s p t x y) (ht : t < 1024) (hp : s.pc = 0x2274)
    (hnext : s.getReg .x13 = word z)
    (ha : s.getReg .x14 = a) (hb : s.getReg .x12 = b) (hm : s.getReg .x15 = m) :
    Steps keygenImage s 4 4 (afterCompare s) ∧
    (afterCompare s).pc = (if (a ^^^ b) &&& m = 0 then 0x2284 else 0x2228) ∧
    (afterCompare s).getReg .x13 = word z ∧ testedPair (afterCompare s) p t x y ∧
    (afterCompare s).mem = (s.setMem (rowAddr t 8) (word z)).mem ∧
    RegsPreserved pairTemps s (afterCompare s) := by
  have h8 := rowOff t 8 64#64 rfl
  have ho : compareFinishRun.res.obligs s := by
    simp only [Result.obligs,compareFinishRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.1.row,h8]
    exact row_valid ht (by decide)
  have hr : RegsPreserved pairTemps s (afterCompare s) := SymState.regsPreserved rfl _ _
  refine ⟨symRun_sound compareFinishRun compareFinish_at s hp ho,?_,hnext,
    ⟨h.1.move (pair_preserved hr),h.2.1,h.2.2⟩,?_,hr⟩
  · simp only [afterCompare,Result.toState,SymState.toState_pc,compareFinishRun.res,
      E.eval,BinOp.eval,CmpOp.eval,ha,hb,hm]
    by_cases e : (a ^^^ b) &&& m = 0 <;> simp [e]
  · funext q
    show (afterCompare s).getMem q = (s.setMem (rowAddr t 8) (word z)).getMem q
    rw [afterCompare,Result.toState_getMem]
    simp only [compareFinishRun.res,memEval,Addr.eval,E.eval,h.1.row,h8,hnext,
      MachineState.getMem,MachineState.setMem]
    split <;> simp_all

def comparePC (s : MachineState) (t x y z : ℕ) :=
  if matchBits s t x y = 0 then 0x2284 else loopPC z

theorem compare_one {s : MachineState} {p : Word} {t x y : ℕ} {ys : List ℕ}
    (h : Control s p t) (ht : t < 1024) (hx : x < 160000)
    (hp : s.pc = 0x222c) (ha : s.getReg .x13 = word y)
    (hs : s.getMem (rowAddr t 9) = word x) (hl : Links s nextBase (y::ys)) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 23 ∧
      u.pc = comparePC s t x y (headId ys) ∧
      u.getReg .x13 = word (headId ys) ∧ testedPair u p t x y ∧
      u.mem = (s.setMem (rowAddr t 8) (word (headId ys))).mem ∧ RegsPreserved pairTemps s u := by
  have hy : y < 160000 := head_bounded hl
  obtain ⟨hs₁,hp₁,hv,hvaly,hvalx,hm,hptr,hmem,hreg⟩ := compare_prepare h ht hx hy hp ha hs
  let v := preparedPair s
  have hg : fetch keygenImage v = some (.base (.LWU .x13 .x13 0)) :=
    CodeAt.fetch_at compareLoad_at 0 0x0006e683#32 rfl v hp₁
  have hvw : (v.getWord32 (ptr32 nextBase y)).zeroExtend 64 = word (headId ys) := by
    rw [MachineState.getWord32,MachineState.getMem,hmem]
    exact link_word hl
  have hload := lwu_step hg hptr (ptr32_valid roomNext hy)
  rw [hvw,hp₁] at hload
  let w := (v.setReg .x13 (word (headId ys))).setPC 0x2274
  have hwr : RegsPreserved pairTemps v w := by
    intro r hr
    cases r <;> simp [pairTemps] at hr <;> rfl
  have hw : testedPair w p t x y :=
    ⟨hv.1.move (pair_preserved hwr),hv.2.1,hv.2.2⟩
  obtain ⟨hs₂,hp₂,hid,htest,hmem₂,hr₂⟩ :=
    compare_finish hw ht rfl rfl hvalx hvaly hm
  let q := afterCompare w
  have hmemq : q.mem = (s.setMem (rowAddr t 8) (word (headId ys))).mem := by
    rw [hmem₂]
    have hwmem : w.mem = s.mem := hmem
    simp only [MachineState.setMem,hwmem]
  have hregq : RegsPreserved pairTemps s q :=
    fun r hr => (hr₂ r hr).trans ((hwr r hr).trans (hreg r hr))
  have hsteps := hs₁.trans (hload.trans hs₂)
  by_cases eq : matchBits s t x y = 0
  · exact ⟨q,22,hsteps,by decide,by rw [comparePC,if_pos eq]; exact hp₂.trans (if_pos eq),hid,htest,hmemq,hregq⟩
  · have hgo : q.pc = 0x2228 := hp₂.trans (if_neg eq)
    obtain ⟨hf,hpc,hrf,hmf⟩ := cursor_test hgo hid (head_bounded hl.2.2.2)
    have hpq : (testedCursor q).pc = comparePC s t x y (headId ys) := by
      rw [comparePC,if_neg eq]
      exact hpc
    have hqt : testedPair (testedCursor q) p t x y := by
      refine ⟨htest.1.move ⟨hrf .x2 (by simp),fun r _ => hrf r (by simp)⟩,?_,?_⟩
      · exact (hrf .x11 (by simp)).trans htest.2.1
      · exact (hrf .x10 (by simp)).trans htest.2.2
    exact ⟨testedCursor q,23,hsteps.trans hf,by decide,hpq,
      hid,hqt,hmf.trans hmemq,fun r hr => (hrf r (by simp)).trans (hregq r hr)⟩

def firstMatch (s : MachineState) (t x : ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | y::ys => if matchBits s t x y = 0 then some (y,ys) else firstMatch s t x ys

def CursorStable (s u : MachineState) (t : ℕ) :=
  Stable s u (rowAddr t 8).toNat ((rowAddr t 8).toNat+8)

private theorem cursor_stable {s u : MachineState} {t : ℕ} {z : Word}
    (hm : u.mem = (s.setMem (rowAddr t 8) z).mem) : CursorStable s u t := by
  intro q hq
  have hne : q ≠ rowAddr t 8 := by
    intro he
    subst q
    omega
  exact (congrFun hm q).trans (MachineState.getMem_setMem_ne hne)

private theorem cursor_off {s u : MachineState} {t : ℕ} (h : CursorStable s u t)
    (ht : t < 1024) : u.getMem (rowAddr t 9) = s.getMem (rowAddr t 9) := by
  apply h
  rw [row_nat ht (by decide),row_nat ht (by decide)]
  omega

private theorem cursor_links {s u : MachineState} {t : ℕ} {ys : List ℕ}
    (h : CursorStable s u t) (ht : t < 1024) (hl : Links s nextBase ys) : Links u nextBase ys := by
  apply Stable.links h roomNext _ hl
  right
  rw [row_nat ht (by decide)]
  unfold nextBase
  omega

private theorem cursor_match {s u : MachineState} {t x y : ℕ} (h : CursorStable s u t)
    (ht : t < 1024) (hx : x < 160000) (hy : y < 160000) :
    matchBits u t x y = matchBits s t x y := by
  have hv (i : ℕ) (hi : i < 160000) : u.getMem (valPtr i) = s.getMem (valPtr i) := by
    apply h
    right
    rw [row_nat ht (by decide),valPtr,cell_nat val_room (by omega)]
    change 1246360 + 112*t + 8*8 + 8 ≤ 1361064 + 8*(3*i)
    omega
  unfold matchBits
  rw [hv x hx,hv y hy,h _ (by rw [row_nat ht (by decide),row_nat ht (by decide)];omega)]

private theorem cursor_first {s u : MachineState} {t x : ℕ} {ys : List ℕ}
    (h : CursorStable s u t) (ht : t < 1024) (hx : x < 160000)
    (hl : Links s nextBase ys) : firstMatch u t x ys = firstMatch s t x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [firstMatch,firstMatch,cursor_match h ht hx hl.2.1,ih hl.2.2.2]

def scanOutput (s u : MachineState) (p : Word) (t x : ℕ) (r : Option (ℕ × List ℕ)) : Prop :=
  CursorStable s u t ∧ Control u p t ∧ paused s u ∧
    match r with
    | none => u.pc = 0x2148 ∧ u.getReg .x13 = 0 ∧ u.getMem (rowAddr t 8) = 0
    | some (y,ys) => u.pc = 0x2284 ∧ testedPair u p t x y ∧
        u.getMem (rowAddr t 8) = word (headId ys)

/-- Follow the opposite bucket until its first matching entry, or until there is
no entry left. Each visited entry costs at most 23 cycles. -/
theorem scan {s : MachineState} {p : Word} {t x : ℕ} {ys : List ℕ}
    (h : Control s p t) (ht : t < 1024) (hx : x < 160000)
    (hp : s.pc = loopPC (headId ys))
    (ha : s.getReg .x13 = word (headId ys))
    (hc : s.getMem (rowAddr t 8) = word (headId ys))
    (hs : s.getMem (rowAddr t 9) = word x) (hl : Links s nextBase ys) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 23*ys.length ∧
      scanOutput s u p t x (firstMatch s t x ys) := by
  induction ys generalizing s with
  | nil => exact ⟨s,0,Steps.refl _,by simp,fun _ _ => rfl,h,⟨rfl,fun _ _ => rfl⟩,hp,ha,hc⟩
  | cons y ys ih =>
    have hy : 0 < y := hl.1
    have hp' : s.pc = 0x222c := by simpa [headId,loopPC,hy.ne'] using hp
    obtain ⟨v,j,hj,hjb,hvp,hva,hvt,hvm,hpres⟩ := compare_one (y:=y) h ht hx hp' ha hs hl
    have hvs := cursor_stable hvm
    have hvc : v.getMem (rowAddr t 8) = word (headId ys) :=
      (congrFun hvm _).trans MachineState.getMem_setMem_eq
    by_cases he : matchBits s t x y = 0
    · rw [firstMatch,if_pos he]
      refine ⟨v,j,hj,by simp; omega,hvs,hvt.1,pair_preserved hpres,?_,hvt,hvc⟩
      simpa only [comparePC,if_pos he] using hvp
    · have hu : v.pc = loopPC (headId ys) := by
        simpa only [comparePC,if_neg he] using hvp
      obtain ⟨u,k,hk,hkb,hout⟩ :=
        ih hvt.1 hu hva hvc ((cursor_off hvs ht).trans hs) (cursor_links hvs ht hl.2.2.2)
      rw [cursor_first hvs ht hx hl.2.2.2] at hout
      rw [firstMatch,if_neg he]
      exact ⟨u,j+k,hj.trans hk,by simp;omega,hvs.trans hout.1,hout.2.1,
        ⟨hout.2.2.1.1.trans (pair_preserved hpres).1,
          fun r hr => (hout.2.2.1.2 r hr).trans ((pair_preserved hpres).2 r hr)⟩,hout.2.2.2⟩

def restored (s : MachineState) := restoreRun.res.toState s

theorem pop_steps {s u : MachineState} {p : Word} (hp : u.pc = 0x22ac)
    (hs : u.getReg .x2 = p) (hr : room p 12) (hk : Saved s u p)
    (hl : callerLink (s.getReg .x1)) (hsp : s.getReg .x2 = cell p 12)
    (hx : ∀ r : Reg, r ∈ [.x26,.x27] → u.getReg r = s.getReg r) :
    Steps keygenImage u 13 13 (restored u) ∧ (restored u).pc = s.getReg .x1 ∧
    paused s (restored u) ∧ (restored u).getReg .x10 = u.getReg .x10 ∧
    (restored u).mem = u.mem := by
  have ho : restoreRun.res.obligs u := by
    simp only [Result.obligs,restoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    exact ⟨cell_valid (i:=1) hr (by decide),cell_valid (i:=2) hr (by decide),
      cell_valid (i:=3) hr (by decide),cell_valid (i:=4) hr (by decide),
      cell_valid (i:=5) hr (by decide),cell_valid (i:=6) hr (by decide),
      cell_valid (i:=7) hr (by decide),cell_valid (i:=8) hr (by decide),
      cell_valid (i:=9) hr (by decide),cell_valid (i:=10) hr (by decide),
      cell_valid (i:=11) hr (by decide)⟩
  have hra : u.getMem (p+88#64) = s.getReg .x1 := hk 11 (by decide) (by decide)
  refine ⟨symRun_sound restoreRun restore_at u hp ho,?_,⟨?_,?_⟩,rfl,rfl⟩
  · simp only [restored,Result.toState,SymState.toState_pc,restoreRun.res,E.eval,BinOp.eval,
      hs,hra]
    rcases hl with e|e <;> rw [e] <;> decide
  · simp only [restored,Result.toState,SymState.toState_getReg,restoreRun.res,RegFile.get,
      E.eval,BinOp.eval,hs,hsp]
    rfl
  · intro r he
    simp only [callee,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [restored,Result.toState,SymState.toState_getReg,restoreRun.res,
      RegFile.get,E.eval,BinOp.eval,hs]
    · exact hk 10 (by decide) (by decide)
    · exact hk 9 (by decide) (by decide)
    · exact hk 8 (by decide) (by decide)
    · exact hk 7 (by decide) (by decide)
    · exact hk 6 (by decide) (by decide)
    · exact hk 5 (by decide) (by decide)
    · exact hk 4 (by decide) (by decide)
    · exact hk 3 (by decide) (by decide)
    · exact hk 2 (by decide) (by decide)
    · exact hk 1 (by decide) (by decide)
    · exact hx _ (by decide)
    · exact hx _ (by decide)

def pair (first second : ℕ) : Word := (word second <<< 32) ||| word first

theorem pair_ids {first second : ℕ} (hf : first < 160000) (hs : second < 160000) :
    firstId (pair first second) = first ∧ secondId (pair first second) = second := by
  have he : (word first).toNat < 2^32 := by simp only [word,BitVec.toNat_ofNat]; omega
  have hb : (pair first second).toNat = first + second * 2^32 := by
    rw [pair,BitVec.or_comm,concatenate _ _ 32 32 rfl he]
    simp only [word,BitVec.toNat_ofNat]
    omega
  rw [firstId,secondId,hb]
  omega

def ordered (s : MachineState) := orderChoiceRun.res.toState s

private theorem byte_parity (w : Word) :
    (UnOp.ld LoadKind.bu 0).eval w &&& 1#64 = 0#64 ↔ w &&& 1#64 = 0#64 := by
  change (BitVec.zeroExtend 64 ((w >>> 0).truncate 8)) &&& 1#64 = 0#64 ↔ _
  simp only [BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth,
    BitVec.toNat_ushiftRight,show (1#64).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    show (0#64).toNat = 0 from rfl]
  omega

theorem order_steps {s : MachineState} {p : Word} {t x y : ℕ}
    (h : testedPair s p t x y) (ht : t < 1024) (hp : s.pc = 0x2284) :
    Steps keygenImage s 3 3 (ordered s) ∧
    (ordered s).pc = (if s.getMem (rowAddr t 6) &&& 1#64 = 0#64 then 0x2298 else 0x2290) ∧
    RegsPreserved [.x12] s (ordered s) ∧ (ordered s).mem = s.mem := by
  have h6 := rowOff t 6 48#64 rfl
  have ho : orderChoiceRun.res.obligs s := by
    simp only [Result.obligs,orderChoiceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.1.row,h6]
    constructor
    · rw [row_nat ht (by decide)]
      omega
    · apply accessValid_of_nat
      · rw [row_nat ht (by decide)]
        unfold MEMORY_BYTES
        omega
      · omega
  refine ⟨symRun_sound orderChoiceRun orderChoice_at s hp ho,?_,
    SymState.regsPreserved rfl _ _,rfl⟩
  simp only [ordered,Result.toState,SymState.toState_pc,orderChoiceRun.res,E.eval,BinOp.eval,
    CmpOp.eval,beq_iff_eq,h.1.row,h6,byte_parity]
  rfl

def packed (s : MachineState) := pairPackRun.res.toState s

theorem finish_pair {s : MachineState} {p : Word} {t x y : ℕ}
    (h : testedPair s p t x y) (ht : t < 1024) (hx : x < 160000) (hy : y < 160000)
    (hp : s.pc = 0x2284) :
    ∃ u, Steps keygenImage s 8 8 u ∧ u.pc = 0x22ac ∧
      u.getReg .x10 = (if s.getMem (rowAddr t 6) &&& 1#64 = 0#64 then pair y x else pair x y) ∧
      u.mem = s.mem ∧ paused s u := by
  obtain ⟨hs,hpc,hr,hm⟩ := order_steps h ht hp
  let v := ordered s
  have hxv : v.getReg .x11 = word x := (hr .x11 (by decide)).trans h.2.1
  have hyv : v.getReg .x10 = word y := (hr .x10 (by decide)).trans h.2.2
  have mask : v.getReg .x18 = 0xffffffff#64 := (hr .x18 (by decide)).trans h.1.lowMask
  by_cases he : s.getMem (rowAddr t 6) &&& 1#64 = 0#64
  · let w := orderEvenRun.res.toState v
    have hw : Steps keygenImage v 2 2 w :=
      symRun_sound orderEvenRun orderEven_at v (hpc.trans (if_pos he)) (by trivial)
    have hu := symRun_sound pairPackRun pairPack_at w rfl (by trivial)
    refine ⟨packed w,hs.trans (hw.trans hu),rfl,?_,hm,?_⟩
    · simp only [packed,Result.toState,SymState.toState_getReg,pairPackRun.res,orderEvenRun.res,
        w,RegFile.get,E.eval,BinOp.eval,hxv,hyv,mask,word_low hy,pair,if_pos he]
      rfl
    · refine ⟨rfl,?_⟩
      intro r hc
      cases r <;> simp [callee] at hc <;> rfl
  · let w := orderOddRun.res.toState v
    have hw : Steps keygenImage v 2 2 w :=
      symRun_sound orderOddRun orderOdd_at v (hpc.trans (if_neg he)) (by trivial)
    have hu := symRun_sound pairPackRun pairPack_at w rfl (by trivial)
    refine ⟨packed w,hs.trans (hw.trans hu),rfl,?_,hm,?_⟩
    · simp only [packed,Result.toState,SymState.toState_getReg,pairPackRun.res,orderOddRun.res,
        w,RegFile.get,E.eval,BinOp.eval,hxv,hyv,mask,word_low hx,pair,if_neg he]
      rfl
    · refine ⟨rfl,?_⟩
      intro r hc
      cases r <;> simp [callee] at hc <;> rfl

def bookkeep (s : MachineState) (t id : ℕ) (count : Word) : MachineState :=
  (s.setMem (rowAddr t 6) (count+1)).setMem (rowAddr t 9) (word id)

def afterCount (s : MachineState) := appendCountRun.res.toState s

theorem append_count {s : MachineState} {p : Word} {t id : ℕ} {cnt : Word}
    (h : Control s p t) (ht : t < 1024) (hi : id < 160000) (hp : s.pc = 0x21b4)
    (hid : s.getReg .x12 = word id <<< 32) (hcnt : s.getReg .x16 = cnt) :
    Steps keygenImage s 5 5 (afterCount s) ∧
    (afterCount s).pc = (if s.getReg .x15 = 0#64 then 0x21d8 else 0x21c8) ∧
    (afterCount s).getReg .x12 = word id ∧
    RegsPreserved [.x12,.x16] s (afterCount s) ∧
    (afterCount s).mem = (bookkeep s t id cnt).mem := by
  have h6 := rowOff t 6 48#64 rfl
  have h9 := rowOff t 9 72#64 rfl
  have ho : appendCountRun.res.obligs s := by
    simp only [Result.obligs,appendCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row,h6,h9]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  refine ⟨symRun_sound appendCountRun appendCount_at s hp ho,?_,?_,
    SymState.regsPreserved rfl _ _,?_⟩
  · simp only [afterCount,Result.toState,SymState.toState_pc,appendCountRun.res,
      E.eval,CmpOp.eval,beq_iff_eq]
    rfl
  · simp only [afterCount,Result.toState,SymState.toState_getReg,appendCountRun.res,RegFile.get,
      E.eval,BinOp.eval,hid]
    exact Insert.id_shift hi
  · funext a
    show (afterCount s).getMem a = (bookkeep s t id cnt).getMem a
    rw [afterCount,Result.toState_getMem]
    simp only [appendCountRun.res,memEval,Addr.eval,E.eval,h.row,h6,h9,BinOp.eval,hid,hcnt,
      show (32#64).toNat % 64 = 32 from rfl,Insert.id_shift hi,bookkeep,
      MachineState.getMem,MachineState.setMem]
    repeat' split <;> simp_all

private theorem lw_step {img : Image} {s : MachineState} {r d : Reg} {a : Word}
    (hf : fetch img s = some (.base (.LW d r 0))) (ha : s.getReg r = a)
    (hv : accessValid a 4 = true) :
    Steps img s 1 1 ((s.setReg d ((s.getWord32 a).signExtend 64)).setPC (s.pc+4#64)) := by
  have he : ordinaryStep s (.base (.LW d r 0)) =
      some ((s.setReg d ((s.getWord32 a).signExtend 64)).setPC (s.pc+4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ha,
      show signExtend12 0 = (0:Word) by rfl,add_zero,hv]
    rfl
  exact Steps.step hf he (Steps.refl _)

theorem key_read {s : MachineState} {b : ℕ} (hp : s.pc = 0x21b0)
    (ha : s.getReg .x14 = ptr32 keysBase b) (hb : b < 8110) :
    Steps keygenImage s 1 1
      ((s.setReg .x15 ((s.getWord32 (ptr32 keysBase b)).signExtend 64)).setPC 0x21b4) := by
  have hf : fetch keygenImage s = some (.base (.LW .x15 .x14 0)) :=
    CodeAt.fetch_at keyTest_at 0 0x00072783#32 rfl s hp
  have hv := lw_step hf ha (ptr32_valid room_keys hb)
  rw [hp] at hv
  exact hv

def tailId (s : MachineState) (b : ℕ) := (s.getWord32 (ptr32 hitsBase b)).toNat

theorem check_tail {s : MachineState} {p : Word} {t b : ℕ}
    (h : Control s p t) (hp : s.pc = 0x21c8) (hb : b < 8110)
    (ha : s.getReg .x13 = word b <<< 2) :
    ∃ u, Steps keygenImage s 4 4 u ∧ u.pc = 0x21d8 ∧
      u.getReg .x14 = ptr32 nextBase (tailId s b) ∧
      RegsPreserved [.x14] s u ∧ u.mem = s.mem := by
  let v := tailAddrRun.res.toState s
  have hv := symRun_sound tailAddrRun tailAddr_at s hp (by trivial)
  have haddr : v.getReg .x14 = ptr32 hitsBase b := by
    simp only [v,Result.toState,SymState.toState_getReg,tailAddrRun.res,RegFile.get,E.eval,
      BinOp.eval,ha,h.hits]
    exact index_shift hitsBase b
  have hf : fetch keygenImage v = some (.base (.LWU .x14 .x14 0)) :=
    CodeAt.fetch_at tailLoad_at 0 0x00076703#32 rfl v rfl
  have hstep := lwu_step hf haddr (ptr32_valid roomHits hb)
  have he : (v.getWord32 (ptr32 hitsBase b)).zeroExtend 64 = word (tailId s b) := by
    simp only [BitVec.toNat_eq,BitVec.toNat_setWidth,word,BitVec.toNat_ofNat,tailId]
    rfl
  rw [he,show v.pc = 0x21cc from rfl] at hstep
  let w := (v.setReg .x14 (word (tailId s b))).setPC 0x21d0
  let u := nextAddrRun.res.toState w
  have hu := symRun_sound nextAddrRun nextAddr_at w rfl (by trivial)
  refine ⟨u,hv.trans (hstep.trans hu),rfl,?_,?_,rfl⟩
  · simp only [u,Result.toState,SymState.toState_getReg,nextAddrRun.res,RegFile.get,E.eval,BinOp.eval,
      show w.getReg .x14 = word (tailId s b) from rfl,show w.getReg .x25 = s.getReg .x25 from rfl,
      h.next]
    exact index_shift nextBase _
  · intro r hr
    cases r <;> simp at hr <;> rfl

theorem enqueue_store {s : MachineState} {id : ℕ} {a : Word}
    (hp : s.pc = 0x21d8) (ha : s.getReg .x14 = a) (hi : s.getReg .x10 = word id)
    (hv : accessValid a 4 = true) :
    Steps keygenImage s 1 1 ((s.setWord32 a (BitVec.ofNat 32 id)).setPC 0x21dc) := by
  have hf : fetch keygenImage s = some (.base (.SW .x14 .x10 0)) :=
    CodeAt.fetch_at nextStore_at 0 0x00a72023#32 rfl s hp
  have hs := sw_step hf (by rw [show signExtend12 0 = (0:Word) from rfl,add_zero]; exact ha) hi hv
  rw [trunc_word,hp] at hs
  exact hs

private theorem minus_one (a : Word) : a + 18446744073709551615#64 = a - 1 := by
  rw [BitVec.sub_eq_add_neg]
  rfl

def bucketWord (s : MachineState) (t : ℕ) (value : Word) : Word :=
  ((s.getMem (rowAddr t 13) - 1) &&& value) + s.getMem (rowAddr t 12)

def bucket (s : MachineState) (t : ℕ) (value : Word) := (bucketWord s t value).toNat

private theorem bucket_word (s : MachineState) (t : ℕ) (v : Word) :
    bucketWord s t v = word (bucket s t v) := by
  simp only [word,bucket,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem first_word {i : ℕ} (hi : i < 160000) : firstId (word i) = i := by
  simp only [firstId,word,BitVec.toNat_ofNat]
  omega

def appendReady (s : MachineState) := appendPrepRun.res.toState s

theorem append_prepare {s : MachineState} {p : Word} {t child id : ℕ} (h : Control s p t)
    (hp : s.pc = 0x2168) (ht : t < 1024) (hc : child < 1024) (hi : id < 160000)
    (hchild : s.getReg .x9 = word child) (hid : s.getReg .x10 = word id) :
    Steps keygenImage s 18 18 (appendReady s) ∧
    (appendReady s).pc = 0x21b0 ∧
    (appendReady s).getReg .x11 = s.getMem (valPtr id) ∧
    (appendReady s).getReg .x12 = word id <<< 32 ∧
    (appendReady s).getReg .x13 = word (bucket s child (s.getMem (valPtr id))) <<< 2 ∧
    (appendReady s).getReg .x14 = ptr32 keysBase (bucket s child (s.getMem (valPtr id))) ∧
    (appendReady s).getReg .x16 = s.getMem (rowAddr t 6) ∧
    RegsPreserved [.x11,.x12,.x13,.x14,.x15,.x16] s (appendReady s) ∧
    (appendReady s).mem = s.mem := by
  have hrow := Init.address_math (t:=child) hc
  have h13 : (1246360:Word) + (word child <<< 7 - word child <<< 4) + 104#64 = rowAddr child 13 := by
    rw [hrow,rowOff child 13 104#64 rfl]
  have h12 : (1246360:Word) + (word child <<< 7 - word child <<< 4) + 96#64 = rowAddr child 12 := by
    rw [hrow,rowOff child 12 96#64 rfl]
  have h6 := rowOff t 6 48#64 rfl
  have hval : valBase + (((word id <<< 32) >>> 27) - ((word id <<< 32) >>> 29)) =
      valPtr id := by
    rw [add_comm]
    exact (low_ptr (word id)).trans (congrArg valPtr (first_word hi))
  have ho : appendPrepRun.res.obligs s := by
    simp only [Result.obligs,appendPrepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      hchild,hid,h.vals,h.row,h.rows,
      show (7#64).toNat % 64 = 7 from rfl,show (4#64).toNat % 64 = 4 from rfl,
      show (32#64).toNat % 64 = 32 from rfl,show (27#64).toNat % 64 = 27 from rfl,
      show (29#64).toNat % 64 = 29 from rfl,hval,h13,h12,h6,show (0#64) = (0:Word) from rfl,add_zero]
    exact ⟨row_valid ht (by decide),row_valid hc (by decide),(valid_pair hi).1,
      row_valid hc (by decide)⟩
  have step : Steps keygenImage s 18 18 (appendReady s) :=
    symRun_sound appendPrepRun appendPrep_at s hp ho
  have hl : (appendReady s).getReg .x11 = s.getMem (valPtr id) := by
    simp only [appendReady,Result.toState_getReg,appendPrepRun.res,RegFile.get,E.eval,BinOp.eval,
      hid,h.vals,show (32#64).toNat % 64 = 32 from rfl,
      show (27#64).toNat % 64 = 27 from rfl,show (29#64).toNat % 64 = 29 from rfl,hval]
  have hc' : (appendReady s).getReg .x16 = s.getMem (rowAddr t 6) := by
    simp only [appendReady,Result.toState_getReg,appendPrepRun.res,RegFile.get,
      E.eval,BinOp.eval,h.row,h6]
  have hreg13 : (appendReady s).getReg .x13 =
      word (bucket s child (s.getMem (valPtr id))) <<< 2 := by
    simp only [appendReady,Result.toState_getReg,appendPrepRun.res,RegFile.get,E.eval,BinOp.eval,
      hchild,hid,h.vals,h.rows,show (7#64).toNat % 64 = 7 from rfl,
      show (4#64).toNat % 64 = 4 from rfl,show (32#64).toNat % 64 = 32 from rfl,
      show (27#64).toNat % 64 = 27 from rfl,show (29#64).toNat % 64 = 29 from rfl,
      show (2#64).toNat % 64 = 2 from rfl,hval,h13,h12,minus_one]
    exact congrArg (fun v : Word => v <<< (2:ℕ)) (bucket_word s child (s.getMem (valPtr id)))
  have hreg14 : (appendReady s).getReg .x14 =
      ptr32 keysBase (bucket s child (s.getMem (valPtr id))) := by
    have haddr : (appendReady s).getReg .x14 = s.getReg .x23 + (appendReady s).getReg .x13 := rfl
    rw [haddr,h.keys,hreg13]
    exact index_shift keysBase (bucket s child (s.getMem (valPtr id)))
  have hz : (appendReady s).getReg .x12 = word id <<< 32 := by
    simp only [appendReady,Result.toState_getReg,appendPrepRun.res,RegFile.get,E.eval,BinOp.eval,hid]
    rfl
  exact ⟨step,rfl,hl,hz,hreg13,hreg14,hc',SymState.regsPreserved rfl _ _,rfl⟩

def afterHit (s : MachineState) := hitAddrRun.res.toState s

theorem append_hit_addr {s : MachineState} {p : Word} {t child other b : ℕ}
    (h : Control s p t) (hp : s.pc = 0x21dc) (hc : other < 1024)
    (hchild : s.getReg .x9 = word child) (hop : word child ^^^ 1#64 = word other)
    (hb : s.getReg .x13 = word b <<< 2) :
    Steps keygenImage s 8 8 (afterHit s) ∧
    (afterHit s).pc = 0x21fc ∧
    (afterHit s).getReg .x13 = ptr32 hitsBase b ∧
    (afterHit s).getReg .x14 = s.getMem (rowAddr other 12) ∧
    (afterHit s).getReg .x15 = s.getMem (rowAddr other 13) ∧
    RegsPreserved [.x13,.x14,.x15] s (afterHit s) ∧ (afterHit s).mem = s.mem := by
  have hrow := Init.address_math (t:=other) hc
  have h13 : (1246360:Word) + (word other <<< 7 - word other <<< 4) + 104#64 = rowAddr other 13 := by
    rw [hrow,rowOff other 13 104#64 rfl]
  have h12 : (1246360:Word) + (word other <<< 7 - word other <<< 4) + 96#64 = rowAddr other 12 := by
    rw [hrow,rowOff other 12 96#64 rfl]
  have ho : hitAddrRun.res.obligs s := by
    simp only [Result.obligs,hitAddrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.rows,
      hchild,hop,show (7#64).toNat % 64 = 7 from rfl,show (4#64).toNat % 64 = 4 from rfl,h13,h12]
    exact ⟨row_valid hc (by decide),row_valid hc (by decide)⟩
  refine ⟨symRun_sound hitAddrRun hitAddr_at s hp ho,rfl,?_,?_,?_,
    SymState.regsPreserved rfl _ _,rfl⟩
  all_goals simp only [afterHit,Result.toState,SymState.toState_getReg,hitAddrRun.res,RegFile.get,
    E.eval,BinOp.eval,hchild,hop,h.rows,h.hits,hb,show (7#64).toNat % 64 = 7 from rfl,
    show (4#64).toNat % 64 = 4 from rfl,h13,h12]
  exact index_shift hitsBase b

theorem hits_store {s : MachineState} {id b : ℕ} (hp : s.pc = 0x21fc)
    (hb : b < 8110) (ha : s.getReg .x13 = ptr32 hitsBase b) (hi : s.getReg .x10 = word id) :
    Steps keygenImage s 1 1
      ((s.setWord32 (ptr32 hitsBase b) (BitVec.ofNat 32 id)).setPC 0x2200) := by
  have hf : fetch keygenImage s = some (.base (.SW .x13 .x10 0)) :=
    CodeAt.fetch_at hitStore_at 0 0x00a6a023#32 rfl s hp
  have hs := sw_step hf (by rw [show signExtend12 0 = (0:Word) from rfl,add_zero]; exact ha) hi (ptr32_valid roomHits hb)
  rw [trunc_word,hp] at hs
  exact hs

def otherReady (s : MachineState) := oppositeAddrRun.res.toState s

theorem opposite_prepare {s base : MachineState} {p : Word} {t other : ℕ} {val : Word}
    (h : Control s p t) (hp : s.pc = 0x2200) (hval : s.getReg .x11 = val)
    (h14 : s.getReg .x14 = base.getMem (rowAddr other 12))
    (h15 : s.getReg .x15 = base.getMem (rowAddr other 13)) :
    Steps keygenImage s 5 5 (otherReady s) ∧
    (otherReady s).getReg .x11 = ptr32 keysBase (bucket base other val) ∧
    RegsPreserved [.x11,.x15] s (otherReady s) ∧ (otherReady s).mem = s.mem := by
  refine ⟨symRun_sound oppositeAddrRun oppositeAddr_at s hp (by trivial),?_,
    SymState.regsPreserved rfl _ _,rfl⟩
  simp only [otherReady,Result.toState,SymState.toState_getReg,oppositeAddrRun.res,RegFile.get,
    E.eval,BinOp.eval,hval,h14,h15,h.keys,minus_one,show (2#64).toNat % 64 = 2 from rfl]
  change word keysBase + (bucketWord base other val <<< 2) = ptr32 keysBase (bucket base other val)
  rw [bucket_word]
  exact index_shift keysBase (bucket base other val)

def nextClear (s : MachineState) := clearAddrRun.res.toState s

theorem clear_next {s : MachineState} {p : Word} {t id : ℕ} (h : Control s p t)
    (hp : s.pc = 0x2218) (hid : s.getReg .x12 = word id) (hb : id < 160000) :
    ∃ u, Steps keygenImage s 3 3 u ∧ u.pc = 0x2224 ∧
      RegsPreserved [.x12] s u ∧ u.mem = (s.setWord32 (ptr32 nextBase id) 0).mem := by
  let v := nextClear s
  have hv := symRun_sound clearAddrRun clearAddr_at s hp (by trivial)
  have ha : v.getReg .x12 = ptr32 nextBase id := by
    simp only [v,nextClear,Result.toState,SymState.toState_getReg,clearAddrRun.res,RegFile.get,
      E.eval,BinOp.eval,hid,h.next]
    exact index_shift _ _
  have hf : fetch keygenImage v = some (.base (.SW .x12 .x0 0)) :=
    CodeAt.fetch_at clearStore_at 0 0x00062023#32 rfl v rfl
  have hw := sw_step hf (by rw [show signExtend12 0 = (0:Word) from rfl,add_zero]; exact ha) (show v.getReg .x0 = 0 from rfl) (ptr32_valid roomNext hb)
  let u := (v.setWord32 (ptr32 nextBase id) 0).setPC 0x2224
  refine ⟨u,hv.trans hw,rfl,?_,rfl⟩
  intro r he
  cases r <;> simp at he <;> rfl

def cursorUpdated (s : MachineState) := setCursorRun.res.toState s

theorem cursor_write {s : MachineState} {p : Word} {t id : ℕ} (h : Control s p t)
    (ht : t < 1024) (hp : s.pc = 0x2224) (hid : s.getReg .x13 = word id) (hb : id < 160000) :
    Steps keygenImage s 2 2 (cursorUpdated s) ∧ (cursorUpdated s).pc = loopPC id ∧
    RegsPreserved [] s (cursorUpdated s) ∧
    (cursorUpdated s).mem = (s.setMem (rowAddr t 8) (word id)).mem := by
  have h8 := rowOff t 8 64#64 rfl
  have ho : setCursorRun.res.obligs s := by
    simp only [Result.obligs,setCursorRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row,h8]
    exact row_valid ht (by decide)
  refine ⟨symRun_sound setCursorRun setCursor_at s hp ho,?_,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [cursorUpdated,Result.toState,SymState.toState_pc,setCursorRun.res,
      E.eval,CmpOp.eval,hid,beq_iff_eq]
    unfold loopPC
    by_cases hj : id = 0
    · subst id
      rfl
    · have hn : word id ≠ 0#64 := mt (word_zero hb).mp hj
      simp [hn,hj]
  · funext a
    show (cursorUpdated s).getMem a = (s.setMem (rowAddr t 8) (word id)).getMem a
    rw [cursorUpdated,Result.toState_getMem]
    simp only [setCursorRun.res,memEval,Addr.eval,E.eval,h.row,h8,hid,
      MachineState.getMem,MachineState.setMem]
    split <;> simp_all

def appendDest (s : MachineState) (b : ℕ) :=
  if s.getWord32 (ptr32 keysBase b) = 0 then ptr32 keysBase b
  else ptr32 nextBase (tailId s b)

def linked (s : MachineState) (t id b : ℕ) :=
  (bookkeep s t id (s.getMem (rowAddr t 6))).setWord32
    (appendDest s b) (BitVec.ofNat 32 id)

private theorem keep_frame {s u : MachineState} {r : List Reg} (h : RegsPreserved r s u)
    (hr : ∀ z ∈ r, z ≠ .x2 ∧ ¬ callee z) : paused s u :=
  ⟨h _ (fun he => (hr _ he).1 rfl),fun z hz => h z (fun he => (hr _ he).2 hz)⟩

private theorem paused_trans {s u v : MachineState} (h : paused s u) (g : paused u v) :
    paused s v :=
  ⟨g.1.trans h.1,fun r hr => (g.2 r hr).trans (h.2 r hr)⟩

private theorem count_ne_tail {s u : MachineState} {t id b : ℕ} {cnt : Word}
    (ht : t < 1024) (hb : b < 8110) (hm : u.mem = (bookkeep s t id cnt).mem) :
    tailId u b = tailId s b := by
  have hphys : (alignToDword (ptr32 hitsBase b)).toNat ≥ hitsBase := by
    rw [alignToDword_toNat,ptr32_nat roomHits hb.le]
    unfold hitsBase
    omega
  have hn (j : ℕ) (hj : j < 14) : alignToDword (ptr32 hitsBase b) ≠ rowAddr t j := by
    intro he
    rw [he,row_nat ht hj] at hphys
    unfold hitsBase at hphys
    omega
  unfold tailId
  rw [MachineState.getWord32,MachineState.getMem,hm,← MachineState.getMem,bookkeep,
    MachineState.getMem_setMem_ne (hn 9 (by decide)),MachineState.getMem_setMem_ne (hn 6 (by decide))]
  rfl

private theorem sx_zero (w : BitVec 32) : w.signExtend 64 = 0#64 ↔ w = 0 := by
  constructor
  · intro h
    have he := congrArg BitVec.toNat h
    have hw := w.isLt
    rw [BitVec.toNat_signExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),
      show (0#64).toNat = 0 from rfl] at he
    apply BitVec.eq_of_toNat_eq
    change w.toNat = 0
    omega
  · intro h
    rw [h]
    rfl

theorem append_link {s : MachineState} {p : Word} {t id b : ℕ}
    (h : Control s p t) (hp : s.pc = 0x21b0) (ht : t < 1024) (hb : b < 8110) (hi : id < 160000)
    (hkey : s.getReg .x14 = ptr32 keysBase b) (hid : s.getReg .x10 = word id)
    (hpacked : s.getReg .x12 = word id <<< 32) (hbuck : s.getReg .x13 = word b <<< 2)
    (hcount : s.getReg .x16 = s.getMem (rowAddr t 6)) (htail : tailId s b < 160000) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 11 ∧ u.pc = 0x21dc ∧
      RegsPreserved [.x12,.x14,.x15,.x16] s u ∧ u.getReg .x12 = word id ∧
      u.mem = (linked s t id b).mem := by
  let v := (s.setReg .x15 ((s.getWord32 (ptr32 keysBase b)).signExtend 64)).setPC 0x21b4
  have hv := key_read hp hkey hb
  have hreg : RegsPreserved [.x15] s v := by
    intro r hr
    cases r <;> simp at hr <;> rfl
  have hcv := h.move (keep_frame hreg (by intro z hz; cases z <;> simp [callee] at hz ⊢))
  let w := afterCount v
  have hvpacked : v.getReg .x12 = word id <<< 32 := hpacked
  have hvcnt : v.getReg .x16 = s.getMem (rowAddr t 6) := hcount
  obtain ⟨hw,hpc,hidw,hwr,hwm⟩ := append_count hcv ht hi rfl hvpacked hvcnt
  have hwm' : w.mem = (bookkeep s t id (s.getMem (rowAddr t 6))).mem := hwm
  have hphase : RegsPreserved [.x12,.x14,.x15,.x16] s w :=
    hreg.trans hwr (by intro r hr; cases r <;> simp_all) (by intro r hr; cases r <;> simp_all)
  have hcw := h.move (keep_frame hphase (by intro z hz; cases z <;> simp [callee] at hz ⊢))
  have hkeynz : v.getReg .x15 = 0#64 ↔ s.getWord32 (ptr32 keysBase b) = 0 :=
    sx_zero _
  by_cases he : s.getWord32 (ptr32 keysBase b) = 0
  · have hwpc : w.pc = 0x21d8 := hpc.trans (if_pos (hkeynz.mpr he))
    have haddr : w.getReg .x14 = ptr32 keysBase b :=
      (hwr .x14 (by decide)).trans ((hreg .x14 (by decide)).trans hkey)
    have hs := enqueue_store hwpc haddr ((hphase _ (by decide)).trans hid) (ptr32_valid room_keys hb)
    refine ⟨_,7,hv.trans (hw.trans hs),by decide,rfl,?_,hidw,?_⟩
    · exact hphase
    · simp only [linked,appendDest,if_pos he,MachineState.setWord32,MachineState.setPC,
        MachineState.setMem,MachineState.getMem,hwm']
  · have hwpc : w.pc = 0x21c8 := hpc.trans (if_neg (mt hkeynz.mp he))
    have htw : tailId w b = tailId s b := count_ne_tail ht hb hwm'
    obtain ⟨q,hq,hpq,haq,hrq,hmq⟩ :=
      check_tail hcw hwpc hb ((hphase _ (by decide)).trans hbuck)
    rw [htw] at haq
    have hu := enqueue_store hpq haq ((hrq _ (by decide)).trans ((hphase _ (by decide)).trans hid))
      (ptr32_valid roomNext htail)
    refine ⟨_,11,hv.trans (hw.trans (hq.trans hu)),le_rfl,rfl,?_,?_,?_⟩
    · exact hphase.trans hrq (fun _ e => e) (by intro r hr; simp_all)
    · exact (hrq _ (by decide)).trans hidw
    · simp only [linked,appendDest,if_neg he,MachineState.setWord32,MachineState.setPC,
        MachineState.setMem,MachineState.getMem,hmq,hwm']

def setHits (s : MachineState) (id b : ℕ) :=
  s.setWord32 (ptr32 hitsBase b) (BitVec.ofNat 32 id)

def oppositeId (s : MachineState) (id b opp : ℕ) :=
  ((setHits s id b).getWord32 (ptr32 keysBase opp)).toNat

def bucketFinished (s : MachineState) (t id b opp : ℕ) :=
  ((setHits s id b).setWord32 (ptr32 nextBase id) 0).setMem (rowAddr t 8)
    (word (oppositeId s id b opp))

theorem append_finish {s : MachineState} {p : Word} {t child other id b : ℕ} {v : Word}
    (h : Control s p t) (ht : t < 1024) (hp : s.pc = 0x21dc) (hc : other < 1024)
    (hchild : s.getReg .x9 = word child) (hop : word child ^^^ 1#64 = word other)
    (hshift : s.getReg .x13 = word b <<< 2) (hb : b < 8110)
    (hid : s.getReg .x10 = word id) (hn : s.getReg .x12 = word id) (hi : id < 160000)
    (hval : s.getReg .x11 = v) (ho : bucket s other v < 8110)
    (hz : oppositeId s id b (bucket s other v) < 160000) :
    ∃ u, Steps keygenImage s 20 20 u ∧ u.pc = loopPC (oppositeId s id b (bucket s other v)) ∧
      u.getReg .x13 = word (oppositeId s id b (bucket s other v)) ∧ Control u p t ∧
      u.mem = (bucketFinished s t id b (bucket s other v)).mem ∧ paused s u := by
  let opp := bucket s other v
  let z := oppositeId s id b opp
  obtain ⟨hv,hpv,ha,h14,h15,hr,hm⟩ := append_hit_addr h hp hc hchild hop hshift
  have hh := hits_store hpv hb ha ((hr .x10 (by decide)).trans hid)
  let q := ((afterHit s).setWord32 (ptr32 hitsBase b) (BitVec.ofNat 32 id)).setPC 0x2200
  have hpvkeep := keep_frame hr (by intro r hr; cases r <;> simp [callee] at hr ⊢)
  have hq : paused s q := ⟨hpvkeep.1,hpvkeep.2⟩
  have hqval : q.getReg .x11 = v := (hr .x11 (by decide)).trans hval
  have hqn : q.getReg .x12 = word id := (hr .x12 (by decide)).trans hn
  have hqm : q.mem = (setHits s id b).mem := by
    simp only [q,setHits,MachineState.setWord32,MachineState.setMem,MachineState.setPC,
      MachineState.getMem,hm]
  obtain ⟨hu,hua,hur,hum⟩ := opposite_prepare (h.move hq) rfl hqval h14 h15
  let u := otherReady q
  have hup : paused q u := keep_frame hur (by intro r hr; cases r <;> simp [callee] at hr ⊢)
  have hf : fetch keygenImage u = some (.base (.LWU .x13 .x11 0)) :=
    CodeAt.fetch_at oppositeLoad_at 0 0x0005e683#32 rfl u rfl
  have hlook := lwu_step hf hua (ptr32_valid room_keys ho)
  have hword : (u.getWord32 (ptr32 keysBase opp)).zeroExtend 64 = word z := by
    simp only [MachineState.getWord32,MachineState.getMem,
      z,oppositeId,BitVec.toNat_eq,BitVec.toNat_setWidth,word,BitVec.toNat_ofNat]
    rfl
  change Steps keygenImage u 1 1
    ((u.setReg .x13 ((u.getWord32 (ptr32 keysBase opp)).zeroExtend 64)).setPC (u.pc+4#64)) at hlook
  rw [hword,show u.pc = 0x2214 from rfl] at hlook
  let w := (u.setReg .x13 (word z)).setPC 0x2218
  have hwp : paused u w := by
    refine ⟨rfl,?_⟩
    intro r hc
    cases r <;> simp [callee] at hc <;> rfl
  have hwn : w.getReg .x12 = word id := (hur .x12 (by decide)).trans hqn
  obtain ⟨f,hf,hpf,hrf,hmf⟩ :=
    clear_next (h.move (paused_trans (paused_trans hq hup) hwp)) rfl hwn hi
  have hfp : paused s f := paused_trans (paused_trans (paused_trans hq hup) hwp)
    (keep_frame hrf (by intro r hr; cases r <;> simp [callee] at hr ⊢))
  have hfz : f.getReg .x13 = word z := (hrf .x13 (by decide)).trans rfl
  obtain ⟨hwrite,hpc,hregs,hmem⟩ := cursor_write (h.move hfp) ht hpf hfz hz
  have hfinal := paused_trans hfp (keep_frame hregs (by simp))
  refine ⟨cursorUpdated f,hv.trans (hh.trans (hu.trans (hlook.trans (hf.trans hwrite)))),
    hpc,(hregs .x13 (by decide)).trans hfz,h.move hfinal,?_,hfinal⟩
  have hwm : w.mem = (setHits s id b).mem := hum.trans hqm
  have hfm : f.mem = ((setHits s id b).setWord32 (ptr32 nextBase id) 0).mem := by
    rw [hmf]
    simp only [MachineState.setWord32,MachineState.setMem,MachineState.getMem,hwm]
  rw [hmem,bucketFinished]
  simp only [MachineState.setMem,hfm,z,opp]

private theorem linked_rows {s : MachineState} {t id b other j : ℕ}
    (ht : t < 1024) (hb : b < 8110) (ho : other < 1024) (hj : j = 12 ∨ j = 13)
    (tail : tailId s b < 160000) :
    (linked s t id b).getMem (rowAddr other j) = s.getMem (rowAddr other j) := by
  have hlt : j < 14 := by omega
  have h6 : rowAddr other j ≠ rowAddr t 6 :=
    Init.row_distinct ho ht hlt (by decide) (Or.inr (by omega))
  have h9 : rowAddr other j ≠ rowAddr t 9 :=
    Init.row_distinct ho ht hlt (by decide) (Or.inr (by omega))
  have he : rowAddr other j ≠ alignToDword (appendDest s b) := by
    rw [ne_eq,BitVec.toNat_eq,row_nat ho hlt,appendDest]
    split
    · unfold keysBase
      rw [alignToDword_toNat,ptr32_nat room_keys hb.le]
      omega
    · rw [alignToDword_toNat,ptr32_nat roomNext tail.le]
      unfold nextBase
      omega
  rw [linked,MachineState.setWord32,MachineState.getMem_setMem_ne he,bookkeep,
    MachineState.getMem_setMem_ne h9,MachineState.getMem_setMem_ne h6]

private theorem linked_mem {s u : MachineState} (h : u.mem = s.mem) (t id b : ℕ) :
    (linked u t id b).mem = (linked s t id b).mem := by
  simp only [linked,bookkeep,appendDest,tailId,MachineState.getWord32,MachineState.getMem,
    MachineState.setWord32,MachineState.setMem,h]

private theorem opposite_mem {s u : MachineState} (h : u.mem = s.mem) (id b opp : ℕ) :
    oppositeId u id b opp = oppositeId s id b opp := by
  simp only [oppositeId,setHits,MachineState.getWord32,MachineState.getMem,
    MachineState.setWord32,MachineState.setMem,h]

private theorem bucketFinish_mem {s u : MachineState} (h : u.mem = s.mem) (t id b opp : ℕ) :
    (bucketFinished u t id b opp).mem = (bucketFinished s t id b opp).mem := by
  simp only [bucketFinished,opposite_mem h,setHits,MachineState.getMem,
    MachineState.setWord32,MachineState.setMem,h]

def enqueue (s : MachineState) (t id b opp : ℕ) :=
  bucketFinished (linked s t id b) t id b opp

/-- Append a delivered child to its bucket and load the opposite bucket's head.
The step count includes the optional lookup of the previous tail. -/
theorem append {s : MachineState} {p : Word} {t c d id : ℕ} (h : Control s p t)
    (hp : s.pc = 0x2168) (ht : t < 1024) (hc : c < 1024) (hd : d < 1024)
    (hchild : s.getReg .x9 = word c) (hop : word c ^^^ 1#64 = word d)
    (hid : s.getReg .x10 = word id) (hi : id < 160000)
    (hb : bucket s c (s.getMem (valPtr id)) < 8110)
    (ho : bucket s d (s.getMem (valPtr id)) < 8110)
    (hTail : tailId s (bucket s c (s.getMem (valPtr id))) < 160000)
    (hNext : oppositeId (linked s t id (bucket s c (s.getMem (valPtr id))))
      id (bucket s c (s.getMem (valPtr id))) (bucket s d (s.getMem (valPtr id))) < 160000) :
    let v := s.getMem (valPtr id)
    let b := bucket s c v
    let opp := bucket s d v
    let z := oppositeId (linked s t id b) id b opp
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 49 ∧ u.pc = loopPC z ∧
      u.getReg .x13 = word z ∧ Control u p t ∧ u.mem = (enqueue s t id b opp).mem ∧ paused s u := by
  dsimp only
  let v := s.getMem (valPtr id)
  let b := bucket s c v
  let opp := bucket s d v
  let z := oppositeId (linked s t id b) id b opp
  let q := appendReady s
  obtain ⟨hq,hqp,hval,hshift,hqb,hkey,hcount,hqr,hqm⟩ := append_prepare h hp ht hc hi hchild hid
  have hqpass := keep_frame hqr (by intro r hr; cases r <;> simp [callee] at hr ⊢)
  have htailq : tailId q b = tailId s b := by
    have hqm' : q.mem = s.mem := hqm
    simp only [tailId,MachineState.getWord32,MachineState.getMem,hqm']
  have hcounter : q.getReg .x16 = q.getMem (rowAddr t 6) :=
    hcount.trans (congrFun hqm _).symm
  obtain ⟨w,k,hk,hkb,hwp,hwr,hwn,hwm⟩ :=
    append_link (h.move hqpass) hqp ht hb hi hkey ((hqr _ (by decide)).trans hid)
      hshift hqb hcounter (by rw [htailq];exact hTail)
  have hwpass := keep_frame hwr (by intro r hr; cases r <;> simp [callee] at hr ⊢)
  have hws := paused_trans hqpass hwpass
  have hwrow : w.mem = (linked s t id b).mem := hwm.trans (linked_mem hqm t id b)
  have hbuck : bucket w d v = opp := by
    have he (j : ℕ) (hj : j = 12 ∨ j = 13) : w.getMem (rowAddr d j) = s.getMem (rowAddr d j) :=
      (congrFun hwrow _).trans (linked_rows ht hb hd hj hTail)
    unfold opp bucket bucketWord
    rw [he 12 (Or.inl rfl),he 13 (Or.inr rfl)]
  have hnext : oppositeId w id b (bucket w d v) = z := by
    rw [hbuck,opposite_mem hwrow]
  obtain ⟨u,hu,hup,huz,huc,hum,hupass⟩ := append_finish (h.move hws) ht hwp hd
    ((hws.2 .x9 (by unfold callee; decide)).trans hchild) hop
    ((hwr _ (by decide)).trans hqb) hb ((hwr _ (by decide)).trans ((hqr _ (by decide)).trans hid))
    hwn hi ((hwr _ (by decide)).trans hval) (by rw [hbuck];exact ho)
    (by rw [hnext]; exact hNext)
  refine ⟨u,18+k+20,(hq.trans hk).trans hu,by omega,?_,?_,huc,?_,paused_trans hws hupass⟩
  · rw [hnext] at hup
    exact hup
  · rw [hnext] at huz
    exact huz
  · rw [hbuck] at hum
    exact hum.trans (bucketFinish_mem hwrow t id b opp)

/-- Resume the fill state after the nested child call. -/
theorem resume {s u : MachineState} {p : Word} {t c id : ℕ}
    (h : Control s p t) (hs : s.getReg .x9 = word c) (hm : paused s u)
    (hp : u.pc = 0x2164) (hi : u.getReg .x10 = word id) (hb : id < 160000) :
    Steps keygenImage u 1 1 (testedMore u) ∧
    (testedMore u).pc = (if id = 0 then 0x22ac else 0x2168) ∧
    (testedMore u).getReg .x10 = word id ∧ (testedMore u).getReg .x9 = word c ∧
    Control (testedMore u) p t ∧ (testedMore u).mem = u.mem ∧ paused u (testedMore u) := by
  obtain ⟨hr,hpc,hp',hmem⟩ := more_test hp
  have hkeep := keep_frame hp' (by simp)
  have hc := h.move (paused_trans hm hkeep)
  refine ⟨hr,?_,(hp' _ (by decide)).trans hi,
    (hp' _ (by decide)).trans ((hm.2 _ (by unfold callee; decide)).trans hs),hc,hmem,hkeep⟩
  simpa only [hi,word_zero hb] using hpc

end Fill
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
