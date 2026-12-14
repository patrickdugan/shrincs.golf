import ShrincsGolfCandidate.Match.Tapered.MachineInsert
import ShrincsGolfCandidate.Match.Tapered.MachineReplay

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 240000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

namespace Search
namespace Batch
open Init (word rowAddr row_valid row_offset row_nat address_math)

/-- 15 instructions, 15 ordinary cycles. -/
def bPushCode : List (BitVec 32) := [
  0xf8010113#32, 0x06113c23#32, 0x06813823#32, 0x06913423#32, 0x07213023#32,
  0x05313c23#32, 0x05413823#32, 0x05513423#32, 0x05613023#32, 0x03713c23#32,
  0x03813823#32, 0x03913423#32, 0x03a13023#32, 0x01b13c23#32, 0x08010413#32]

shrincs_block bPushRun := symRun {noAlias := true} bPushCode 0x2308#64 15

theorem bPush_at : CodeAt keygenImage 0x2308#64 bPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def bSetupCode : List (BitVec 32) := [
  0x00050493#32, 0x00451513#32, 0x00749593#32, 0x40a585b3#32, 0x00130b37#32,
  0x498b0b13#32, 0x00bb09b3#32, 0x0289b503#32, 0x0209b583#32, 0x00155913#32,
  0x2a059263#32]

shrincs_block bSetupRun := symRun {noAlias := true} bSetupCode 0x2344#64 11

theorem bSetup_at : CodeAt keygenImage 0x2344#64 bSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def bLeftCode : List (BitVec 32) := [
  0xf9243823#32, 0x00149513#32, 0x00150913#32, 0x00000097#32, 0xf8c080e7#32]

shrincs_block bLeftRun := symRun {noAlias := true} bLeftCode 0x2370#64 5

theorem bLeft_at : CodeAt keygenImage 0x2370#64 bLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def bRightCode : List (BitVec 32) := [
  0x00090513#32, 0x00000097#32, 0xf80080e7#32]

shrincs_block bRightRun := symRun {noAlias := true} bRightCode 0x2384#64 3

theorem bRight_at : CodeAt keygenImage 0x2384#64 bRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def bTipCallCode : List (BitVec 32) := [
  0x00100693#32, 0x00048513#32, 0x00000593#32, 0x00000613#32, 0x00000097#32,
  0x354080e7#32]

shrincs_block bTipCallRun := symRun {noAlias := true} bTipCallCode 0x25f8#64 6

theorem bTipCall_at : CodeAt keygenImage 0x25f8#64 bTipCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def bTipTestCode : List (BitVec 32) := [
  0x0389b683#32, 0x0009b503#32, 0xfea6e0e3#32]

shrincs_block bTipTestRun := symRun {noAlias := true} bTipTestCode 0x2610#64 3

theorem bTipTest_at : CodeAt keygenImage 0x2610#64 bTipTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipEmptyCode : List (BitVec 32) := [
  0x0c068463#32]

shrincs_block bTipEmptyRun := symRun {noAlias := true} bTipEmptyCode 0x261c#64 1

theorem bTipEmpty_at : CodeAt keygenImage 0x261c#64 bTipEmptyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def bTipListCode : List (BitVec 32) := [
  0x0509b583#32, 0x0289b503#32, 0x01258633#32, 0x00261613#32, 0x0078e737#32,
  0xda870713#32, 0x00c70633#32, 0x00a686b3#32, 0x00592737#32, 0x0a870713#32,
  0x007e27b7#32, 0xd6878793#32, 0x00050813#32, 0x0180006f#32]

shrincs_block bTipListRun := symRun {noAlias := true} bTipListCode 0x2620#64 14

theorem bTipList_at : CodeAt keygenImage 0x2620#64 bTipListCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def bTipNextCode : List (BitVec 32) := [
  0x00460613#32, 0x00180813#32, 0x00150513#32, 0x00158593#32, 0x06d80863#32]

shrincs_block bTipNextRun := symRun {noAlias := true} bTipNextCode 0x2658#64 5

theorem bTipNext_at : CodeAt keygenImage 0x2658#64 bTipNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def bTipFlagAddrCode : List (BitVec 32) := [
  0x02081893#32, 0x0208d893#32, 0x011708b3#32]

shrincs_block bTipFlagAddrRun := symRun {noAlias := true} bTipFlagAddrCode 0x266c#64 3

theorem bTipFlagAddr_at : CodeAt keygenImage 0x266c#64 bTipFlagAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipFlagLoadCode : List (BitVec 32) := [
  0x0008c883#32]


theorem bTipFlagLoad_at : CodeAt keygenImage 0x2678#64 bTipFlagLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipFirstWriteCode : List (BitVec 32) := [
  0x00a62023#32]


theorem bTipFirstWrite_at : CodeAt keygenImage 0x267c#64 bTipFirstWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipSkipCode : List (BitVec 32) := [
  0xfc089ce3#32]

shrincs_block bTipSkipRun := symRun {noAlias := true} bTipSkipCode 0x2680#64 1

theorem bTipSkip_at : CodeAt keygenImage 0x2680#64 bTipSkipCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def bTipCleanAddrCode : List (BitVec 32) := [
  0x0589b883#32, 0x00188293#32, 0x0459bc23#32, 0x012888b3#32, 0x00289893#32,
  0x011788b3#32]

shrincs_block bTipCleanAddrRun := symRun {noAlias := true} bTipCleanAddrCode 0x2684#64 6

theorem bTipCleanAddr_at : CodeAt keygenImage 0x2684#64 bTipCleanAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipWriteCleanCode : List (BitVec 32) := [
  0x00a8a023#32]


theorem bTipWriteClean_at : CodeAt keygenImage 0x269c#64 bTipWriteCleanCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipJumpCode : List (BitVec 32) := [
  0xfb9ff06f#32]

shrincs_block bTipJumpRun := symRun {noAlias := true} bTipJumpCode 0x26a0#64 1

theorem bTipJump_at : CodeAt keygenImage 0x26a0#64 bTipJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def bTipCloseCode : List (BitVec 32) := [
  0x00000513#32, 0x04b9b823#32, 0x1800006f#32]

shrincs_block bTipCloseRun := symRun {noAlias := true} bTipCloseCode 0x26d8#64 3

theorem bTipClose_at : CodeAt keygenImage 0x26d8#64 bTipCloseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def bTipNoListCode : List (BitVec 32) := [
  0x00000513#32, 0x1780006f#32]

shrincs_block bTipNoListRun := symRun {noAlias := true} bTipNoListCode 0x26e4#64 2

theorem bTipNoList_at : CodeAt keygenImage 0x26e4#64 bTipNoListCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def bPopCode : List (BitVec 32) := [
  0x07813083#32, 0x07013403#32, 0x06813483#32, 0x06013903#32, 0x05813983#32,
  0x05013a03#32, 0x04813a83#32, 0x04013b03#32, 0x03813b83#32, 0x03013c03#32,
  0x02813c83#32, 0x02013d03#32, 0x01813d83#32, 0x08010113#32, 0x00008067#32]

shrincs_block bPopRun := symRun {noAlias := true} bPopCode 0x2860#64 15

theorem bPop_at : CodeAt keygenImage 0x2860#64 bPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- The three call sites of the batch routine. -/
def Link (a : Word) : Prop := a = 0x13b0 ∨ a = 0x2384 ∨ a = 0x2390

def savedReg : ℕ → Reg
  | 3 => .x27
  | 4 => .x26
  | 5 => .x25
  | 6 => .x24
  | 7 => .x23
  | 8 => .x22
  | 9 => .x21
  | 10 => .x20
  | 11 => .x19
  | 12 => .x18
  | 13 => .x9
  | 14 => .x8
  | _ => .x1

/-- The stack slots above the local variables hold the caller's saved registers. -/
def Saved (s u : MachineState) (p : Word) : Prop :=
  ∀ j, 3 ≤ j → j < 16 → u.getMem (cell p j) = s.getReg (savedReg j)

theorem Saved.move {s u v : MachineState} {p : Word} (h : Saved s u p) (hr : room p 16)
    (hm : ∀ q : Word, p.toNat + 24 ≤ q.toNat → v.getMem q = u.getMem q) :
    Saved s v p := by
  intro j hj hk
  rw [hm _ (by rw [cell_nat hr hk.le];omega)]
  exact h j hj hk

private theorem saveOff (p : Word) (j : ℕ) (off : Word)
    (he : off = word (2^64-128+8*j)) :
    cell p 16 + off = cell p j := by
  rw [he]
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def pushed (s : MachineState) := bPushRun.res.toState s

def pushWords (s : MachineState) (p q : Word) : Word :=
  if q = cell p 3 then s.getReg .x27 else
  if q = cell p 4 then s.getReg .x26 else
  if q = cell p 5 then s.getReg .x25 else
  if q = cell p 6 then s.getReg .x24 else
  if q = cell p 7 then s.getReg .x23 else
  if q = cell p 8 then s.getReg .x22 else
  if q = cell p 9 then s.getReg .x21 else
  if q = cell p 10 then s.getReg .x20 else
  if q = cell p 11 then s.getReg .x19 else
  if q = cell p 12 then s.getReg .x18 else
  if q = cell p 13 then s.getReg .x9 else
  if q = cell p 14 then s.getReg .x8 else
  if q = cell p 15 then s.getReg .x1 else s.getMem q

theorem push_mem {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 16) (q : Word) :
    (pushed s).getMem q = pushWords s p q := by
  simp only [pushed,Result.toState,SymState.toState_getMem,bPushRun.res,memEval,Addr.eval,E.eval,hs]
  rw [saveOff p 3 18446744073709551512#64 rfl, saveOff p 4 18446744073709551520#64 rfl, saveOff p 5 18446744073709551528#64 rfl, saveOff p 6 18446744073709551536#64 rfl,
    saveOff p 7 18446744073709551544#64 rfl, saveOff p 8 18446744073709551552#64 rfl, saveOff p 9 18446744073709551560#64 rfl, saveOff p 10 18446744073709551568#64 rfl,
    saveOff p 11 18446744073709551576#64 rfl, saveOff p 12 18446744073709551584#64 rfl, saveOff p 13 18446744073709551592#64 rfl, saveOff p 14 18446744073709551600#64 rfl,
    saveOff p 15 18446744073709551608#64 rfl]
  rfl

theorem push_saved {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 16) :
    Saved s (pushed s) p := by
  intro j hj hk
  rw [push_mem hs]
  have he (i k : ℕ) : cell p i = cell p k ↔ (8*i)%2^64 = (8*k)%2^64 := by
    rw [cell,cell,add_right_inj,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  interval_cases j <;> norm_num [pushWords,he,savedReg]

theorem push_keep {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 16)
    (hr : room p 16) : Search.Stable s (pushed s) (p.toNat+24) (p.toNat+128) := by
  intro q hq
  have hn (j : ℕ) (hj : 3 ≤ j) (hk : j < 16) : q ≠ cell p j :=
    outside_ne (lo:=3) (hi:=16) hr hq hj hk hk.le
  rw [push_mem hs,pushWords]
  repeat' rw [if_neg (hn _ (by decide) (by decide))]

theorem push_steps {s : MachineState} {p : Word} (hp : s.pc = 0x2308)
    (hs : s.getReg .x2 = cell p 16) (hr : room p 16) :
    Steps keygenImage s 15 15 (pushed s) ∧ (pushed s).pc = 0x2344 ∧
      (pushed s).getReg .x2 = p ∧ (pushed s).getReg .x8 = cell p 16 ∧
      RegsPreserved [.x2,.x8] s (pushed s) ∧ Saved s (pushed s) p ∧
      Search.Stable s (pushed s) (p.toNat+24) (p.toNat+128) := by
  have ho : bPushRun.res.obligs s := by
    simp only [Result.obligs,bPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    rw [saveOff p 3 18446744073709551512#64 rfl, saveOff p 4 18446744073709551520#64 rfl, saveOff p 5 18446744073709551528#64 rfl, saveOff p 6 18446744073709551536#64 rfl,
      saveOff p 7 18446744073709551544#64 rfl, saveOff p 8 18446744073709551552#64 rfl, saveOff p 9 18446744073709551560#64 rfl, saveOff p 10 18446744073709551568#64 rfl,
      saveOff p 11 18446744073709551576#64 rfl, saveOff p 12 18446744073709551584#64 rfl, saveOff p 13 18446744073709551592#64 rfl, saveOff p 14 18446744073709551600#64 rfl,
      saveOff p 15 18446744073709551608#64 rfl]
    exact ⟨cell_valid (i:=3) hr (by decide),cell_valid (i:=4) hr (by decide),cell_valid (i:=5) hr (by decide),
      cell_valid (i:=6) hr (by decide),cell_valid (i:=7) hr (by decide),cell_valid (i:=8) hr (by decide),
      cell_valid (i:=9) hr (by decide),cell_valid (i:=10) hr (by decide),cell_valid (i:=11) hr (by decide),
      cell_valid (i:=12) hr (by decide),cell_valid (i:=13) hr (by decide),cell_valid (i:=14) hr (by decide),
      cell_valid (i:=15) hr (by decide)⟩
  refine ⟨symRun_sound bPushRun bPush_at s hp ho,rfl,?_,hs,
    SymState.regsPreserved (clob:=[.x2,.x8]) (st:=bPushRun.res.st) rfl _ _,
    push_saved hs,push_keep hs hr⟩
  change s.getReg .x2 + 18446744073709551488#64 = p
  rw [hs,saveOff p 0 18446744073709551488#64 rfl]
  simp [cell]

def callee : List Reg := [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure Returned (s u : MachineState) : Prop where
  pc : u.pc = s.getReg .x1
  link : u.getReg .x1 = s.getReg .x1
  sp : u.getReg .x2 = s.getReg .x2
  saved : ∀ r ∈ callee, u.getReg r = s.getReg r

def popped (s : MachineState) := bPopRun.res.toState s

/-- The common epilogue preserves the status returned in a0. -/
theorem pop_steps {s u : MachineState} {p : Word} (hp : u.pc = 0x2860)
    (hs : u.getReg .x2 = p) (hr : room p 16) (hk : Saved s u p)
    (hl : Link (s.getReg .x1)) (hsp : s.getReg .x2 = cell p 16) :
    Steps keygenImage u 15 15 (popped u) ∧ Returned s (popped u) ∧
      (popped u).getReg .x10 = u.getReg .x10 ∧ (popped u).mem = u.mem := by
  have ho : bPopRun.res.obligs u := by
    simp only [Result.obligs,bPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    exact ⟨cell_valid (i:=3) hr (by decide),cell_valid (i:=4) hr (by decide),cell_valid (i:=5) hr (by decide),
      cell_valid (i:=6) hr (by decide),cell_valid (i:=7) hr (by decide),cell_valid (i:=8) hr (by decide),
      cell_valid (i:=9) hr (by decide),cell_valid (i:=10) hr (by decide),cell_valid (i:=11) hr (by decide),
      cell_valid (i:=12) hr (by decide),cell_valid (i:=13) hr (by decide),cell_valid (i:=14) hr (by decide),
      cell_valid (i:=15) hr (by decide)⟩
  have hlink : u.getMem (p+120#64) = s.getReg .x1 := hk 15 (by decide) (by decide)
  refine ⟨symRun_sound bPopRun bPop_at u hp ho,⟨?_,?_,?_,?_⟩,rfl,rfl⟩
  · change u.getMem (u.getReg .x2 + 120#64) &&& 0xfffffffffffffffe#64 = _
    rw [hs,hlink]
    rcases hl with h|h|h <;> rw [h] <;> rfl
  · change u.getMem (u.getReg .x2 + 120#64) = _
    rw [hs,hlink]
  · change u.getReg .x2 + 128#64 = _
    rw [hs,hsp]
    rfl
  · intro r hh
    simp only [callee,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [popped,Result.toState,SymState.toState_getReg,bPopRun.res,
      RegFile.get,E.eval,BinOp.eval,hs]
    · exact hk 14 (by decide) (by decide)
    · exact hk 13 (by decide) (by decide)
    · exact hk 12 (by decide) (by decide)
    · exact hk 11 (by decide) (by decide)
    · exact hk 10 (by decide) (by decide)
    · exact hk 9 (by decide) (by decide)
    · exact hk 8 (by decide) (by decide)
    · exact hk 7 (by decide) (by decide)
    · exact hk 6 (by decide) (by decide)
    · exact hk 5 (by decide) (by decide)
    · exact hk 4 (by decide) (by decide)
    · exact hk 3 (by decide) (by decide)


private theorem row_const {t j : ℕ} (ht : t < 1024) :
    ((word t <<< 7) - (word t <<< 4)) + word (1246360+8*j) = rowAddr t j := by
  rw [show word (1246360+8*j) = 1246360#64 + word (8*j) from (bv_ofNat_add _ _).symm,
    ← add_assoc,add_comm _ (1246360#64)]
  exact (congrArg (· + word (8*j)) (address_math ht)).trans (row_offset t j)

def mid (s : MachineState) (t : ℕ) := s.getMem (rowAddr t 5) >>> 1

structure Prepared (s u : MachineState) (t : ℕ) : Prop where
  pc : u.pc = if s.getMem (rowAddr t 4) = 0#64 then 0x2370 else 0x2610
  tree : u.getReg .x9 = word t
  row : u.getReg .x19 = rowAddr t 0
  table : u.getReg .x22 = 1246360
  midpoint : u.getReg .x18 = mid s t
  regs : RegsPreserved [.x9,.x10,.x11,.x18,.x19,.x22] s u
  mem : u.mem = s.mem

theorem setup_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x2344)
    (ha : s.getReg .x10 = word t) (ht : t < 1024) :
    ∃ u, Steps keygenImage s 11 11 u ∧ Prepared s u t := by
  let u := bSetupRun.res.toState s
  let offset := (word t <<< 7) - (word t <<< 4)
  have hbase : offset + 1246400#64 = rowAddr t 5 := row_const (j:=5) ht
  have htip : offset + 1246392#64 = rowAddr t 4 := row_const (j:=4) ht
  have hrow : offset + 1246360#64 = rowAddr t 0 := row_const (j:=0) ht
  have ho : bSetupRun.res.obligs s := by
    simp only [Result.obligs,bSetupRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ha]
    change accessValid (offset + 1246392#64) 8 = true ∧
      accessValid (offset + 1246400#64) 8 = true
    rw [htip,hbase]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  refine ⟨u,symRun_sound bSetupRun bSetup_at s hp ho,?_,ha,?_,rfl,?_,
    SymState.regsPreserved (st:=bSetupRun.res.st) rfl _ _,rfl⟩
  · change (if s.getMem (((s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)) +
      1246392#64) != 0#64 then 0x2610#64 else 0x2370#64) = _
    rw [ha,htip]
    by_cases hb : s.getMem (rowAddr t 4) = 0#64
    · rw [if_pos hb,hb];rfl
    · have hh : (s.getMem (rowAddr t 4) != 0#64) = true := bne_iff_ne.mpr hb
      rw [if_neg hb,hh];rfl
  · change ((s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)) + 1246360#64 = _
    rw [ha]
    exact hrow
  · change s.getMem (((s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)) + 1246400#64) >>> 1 = _
    rw [ha,hbase]
    rfl

/-- Enter the tip loop or the left-child call, with the original frame data saved. -/
theorem enter_steps {s : MachineState} {p : Word} {t : ℕ} (hp : s.pc = 0x2308)
    (ha : s.getReg .x10 = word t) (ht : t < 1024) (hs : s.getReg .x2 = cell p 16)
    (hr : room p 16) (hbase : 1361064 ≤ p.toNat) :
    ∃ u, Steps keygenImage s 26 26 u ∧
      u.pc = (if s.getMem (rowAddr t 4) = 0#64 then 0x2370 else 0x2610) ∧
      u.getReg .x2 = p ∧ u.getReg .x8 = cell p 16 ∧
      u.getReg .x9 = word t ∧ u.getReg .x19 = rowAddr t 0 ∧ u.getReg .x22 = 1246360 ∧
      u.getReg .x18 = mid s t ∧ Saved s u p ∧
      Search.Stable s u (p.toNat+24) (p.toNat+128) ∧
      RegsPreserved [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x22] s u := by
  obtain ⟨hpush,hpc,hsp,hfp,hg,hk,hm⟩ := push_steps hp hs hr
  obtain ⟨u,hu,h⟩ := setup_steps hpc ((hg .x10 (by decide)).trans ha) ht
  have hread (j : ℕ) (hj : j < 14) :
      (pushed s).getMem (rowAddr t j) = s.getMem (rowAddr t j) :=
    hm _ (by left;rw [row_nat ht hj];omega)
  have hmid : mid (pushed s) t = mid s t := by rw [mid,mid,hread _ (by decide)]
  have htip : u.pc = (if s.getMem (rowAddr t 4) = 0#64 then 0x2370 else 0x2610) := by
    rw [h.pc,hread _ (by decide)]
  refine ⟨u,hpush.trans hu,htip,(h.regs .x2 (by decide)).trans hsp,
    (h.regs .x8 (by decide)).trans hfp,h.tree,h.row,h.table,h.midpoint.trans hmid,?_,?_,?_⟩
  · intro j hj hj'
    rw [MachineState.getMem,h.mem]
    exact hk j hj hj'
  · intro q hq
    rw [MachineState.getMem,h.mem]
    exact hm _ hq
  · apply hg.trans h.regs
    all_goals intro r g
    all_goals cases r <;> first | decide | simp at g

structure Call (u : MachineState) (t : ℕ) (link : Word) : Prop where
  pc : u.pc = 0x2308
  link : u.getReg .x1 = link
  tree : u.getReg .x10 = word t

private theorem child_word (t : ℕ) : word t <<< 1 = word (2*t) := by
  rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
  rw [show word (2*t) = BitVec.ofNat 64 (2*t) from rfl,BitVec.toNat_ofNat]
  have hm : t % 2^64 * 2 % 2^64 = t * 2 % 2^64 := by
    calc
      (t % 2^64 * 2) % 2^64 = (t % 2^64 * (2 % 2^64)) % 2^64 := rfl
      _ = (t*2)%2^64 := (Nat.mul_mod _ _ _).symm
  simpa only [Nat.mul_comm 2 t, show (2:ℕ)^1 = 2 from rfl] using hm

/-- The left-child call spills the parent's array midpoint and retains the right index. -/
theorem left_steps {s : MachineState} {p : Word} {t : ℕ}
    (hp : s.pc = 0x2370) (hf : s.getReg .x8 = cell p 16) (ht : s.getReg .x9 = word t)
    (hr : room p 16) :
    ∃ u, Steps keygenImage s 5 5 u ∧ Call u (2*t) 0x2384 ∧
      u.getReg .x18 = word (2*t+1) ∧ (u.mem = (s.setMem (cell p 2) (s.getReg .x18)).mem) ∧
      RegsPreserved [.x1,.x10,.x18] s u := by
  let u := bLeftRun.res.toState s
  have haddr : s.getReg .x8 + 0xffffffffffffff90#64 = cell p 2 := by
    rw [hf,saveOff p 2 18446744073709551504#64 rfl]
  have ho : bLeftRun.res.obligs s := by
    simp only [Result.obligs,bLeftRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,haddr]
    exact cell_valid hr (by decide)
  have ha : u.getReg .x10 = word (2*t) := by
    change s.getReg .x9 <<< 1 = _
    rw [ht,child_word]
  refine ⟨u,symRun_sound bLeftRun bLeft_at s hp ho,⟨rfl,rfl,ha⟩,?_,?_,
    SymState.regsPreserved (st:=bLeftRun.res.st) rfl _ _⟩
  · change (s.getReg .x9 <<< 1) + 1#64 = _
    rw [ht,child_word]
    exact bv_ofNat_add _ _
  · funext q
    change u.getMem q = (s.setMem (cell p 2) (s.getReg .x18)).getMem q
    simp only [u,Result.toState,SymState.toState_getMem,bLeftRun.res,memEval,Addr.eval,E.eval,haddr]
    by_cases hq : q = cell p 2
    · rw [hq,if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg hq,MachineState.getMem_setMem_ne hq]

/-- The right-child call reads the index preserved across the left call. -/
theorem right_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x2384)
    (ht : s.getReg .x18 = word (2*t+1)) :
    ∃ u, Steps keygenImage s 3 3 u ∧ Call u (2*t+1) 0x2390 ∧
      RegsPreserved [.x1,.x10] s u ∧ u.mem = s.mem :=
  ⟨_,symRun_sound bRightRun bRight_at s hp (by trivial),⟨rfl,rfl,ht⟩,
    SymState.regsPreserved (st:=bRightRun.res.st) rfl _ _,rfl⟩

structure TipAt (s : MachineState) (t count cap : ℕ) : Prop where
  pc : s.pc = 0x2610
  tree : s.getReg .x9 = word t
  row : s.getReg .x19 = rowAddr t 0
  seen : s.getMem (rowAddr t 7) = word count
  bound : s.getMem (rowAddr t 0) = word cap

theorem tip_test {s : MachineState} {t count cap : ℕ}
    (h : TipAt s t count cap) (ht : t < 1024) (hn : count < 160000) (hc : cap < 160000) :
    ∃ u, Steps keygenImage s 3 3 u ∧ u.pc = (if count < cap then 0x25f8 else 0x261c) ∧
      u.getReg .x13 = word count ∧ RegsPreserved [.x10,.x13] s u ∧ u.mem = s.mem := by
  let u := bTipTestRun.res.toState s
  have ho : bTipTestRun.res.obligs s := by
    simp only [Result.obligs,bTipTestRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    rw [show 0#64 = (0 : Word) from rfl,add_zero,
      show rowAddr t 0 + 56#64 = rowAddr t 7 from row_offset t 7]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  have he : s.getMem (s.getReg .x19 + 56#64) = word count := by
    rw [h.row,show rowAddr t 0 + 56#64 = rowAddr t 7 from row_offset t 7,h.seen]
  refine ⟨u,symRun_sound bTipTestRun bTipTest_at s h.pc ho,?_,he,
    SymState.regsPreserved (st:=bTipTestRun.res.st) rfl _ _,rfl⟩
  change (if (s.getMem (s.getReg .x19 + 56#64)).ult (s.getMem (s.getReg .x19))
    then 0x25f8#64 else 0x261c#64) = _
  rw [he,h.row,h.bound]
  have hlt : (word count).ult (word cap) = true ↔ count < cap := by
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  simp only [hlt]
  rfl

structure TipInsert (u : MachineState) (t : ℕ) : Prop where
  pc : u.pc = 0x295c
  link : u.getReg .x1 = 0x2610
  tree : u.getReg .x10 = word t
  left : u.getReg .x11 = 0
  right : u.getReg .x12 = 0
  batch : u.getReg .x13 = 1

theorem tip_call {s : MachineState} {t : ℕ} (hp : s.pc = 0x25f8)
    (ht : s.getReg .x9 = word t) :
    ∃ u, Steps keygenImage s 6 6 u ∧ TipInsert u t ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s u ∧ u.mem = s.mem :=
  ⟨_,symRun_sound bTipCallRun bTipCall_at s hp (by trivial),⟨rfl,rfl,ht,rfl,rfl,rfl⟩,
    SymState.regsPreserved (st:=bTipCallRun.res.st) rfl _ _,rfl⟩

/-- Batch insertion runs until the row reaches capacity. Each call round adds
nine ordinary cycles to the bound supplied by the insertion specification. -/
theorem fill_tip {α : Type} {s : MachineState} {t start cap fee : ℕ}
    {insert : ℕ → OracleComp HashSpec α} {I : ℕ → List α → MachineState → Prop}
    (h : TipAt s t start cap) (ht : t < 1024) (hcap : cap < 160000) (hn : start ≤ cap)
    (hI : I 0 [] s)
    (call : ∀ j xs v u, j < cap-start → xs.length = j → TipAt v t (start+j) cap → I j xs v →
      TipInsert u t → RegsPreserved [.x1,.x10,.x11,.x12,.x13] v u → u.mem = v.mem →
      Within keygenImage u (insert (start+j)) fee
        (fun w x => TipAt w t (start+(j+1)) cap ∧ I (j+1) (xs++[x]) w)) :
    Within keygenImage s (S2795.Scheme.seqM insert (cap-start) start) ((cap-start)*(9+fee)+3)
      (fun u xs => xs.length = cap-start ∧ u.pc = 0x261c ∧ u.getReg .x13 = word cap ∧
        ∃ v, TipAt v t cap cap ∧ I (cap-start) xs v ∧
          RegsPreserved [.x10,.x13] v u ∧ u.mem = v.mem) := by
  let inv (j : ℕ) (xs : List α) (u : MachineState) := TipAt u t (start+j) cap ∧ I j xs u
  have go (k j : ℕ) (v : MachineState) (xs : List α) (hb : j+k = cap-start)
      (hx : xs.length = j) (hInv : inv j xs v) :
      Within keygenImage v (S2795.Scheme.seqM insert k (start+j)) (k*(9+fee))
        (fun u ys => (xs++ys).length = cap-start ∧ inv (cap-start) (xs++ys) u) := by
    induction k generalizing j v xs with
    | zero =>
      rw [S2795.Scheme.seqM,Nat.zero_mul]
      refine Within.ret [] ?_
      have hj : j = cap-start := by omega
      rw [List.append_nil,← hj]
      exact ⟨hx,hInv⟩
    | succ k ih =>
      rw [S2795.Scheme.seqM,Nat.succ_mul,Nat.add_comm (k*(9+fee)) (9+fee)]
      have hlt : start+j < cap := by omega
      obtain ⟨m,hm,hpc,_,hg,hmem⟩ := tip_test hInv.1 ht (by omega) hcap
      obtain ⟨u,hu,huI,hug,hum⟩ := tip_call (hpc.trans (if_pos hlt))
        ((hg .x9 (by decide)).trans hInv.1.tree)
      have hvg : RegsPreserved [.x1,.x10,.x11,.x12,.x13] v u :=
        hg.trans hug (by intro r g;cases r <;> first | decide | simp at g) (fun _ g => g)
      have hrun := call j xs v u (by omega) hx hInv.1 hInv.2 huI hvg (hum.trans hmem)
      refine (Within.prefix_steps (hm.trans hu) hrun (e:=9) le_rfl le_rfl).bind ?_
      intro w x hw
      have hnext := ih (j+1) w (xs++[x]) (by omega) (by simp [hx]) hw
      rw [show start+(j+1) = start+j+1 by omega] at hnext
      have hmap := hnext.map (List.cons x)
        (Q:=fun z zs => (xs++zs).length = cap-start ∧ inv (cap-start) (xs++zs) z)
        (by intro z ys hz;simpa only [List.append_assoc,List.singleton_append] using hz)
      rwa [map_eq_bind_pure_comp] at hmap
  have hrun := go (cap-start) 0 s [] (by omega) rfl (by simpa [inv] using And.intro h hI)
  simp only [Nat.add_zero,List.nil_append] at hrun
  refine hrun.suffix_steps ?_
  rintro v xs ⟨hlen,hv,hvI⟩
  have hv' : TipAt v t cap cap := by simpa only [Nat.add_sub_of_le hn] using hv
  obtain ⟨u,hu,hpc,hc,hg,hm⟩ := tip_test hv' ht hcap hcap
  exact ⟨u,3,3,hu,le_rfl,le_rfl,hlen,hpc.trans (if_neg (Nat.lt_irrefl cap)),hc,
    v,hv',hvI,hg,hm⟩

/-- With zero installed entries, the list phase takes the empty branch. -/
theorem tip_empty_steps {s : MachineState} (hp : s.pc = 0x261c)
    (hn : s.getReg .x13 = 0#64) :
    ∃ u, Steps keygenImage s 3 3 u ∧ u.pc = 0x2860 ∧ u.getReg .x10 = 0 ∧
      RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  let v := bTipEmptyRun.res.toState s
  have hv := symRun_sound bTipEmptyRun bTipEmpty_at s hp (by trivial)
  have hpc : v.pc = 0x26e4 := by
    change (if s.getReg .x13 == 0#64 then 0x26e4#64 else 0x2620#64) = _
    rw [hn];rfl
  have hr : RegsPreserved [] s v := SymState.regsPreserved (st:=bTipEmptyRun.res.st) rfl _ _
  refine ⟨_,hv.trans (symRun_sound bTipNoListRun bTipNoList_at v hpc (by trivial)),rfl,rfl,
    hr.trans (SymState.regsPreserved (clob:=[.x10]) (st:=bTipNoListRun.res.st) rfl _ _)
      (by intro r h;cases h) (fun _ g => g),rfl⟩

def firstBase : ℕ := 7921064
def cleanBase : ℕ := 8265064
theorem firstRoom : room32 firstBase 86000 := by unfold room32;decide
theorem cleanRoom : room32 cleanBase 86000 := by unfold room32;decide

private theorem add_word (a b : ℕ) : word a + word b = word (a+b) := bv_ofNat_add _ _

private theorem ptr_word (b j : ℕ) : (word j <<< 2) + word b = ptr32 b j := by
  change (word j <<< 2) + word b = word (b+4*j)
  rw [add_comm,← add_word]
  congr 1
  rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,word,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  change (j % 2^64 * 4) % 2^64 = (4*j)%2^64
  simp only [Nat.mul_comm 4 j]
  calc
    (j % 2^64 * 4) % 2^64 = (j % 2^64 * (4%2^64)) % 2^64 := by rfl
    _ = (j*4)%2^64 := (Nat.mul_mod _ _ _).symm

private theorem ptr_succ (b j : ℕ) : ptr32 b j + 4#64 = ptr32 b (j+1) := by
  change word (b+4*j) + word 4 = word (b+4*(j+1))
  rw [add_word,Nat.mul_succ,Nat.add_assoc]

private theorem low_id {i : ℕ} (hi : i < 160000) : (word i <<< 32) >>> 32 = word i := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
  omega

structure ListRegs (s : MachineState) (t mid count endId i : ℕ) : Prop where
  row : s.getReg .x19 = rowAddr t 0
  m : s.getReg .x18 = word mid
  id : s.getReg .x10 = word i
  it : s.getReg .x16 = word i
  pos : s.getReg .x11 = word count
  out : s.getReg .x12 = ptr32 firstBase (mid+count)
  stop : s.getReg .x13 = word endId
  flag : s.getReg .x14 = word 5841064
  clean : s.getReg .x15 = word cleanBase

/-- Lists begin at the current first-list length and at the row's ID base. -/
theorem tip_list_start {s : MachineState} {t m n f k : ℕ}
    (hp : s.pc = 0x261c) (ht : t < 1024) (hrow : s.getReg .x19 = rowAddr t 0)
    (hm : s.getReg .x18 = word m) (hn : s.getReg .x13 = word n) (hnpos : 0 < n)
    (hlimit : n < 160000)
    (hf : s.getMem (rowAddr t 10) = word f) (hk : s.getMem (rowAddr t 5) = word k) :
    ∃ u, Steps keygenImage s 15 15 u ∧ u.pc = 0x266c ∧
      ListRegs u t m f (k+n) k ∧
      RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16] s u ∧ u.mem = s.mem := by
  let v := bTipEmptyRun.res.toState s
  have hv := symRun_sound bTipEmptyRun bTipEmpty_at s hp (by trivial)
  have hnz : s.getReg .x13 ≠ 0#64 := by
    rw [hn,ne_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero]
    omega
  have hpc : v.pc = 0x2620 := by
    change (if s.getReg .x13 == 0#64 then 0x26e4#64 else 0x2620#64) = _
    have he : (s.getReg .x13 == 0#64) = false := Bool.eq_false_iff.mpr (fun g => hnz (beq_iff_eq.mp g))
    rw [he];rfl
  let u := bTipListRun.res.toState v
  have h5 : v.getReg .x19 + 40#64 = rowAddr t 5 := by rw [show v.getReg .x19 = _ from hrow];exact row_offset t 5
  have h10 : v.getReg .x19 + 80#64 = rowAddr t 10 := by rw [show v.getReg .x19 = _ from hrow];exact row_offset t 10
  have ho : bTipListRun.res.obligs v := by
    simp only [Result.obligs,bTipListRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5,h10]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  have hbase : v.getMem (v.getReg .x19 + 40#64) = word k := by rw [h5];exact hk
  have hfirst : v.getMem (v.getReg .x19 + 80#64) = word f := by rw [h10];exact hf
  refine ⟨u,hv.trans (symRun_sound bTipListRun bTipList_at v hpc ho),rfl,
    ⟨hrow,hm,hbase,hbase,hfirst,?_,?_,rfl,rfl⟩,?_,rfl⟩
  · change ((v.getMem (v.getReg .x19 + 80#64) + v.getReg .x18) <<< 2) + word firstBase = _
    rw [hfirst,show v.getReg .x18 = word m from hm,add_comm (word f) (word m),add_word,ptr_word]
  · change v.getReg .x13 + v.getMem (v.getReg .x19 + 40#64) = _
    rw [show v.getReg .x13 = word n from hn,hbase,add_comm (word n) (word k),add_word]
  · exact (SymState.regsPreserved (clob:=[]) (st:=bTipEmptyRun.res.st) rfl _ _).trans
      (SymState.regsPreserved (st:=bTipListRun.res.st) rfl _ _) (by intro r h;cases h) (fun _ g => g)

theorem ListRegs.move {s u : MachineState} {t m k stop i : ℕ}
    (h : ListRegs s t m k stop i) (hg : RegsPreserved [.x5,.x17] s u) :
    ListRegs u t m k stop i :=
  ⟨(hg _ (by decide)).trans h.row,(hg _ (by decide)).trans h.m,
    (hg _ (by decide)).trans h.id,(hg _ (by decide)).trans h.it,
    (hg _ (by decide)).trans h.pos,(hg _ (by decide)).trans h.out,
    (hg _ (by decide)).trans h.stop,(hg _ (by decide)).trans h.flag,
    (hg _ (by decide)).trans h.clean⟩

theorem tip_list_next {s : MachineState} {t m k stop i : ℕ}
    (hp : s.pc = 0x2658) (h : ListRegs s t m k stop i)
    (hi : i < 160000) (hs : stop ≤ 160000) :
    ∃ u, Steps keygenImage s 5 5 u ∧ u.pc = (if i+1 = stop then 0x26d8 else 0x266c) ∧
      ListRegs u t m (k+1) stop (i+1) ∧
      RegsPreserved [.x10,.x11,.x12,.x16] s u ∧ u.mem = s.mem := by
  let u := bTipNextRun.res.toState s
  have hiw : word i + 1#64 = word (i+1) := add_word _ _
  have hkw : word k + 1#64 = word (k+1) := add_word _ _
  have hqw : ptr32 firstBase (m+k) + 4#64 = ptr32 firstBase (m+(k+1)) := by
    rw [ptr_succ,Nat.add_assoc]
  refine ⟨u,symRun_sound bTipNextRun bTipNext_at s hp (by trivial),?_,
    ⟨h.row,h.m,?_,?_,?_,?_,h.stop,h.flag,h.clean⟩,
    SymState.regsPreserved (st:=bTipNextRun.res.st) rfl _ _,rfl⟩
  · change (if (s.getReg .x16 + 1#64) == s.getReg .x13 then 0x26d8#64 else 0x266c#64) = _
    rw [h.it,hiw,h.stop]
    simp only [beq_iff_eq]
    have he : word (i+1) = word stop ↔ i+1 = stop := by
      rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    simp only [he]
    rfl
  · change s.getReg .x10 + 1#64 = _
    rw [h.id,hiw]
  · change s.getReg .x16 + 1#64 = _
    rw [h.it,hiw]
  · change s.getReg .x11 + 1#64 = _
    rw [h.pos,hkw]
  · change s.getReg .x12 + 4#64 = _
    rw [h.out,hqw]

def cleanCount (s : MachineState) (t : ℕ) := (s.getMem (rowAddr t 11)).toNat
def keepId (s : MachineState) (i : ℕ) := s.getByte (Seen.flag i) = 0#8

instance (s : MachineState) (i : ℕ) : Decidable (keepId s i) := by
  unfold keepId
  infer_instance

def writeFirst (s : MachineState) (m k i : ℕ) :=
  s.setWord32 (ptr32 firstBase (m+k)) (BitVec.ofNat 32 i)

def writeClean (s : MachineState) (t m c i : ℕ) :=
  (s.setMem (rowAddr t 11) (word (c+1))).setWord32 (ptr32 cleanBase (m+c)) (BitVec.ofNat 32 i)

def listItem (s : MachineState) (t m k i : ℕ) : MachineState :=
  let w := writeFirst s m k i
  if keepId s i then writeClean w t m (cleanCount s t) i else w

private theorem first_count {s : MachineState} {t m k i : ℕ}
    (ht : t < 1024) (hk : m+k < 86000) :
    (writeFirst s m k i).getMem (rowAddr t 11) = s.getMem (rowAddr t 11) := by
  unfold writeFirst MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide),alignToDword_toNat,ptr32_nat firstRoom hk.le]
  unfold firstBase
  omega

private theorem load_flag {s : MachineState} {i : ℕ} (hp : s.pc = 0x266c)
    (hi : i < 160000) (hx : s.getReg .x16 = word i) (hb : s.getReg .x14 = word 5841064) :
    ∃ u, Steps keygenImage s 4 4 u ∧ u.pc = 0x267c ∧
      u.getReg .x17 = (s.getByte (Seen.flag i)).zeroExtend 64 ∧
      RegsPreserved [.x17] s u ∧ u.mem = s.mem := by
  let v := bTipFlagAddrRun.res.toState s
  have hv := symRun_sound bTipFlagAddrRun bTipFlagAddr_at s hp (by trivial)
  have haddr : v.getReg .x17 + signExtend12 0 = Seen.flag i := by
    change (s.getReg .x14 + ((s.getReg .x16 <<< 32) >>> 32)) + 0#64 = _
    rw [hx,hb,low_id hi,show 0#64 = (0 : Word) by rfl,add_zero]
    rfl
  have hf : fetch keygenImage v = some (.base (.LBU .x17 .x17 0)) :=
    CodeAt.fetch_at bTipFlagLoad_at 0 0x0008c883#32 rfl v rfl
  have hstep := Steps.of_lbu hf (by rw [haddr];exact Seen.valid_flag hi)
  rw [haddr] at hstep
  refine ⟨_,hv.trans hstep,rfl,rfl,?_,rfl⟩
  intro r h
  cases r <;> first | rfl | simp at h

private theorem write_first_steps {s : MachineState} {m k i : ℕ}
    (hp : s.pc = 0x267c) (hptr : s.getReg .x12 = ptr32 firstBase (m+k))
    (ha : s.getReg .x10 = word i) (hk : m+k < 86000) :
    Steps keygenImage s 1 1 ((writeFirst s m k i).setPC 0x2680) := by
  have hf : fetch keygenImage s = some (.base (.SW .x12 .x10 0)) :=
    CodeAt.fetch_at bTipFirstWrite_at 0 0x00a62023#32 rfl s hp
  have haddr : s.getReg .x12 + signExtend12 0 = ptr32 firstBase (m+k) := by
    change s.getReg .x12 + (0 : Word) = _
    rw [add_zero,hptr]
  have hs := sw_step hf haddr ha (ptr32_valid firstRoom hk)
  rwa [trunc_word,hp] at hs

private theorem zero_extend_test (b : BitVec 8) : b.zeroExtend 64 = 0#64 ↔ b = 0#8 := by
  rw [BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_zero,
    BitVec.toNat_eq,BitVec.toNat_zero]
  have h := b.isLt
  omega

private theorem dup_test {s : MachineState} {b : BitVec 8}
    (hp : s.pc = 0x2680) (hb : s.getReg .x17 = b.zeroExtend 64) :
    ∃ u, Steps keygenImage s 1 1 u ∧ u.pc = (if b = 0#8 then 0x2684 else 0x2658) ∧
      RegsPreserved [] s u ∧ u.mem = s.mem := by
  let u := bTipSkipRun.res.toState s
  refine ⟨u,symRun_sound bTipSkipRun bTipSkip_at s hp (by trivial),?_,
    SymState.regsPreserved (st:=bTipSkipRun.res.st) rfl _ _,rfl⟩
  change (if s.getReg .x17 != 0#64 then 0x2658#64 else 0x2684#64) = _
  rw [hb]
  by_cases hz : b = 0#8
  · rw [if_pos hz,(zero_extend_test b).mpr hz];rfl
  · have he : (b.zeroExtend 64 != 0#64) = true := bne_iff_ne.mpr (fun g => hz ((zero_extend_test b).mp g))
    rw [if_neg hz,he];rfl

private theorem write_clean_steps {s : MachineState} {t m c i : ℕ} (hp : s.pc = 0x2684)
    (ht : t < 1024) (hrow : s.getReg .x19 = rowAddr t 0)
    (hm : s.getReg .x18 = word m) (ha : s.getReg .x10 = word i)
    (hcBase : s.getReg .x15 = word cleanBase) (hn : s.getMem (rowAddr t 11) = word c)
    (hc : m+c < 86000) :
    ∃ u, Steps keygenImage s 8 8 u ∧ u.pc = 0x2658 ∧
      RegsPreserved [.x5,.x17] s u ∧ u.mem = (writeClean s t m c i).mem := by
  let v := bTipCleanAddrRun.res.toState s
  have hoff : s.getReg .x19 + 88#64 = rowAddr t 11 := by rw [hrow];exact row_offset t 11
  have ho : bTipCleanAddrRun.res.obligs s := by
    simp only [Result.obligs,bTipCleanAddrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hoff]
    exact row_valid ht (by decide)
  have hv := symRun_sound bTipCleanAddrRun bTipCleanAddr_at s hp ho
  have haddr : v.getReg .x17 + signExtend12 0 = ptr32 cleanBase (m+c) := by
    change (s.getReg .x15 + ((s.getMem (s.getReg .x19 + 88#64) + s.getReg .x18) <<< 2)) + 0#64 = _
    rw [hcBase,hoff,hn,hm,add_comm (word c) (word m),add_word,
      show 0#64 = (0 : Word) by rfl,add_zero,add_comm,ptr_word]
  have hvG : RegsPreserved [.x5,.x17] s v :=
    SymState.regsPreserved (st:=bTipCleanAddrRun.res.st) rfl _ _
  have hf : fetch keygenImage v = some (.base (.SW .x17 .x10 0)) :=
    CodeAt.fetch_at bTipWriteClean_at 0 0x00a8a023#32 rfl v rfl
  have hmem : v.mem = (s.setMem (rowAddr t 11) (word (c+1))).mem := by
    funext q
    change v.getMem q = (s.setMem (rowAddr t 11) (word (c+1))).getMem q
    simp only [v,Result.toState,SymState.toState_getMem,bTipCleanAddrRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,hoff,hn]
    have ha1 : word c + 1#64 = word (c+1) := add_word _ _
    rw [ha1]
    by_cases hq : q = rowAddr t 11
    · rw [hq,if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg hq,MachineState.getMem_setMem_ne hq]
  let w := ((v.setWord32 (ptr32 cleanBase (m+c)) (BitVec.ofNat 32 i)).setPC 0x26a0)
  have hw : Steps keygenImage v 1 1 w := by
    have hstep := sw_step hf haddr ((hvG _ (by decide)).trans ha) (ptr32_valid cleanRoom hc)
    rw [trunc_word] at hstep
    exact hstep
  let u := bTipJumpRun.res.toState w
  have hu := symRun_sound bTipJumpRun bTipJump_at w rfl (by trivial)
  refine ⟨u,hv.trans (hw.trans hu),rfl,?_,?_⟩
  · exact hvG.trans (SymState.regsPreserved (clob:=[]) (st:=bTipJumpRun.res.st) rfl _ _)
      (fun _ g => g) (by intro r g;cases g)
  · change (v.setWord32 (ptr32 cleanBase (m+c)) (BitVec.ofNat 32 i)).mem = _
    simp only [MachineState.setWord32,MachineState.setMem,MachineState.getMem,writeClean,hmem]

/-- Each installed ID enters the first list. A clear duplicate flag additionally
appends the ID to the clean list and increments the clean count. -/
theorem tip_list_item {s : MachineState} {t m k stop i : ℕ}
    (hp : s.pc = 0x266c) (h : ListRegs s t m k stop i) (ht : t < 1024) (hi : i < 160000)
    (hf : m+k < 86000) (hc : m+cleanCount s t < 86000) :
    ∃ u n, Steps keygenImage s n n u ∧ n = (if keepId s i then 14 else 6) ∧
      u.pc = 0x2658 ∧ RegsPreserved [.x5,.x17] s u ∧ u.mem = (listItem s t m k i).mem := by
  obtain ⟨v,hv,hvp,hflag,hvg,hvm⟩ := load_flag hp hi h.it h.flag
  let w := (writeFirst v m k i).setPC 0x2680
  have hw : Steps keygenImage v 1 1 w :=
    write_first_steps hvp ((hvg _ (by decide)).trans h.out) ((hvg _ (by decide)).trans h.id) hf
  obtain ⟨a,ha,hap,hag,ham⟩ := dup_test (s:=w) rfl hflag
  have hgs : RegsPreserved [.x5,.x17] s a :=
    hvg.trans hag (by intro r g;cases r <;> first | decide | simp at g) (by intro r g;cases g)
  have hawm : a.mem = (writeFirst s m k i).mem := by
    rw [ham]
    simp only [w,writeFirst,MachineState.setPC,MachineState.setWord32,MachineState.setMem,
      MachineState.getMem,hvm]
  by_cases hkeep : keepId s i
  · have hclear : s.getByte (Seen.flag i) = 0#8 := hkeep
    rw [if_pos hclear] at hap
    have hread : a.getMem (rowAddr t 11) = word (cleanCount s t) := by
      rw [show a.getMem (rowAddr t 11) = (writeFirst s m k i).getMem (rowAddr t 11) by
        simp only [MachineState.getMem,hawm],first_count ht hf]
      rw [cleanCount,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨u,hu,hup,hug,hum⟩ := write_clean_steps hap ht ((hgs _ (by decide)).trans h.row)
      ((hgs _ (by decide)).trans h.m) ((hgs _ (by decide)).trans h.id)
      ((hgs _ (by decide)).trans h.clean) hread hc
    refine ⟨u,14,hv.trans (hw.trans (ha.trans hu)),(if_pos hkeep).symm,hup,
      hgs.trans hug (fun _ g => g) (fun _ g => g),?_⟩
    rw [hum,listItem,if_pos hkeep]
    simp only [writeClean,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hawm]
  · have hdup : s.getByte (Seen.flag i) ≠ 0#8 := hkeep
    rw [if_neg hdup] at hap
    refine ⟨a,6,hv.trans (hw.trans ha),(if_neg hkeep).symm,hap,hgs,?_⟩
    rw [listItem,if_neg hkeep]
    exact hawm

/-- After the final list iteration the first count is stored in the row and the
status is cleared before the common epilogue. -/
theorem tip_list_finish {s : MachineState} {t k : ℕ} (hp : s.pc = 0x26d8)
    (ht : t < 1024) (hrow : s.getReg .x19 = rowAddr t 0) (hk : s.getReg .x11 = word k) :
    ∃ u, Steps keygenImage s 3 3 u ∧ u.pc = 0x2860 ∧ u.getReg .x10 = 0 ∧
      RegsPreserved [.x10] s u ∧ u.mem = (s.setMem (rowAddr t 10) (word k)).mem := by
  let u := bTipCloseRun.res.toState s
  have hoff : s.getReg .x19 + 80#64 = rowAddr t 10 := by rw [hrow];exact row_offset t 10
  have ho : bTipCloseRun.res.obligs s := by
    simp only [Result.obligs,bTipCloseRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hoff]
    exact row_valid ht (by decide)
  refine ⟨u,symRun_sound bTipCloseRun bTipClose_at s hp ho,rfl,rfl,
    SymState.regsPreserved (st:=bTipCloseRun.res.st) rfl _ _,?_⟩
  funext q
  change u.getMem q = (s.setMem (rowAddr t 10) (word k)).getMem q
  simp only [u,Result.toState,SymState.toState_getMem,bTipCloseRun.res,memEval,Addr.eval,E.eval,hoff,hk]
  by_cases hq : q = rowAddr t 10
  · rw [hq,if_pos rfl,MachineState.getMem_setMem_eq]
  · rw [if_neg hq,MachineState.getMem_setMem_ne hq]

private theorem listItem_count {s : MachineState} {t m k i : ℕ}
    (ht : t < 1024) (hf : m+k < 86000) (hc : m+cleanCount s t < 86000) :
    cleanCount (listItem s t m k i) t =
      if keepId s i then cleanCount s t+1 else cleanCount s t := by
  by_cases h : keepId s i
  · rw [listItem,if_pos h,if_pos h]
    have hne : rowAddr t 11 ≠ alignToDword (ptr32 cleanBase (m+cleanCount s t)) := by
      rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide),alignToDword_toNat,ptr32_nat cleanRoom hc.le]
      unfold cleanBase
      omega
    rw [cleanCount,writeClean,MachineState.setWord32,MachineState.getMem_setMem_ne hne,
      MachineState.getMem_setMem_eq,word,BitVec.toNat_ofNat]
    omega
  · rw [listItem,if_neg h,if_neg h,cleanCount,first_count ht hf]
    rfl

private theorem listItem_mem {s u : MachineState} {t m k i : ℕ} (hm : s.mem = u.mem) :
    (listItem s t m k i).mem = (listItem u t m k i).mem := by
  have hc : cleanCount s t = cleanCount u t := by
    simp only [cleanCount,MachineState.getMem,hm]
  have hk : keepId s i ↔ keepId u i := by
    simp only [keepId,MachineState.getByte,MachineState.getMem,hm]
  by_cases he : keepId s i
  · rw [listItem,listItem,if_pos he,if_pos (hk.mp he),hc]
    simp only [writeFirst,writeClean,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hm]
  · rw [listItem,listItem,if_neg he,if_neg (fun g => he (hk.mpr g))]
    simp only [writeFirst,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hm]

/-- Materialize consecutive tip IDs into both arrays, in their encounter order. -/
def listItems (t m : ℕ) : ℕ → ℕ → ℕ → MachineState → MachineState
  | 0, _, _, s => s
  | n+1, k, i, s => listItems t m n (k+1) (i+1) (listItem s t m k i)

private theorem listItems_mem {s u : MachineState} {t m k i n : ℕ} (hm : s.mem = u.mem) :
    (listItems t m n k i s).mem = (listItems t m n k i u).mem := by
  induction n generalizing s u k i with
  | zero => exact hm
  | succ n ih => exact ih (listItem_mem hm)

/-- The materialization loop takes at most nineteen ordinary cycles per ID. -/
theorem tip_list_loop {s : MachineState} {t m k i n : ℕ}
    (hp : s.pc = (if n = 0 then 0x26d8 else 0x266c))
    (h : ListRegs s t m k (i+n) i) (ht : t < 1024)
    (hi : i+n ≤ 160000) (hf : m+k+n ≤ 86000) (hc : m+cleanCount s t+n ≤ 86000) :
    ∃ u l, Steps keygenImage s l l u ∧ l ≤ 19*n ∧ u.pc = 0x26d8 ∧
      ListRegs u t m (k+n) (i+n) (i+n) ∧
      RegsPreserved [.x5,.x10,.x11,.x12,.x16,.x17] s u ∧
      u.mem = (listItems t m n k i s).mem := by
  induction n generalizing s k i with
  | zero =>
    exact ⟨s,0,Steps.refl _,by simp,hp,by simpa using h,RegsPreserved.refl _ _,rfl⟩
  | succ n ih =>
    obtain ⟨v,j,hv,hjb,hvp,hvg,hvm⟩ := tip_list_item
      (hp.trans (if_neg (Nat.succ_ne_zero _))) h ht (by omega) (by omega) (by omega)
    obtain ⟨w,hw,hwp,hwr,hwg,hwm⟩ := tip_list_next hvp (h.move hvg) (by omega) hi
    have hpc : w.pc = (if n = 0 then 0x26d8 else 0x266c) := by
      rw [hwp]
      simp only [show i+1 = i+(n+1) ↔ n = 0 by omega]
    have hstop : i+(n+1) = (i+1)+n := by omega
    have hwr' : ListRegs w t m (k+1) ((i+1)+n) (i+1) := hstop ▸ hwr
    have hm : w.mem = (listItem s t m k i).mem := hwm.trans hvm
    have hcc : cleanCount w t ≤ cleanCount s t+1 := by
      have he : cleanCount w t = cleanCount (listItem s t m k i) t := by
        simp only [cleanCount,MachineState.getMem,hm]
      rw [he,listItem_count ht (by omega) (by omega)]
      split <;> omega
    obtain ⟨u,l,hu,hl,hup,hur,hug,hum⟩ :=
      ih hpc hwr' (by omega) (by omega) (by omega)
    have hj : j ≤ 14 := by rw [hjb];split <;> omega
    refine ⟨u,j+(5+l),hv.trans (hw.trans hu),by omega,hup,?_,?_,?_⟩
    · simpa only [hstop,show k+(n+1) = (k+1)+n by omega] using hur
    · apply (hvg.trans hwg (c:=[.x5,.x10,.x11,.x12,.x16,.x17]) ?_ ?_).trans hug
      all_goals intro r e
      all_goals cases r <;> first | decide | simp at e
    · exact hum.trans (listItems_mem hm)

end Batch
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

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
namespace Batch
open Init (word rowAddr row_valid row_offset row_nat address_math)
open Search.Insert

/-- A row is extended at consecutive IDs from idx to stop. Existing chains
avoid the unallocated interval. Reserve sixteen steps per future local link,
uniformly over the bucket selected by the oracle. -/
def Spare (s : MachineState) (lo idx stop fee : ℕ) :=
  ∀ z, z < 65536 → ∃ is,
    s.getWord32 (ptr32 984216 z) = BitVec.ofNat 32 (headId is) ∧
    Links s 6641064 is ∧
    (∀ i ∈ is, i < idx ∨ stop ≤ i) ∧
    Seen.totalFee ⟨lo,stop,0,0⟩ is + 16*(stop-idx) ≤ fee

theorem Spare.move {s u : MachineState} {lo idx stop fee l r : ℕ}
    (h : Spare s lo idx stop fee) (m : Stable s u l r)
    (h1 : 1246360 ≤ l) (h2 : r ≤ 6641064 ∨ 7281064 ≤ l) :
    Spare u lo idx stop fee := by
  intro z hz
  obtain ⟨is,head,links,rest⟩ := h z hz
  exact ⟨is,(m.read32 Seen.roomHead hz (by omega)).trans head,
    m.links Seen.roomNext (by omega) links,rest⟩

theorem Spare.buckets {s : MachineState} {t lo idx stop fee : ℕ}
    (h : Spare s lo idx stop fee) (le : idx ≤ stop) :
    Buckets s t lo idx fee := by
  intro x y
  obtain ⟨is,hh,hl,hs,hb⟩ := h _ (Seen.hash_lt x t)
  refine ⟨is,hh,hl,?_⟩
  have he : Seen.totalFee ⟨lo,idx,x,y⟩ is = Seen.totalFee ⟨lo,stop,0,0⟩ is := by
    unfold Seen.totalFee
    congr 1
    apply List.map_congr_left
    intro i hi
    have hv := hs i hi
    have hc : i < idx ↔ i < stop := by omega
    simp only [Seen.fee,hc]
  omega

theorem word_away {s : MachineState} {b n i j : ℕ} (hr : room32 b n)
    (hi : i < n) (hj : j < n) (hn : j ≠ i) (w : BitVec 32) :
    (s.setWord32 (ptr32 b i) w).getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) := by
  have hb := hr.1
  apply store32_other
  · rw [ptr32_nat hr hi.le];omega
  · rw [ptr32_nat hr hj.le];omega
  · rw [ne_eq,BitVec.toNat_eq,ptr32_nat hr hj.le,ptr32_nat hr hi.le];omega

theorem link_away {s : MachineState} {is : List ℕ} {idx : ℕ}
    (h : Links s 6641064 is) (hi : idx < 160000) (ho : idx ∉ is) (w : BitVec 32) :
    Links (s.setWord32 (ptr32 6641064 idx) w) 6641064 is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at ho
    rw [Links] at h ⊢
    exact ⟨h.1,h.2.1,(word_away Seen.roomNext hi h.2.1 (Ne.symm ho.1) w).trans h.2.2.1,
      ih h.2.2.2 ho.2⟩

theorem write32_range {s : MachineState} {b n i : ℕ}
    (hr : room32 b n) (hi : i < n) (w : BitVec 32) :
    Stable s (s.setWord32 (ptr32 b i) w) b (b+4*n) := by
  intro q hq
  apply MachineState.getMem_setMem_ne
  have hb := hr.1
  rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat hr hi.le]
  omega

theorem Spare.prepend {s : MachineState} {lo idx stop fee z : ℕ} {ids : List ℕ}
    (h : Spare s lo idx stop fee) (hl : lo ≤ idx) (hn : 0 < idx)
    (hi : idx < 160000) (he : idx < stop) (hz : z < 65536)
    (hd : s.getWord32 (ptr32 984216 z) = BitVec.ofNat 32 (headId ids)) :
    Spare (Search.prepend s 6641064 984216 idx z (headId ids)) lo (idx+1) stop fee := by
  let v := s.setWord32 (ptr32 6641064 idx) (BitVec.ofNat 32 (headId ids))
  have hm : Stable s v 6641064 7281064 := write32_range Seen.roomNext hi _
  have hw : Stable v (Search.prepend s 6641064 984216 idx z (headId ids)) 984216 1246360 :=
    write32_range Seen.roomHead hz _
  intro x hx
  obtain ⟨is,head,links,free,charge⟩ := h x hx
  have freshId : idx ∉ is := by intro hv;have := free idx hv;omega
  have hv : Links v 6641064 is := link_away links hi freshId _
  have hrest : ∀ i ∈ is, i < idx+1 ∨ stop ≤ i := by
    intro i hi'
    have := free i hi'
    omega
  by_cases eq : x = z
  · subst x
    have hnew : Links v 6641064 (idx :: is) := by
      rw [Links]
      exact ⟨hn,hi,(store32_same _ _ _).trans (hd.symm.trans head),hv⟩
    refine ⟨idx::is,store32_same _ _ _,hw.links Seen.roomNext (by decide) hnew,?_,?_⟩
    · intro i hi'
      rcases List.mem_cons.mp hi' with rfl|hi'
      · omega
      · exact hrest i hi'
    · rw [Seen.totalFee,List.map_cons,List.sum_cons,Seen.fee,if_neg (not_lt.mpr hl),if_pos he]
      unfold Seen.totalFee at charge
      omega
  · refine ⟨is,?_,hw.links Seen.roomNext (by decide) hv,hrest,by omega⟩
    rw [Search.prepend,word_away Seen.roomHead hz hx eq]
    exact (hm.read32 Seen.roomHead hx (by decide)).trans head

def flaggedState (s : MachineState) (a : Seen.Params) (is : List ℕ) :=
  let v := checkedState s a
  Seen.marked v a.hi (is.find? (Seen.twin v a))

theorem flags_range (s : MachineState) {a : Seen.Params} (hi : a.hi < 160000)
    (is : List ℕ) : Stable s (flaggedState s a is) 1361064 6001064 := by
  let v := Seen.save s a (s.getReg .x15) (s.getReg .x14)
  have hv : Stable s v (1361064+24*a.hi) (1361064+24*(a.hi+1)) :=
    Seen.save_stable (a:=a) hi rfl
  have hc : Stable v (checkedState s a) 5841064 6001064 := Seen.clear_stable hi rfl
  have ha : Stable s (checkedState s a) 1361064 6001064 :=
    fun q hq => (hc q (by omega)).trans (hv q (by omega))
  change Stable s (Seen.marked (checkedState s a) a.hi
    (is.find? (Seen.twin (checkedState s a) a))) _ _
  cases he : is.find? (Seen.twin (checkedState s a) a) with
  | none => exact ha
  | some j =>
    have hj := List.find?_some he
    have hn : j < a.hi := (of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1).2
    exact fun q hq =>
      (Seen.mark_stable _ hi (hn.trans hi) q (by omega)).trans (ha q hq)

structure Installed (s u : MachineState) (t lo idx stop fee : ℕ) : Prop where
  size : u.getMem (rowAddr t 7) = s.getMem (rowAddr t 7) + 1#64
  rows : ∀ j, j < 14 → j ≠ 7 → u.getMem (rowAddr t j) = s.getMem (rowAddr t j)
  spare : Spare u lo (idx+1) stop fee

theorem installed {s u : MachineState} {a : Seen.Params} {t stop fee : ℕ} {is : List ℕ}
    (h : Spare s a.lo a.hi stop fee)
    (hl : a.lo ≤ a.hi) (hn : 0 < a.hi) (hi : a.hi < 160000) (he : a.hi < stop)
    (ht : t < 1024)
    (hd : s.getWord32 (ptr32 984216 (Seen.hash a.x t)) = BitVec.ofNat 32 (headId is))
    (hm : u.mem = (Seen.install s a t is).mem) :
    Installed s u t a.lo a.hi stop fee := by
  let v := flaggedState s a is
  let z := Seen.hash a.x t
  let w := Search.prepend v 6641064 984216 a.hi z (headId is)
  have hz := Seen.hash_lt a.x t
  have hf : Stable s v 1361064 6001064 := flags_range _ hi _
  have hq : Spare w a.lo (a.hi+1) stop fee :=
    (h.move hf (by decide) (by decide)).prepend hl hn hi he hz
      ((hf.read32 Seen.roomHead hz (by decide)).trans hd)
  have hh : u.mem = (w.setMem (rowAddr t 7) (v.getMem (rowAddr t 7)+1#64)).mem := hm
  have hu : Stable w u 1246360 1361064 := by
    intro q hq
    exact (congrFun hh q).trans (MachineState.getMem_setMem_ne (by
      rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 7 < 14)];omega))
  have hr (j : ℕ) (hj : j < 14) :
      v.getMem (rowAddr t j) = s.getMem (rowAddr t j) :=
    hf _ (Or.inl (by rw [row_nat ht hj];omega))
  refine ⟨?_,?_,hq.move hu (by decide) (by decide)⟩
  · exact (congrFun hh _).trans (MachineState.getMem_setMem_eq.trans
      (congrArg (· + 1#64) (hr 7 (by decide))))
  · intro j hj hne
    have hn' : rowAddr t j ≠ rowAddr t 7 := by
      rw [ne_eq,BitVec.toNat_eq,row_nat ht hj,row_nat ht (by decide : 7 < 14)]
      omega
    have h1 := write32_range (s:=v) Seen.roomNext hi (BitVec.ofNat 32 (headId is))
    have h2 : Stable (v.setWord32 (ptr32 6641064 a.hi) (BitVec.ofNat 32 (headId is))) w
        984216 1246360 := write32_range Seen.roomHead hz _
    refine (congrFun hh _).trans ((MachineState.getMem_setMem_ne hn').trans ?_)
    exact (h2 _ (by rw [row_nat ht hj];omega)).trans
      ((h1 _ (by rw [row_nat ht hj];omega)).trans (hr j hj))

theorem tip_installed {s w : MachineState} {p : Word} {a : Init.Args} {lo n stop fee : ℕ}
    {x : Node} (h : TipResult s p a lo n w x)
    (hs : Spare s lo (lo+n) stop fee) (hp : 7281064 ≤ p.toNat)
    (hn : 0 < lo) (hi : lo+n < 160000) (he : lo+n < stop) (ht : a.t < 1024) :
    Installed s w a.t lo (lo+n) stop fee ∧ Stable s w 722072 (p.toNat+160) := by
  obtain ⟨v,hv,_,_,u,hu,hw⟩ := h
  have mm : Stable s u (p.toNat+8) (p.toNat+160) :=
    fun q hq => (hu.mem q (by omega)).trans (hv q (by omega))
  have hs' := hs.move mm (by omega) (by omega)
  have hr (j : ℕ) (hj : j < 14) :
      u.getMem (rowAddr a.t j) = s.getMem (rowAddr a.t j) :=
    mm _ (Or.inl (by rw [row_nat ht hj];omega))
  refine ⟨?_,fun q hq => (hw.stable q (by omega)).trans (mm q (by omega))⟩
  obtain ⟨z,is,hlo,hhi,_,hd,_,hm⟩ := hw.effect
  have hc : Spare u z.lo z.hi stop fee := by rw [hlo,hhi];exact hs'
  have he' := installed hc (by omega) (by omega) (by omega) (by omega) ht hd hm
  rw [hlo,hhi] at he'
  exact ⟨he'.size.trans (congrArg (· + 1#64) (hr 7 (by decide))),
    fun j hj hn => (he'.rows j hj hn).trans (hr j hj),he'.spare⟩

structure TipInput (s : MachineState) (p : Word) (a : Init.Args) (xs : List Leaf)
    (lo n fee : ℕ) : Prop where
  pc : s.pc = 0x2308
  sp : s.getReg .x2 = cell (cell p 20) 16
  tree : s.getReg .x10 = word a.t
  link : Link (s.getReg .x1)
  insertRoom : room p 20
  batchRoom : room (cell p 20) 16
  lower : 8609064 ≤ p.toNat
  upper : p.toNat + 288 ≤ 16776888
  ok : a.ok = true
  pos : Horizontal a
  tip : Init.tip a = true
  nonzero : 0 < lo
  limit : lo+12 ≤ 160000
  count : n ≤ 12
  cap : s.getMem (rowAddr a.t 0) = word 12
  kind : s.getMem (rowAddr a.t 4) = 1
  base : s.getMem (rowAddr a.t 5) = word lo
  size : s.getMem (rowAddr a.t 7) = word n
  height : s.getMem (rowAddr a.t 2) = word a.k
  index : s.getMem (rowAddr a.t 3) = word a.i
  level : s.getByte 82048 = 1
  leaves : LeavesAt s xs
  deep : s.getMem 16776888 = 312
  first : s.getMem (rowAddr a.t 10) = 0
  clean : s.getMem (rowAddr a.t 11) = 0
  spare : Spare s lo (lo+n) (lo+12) fee

/-- Chronological trace of native installations. This exposes the physical
updates for the caller's list invariant, including duplicate flags. -/
inductive Installs (entry : MachineState) (p : Word) (a : Init.Args) (lo n : ℕ) :
    ℕ → List Node → MachineState → Prop
  | start {u} : Stable entry u ((cell p 20).toNat+24) ((cell p 20).toNat+128) →
      Installs entry p a lo n 0 [] u
  | next {j vs v u w x} : Installs entry p a lo n j vs v → u.mem = v.mem →
      TipInsert u a.t → TipResult u p a lo (n+j) w x →
      Installs entry p a lo n (j+1) (vs++[x]) w

structure Loop (s : MachineState) (p : Word) (a : Init.Args) (lo n fee j : ℕ)
    (vs : List Node) (v : MachineState) : Prop where
  trace : Installs s p a lo n j vs v
  sp : v.getReg .x2 = cell p 20
  mid : v.getReg .x18 = word (lo/2)
  saved : Saved s v (cell p 20)
  rest : Stable s v 722072 (p.toNat+288)
  rows : ∀ k, k < 14 → k ≠ 7 → v.getMem (rowAddr a.t k) = s.getMem (rowAddr a.t k)
  spare : Spare v lo (lo+(n+j)) (lo+12) fee

theorem begin_tip {s : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {lo n fee : ℕ} (h : TipInput s p a xs lo n fee) :
    ∃ v, Steps keygenImage s 26 26 v ∧ TipAt v a.t n 12 ∧ Loop s p a lo n fee 0 [] v := by
  have hl := h.lower
  have he := cell_nat h.insertRoom le_rfl
  have ht := Init.Args.tree h.ok
  obtain ⟨hs,hp,hsp,_,hg,hsv,hm⟩ := push_steps h.pc h.sp h.batchRoom
  obtain ⟨v,hv,hv'⟩ := setup_steps hp ((hg _ (by decide)).trans h.tree) ht
  have mv := stable_move hm hv'.mem
  have hr (k : ℕ) (hk : k < 14) :
      (pushed s).getMem (rowAddr a.t k) = s.getMem (rowAddr a.t k) :=
    hm _ (Or.inl (by rw [row_nat ht hk];omega))
  have hr' (k : ℕ) (hk : k < 14) :
      v.getMem (rowAddr a.t k) = s.getMem (rowAddr a.t k) :=
    (congrFun hv'.mem _).trans (hr k hk)
  refine ⟨v,hs.trans hv,⟨?_,hv'.tree,hv'.row,(hr' 7 (by decide)).trans h.size,
    (hr' 0 (by decide)).trans h.cap⟩,Installs.start mv,
    (hv'.regs _ (by decide)).trans hsp,?_,?_,?_,fun k hk _ => hr' k hk,
    h.spare.move mv (by omega) (by omega)⟩
  · rw [hv'.pc,hr 4 (by decide),h.kind,if_neg (by decide : (1:Word) ≠ 0#64)]
  · have := h.limit
    rw [hv'.midpoint,Batch.mid,hr 5 (by decide),h.base,BitVec.toNat_eq,word,
      BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,word,
      BitVec.toNat_ofNat]
    omega
  · exact hsv.move h.batchRoom (fun q _ => congrFun hv'.mem q)
  · exact fun q hq => mv q (by omega)

theorem batch_call {s v u : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {vs : List Node} {lo n fee j : ℕ}
    (h : TipInput s p a xs lo n fee) (hj : j < 12-n)
    (hv : TipAt v a.t (n+j) 12) (hi : Loop s p a lo n fee j vs v)
    (call : TipInsert u a.t) (hg : RegsPreserved [.x1,.x10,.x11,.x12,.x13] v u)
    (hm : u.mem = v.mem) :
    Within keygenImage u (tipOracle xs a (n+j)) (fee+285) (fun w x =>
      TipAt w a.t (n+(j+1)) 12 ∧ Loop s p a lo n fee (j+1) (vs++[x]) w) := by
  have ht := Init.Args.tree h.ok
  have hl := h.lower
  have hu := h.upper
  have hh := h.limit
  have he := cell_nat h.insertRoom le_rfl
  have hsp := (hg .x2 (by decide)).trans hi.sp
  have rows (k : ℕ) (hk : k < 14) (hne : k ≠ 7) :
      u.getMem (rowAddr a.t k) = s.getMem (rowAddr a.t k) :=
    (congrFun hm _).trans (hi.rows k hk hne)
  have rest := stable_move hi.rest hm
  have spare : Spare u lo (lo+(n+j)) (lo+12) fee :=
    hi.spare.move (l:=7281064) (r:=7281064) (fun q _ => congrFun hm q)
      (by decide) (by decide)
  have row : RowInfo u a.t lo (n+j) true :=
    ⟨call.tree,(rows 4 (by decide) (by decide)).trans h.kind,
      (rows 5 (by decide) (by decide)).trans h.base,(congrFun hm _).trans hv.seen,ht,by omega⟩
  have hc : Insert.Call u p a.t lo (n+j) true :=
    ⟨row,call.pc,hsp,h.insertRoom,by omega,Or.inr (Or.inl call.link)⟩
  have src : Source u p a lo (n+j) fee true :=
    ⟨hc,by omega,by omega,h.ok,(rows 2 (by decide) (by decide)).trans h.height,
      (rows 3 (by decide) (by decide)).trans h.index,
      by rw [MachineState.getByte,rest _ (Or.inl (by decide))];exact h.level,
      spare.buckets (by omega)⟩
  have leaves : LeavesAt u xs := by
    refine ⟨h.leaves.len,?_⟩
    intro i hi
    rw [leafWords,rest _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      rest _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact h.leaves.data i hi
  refine (tip_insert src h.pos h.tip leaves ((rest 16776888 (Or.inr hu)).trans h.deep)).weaken le_rfl ?_
  intro w x hw
  obtain ⟨eff,st⟩ := tip_installed hw spare (by omega) h.nonzero (by omega) (by omega) ht
  have ret : Insert.Returned u w p (lo+(n+j)) := by
    obtain ⟨_,_,_,_,hc⟩ := hw
    exact hc.result
  have regs (r : Reg) (hr : r ∈ calleeRegs) : w.getReg r = v.getReg r := by
    refine (ret.keep _ hr).trans (hg r ?_)
    cases r <;> first | decide | simp [calleeRegs] at hr
  have same (k : ℕ) (hk : k < 14) (hne : k ≠ 7) :=
    (eff.rows k hk hne).trans (rows k hk hne)
  refine ⟨⟨ret.pc.trans call.link,(regs _ (by decide)).trans hv.tree,
    (regs _ (by decide)).trans hv.row,?_,(same 0 (by decide) (by decide)).trans h.cap⟩,
    hi.trace.next hm call hw,ret.sp,(regs _ (by decide)).trans hi.mid,
    hi.saved.move h.batchRoom ?_,?_,same,eff.spare⟩
  · rw [eff.size,row.size]
    exact bv_ofNat_add _ _
  · intro q hq
    exact (st q (by omega)).trans (congrFun hm _)
  · intro q hq
    exact (st q (by omega)).trans (rest q hq)

/-- Ordered batch queries start at the first unused salt. -/
theorem for_range {α : Type} (f : ℕ → OracleComp HashSpec α) (n i : ℕ) :
    S2769.forL f (List.range' i n) = S2795.Scheme.seqM f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [List.range'_succ,S2769.forL,S2795.Scheme.seqM,ih]

def tipList (vs : List Node) :=
  (vs, S2769.lone vs ((List.range 12).map fun i => S2769.VT.low (vs.getD i 0) i))

theorem tip_queries (xs : List Leaf) (a : Init.Args) (vs : List Node) :
    S2769.batchM (ctx xs) (.tip 12) a.k a.i (.tip vs) =
      (fun ys => tipList (vs++ys)) <$>
        S2795.Scheme.seqM (tipOracle xs a) (12-vs.length) vs.length := by
  rw [S2769.batchM,List.range_eq_range',List.drop_range',Nat.mul_one,Nat.zero_add,
    for_range,map_eq_bind_pure_comp]
  rfl

theorem item_rest {s : MachineState} {t m k i : ℕ} (ht : t < 1024) (hk : m+k < 86000)
    (hc : m+cleanCount s t < 86000) : Stable s (listItem s t m k i) 1246360 8609064 := by
  have hf : Stable s (writeFirst s m k i) 7921064 8265064 := by
    intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat firstRoom hk.le]
    unfold firstBase
    omega
  intro q hq
  unfold listItem
  split
  · rw [writeClean,MachineState.setWord32,MachineState.getMem_setMem_ne _,
      MachineState.getMem_setMem_ne _]
    · exact hf q (by omega)
    · rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 11 < 14)]
      omega
    · rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat cleanRoom hc.le]
      unfold cleanBase
      omega
  · exact hf q (by omega)

theorem list_rest {s : MachineState} {t m k i n : ℕ} (ht : t < 1024)
    (hk : m+k+n ≤ 86000) (hc : m+cleanCount s t+n ≤ 86000) :
    Stable s (listItems t m n k i s) 1246360 8609064 := by
  induction n generalizing s k i with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [listItems]
    refine (item_rest ht (by omega) (by omega)).trans (ih (by omega) ?_)
    rw [listItem_count ht (by omega) (by omega)]
    split <;> omega

def tipState (s : MachineState) (t lo : ℕ) :=
  (listItems t (lo/2) 12 0 lo s).setMem (rowAddr t 10) (word 12)

theorem tipState_rest {s : MachineState} {t lo : ℕ} (ht : t < 1024)
    (hl : lo+12 ≤ 160000) (hc : cleanCount s t = 0) :
    Stable s (tipState s t lo) 1246360 8609064 := by
  intro q hq
  rw [tipState,MachineState.getMem_setMem_ne _]
  · exact list_rest ht (by omega) (by omega) q hq
  · rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 10 < 14)]
    omega

structure Filled (s : MachineState) (p : Word) (a : Init.Args) (n lo fee : ℕ)
    (v : MachineState) (ys : List Node) : Prop where
  length : ys.length = 12-n
  pc : v.pc = 0x261c
  endId : v.getReg .x13 = word 12
  ready : ∃ u, TipAt u a.t 12 12 ∧ Loop s p a lo n fee (12-n) ys u ∧
    RegsPreserved [.x10,.x13] u v ∧ v.mem = u.mem

theorem fill_row {s : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {lo n fee : ℕ} (h : TipInput s p a xs lo n fee) :
    Within keygenImage s (S2795.Scheme.seqM (tipOracle xs a) (12-n) n)
      (26+((12-n)*(9+(fee+285))+3)) (Filled s p a n lo fee) := by
  obtain ⟨v,hv,ht,hi⟩ := begin_tip h
  have he := fill_tip (insert:=tipOracle xs a) (I:=Loop s p a lo n fee) (fee:=fee+285)
    ht (Init.Args.tree h.ok) (by decide) h.count hi
    (fun _ _ _ _ hj _ ha hb hc hd he => batch_call h hj ha hb hc hd he)
  refine Within.prefix_steps hv (he.weaken le_rfl ?_) le_rfl le_rfl
  rintro u ys ⟨hl,hp,hc,hr⟩
  exact ⟨hl,hp,hc,hr⟩

def TipDone (s : MachineState) (p : Word) (a : Init.Args) (lo n fee : ℕ)
    (u : MachineState) (ys : List Node) : Prop :=
  Returned s u ∧ u.getReg .x10 = 0 ∧
  ∃ v, Filled s p a n lo fee v ys ∧ u.mem = (tipState v a.t lo).mem

theorem finish_row {s v : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf}
    {lo n fee : ℕ} {ys : List Node} (h : TipInput s p a xs lo n fee)
    (hf : Filled s p a n lo fee v ys) :
    ∃ u k, Steps keygenImage v k k u ∧ k ≤ 261 ∧ TipDone s p a lo n fee u ys := by
  have ht := Init.Args.tree h.ok
  have hl := h.lower
  have he := cell_nat h.insertRoom le_rfl
  have hi := h.limit
  obtain ⟨w,hw,hw',hg,hm⟩ := hf.ready
  have row := (hg .x19 (by decide)).trans hw.row
  have hmid := (hg .x18 (by decide)).trans hw'.mid
  have read (k : ℕ) (hk : k < 14) (hn : k ≠ 7) : v.getMem (rowAddr a.t k) = s.getMem (rowAddr a.t k) :=
    (congrFun hm _).trans (hw'.rows k hk hn)
  have clean : cleanCount v a.t = 0 := by
    rw [cleanCount,read 11 (by decide) (by decide),h.clean]
    rfl
  obtain ⟨v₁,h₁,hp₁,r₁,g₁,m₁⟩ :=
    tip_list_start (f:=0) hf.pc ht row hmid hf.endId (by decide) (by decide)
      ((read 10 (by decide) (by decide)).trans h.first)
      ((read 5 (by decide) (by decide)).trans h.base)
  have clean' : cleanCount v₁ a.t = 0 := by
    rw [cleanCount,MachineState.getMem,m₁]
    exact clean
  obtain ⟨v₂,l,h₂,hb,hp₂,r₂,g₂,m₂⟩ := tip_list_loop (n:=12)
    hp₁ r₁ ht hi (by omega) (by omega)
  obtain ⟨v₃,h₃,hp₃,hz,g₃,m₃⟩ := tip_list_finish hp₂ ht r₂.row r₂.pos
  have mt : v₃.mem = (tipState v a.t lo).mem := by
    have hmem : v₂.mem = (listItems a.t (lo/2) 12 0 lo v).mem :=
      m₂.trans (listItems_mem m₁)
    rw [m₃,tipState]
    simp only [MachineState.setMem,hmem,zero_add]
  have hsp : v₃.getReg .x2 = cell p 20 :=
    (g₃ _ (by decide)).trans ((g₂ _ (by decide)).trans ((g₁ _ (by decide)).trans
      ((hg _ (by decide)).trans hw'.sp)))
  have sv : Saved s v₃ (cell p 20) := by
    apply hw'.saved.move h.batchRoom
    intro q hq
    exact (congrFun mt q).trans ((tipState_rest ht hi clean q (Or.inr (by omega))).trans
      (congrFun hm q))
  obtain ⟨h₄,ret,ha,m₄⟩ := pop_steps hp₃ hsp h.batchRoom sv h.link h.sp
  exact ⟨_,_,((h₁.trans h₂).trans h₃).trans h₄,by omega,ret,ha.trans hz,v,hf,m₄.trans mt⟩

/-- The full batch leaf from 0x2308 through the shared return, including
all the remaining salt trials and both list writes. -/
theorem batch_tip {s : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf}
    {vs : List Node} {lo fee : ℕ} (h : TipInput s p a xs lo vs.length fee) :
    Within keygenImage s (S2769.batchM (ctx xs) (.tip 12) a.k a.i (.tip vs))
      ((12-vs.length)*(fee+294)+290) (fun u z =>
        ∃ ys, TipDone s p a lo vs.length fee u ys ∧ z = tipList (vs++ys)) := by
  rw [tip_queries]
  have hm := (fill_row h).suffix_steps (e:=261) (Q:=TipDone s p a lo vs.length fee)
    (by
      intro v ys hv
      obtain ⟨u,k,hu,hk,hf⟩ := finish_row h hv
      exact ⟨u,k,k,hu,hk,hk,hf⟩)
  rw [show 9+(fee+285) = fee+294 by omega] at hm
  refine (hm.weaken (e:=(12-vs.length)*(fee+294)+290) (Q:=TipDone s p a lo vs.length fee)
    (by omega) (fun _ _ hz => hz)).map _ ?_
  intro u ys hu
  exact ⟨ys,hu,rfl⟩

end Batch
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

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
namespace Batch
open Init (word rowAddr row_valid row_offset row_nat address_math)
open Search.Insert

theorem single_position {vs : List Node} {i j : ℕ} (hi : i < vs.length)
    (hj : j < vs.length) (h : vs[i] = vs[j]) (hc : vs.count vs[i] = 1) : i = j := by
  induction vs generalizing i j with
  | nil => simp at hi
  | cons x vs ih =>
    rw [List.count_cons] at hc
    cases i <;> cases j
    · rfl
    · rename_i j
      simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h hc
      rw [h] at hc
      have hn := List.count_pos_iff.mpr (List.getElem_mem (l:=vs) (n:=j) (Nat.lt_of_succ_lt_succ hj))
      simp only [beq_self_eq_true,if_true] at hc
      omega
    · rename_i i
      simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h hc
      rw [← h] at hc
      simp only [beq_self_eq_true,if_true] at hc
      have hm := List.getElem_mem (l:=vs) (n:=i) (Nat.lt_of_succ_lt_succ hi)
      have hn := List.count_pos_iff.mpr hm
      omega
    · rename_i i j
      simp only [List.getElem_cons_succ] at h hc
      have hi' : i < vs.length := by simpa using hi
      have hj' : j < vs.length := by simpa using hj
      have hn := List.count_pos_iff.mpr (List.getElem_mem (l:=vs) hi')
      exact congrArg Nat.succ (ih hi' hj' h (by omega))

structure Ledger (s : MachineState) (t lo : ℕ) (vs : List Node) : Prop where
  slot : ∀ j (hj : j < vs.length), value s (lo+j) = vs[j]
  keep : ∀ j (hj : j < vs.length), keepId s (lo+j) ↔ vs.count vs[j] = 1
  cover : ∀ z, z < 65536 → ∃ is,
    s.getWord32 (ptr32 984216 z) = BitVec.ofNat 32 (headId is) ∧ Links s 6641064 is ∧
    ∀ j, lo ≤ j → j < lo+vs.length → Seen.hash (s.getMem (valPtr j)) t = z → j ∈ is

theorem Ledger.history {s : MachineState} {t lo : ℕ} {vs : List Node}
    (h : Ledger s t lo vs) : History s t lo (lo+vs.length) vs := by
  refine ⟨?_,h.cover⟩
  intro x
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨lo+i,by omega,by omega,h.slot i hi⟩
  · rintro ⟨j,hl,hj,rfl⟩
    have he := (h.slot (j-lo) (by omega)).symm
    rw [Nat.add_sub_of_le hl] at he
    exact ⟨_,_,he⟩

theorem hit_info {s : MachineState} {a : Seen.Params} {is : List ℕ} {j : ℕ}
    (h : is.find? (Seen.twin s a) = some j) :
    (a.lo ≤ j ∧ j < a.hi) ∧ value s j = registers a.x a.y 0 := by
  have ht := List.find?_some h
  simp only [Seen.twin,Seen.localId,Seen.equalAt,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact ⟨ht.1,(Pairs.word_pair_eq _ _ _ _).mpr ht.2⟩

theorem published_range {s : MachineState} {t i z : ℕ}
    (ht : t < 1024) (hi : i < 160000) (hz : z < 65536) (j : ℕ) (q : Word)
    (h1 : 1361064 ≤ q.toNat) (h2 : q.toNat < 6001064) :
    (Seen.publish s t i z j).getMem q = s.getMem q := by
  have hn : q ≠ rowAddr t 7 := by
    rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 7 < 14)];omega
  have he : q ≠ alignToDword (ptr32 984216 z) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Seen.roomHead hz.le];omega
  have hw : q ≠ alignToDword (ptr32 6641064 i) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Seen.roomNext hi.le];omega
  rw [Seen.publish,MachineState.getMem_setMem_ne hn,prepend,MachineState.setWord32,
    MachineState.getMem_setMem_ne he,MachineState.setWord32,MachineState.getMem_setMem_ne hw]

theorem previous_byte {s u : MachineState} {a : Seen.Params} {t j : ℕ} {is : List ℕ}
    (ht : t < 1024) (hi : a.hi < 160000) (hj : j < a.hi)
    (hm : u.mem = (Seen.install s a t is).mem) :
    keepId u j ↔ keepId s j ∧ is.find? (Seen.twin s a) ≠ some j := by
  have hq := Seen.hash_lt a.x t
  have hold (q : Word) (hl : 5841064 ≤ q.toNat) (hu : q.toNat < 6001064) :
      u.getMem q = (flaggedState s a is).getMem q :=
    (congrFun hm _).trans (published_range ht hi hq _ q (by omega) hu)
  let v := Seen.save s a (s.getReg .x15) (s.getReg .x14)
  have hv : Stable s v (1361064+24*a.hi) (1361064+24*(a.hi+1)) :=
    Seen.save_stable (a:=a) hi rfl
  have hc : (checkedState s a).getByte (Seen.flag j) = s.getByte (Seen.flag j) := by
    have hd : Seen.flag j ≠ Seen.flag a.hi := by
      rw [ne_eq,BitVec.toNat_eq,Seen.flag_nat (hj.trans hi),Seen.flag_nat hi];omega
    change (v.setByte (Seen.flag a.hi) 0).getByte (Seen.flag j) = _
    rw [getByte_setByte_ne _ _ _ _ hd]
    exact byte_unchanged (hj.trans hi) (fun q hl _ => hv q (by omega))
  unfold keepId
  rw [byte_unchanged (hj.trans hi) hold,flaggedState]
  rw [twin_before hi]
  cases he : is.find? (Seen.twin s a) with
  | none => simp only [Seen.marked,hc,ne_eq,not_false_eq_true,reduceCtorEq,and_true]
  | some i =>
    have hb := (hit_info he).1.2
    rw [Seen.marked,Seen.mark_byte _ hi (hb.trans hi) (hj.trans hi),hc]
    by_cases eq : j = i
    · subst j
      simp
    · simp [eq,Ne.symm eq,ne_of_lt hj]

theorem previous_count {vs : List Node} {x : Node} {i : ℕ} (hi : i < vs.length) :
    (vs++[x]).count vs[i] = 1 ↔ vs.count vs[i] = 1 ∧ vs[i] ≠ x := by
  have hn := List.count_pos_iff.mpr (List.getElem_mem hi)
  by_cases eq : vs[i] = x
  · subst x
    simp;omega
  · simp [eq,Ne.symm eq]

theorem Ledger.kept_before {s u : MachineState} {vs : List Node} {a : Seen.Params}
    {t i : ℕ} {is : List ℕ} (h : Ledger s t a.lo vs)
    (hi : i < vs.length) (ht : t < 1024) (hb : a.hi < 160000)
    (he : a.hi = a.lo+vs.length)
    (hh : s.getWord32 (ptr32 984216 (Seen.hash a.x t)) = BitVec.ofNat 32 (headId is))
    (hl : Links s 6641064 is) (hm : u.mem = (Seen.install s a t is).mem) :
    keepId u (a.lo+i) ↔ (vs++[registers a.x a.y 0]).count vs[i] = 1 := by
  rw [previous_byte ht hb (by omega) hm,h.keep i hi,previous_count hi]
  refine and_congr_right fun hc => ?_
  constructor
  · intro hn hx
    have hist : History s t a.lo a.hi vs := by rw [he];exact h.history
    have hs := (hist.found hh hl).mpr (hx ▸ List.getElem_mem hi)
    cases hp : is.find? (Seen.twin s a) with
    | none => rw [hp] at hs;contradiction
    | some j =>
      obtain ⟨⟨hlo,hhi⟩,hv⟩ := hit_info hp
      have hj : j-a.lo < vs.length := by omega
      have eq := h.slot _ hj
      rw [Nat.add_sub_of_le hlo] at eq
      have heq := single_position hi hj (hx.trans (hv.symm.trans eq)) hc
      exact hn (hp.trans (congrArg some (by omega)))
  · intro hx hp
    exact hx ((h.slot i hi).symm.trans (hit_info hp).2)

theorem install_values {s u : MachineState} {a : Seen.Params} {t : ℕ} {is : List ℕ}
    (ht : t < 1024) (hi : a.hi < 160000) (hm : u.mem = (Seen.install s a t is).mem) :
    (∀ j, j < a.hi → u.getMem (valPtr j) = s.getMem (valPtr j) ∧ value u j = value s j) ∧
    u.getMem (valPtr a.hi) = a.x ∧ value u a.hi = registers a.x a.y 0 := by
  let v := Seen.save s a (s.getReg .x15) (s.getReg .x14)
  have hv : Stable s v (1361064+24*a.hi) (1361064+24*(a.hi+1)) :=
    Seen.save_stable (a:=a) hi rfl
  have hc : Stable v (checkedState s a) 5841064 6001064 := Seen.clear_stable hi rfl
  have hf : Stable v (flaggedState s a is) 5841064 6001064 := by
    change Stable v (Seen.marked (checkedState s a) a.hi
      (is.find? (Seen.twin (checkedState s a) a))) _ _
    cases he : is.find? (Seen.twin (checkedState s a) a) with
    | none => exact hc
    | some j => exact hc.trans (Seen.mark_stable _ hi ((hit_info he).1.2.trans hi))
  have hr (q : Word) (hl : 1361064 ≤ q.toNat) (hu : q.toNat < 5841064) :
      u.getMem q = v.getMem q :=
    (congrFun hm _).trans ((published_range ht hi (Seen.hash_lt a.x t) _ q hl
      (by omega)).trans (hf q (Or.inl hu)))
  have h1 (j : ℕ) (hj : j < 160000) := hr (valPtr j) (by rw [value_nat hj];omega)
    (by rw [value_nat hj];omega)
  have h2 (j : ℕ) (hj : j < 160000) := hr (valPtr j+8#64) (by rw [second_nat hj];omega)
    (by rw [second_nat hj];omega)
  constructor
  · intro j hj
    have hb := hj.trans hi
    have he := (h1 j hb).trans (hv _ (Or.inl (by rw [value_nat hb];omega)))
    refine ⟨he,?_⟩
    rw [value,he,h2 j hb,hv _ (Or.inl (by rw [second_nat hb];omega))]
    rfl
  · have hs : Seen.equalAt v a a.hi = true := Seen.save_value hi _ _ _
    have hq := of_decide_eq_true hs
    refine ⟨(h1 _ hi).trans hq.1,?_⟩
    rw [value,h1 _ hi,h2 _ hi,hq.1,hq.2]

theorem publish_chain {s u : MachineState} {a : Seen.Params} {t z : ℕ}
    {is ids : List ℕ} (ht : t < 1024) (hn : 0 < a.hi) (hi : a.hi < 160000)
    (hz : z < 65536) (fresh : a.hi ∉ is)
    (head : s.getWord32 (ptr32 984216 z) = BitVec.ofNat 32 (headId is))
    (links : Links s 6641064 is)
    (hd : s.getWord32 (ptr32 984216 (Seen.hash a.x t)) = BitVec.ofNat 32 (headId ids))
    (hm : u.mem = (Seen.install s a t ids).mem) :
    ∃ js, u.getWord32 (ptr32 984216 z) = BitVec.ofNat 32 (headId js) ∧
      Links u 6641064 js ∧ (∀ j ∈ is, j ∈ js) ∧ (Seen.hash a.x t = z → a.hi ∈ js) := by
  let v := flaggedState s a ids
  let k := Seen.hash a.x t
  let w := v.setWord32 (ptr32 6641064 a.hi) (BitVec.ofNat 32 (headId ids))
  let e := Search.prepend v 6641064 984216 a.hi k (headId ids)
  have hk : k < 65536 := Seen.hash_lt _ _
  have hf : Stable s v 1361064 6001064 := flags_range _ hi _
  have h1 : Stable v w 6641064 7281064 := write32_range Seen.roomNext hi _
  have h2 : Stable w e 984216 1246360 := write32_range Seen.roomHead hk _
  have h3 : Stable e u 1246360 1361064 := by
    intro q hq
    exact (congrFun hm _).trans (MachineState.getMem_setMem_ne (by
      rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 7 < 14)];omega))
  have hchain : Links w 6641064 is :=
    link_away (hf.links Seen.roomNext (by decide) links) hi fresh _
  have carry (js : List ℕ) (h : Links w 6641064 js) :=
    h3.links Seen.roomNext (by decide) (h2.links Seen.roomNext (by decide) h)
  rw [h3.read32 Seen.roomHead hz (by decide)]
  by_cases eq : z = k
  · subst z
    have hnew : Links w 6641064 (a.hi::is) := by
      rw [Links]
      exact ⟨hn,hi,(store32_same _ _ _).trans (hd.symm.trans head),hchain⟩
    exact ⟨a.hi::is,store32_same _ _ _,carry _ hnew,fun _ hj => List.mem_cons_of_mem _ hj,
      fun _ => List.mem_cons_self⟩
  · refine ⟨is,?_,carry _ hchain,fun _ hj => hj,fun he => False.elim (eq he.symm)⟩
    rw [show e = w.setWord32 (ptr32 984216 k) (BitVec.ofNat 32 a.hi) from rfl,
      word_away Seen.roomHead hk hz eq,h1.read32 Seen.roomHead hz (by decide),
      hf.read32 Seen.roomHead hz (by decide),head]

theorem Ledger.insert {s u : MachineState} {vs : List Node} {a : Seen.Params}
    {t stop fee : ℕ} {is : List ℕ} (h : Ledger s t a.lo vs)
    (hs : Spare s a.lo a.hi stop fee) (ht : t < 1024) (hn : 0 < a.hi)
    (hb : a.hi < 160000) (hu : a.hi < stop) (he : a.hi = a.lo+vs.length)
    (hh : s.getWord32 (ptr32 984216 (Seen.hash a.x t)) = BitVec.ofNat 32 (headId is))
    (hl : Links s 6641064 is) (hm : u.mem = (Seen.install s a t is).mem) :
    Ledger u t a.lo (vs++[registers a.x a.y 0]) := by
  obtain ⟨old,new,nx⟩ := install_values ht hb hm
  constructor
  · intro j hj
    by_cases ij : j < vs.length
    · rw [List.getElem_append_left ij,(old _ (by omega)).2,h.slot j ij]
    · simp only [List.length_append,List.length_cons,List.length_nil] at hj
      have eq : j = vs.length := by omega
      subst j
      rw [← he,List.getElem_append_right (by omega)]
      simpa using nx
  · intro j hj
    by_cases ij : j < vs.length
    · rw [List.getElem_append_left ij]
      exact h.kept_before ij ht hb he hh hl hm
    · simp only [List.length_append,List.length_cons,List.length_nil] at hj
      have eq : j = vs.length := by omega
      subst j
      have hist : History s t a.lo a.hi vs := by rw [he];exact h.history
      have hz : u.getByte (Seen.flag a.hi) =
          (Seen.install s a t is).getByte (Seen.flag a.hi) := by
        simp only [MachineState.getByte,MachineState.getMem,hm]
      rw [← he,List.getElem_append_right (by omega),keepId,hz,install_byte ht hb]
      simp [hist.found hh hl,List.count_eq_zero]
  · intro z hz
    obtain ⟨ids,hd,links,cov⟩ := h.cover z hz
    obtain ⟨is',hd',links',fresh,_⟩ := hs z hz
    have eq := chains_unique links links' (hd.symm.trans hd')
    subst is'
    have nf : a.hi ∉ ids := by intro hi;have := fresh _ hi;omega
    obtain ⟨js,hj,hj',incl,ins⟩ := publish_chain ht hn hb hz nf hd links hh hm
    refine ⟨js,hj,hj',?_⟩
    intro i hi hi' hx
    simp only [List.length_append,List.length_cons,List.length_nil] at hi'
    by_cases ie : i = a.hi
    · subst i
      rw [new] at hx
      exact ins hx
    · rw [(old i (by omega)).1] at hx
      exact incl _ (cov _ hi (by omega) hx)

theorem Ledger.move {s u : MachineState} {t lo l r : ℕ} {vs : List Node}
    (h : Ledger s t lo vs) (hi : lo+vs.length < 160000)
    (hm : Stable s u l r) (hl : 7281064 ≤ l) : Ledger u t lo vs := by
  refine ⟨?_,?_,(h.history.keep hi hm (by omega) (by omega) (by omega)).cover⟩
  · intro i he
    have hn : lo+i < 160000 := by omega
    rw [value,hm _ (Or.inl (by rw [value_nat hn];omega)),
      hm _ (Or.inl (by rw [second_nat hn];omega))]
    exact h.slot i he
  · intro i he
    rw [keepId,byte_unchanged (i:=lo+i) (s:=s) (by omega) (fun q _ hq => hm q (by omega))]
    exact h.keep i he

theorem Ledger.next_tip {s w : MachineState} {t : Init.Args} {p : Word}
    {lo n stop fee : ℕ} {vs : List Node} {x : Node}
    (h : Ledger s t.t lo vs) (hlen : vs.length = n)
    (hs : Spare s lo (lo+n) stop fee) (hp : 7281064 ≤ p.toNat)
    (hn : 0 < lo) (hi : lo+n < 160000) (he : lo+n < stop) (ht : t.t < 1024)
    (hw : TipResult s p t lo n w x) :
    Ledger w t.t lo (vs++[x]) := by
  obtain ⟨v,hv,_,_,u,hu,hw⟩ := hw
  have mm : Stable s u (p.toNat+8) (p.toNat+160) :=
    fun q hq => (hu.mem q (by omega)).trans (hv q (by omega))
  have hs' := hs.move mm (by omega) (by omega)
  have h' := h.move (by omega) mm (by omega)
  obtain ⟨z,is,hlo,hhi,hx,hd,hlinks,hm⟩ := hw.effect
  rw [← hlo] at h' ⊢
  rw [← hx]
  have hc : Spare u z.lo z.hi stop fee := by rw [hlo,hhi];exact hs'
  exact h'.insert hc ht (by omega) (by omega) (by omega) (by omega) hd hlinks hm

theorem ledger_trace {s u : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {lo n j fee : ℕ} {vs ys : List Node}
    (h : TipInput s p a xs lo n fee) (hfull : lo+12 < 160000)
    (hv : Ledger s a.t lo vs) (he : vs.length = n)
    (tr : Installs s p a lo n j ys u) (hj : n+j ≤ 12) :
    ys.length = j ∧ Spare u lo (lo+(n+j)) (lo+12) fee ∧ Ledger u a.t lo (vs++ys) := by
  have hp := h.lower
  have ht := Init.Args.tree h.ok
  have ha := cell_nat h.insertRoom le_rfl
  induction tr with
  | start hm =>
    rw [List.append_nil]
    exact ⟨rfl,h.spare.move hm (by omega) (by omega),hv.move (by omega) hm (by omega)⟩
  | @next j zs v u w x _ mem _ call ih =>
    obtain ⟨hlen,sp,old⟩ := ih (by omega)
    have move : Stable v u 7281064 7281064 := fun q _ => congrFun mem _
    have m := old.move (by simp only [List.length_append,he,hlen];omega) move le_rfl
    have sp' := sp.move move (by decide) (by omega)
    have inst := (tip_installed call sp' (by omega) h.nonzero (by omega) (by omega) ht).1
    rw [← List.append_assoc]
    exact ⟨by simp [hlen],inst.spare,
      m.next_tip (by simp [he,hlen]) sp' (by omega) h.nonzero (by omega) (by omega) ht call⟩

/-- Representation of a segment of the two 32-bit output arrays. -/
def Segment (s : MachineState) (b m : ℕ) (ids : List ℕ) :=
  ∀ j (hj : j < ids.length),
    s.getWord32 (ptr32 b (m+j)) = BitVec.ofNat 32 ids[j]

theorem Segment.extend {s : MachineState} {b m i : ℕ} {ids : List ℕ}
    (h : Segment s b m ids) (hr : room32 b 86000) (hc : m+ids.length < 86000) :
    Segment (s.setWord32 (ptr32 b (m+ids.length)) (BitVec.ofNat 32 i)) b m (ids++[i]) := by
  intro j hj
  by_cases eq : j < ids.length
  · rw [List.getElem_append_left eq,word_away hr hc (by omega) (by omega)]
    exact h j eq
  · simp only [List.length_append,List.length_cons,List.length_nil] at hj
    have : j = ids.length := by omega
    subst j
    rw [store32_same,List.getElem_append_right (by omega)]
    simp

theorem Segment.stable {s u : MachineState} {b m l r : ℕ} {ids : List ℕ}
    (h : Segment s b m ids) (hr : room32 b 86000) (hc : m+ids.length ≤ 86000)
    (hm : Stable s u l r) (hd : b+4*86000 ≤ l ∨ r ≤ b) :
    Segment u b m ids := by
  intro j hj
  rw [hm.read32 hr (by omega) hd]
  exact h j hj

structure Arrays (s : MachineState) (t m : ℕ) (xs ys : List ℕ) : Prop where
  count : s.getMem (rowAddr t 11) = word ys.length
  first : Segment s firstBase m xs
  clean : Segment s cleanBase m ys

def usable (s : MachineState) (i : ℕ) := decide (keepId s i)

theorem row_store {s : MachineState} {t k : ℕ} (ht : t < 1024) (hk : k < 14)
    (w : Word) : Stable s (s.setMem (rowAddr t k) w) 1246360 1361064 := by
  intro q hq
  apply MachineState.getMem_setMem_ne
  rw [ne_eq,BitVec.toNat_eq,row_nat ht hk]
  omega

theorem Arrays.item {s : MachineState} {t m i : ℕ} {xs ys : List ℕ}
    (h : Arrays s t m xs ys) (ht : t < 1024)
    (hx : m+xs.length < 86000) (hy : m+ys.length < 86000) :
    Arrays (listItem s t m xs.length i) t m (xs++[i])
      (ys++(if usable s i then [i] else [])) := by
  have he : cleanCount s t = ys.length := by
    rw [cleanCount,h.count,word,BitVec.toNat_ofNat];omega
  let v := writeFirst s m xs.length i
  have hv : Stable s v 7921064 8265064 := write32_range firstRoom hx _
  have first : Segment v firstBase m (xs++[i]) := h.first.extend firstRoom hx
  have clean := h.clean.stable cleanRoom hy.le hv (by decide)
  by_cases keep : keepId s i
  · rw [listItem,if_pos keep,he,if_pos (show usable s i = true from decide_eq_true keep)]
    let w := v.setMem (rowAddr t 11) (word (ys.length+1))
    have hw : Stable v w 1246360 1361064 := row_store ht (by decide) _
    have hu : Stable w (writeClean v t m ys.length i) 8265064 8609064 :=
      write32_range cleanRoom hy _
    refine ⟨?_,(first.stable firstRoom (by simp;omega) hw (by decide)).stable firstRoom
      (by simp;omega) hu (by decide),(clean.stable cleanRoom hy.le hw (by decide)).extend cleanRoom hy⟩
    exact (hu _ (by rw [row_nat ht (by decide : 11 < 14)];omega)).trans
      (MachineState.getMem_setMem_eq.trans (by simp))
  · rw [listItem,if_neg keep,if_neg (show ¬ usable s i = true from
      fun e => keep (of_decide_eq_true e)),List.append_nil]
    refine ⟨?_,first,clean⟩
    exact (hv _ (by rw [row_nat ht (by decide : 11 < 14)];omega)).trans h.count

theorem item_preserves {s : MachineState} {t m k i : ℕ} (ht : t < 1024) (hk : m+k < 86000)
    (hc : m+cleanCount s t < 86000) (q : Word) (hl : 1361064 ≤ q.toNat)
    (hr : q.toNat < 7921064) :
    (listItem s t m k i).getMem q = s.getMem q := by
  let v := writeFirst s m k i
  have hv : Stable s v 7921064 8265064 := write32_range firstRoom hk _
  have hw := row_store (s:=v) (k:=11) ht (by decide) (word (cleanCount s t+1))
  have hu := write32_range (s:=v.setMem (rowAddr t 11) (word (cleanCount s t+1)))
    cleanRoom hc (BitVec.ofNat 32 i)
  unfold listItem
  split
  · exact (hu _ (Or.inl (by unfold cleanBase;omega))).trans
      ((hw _ (Or.inr hl)).trans (hv _ (Or.inl hr)))
  · exact hv _ (Or.inl hr)

theorem Arrays.build {s : MachineState} {t m i n : ℕ} {xs ys : List ℕ}
    (h : Arrays s t m xs ys) (ht : t < 1024) (hi : i+n ≤ 160000)
    (hx : m+xs.length+n ≤ 86000) (hy : m+ys.length+n ≤ 86000) :
    let w := listItems t m n xs.length i s
    Arrays w t m (xs++List.range' i n) (ys++(List.range' i n).filter (usable s)) ∧
    ∀ q : Word, 1361064 ≤ q.toNat → q.toNat < 7921064 → w.getMem q = s.getMem q := by
  induction n generalizing s i xs ys with
  | zero =>
    simp only [listItems,List.range'_zero,List.filter_nil,List.append_nil]
    exact ⟨h,fun _ _ _ => trivial⟩
  | succ n ih =>
    let w := listItem s t m xs.length i
    let zs := ys++(if usable s i then [i] else [])
    have he : cleanCount s t = ys.length := by
      rw [cleanCount,h.count,word,BitVec.toNat_ofNat];omega
    have hp (q : Word) (hl : 1361064 ≤ q.toNat) (hr : q.toNat < 7921064) :
        w.getMem q = s.getMem q := item_preserves ht (by omega) (by omega) q hl hr
    have hz : zs.length ≤ ys.length+1 := by
      unfold zs
      split <;> simp
    have hw : Arrays w t m (xs++[i]) zs := h.item ht (by omega) (by omega)
    obtain ⟨res,hold⟩ := ih (i:=i+1) hw (by omega) (by simp;omega) (by omega)
    have filt : (List.range' (i+1) n).filter (usable w) =
        (List.range' (i+1) n).filter (usable s) := by
      apply List.filter_congr
      intro j hj
      have hb : j < 160000 := by
        have := List.mem_range'.mp hj
        omega
      simp only [usable,keepId,byte_unchanged hb (s:=s) (u:=w)
        (fun q hl hr => hp q (by omega) (by omega))]
    rw [filt] at res
    simp only [List.length_append,List.length_singleton] at res hold
    dsimp only
    rw [listItems,List.range'_succ]
    refine ⟨?_,fun q hl hr => (hold q hl hr).trans (hp q hl hr)⟩
    by_cases keep : usable s i = true
    · simpa only [zs,if_pos keep,List.append_assoc,List.singleton_append,
        List.filter_cons] using res
    · simpa only [zs,if_neg keep,List.append_nil,List.append_assoc,List.singleton_append,
        List.filter_cons] using res

def Ids (lo : ℕ) := List.range' lo 12

theorem tip_segments {s : MachineState} {t lo : ℕ} (ht : t < 1024) (hi : lo+12 ≤ 160000)
    (hc : s.getMem (rowAddr t 11) = 0) :
    let u := tipState s t lo
    let live := (Ids lo).filter (usable s)
    u.getMem (rowAddr t 10) = word 12 ∧ Arrays u t (lo/2) (Ids lo) live ∧
      ∀ q : Word, 1361064 ≤ q.toNat → q.toNat < 7921064 → u.getMem q = s.getMem q := by
  have hx : Arrays s t (lo/2) [] [] := ⟨hc,by simp [Segment],by simp [Segment]⟩
  obtain ⟨out,rest⟩ := hx.build ht hi (by simp;omega) (by simp;omega)
  simp only [List.nil_append,List.length_nil] at out rest
  let v := listItems t (lo/2) 12 0 lo s
  have hw : Stable v (tipState s t lo) 1246360 1361064 :=
    row_store ht (by decide) _
  have len : (Ids lo).length = 12 := by simp [Ids]
  have ln := List.length_filter_le (usable s) (Ids lo)
  refine ⟨MachineState.getMem_setMem_eq,⟨?_,out.first.stable firstRoom (by simp;omega)
    hw (by decide),out.clean.stable cleanRoom ?_ hw (by decide)⟩,?_⟩
  · rw [tipState,MachineState.getMem_setMem_ne _]
    · exact out.count
    · rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 11 < 14),
        row_nat ht (by decide : 10 < 14)];omega
  · unfold Ids at *
    omega
  · intro q hl hr
    exact (hw q (Or.inr hl)).trans (rest q hl hr)

def readTip (u : MachineState) (lo i : ℕ) :=
  S2769.VT.low (value u i) (i-lo)

theorem ledger_reads {s u : MachineState} {t lo : ℕ} {vs : List Node}
    (h : Ledger s t lo vs) (hl : vs.length = 12)
    (hv : ∀ i, i ∈ Ids lo → value u i = value s i) :
    ((Ids lo).map (value u), ((Ids lo).filter (usable s)).map (readTip u lo)) = tipList vs := by
  have hh (i : ℕ) (hi : i ∈ List.range 12) : value u (lo+i) = vs.getD i 0 := by
    have hb := List.mem_range.mp hi
    have he : i < vs.length := by omega
    have hm : lo+i ∈ Ids lo := by
      rw [Ids,List.range'_eq_map_range]
      exact List.mem_map_of_mem hi
    rw [hv _ hm,h.slot i he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he]
    rfl
  have heq : (Ids lo).map (value u) = vs := by
    apply List.ext_getElem
    · simp [Ids,hl]
    · intro j hj hj'
      simp only [Ids,List.getElem_map,List.getElem_range',Nat.one_mul]
      rw [hh _ (List.mem_range.mpr (by omega)),List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj']
      rfl
  rw [heq,tipList,Ids,List.range'_eq_map_range,List.filter_map,List.map_map,
    S2769.lone,List.filter_map]
  apply congrArg (fun zs => (vs,zs))
  have filt : (List.range 12).filter (usable s ∘ (lo+·)) =
      (List.range 12).filter ((fun x : S2769.VT => vs.count x.val == 1) ∘
        (fun i => S2769.VT.low (vs.getD i 0) i)) := by
    apply List.filter_congr
    intro i hi
    have hb : i < vs.length := by have := List.mem_range.mp hi;omega
    simp only [Function.comp_apply,usable,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hb,Option.getD_some,S2769.VT.val]
    exact Bool.eq_iff_iff.mpr (by simp [h.keep i hb])
  rw [filt]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply,readTip,hh _ (List.mem_filter.mp hi).1,Nat.add_sub_cancel_left]

/-- Exact output arrays at return. Every clean identifier refers to the
corresponding value and salt, in encounter order. -/
def TipLists (s u : MachineState) (t lo : ℕ) (z : List Node × List S2769.VT) :=
  Returned s u ∧ u.getReg .x10 = 0 ∧ u.getMem (rowAddr t 10) = word 12 ∧
  ∃ live : List ℕ, Arrays u t (lo/2) (Ids lo) live ∧
    (∀ i ∈ live, i ∈ Ids lo) ∧
    ((Ids lo).map (value u),live.map (readTip u lo)) = z

theorem tip_exact {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf}
    {vs ys : List Node} {lo fee : ℕ}
    (h : TipInput s p a xs lo vs.length fee) (hl : lo+12 < 160000)
    (hv : Ledger s a.t lo vs) (hu : TipDone s p a lo vs.length fee u ys) :
    TipLists s u a.t lo (tipList (vs++ys)) := by
  obtain ⟨ret,hz,v,fill,mem⟩ := hu
  obtain ⟨w,_,loop,_,hmem⟩ := fill.ready
  have ht := Init.Args.tree h.ok
  have hn := h.count
  have hlen : (vs++ys).length = 12 := by rw [List.length_append,fill.length];omega
  have hw := (ledger_trace h hl hv rfl loop.trace (by omega)).2.2
  have same : Stable w v 7281064 7281064 := fun q _ => congrFun hmem q
  have hd := hw.move (by omega) same le_rfl
  have hc : v.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  obtain ⟨first,arrays,out⟩ := tip_segments ht h.limit hc
  have hm : Stable (tipState v a.t lo) u 0 0 := fun q _ => congrFun mem q
  have h1 : (Ids lo).length = 12 := by simp [Ids]
  have h2 := List.length_filter_le (usable v) (Ids lo)
  refine ⟨ret,hz,(congrFun mem _).trans first,(Ids lo).filter (usable v),
    ⟨(congrFun mem _).trans arrays.count,
      arrays.first.stable firstRoom (by omega) hm (by decide),
      arrays.clean.stable cleanRoom (by omega) hm (by decide)⟩,
    fun _ hi => (List.mem_filter.mp hi).1, ledger_reads hd hlen ?_⟩
  intro i hi
  have hb : i < 160000 := by
    unfold Ids at hi
    have := List.mem_range'.mp hi
    omega
  have read (q : Word) (h1 : 1361064 ≤ q.toNat) (h2 : q.toNat < 7921064) :
      u.getMem q = v.getMem q := (congrFun mem q).trans (out q h1 h2)
  rw [value,read _ (by rw [value_nat hb];omega) (by rw [value_nat hb];omega),
    read _ (by rw [second_nat hb];omega) (by rw [second_nat hb];omega)]
  rfl

theorem batch_tip_exact {s : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf}
    {vs : List Node} {lo fee : ℕ}
    (h : TipInput s p a xs lo vs.length fee) (hl : lo+12 < 160000)
    (hv : Ledger s a.t lo vs) :
    Within keygenImage s (S2769.batchM (ctx xs) (.tip 12) a.k a.i (.tip vs))
      ((12-vs.length)*(fee+294)+290) (fun u z => TipLists s u a.t lo z) := by
  refine (batch_tip h).weaken le_rfl ?_
  rintro u z ⟨ys,hu,rfl⟩
  exact tip_exact h hl hv hu

end Batch
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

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
namespace Batch
open Init (word rowAddr row_valid row_offset row_nat address_math)
open Search.Insert

namespace Cache
open Replay (Entry Probe)
open S2769 (addM)

/-- The in-range records of this hash bucket in native link order. -/
structure View (s : MachineState) (q : Pairs.Params) (is : List ℕ) (m : List Entry)
    (g : Node × Node → Bool) : Prop where
  right : g (Pairs.key q) = true
  keys : (is.filter (Pairs.localId q)).map (Pairs.pairAt s) =
    (m.map Prod.fst).reverse.filter g
  entry : ∀ i, q.lo ≤ i → i < q.hi → (Pairs.pairAt s i,value s i) ∈ m

theorem View.found {s : MachineState} {q : Pairs.Params} {is : List ℕ}
    {m : List Entry} {g : Node × Node → Bool} (h : View s q is m g) :
    (Pairs.lookup s q true is).isSome = true ↔ Pairs.key q ∈ m.map Prod.fst := by
  rw [Pairs.lookup_batch,List.find?_isSome]
  have he : Pairs.key q ∈ (is.filter (Pairs.localId q)).map (Pairs.pairAt s) ↔
      Pairs.key q ∈ m.map Prod.fst := by
    rw [h.keys,List.mem_filter,List.mem_reverse]
    simp only [h.right,and_true]
  rw [← he,List.mem_map]
  simp only [List.mem_filter,Pairs.twin,Bool.and_eq_true,Pairs.match_spec,and_assoc]

theorem View.hit {s : MachineState} {q : Pairs.Params} {is : List ℕ}
    {m : List Entry} {g : Node × Node → Bool} {i : ℕ} (h : View s q is m g)
    (hn : (m.map Prod.fst).Nodup) (hi : Pairs.lookup s q true is = some i) :
    m.lookup (Pairs.key q) = some (value s i) := by
  obtain ⟨hl,hr,hk⟩ := hit_local hi
  have he := h.entry i hl hr
  rw [hk] at he
  exact Replay.lookup_of_unique hn he

theorem View.miss {s : MachineState} {q : Pairs.Params} {is : List ℕ}
    {m : List Entry} {g : Node × Node → Bool} (h : View s q is m g)
    (hi : Pairs.lookup s q true is = none) : Pairs.key q ∉ m.map Prod.fst := by
  intro hk
  have := h.found.mpr hk
  rw [hi] at this
  contradiction

theorem absent {m : List Entry} {p : Node × Node} (hn : p ∉ m.map Prod.fst) :
    m.lookup p = none := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    rcases a with ⟨q,x⟩
    simp only [List.map_cons,List.mem_cons,not_or] at hn
    rw [List.lookup,show (p == q) = false from Bool.eq_false_iff.mpr (fun h => hn.1 (beq_iff_eq.mp h))]
    exact ih hn.2

def action (xs : List Leaf) (a : Init.Args) (p : Node × Node) (m : List Entry) :=
  if (m.lookup p).isSome then (pure m : OracleComp HashSpec (List Entry))
  else (fun x => m++[(p,x)]) <$> fresh xs a.k a.i 0 p.1 p.2

theorem add_cons (xs : List Leaf) (a : Init.Args) (p : Node × Node)
    (ps : List (Node × Node)) (m : List Entry) :
    addM (ctx xs) a.k a.i (p::ps) m =
      action xs a p m >>= addM (ctx xs) a.k a.i ps := by
  rw [addM,action]
  split
  · rw [pure_bind]
  · simp only [fresh,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply]

/-- Each native probe has exactly one of two effects. A hit redirects child
indices without hashing. A miss appends a hashed parent to the same history. -/
def Effect (s : MachineState) (p : Word) (a : Init.Args) (q : Pairs.Params) (is : List ℕ)
    (m : List Entry) (fee d : ℕ) (w : MachineState) (z : List Entry) (r : ℕ) : Prop :=
  ∃ i, Insert.Returned s w p i ∧ i < 160000 ∧
    ((∃ x, m.lookup (Pairs.key q) = some x ∧ value s i = x ∧
      (HitResult s w p i ∧ Pairs.lookup s q true is = some i) ∧ z = m ∧ r = d-(Pairs.charge s q is+86)) ∨
     (∃ x, Pairs.key q ∉ m.map Prod.fst ∧ i = q.hi ∧ MissResult s p a q is w x ∧
       z = m++[(Pairs.key q,x)] ∧ r = d-(Pairs.charge s q is+fee+308)))

theorem run {s : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {fee d : ℕ} {m : List Entry} {g : Node × Node → Bool}
    (h : Source s p a q.lo (q.hi-q.lo) fee false) (hl : q.lo ≤ q.hi)
    (ht : PairTable s a q true is) (hv : View s q is m g)
    (hn : (m.map Prod.fst).Nodup)
    (hd : Pairs.charge s q is + fee + 308 ≤ d) (xs : List Leaf) :
    Reserves keygenImage s (action xs a (Pairs.key q) m) d (Effect s p a q is m fee d) := by
  have hi : q.hi < 160000 := by have := h.limit;omega
  rw [action]
  cases look : Pairs.lookup s q true is with
  | some i =>
    have hx := hv.hit hn look
    rw [hx,Option.isSome_some,if_pos rfl]
    obtain ⟨w,n,k,st,hn,hk,hw⟩ := hit_insert h hl ht look
    rw [Pairs.cost_batch] at hk
    have bound := (hit_local look).2.1.trans hi
    let j := Pairs.charge s q is + 86
    have post : Reserves keygenImage w (pure m) (d-j) (Effect s p a q is m fee d) :=
      Reserves.pure_result _ ⟨i,hw.result,bound,Or.inl ⟨_,hx,rfl,⟨hw,look⟩,rfl,rfl⟩⟩
    unfold j at post
    have he := Reserves.prefix_steps st post (hn.trans hk) hk
    rw [Nat.add_sub_of_le (by omega : Pairs.charge s q is + 86 ≤ d)] at he
    exact he
  | none =>
    have hx := hv.miss look
    rw [absent hx,if_neg (by decide : ¬ (none : Option Node).isSome = true)]
    have hh := miss_insert h hl ht look xs
    rw [Pairs.cost_batch] at hh
    have he := Reserves.of_within (e:=d-(Pairs.charge s q is+fee+308))
      (P:=Effect s p a q is m fee d)
      (hh.map (fun x => m++[(Pairs.key q,x)])
        (Q:=fun w m' => ∃ x, MissResult s p a q is w x ∧ m' = m++[(Pairs.key q,x)])
        (by intro w x he;exact ⟨x,he,rfl⟩)) (by
          rintro w m' ⟨x,hw,rfl⟩
          have ret : Insert.Returned s w p q.hi := by
            obtain ⟨_,_,_,_,_,_,hc⟩ := hw
            exact hc.result
          exact ⟨_,ret,hi,Or.inr ⟨x,hx,rfl,hw,rfl,rfl⟩⟩)
    rw [Nat.add_sub_of_le hd] at he
    exact he

theorem Effect.probe {s w : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {fee d r L j : ℕ} {m z : List Entry} {ps : List (Node × Node)}
    (h : Effect s p a q is m fee d w z r) (hp : Probe L j m (Pairs.key q::ps)) :
    Probe L (j+1) z ps := by
  obtain ⟨_,_,_,hit|miss⟩ := h
  · obtain ⟨_,_,_,_,rfl,_⟩ := hit
    exact hp.hit
  · obtain ⟨x,hx,_,_,rfl,_⟩ := miss
    exact hp.miss hx x

def cap (pre post : Budget.Profile) (side : Bool) (b L j : ℕ) :=
  Budget.mapFixed pre post side b + 32*Budget.localLimit L j

structure Bounds (s : MachineState) (q : Pairs.Params) (is : List ℕ) (m : List Entry)
    (pre post : Budget.Profile) (side : Bool) (b : ℕ) : Prop where
  view : ∃ g, View s q is m g
  earlier : (is.filter (Pairs.past q)).length ≤ Budget.compatible side b pre.tags
  later : 2*(is.filter (Pairs.future q)).length ≤ Budget.compatible side b post.tags

theorem Bounds.charge {s : MachineState} {q : Pairs.Params}
    {is : List ℕ} {m : List Entry} {pre post : Budget.Profile} {side : Bool} {b L j : ℕ}
    {ps : List (Node × Node)} (h : Bounds s q is m pre post side b)
    (hl : q.lo ≤ q.hi) (hp : Probe L j m (Pairs.key q::ps)) :
    Pairs.charge s q is ≤ cap pre post side b L j := by
  obtain ⟨g,view⟩ := h.view
  exact Pairs.charge_bound hl hp g view.right view.keys h.earlier h.later

/-- Cumulative allowance for table lookups. Only records actually added
are charged the additional seen-table and hashing costs. -/
def spent (pre post : Budget.Profile) (side : Bool) (b L j : ℕ) :=
  j * (Budget.mapFixed pre post side b + 86) + 32 * Budget.pairsSpent L j

theorem spent_step (pre post : Budget.Profile) (side : Bool) (b L j : ℕ) :
    spent pre post side b L (j+1) =
      spent pre post side b L j + cap pre post side b L j + 86 := by
  rw [spent,spent,Budget.pairs_next,Nat.succ_mul,cap]
  omega

theorem spent_full (pre post : Budget.Profile) (side : Bool) {b L n : ℕ}
    (h : L ≤ n) :
    spent pre post side b L (2*n) ≤
      2*n * (Budget.mapFixed pre post side b + 86) + 32*(Budget.tri (2*n)+n) := by
  unfold spent
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Budget.pairs_total h)) _

theorem Effect.budget {s w : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {fee d r L j b : ℕ} {pre post : Budget.Profile} {side : Bool}
    {m z : List Entry} (h : Effect s p a q is m fee d w z r)
    (hc : Pairs.charge s q is ≤ cap pre post side b L j) :
    spent pre post side b L j + d ≤
      spent pre post side b L (j+1) + (z.length-m.length)*(fee+222) + r := by
  rw [spent_step]
  obtain ⟨_,_,_,hit|miss⟩ := h
  · obtain ⟨_,_,_,_,rfl,rfl⟩ := hit
    omega
  · obtain ⟨_,_,_,_,rfl,rfl⟩ := miss
    rw [List.length_append,List.length_singleton,Nat.add_sub_cancel_left,one_mul]
    omega

theorem action_reserves {s : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {fee d L j b : ℕ} {m : List Entry} {ps : List (Node × Node)}
    {pre post : Budget.Profile} {side : Bool}
    (h : Source s p a q.lo (q.hi-q.lo) fee false) (hl : q.lo ≤ q.hi)
    (ht : PairTable s a q true is) (bounds : Bounds s q is m pre post side b)
    (hp : Probe L j m (Pairs.key q::ps))
    (hd : cap pre post side b L j + fee + 308 ≤ d) (xs : List Leaf) :
    Reserves keygenImage s (action xs a (Pairs.key q) m) d (fun w z r =>
      Effect s p a q is m fee d w z r ∧ Probe L (j+1) z ps ∧
      spent pre post side b L j + d ≤
        spent pre post side b L (j+1) + (z.length-m.length)*(fee+222) + r) := by
  have hc := bounds.charge hl hp
  obtain ⟨g,hv⟩ := bounds.view
  refine (run (d:=d) h hl ht hv hp.unique (by omega) xs).spend le_rfl ?_
  intro w z r hw
  exact ⟨r,⟨hw,hw.probe hp,hw.budget hc⟩,le_rfl⟩

/-- Prefix and clean passes share one counter. The lookup counter advances
on every probe, while the value count advances only on a miss. -/
structure Schedule where
  pre : Budget.Profile
  post : Budget.Profile
  side : Bool
  bits : ℕ
  limit : ℕ
  prior : ℕ
  other : ℕ

def Schedule.fee (c : Schedule) (k : ℕ) :=
  Budget.seenCharge (c.other+k) k c.post.lazySlots

def Schedule.work (c : Schedule) (j k : ℕ) :=
  spent c.pre c.post c.side c.bits c.prior j +
    Budget.seenSpent (c.other+k) k c.post.lazySlots + 222*k

def Schedule.full (c : Schedule) := c.work (2*c.limit) (2*c.limit)

theorem Schedule.next (c : Schedule) (j k : ℕ) :
    c.work (j+1) k = c.work j k + cap c.pre c.post c.side c.bits c.prior j + 86 := by
  unfold work
  rw [spent_step]
  omega

theorem Schedule.add (c : Schedule) (j k : ℕ) :
    c.work j (k+1) = c.work j k + c.fee k + 222 := by
  unfold work fee
  rw [← Nat.add_assoc c.other k 1,Budget.seen_next]
  omega

theorem Schedule.mono (c : Schedule) {j k i l : ℕ} (hj : j ≤ i) (hk : k ≤ l) :
    c.work j k ≤ c.work i l := by
  calc
    _ ≤ c.work i k := by
      induction i, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ i _ ih => rw [c.next];omega
    _ ≤ c.work i l := by
      induction l, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ l _ ih => rw [c.add];omega

theorem Schedule.fits (c : Schedule) (products : ℕ) (hL : c.prior ≤ c.limit) :
    c.full + 95*products + 7692*(2*c.limit) ≤
      Budget.share c.pre (Budget.record c.side c.bits c.limit products) c.post +
        5*Budget.tri (c.other+2*c.limit) := by
  have ht := spent_full c.pre c.post c.side (b:=c.bits) hL
  rw [Nat.mul_add] at ht
  rw [Budget.share_record,full,work,Budget.seenSpent]
  omega

def Schedule.funded (c : Schedule) (j k d floor : ℕ) :=
  c.full + floor ≤ c.work j k + d

theorem Schedule.enough {c : Schedule} {j d floor : ℕ} {m : List Entry}
    {p : Node × Node} {ps : List (Node × Node)}
    (hL : c.prior ≤ c.limit) (hj : j < 2*c.limit)
    (h : Probe c.prior j m (p::ps)) (fund : c.funded j m.length d floor) :
    cap c.pre c.post c.side c.bits c.prior j + c.fee m.length + 308 ≤ d := by
  have := h.length
  have ht : c.work (j+1) (m.length+1) ≤ c.full :=
    c.mono (Nat.succ_le_of_lt hj) (by omega)
  rw [c.add,c.next] at ht
  unfold funded at fund
  omega

theorem Effect.funded {s w : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {d r j floor : ℕ} {c : Schedule} {m z : List Entry}
    (h : Effect s p a q is m (c.fee m.length) d w z r)
    (hc : Pairs.charge s q is ≤ cap c.pre c.post c.side c.bits c.prior j)
    (fund : c.funded j m.length d floor) :
    c.funded (j+1) z.length r floor := by
  unfold Schedule.funded at *
  obtain ⟨_,_,_,hit|miss⟩ := h
  · obtain ⟨_,_,_,_,rfl,rfl⟩ := hit
    rw [c.next]
    omega
  · obtain ⟨_,_,_,_,rfl,rfl⟩ := miss
    rw [List.length_append,List.length_singleton,c.add,c.next]
    omega

/-- Costed interface at the two internal batch call sites. Only work
outside insert (enumerating candidates and materializing the results) is
charged to the caller's floor. -/
abbrev Candidate := Node × Node

structure Driver (a : Init.Args) (c : Schedule) where
  state : ℕ → List Entry → List Candidate → MachineState → ℕ → Prop
  done : MachineState → List Entry → ℕ → Prop
  floor : ℕ → List Entry → List Candidate → ℕ
  prior : c.prior ≤ c.limit
  start : ∀ j m key ps s d, state j m (key::ps) s d →
    ∃ u p q is k cycles,
      Steps keygenImage s k cycles u ∧ k ≤ cycles ∧ cycles ≤ floor j m (key::ps) ∧
      Pairs.key q = key ∧ q.lo ≤ q.hi ∧ Source u p a q.lo (q.hi-q.lo) (c.fee m.length) false ∧
      PairTable u a q true is ∧ Bounds u q is m c.pre c.post c.side c.bits ∧
      ∀ w z r, Effect u p a q is m (c.fee m.length) (d-cycles) w z r →
        ∃ v l cost, Steps keygenImage w l cost v ∧ l ≤ cost ∧
          cycles + cost + floor (j+1) z ps ≤ floor j m (key::ps) ∧
          state (j+1) z ps v (r-cost)
  stop : ∀ j m s d, state j m [] s d → floor j m [] ≤ d →
    ∃ u l cost, Steps keygenImage s l cost u ∧ l ≤ cost ∧ cost ≤ d ∧ done u m (d-cost)

theorem Schedule.remaining {c : Schedule} {j k d floor : ℕ}
    (h : c.funded j k d floor) (hj : j ≤ 2*c.limit) (hk : k ≤ 2*c.limit) :
    floor ≤ d := by
  have he : c.work j k ≤ c.full := c.mono hj hk
  unfold funded at h
  omega

theorem replay {a : Init.Args} {c : Schedule} (D : Driver a c)
    {s : MachineState} {j d : ℕ} {m : List Entry} {ps : List Candidate}
    (xs : List Leaf) (inv : D.state j m ps s d) (hp : Probe c.prior j m ps)
    (hlim : j+ps.length ≤ 2*c.limit)
    (fund : c.funded j m.length d (D.floor j m ps)) :
    Reserves keygenImage s (addM (ctx xs) a.k a.i ps m) d D.done := by
  have hl := D.prior
  induction ps generalizing j m s d with
  | nil =>
    have hc := hp.length
    obtain ⟨u,l,cost,st,hk,he,hd⟩ :=
      D.stop _ _ _ _ inv (Schedule.remaining fund (by omega) (by omega))
    rw [addM]
    have done : Reserves keygenImage u (pure m) (d-cost) D.done := Reserves.pure_result _ hd
    have h := Reserves.prefix_steps st done hk le_rfl
    rw [Nat.add_sub_of_le he] at h
    exact h
  | cons key ps ih =>
    rw [List.length_cons] at hlim
    have hj : j < 2*c.limit := by omega
    obtain ⟨u,p,q,is,k,cycles,st,hk,hcy,rfl,hq,src,table,bounds,back⟩ :=
      D.start j m key ps s d inv
    have hs := hp.length
    have he := Schedule.remaining fund (by omega) (by omega)
    have fr : c.funded j m.length (d-cycles) (D.floor j m (Pairs.key q::ps)-cycles) := by
      unfold Schedule.funded at *
      omega
    have charge := bounds.charge hq hp
    have full := Schedule.enough hl hj hp fr
    obtain ⟨g,view⟩ := bounds.view
    have call := run (d:=d-cycles) src hq table view hp.unique (by omega) xs
    have start := Reserves.prefix_steps st call hk le_rfl
    rw [Nat.add_sub_of_le (hcy.trans he)] at start
    rw [add_cons]
    refine start.bind ?_
    intro w z r hw
    have hnext := hw.probe hp
    have funded := hw.funded charge fr
    have length := hnext.length
    have hf := Schedule.remaining funded (by omega) (by omega)
    obtain ⟨v,l,cost,sv,hle,hcost,hv⟩ := back w z r hw
    have hvf : c.funded (j+1) z.length (r-cost) (D.floor (j+1) z ps) := by
      unfold Schedule.funded at *
      omega
    have hr := Reserves.prefix_steps sv (ih hv hnext (by omega) hvf) hle le_rfl
    rw [Nat.add_sub_of_le (by omega : cost ≤ r)] at hr
    exact hr

open S2769 (Tr St VT dl batchM lone pairs)

abbrev Output := List Node × List VT

def output (b n : ℕ) (L R : Output) (m : List Entry) : Output :=
  let g := Replay.lookupVal m
  ((dl b n L.1 R.1).map g, lone (m.map Prod.snd) (((pairs b L.2 R.2).take n).map
    fun p => .up (g (nodes p)) p.1 p.2))

def merge (xs : List Leaf) (a : Init.Args) (b n : ℕ) (L R : Output) (es : List Entry) :=
  output b n L R <$> addM (ctx xs) a.k a.i (Replay.probes b n L R) es

theorem batch_eq (xs : List Leaf) (a : Init.Args) (b n : ℕ) (l r : Tr)
    (es : List Entry) (u v : St) (X Y : List VT) (q : List (VT × VT)) :
    batchM (ctx xs) (.join b n l r) a.k a.i (.join es u v X Y q) = (do
      let L ← batchM (ctx xs) l (a.k-1) (2*a.i) u
      let R ← batchM (ctx xs) r (a.k-1) (2*a.i+1) v
      merge xs a b n L R es) := by
  rw [batchM]
  simp only [merge,map_eq_bind_pure_comp]
  rfl

theorem replay_rows {a : Init.Args} {c : Schedule} (D : Driver a c)
    {s : MachineState} {d : ℕ} {es : List Entry} {l r : Tr} {u v : St}
    {X Y : List VT} {q : List (VT × VT)} {live : Bool} {L R : Output}
    (xs : List Leaf) (h : Replay.Well (.join c.bits c.limit l r) live (.join es u v X Y q))
    (hl : Replay.Completed l u L) (hr : Replay.Completed r v R)
    (length : c.prior = es.length)
    (inv : D.state 0 es (Replay.probes c.bits c.limit L R) s d)
    (fund : c.funded 0 es.length d (D.floor 0 es (Replay.probes c.bits c.limit L R))) :
    Reserves keygenImage s (merge xs a c.bits c.limit L R es) d
      (fun w out k => ∃ m, D.done w m k ∧ (m.map Prod.fst).Nodup ∧
        m.length ≤ 2*c.limit ∧ out = output c.bits c.limit L R m) := by
  have hp : Probe c.prior 0 es (Replay.probes c.bits c.limit L R) := by
    rw [length]
    exact Replay.probe_start (Replay.replay_order h hl hr).1 (Replay.probes_prefix h hl hr)
  have st := replay D xs inv hp (by rw [zero_add];exact Replay.probes_length ..) fund
  have hr' := SimRun.inv st (Replay.replay_budget h hl hr (ctx xs) a.k a.i)
  refine SimRun.conseq (SimRun.map (output c.bits c.limit L R) hr') le_rfl ?_
  rintro w z cost ⟨m,⟨⟨k,done,ss,sc⟩,uniq,bound⟩,rfl⟩ _
  exact ⟨k,⟨m,done,uniq,bound,rfl⟩,ss,sc⟩

end Cache
end Batch
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
