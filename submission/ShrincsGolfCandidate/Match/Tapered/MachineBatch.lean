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
