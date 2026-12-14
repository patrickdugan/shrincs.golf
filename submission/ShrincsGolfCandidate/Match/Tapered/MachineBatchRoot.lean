import ShrincsGolfCandidate.Match.Tapered.MachineQueue
import ShrincsGolfCandidate.Match.Tapered.MachineBatch

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

namespace Search
namespace BatchRoot
open Init (word rowAddr row_valid row_offset row_nat)
open S2769 (VT pairs agree)
set_option maxHeartbeats 1200000


/-- 2 instructions, 2 ordinary cycles. -/
def brNoCode : List (BitVec 32) := [
  0x00000513#32, 0x1780006f#32]

shrincs_block brNoRun := symRun {noAlias := true} brNoCode 0x26e4#64 2

theorem brNo_at : CodeAt keygenImage 0x26e4#64 brNoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def brPairCode : List (BitVec 32) := [
  0x02061613#32, 0x01266533#32, 0x00000097#32, 0xbec080e7#32]

shrincs_block brPairRun := symRun {noAlias := true} brPairCode 0x26ec#64 4

theorem brPair_at : CodeAt keygenImage 0x26ec#64 brPairCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def brYesCode : List (BitVec 32) := [
  0x00100513#32, 0x1600006f#32]

shrincs_block brYesRun := symRun {noAlias := true} brYesCode 0x26fc#64 2

theorem brYes_at : CodeAt keygenImage 0x26fc#64 brYesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def brAtCode : List (BitVec 32) := [
  0x00549513#32, 0x00849593#32, 0x40a585b3#32, 0x00bb0833#32, 0x00491513#32,
  0x00791913#32, 0x40a90533#32, 0x00ab0b33#32, 0x00100513#32, 0x008368b7#32,
  0xd2888893#32, 0x0aa49263#32]

shrincs_block brAtRun := symRun {noAlias := true} brAtCode 0x2390#64 12

theorem brAt_at : CodeAt keygenImage 0x2390#64 brAtCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def brFlagCode : List (BitVec 32) := [
  0x000145b7#32, 0x0805c583#32, 0x0015f593#32, 0x08059a63#32]

shrincs_block brFlagRun := symRun {noAlias := true} brFlagCode 0x23c0#64 4

theorem brFlag_at : CodeAt keygenImage 0x23c0#64 brFlagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def brSaveCode : List (BitVec 32) := [
  0xf9043423#32, 0x00a48a63#32]

shrincs_block brSaveRun := symRun {noAlias := true} brSaveCode 0x2460#64 2

theorem brSave_at : CodeAt keygenImage 0x2460#64 brSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def brCountCode : List (BitVec 32) := [
  0x05883503#32, 0x14050463#32]

shrincs_block brCountRun := symRun {noAlias := true} brCountCode 0x2478#64 2

theorem brCount_at : CodeAt keygenImage 0x2478#64 brCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)



/-- 7 instructions, 7 ordinary cycles. -/
def brLeftCode : List (BitVec 32) := [
  0xf8843583#32, 0x0285b583#32, 0x0015d593#32, 0x018585b3#32, 0x00259593#32,
  0x00bc85b3#32, 0x0005e903#32]

shrincs_block brLeftRun := symRun {noAlias := true} brLeftCode 0x24a0#64 7

theorem brLeft_at : CodeAt keygenImage 0x24a0#64 brLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def brHoldCode : List (BitVec 32) := [
  0x00000a93#32, 0x00090b9b#32, 0x00391593#32, 0x00591613#32, 0x40b60633#32,
  0x00cd0a33#32, 0x00836db7#32, 0xd28d8d93#32, 0x012d8db3#32, 0x00c0006f#32]

shrincs_block brHoldRun := symRun {noAlias := true} brHoldCode 0x24bc#64 10

theorem brHold_at : CodeAt keygenImage 0x24bc#64 brHoldCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def brNextCode : List (BitVec 32) := [
  0x001a8a93#32, 0x0caaf063#32]

shrincs_block brNextRun := symRun {noAlias := true} brNextCode 0x24e4#64 2

theorem brNext_at : CodeAt keygenImage 0x24e4#64 brNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def brRightCode : List (BitVec 32) := [
  0x028b3583#32, 0x0015d593#32, 0x00ba85b3#32, 0x00259593#32, 0x00bc85b3#32,
  0x0005e603#32]

shrincs_block brRightRun := symRun {noAlias := true} brRightCode 0x24ec#64 6

theorem brRight_at : CodeAt keygenImage 0x24ec#64 brRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def brCompareCode : List (BitVec 32) := [
  0x000a3583#32, 0x00361693#32, 0x00561713#32, 0x40d70733#32, 0x00ed0733#32,
  0x00073683#32, 0x0089b703#32, 0x00b6c5b3#32, 0x00e5f5b3#32, 0xfa059ee3#32]

shrincs_block brCompareRun := symRun {noAlias := true} brCompareCode 0x2504#64 10

theorem brCompare_at : CodeAt keygenImage 0x2504#64 brCompareCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def brFoundCode : List (BitVec 32) := [
  0x04f48863#32]

shrincs_block brFoundRun := symRun {noAlias := true} brFoundCode 0x252c#64 1

theorem brFound_at : CodeAt keygenImage 0x252c#64 brFoundCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def brMainCode : List (BitVec 32) := [
  0x000145b7#32, 0x0805c583#32, 0x16059463#32]

shrincs_block brMainRun := symRun {noAlias := true} brMainCode 0x257c#64 3

theorem brMain_at : CodeAt keygenImage 0x257c#64 brMainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def brAdvanceCode : List (BitVec 32) := [
  0x0589b503#32, 0x0009b583#32, 0xf8843603#32, 0x00b50863#32]

shrincs_block brAdvanceRun := symRun {noAlias := true} brAdvanceCode 0x25a8#64 4

theorem brAdvance_at : CodeAt keygenImage 0x25a8#64 brAdvanceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def brEndCode : List (BitVec 32) := [
  0x05863503#32, 0x001c0c13#32, 0xecac6ce3#32]

shrincs_block brEndRun := symRun {noAlias := true} brEndCode 0x25b8#64 3

theorem brEnd_at : CodeAt keygenImage 0x25b8#64 brEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def brLeaveCode : List (BitVec 32) := [
  0x00100513#32, 0x10a48e63#32]

shrincs_block brLeaveRun := symRun {noAlias := true} brLeaveCode 0x25c4#64 2

theorem brLeave_at : CodeAt keygenImage 0x25c4#64 brLeaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def base : Word := 16776576

theorem room_base : room base 16 := by unfold base room;decide

structure Frame (e s : MachineState) : Prop where
  saved : Search.Saved e
  call : e.getReg .x1 = 0x13b0
  sp : s.getReg .x2 = base
  slots : Batch.Saved e s base
  outer : ∀ q : Word, 16776704 ≤ q.toNat → s.getMem q = e.getMem q

theorem Frame.move {e s u : MachineState} (h : Frame e s)
    (sp : u.getReg .x2 = s.getReg .x2)
    (hm : ∀ q : Word, 16776600 ≤ q.toNat → u.getMem q = s.getMem q) : Frame e u :=
  ⟨h.saved,h.call,sp.trans h.sp,h.slots.move room_base hm,
    fun q hq => (hm q (by omega)).trans (h.outer q hq)⟩

theorem best_move {s u : MachineState} {z : Option (VT × VT)}
    (h : Best s z) (hm : u.mem = s.mem) : Best u z := by
  intro p hp
  obtain ⟨l,r,a,b⟩ := h p hp
  constructor
  · simpa only [MachineState.getMem,hm] using l
  · simpa only [MachineState.getMem,hm] using r
  · simpa only [KeyRoot.stored,MachineState.getMem,hm] using a
  · simpa only [KeyRoot.stored,MachineState.getMem,hm] using b

theorem finish {e s : MachineState} {z : Option (VT × VT)}
    (hp : s.pc = 0x2860) (h : Frame e s) (ha : s.getReg .x10 = flag z)
    (hb : Best s z) :
    Steps keygenImage s 15 15 (Batch.popped s) ∧ BatchEnd (Batch.popped s) z := by
  have hsp : e.getReg .x2 = cell base 16 := h.saved.sp
  obtain ⟨st,ret,out,hm⟩ := Batch.pop_steps hp h.sp room_base h.slots (Or.inl h.call) hsp
  refine ⟨st,ret.pc.trans h.call,
    ⟨ret.sp.trans h.saved.sp,?_,?_,?_⟩,out.trans ha,?_⟩
  · exact (congrFun hm _).trans ((h.outer 16776728 (by decide)).trans h.saved.link)
  · exact (congrFun hm _).trans ((h.outer 16776720 (by decide)).trans h.saved.fp)
  · exact (congrFun hm _).trans ((h.outer 16776840 (by decide)).trans h.saved.outer)
  · exact best_move hb hm

theorem no_pair {e s : MachineState} (hp : s.pc = 0x26e4) (h : Frame e s) :
    ∃ u, Steps keygenImage s 17 17 u ∧ BatchEnd u none := by
  let v := brNoRun.res.toState s
  have hv := symRun_sound brNoRun brNo_at s hp (by trivial)
  obtain ⟨hw,he⟩ := finish (s:=v) (z:=none) rfl (h.move rfl (fun _ _ => rfl))
    rfl (by intro _ he;cases he)
  exact ⟨_,hv.trans hw,he⟩

theorem give_mem {s : MachineState} (h : s.getReg .x2 = base) (a : Word) :
    (awarded s).getMem a = if a = 65536 then s.getReg .x10 else
      if a = 16776560 then s.getReg .x8 else if a = 16776568 then s.getReg .x1
      else s.getMem a := by
  simp only [awarded,Result.toState,SymState.toState_getMem,srAwardRun.res,
    memEval,Addr.eval,E.eval,BinOp.eval,h]
  rfl

theorem give_stored {s : MachineState} {i : ℕ}
    (h : s.getReg .x2 = base) (hi : i < 160000) :
    KeyRoot.stored (awarded s) i = KeyRoot.stored s i := by
  have data (q : Word) (hl : 1361064 ≤ q.toNat) (hr : q.toNat < 5201064) :
      (awarded s).getMem q = s.getMem q := by
    rw [give_mem h]
    split_ifs with ha hb hc
    all_goals first | rfl | subst q;contradiction
  rw [KeyRoot.stored,data _ (by rw [value_nat hi];omega) (by rw [value_nat hi];omega),
    data _ (by rw [second_nat hi];omega) (by rw [second_nat hi];omega)]
  rfl

theorem give {e s : MachineState} {p : VT × VT} (hp : s.pc = 0x22e0)
    (h : Frame e s) (hl : s.getReg .x1 = 0x26fc)
    (hc : Chosen s (s.getReg .x10) p) :
    Steps keygenImage s 10 10 (awarded s) ∧ (awarded s).pc = 0x26fc ∧
    Frame e (awarded s) ∧ Best (awarded s) (some p) := by
  have ho : srAwardRun.res.obligs s := by
    simp only [Result.obligs,srAwardRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  refine ⟨symRun_sound srAwardRun srAward_at s hp ho,?_,h.move ?_ ?_,?_⟩
  · change srAwardRun.res.pc.eval s = _
    simp only [srAwardRun.res,E.eval,BinOp.eval,hl]
    decide
  · simp only [awarded,Result.toState,SymState.toState_getReg,srAwardRun.res,RegFile.get,E.eval,BinOp.eval,h.sp]
  · intro q he
    rw [give_mem h.sp]
    split_ifs with ha hb hc'
    all_goals first | rfl | subst q;exact absurd he (by decide)
  · rintro a ha
    cases ha
    have eq : (awarded s).getMem 65536 = s.getReg .x10 := by rw [give_mem h.sp];rfl
    constructor <;> rw [eq]
    · exact hc.first
    · exact hc.second
    · rw [give_stored h.sp hc.first];exact hc.left
    · rw [give_stored h.sp hc.second];exact hc.right

theorem found {e s : MachineState} {x y : VT} {i j : ℕ}
    (hp : s.pc = 0x26ec) (h : Frame e s) (hi : i < 160000) (hj : j < 160000)
    (hn : i ≠ 0) (ha : s.getReg .x18 = word i) (hb : s.getReg .x12 = word j)
    (hx : (KeyRoot.stored s i).Holds x.val) (hy : (KeyRoot.stored s j).Holds y.val) :
    ∃ u, Steps keygenImage s 31 31 u ∧ BatchEnd u (some (x,y)) := by
  let v := brPairRun.res.toState s
  have st := symRun_sound brPairRun brPair_at s hp (by trivial)
  have hv : Frame e v := h.move rfl (fun _ _ => rfl)
  have hw : v.getReg .x10 = Fill.pair i j := by
    change (s.getReg .x12 <<< 32) ||| s.getReg .x18 = _
    rw [hb,ha];rfl
  have hc : Chosen v (v.getReg .x10) (x,y) := by
    obtain ⟨hl,hr⟩ := Fill.pair_ids hi hj
    rw [hw]
    constructor
    · rwa [hl]
    · rwa [hl]
    · rwa [hr]
    · rw [hl];exact hx
    · rw [hr];exact hy
  obtain ⟨sg,pg,hg,bg⟩ := give (s:=v) rfl hv rfl hc
  let w := brYesRun.res.toState (awarded v)
  have sy := symRun_sound brYesRun brYes_at _ pg (by trivial)
  have hy' : Frame e w := hg.move rfl (fun _ _ => rfl)
  obtain ⟨sf,hf⟩ := finish (z:=some (x,y)) rfl hy' rfl (best_move bg rfl)
  exact ⟨_,((st.trans sg).trans sy).trans sf,hf⟩

/-- 2 instructions, 2 ordinary cycles. -/
def brRepeatCode : List (BitVec 32) := [
  0x058b3503#32, 0x10050663#32]

shrincs_block brRepeatRun := symRun {noAlias := true} brRepeatCode 0x2498#64 2

theorem brRepeat_at : CodeAt keygenImage 0x2498#64 brRepeatCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def brInitialCode : List (BitVec 32) := [
  0x00000c13#32, 0x007e2cb7#32, 0xd68c8c93#32, 0x0014cd37#32, 0x4a8d0d13#32,
  0x00100793#32]

shrincs_block brInitialRun := symRun {noAlias := true} brInitialCode 0x2480#64 6

theorem brInitial_at : CodeAt keygenImage 0x2480#64 brInitialCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def brRAddrCode : List (BitVec 32) := [
  0x028b3583#32, 0x0015d593#32, 0x00ba85b3#32, 0x00259593#32, 0x00bc85b3#32]

shrincs_block brRAddrRun := symRun {noAlias := true} brRAddrCode 0x24ec#64 5

theorem brRAddr_at : CodeAt keygenImage 0x24ec#64 brRAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def brLAddrCode : List (BitVec 32) := [
  0xf8843583#32, 0x0285b583#32, 0x0015d593#32, 0x018585b3#32, 0x00259593#32,
  0x00bc85b3#32]

shrincs_block brLAddrRun := symRun {noAlias := true} brLAddrCode 0x24a0#64 6

theorem brLAddr_at : CodeAt keygenImage 0x24a0#64 brLAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- The two child tables are read only during the final rectangular scan. -/
structure Side (s : MachineState) (t : ℕ) (xs : List VT) : Prop where
  count : s.getMem (rowAddr t 11) = word xs.length
  bound : xs.length ≤ 86000
  data : ∀ k x, xs[k]? = some x → ∃ i,
    0 < i ∧ i < 160000 ∧ (KeyRoot.stored s i).Holds x.val ∧
    accessValid (word Batch.cleanBase + (((s.getMem (rowAddr t 5) >>> 1) + word k) <<< 2)) 4 = true ∧
    (s.getWord32 (word Batch.cleanBase + (((s.getMem (rowAddr t 5) >>> 1) + word k) <<< 2))).zeroExtend 64 =
      word i

theorem Side.move {s u : MachineState} {t : ℕ} {xs : List VT}
    (h : Side s t xs) (hm : u.mem = s.mem) : Side u t xs := by
  obtain ⟨ha,hb,hc⟩ := h
  constructor
  · exact (congrFun hm _).trans ha
  · exact hb
  · simpa only [KeyRoot.stored,MachineState.getWord32,MachineState.getMem,hm] using hc

structure Tables (s : MachineState) (xs ys : List VT) : Prop where
  left : Side s 2 xs
  right : Side s 3 ys
  mask : s.getMem (rowAddr 1 1) = word (2^19-1)
  cap : s.getMem (rowAddr 1 0) = 1
  used : s.getMem (rowAddr 1 11) = 0
  mode : s.getByte 82048 = 1
  ptr : s.getMem 16776584 = rowAddr 2 0

theorem Tables.move {s u : MachineState} {xs ys : List VT} (h : Tables s xs ys)
    (hm : u.mem = s.mem) : Tables u xs ys :=
  ⟨h.left.move hm,h.right.move hm,(congrFun hm _).trans h.mask,
    (congrFun hm _).trans h.cap,(congrFun hm _).trans h.used,
    by rw [MachineState.getByte,MachineState.getMem,hm];exact h.mode,(congrFun hm _).trans h.ptr⟩

structure Outer (e s : MachineState) (xs ys : List VT) (i : ℕ) : Prop where
  frame : Frame e s
  tables : Tables s xs ys
  fp : s.getReg .x8 = 16776704
  root : s.getReg .x9 = 1
  row : s.getReg .x19 = rowAddr 1 0
  right : s.getReg .x22 = rowAddr 3 0
  index : s.getReg .x24 = word i
  cells : s.getReg .x25 = word Batch.cleanBase
  values : s.getReg .x26 = valBase
  one : s.getReg .x15 = 1

structure Inner (e s : MachineState) (xs ys : List VT) (i j x : ℕ) : Prop extends Outer e s xs ys i where
  leftId : s.getReg .x18 = word x
  val : s.getReg .x20 = valPtr x
  indexR : s.getReg .x21 = word j
  bound : s.getReg .x10 = word ys.length

theorem val_valid {i : ℕ} (h : i < 160000) : accessValid (valPtr i) 8 = true :=
  cell_valid val_room (by omega)

theorem compareAddr {s : MachineState} {i : ℕ} (h : s.getReg .x26 = valBase)
    (g : s.getReg .x12 = word i) :
    s.getReg .x26 + ((s.getReg .x12 <<< 5) - (s.getReg .x12 <<< 3)) = valPtr i := by
  rw [h,g,val_index]

theorem right_load {e s : MachineState} {xs ys : List VT} {i j x : ℕ} {y : VT}
    (hp : s.pc = 0x24ec) (h : Inner e s xs ys i j x)
    (hy : ys[j]? = some y) :
    ∃ u b, Steps keygenImage s 6 6 u ∧ u.pc = 0x2504 ∧ Inner e u xs ys i j x ∧
      u.mem = s.mem ∧ b < 160000 ∧ u.getReg .x12 = word b ∧
      (KeyRoot.stored s b).Holds y.val := by
  obtain ⟨b,_,hb,stored,ok,val⟩ := h.tables.right.data _ _ hy
  let u := brRAddrRun.res.toState s
  have row : s.getReg .x22 + 40#64 = rowAddr 3 5 := by rw [h.right];rfl
  have ob : brRAddrRun.res.obligs s := by
    simp only [Result.obligs,brRAddrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      row];decide
  have ptr : u.getReg .x11 = word Batch.cleanBase +
      (((s.getMem (rowAddr 3 5) >>> 1) + word j) <<< 2) := by
    change s.getReg .x25 + ((s.getReg .x21 + (s.getMem (s.getReg .x22 + 40#64) >>> 1)) <<< 2) = _
    rw [h.cells,row,h.indexR,add_comm (word j)]
  have hs := symRun_sound brRAddrRun brRAddr_at s hp ob
  have hf : fetch keygenImage u = some (.base (.LWU .x12 .x11 0)) :=
    CodeAt.fetch_at brRight_at 5 0x0005e603#32 rfl u rfl
  have hw := lwu_step hf ptr ok
  refine ⟨_,b,hs.trans hw,rfl,
    ⟨⟨h.frame.move rfl (fun _ _ => rfl),h.tables.move rfl,h.fp,h.root,h.row,h.right,
      h.index,h.cells,h.values,h.one⟩,h.leftId,h.val,h.indexR,h.bound⟩,rfl,hb,val,stored⟩

theorem compare_load {e s : MachineState} {xs ys : List VT} {i j a b : ℕ} {x y : VT}
    (hp : s.pc = 0x2504) (h : Inner e s xs ys i j a)
    (ha : a < 160000) (hb : b < 160000) (hr : s.getReg .x12 = word b)
    (hx : (KeyRoot.stored s a).Holds x.val) (hy : (KeyRoot.stored s b).Holds y.val) :
    ∃ u, Steps keygenImage s 10 10 u ∧ Inner e u xs ys i j a ∧
      u.getReg .x12 = word b ∧ u.mem = s.mem ∧
      u.pc = (if agree 19 x.val y.val then 0x252c else 0x24e4) := by
  let u := brCompareRun.res.toState s
  have row : s.getReg .x19 + 8#64 = rowAddr 1 1 := by rw [h.row];rfl
  have addr := compareAddr h.values hr
  have ob : brCompareRun.res.obligs s := by
    simp only [Result.obligs,brCompareRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,row,show 0#64 = (0:Word) by rfl,add_zero,h.val,
      show (5#64).toNat % 64 = 5 by rfl,show (3#64).toNat % 64 = 3 by rfl,addr]
    exact ⟨by decide,val_valid hb,val_valid ha⟩
  refine ⟨u,symRun_sound brCompareRun brCompare_at s hp ob,
    ⟨⟨h.frame.move rfl (fun _ _ => rfl),h.tables.move rfl,h.fp,h.root,h.row,h.right,
      h.index,h.cells,h.values,h.one⟩,h.leftId,h.val,h.indexR,h.bound⟩,hr,rfl,?_⟩
  have eq := Queue.match_agree (by decide : 19 ≤ 64) h.tables.mask hx hy
  change (if (((s.getMem (s.getReg .x26 + ((s.getReg .x12 <<< 5) -
    (s.getReg .x12 <<< 3))) ^^^ s.getMem (s.getReg .x20)) &&&
    s.getMem (s.getReg .x19 + 8#64)) != 0#64) then 0x24e4#64 else 0x252c#64) = _
  rw [addr,h.val,row,BitVec.xor_comm]
  change (if Fill.matchBits s 1 a b != 0#64 then 0x24e4#64 else 0x252c#64) = _
  by_cases he : agree 19 x.val y.val = true
  · rw [if_pos he,eq.mpr he];rfl
  · rw [if_neg he,if_pos (bne_iff_ne.mpr (mt eq.mp he))];rfl

theorem advance_right {e s : MachineState} {xs ys : List VT} {i j a : ℕ}
    (hp : s.pc = 0x24e4) (h : Inner e s xs ys i j a) (hj : j < ys.length) :
    ∃ u, Steps keygenImage s 2 2 u ∧ Inner e u xs ys i (j+1) a ∧ u.mem = s.mem ∧
      u.pc = (if j+1 < ys.length then 0x24ec else 0x25a8) := by
  let u := brNextRun.res.toState s
  have hi : u.getReg .x21 = word (j+1) := by
    change s.getReg .x21 + 1#64 = _
    rw [h.indexR];exact bv_ofNat_add _ _
  refine ⟨u,symRun_sound brNextRun brNext_at s hp (by trivial),
    ⟨⟨h.frame.move rfl (fun _ _ => rfl),h.tables.move rfl,h.fp,h.root,h.row,h.right,
      h.index,h.cells,h.values,h.one⟩,h.leftId,h.val,hi,h.bound⟩,rfl,?_⟩
  have lim := h.tables.right.bound
  have ht := index_lt (i:=j+1) (j:=ys.length) (by omega) (by omega)
  change (if !(u.getReg .x21).ult (s.getReg .x10) then 0x25a8#64 else 0x24ec#64) = _
  rw [hi,h.bound]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
  split <;> split <;> first | rfl | simp_all

theorem equality {e s : MachineState} {xs ys : List VT} {i j a b : ℕ} {x y : VT}
    (hp : s.pc = 0x252c) (h : Inner e s xs ys i j a)
    (ha : a < 160000) (hb : b < 160000) (hn : a ≠ 0) (hr : s.getReg .x12 = word b)
    (hx : (KeyRoot.stored s a).Holds x.val) (hy : (KeyRoot.stored s b).Holds y.val) :
    ∃ u, Steps keygenImage s 35 35 u ∧ BatchEnd u (some (x,y)) := by
  let v := brFoundRun.res.toState s
  have st := symRun_sound brFoundRun brFound_at s hp (by trivial)
  have pv : v.pc = 0x257c := by
    change (if s.getReg .x9 == s.getReg .x15 then 0x257c#64 else 0x2530#64) = _
    rw [h.root,h.one];rfl
  let w := brMainRun.res.toState v
  have sv := symRun_sound brMainRun brMain_at v pv (by
    simp only [Result.obligs,brMainRun.res,Oblig.all])
  have pw : w.pc = 0x26ec := by
    change (if (s.getByte 82048).zeroExtend 64 != 0#64 then 0x26ec#64 else 0x2588#64) = _
    rw [h.tables.mode];rfl
  obtain ⟨u,hu,he⟩ := found (x:=x) (y:=y) pw (h.frame.move rfl (fun _ _ => rfl))
    ha hb hn h.leftId hr hx hy
  exact ⟨_,(st.trans sv).trans hu,he⟩

def rowPairs (x : VT) (ys : List VT) :=
  (ys.filter fun y => agree 19 x.val y.val).map fun y => (x,y)

def RowResult (e : MachineState) (xs ys : List VT) (i : ℕ)
    (s : MachineState) (z : List (VT × VT)) : Prop :=
  match z with
  | [] => Outer e s xs ys i ∧ s.pc = 0x25a8
  | p::_ => BatchEnd s (some p)

theorem rowhead {e s : MachineState} {xs ys : List VT} {i j a : ℕ} {x : VT}
    (ha : a < 160000) (hn : a ≠ 0) (todo : List VT)
    (hp : s.pc = if todo = [] then 0x25a8 else 0x24ec)
    (h : Inner e s xs ys i j a) (hx : (KeyRoot.stored s a).Holds x.val)
    (remaining : ys.drop j = todo) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 18*todo.length+33 ∧
      RowResult e xs ys i u (rowPairs x todo) := by
  induction todo generalizing j s with
  | nil =>
    exact ⟨s,0,Steps.refl _,Nat.zero_le _,h.toOuter,hp.trans (if_pos rfl)⟩
  | cons y todo ih =>
    have hy : ys[j]? = some y := by
      rw [← List.head?_drop,remaining];rfl
    have hj : j < ys.length := (List.getElem?_eq_some_iff.mp hy).choose
    obtain ⟨v,b,hv,pv,gv,mv,hb,rv,hyv⟩ :=
      right_load (hp.trans (if_neg (List.cons_ne_nil _ _))) h hy
    have get {u : MachineState} {z : VT} {c : ℕ} (hm : u.mem = s.mem)
        (hz : (KeyRoot.stored s c).Holds z.val) : (KeyRoot.stored u c).Holds z.val := by
      simpa only [KeyRoot.stored,MachineState.getMem,hm] using hz
    obtain ⟨w,hw,gw,rw',mw,pw⟩ := compare_load (x:=x) (y:=y) pv gv ha hb rv
      (get (z:=x) mv hx) (get (z:=y) mv hyv)
    have mm := mw.trans mv
    rw [rowPairs,List.filter_cons]
    by_cases hit : agree 19 x.val y.val = true
    · rw [if_pos hit,List.map_cons]
      obtain ⟨u,hu,eu⟩ := equality (x:=x) (y:=y) (pw.trans (if_pos hit)) gw ha hb hn rw'
        (get (z:=x) mm hx) (get (z:=y) mm hyv)
      exact ⟨_,_,(hv.trans hw).trans hu,by rw [List.length_cons];omega,eu⟩
    · rw [if_neg hit]
      obtain ⟨u,hu,gu,mu,pu⟩ := advance_right (pw.trans (if_neg hit)) gw hj
      have rest : ys.drop (j+1) = todo := by
        rw [← List.drop_drop,remaining];rfl
      have pc : u.pc = (if todo = [] then 0x25a8 else 0x24ec) := by
        have len := congrArg List.length rest
        rw [List.length_drop] at len
        rw [pu]
        split <;> split <;> first | rfl | (simp_all only [← List.length_eq_zero_iff,List.length_nil];omega)
      obtain ⟨r,k,hr,hk,er⟩ := ih pc gu (get (z:=x) (mu.trans mm) hx) rest
      exact ⟨_,_,((hv.trans hw).trans hu).trans hr,by rw [List.length_cons];omega,er⟩

theorem left_load {e s : MachineState} {xs ys : List VT} {i : ℕ} {x : VT}
    (hp : s.pc = 0x24a0) (h : Outer e s xs ys i)
    (len : s.getReg .x10 = word ys.length)
    (hx : xs[i]? = some x) :
    ∃ u a, Steps keygenImage s 17 17 u ∧ u.pc = 0x24ec ∧ Inner e u xs ys i 0 a ∧
      0 < a ∧ a < 160000 ∧ (KeyRoot.stored u a).Holds x.val := by
  obtain ⟨a,ha,hb,stored,ok,val⟩ := h.tables.left.data _ _ hx
  let v := brLAddrRun.res.toState s
  have slot : s.getReg .x8 + 0xffffffffffffff88#64 = 16776584 := by rw [h.fp];rfl
  have row : s.getMem (s.getReg .x8 + 0xffffffffffffff88#64) + 40#64 = rowAddr 2 5 := by
    rw [slot,h.tables.ptr];rfl
  have ob : brLAddrRun.res.obligs s := by
    simp only [Result.obligs,brLAddrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,slot,h.tables.ptr];decide
  have ptr : v.getReg .x11 = word Batch.cleanBase +
      (((s.getMem (rowAddr 2 5) >>> 1) + word i) <<< 2) := by
    change s.getReg .x25 + (((s.getMem (s.getMem (s.getReg .x8 + 0xffffffffffffff88#64)
      + 40#64) >>> 1) + s.getReg .x24) <<< 2) = _
    rw [h.cells,row,h.index]
  have st := symRun_sound brLAddrRun brLAddr_at s hp ob
  have hf : fetch keygenImage v = some (.base (.LWU .x18 .x11 0)) :=
    CodeAt.fetch_at brLeft_at 6 0x0005e903#32 rfl v rfl
  have sw := lwu_step hf ptr ok
  let w := (v.setReg .x18 (word a)).setPC 0x24bc
  have sw' : Steps keygenImage v 1 1 w := by
    rw [show (v.getWord32 (word Batch.cleanBase +
      (((s.getMem (rowAddr 2 5) >>> 1) + word i) <<< 2))).zeroExtend 64 = word a from val] at sw
    exact sw
  let u := brHoldRun.res.toState w
  have su := symRun_sound brHoldRun brHold_at w rfl (by trivial)
  refine ⟨u,a,(st.trans sw').trans su,rfl,
    ⟨⟨h.frame.move rfl (fun _ _ => rfl),h.tables.move rfl,h.fp,h.root,h.row,h.right,
      h.index,h.cells,h.values,h.one⟩,rfl,?_,rfl,len⟩,ha,hb,stored⟩
  change s.getReg .x26 + ((word a <<< 5) - (word a <<< 3)) = _
  rw [h.values,val_index]

theorem right_start {e s : MachineState} {xs ys : List VT} {i : ℕ} {x : VT}
    (hp : s.pc = 0x2498) (h : Outer e s xs ys i) (hx : xs[i]? = some x) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 18*ys.length+53 ∧
      RowResult e xs ys i u (rowPairs x ys) := by
  let v := brRepeatRun.res.toState s
  have row : s.getReg .x22 + 88#64 = rowAddr 3 11 := by rw [h.right];rfl
  have ob : brRepeatRun.res.obligs s := by
    simp only [Result.obligs,brRepeatRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row]
    decide
  have sv := symRun_sound brRepeatRun brRepeat_at s hp ob
  have hd : Outer e v xs ys i :=
    ⟨h.frame.move rfl (fun _ _ => rfl),h.tables.move rfl,h.fp,h.root,h.row,h.right,
      h.index,h.cells,h.values,h.one⟩
  have hc : v.getReg .x10 = word ys.length :=
    (congrArg s.getMem row).trans h.tables.right.count
  have pc : v.pc = if ys = [] then 0x25a8 else 0x24a0 := by
    change (if v.getReg .x10 == 0#64 then 0x25a8#64 else 0x24a0#64) = _
    have hb := h.tables.right.bound
    have he : (word ys.length == 0#64) = true ↔ ys = [] := by
      rw [beq_iff_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero,
        ← List.length_eq_zero_iff];omega
    simp only [hc,he];rfl
  by_cases empty : ys = []
  · subst ys
    exact ⟨_,_,sv,by decide,hd,pc.trans (if_pos rfl)⟩
  obtain ⟨w,a,sw,pw,hw,ha,hb,st⟩ := left_load (pc.trans (if_neg empty)) hd hc hx
  obtain ⟨u,k,sk,hk,hu⟩ := rowhead (x:=x) hb (ne_of_gt ha) ys
    (pw.trans (if_neg empty).symm) hw st rfl
  exact ⟨_,2+17+k,(sv.trans sw).trans sk,by omega,hu⟩

theorem next_left {e s : MachineState} {xs ys : List VT} {i : ℕ}
    (hp : s.pc = 0x25a8) (h : Outer e s xs ys i) (hi : i < xs.length) :
    ∃ u, Steps keygenImage s 7 7 u ∧ Outer e u xs ys (i+1) ∧
      u.pc = (if i+1 < xs.length then 0x2498 else 0x25c4) := by
  let v := brAdvanceRun.res.toState s
  have slot : s.getReg .x8 + 0xffffffffffffff88#64 = 16776584 := by rw [h.fp];rfl
  have row : s.getReg .x19 + 88#64 = rowAddr 1 11 := by rw [h.row];rfl
  have obs : brAdvanceRun.res.obligs s := by
    simp only [Result.obligs,brAdvanceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      slot,h.row];decide
  have sv := symRun_sound brAdvanceRun brAdvance_at s hp obs
  have pc : v.pc = 0x25b8 := by
    change (if s.getMem (s.getReg .x19 + 88#64) == s.getMem (s.getReg .x19)
      then 0x25c4#64 else 0x25b8#64) = _
    rw [row,h.row,h.tables.used,h.tables.cap];rfl
  have left : v.getReg .x12 = rowAddr 2 0 := (congrArg s.getMem slot).trans h.tables.ptr
  have endaddr : v.getReg .x12 + 88#64 = rowAddr 2 11 := by rw [left];rfl
  let u := brEndRun.res.toState v
  have obe : brEndRun.res.obligs v := by
    simp only [Result.obligs,brEndRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,endaddr]
    decide
  have su := symRun_sound brEndRun brEnd_at _ pc obe
  have hj : u.getReg .x24 = word (i+1) := by
    change s.getReg .x24 + 1#64 = _
    rw [h.index];exact bv_ofNat_add _ _
  refine ⟨u,sv.trans su,
    ⟨h.frame.move rfl (fun _ _ => rfl),h.tables.move rfl,h.fp,h.root,h.row,h.right,
      hj,h.cells,h.values,h.one⟩,?_⟩
  change (if (u.getReg .x24).ult (s.getMem (v.getReg .x12 + 88#64))
    then 0x2498#64 else 0x25c4#64) = _
  have hl := h.tables.left.bound
  have lt := index_lt (i:=i+1) (j:=xs.length) (by omega) (by omega)
  rw [hj,endaddr,h.tables.left.count]
  simp only [lt];rfl

theorem empty {e s : MachineState}
    (hp : s.pc = 0x25c4) (h : Frame e s) (root : s.getReg .x9 = 1) :
    ∃ u, Steps keygenImage s 19 19 u ∧ BatchEnd u none := by
  let v := brLeaveRun.res.toState s
  have sv := symRun_sound brLeaveRun brLeave_at s hp (by trivial)
  have pv : v.pc = 0x26e4 := by
    change (if s.getReg .x9 == 1#64 then 0x26e4#64 else 0x25cc#64) = _
    rw [root];rfl
  obtain ⟨u,hu,eu⟩ := no_pair pv (h.move rfl (fun _ _ => rfl))
  exact ⟨_,sv.trans hu,eu⟩

def scanCost (n m : ℕ) := (18*m+60)*n+19

theorem scan {e s : MachineState} {xs ys : List VT} {i : ℕ} (todo : List VT)
    (hp : s.pc = if todo = [] then 0x25c4 else 0x2498)
    (h : Outer e s xs ys i) (remaining : xs.drop i = todo) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ scanCost todo.length ys.length ∧
      BatchEnd u (pairs 19 todo ys).head? := by
  induction todo generalizing i s with
  | nil =>
    obtain ⟨u,k,hk⟩ := empty (hp.trans (if_pos rfl)) h.frame h.root
    exact ⟨_,_,k,by simp [scanCost],hk⟩
  | cons x todo ih =>
    have hx : xs[i]? = some x := by rw [← List.head?_drop,remaining];rfl
    have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hx).choose
    obtain ⟨v,k,hv,hk,res⟩ := right_start (hp.trans (if_neg (List.cons_ne_nil _ _))) h hx
    have eq : pairs 19 (x::todo) ys = rowPairs x ys ++ pairs 19 todo ys := rfl
    rw [eq]
    cases he : rowPairs x ys with
    | cons p ps =>
      rw [he] at res
      refine ⟨_,_,hv,?_,res⟩
      rw [scanCost,List.length_cons,Nat.mul_succ]
      omega
    | nil =>
      rw [he] at res
      obtain ⟨u,hu,hg,pu⟩ := next_left res.2 res.1 hi
      have rest : xs.drop (i+1) = todo := by rw [← List.drop_drop,remaining];rfl
      have pc : u.pc = (if todo = [] then 0x25c4 else 0x2498) := by
        have len := congrArg List.length rest
        rw [List.length_drop] at len
        rw [pu]
        split <;> split <;> first | rfl | (simp_all only [← List.length_eq_zero_iff,List.length_nil];omega)
      obtain ⟨w,l,hw,hl,ew⟩ := ih pc hg rest
      refine ⟨_,_,(hv.trans hu).trans hw,?_,ew⟩
      rw [scanCost,List.length_cons,Nat.mul_succ]
      unfold scanCost at hl
      omega

/-- Concrete clean lists shared between the child batch calls and the root.
The index bounds and stored node equations are per occurrence. -/
structure ListView (s : MachineState) (t m : ℕ) (ids : List ℕ) (xs : List VT) : Prop where
  len : ids.length = xs.length
  bound : m+ids.length ≤ 86000
  mid : s.getMem (rowAddr t 5) >>> 1 = word m
  count : s.getMem (rowAddr t 11) = word ids.length
  segment : Batch.Segment s Batch.cleanBase m ids
  nodes : ∀ k (hk : k < ids.length) x, xs[k]? = some x →
    0 < ids[k] ∧ ids[k] < 160000 ∧ (KeyRoot.stored s ids[k]).Holds x.val

def spill (s : MachineState) := s.setMem 16776584 (rowAddr 2 0)

theorem spill_below (s : MachineState) (q : Word) (h : q.toNat < 16776584) :
    (spill s).getMem q = s.getMem q := by
  apply MachineState.getMem_setMem_ne
  intro he
  subst q
  exact absurd h (by decide)

theorem ListView.side {s : MachineState} {t m : ℕ} {ids : List ℕ} {xs : List VT}
    (h : ListView s t m ids xs) (ht : t < 1024) : Side (spill s) t xs := by
  have hl := h.len
  have hb := h.bound
  refine ⟨?_,by omega,?_⟩
  · rw [spill_below _ _ (by rw [row_nat ht (by decide : 11 < 14)];omega),h.count,hl]
  intro k x he
  have hk : k < ids.length := by
    rw [hl];exact (List.getElem?_eq_some_iff.mp he).choose
  obtain ⟨hn,hi,hv⟩ := h.nodes k hk _ he
  refine ⟨ids[k],hn,hi,?_,?_,?_⟩
  · rw [KeyRoot.stored,spill_below _ _ (by rw [value_nat hi];omega),
      spill_below _ _ (by rw [second_nat hi];omega)]
    exact hv
  all_goals
    rw [spill_below _ _ (by rw [row_nat ht (by decide : 5 < 14)];omega),h.mid,
      show word m + word k = word (m+k) from bv_ofNat_add _ _,index_shift]
  · exact ptr32_valid Batch.cleanRoom (by omega)
  · have hm : Stable s (spill s) 16776584 16776592 := by
      intro q hq
      apply MachineState.getMem_setMem_ne
      intro he'
      subst q
      exact absurd hq (by decide)
    rw [hm.read32 Batch.cleanRoom (by omega) (by decide),h.segment k hk,
      BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
    omega

structure Ready (e s : MachineState) (xs ys : List VT) : Prop where
  frame : Frame e s
  tables : Tables (spill s) xs ys
  pc : s.pc = 0x2390
  fp : s.getReg .x8 = 16776704
  root : s.getReg .x9 = 1
  right : s.getReg .x18 = 3
  row : s.getReg .x19 = rowAddr 1 0
  start : s.getReg .x22 = 1246360

structure Begin (e s : MachineState) (xs ys : List VT) : Prop where
  frame : Frame e s
  tables : Tables s xs ys
  pc : s.pc = 0x2478
  fp : s.getReg .x8 = 16776704
  root : s.getReg .x9 = 1
  left : s.getReg .x16 = rowAddr 2 0
  row : s.getReg .x19 = rowAddr 1 0
  right : s.getReg .x22 = rowAddr 3 0

theorem start {e s : MachineState} {xs ys : List VT} (h : Ready e s xs ys) :
    ∃ u, Steps keygenImage s 18 18 u ∧ Begin e u xs ys := by
  let v := brAtRun.res.toState s
  have hv := symRun_sound brAtRun brAt_at _ h.pc (by trivial)
  have pv : v.pc = 0x23c0 := by
    change (if s.getReg .x9 != 1#64 then 0x2460#64 else 0x23c0#64) = _
    rw [h.root];rfl
  have mode : s.getByte 82048 = 1 := by
    have hm := h.tables.mode
    rw [MachineState.getByte,spill_below _ _ (by decide)] at hm
    exact hm
  let w := brFlagRun.res.toState v
  have hw := symRun_sound brFlagRun brFlag_at v pv (by
    simp only [Result.obligs,brFlagRun.res,Oblig.all])
  have pw : w.pc = 0x2460 := by
    change (if ((s.getByte 82048).zeroExtend 64 &&& 1#64) != 0#64 then
      0x2460#64 else 0x23d0#64) = _
    rw [mode];rfl
  have left : w.getReg .x16 = rowAddr 2 0 := by
    change s.getReg .x22 + ((s.getReg .x9 <<< 8) - (s.getReg .x9 <<< 5)) = _
    rw [h.start,h.root];rfl
  have right : w.getReg .x22 = rowAddr 3 0 := by
    change s.getReg .x22 + ((s.getReg .x18 <<< 7) - (s.getReg .x18 <<< 4)) = _
    rw [h.start,h.right];rfl
  have fp : w.getReg .x8 = 16776704 := h.fp
  let u := brSaveRun.res.toState w
  have hu := symRun_sound brSaveRun brSave_at w pw (by
    simp only [Result.obligs,brSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
    decide)
  have mem : u.mem = (spill s).mem := by
    funext q
    change u.getMem q = (spill s).getMem q
    simp only [u,Result.toState,SymState.toState_getMem,brSaveRun.res,memEval,Addr.eval,
      E.eval,fp,left]
    change (if q = (16776584:Word) then rowAddr 2 0 else s.getMem q) = _
    by_cases eq : q = 16776584
    · rw [if_pos eq,eq,spill,MachineState.getMem_setMem_eq]
    · rw [if_neg eq,spill,MachineState.getMem_setMem_ne eq]
  have same (q : Word) (hq : 16776600 ≤ q.toNat) : u.getMem q = s.getMem q := by
    exact (congrFun mem q).trans (MachineState.getMem_setMem_ne (by
      intro eq;subst q;exact absurd hq (by decide)))
  refine ⟨u,(hv.trans hw).trans hu,
    h.frame.move rfl same,h.tables.move mem,?_,h.fp,h.root,left,h.row,right⟩
  change (if s.getReg .x9 == 1#64 then 0x2478#64 else 0x2468#64) = _
  rw [h.root];rfl

theorem result {e s : MachineState} {xs ys : List VT} (h : Ready e s xs ys) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 26 + scanCost xs.length ys.length ∧
      BatchEnd u (pairs 19 xs ys).head? := by
  obtain ⟨v,hv,b⟩ := start h
  let w := brCountRun.res.toState v
  have row : v.getReg .x16 + 88#64 = rowAddr 2 11 := by rw [b.left];rfl
  have hw := symRun_sound brCountRun brCount_at v b.pc (by
    simp only [Result.obligs,brCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row]
    decide)
  have pc : w.pc = if xs = [] then 0x25c4 else 0x2480 := by
    change (if v.getMem (v.getReg .x16 + 88#64) == 0#64 then 0x25c4#64 else 0x2480#64) = _
    have hb := b.tables.left.bound
    have he : (word xs.length == 0#64) = true ↔ xs = [] := by
      rw [beq_iff_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero,
        ← List.length_eq_zero_iff];omega
    simp only [row,b.tables.left.count,he];rfl
  by_cases hx : xs = []
  · subst xs
    obtain ⟨u,hu,done⟩ := empty (pc.trans (if_pos rfl))
      (b.frame.move rfl (fun _ _ => rfl)) b.root
    exact ⟨_,39,(hv.trans hw).trans hu,by simp [scanCost],done⟩
  let u := brInitialRun.res.toState w
  have hu := symRun_sound brInitialRun brInitial_at w (pc.trans (if_neg hx)) (by trivial)
  have ho : Outer e u xs ys 0 := ⟨b.frame.move rfl (fun _ _ => rfl),b.tables.move rfl,
    b.fp,b.root,b.row,b.right,rfl,rfl,rfl,rfl⟩
  have pp : u.pc = (if xs = [] then 0x25c4 else 0x2498) := by rw [if_neg hx];rfl
  obtain ⟨out,k,st,hk,done⟩ := scan xs pp ho rfl
  exact ⟨_,26+k,((hv.trans hw).trans hu).trans st,by omega,done⟩

/-- Registers and saved memory live across both recursive batch calls. -/
structure Caller (e s : MachineState) : Prop where
  frame : Frame e s
  fp : s.getReg .x8 = 16776704
  root : s.getReg .x9 = 1
  right : s.getReg .x18 = 3
  row : s.getReg .x19 = rowAddr 1 0
  start : s.getReg .x22 = 1246360

theorem Caller.move {e s u : MachineState} (h : Caller e s)
    (sp : u.getReg .x2 = s.getReg .x2)
    (hg : ∀ r ∈ Batch.callee, u.getReg r = s.getReg r)
    (hm : ∀ q : Word, 16776600 ≤ q.toNat → u.getMem q = s.getMem q) :
    Caller e u :=
  ⟨h.frame.move sp hm,(hg _ (by decide)).trans h.fp,(hg _ (by decide)).trans h.root,
    (hg _ (by decide)).trans h.right,(hg _ (by decide)).trans h.row,
    (hg _ (by decide)).trans h.start⟩

structure Left (e u : MachineState) : Prop extends Caller e u where
  call : Batch.Call u 2 0x2384
  mem : Stable e u 16776592 16776704

theorem push {s : MachineState} (h : BatchStart s) (hk : s.getMem (rowAddr 1 4) = 0) :
    ∃ u, Steps keygenImage s 31 31 u ∧ Left s u := by
  have hsp : s.getReg .x2 = cell base 16 := h.saved.sp
  obtain ⟨st,pv,sp,fp,g,sv,m⟩ := Batch.push_steps h.pc hsp room_base
  have arg : (Batch.pushed s).getReg .x10 = word 1 := (g _ (by decide)).trans h.tree
  obtain ⟨v,hv,b⟩ := Batch.setup_steps pv arg (by decide)
  have pc : v.pc = 0x2370 := by
    rw [b.pc,m (rowAddr 1 4) (by decide),hk];rfl
  have vf : v.getReg .x8 = cell base 16 := (b.regs _ (by decide)).trans fp
  obtain ⟨u,hu,call,right,hm,hg⟩ := Batch.left_steps pc vf b.tree room_base
  have mv : Stable s v 16776600 16776704 := Insert.stable_move m b.mem
  have hold (q : Word) (hq : q.toNat ≠ 16776592) : u.getMem q = v.getMem q := by
    exact (congrFun hm q).trans (MachineState.getMem_setMem_ne (by
      intro he;subst q;exact hq rfl))
  have saved : Batch.Saved s u base := by
    apply sv.move room_base
    intro q he
    change 16776600 ≤ q.toNat at he
    exact (hold q (by omega)).trans (congrFun b.mem q)
  have out : Stable s u 16776592 16776704 :=
    fun q hq => (hold _ (by omega)).trans (mv q (by omega))
  refine ⟨u,(st.trans hv).trans hu,⟨⟨h.saved,h.link,?_,saved,fun q hq => out q (Or.inr hq)⟩,
    (hg _ (by decide)).trans vf,(hg _ (by decide)).trans b.tree,right,
    (hg _ (by decide)).trans b.row,(hg _ (by decide)).trans b.table⟩,call,out⟩
  exact (hg _ (by decide)).trans ((b.regs _ (by decide)).trans sp)

structure Back (s u : MachineState) : Prop extends Batch.Returned s u where
  mem : ∀ q : Word, 16776600 ≤ q.toNat → u.getMem q = s.getMem q

theorem right_call {e s v : MachineState} (h : Left e s) (hb : Back s v) :
    ∃ u, Steps keygenImage v 3 3 u ∧ Caller e u ∧ Batch.Call u 3 0x2390 ∧ u.mem = v.mem := by
  have hv := h.toCaller.move hb.sp hb.saved hb.mem
  obtain ⟨u,st,hc,hg,hm⟩ := Batch.right_steps (t:=1) (hb.pc.trans h.call.link) hv.right
  refine ⟨u,st,hv.move (hg _ (by decide)) ?_ (fun q _ => congrFun hm q),hc,hm⟩
  intro r hr
  apply hg
  cases r <;> first | decide | simp [Batch.callee] at hr

def Listed (s : MachineState) (t : ℕ) (xs : List VT) :=
  ∃ m ids, ListView s t m ids xs

structure Outputs (s : MachineState) (xs ys : List VT) : Prop where
  left : Listed s 2 xs
  right : Listed s 3 ys
  mask : s.getMem (rowAddr 1 1) = word (2^19-1)
  cap : s.getMem (rowAddr 1 0) = 1
  used : s.getMem (rowAddr 1 11) = 0
  mode : s.getByte 82048 = 1

theorem Outputs.tables {s : MachineState} {xs ys : List VT} (h : Outputs s xs ys) :
    Tables (spill s) xs ys := by
  obtain ⟨_,_,l⟩ := h.left
  obtain ⟨_,_,r⟩ := h.right
  refine ⟨l.side (by decide),r.side (by decide),
    (spill_below _ _ (by decide)).trans h.mask,
    (spill_below _ _ (by decide)).trans h.cap,
    (spill_below _ _ (by decide)).trans h.used,?_,MachineState.getMem_setMem_eq⟩
  rw [MachineState.getByte,spill_below _ _ (by decide)]
  exact h.mode

theorem after_right {e s u : MachineState} {xs ys : List VT} {r : ℕ}
    (h : Caller e s) (hc : Batch.Call s 3 0x2390) (hb : Back s u)
    (out : Outputs u xs ys) (fee : 26 + scanCost xs.length ys.length ≤ r) :
    Reserves keygenImage u (pure (pairs 19 xs ys).head?) r (fun v z _ => BatchEnd v z) := by
  have hv := h.move hb.sp hb.saved hb.mem
  have ready : Ready e u xs ys :=
    ⟨hv.frame,out.tables,hb.pc.trans hc.link,hv.fp,hv.root,hv.right,hv.row,hv.start⟩
  obtain ⟨v,k,st,hk,done⟩ := result ready
  have post : Reserves keygenImage v (pure (pairs 19 xs ys).head?) (r-k)
      (fun w z _ => BatchEnd w z) := Reserves.pure_result _ done
  have hg := Reserves.prefix_steps st post le_rfl le_rfl
  rw [Nat.add_sub_of_le (hk.trans fee)] at hg
  exact hg

open S2769 (Half batchM)

abbrev Rows := List Node × List VT

/-- The two recursive calls share the same remaining budget. No bound
maximized separately over the two child histories is needed. -/
structure Children (e : MachineState) (xs : List Leaf) (h : Half) (d : ℕ) where
  carry : MachineState → Rows → ℕ → Prop
  kind : e.getMem (rowAddr 1 4) = 0
  room : 31 ≤ d
  left : ∀ u, Left e u →
    Reserves keygenImage u (batchM (ctx xs) (subTree 0) 8 0 h.l) (d-31)
      (fun v L r => Back u v ∧ 3 ≤ r ∧ carry v L r)
  right : ∀ v L r u, carry v L r → 3 ≤ r →
    Caller e u → Batch.Call u 3 0x2390 → u.mem = v.mem →
    Reserves keygenImage u (batchM (ctx xs) (subTree 1) 8 1 h.r) (r-3)
      (fun w R k => Back u w ∧ Outputs w L.2 R.2 ∧ 26 + scanCost L.2.length R.2.length ≤ k)

theorem root {e : MachineState} {xs : List Leaf} {h : Half} {d : ℕ}
    (entry : BatchStart e) (b : Children e xs h d) :
    Within keygenImage e (batchTop xs h) d BatchEnd := by
  obtain ⟨u,st,hu⟩ := push entry b.kind
  have hleft := Reserves.prefix_steps st (b.left u hu) le_rfl le_rfl
  rw [Nat.add_sub_of_le b.room] at hleft
  unfold batchTop
  suffices hs : Reserves keygenImage e (batchTop xs h) d (fun v z _ => BatchEnd v z) from
    hs.finish (fun _ _ _ h => h)
  unfold batchTop
  refine hleft.bind ?_
  rintro v L r ⟨hv,hfee,hcarry⟩
  obtain ⟨s,sv,hs,call,hm⟩ := right_call hu hv
  have hright := Reserves.prefix_steps sv (b.right v L r s hcarry hfee hs call hm) le_rfl le_rfl
  rw [Nat.add_sub_of_le hfee] at hright
  refine hright.bind ?_
  rintro w R k ⟨hw,out,cost⟩
  exact after_right hs call hw out cost

theorem shared {R : Reserve}
    (children : ∀ s xs h d, R s xs h d → h.q = [] → BatchStart (toBatch s) →
      Nonempty (Children (toBatch s) xs h d)) : SharedBatch R := by
  intro s xs h d reserve empty entry
  obtain ⟨b⟩ := children s xs h d reserve empty entry
  exact root entry b

end BatchRoot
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
namespace BatchJoin
open Init (word rowAddr row_valid row_offset row_nat)
open S2769 (VT pairs agree)
open Batch
set_option maxHeartbeats 1200000

/-- 2 instructions, 2 ordinary cycles. -/
def cjInitCode : List (BitVec 32) := [
  0x0589b503#32, 0x28050263#32]

shrincs_block cjInitRun := symRun {noAlias := true} cjInitCode 0x25cc#64 2

theorem cjInit_at : CodeAt keygenImage 0x25cc#64 cjInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def cjSetupCode : List (BitVec 32) := [
  0x00000593#32, 0xf9043883#32, 0x00289693#32, 0x007e2637#32, 0xd6860613#32,
  0x00d606b3#32, 0x00592737#32, 0x0a870713#32, 0x0bc0006f#32]

shrincs_block cjSetupRun := symRun {noAlias := true} cjSetupCode 0x25d4#64 9

theorem cjSetup_at : CodeAt keygenImage 0x25d4#64 cjSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def cjNextCode : List (BitVec 32) := [
  0xfff50513#32, 0x00468693#32, 0x1a050663#32]

shrincs_block cjNextRun := symRun {noAlias := true} cjNextCode 0x26a4#64 3

theorem cjNext_at : CodeAt keygenImage 0x26a4#64 cjNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cjIdCode : List (BitVec 32) := [
  0x0006e783#32]

shrincs_block cjIdRun := symRun {noAlias := true} cjIdCode 0x26b0#64 1

theorem cjId_at : CodeAt keygenImage 0x26b0#64 cjIdCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cjAddCode : List (BitVec 32) := [
  0x00f70833#32]

shrincs_block cjAddRun := symRun {noAlias := true} cjAddCode 0x26b4#64 1

theorem cjAdd_at : CodeAt keygenImage 0x26b4#64 cjAddCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cjFlagCode : List (BitVec 32) := [
  0x00084803#32]

shrincs_block cjFlagRun := symRun {noAlias := true} cjFlagCode 0x26b8#64 1

theorem cjFlag_at : CodeAt keygenImage 0x26b8#64 cjFlagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cjSkipCode : List (BitVec 32) := [
  0xfe0814e3#32]

shrincs_block cjSkipRun := symRun {noAlias := true} cjSkipCode 0x26bc#64 1

theorem cjSkip_at : CodeAt keygenImage 0x26bc#64 cjSkipCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def cjAddrCode : List (BitVec 32) := [
  0x01158833#32, 0x00158593#32, 0x00281813#32, 0x01060833#32]

shrincs_block cjAddrRun := symRun {noAlias := true} cjAddrCode 0x26c0#64 4

theorem cjAddr_at : CodeAt keygenImage 0x26c0#64 cjAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cjWriteCode : List (BitVec 32) := [
  0x00f82023#32]

shrincs_block cjWriteRun := symRun {noAlias := true} cjWriteCode 0x26d0#64 1

theorem cjWrite_at : CodeAt keygenImage 0x26d0#64 cjWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cjJumpCode : List (BitVec 32) := [
  0xfd1ff06f#32]

shrincs_block cjJumpRun := symRun {noAlias := true} cjJumpCode 0x26d4#64 1

theorem cjJump_at : CodeAt keygenImage 0x26d4#64 cjJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cjZeroCode : List (BitVec 32) := [
  0x00000593#32]

shrincs_block cjZeroRun := symRun {noAlias := true} cjZeroCode 0x2854#64 1

theorem cjZero_at : CodeAt keygenImage 0x2854#64 cjZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def cjEndCode : List (BitVec 32) := [
  0x00000513#32, 0x04b9bc23#32]

shrincs_block cjEndRun := symRun {noAlias := true} cjEndCode 0x2858#64 2

theorem cjEnd_at : CodeAt keygenImage 0x2858#64 cjEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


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

private theorem zero_extend_test (b : BitVec 8) : b.zeroExtend 64 = 0#64 ↔ b = 0#8 := by
  rw [BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_zero,
    BitVec.toNat_eq,BitVec.toNat_zero]
  have h := b.isLt
  omega


structure Cursor (s : MachineState) (p : Word) (t m k d n : ℕ) : Prop where
  sp : s.getReg .x2 = p
  row : s.getReg .x19 = rowAddr t 0
  todo : s.getReg .x10 = word n
  taken : s.getReg .x11 = word k
  base : s.getReg .x12 = word cleanBase
  src : s.getReg .x13 = ptr32 cleanBase (m+d)
  flags : s.getReg .x14 = word 5841064
  start : s.getReg .x17 = word m

theorem test {s : MachineState} {p : Word} {t m k d n i : ℕ}
    (hp : s.pc = 0x26b0) (h : Cursor s p t m k d n)
    (hd : m+d < 86000) (hi : i < 160000)
    (hv : s.getWord32 (ptr32 cleanBase (m+d)) = BitVec.ofNat 32 i) :
    ∃ u, Steps keygenImage s 4 4 u ∧
      u.pc = (if usable s i then 0x26c0 else 0x26a4) ∧
      Cursor u p t m k d n ∧ u.getReg .x15 = word i ∧ u.mem = s.mem := by
  let v := (s.setReg .x15 (word i)).setPC 0x26b4
  have hf : fetch keygenImage s = some (.base (.LWU .x15 .x13 0)) :=
    CodeAt.fetch_at cjId_at 0 0x0006e783#32 rfl s hp
  have hs : Steps keygenImage s 1 1 v := by
    have a := lwu_step hf h.src (ptr32_valid cleanRoom hd)
    have he : (BitVec.ofNat 32 i).zeroExtend 64 = word i := by
      rw [BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
      omega
    rw [hv,he,hp] at a
    exact a
  let w := cjAddRun.res.toState v
  have ha := symRun_sound cjAddRun cjAdd_at v rfl (by trivial)
  have addr : w.getReg .x16 + signExtend12 0 = Seen.flag i := by
    change s.getReg .x14 + word i + (0 : Word) = _
    rw [h.flags,add_zero]
    rfl
  have hf' : fetch keygenImage w = some (.base (.LBU .x16 .x16 0)) :=
    CodeAt.fetch_at cjFlag_at 0 0x00084803#32 rfl w rfl
  have hstep := Steps.of_lbu hf' (by rw [addr];exact Seen.valid_flag hi)
  rw [addr] at hstep
  let b := s.getByte (Seen.flag i)
  let z := (w.setReg .x16 (b.zeroExtend 64)).setPC 0x26bc
  have hz : Steps keygenImage w 1 1 z := hstep
  have hr := symRun_sound cjSkipRun cjSkip_at z rfl (by trivial)
  refine ⟨_,hs.trans (ha.trans (hz.trans hr)),?_,
    ⟨h.sp,h.row,h.todo,h.taken,h.base,h.src,h.flags,h.start⟩,rfl,rfl⟩
  change (if b.zeroExtend 64 != 0#64 then 0x26a4#64 else 0x26c0#64) = _
  simp only [usable,keepId,decide_eq_true_eq]
  by_cases he : b = 0#8
  · rw [if_pos (show s.getByte (Seen.flag i) = 0#8 from he),(zero_extend_test b).mpr he];rfl
  · have hn : (b.zeroExtend 64 != 0#64) = true :=
      bne_iff_ne.mpr (fun g => he ((zero_extend_test b).mp g))
    rw [if_neg (show ¬ s.getByte (Seen.flag i) = 0#8 from he),hn];rfl

theorem copy {s : MachineState} {p : Word} {t m k d n i : ℕ}
    (hp : s.pc = 0x26c0) (h : Cursor s p t m k d n)
    (hk : m+k < 86000) (hi : s.getReg .x15 = word i) :
    ∃ u, Steps keygenImage s 6 6 u ∧ u.pc = 0x26a4 ∧
      Cursor u p t m (k+1) d n ∧
      u.mem = (s.setWord32 (ptr32 cleanBase (m+k)) (BitVec.ofNat 32 i)).mem := by
  let v := cjAddrRun.res.toState s
  have ha := symRun_sound cjAddrRun cjAddr_at s hp (by trivial)
  have addr : v.getReg .x16 + signExtend12 0 = ptr32 cleanBase (m+k) := by
    change s.getReg .x12 + ((s.getReg .x11 + s.getReg .x17) <<< 2) + (0 : Word) = _
    rw [h.base,h.taken,h.start,add_zero,add_comm (word k),add_word,add_comm,ptr_word]
  have hf : fetch keygenImage v = some (.base (.SW .x16 .x15 0)) :=
    CodeAt.fetch_at cjWrite_at 0 0x00f82023#32 rfl v rfl
  have hw := sw_step hf addr (show v.getReg .x15 = word i from hi) (ptr32_valid cleanRoom hk)
  rw [trunc_word] at hw
  let w := (v.setWord32 (ptr32 cleanBase (m+k)) (BitVec.ofNat 32 i)).setPC 0x26d4
  have hj := symRun_sound cjJumpRun cjJump_at w rfl (by trivial)
  refine ⟨_,ha.trans (hw.trans hj),rfl,⟨h.sp,h.row,h.todo,?_,h.base,h.src,h.flags,h.start⟩,rfl⟩
  change s.getReg .x11 + word 1 = _
  rw [h.taken,add_word]

theorem next {s : MachineState} {p : Word} {t m k d n : ℕ}
    (hp : s.pc = 0x26a4) (h : Cursor s p t m k d (n+1)) (hn : n < 86000) :
    ∃ u, Steps keygenImage s 3 3 u ∧ u.pc = (if n = 0 then 0x2858 else 0x26b0) ∧
      Cursor u p t m k (d+1) n ∧ u.mem = s.mem := by
  have hr := symRun_sound cjNextRun cjNext_at s hp (by trivial)
  have sub : s.getReg .x10 + 0xffffffffffffffff#64 = word n := by
    rw [h.todo,← add_word]
    simp only [add_assoc,show word 1 + 0xffffffffffffffff#64 = (0:Word) by decide,add_zero]
  refine ⟨_,hr,?_,⟨h.sp,h.row,sub,h.taken,h.base,?_,h.flags,h.start⟩,rfl⟩
  · simp only [Result.toState,cjNextRun.res,SymState.toState, E.eval, BinOp.eval]
    have he : word n = 0#64 ↔ n = 0 := by
      rw [BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero];omega
    simp only [sub,CmpOp.eval,beq_iff_eq,he]
    rfl
  · change s.getReg .x13 + 4#64 = _
    rw [h.src,ptr_succ,Nat.add_assoc]




open Search.Insert

/-- Cells before and after this row can share a doubleword with its endpoints. -/
structure Kept (s u : MachineState) (m stop : ℕ) : Prop where
  stable : Stable s u cleanBase (cleanBase + 4*86000)
  other : ∀ j, j < 86000 → (j < m ∨ stop ≤ j) →
    u.getWord32 (ptr32 cleanBase j) = s.getWord32 (ptr32 cleanBase j)

theorem Kept.same {s u : MachineState} {m stop : ℕ} (hm : u.mem = s.mem) :
    Kept s u m stop := by
  constructor
  · intro q _
    simp only [MachineState.getMem,hm]
  · intro j _ _
    simp only [MachineState.getWord32,MachineState.getMem,hm]

theorem Kept.trans {s u v : MachineState} {m stop : ℕ} (h : Kept s u m stop)
    (g : Kept u v m stop) : Kept s v m stop :=
  ⟨h.stable.trans g.stable,fun j hj hr => (g.other j hj hr).trans (h.other j hj hr)⟩

theorem Kept.filter {s u : MachineState} {m stop : ℕ} (h : Kept s u m stop)
    {xs : List ℕ} (hx : ∀ i ∈ xs, i < 160000) :
    xs.filter (usable u) = xs.filter (usable s) := by
  apply List.filter_congr
  intro j hj
  simp only [usable,keepId,byte_unchanged (hx _ hj) (s:=s) (u:=u)
    (fun q _ hr => h.stable q (Or.inl (by unfold cleanBase;omega)))]

theorem seg_mem {s u : MachineState} {b m : ℕ} {xs : List ℕ} (h : Batch.Segment s b m xs)
    (hm : u.mem = s.mem) : Batch.Segment u b m xs := by
  intro j hj
  exact Eq.trans (by simp only [MachineState.getWord32,MachineState.getMem,hm]) (h _ hj)


theorem advance {s : MachineState} {p : Word} {t m d i : ℕ} {xs ys : List ℕ}
    (hp : s.pc = 0x26b0) (h : Cursor s p t m ys.length d (xs.length+1))
    (hd : m+d+(xs.length+1) ≤ 86000) (hk : ys.length ≤ d) (hi : i < 160000)
    (src : Batch.Segment s cleanBase (m+d) (i::xs)) (dst : Batch.Segment s cleanBase m ys) :
    let zs := if usable s i then ys++[i] else ys
    ∃ u c, Steps keygenImage s c c u ∧ c ≤ 13 ∧
      u.pc = (if xs.length = 0 then 0x2858 else 0x26b0) ∧
      Cursor u p t m zs.length (d+1) xs.length ∧
      Batch.Segment u cleanBase (m+(d+1)) xs ∧ Batch.Segment u cleanBase m zs ∧
      Kept s u m (m+d+(xs.length+1)) := by
  have head : s.getWord32 (ptr32 cleanBase (m+d)) = BitVec.ofNat 32 i :=
    src 0 (by simp)
  have tail : Batch.Segment s cleanBase (m+(d+1)) xs := by
    intro j hj
    have a := src (j+1) (by simpa using hj)
    rw [show m+d+(j+1) = m+(d+1)+j by omega] at a
    exact a
  obtain ⟨v,sv,hv,cv,iv,mv⟩ := test hp h (by omega) hi head
  dsimp only
  by_cases keep : usable s i = true
  · rw [if_pos keep] at hv ⊢
    obtain ⟨w,vw,hw,cw,mw⟩ := copy hv cv (by omega) iv
    obtain ⟨u,wu,hu,cu,mu⟩ := next hw cw (by omega)
    let z := s.setWord32 (ptr32 cleanBase (m+ys.length)) (BitVec.ofNat 32 i)
    have mz : u.mem = z.mem := by
      rw [mu,mw]
      simp only [z,MachineState.setWord32,MachineState.setMem,MachineState.getMem,mv]
    have kt : Kept s z m (m+d+(xs.length+1)) :=
      ⟨write32_range cleanRoom (by omega) _,fun _ hj out =>
        word_away cleanRoom (by omega) hj (by omega) _⟩
    refine ⟨_,_,sv.trans (vw.trans wu),by decide,hu,by simpa using cu,
      seg_mem (s:=z) ?_ mz,seg_mem (dst.extend cleanRoom (by omega)) mz,kt.trans (.same mz)⟩
    intro j hj
    exact (word_away cleanRoom (by omega) (by omega) (by omega) _).trans (tail j hj)
  · rw [if_neg keep] at hv ⊢
    obtain ⟨u,vu,hu,cu,mu⟩ := next hv cv (by omega)
    have g := mu.trans mv
    exact ⟨_,_,sv.trans vu,by decide,hu,cu,seg_mem tail g,seg_mem dst g,.same g⟩


theorem compact {s : MachineState} {p : Word} {t m d : ℕ} {xs ys : List ℕ}
    (hp : s.pc = (if xs.length = 0 then 0x2858 else 0x26b0))
    (h : Cursor s p t m ys.length d xs.length)
    (hd : m+d+xs.length ≤ 86000) (hk : ys.length ≤ d) (hi : ∀ i ∈ xs, i < 160000)
    (src : Batch.Segment s cleanBase (m+d) xs) (dst : Batch.Segment s cleanBase m ys) :
    let zs := ys ++ xs.filter (usable s)
    ∃ u c, Steps keygenImage s c c u ∧ c ≤ 13*xs.length ∧
      u.pc = 0x2858 ∧ Cursor u p t m zs.length (d+xs.length) 0 ∧
      Batch.Segment u cleanBase m zs ∧ Kept s u m (m+d+xs.length) := by
  induction xs generalizing s d ys with
  | nil =>
    simp only [List.length_nil,if_true] at hp
    simp only [List.filter_nil,List.append_nil,List.length_nil]
    exact ⟨_,_,Steps.refl s,by decide,hp,h,dst,.same rfl⟩
  | cons i xs ih =>
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at hp hd h
    obtain ⟨v,a,sv,ha,hv,cv,ts,tv,k⟩ := advance hp h hd hk (hi _ (by simp)) src dst
    have lt : ∀ j ∈ xs, j < 160000 := fun j hj => hi j (List.mem_cons_of_mem i hj)
    obtain ⟨u,b,vu,hb,hu,cu,tu,k'⟩ := ih hv cv (by omega)
      (by split
          · simp only [List.length_append,List.length_singleton];omega
          · omega) lt ts tv
    have eq : (if usable s i then ys++[i] else ys) ++ xs.filter (usable v) =
        ys ++ (i::xs).filter (usable s) := by
      rw [k.filter lt,List.filter_cons]
      split <;> simp
    rw [eq,show d+1+xs.length = d+(i::xs).length by simp;omega] at cu
    rw [eq] at tu
    rw [show m+(d+1)+xs.length = m+d+(xs.length+1) by omega] at k'
    exact ⟨_,_,sv.trans vu,by simp;omega,hu,cu,tu,k.trans k'⟩



structure Start (s : MachineState) (p : Word) (t m : ℕ) (xs : List ℕ) : Prop where
  range : t < 1024
  fit : room p 16
  pc : s.pc = 0x25cc
  sp : s.getReg .x2 = p
  fp : s.getReg .x8 = cell p 16
  row : s.getReg .x19 = rowAddr t 0
  count : s.getMem (rowAddr t 11) = word xs.length
  slot : s.getMem (cell p 2) = word m
  size : m+xs.length ≤ 86000
  valid : ∀ i ∈ xs, i < 160000
  stored : Batch.Segment s cleanBase m xs

theorem load {s : MachineState} {p : Word} {t m : ℕ} {xs : List ℕ}
    (h : Start s p t m xs) :
    ∃ v, Steps keygenImage s 2 2 v ∧ v.pc = (if xs.length = 0 then 0x2854 else 0x25d4) ∧
      v.getReg .x10 = word xs.length ∧ v.getReg .x8 = cell p 16 ∧
      v.getReg .x19 = rowAddr t 0 ∧ v.getReg .x2 = p ∧ v.mem = s.mem := by
  have hf : s.getReg .x19 + 88#64 = rowAddr t 11 := by rw [h.row];exact row_offset t 11
  have ob : cjInitRun.res.obligs s := by
    simp only [Result.obligs,cjInitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    exact row_valid h.range (by decide)
  refine ⟨_,symRun_sound cjInitRun cjInit_at s h.pc ob,?_,?_,h.fp,h.row,h.sp,rfl⟩
  · change (if s.getMem (s.getReg .x19 + 88#64) == 0#64 then 0x2854#64 else 0x25d4#64) = _
    have he : word xs.length = 0#64 ↔ xs.length = 0 := by
      have := h.size
      rw [BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero];omega
    simp only [hf,h.count,beq_iff_eq,he]
    rfl
  · change s.getMem (s.getReg .x19 + 88#64) = _
    rw [hf,h.count]

private theorem saveOff (p : Word) (j : ℕ) (off : Word)
    (he : off = word (2^64-128+8*j)) :
    cell p 16 + off = cell p j := by
  rw [he]
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega
theorem setup {s : MachineState} {p : Word} {t m n : ℕ}
    (hp : s.pc = 0x25d4) (hr : room p 16) (hc : s.getReg .x10 = word n)
    (hf : s.getReg .x8 = cell p 16) (ht : s.getReg .x19 = rowAddr t 0)
    (hs : s.getReg .x2 = p) (hm : s.getMem (cell p 2) = word m) :
    ∃ u, Steps keygenImage s 9 9 u ∧ u.pc = 0x26b0 ∧ Cursor u p t m 0 0 n ∧
      u.mem = s.mem := by
  have addr : s.getReg .x8 + 0xffffffffffffff90#64 = cell p 2 := by
    rw [hf,saveOff p 2 18446744073709551504#64 rfl]
  have ob : cjSetupRun.res.obligs s := by
    simp only [Result.obligs,cjSetupRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr]
    exact cell_valid hr (by decide)
  refine ⟨_,symRun_sound cjSetupRun cjSetup_at s hp ob,rfl,
    ⟨hs,ht,hc,rfl,rfl,?_,rfl,?_⟩,rfl⟩
  · simp only [Result.toState,SymState.toState_getReg,cjSetupRun.res,RegFile.get,E.eval,BinOp.eval,addr,hm]
    rw [add_comm];exact index_shift cleanBase m
  · change s.getMem (s.getReg .x8 + 0xffffffffffffff90#64) = _
    rw [addr,hm]

theorem finish {s : MachineState} {p : Word} {t k : ℕ}
    (hp : s.pc = 0x2858) (ht : t < 1024) (hs : s.getReg .x2 = p)
    (hr : s.getReg .x19 = rowAddr t 0) (hk : s.getReg .x11 = word k) :
    ∃ u, Steps keygenImage s 2 2 u ∧ u.pc = 0x2860 ∧ u.getReg .x2 = p ∧
      u.getReg .x10 = 0 ∧ u.mem = (s.setMem (rowAddr t 11) (word k)).mem := by
  have hf : s.getReg .x19 + 88#64 = rowAddr t 11 := by rw [hr];exact row_offset t 11
  have ob : cjEndRun.res.obligs s := by
    simp only [Result.obligs,cjEndRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    exact row_valid ht (by decide)
  refine ⟨_,symRun_sound cjEndRun cjEnd_at s hp ob,rfl,hs,rfl,?_⟩
  funext q
  change (cjEndRun.res.toState s).getMem q = (s.setMem (rowAddr t 11) (word k)).getMem q
  simp only [Result.toState,SymState.toState_getMem,cjEndRun.res,memEval,Addr.eval,E.eval,hf,hk]
  by_cases hq : q = rowAddr t 11
  · rw [hq,if_pos rfl,MachineState.getMem_setMem_eq]
  · rw [if_neg hq,MachineState.getMem_setMem_ne hq]






theorem scan {s : MachineState} {p : Word} {t m : ℕ} {xs : List ℕ}
    (h : Start s p t m xs) :
    let ys := xs.filter (usable s)
    ∃ v c, Steps keygenImage s c c v ∧ c ≤ 11+13*xs.length ∧ v.pc = 0x2858 ∧
      v.getReg .x2 = p ∧ v.getReg .x19 = rowAddr t 0 ∧ v.getReg .x11 = word ys.length ∧
      Batch.Segment v cleanBase m ys ∧ Kept s v m (m+xs.length) := by
  obtain ⟨v,sv,hv,cv,fv,rv,pv,mv⟩ := load h
  dsimp only
  by_cases z : xs.length = 0
  · rw [if_pos z] at hv
    have st := symRun_sound cjZeroRun cjZero_at v hv (by trivial)
    have eq : xs.filter (usable s) = [] := by rw [List.length_eq_zero_iff.mp z];rfl
    rw [eq]
    exact ⟨_,_,sv.trans st,by change 2+1 ≤ _;omega,rfl,pv,rv,rfl,by simp [Batch.Segment],.same mv⟩
  · rw [if_neg z] at hv
    have av : v.getMem (cell p 2) = word m := (congrFun mv _).trans h.slot
    obtain ⟨w,vw,hw,cw,mw⟩ := setup hv h.fit cv fv rv pv av
    have kw : Kept s w m (m+xs.length) := .same (mw.trans mv)
    obtain ⟨u,c,wu,hc,hu,cu,tu,ku⟩ := compact (s:=w) (xs:=xs) (ys:=[])
      (by rw [if_neg z];exact hw) cw h.size le_rfl h.valid
      (seg_mem h.stored (mw.trans mv)) (by simp [Batch.Segment])
    simp only [List.nil_append,kw.filter h.valid] at cu tu
    exact ⟨_,_,sv.trans (vw.trans wu),by omega,hu,cu.sp,cu.row,cu.taken,tu,kw.trans ku⟩

structure ResultAt (s u : MachineState) (t m n : ℕ) (ys : List ℕ) : Prop where
  entries : Batch.Segment u cleanBase m ys
  count : u.getMem (rowAddr t 11) = word ys.length
  status : u.getReg .x10 = 0
  frame : ∀ q : Word, q ≠ rowAddr t 11 →
    (q.toNat < cleanBase ∨ cleanBase+4*86000 ≤ q.toNat) → u.getMem q = s.getMem q
  other : ∀ j, j < 86000 → (j < m ∨ m+n ≤ j) →
    u.getWord32 (ptr32 cleanBase j) = s.getWord32 (ptr32 cleanBase j)

theorem run {e s : MachineState} {p : Word} {t m : ℕ} {xs : List ℕ}
    (h : Start s p t m xs) (he : Batch.Saved e s p)
    (hs : e.getReg .x2 = cell p 16) (hl : Batch.Link (e.getReg .x1))
    (space : 8609064 ≤ p.toNat) :
    ∃ u c, Steps keygenImage s c c u ∧ c ≤ 28+13*xs.length ∧
      Batch.Returned e u ∧ ResultAt s u t m xs.length (xs.filter (usable s)) := by
  let ys := xs.filter (usable s)
  obtain ⟨v,c,sv,hc,hv,pv,rv,cv,tv,kv⟩ := scan h
  obtain ⟨w,vw,hw,pw,aw,mw⟩ := finish hv h.range pv rv cv
  let z := v.setMem (rowAddr t 11) (word ys.length)
  have hz : Stable v z 1246360 1361064 := row_store h.range (by decide) _
  have hwk : Batch.Saved e w p := by
    apply he.move h.fit
    intro q hq
    exact (congrFun mw q).trans ((hz q (Or.inr (by omega))).trans
      (kv.stable q (Or.inr (by unfold cleanBase;omega))))
  obtain ⟨wu,ret,au,mu⟩ := pop_steps hw pw h.fit hwk hl hs
  have muz : (popped w).mem = z.mem := mu.trans mw
  have len : m+ys.length ≤ 86000 := Nat.le_trans
    (Nat.add_le_add_left (List.length_filter_le _ _) _) h.size
  have kp : Kept z (popped w) m (m+xs.length) := .same muz
  refine ⟨_,_,sv.trans (vw.trans wu),by omega,ret,⟨seg_mem
    (tv.stable cleanRoom len hz (by decide)) muz,?_,au.trans aw,?_,?_⟩⟩
  · exact (congrFun muz _).trans MachineState.getMem_setMem_eq
  · intro q hq outside
    exact (congrFun muz q).trans
      ((MachineState.getMem_setMem_ne hq).trans (kv.stable q outside))
  · intro j hj out
    exact (kp.other j hj out).trans ((hz.read32 cleanRoom hj (by decide)).trans
      (kv.other j hj out))




open Search.Insert

def Matches (s : MachineState) (lo n i : ℕ) (x : VT) : Prop :=
  lo ≤ i ∧ i < lo+n ∧ value s i = x.val

theorem unique {s : MachineState} {t lo i : ℕ} {vs : List Node} {x : VT}
    (l : Ledger s t lo vs) (h : Matches s lo vs.length i x) :
    usable s i = (vs.count x.val == 1) := by
  obtain ⟨a,b,c⟩ := h
  have hj : i-lo < vs.length := by omega
  have hv := l.slot _ hj
  have hk := l.keep _ hj
  rw [Nat.add_sub_of_le a] at hv hk
  rw [← hv,c] at hk
  exact Bool.eq_iff_iff.mpr (by simp only [usable,decide_eq_true_eq,beq_iff_eq,hk])

theorem filter_matches {s : MachineState} {t lo : ℕ} {vs : List Node}
    {is : List ℕ} {xs : List VT}
    (l : Ledger s t lo vs) (h : List.Forall₂ (Matches s lo vs.length) is xs) :
    List.Forall₂ (Matches s lo vs.length) (is.filter (usable s)) (S2769.lone vs xs) := by
  unfold S2769.lone
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.filter_cons,List.filter_cons,unique l h]
    split
    · exact .cons h ih
    · exact ih

theorem matched_at {s : MachineState} {lo n : ℕ} {is : List ℕ} {xs : List VT}
    (h : List.Forall₂ (Matches s lo n) is xs) (j : ℕ) (hj : j < is.length)
    (x : VT) (hx : xs[j]? = some x) : Matches s lo n is[j] x := by
  induction h generalizing j with
  | nil => simp at hj
  | cons head _ ih =>
    cases j with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at hx;subst x;exact head
    | succ j => exact ih j (by simpa using hj) hx

theorem ResultAt.move {s u : MachineState} {t m n : ℕ} {ys : List ℕ}
    (h : ResultAt s u t m n ys) (ht : t < 1024) :
    Stable s u 1246360 (cleanBase+4*86000) := by
  intro q hq
  have a := row_nat ht (show 11 < 14 by decide)
  exact h.frame q (by rw [ne_eq,BitVec.toNat_eq,a];unfold cleanBase at *;omega)
    (by unfold cleanBase at *;omega)

theorem ResultAt.records {s u : MachineState} {t m n : ℕ} {ys : List ℕ}
    (h : ResultAt s u t m n ys) (ht : t < 1024) (q : Word)
    (a : 1361064 ≤ q.toNat) (b : q.toNat < cleanBase) :
    u.getMem q = s.getMem q :=
  h.frame q (by rw [ne_eq,BitVec.toNat_eq,row_nat ht (show 11 < 14 by decide)];omega) (.inl b)

theorem ResultAt.value_eq {s u : MachineState} {t m n i : ℕ} {ys : List ℕ}
    (h : ResultAt s u t m n ys) (ht : t < 1024) (hi : i < 160000) :
    value u i = value s i := by
  simp only [value,h.records ht _ (by rw [value_nat hi];omega)
    (by rw [value_nat hi];unfold cleanBase;omega),
    h.records ht _ (by rw [second_nat hi];omega)
    (by rw [second_nat hi];unfold cleanBase;omega)]

theorem ResultAt.first {s u : MachineState} {t m n : ℕ} {ys fs : List ℕ}
    (h : ResultAt s u t m n ys) (ht : t < 1024)
    (hf : Batch.Segment s firstBase m fs) (hs : m+fs.length ≤ 86000) :
    Batch.Segment u firstBase m fs := by
  intro j hj
  rw [MachineState.getWord32,h.records ht _
    (by rw [alignToDword_toNat,ptr32_nat firstRoom (by omega)];unfold firstBase;omega)
    (by rw [alignToDword_toNat,ptr32_nat firstRoom (by omega)];unfold firstBase cleanBase;omega)]
  exact hf j hj

/-- The clean array returned by a non-root join is a valid input for its parent.
The same value may occur at several IDs, so uniqueness is tested against the
entire cache, including its lazy prefix. -/
theorem result {e s : MachineState} {p : Word} {t m lo : ℕ} {is : List ℕ}
    {vs : List Node} {xs : List VT}
    (h : Start s p t m is) (he : Batch.Saved e s p)
    (hs : e.getReg .x2 = cell p 16) (hl : Batch.Link (e.getReg .x1))
    (space : 8609064 ≤ p.toNat) (mid : s.getMem (rowAddr t 5) >>> 1 = word m)
    (ledger : Ledger s t lo vs) (pos : 0 < lo) (limit : lo+vs.length ≤ 160000)
    (input : List.Forall₂ (Matches s lo vs.length) is xs) :
    let live := is.filter (usable s)
    ∃ u c, Steps keygenImage s c c u ∧ c ≤ 28+13*is.length ∧
      Batch.Returned e u ∧ ResultAt s u t m is.length live ∧
      BatchRoot.ListView u t m live (S2769.lone vs xs) := by
  obtain ⟨u,c,su,hc,ret,out⟩ := run h he hs hl space
  have hm := filter_matches ledger input
  have size := h.size
  have len := List.length_filter_le (usable s) is
  have ht := h.range
  refine ⟨_,_,su,hc,ret,out,hm.length_eq,by omega,?_,out.count,out.entries,?_⟩
  · rw [out.frame _ (Init.row_distinct h.range h.range (by decide) (by decide)
      (Or.inr (by decide))) (Or.inl (by rw [row_nat h.range (show 5 < 14 by decide)]
                                        unfold cleanBase;omega)),mid]
  · intro j hj x hx
    obtain ⟨a,b,d⟩ := matched_at hm j hj x hx
    have hi : (is.filter (usable s))[j] < 160000 := by omega
    exact ⟨by omega,hi,(out.value_eq h.range hi).trans d,by change (0:Word).toNat < 2;decide⟩



open Search.Insert

structure Rows (s : MachineState) (t m : ℕ) (out : Batch.Cache.Output) : Prop where
  first : ∃ fs : List ℕ, s.getMem (rowAddr t 10) = word fs.length ∧ m+fs.length ≤ 86000 ∧
    Batch.Segment s firstBase m fs ∧ (∀ i ∈ fs, 0 < i ∧ i < 160000) ∧ fs.map (value s) = out.1
  clean : ∃ is, BatchRoot.ListView s t m is out.2

theorem tip_rows {e u : MachineState} {t lo : ℕ} {out : Batch.Cache.Output}
    (size : out.2.length ≤ 12) (h : TipLists e u t lo out) (pos : 0 < lo) (lim : lo+12 ≤ 160000)
    (mid : u.getMem (rowAddr t 5) >>> 1 = word (lo/2)) : Rows u t (lo/2) out := by
  obtain ⟨_,_,cnt,live,a,incl,rfl⟩ := h
  have len : (Ids lo).length = 12 := by simp [Ids]
  have bounds (i : ℕ) (hi : i ∈ Ids lo) : 0 < i ∧ i < 160000 := by
    have := List.mem_range'.mp hi
    omega
  have hc : live.length ≤ 12 := by
    simpa using size
  refine ⟨⟨Ids lo,by rw [len];exact cnt,by omega,a.first,bounds,rfl⟩,
    live,by simp,by omega,mid,a.count,a.clean,?_⟩
  intro j hj x hx
  rw [List.getElem?_eq_getElem (by simpa using hj),List.getElem_map,Option.some.injEq] at hx
  subst x
  have ok := bounds _ (incl _ (List.getElem_mem hj))
  exact ⟨ok.1,ok.2,rfl,by change (0:Word).toNat < 2;decide⟩

open Replay (Entry lookupVal)
open S2769 (dl)

def lifted (b n : ℕ) (L R : Batch.Cache.Output) (z : List Entry) : List VT :=
  ((pairs b L.2 R.2).take n).map fun p => .up (lookupVal z (nodes p)) p.1 p.2

/-- Conditions at the end of the second enumeration. -/
structure Pending (e s : MachineState) (p : Word) (t m lo b n : ℕ)
    (L R : Batch.Cache.Output) (z : List Entry) (fs is : List ℕ) : Prop where
  start : Start s p t m is
  save : Batch.Saved e s p
  stack : e.getReg .x2 = cell p 16
  link : Batch.Link (e.getReg .x1)
  space : 8609064 ≤ p.toNat
  mid : s.getMem (rowAddr t 5) >>> 1 = word m
  ledger : Ledger s t lo (z.map Prod.snd)
  pos : 0 < lo
  limit : lo+z.length ≤ 160000
  count : s.getMem (rowAddr t 10) = word fs.length
  fit : m+fs.length ≤ 86000
  first : Batch.Segment s firstBase m fs
  localIds : ∀ i ∈ fs, lo ≤ i ∧ i < lo+z.length
  contents : fs.map (value s) = (dl b n L.1 R.1).map (lookupVal z)
  clean : List.Forall₂ (Matches s lo z.length) is (lifted b n L R z)

theorem output {e s : MachineState} {p : Word} {t m lo b n : ℕ}
    {L R : Batch.Cache.Output} {z : List Entry} {fs is : List ℕ}
    (h : Pending e s p t m lo b n L R z fs is) :
    ∃ u c, Steps keygenImage s c c u ∧ c ≤ 28+13*n ∧
      Batch.Returned e u ∧ u.getReg .x10 = 0 ∧ Rows u t m (Batch.Cache.output b n L R z) ∧
      ResultAt s u t m is.length (is.filter (usable s)) := by
  have ht := h.start.range
  have hlim := h.limit
  have pos := h.pos
  have size : is.length ≤ n := by
    rw [h.clean.length_eq,lifted,List.length_map,List.length_take]
    exact Nat.min_le_left _ _
  obtain ⟨u,c,st,hc,ret,out,view⟩ := result h.start h.save h.stack h.link h.space h.mid
    h.ledger pos (by simpa using hlim) (by simpa using h.clean)
  have bounds (i : ℕ) (hi : i ∈ fs) : 0 < i ∧ i < 160000 := by
    have := h.localIds _ hi
    omega
  refine ⟨_,_,st,by omega,ret,out.status,⟨⟨fs,?_,h.fit,out.first ht h.first h.fit,bounds,?_⟩,
    _,view⟩,out⟩
  · rw [out.frame _ (Init.row_distinct ht ht (by decide) (by decide)
      (Or.inr (by decide))) (Or.inl (by rw [row_nat ht (show 10 < 14 by decide)]
                                        unfold cleanBase;omega)),h.count]
  · exact (List.map_congr_left (fun i hi => out.value_eq ht (bounds _ hi).2)).trans h.contents


end BatchJoin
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
namespace CleanScan
open Init (word rowAddr row_valid row_offset row_nat)
open S2769 (VT pairs agree)
open BatchRoot
set_option maxHeartbeats 1200000

/-- 6 instructions, 6 ordinary cycles. -/
def putCallCode : List (BitVec 32) := [
  0x0006061b#32, 0x00100693#32, 0x00048513#32, 0x000b8593#32, 0x00000097#32,
  0x41c080e7#32]

shrincs_block putCallRun := symRun {noAlias := true} putCallCode 0x2530#64 6

theorem putCall_at : CodeAt keygenImage 0x2530#64 putCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def putIncCode : List (BitVec 32) := [
  0x00100793#32, 0x0589b583#32, 0x00158613#32, 0x04c9bc23#32, 0x0009b683#32,
  0xf9043703#32, 0x00e585b3#32, 0x00259593#32, 0x00bc85b3#32]

shrincs_block putIncRun := symRun {noAlias := true} putIncCode 0x2548#64 9

theorem putInc_at : CodeAt keygenImage 0x2548#64 putIncCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def putWriteCode : List (BitVec 32) := [
  0x00a5a023#32]

shrincs_block putWriteRun := symRun {noAlias := true} putWriteCode 0x256c#64 1

theorem putWrite_at : CodeAt keygenImage 0x256c#64 putWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def putCapCode : List (BitVec 32) := [
  0x02d60c63#32]

shrincs_block putCapRun := symRun {noAlias := true} putCapCode 0x2570#64 1

theorem putCap_at : CodeAt keygenImage 0x2570#64 putCapCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def putAgainCode : List (BitVec 32) := [
  0x058b3503#32, 0xf6dff06f#32]

shrincs_block putAgainRun := symRun {noAlias := true} putAgainCode 0x2574#64 2

theorem putAgain_at : CodeAt keygenImage 0x2574#64 putAgainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)



structure Config where
  p : Word
  t : ℕ
  bits : ℕ
  cap : ℕ
  mid : ℕ
  xs : List VT
  ys : List VT
  stack : room p 16
  branch : 1 < t
  right : 2*t+1 < 1024
  mask : bits ≤ 64
  positive : 0 < cap
  fits : mid+cap ≤ 86000
  lo : ℕ

structure Child (s : MachineState) (t lo : ℕ) (xs : List VT) : Prop where
  count : s.getMem (rowAddr t 11) = word xs.length
  bound : xs.length ≤ 86000
  data : ∀ k x, xs[k]? = some x → ∃ i,
    0 < i ∧ i < 160000 ∧ i < lo ∧ (KeyRoot.stored s i).Holds x.val ∧
    accessValid (word Batch.cleanBase + (((s.getMem (rowAddr t 5) >>> 1) + word k) <<< 2)) 4 = true ∧
    (s.getWord32 (word Batch.cleanBase + (((s.getMem (rowAddr t 5) >>> 1) + word k) <<< 2))).zeroExtend 64 =
      word i

theorem Child.move {s u : MachineState} {t lo : ℕ} {xs : List VT}
    (h : Child s t lo xs) (hm : u.mem = s.mem) : Child u t lo xs := by
  obtain ⟨ha,hb,hc⟩ := h
  constructor
  · exact (congrFun hm _).trans ha
  · exact hb
  · simpa only [KeyRoot.stored,MachineState.getWord32,MachineState.getMem,hm] using hc

structure Memory (c : Config) (s : MachineState) : Prop where
  left : Child s (2*c.t) c.lo c.xs
  right : Child s (2*c.t+1) c.lo c.ys
  mask : s.getMem (rowAddr c.t 1) = word (2^c.bits-1)
  cap : s.getMem (rowAddr c.t 0) = word c.cap
  ptr : s.getMem (cell c.p 1) = rowAddr (2*c.t) 0
  mid : s.getMem (cell c.p 2) = word c.mid

theorem Memory.move {c : Config} {s u : MachineState} (h : Memory c s)
    (hm : u.mem = s.mem) : Memory c u :=
  ⟨h.left.move hm,h.right.move hm,(congrFun hm _).trans h.mask,(congrFun hm _).trans h.cap,
    (congrFun hm _).trans h.ptr,(congrFun hm _).trans h.mid⟩

structure Saved (c : Config) (s : MachineState) (i : ℕ) : Prop where
  sp : s.getReg .x2 = c.p
  fp : s.getReg .x8 = cell c.p 16
  tree : s.getReg .x9 = word c.t
  row : s.getReg .x19 = rowAddr c.t 0
  right : s.getReg .x22 = rowAddr (2*c.t+1) 0
  index : s.getReg .x24 = word i
  cells : s.getReg .x25 = word Batch.cleanBase
  values : s.getReg .x26 = valBase

structure Walking (c : Config) (s : MachineState) (i : ℕ) : Prop extends Saved c s i where
  tables : Memory c s
  one : s.getReg .x15 = 1

structure OnPair (c : Config) (s : MachineState) (i j x : ℕ) : Prop extends Walking c s i where
  leftId : s.getReg .x18 = word x
  val : s.getReg .x20 = valPtr x
  indexR : s.getReg .x21 = word j
  signed : s.getReg .x23 = word x
  bound : s.getReg .x10 = word c.ys.length

private theorem frameOff (p : Word) (j : ℕ) (off : Word)
    (he : off = word (2^64-128+8*j)) :
    cell p 16 + off = cell p j := by
  rw [he]
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega
theorem stack_addr (c : Config) :
    cell c.p 16 + 0xffffffffffffff88#64 = cell c.p 1 := by
  exact frameOff _ 1 _ rfl

theorem Config.leftBound (c : Config) : 2*c.t < 1024 := by have := c.right;omega
theorem Config.range (c : Config) : c.t < 1024 := by have := c.right;omega

theorem right_load {c : Config} {s : MachineState} {i j x : ℕ} {y : VT}
    (hp : s.pc = 0x24ec) (h : OnPair c s i j x)
    (hy : c.ys[j]? = some y) :
    ∃ u b, Steps keygenImage s 6 6 u ∧ u.pc = 0x2504 ∧ OnPair c u i j x ∧
      u.mem = s.mem ∧ b < 160000 ∧ b < c.lo ∧ u.getReg .x12 = word b ∧
      (KeyRoot.stored s b).Holds y.val := by
  obtain ⟨b,_,hb,blow,stored,ok,val⟩ := h.tables.right.data _ _ hy
  let u := brRAddrRun.res.toState s
  have row : s.getReg .x22 + 40#64 = rowAddr (2*c.t+1) 5 := by rw [h.right];exact row_offset _ 5
  have ob : brRAddrRun.res.obligs s := by
    simp only [Result.obligs,brRAddrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      row];exact row_valid c.right (by decide)
  have ptr : u.getReg .x11 = word Batch.cleanBase +
      (((s.getMem (rowAddr (2*c.t+1) 5) >>> 1) + word j) <<< 2) := by
    change s.getReg .x25 + ((s.getReg .x21 + (s.getMem (s.getReg .x22 + 40#64) >>> 1)) <<< 2) = _
    rw [h.cells,row,h.indexR,add_comm (word j)]
  have hs := symRun_sound brRAddrRun brRAddr_at s hp ob
  have hf : fetch keygenImage u = some (.base (.LWU .x12 .x11 0)) :=
    CodeAt.fetch_at brRight_at 5 0x0005e603#32 rfl u rfl
  have hw := lwu_step hf ptr ok
  refine ⟨_,b,hs.trans hw,rfl,
    ⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,h.tables.move rfl,h.one⟩,h.leftId,h.val,h.indexR,h.signed,h.bound⟩,rfl,hb,blow,val,stored⟩

theorem compare_load {c : Config} {s : MachineState} {i j a b : ℕ} {x y : VT}
    (hp : s.pc = 0x2504) (h : OnPair c s i j a)
    (ha : a < 160000) (hb : b < 160000) (hr : s.getReg .x12 = word b)
    (hx : (KeyRoot.stored s a).Holds x.val) (hy : (KeyRoot.stored s b).Holds y.val) :
    ∃ u, Steps keygenImage s 10 10 u ∧ OnPair c u i j a ∧
      u.getReg .x12 = word b ∧ u.mem = s.mem ∧
      u.pc = (if agree c.bits x.val y.val then 0x252c else 0x24e4) := by
  let u := brCompareRun.res.toState s
  have row : s.getReg .x19 + 8#64 = rowAddr c.t 1 := by rw [h.row];exact row_offset _ 1
  have addr := compareAddr h.values hr
  have ob : brCompareRun.res.obligs s := by
    simp only [Result.obligs,brCompareRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,row,show 0#64 = (0:Word) by rfl,add_zero,h.val,
      show (5#64).toNat % 64 = 5 by rfl,show (3#64).toNat % 64 = 3 by rfl,addr]
    exact ⟨row_valid c.range (by decide),val_valid hb,val_valid ha⟩
  refine ⟨u,symRun_sound brCompareRun brCompare_at s hp ob,
    ⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,h.tables.move rfl,h.one⟩,h.leftId,h.val,h.indexR,h.signed,h.bound⟩,hr,rfl,?_⟩
  have eq := Queue.match_agree c.mask h.tables.mask hx hy
  change (if (((s.getMem (s.getReg .x26 + ((s.getReg .x12 <<< 5) -
    (s.getReg .x12 <<< 3))) ^^^ s.getMem (s.getReg .x20)) &&&
    s.getMem (s.getReg .x19 + 8#64)) != 0#64) then 0x24e4#64 else 0x252c#64) = _
  rw [addr,h.val,row,BitVec.xor_comm]
  change (if Fill.matchBits s c.t a b != 0#64 then 0x24e4#64 else 0x252c#64) = _
  by_cases he : agree c.bits x.val y.val = true
  · rw [if_pos he,eq.mpr he];rfl
  · rw [if_neg he,if_pos (bne_iff_ne.mpr (mt eq.mp he))];rfl

theorem advance_right {c : Config} {s : MachineState} {i j a : ℕ}
    (hp : s.pc = 0x24e4) (h : OnPair c s i j a) (hj : j < c.ys.length) :
    ∃ u, Steps keygenImage s 2 2 u ∧ OnPair c u i (j+1) a ∧ u.mem = s.mem ∧
      u.pc = (if j+1 < c.ys.length then 0x24ec else 0x25a8) := by
  let u := brNextRun.res.toState s
  have hi : u.getReg .x21 = word (j+1) := by
    change s.getReg .x21 + 1#64 = _
    rw [h.indexR];exact bv_ofNat_add _ _
  refine ⟨u,symRun_sound brNextRun brNext_at s hp (by trivial),
    ⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,h.tables.move rfl,h.one⟩,h.leftId,h.val,hi,h.signed,h.bound⟩,rfl,?_⟩
  have lim := h.tables.right.bound
  have ht := index_lt (i:=j+1) (j:=c.ys.length) (by omega) (by omega)
  change (if !(u.getReg .x21).ult (s.getReg .x10) then 0x25a8#64 else 0x24ec#64) = _
  rw [hi,h.bound]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
  split <;> split <;> first | rfl | simp_all

theorem left_load {c : Config} {s : MachineState} {i : ℕ} {x : VT}
    (hp : s.pc = 0x24a0) (h : Walking c s i)
    (len : s.getReg .x10 = word c.ys.length)
    (hx : c.xs[i]? = some x) :
    ∃ u a, Steps keygenImage s 17 17 u ∧ u.pc = 0x24ec ∧ OnPair c u i 0 a ∧
      0 < a ∧ a < 160000 ∧ a < c.lo ∧ (KeyRoot.stored u a).Holds x.val ∧ u.mem = s.mem := by
  obtain ⟨a,ha,hb,alow,stored,ok,val⟩ := h.tables.left.data _ _ hx
  let v := brLAddrRun.res.toState s
  have slot : s.getReg .x8 + 0xffffffffffffff88#64 = cell c.p 1 := by rw [h.fp,stack_addr]
  have row : s.getMem (s.getReg .x8 + 0xffffffffffffff88#64) + 40#64 = rowAddr (2*c.t) 5 := by
    rw [slot,h.tables.ptr];exact row_offset _ 5
  have ob : brLAddrRun.res.obligs s := by
    simp only [Result.obligs,brLAddrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,slot,h.tables.ptr,show rowAddr (2*c.t) 0 + 40#64 = rowAddr (2*c.t) 5 from row_offset _ 5]
    exact ⟨row_valid c.leftBound (by decide),cell_valid c.stack (by decide)⟩
  have ptr : v.getReg .x11 = word Batch.cleanBase +
      (((s.getMem (rowAddr (2*c.t) 5) >>> 1) + word i) <<< 2) := by
    change s.getReg .x25 + (((s.getMem (s.getMem (s.getReg .x8 + 0xffffffffffffff88#64)
      + 40#64) >>> 1) + s.getReg .x24) <<< 2) = _
    rw [h.cells,row,h.index]
  have st := symRun_sound brLAddrRun brLAddr_at s hp ob
  have hf : fetch keygenImage v = some (.base (.LWU .x18 .x11 0)) :=
    CodeAt.fetch_at brLeft_at 6 0x0005e903#32 rfl v rfl
  have sw := lwu_step hf ptr ok
  let w := (v.setReg .x18 (word a)).setPC 0x24bc
  have sw' : Steps keygenImage v 1 1 w := by
    rw [show (v.getWord32 (word Batch.cleanBase +
      (((s.getMem (rowAddr (2*c.t) 5) >>> 1) + word i) <<< 2))).zeroExtend 64 = word a from val] at sw
    exact sw
  let u := brHoldRun.res.toState w
  have su := symRun_sound brHoldRun brHold_at w rfl (by trivial)
  refine ⟨u,a,(st.trans sw').trans su,rfl,
    ⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,h.tables.move rfl,h.one⟩,rfl,?_,rfl,Insert.sext_id hb,len⟩,ha,hb,alow,stored,rfl⟩
  change s.getReg .x26 + ((word a <<< 5) - (word a <<< 3)) = _
  rw [h.values,val_index]





structure Hold (c : Config) (s : MachineState) (i j a : ℕ) : Prop extends Saved c s i where
  leftId : s.getReg .x18 = word a
  val : s.getReg .x20 = valPtr a
  indexR : s.getReg .x21 = word j
  signed : s.getReg .x23 = word a

structure Push (c : Config) (s : MachineState) (i j a b : ℕ) : Prop extends Hold c s i j a where
  pc : s.pc = 0x295c
  link : s.getReg .x1 = 0x2548
  treeArg : s.getReg .x10 = word c.t
  leftArg : s.getReg .x11 = word a
  rightArg : s.getReg .x12 = word b
  batch : s.getReg .x13 = 1

theorem nonroot (c : Config) : (word c.t == 1#64) = false := by
  have ht := c.range
  have hb := c.branch
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,beq_iff_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega


theorem push {c : Config} {s : MachineState} {i j a b : ℕ}
    (hp : s.pc = 0x252c) (h : OnPair c s i j a) (hb : b < 160000)
    (hr : s.getReg .x12 = word b) :
    ∃ u, Steps keygenImage s 7 7 u ∧ Push c u i j a b ∧ u.mem = s.mem := by
  let v := brFoundRun.res.toState s
  have sv := symRun_sound brFoundRun brFound_at s hp (by trivial)
  have pv : v.pc = 0x2530 := by
    change (if s.getReg .x9 == s.getReg .x15 then 0x257c#64 else 0x2530#64) = _
    rw [h.tree,h.one,show (1:Word) = 1#64 by rfl,nonroot];rfl
  have vu := symRun_sound putCallRun putCall_at v pv (by trivial)
  refine ⟨_,sv.trans vu,⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,
    h.leftId,h.val,h.indexR,h.signed⟩,rfl,rfl,h.tree,h.signed,?_,rfl⟩,rfl⟩
  change (BinOp.w WordOp.add).eval (s.getReg .x12) 0#64 = _
  rw [hr,Insert.sext_id hb]

theorem Push.back {c : Config} {s w : MachineState} {i j a b x : ℕ} {p : Word}
    (h : Push c s i j a b) (sp : cell p 20 = c.p) (r : Insert.Returned s w p x) :
    w.pc = 0x2548 ∧ Hold c w i j a ∧ w.getReg .x10 = word x := by
  have g := r.keep
  refine ⟨r.pc.trans h.link,⟨⟨r.sp.trans sp,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,r.out⟩
  all_goals rw [g _ (by decide)]
  all_goals first | exact h.fp | exact h.tree | exact h.row | exact h.right |
      exact h.index | exact h.cells | exact h.values | exact h.leftId | exact h.val |
      exact h.indexR | exact h.signed



private theorem off (p : Word) (j : ℕ) (delta : Word)
    (he : delta = word (2^64-128+8*j)) :
    cell p 16 + delta = cell p j := by
  rw [he]
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def written (s : MachineState) (c : Config) (k x : ℕ) :=
  (s.setMem (rowAddr c.t 11) (word (k+1))).setWord32
    (ptr32 Batch.cleanBase (c.mid+k)) (BitVec.ofNat 32 x)

theorem publish {c : Config} {s : MachineState} {i j a k x : ℕ}
    (hp : s.pc = 0x2548) (h : Hold c s i j a) (hm : Memory c s)
    (hx : s.getReg .x10 = word x) (hk : s.getMem (rowAddr c.t 11) = word k)
    (fit : k < c.cap) (above : 8609064 ≤ c.p.toNat) :
    ∃ u, Steps keygenImage s 10 10 u ∧ u.pc = 0x2570 ∧ Hold c u i j a ∧
      u.getReg .x12 = word (k+1) ∧ u.getReg .x13 = word c.cap ∧ u.getReg .x15 = 1 ∧
      u.mem = (written s c k x).mem := by
  let v := putIncRun.res.toState s
  have flags : s.getReg .x19 + 88#64 = rowAddr c.t 11 := by
    rw [h.row];exact row_offset _ 11
  have frame : s.getReg .x8 + 0xffffffffffffff90#64 = cell c.p 2 := by
    rw [h.fp,off _ 2 18446744073709551504#64 rfl]
  have ob : putIncRun.res.obligs s := by
    simp only [Result.obligs,putIncRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      frame,show 0#64 = (0:Word) by rfl,add_zero,h.row,
      show rowAddr c.t 0 + 88#64 = rowAddr c.t 11 from row_offset c.t 11]
    refine ⟨?_,cell_valid c.stack (by decide),row_valid c.range (by decide),row_valid c.range (by decide)⟩
    have := c.range
    rw [ne_eq,BitVec.toNat_eq,cell_nat c.stack (by decide : 2 ≤ 16),
      row_nat c.range (by decide : 11 < 14)]
    omega
  have sv := symRun_sound putIncRun putInc_at s hp ob
  have ptr : v.getReg .x11 + signExtend12 0 = ptr32 Batch.cleanBase (c.mid+k) := by
    change s.getReg .x25 + ((s.getMem (s.getReg .x19 + 88#64) +
      s.getMem (s.getReg .x8 + 0xffffffffffffff90#64)) <<< 2) + (0 : Word) = _
    rw [add_zero,h.cells,flags,hk,frame,hm.mid,add_comm (word k)]
    exact (congrArg (fun q : Word => word Batch.cleanBase + (q <<< 2))
      (bv_ofNat_add c.mid k)).trans (index_shift ..)
  have hf : fetch keygenImage v = some (.base (.SW .x11 .x10 0)) :=
    CodeAt.fetch_at putWrite_at 0 0x00a5a023#32 rfl v rfl
  have size := c.fits
  have hw := sw_step hf ptr (show v.getReg .x10 = word x from hx)
    (ptr32_valid Batch.cleanRoom (by omega))
  rw [trunc_word] at hw
  refine ⟨_,sv.trans hw,rfl,⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,
    h.leftId,h.val,h.indexR,h.signed⟩,?_,?_,rfl,?_⟩
  · change s.getMem (s.getReg .x19 + 88#64) + 1#64 = _
    rw [flags,hk];exact bv_ofNat_add k 1
  · change v.getReg .x13 = _
    simp only [v,Result.toState,SymState.toState_getReg,putIncRun.res,RegFile.get, E.eval,h.row]
    exact hm.cap
  · have hv : v.mem = (s.setMem (rowAddr c.t 11) (word (k+1))).mem := by
      funext q
      change v.getMem q = (s.setMem (rowAddr c.t 11) (word (k+1))).getMem q
      simp only [v,Result.toState,SymState.toState_getMem,putIncRun.res,memEval,Addr.eval,
        E.eval,BinOp.eval,flags,hk]
      rw [show word k + 1#64 = word (k+1) from bv_ofNat_add k 1]
      by_cases he : q = rowAddr c.t 11
      · rw [he,if_pos rfl,MachineState.getMem_setMem_eq]
      · rw [if_neg he,MachineState.getMem_setMem_ne he]
    change (v.setWord32 (ptr32 Batch.cleanBase (c.mid+k)) (BitVec.ofNat 32 x)).mem = _
    simp only [written,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hv]




theorem cap {c : Config} {s : MachineState} {i j a k : ℕ}
    (hp : s.pc = 0x2570) (h : Hold c s i j a) (h1 : s.getReg .x15 = 1)
    (hk : s.getReg .x12 = word k) (hn : s.getReg .x13 = word c.cap)
    (fit : k ≤ c.cap) :
    ∃ u, Steps keygenImage s 1 1 u ∧ u.pc = (if k = c.cap then 0x25a8 else 0x2574) ∧
      Hold c u i j a ∧ u.getReg .x15 = 1 ∧ u.mem = s.mem := by
  refine ⟨_,symRun_sound putCapRun putCap_at s hp (by trivial),?_,⟨⟨h.sp,h.fp,h.tree,h.row,
    h.right,h.index,h.cells,h.values⟩,h.leftId,h.val,h.indexR,h.signed⟩,h1,rfl⟩
  change (if s.getReg .x12 == s.getReg .x13 then 0x25a8#64 else 0x2574#64) = _
  have size := c.fits
  have eq : word k = word c.cap ↔ k = c.cap := by
    rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  simp only [hk,hn,beq_iff_eq,eq]
  rfl

theorem reload {c : Config} {s : MachineState} {i j a : ℕ}
    (hp : s.pc = 0x2574) (h : Hold c s i j a) (h1 : s.getReg .x15 = 1)
    (hm : Memory c s) :
    ∃ u, Steps keygenImage s 2 2 u ∧ u.pc = 0x24e4 ∧ OnPair c u i j a ∧
      u.mem = s.mem := by
  have p : s.getReg .x22 + 88#64 = rowAddr (2*c.t+1) 11 := by
    rw [h.right];exact row_offset _ 11
  have ob : putAgainRun.res.obligs s := by
    simp only [Result.obligs,putAgainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p]
    exact row_valid c.right (by decide)
  refine ⟨_,symRun_sound putAgainRun putAgain_at s hp ob,rfl,
    ⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,hm.move rfl,h1⟩,h.leftId,h.val,
    h.indexR,h.signed,?_⟩,rfl⟩
  change s.getMem (s.getReg .x22 + 88#64) = _
  rw [p,hm.right.count]

theorem written_count {c : Config} {s u : MachineState} {k x : ℕ}
    (hu : u.mem = (written s c k x).mem) (hk : k < c.cap) :
    u.getMem (rowAddr c.t 11) = word (k+1) := by
  have size := c.fits
  have h := Batch.write32_range (s:=s.setMem (rowAddr c.t 11) (word (k+1)))
    (i:=c.mid+k) Batch.cleanRoom (by omega) (BitVec.ofNat 32 x)
  have ht := c.range
  have lt : (rowAddr c.t 11).toNat < Batch.cleanBase := by
    rw [row_nat ht (show 11 < 14 by decide)]
    unfold Batch.cleanBase
    omega
  exact (congrFun hu _).trans ((h _ (Or.inl lt)).trans MachineState.getMem_setMem_eq)

theorem written_segment {c : Config} {s u : MachineState} {xs : List ℕ} {x : ℕ}
    (hu : u.mem = (written s c xs.length x).mem) (hk : xs.length < c.cap)
    (hxs : Batch.Segment s Batch.cleanBase c.mid xs) :
    Batch.Segment u Batch.cleanBase c.mid (xs++[x]) := by
  have size := c.fits
  have h := Batch.row_store (s:=s) (k:=11) c.range (by decide) (word (xs.length+1))
  have hv := hxs.stable Batch.cleanRoom (by omega) h (by decide)
  exact BatchJoin.seg_mem (hv.extend Batch.cleanRoom (by omega)) hu

theorem written_frame {c : Config} {s u : MachineState} {k x : ℕ}
    (hu : u.mem = (written s c k x).mem) (hk : k < c.cap)
    (q : Word) (hn : q ≠ rowAddr c.t 11)
    (hr : q.toNat < Batch.cleanBase ∨ Batch.cleanBase+4*86000 ≤ q.toNat) :
    u.getMem q = s.getMem q := by
  have size := c.fits
  have h := Batch.write32_range (s:=s.setMem (rowAddr c.t 11) (word (k+1)))
    (i:=c.mid+k) Batch.cleanRoom (by omega) (BitVec.ofNat 32 x)
  exact (congrFun hu _).trans ((h _ hr).trans (MachineState.getMem_setMem_ne hn))


/-- The current array is distinct from both child arrays, including when the
last 32-bit slot of one and the first slot of another share a doubleword. -/
def Separated (c : Config) (s : MachineState) (t : ℕ) (xs : List VT) :=
  ∃ m ids, ListView s t m ids xs ∧ (∀ i ∈ ids, i < c.lo) ∧ (m+ids.length ≤ c.mid ∨ c.mid+c.cap ≤ m)

theorem direct {s : MachineState} {t m lo : ℕ} {ids : List ℕ} {xs : List VT}
    (h : ListView s t m ids xs) (low : ∀ i ∈ ids, i < lo) : Child s t lo xs := by
  have hl := h.len
  have hb := h.bound
  refine ⟨by rw [h.count,hl],by omega,?_⟩
  intro k x he
  have hk : k < ids.length := by
    rw [hl];exact (List.getElem?_eq_some_iff.mp he).choose
  obtain ⟨hn,hi,hv⟩ := h.nodes k hk _ he
  refine ⟨ids[k],hn,hi,low _ (List.getElem_mem hk),hv,?_,?_⟩
  all_goals rw [h.mid,show word m + word k = word (m+k) from bv_ofNat_add _ _,index_shift]
  · exact ptr32_valid Batch.cleanRoom (by omega)
  · rw [h.segment k hk,BitVec.toNat_eq,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
    omega

theorem row_small {t j : ℕ} (ht : t < 1024) (hj : j < 14) :
    (rowAddr t j).toNat < Batch.cleanBase := by
  rw [row_nat ht hj]
  unfold Batch.cleanBase
  omega

theorem Separated.write {c : Config} {s u : MachineState} {t k a : ℕ} {xs : List VT}
    (h : Separated c s t xs) (ht : t < 1024) (hne : t ≠ c.t)
    (hu : u.mem = (written s c k a).mem) (hk : k < c.cap) : Separated c u t xs := by
  obtain ⟨m,ids,v,low,apart⟩ := h
  have hw (j : ℕ) (hj : j < 14) : u.getMem (rowAddr t j) = s.getMem (rowAddr t j) :=
    written_frame hu hk _ (Init.row_distinct ht c.range hj (by decide) (.inl hne))
      (.inl (row_small ht hj))
  have ht' := c.range
  have val (q : Word) (l : 1361064 ≤ q.toNat) (r : q.toNat < Batch.cleanBase) :
      u.getMem q = s.getMem q := written_frame hu hk q (by
        rw [ne_eq,BitVec.toNat_eq,row_nat ht' (by decide : 11 < 14)];omega) (.inl r)
  refine ⟨m,ids,⟨v.len,v.bound,by rw [hw _ (by decide),v.mid],
    (hw _ (by decide)).trans v.count,?_,?_⟩,low,apart⟩
  · intro j hj
    have size := c.fits
    have hb := v.bound
    let z := s.setMem (rowAddr c.t 11) (word (k+1))
    have hz : Stable s z 1246360 1361064 := Batch.row_store c.range (by decide) _
    have mem : u.getWord32 (ptr32 Batch.cleanBase (m+j)) =
        (written s c k a).getWord32 (ptr32 Batch.cleanBase (m+j)) := by
      simp only [MachineState.getWord32,MachineState.getMem,hu]
    rw [mem,written,Batch.word_away Batch.cleanRoom (by omega) (by omega) (by omega)]
    exact (hz.read32 Batch.cleanRoom (by omega) (by decide)).trans (v.segment j hj)
  · intro j hj x hx
    obtain ⟨hn,hi,hold⟩ := v.nodes j hj x hx
    refine ⟨hn,hi,?_⟩
    rw [KeyRoot.stored,val _ (by rw [value_nat hi];omega)
        (by rw [value_nat hi];unfold Batch.cleanBase;omega),
      val _ (by rw [second_nat hi];omega)
        (by rw [second_nat hi];unfold Batch.cleanBase;omega)]
    exact hold

theorem preserved {c : Config} {s u : MachineState} {k a : ℕ}
    (hm : Memory c s) (above : 8609064 ≤ c.p.toNat)
    (hl : Separated c s (2*c.t) c.xs) (hr : Separated c s (2*c.t+1) c.ys)
    (hu : u.mem = (written s c k a).mem) (hk : k < c.cap) :
    Memory c u := by
  have ht := c.range
  have hb := c.branch
  obtain ⟨_,_,l,ll,_⟩ := hl.write c.leftBound (by omega) hu hk
  obtain ⟨_,_,r,rr,_⟩ := hr.write c.right (by omega) hu hk
  have row (j : ℕ) (hj : j < 11) : u.getMem (rowAddr c.t j) = s.getMem (rowAddr c.t j) :=
    written_frame hu hk _ (Init.row_distinct ht ht (by omega) (by decide) (.inr (by omega)))
      (.inl (row_small ht (by omega)))
  have slot (j : ℕ) (hj : j ≤ 16) : u.getMem (cell c.p j) = s.getMem (cell c.p j) :=
    written_frame hu hk _ (by
      rw [ne_eq,BitVec.toNat_eq,cell_nat c.stack hj,row_nat ht (by decide : 11 < 14)];omega)
      (.inr (by rw [cell_nat c.stack hj];unfold Batch.cleanBase;omega))
  exact ⟨direct l ll,direct r rr,(row _ (by decide)).trans hm.mask,
    (row _ (by decide)).trans hm.cap,(slot _ (by decide)).trans hm.ptr,
    (slot _ (by decide)).trans hm.mid⟩


def row (c : Config) (x : VT) (ys : List VT) := Replay.newLeft c.bits x ys

/-- At a match the return address and arguments have been installed. The
remaining suffix starts strictly after the chosen column. -/
structure Requested (c : Config) (u : MachineState) (i j a b : ℕ) (p : VT × VT) : Prop where
  push : Push c u i j a b
  memory : Memory c u
  index : j < c.ys.length
  left : a < 160000
  right : b < 160000
  first : (KeyRoot.stored u a).Holds p.1.val
  second : (KeyRoot.stored u b).Holds p.2.val
  priorA : a < c.lo
  priorB : b < c.lo
  matchBits : agree c.bits p.1.val p.2.val = true

def Target (c : Config) (i a start : ℕ) (x : VT) (u : MachineState) (k n : ℕ)
    (z : List (VT × VT)) : Prop :=
  match z with
  | [] => Walking c u i ∧ u.pc = 0x25a8 ∧ k ≤ 18*n
  | p::ps => ∃ j b, Requested c u i j a b p ∧ start ≤ j ∧
      p.1 = x ∧ c.ys[j]? = some p.2 ∧ ps = row c x (c.ys.drop (j+1)) ∧
      k + 18*(c.ys.drop (j+1)).length ≤ 18*n + 5

theorem target_mono {c : Config} {i a j k n : ℕ} {u : MachineState}
    {x : VT} {z : List (VT × VT)}
    (h : Target c i a (j+1) x u k n z) : Target c i a j x u (18+k) (n+1) z := by
  cases z with
  | nil =>
    obtain ⟨hu,pu,b⟩ := h
    exact ⟨hu,pu,by omega⟩
  | cons p ps =>
    obtain ⟨r,b,req,hr,hx,hy,tail,cost⟩ := h
    exact ⟨r,b,req,by omega,hx,hy,tail,by omega⟩

theorem seek {c : Config} {s : MachineState} {i j a : ℕ} {x : VT}
    (ha : a < 160000) (alow : a < c.lo) (todo : List VT)
    (hp : s.pc = if todo = [] then 0x25a8 else 0x24ec)
    (h : OnPair c s i j a) (hx : (KeyRoot.stored s a).Holds x.val)
    (remaining : c.ys.drop j = todo) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Target c i a j x u k todo.length (row c x todo) := by
  induction todo generalizing j s with
  | nil =>
    exact ⟨s,0,Steps.refl _,rfl,h.toWalking,hp.trans (if_pos rfl),Nat.zero_le _⟩
  | cons y todo ih =>
    have hy : c.ys[j]? = some y := by rw [← List.head?_drop,remaining];rfl
    have hj : j < c.ys.length := (List.getElem?_eq_some_iff.mp hy).choose
    obtain ⟨v,b,hv,pv,gv,mv,hb,blow,rv,hyv⟩ :=
      right_load (hp.trans (if_neg (List.cons_ne_nil _ _))) h hy
    have get {u : MachineState} {z : VT} {d : ℕ} (hm : u.mem = s.mem)
        (hz : (KeyRoot.stored s d).Holds z.val) : (KeyRoot.stored u d).Holds z.val := by
      simpa only [KeyRoot.stored,MachineState.getMem,hm] using hz
    obtain ⟨w,hw,gw,rw',mw,pw⟩ := compare_load (x:=x) (y:=y) pv gv ha hb rv
      (get (z:=x) mv hx) (get (z:=y) mv hyv)
    have mm := mw.trans mv
    have rest : c.ys.drop (j+1) = todo := by rw [← List.drop_drop,remaining];rfl
    rw [row,Replay.newLeft,List.filter_cons]
    by_cases hit : agree c.bits x.val y.val = true
    · rw [if_pos hit,List.map_cons]
      obtain ⟨u,hu,eu,mu⟩ := push (pw.trans (if_pos hit)) gw hb rw'
      have eq := mu.trans mm
      refine ⟨_,_,(hv.trans hw).trans hu,eq,j,b,⟨eu,h.tables.move eq,hj,ha,hb,
        get (z:=x) eq hx,get (z:=y) eq hyv,alow,blow,hit⟩,le_rfl,rfl,hy,?_,?_⟩
      · rw [rest];rfl
      · rw [rest,List.length_cons];omega
    · rw [if_neg hit]
      obtain ⟨u,hu,gu,mu,pu⟩ := advance_right (pw.trans (if_neg hit)) gw hj
      have pc : u.pc = (if todo = [] then 0x25a8 else 0x24ec) := by
        have len := congrArg List.length rest
        rw [List.length_drop] at len
        rw [pu]
        split <;> split <;> first | rfl | (simp_all only [← List.length_eq_zero_iff,List.length_nil];omega)
      obtain ⟨r,k,hr,mr,er⟩ := ih pc gu (get (z:=x) (mu.trans mm) hx) rest
      exact ⟨_,_,((hv.trans hw).trans hu).trans hr,mr.trans (mu.trans mm),target_mono er⟩

theorem begin_row {c : Config} {s : MachineState} {i : ℕ} {x : VT}
    (hp : s.pc = 0x2498) (h : Walking c s i) (hx : c.xs[i]? = some x) :
    ∃ v u a k, Steps keygenImage s v v u ∧ u.mem = s.mem ∧ v ≤ 19+k ∧
      Target c i a 0 x u k c.ys.length (CleanScan.row c x c.ys) := by
  let v := brRepeatRun.res.toState s
  have adr : s.getReg .x22 + 88#64 = rowAddr (2*c.t+1) 11 := by rw [h.right];exact row_offset _ 11
  have ob : brRepeatRun.res.obligs s := by
    simp only [Result.obligs,brRepeatRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,adr]
    exact row_valid c.right (by decide)
  have sv := symRun_sound brRepeatRun brRepeat_at s hp ob
  have hd : Walking c v i :=
    ⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,h.tables.move rfl,h.one⟩
  have hc : v.getReg .x10 = word c.ys.length :=
    (congrArg s.getMem adr).trans h.tables.right.count
  have pc : v.pc = if c.ys = [] then 0x25a8 else 0x24a0 := by
    change (if v.getReg .x10 == 0#64 then 0x25a8#64 else 0x24a0#64) = _
    have hb := h.tables.right.bound
    have he : (word c.ys.length == 0#64) = true ↔ c.ys = [] := by
      rw [beq_iff_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero,
        ← List.length_eq_zero_iff];omega
    simp only [hc,he];rfl
  by_cases empty : c.ys = []
  · refine ⟨2,v,0,0,sv,rfl,by decide,?_⟩
    rw [empty]
    exact ⟨hd,pc.trans (if_pos empty),by decide⟩
  obtain ⟨w,a,sw,pw,hw,_,hb,alow,st,mw⟩ := left_load (pc.trans (if_neg empty)) hd hc hx
  obtain ⟨u,k,sk,hk,hu⟩ := seek (x:=x) hb alow c.ys
    (pw.trans (if_neg empty).symm) hw st rfl
  exact ⟨2+17+k,u,a,k,(sv.trans sw).trans sk,hk.trans mw,by omega,hu⟩

theorem next_row {c : Config} {s : MachineState} {i k : ℕ}
    (hk : s.getMem (rowAddr c.t 11) = word k) (hlim : k < c.cap)
    (hp : s.pc = 0x25a8) (h : Walking c s i) (hi : i < c.xs.length) :
    ∃ u, Steps keygenImage s 7 7 u ∧ u.mem = s.mem ∧ Walking c u (i+1) ∧
      u.pc = (if i+1 < c.xs.length then 0x2498 else 0x25c4) := by
  let v := brAdvanceRun.res.toState s
  have slot : s.getReg .x8 + 0xffffffffffffff88#64 = cell c.p 1 := by rw [h.fp,stack_addr]
  have adr : s.getReg .x19 + 88#64 = rowAddr c.t 11 := by rw [h.row];exact row_offset _ 11
  have obs : brAdvanceRun.res.obligs s := by
    simp only [Result.obligs,brAdvanceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      slot,h.row,show 0#64 = (0:Word) by rfl,add_zero,show rowAddr c.t 0 + 88#64 = rowAddr c.t 11 from row_offset c.t 11]
    exact ⟨cell_valid c.stack (by decide),row_valid c.range (by decide),row_valid c.range (by decide)⟩
  have sv := symRun_sound brAdvanceRun brAdvance_at s hp obs
  have pc : v.pc = 0x25b8 := by
    change (if s.getMem (s.getReg .x19 + 88#64) == s.getMem (s.getReg .x19)
      then 0x25c4#64 else 0x25b8#64) = _
    have size := c.fits
    have diff : (word k == word c.cap) = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq,beq_iff_eq,BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    rw [adr,h.row,hk,h.tables.cap,diff];rfl
  have left : v.getReg .x12 = rowAddr (2*c.t) 0 := (congrArg s.getMem slot).trans h.tables.ptr
  have endaddr : v.getReg .x12 + 88#64 = rowAddr (2*c.t) 11 := by rw [left];exact row_offset _ 11
  let u := brEndRun.res.toState v
  have obe : brEndRun.res.obligs v := by
    simp only [Result.obligs,brEndRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,endaddr]
    exact row_valid c.leftBound (by decide)
  have su := symRun_sound brEndRun brEnd_at _ pc obe
  have hj : u.getReg .x24 = word (i+1) := by
    change s.getReg .x24 + 1#64 = _
    rw [h.index];exact bv_ofNat_add _ _
  refine ⟨u,sv.trans su,rfl,
    ⟨⟨h.sp,h.fp,h.tree,h.row,h.right,hj,h.cells,h.values⟩,h.tables.move rfl,h.one⟩,?_⟩
  change (if (u.getReg .x24).ult (s.getMem (v.getReg .x12 + 88#64))
    then 0x2498#64 else 0x25c4#64) = _
  have hl := h.tables.left.bound
  have lt := index_lt (i:=i+1) (j:=c.xs.length) (by omega) (by omega)
  rw [hj,endaddr,h.tables.left.count]
  simp only [lt];rfl





def rectangle (c : Config) (n : ℕ) := (18*c.ys.length+26)*n

def suffix (c : Config) (i j : ℕ) (x : VT) :=
  row c x (c.ys.drop (j+1)) ++ pairs c.bits (c.xs.drop (i+1)) c.ys

def restCharge (c : Config) (i j : ℕ) :=
  18*(c.ys.drop (j+1)).length + 7 + rectangle c (c.xs.drop (i+1)).length

def Exit (c : Config) (s : MachineState) (spent left : ℕ)
    (z : List (VT × VT)) : Prop :=
  match z with
  | [] => (∃ i, Walking c s i) ∧ s.pc = 0x25c4 ∧ spent ≤ left
  | p::ps => ∃ i j a b, Requested c s i j a b p ∧ c.xs[i]? = some p.1 ∧
      c.ys[j]? = some p.2 ∧ ps = suffix c i j p.1 ∧
      spent + restCharge c i j ≤ left + 5

theorem next_pc {c : Config} {s : MachineState} {i : ℕ} {todo : List VT}
    (rest : c.xs.drop (i+1) = todo)
    (pu : s.pc = if i+1 < c.xs.length then 0x2498 else 0x25c4) :
    s.pc = (if todo = [] then 0x25c4 else 0x2498) := by
  have len := congrArg List.length rest
  rw [List.length_drop] at len
  rw [pu]
  split <;> split <;> first | rfl | (simp_all only [← List.length_eq_zero_iff,List.length_nil];omega)


theorem Exit.prepend {c : Config} {u : MachineState} {z : List (VT × VT)}
    {spent cost left d : ℕ} (h : Exit c u cost left z) (le : spent+left ≤ d) :
    Exit c u (spent+cost) d z := by
  cases z with
  | nil =>
    obtain ⟨w,pc,k⟩ := h
    exact ⟨w,pc,by omega⟩
  | cons p ps =>
    obtain ⟨i,j,a,b,req,hx,hy,rest,hk⟩ := h
    exact ⟨i,j,a,b,req,hx,hy,rest,by omega⟩

theorem rows {c : Config} {s : MachineState} {i n : ℕ} (todo : List VT)
    (hp : s.pc = if todo = [] then 0x25c4 else 0x2498)
    (h : Walking c s i) (rem : c.xs.drop i = todo)
    (hn : s.getMem (rowAddr c.t 11) = word n) (lim : n < c.cap) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Exit c u k (rectangle c todo.length) (pairs c.bits todo c.ys) := by
  induction todo generalizing i s with
  | nil => exact ⟨_,_,Steps.refl s,rfl,⟨i,h⟩,hp.trans (if_pos rfl),Nat.zero_le _⟩
  | cons x todo ih =>
    have hx : c.xs[i]? = some x := by rw [← List.head?_drop,rem];rfl
    have hi : i < c.xs.length := (List.getElem?_eq_some_iff.mp hx).choose
    obtain ⟨v,u,a,k,st,mem,hv,hit⟩ := begin_row (hp.trans (if_neg (List.cons_ne_nil _ _))) h hx
    have rest : c.xs.drop (i+1) = todo := by rw [← List.drop_drop,rem];rfl
    rw [show pairs c.bits (x::todo) c.ys = row c x c.ys ++ pairs c.bits todo c.ys from rfl]
    cases hz : row c x c.ys with
    | nil =>
      rw [hz] at hit
      obtain ⟨hu,pu,cost⟩ := hit
      obtain ⟨w,uw,mw,hw,pw⟩ := next_row ((congrFun mem _).trans hn) lim pu hu hi
      obtain ⟨z,l,wz,mz,hz'⟩ := ih (next_pc rest pw) hw rest
        ((congrFun (mw.trans mem) _).trans hn)
      refine ⟨_,_,(st.trans uw).trans wz,mz.trans (mw.trans mem),hz'.prepend ?_⟩
      rw [List.length_cons,rectangle,rectangle,Nat.mul_succ]
      omega
    | cons p ps =>
      rw [hz] at hit
      obtain ⟨j,b,request,_,eq,hy,rem',charge⟩ := hit
      refine ⟨_,_,st,mem,i,j,a,b,request,by rw [eq,hx],hy,?_,?_⟩
      · rw [suffix,rest,eq,rem'];rfl
      · rw [restCharge,rest,List.length_cons,rectangle,rectangle,Nat.mul_succ]
        omega



theorem resume {c : Config} {s : MachineState} {i j a n : ℕ} {x : VT}
    (hp : s.pc = 0x24e4) (h : OnPair c s i j a)
    (hx : c.xs[i]? = some x) (hj : j < c.ys.length)
    (ha : a < 160000) (alow : a < c.lo) (hold : (KeyRoot.stored s a).Holds x.val)
    (hn : s.getMem (rowAddr c.t 11) = word n) (lim : n < c.cap) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Exit c u k (2+restCharge c i j) (suffix c i j x) := by
  obtain ⟨v,sv,gv,mv,pv⟩ := advance_right hp h hj
  have pc : v.pc = (if c.ys.drop (j+1) = [] then 0x25a8 else 0x24ec) := by
    rw [pv]
    simp only [← List.length_eq_zero_iff,List.length_drop]
    split <;> split <;> first | rfl | omega
  have hv : (KeyRoot.stored v a).Holds x.val := by
    simpa only [KeyRoot.stored,MachineState.getMem,mv] using hold
  obtain ⟨u,k,vu,mu,hit⟩ := seek ha alow _ pc gv hv rfl
  unfold suffix
  cases hz : row c x (c.ys.drop (j+1)) with
  | nil =>
    rw [hz] at hit
    obtain ⟨hu,pu,cost⟩ := hit
    have hi := (List.getElem?_eq_some_iff.mp hx).choose
    obtain ⟨w,uw,mw,hw,pw⟩ :=
      next_row ((congrFun (mu.trans mv) _).trans hn) lim pu hu hi
    obtain ⟨z,l,wz,mz,ez⟩ := rows _ (next_pc rfl pw) hw rfl
      ((congrFun (mw.trans (mu.trans mv)) _).trans hn) lim
    refine ⟨_,_,((sv.trans vu).trans uw).trans wz,mz.trans (mw.trans (mu.trans mv)),ez.prepend ?_⟩
    rw [restCharge];omega
  | cons p ps =>
    rw [hz] at hit
    obtain ⟨r,b,req,_,eq,hy,tail,charge⟩ := hit
    refine ⟨_,_,sv.trans vu,mu.trans mv,i,r,a,b,req,by rw [eq,hx],hy,?_,?_⟩
    · rw [suffix,eq,tail];rfl
    · rw [restCharge,restCharge];omega

theorem full {c : Config} {s : MachineState} {i : ℕ}
    (hp : s.pc = 0x25a8) (h : Walking c s i) (hn : s.getMem (rowAddr c.t 11) = word c.cap) :
    ∃ v, Steps keygenImage s 4 4 v ∧ v.mem = s.mem ∧ Walking c v i ∧ v.pc = 0x25c4 := by
  have slot : s.getReg .x8 + 0xffffffffffffff88#64 = cell c.p 1 := by rw [h.fp,stack_addr]
  have adr : s.getReg .x19 + 88#64 = rowAddr c.t 11 := by rw [h.row];exact row_offset _ 11
  have obs : brAdvanceRun.res.obligs s := by
    simp only [Result.obligs,brAdvanceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      slot,h.row,show 0#64 = (0:Word) by rfl,add_zero,
      show rowAddr c.t 0 + 88#64 = rowAddr c.t 11 from row_offset c.t 11]
    exact ⟨cell_valid c.stack (by decide),row_valid c.range (by decide),row_valid c.range (by decide)⟩
  refine ⟨_,symRun_sound brAdvanceRun brAdvance_at s hp obs,rfl,
    ⟨⟨h.sp,h.fp,h.tree,h.row,h.right,h.index,h.cells,h.values⟩,h.tables.move rfl,h.one⟩,?_⟩
  change (if s.getMem (s.getReg .x19 + 88#64) == s.getMem (s.getReg .x19)
      then 0x25c4#64 else 0x25b8#64) = _
  rw [adr,h.row,hn,h.tables.cap,beq_self_eq_true];rfl


structure Base (c : Config) (s : MachineState) : Prop where
  sp : s.getReg .x2 = c.p
  fp : s.getReg .x8 = cell c.p 16
  tree : s.getReg .x9 = word c.t
  row : s.getReg .x19 = rowAddr c.t 0
  right : s.getReg .x22 = rowAddr (2*c.t+1) 0
  tables : Memory c s

theorem Walking.base {c : Config} {s : MachineState} {i : ℕ} (h : Walking c s i) :
    Base c s := ⟨h.sp,h.fp,h.tree,h.row,h.right,h.tables⟩

/-- A physical stop, or the next call and the remaining capped list of pairs.
Charge five extra cycles at each call after accounting for the column. -/
def Capped (c : Config) (s : MachineState) (spent left n : ℕ)
    (z : List (VT × VT)) : Prop :=
  match z with
  | [] => Base c s ∧ s.pc = 0x25c4 ∧ spent ≤ left
  | p::ps => ∃ i j a b, Requested c s i j a b p ∧ c.xs[i]? = some p.1 ∧
      c.ys[j]? = some p.2 ∧ ps = (suffix c i j p.1).take (n-1) ∧
      spent + restCharge c i j ≤ left + 5 ∧ 0 < n

theorem Exit.take {c : Config} {s : MachineState} {k left n : ℕ} {ps : List (VT × VT)}
    (h : Exit c s k left ps) (hn : 0 < n) : Capped c s k left n (ps.take n) := by
  cases n with
  | zero => omega
  | succ n =>
    cases ps with
    | nil =>
      obtain ⟨⟨i,w⟩,pc,cost⟩ := h
      exact ⟨w.base,pc,cost⟩
    | cons p ps =>
      obtain ⟨i,j,a,b,q,hx,hy,r,t⟩ := h
      exact ⟨i,j,a,b,q,hx,hy,by rw [r];rfl,t,hn⟩

theorem saved_node {c : Config} {s u : MachineState} {k x a : ℕ} {v : Node}
    (hu : u.mem = (written s c k x).mem) (hk : k < c.cap)
    (ha : a < 160000) (h : (KeyRoot.stored s a).Holds v) :
    (KeyRoot.stored u a).Holds v := by
  have ht := c.range
  have hold (q : Word) (lo : 1361064 ≤ q.toNat) (hi : q.toNat < Batch.cleanBase) :
      u.getMem q = s.getMem q := written_frame hu hk q (by
        rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 11 < 14)];omega) (.inl hi)
  rw [KeyRoot.stored,hold _ (by rw [value_nat ha];omega)
      (by rw [value_nat ha];unfold Batch.cleanBase;omega),
    hold _ (by rw [second_nat ha];omega)
      (by rw [second_nat ha];unfold Batch.cleanBase;omega)]
  exact h

theorem after {c : Config} {s w : MachineState} {i j a b k x : ℕ} {p : Word}
    {z : VT × VT} (r : Requested c s i j a b z)
    (hi : c.xs[i]? = some z.1) (sp : cell p 20 = c.p)
    (ret : Insert.Returned s w p x) (hm : Memory c w)
    (above : 8609064 ≤ c.p.toNat) (hl : Separated c w (2*c.t) c.xs)
    (hr : Separated c w (2*c.t+1) c.ys)
    (left : (KeyRoot.stored w a).Holds z.1.val)
    (hk : w.getMem (rowAddr c.t 11) = word k) (lim : k < c.cap) :
    let n := c.cap-(k+1)
    ∃ u v, Steps keygenImage w v v u ∧ u.mem = (written w c k x).mem ∧
      Capped c u v (15+restCharge c i j) n ((suffix c i j z.1).take n) := by
  obtain ⟨pw,hw,hx⟩ := r.push.back sp ret
  obtain ⟨v,wv,pv,hv,kv,nv,one,mv⟩ := publish pw hw hm hx hk lim above
  obtain ⟨u,vu,pu,hu,ou,mu⟩ := cap pv hv one kv nv lim
  have eq := mu.trans mv
  have tables := preserved hm above hl hr eq lim
  have count := written_count eq lim
  dsimp only
  by_cases endRow : k+1 = c.cap
  · rw [if_pos endRow] at pu
    have g : Walking c u i := ⟨hu.toSaved,tables,ou⟩
    obtain ⟨t,ut,mt,gt,pt⟩ := full pu g (count.trans (congrArg word endRow))
    rw [show c.cap - (k+1) = 0 by omega,List.take_zero]
    exact ⟨_,_,(wv.trans vu).trans ut,mt.trans eq,gt.base,pt,by omega⟩
  · rw [if_neg endRow] at pu
    obtain ⟨t,ut,pt,gt,mt⟩ := reload pu hu ou tables
    have eq' := mt.trans eq
    obtain ⟨f,d,tf,mf,exit⟩ := resume pt gt hi r.index r.left r.priorA
      (saved_node eq' lim r.left left) (written_count eq' lim) (by omega)
    refine ⟨_,_,((wv.trans vu).trans ut).trans tf,mf.trans eq',?_⟩
    exact (exit.prepend (by omega)).take (by omega)



def candidates (c : Config) := (pairs c.bits c.xs c.ys).take c.cap

theorem start {c : Config} {s : MachineState}
    (hp : s.pc = 0x2478) (h : Base c s)
    (left : s.getReg .x16 = rowAddr (2*c.t) 0)
    (zero : s.getMem (rowAddr c.t 11) = 0) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Capped c u k (8+rectangle c c.xs.length) c.cap (candidates c) := by
  let v := brCountRun.res.toState s
  have adr : s.getReg .x16 + 88#64 = rowAddr (2*c.t) 11 := by
    rw [left];exact row_offset _ 11
  have sv := symRun_sound brCountRun brCount_at s hp (by
    simp only [Result.obligs,brCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,adr]
    exact row_valid c.leftBound (by decide))
  have pc : v.pc = if c.xs = [] then 0x25c4 else 0x2480 := by
    change (if s.getMem (s.getReg .x16 + 88#64) == 0#64 then 0x25c4#64 else 0x2480#64) = _
    have hb := h.tables.left.bound
    have he : (word c.xs.length == 0#64) = true ↔ c.xs = [] := by
      rw [beq_iff_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero,
        ← List.length_eq_zero_iff];omega
    simp only [adr,h.tables.left.count,he];rfl
  by_cases empty : c.xs = []
  · have h0 : candidates c = [] := by simp [candidates,pairs,empty]
    rw [h0]
    exact ⟨v,2,sv,rfl,⟨h.sp,h.fp,h.tree,h.row,h.right,h.tables.move rfl⟩,
      pc.trans (if_pos empty),by omega⟩
  let w := brInitialRun.res.toState v
  have vw := symRun_sound brInitialRun brInitial_at v (pc.trans (if_neg empty)) (by trivial)
  have hw : Walking c w 0 :=
    ⟨⟨h.sp,h.fp,h.tree,h.row,h.right,rfl,rfl,rfl⟩,h.tables.move rfl,rfl⟩
  have pw : w.pc = (if c.xs = [] then 0x25c4 else 0x2498) := by rw [if_neg empty];rfl
  obtain ⟨u,k,wu,mu,eu⟩ := rows _ pw hw (List.drop_zero) zero c.positive
  exact ⟨_,8+k,(sv.trans vw).trans wu,mu,(eu.prepend le_rfl).take c.positive⟩

theorem leave {c : Config} {s : MachineState} {k left n : ℕ} {is : List ℕ}
    (h : Capped c s k left n [])
    (len : is.length ≤ c.cap) (cnt : s.getMem (rowAddr c.t 11) = word is.length)
    (ok : ∀ i ∈ is, i < 160000) (seg : Batch.Segment s Batch.cleanBase c.mid is) :
    ∃ v, Steps keygenImage s 2 2 v ∧ v.mem = s.mem ∧
      BatchJoin.Start v c.p c.t c.mid is ∧ k ≤ left := by
  obtain ⟨h,hp,le⟩ := h
  have size := c.fits
  refine ⟨_,symRun_sound brLeaveRun brLeave_at s hp (by trivial),rfl,
    ⟨c.range,c.stack,?_,h.sp,h.fp,h.row,cnt,h.tables.mid,by omega,ok,
      BatchJoin.seg_mem seg rfl⟩,le⟩
  change (if s.getReg .x9 == 1#64 then 0x26e4#64 else 0x25cc#64) = _
  rw [h.tree,nonroot];rfl

end CleanScan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
