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
