import ShrincsGolfCandidate.Match.Tapered.MachineQueue
import ShrincsGolfCandidate.Match.Tapered.MachineBatch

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
namespace Discover
open Init (word rowAddr row_valid row_offset row_nat)
open S2769 (VT pairs agree)
set_option maxHeartbeats 1200000


/-- 4 instructions, 4 ordinary cycles. -/
def fSumCode : List (BitVec 32) := [
  0x05083503#32, 0x050b3583#32, 0x40a00633#32, 0x28c59863#32]

shrincs_block fSumRun := symRun {noAlias := true} fSumCode 0x2468#64 4

theorem fSum_at : CodeAt keygenImage 0x2468#64 fSumCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def fSetupCode : List (BitVec 32) := [
  0x00000913#32, 0x0078ec37#32, 0xda8c0c13#32, 0x0014c8b7#32, 0x4a888893#32,
  0x0100006f#32]

shrincs_block fSetupRun := symRun {noAlias := true} fSetupCode 0x2704#64 6

theorem fSetup_at : CodeAt keygenImage 0x2704#64 fSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def fNextCode : List (BitVec 32) := [
  0x00190913#32, 0x00a58633#32, 0xd4c97ae3#32]

shrincs_block fNextRun := symRun {noAlias := true} fNextCode 0x271c#64 3

theorem fNext_at : CodeAt keygenImage 0x271c#64 fNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def fSideCode : List (BitVec 32) := [
  0x00197d13#32, 0x00080693#32, 0x000b0d93#32, 0x000d0663#32]

shrincs_block fSideRun := symRun {noAlias := true} fSideCode 0x2728#64 4

theorem fSide_at : CodeAt keygenImage 0x2728#64 fSideCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def fOddCode : List (BitVec 32) := [
  0x000b0693#32, 0x00080d93#32]

shrincs_block fOddRun := symRun {noAlias := true} fOddCode 0x2738#64 2

theorem fOdd_at : CodeAt keygenImage 0x2738#64 fOddCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def fSizeCode : List (BitVec 32) := [
  0x0506b603#32, 0x00195713#32, 0xfcc77ae3#32]

shrincs_block fSizeRun := symRun {noAlias := true} fSizeCode 0x2740#64 3

theorem fSize_at : CodeAt keygenImage 0x2740#64 fSizeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def fOtherCode : List (BitVec 32) := [
  0x050db603#32, 0x0509b583#32, 0x0e060463#32]

shrincs_block fOtherRun := symRun {noAlias := true} fOtherCode 0x274c#64 3

theorem fOther_at : CodeAt keygenImage 0x274c#64 fOtherCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def fZeroCode : List (BitVec 32) := [
  0x01a70bb3#32, 0x0e0b8063#32]

shrincs_block fZeroRun := symRun {noAlias := true} fZeroCode 0x2758#64 2

theorem fZero_at : CodeAt keygenImage 0x2758#64 fZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def fSrcCode : List (BitVec 32) := [
  0x0286b503#32, 0x00155513#32, 0x00e50533#32, 0x00251513#32, 0x00ac0533#32]

shrincs_block fSrcRun := symRun {noAlias := true} fSrcCode 0x2760#64 5

theorem fSrc_at : CodeAt keygenImage 0x2760#64 fSrcCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def fLeftCode : List (BitVec 32) := [
  0x00056a83#32]

shrincs_block fLeftRun := symRun {noAlias := true} fLeftCode 0x2774#64 1

theorem fLeft_at : CodeAt keygenImage 0x2774#64 fLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def fHoldCode : List (BitVec 32) := [
  0x003a9513#32, 0x005a9693#32, 0x40a686b3#32, 0x00d88cb3#32, 0x00100513#32]

shrincs_block fHoldRun := symRun {noAlias := true} fHoldCode 0x2778#64 5

theorem fHold_at : CodeAt keygenImage 0x2778#64 fHoldCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def fLimitCode : List (BitVec 32) := [
  0x0009b683#32, 0x0ad5f663#32]

shrincs_block fLimitRun := symRun {noAlias := true} fLimitCode 0x278c#64 2

theorem fLimit_at : CodeAt keygenImage 0x278c#64 fLimitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def fDstCode : List (BitVec 32) := [
  0x00050a13#32, 0x028db503#32, 0x00155513#32, 0x00aa0533#32, 0x00251513#32,
  0x01850533#32]

shrincs_block fDstRun := symRun {noAlias := true} fDstCode 0x2794#64 6

theorem fDst_at : CodeAt keygenImage 0x2794#64 fDstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def fRightCode : List (BitVec 32) := [
  0xffc56503#32]

shrincs_block fRightRun := symRun {noAlias := true} fRightCode 0x27ac#64 1

theorem fRight_at : CodeAt keygenImage 0x27ac#64 fRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def fCompareCode : List (BitVec 32) := [
  0x000cb683#32, 0x00351713#32, 0x00551793#32, 0x40e787b3#32, 0x00f887b3#32,
  0x0007b703#32, 0x0089b783#32, 0x00d746b3#32, 0x00f6f6b3#32, 0x04069e63#32]

shrincs_block fCompareRun := symRun {noAlias := true} fCompareCode 0x27b0#64 10

theorem fCompare_at : CodeAt keygenImage 0x27b0#64 fCompareCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def fSelectCode : List (BitVec 32) := [
  0x000d0863#32]

shrincs_block fSelectRun := symRun {noAlias := true} fSelectCode 0x27d8#64 1

theorem fSelect_at : CodeAt keygenImage 0x27d8#64 fSelectCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def fSwapCode : List (BitVec 32) := [
  0x00050593#32, 0x000a8513#32, 0x0080006f#32]

shrincs_block fSwapRun := symRun {noAlias := true} fSwapCode 0x27dc#64 3

theorem fSwap_at : CodeAt keygenImage 0x27dc#64 fSwapCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def fNoSwapCode : List (BitVec 32) := [
  0x000a8593#32]

shrincs_block fNoSwapRun := symRun {noAlias := true} fNoSwapCode 0x27e8#64 1

theorem fNoSwap_at : CodeAt keygenImage 0x27e8#64 fNoSwapCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def fRequestCode : List (BitVec 32) := [
  0x0005859b#32, 0x0005061b#32, 0x00100693#32, 0x00048513#32, 0x00000097#32,
  0x160080e7#32]

shrincs_block fRequestRun := symRun {noAlias := true} fRequestCode 0x27ec#64 6

theorem fRequest_at : CodeAt keygenImage 0x27ec#64 fRequestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def fCountCode : List (BitVec 32) := [
  0x0509b603#32, 0x00160593#32, 0x04b9b823#32, 0xf9043683#32, 0x00d606b3#32,
  0x050db603#32, 0x00269693#32, 0x00dc06b3#32]

shrincs_block fCountRun := symRun {noAlias := true} fCountCode 0x2804#64 8

theorem fCount_at : CodeAt keygenImage 0x2804#64 fCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def fWriteCode : List (BitVec 32) := [
  0x00a6a023#32]

shrincs_block fWriteRun := symRun {noAlias := true} fWriteCode 0x2824#64 1

theorem fWrite_at : CodeAt keygenImage 0x2824#64 fWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def fValueCode : List (BitVec 32) := [
  0x0014c8b7#32, 0x4a888893#32]

shrincs_block fValueRun := symRun {noAlias := true} fValueCode 0x2828#64 2

theorem fValue_at : CodeAt keygenImage 0x2828#64 fValueCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def fTestCode : List (BitVec 32) := [
  0x00ca7663#32]

shrincs_block fTestRun := symRun {noAlias := true} fTestCode 0x2830#64 1

theorem fTest_at : CodeAt keygenImage 0x2830#64 fTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def fMoreCode : List (BitVec 32) := [
  0x001a0513#32, 0xf57a6ae3#32]

shrincs_block fMoreRun := symRun {noAlias := true} fMoreCode 0x2834#64 2

theorem fMore_at : CodeAt keygenImage 0x2834#64 fMoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def fCloseCode : List (BitVec 32) := [
  0x0009b503#32, 0xf8843803#32, 0xc2a58ae3#32]

shrincs_block fCloseRun := symRun {noAlias := true} fCloseCode 0x283c#64 3

theorem fClose_at : CodeAt keygenImage 0x283c#64 fCloseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def fRepeatCode : List (BitVec 32) := [
  0x05083503#32, 0x050b3583#32, 0xecdff06f#32]

shrincs_block fRepeatRun := symRun {noAlias := true} fRepeatCode 0x2848#64 3

theorem fRepeat_at : CodeAt keygenImage 0x2848#64 fRepeatCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)



/-- Alternating discovery order. Each step visits one new source entry and
the prefix of the opposite row already visible to the lazy algorithm. -/
structure Config where
  p : Word
  t : ℕ
  bits : ℕ
  cap : ℕ
  mid : ℕ
  xs : List Node
  ys : List Node
  stack : room p 16
  branch : 1 < t
  right : 2*t+1 < 1024
  mask : bits ≤ 64
  positive : 0 < cap
  fits : mid+cap ≤ 86000
  lo : ℕ

def Config.count (c : Config) := c.xs.length + c.ys.length
def Config.X (c : Config) (d : ℕ) := if d%2 = 0 then c.xs else c.ys
def Config.Y (c : Config) (d : ℕ) := if d%2 = 0 then c.ys else c.xs
def Config.src (c : Config) (d : ℕ) := if d%2 = 0 then 2*c.t else 2*c.t+1
def Config.dst (c : Config) (d : ℕ) := if d%2 = 0 then 2*c.t+1 else 2*c.t
def width (d : ℕ) := d/2 + d%2
def order {α : Type} (d : ℕ) (x y : α) := if d%2 = 0 then (x,y) else (y,x)
def row (c : Config) (d : ℕ) (x : Node) (ys : List Node) :=
  (ys.filter fun y => agree c.bits x y).map (fun y => order d x y)

theorem Config.range (c : Config) : c.t < 1024 := by have := c.right;omega
theorem Config.left (c : Config) : 2*c.t < 1024 := by have := c.right;omega
theorem Config.src_lt (c : Config) (d : ℕ) : c.src d < 1024 := by
  unfold src;split;exact c.left;exact c.right

theorem Config.dst_lt (c : Config) (d : ℕ) : c.dst d < 1024 := by
  unfold dst;split;exact c.right;exact c.left

theorem new_pairs (c : Config) (d : ℕ) :
    newp (agree c.bits) c.xs c.ys d =
      (c.X d)[d/2]?.toList.flatMap (fun x => row c d x ((c.Y d).take (width d))) := by
  by_cases even : d%2 = 0
  · simp only [newp,Config.X,Config.Y,row,order,width,even,if_true,add_zero]
  · have odd : d%2 = 1 := by omega
    have eq (x y : Node) : agree c.bits x y = agree c.bits y x := by
      apply Bool.eq_iff_iff.mpr
      rw [agree,agree,beq_iff_eq,beq_iff_eq,eq_comm]
    simp only [newp,Config.X,Config.Y,row,order,width,odd,if_neg (by decide : ¬(1:ℕ) = 0)]
    congr 1
    funext x
    simp only [eq x]

def rest (c : Config) (d n : ℕ) :=
  (List.range' d n).flatMap (newp (agree c.bits) c.xs c.ys)

theorem rest_cons (c : Config) (d n : ℕ) :
    rest c d (n+1) = newp (agree c.bits) c.xs c.ys d ++ rest c (d+1) n := by
  simp [rest,List.range'_succ]

theorem rest_disc (c : Config) (n : ℕ) :
    rest c 0 n = disc (agree c.bits) c.xs c.ys n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [disc,← ih]
    simp [rest,← List.range_eq_range',List.range_succ]

theorem full (c : Config) :
    (rest c 0 c.count).take c.cap = S2769.dl c.bits c.cap c.xs c.ys := by
  rw [rest_disc];rfl




def visible (c : Config) (d : ℕ) := (c.Y d).take (width d)

def covered (c : Config) (d : ℕ) :=
  min c.xs.length ((d+1)/2) * min c.ys.length (d/2)

def span (c : Config) (d : ℕ) :=
  if d/2 < (c.X d).length then (visible c d).length else 0

theorem covered_le (c : Config) (d : ℕ) :
    covered c d ≤ c.xs.length*c.ys.length :=
  Nat.mul_le_mul (min_le_left ..) (min_le_left ..)

theorem increment (c : Config) (d : ℕ) :
    covered c (d+1) = covered c d + span c d := by
  have h : (d+1+1)/2 = d/2+1 := by omega
  by_cases even : d%2 = 0
  · simp only [covered,span,visible,Config.X,Config.Y,even,if_true,h,
      show (d+1)/2 = d/2 by omega,List.length_take,width,Nat.add_zero]
    by_cases fit : d/2 < c.xs.length
    · rw [if_pos fit,min_eq_right fit,min_eq_right fit.le,Nat.succ_mul,min_comm (d/2)]
    · rw [if_neg fit,min_eq_left (by omega : c.xs.length ≤ d/2+1),
        min_eq_left (by omega : c.xs.length ≤ d/2),add_zero]
  · have odd : d%2 = 1 := by omega
    simp only [covered,span,visible,Config.X,Config.Y,if_neg even,h,
      show (d+1)/2 = d/2+1 by omega,List.length_take,width]
    rw [odd]
    by_cases fit : d/2 < c.ys.length
    · rw [if_pos fit,show min c.ys.length (d/2+1) = d/2+1 from min_eq_right fit,
        show min c.ys.length (d/2) = d/2 from min_eq_right fit.le,Nat.mul_succ,
        min_comm (d/2+1)]
    · rw [if_neg fit,min_eq_left (by omega : c.ys.length ≤ d/2+1),
        min_eq_left (by omega : c.ys.length ≤ d/2),add_zero]

def fuel (c : Config) (d : ℕ) :=
  45*(c.count-d) + 26*(c.xs.length*c.ys.length-covered c d)

theorem fuel_start (c : Config) :
    fuel c 0 = 45*c.count + 26*(c.xs.length*c.ys.length) := by simp [fuel,covered]

theorem fuel_next (c : Config) (d : ℕ) (hd : d < c.count) :
    fuel c d = 45 + 26*span c d + fuel c (d+1) := by
  have hi := covered_le c (d+1)
  rw [increment] at hi
  unfold fuel
  rw [increment]
  omega

theorem visible_len (c : Config) (d : ℕ) :
    (visible c d).length = min (width d) (c.Y d).length := List.length_take

theorem visible_at {c : Config} {d k : ℕ} {v : Node} (h : (visible c d)[k]? = some v) :
    (c.Y d)[k]? = some v ∧ k < width d := by
  have n := (List.getElem?_eq_some_iff.mp h).choose
  rw [visible_len] at n
  rw [visible,List.getElem?_take,if_pos (by omega)] at h
  exact ⟨h,by omega⟩


structure Side (s : MachineState) (t lo : ℕ) (xs : List Node) : Prop where
  count : s.getMem (rowAddr t 10) = word xs.length
  bound : xs.length ≤ 86000
  data : ∀ j x, xs[j]? = some x → ∃ i,
    0 < i ∧ i < 160000 ∧ i < lo ∧ (KeyRoot.stored s i).Holds x ∧
    accessValid (word Batch.firstBase + (((s.getMem (rowAddr t 5) >>> 1) + word j) <<< 2)) 4 = true ∧
    (s.getWord32 (word Batch.firstBase + (((s.getMem (rowAddr t 5) >>> 1) + word j) <<< 2))).zeroExtend 64 =
      word i

theorem side {s : MachineState} {t m lo : ℕ} {is : List ℕ}
    (count : s.getMem (rowAddr t 10) = word is.length)
    (mid : s.getMem (rowAddr t 5) >>> 1 = word m) (bound : m+is.length ≤ 86000)
    (seg : Batch.Segment s Batch.firstBase m is) (ok : ∀ i ∈ is, 0 < i ∧ i < 160000 ∧ i < lo) :
    Side s t lo (is.map (Insert.value s)) := by
  refine ⟨by rw [List.length_map,count],by rw [List.length_map];omega,?_⟩
  intro j x h
  have hj := (List.getElem?_eq_some_iff.mp h).choose
  rw [List.getElem?_eq_getElem hj,List.getElem_map,Option.some.injEq] at h
  rw [List.length_map] at hj
  obtain ⟨hn,hi,low⟩ := ok _ (List.getElem_mem hj)
  refine ⟨is[j],hn,hi,low,⟨h,by change (0:Word).toNat < 2;decide⟩,?_,?_⟩
  all_goals rw [mid,show word m + word j = word (m+j) from bv_ofNat_add _ _,index_shift]
  · exact ptr32_valid Batch.firstRoom (by omega)
  · rw [seg _ hj,BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      word,BitVec.toNat_ofNat]
    omega

theorem Side.move {s u : MachineState} {t lo : ℕ} {xs : List Node}
    (h : Side s t lo xs) (hm : u.mem = s.mem) : Side u t lo xs := by
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨(congrFun hm _).trans ha,hb,by
    simpa only [KeyRoot.stored,MachineState.getWord32,MachineState.getMem,hm] using hc⟩

structure Memory (c : Config) (s : MachineState) : Prop where
  left : Side s (2*c.t) c.lo c.xs
  right : Side s (2*c.t+1) c.lo c.ys
  mask : s.getMem (rowAddr c.t 1) = word (2^c.bits-1)
  cap : s.getMem (rowAddr c.t 0) = word c.cap
  ptr : s.getMem (cell c.p 1) = rowAddr (2*c.t) 0
  mid : s.getMem (cell c.p 2) = word c.mid

theorem Memory.move {c : Config} {s u : MachineState} (h : Memory c s) (hm : u.mem = s.mem) :
    Memory c u :=
  ⟨h.left.move hm,h.right.move hm,(congrFun hm _).trans h.mask,(congrFun hm _).trans h.cap,
    (congrFun hm _).trans h.ptr,(congrFun hm _).trans h.mid⟩

theorem Memory.x {c : Config} {s : MachineState} (h : Memory c s) (d : ℕ) :
    Side s (c.src d) c.lo (c.X d) := by unfold Config.src Config.X;split;exact h.left;exact h.right

theorem Memory.y {c : Config} {s : MachineState} (h : Memory c s) (d : ℕ) :
    Side s (c.dst d) c.lo (c.Y d) := by unfold Config.dst Config.Y;split;exact h.right;exact h.left


structure Base (c : Config) (s : MachineState) : Prop where
  sp : s.getReg .x2 = c.p
  fp : s.getReg .x8 = cell c.p 16
  tree : s.getReg .x9 = word c.t
  row : s.getReg .x19 = rowAddr c.t 0
  right : s.getReg .x22 = rowAddr (2*c.t+1) 0

structure Cursor (c : Config) (s : MachineState) (d : ℕ) : Prop extends Base c s where
  stage : s.getReg .x18 = word d
  cells : s.getReg .x24 = word Batch.firstBase

structure Fixed (c : Config) (s : MachineState) (d a : ℕ) : Prop extends Cursor c s d where
  id : s.getReg .x21 = word a
  val : s.getReg .x25 = valPtr a
  limit : s.getReg .x23 = word (width d)
  parity : s.getReg .x26 = word (d%2)
  dst : s.getReg .x27 = rowAddr (c.dst d) 0

structure Inner (c : Config) (s : MachineState) (d a j : ℕ) : Prop extends Fixed c s d a where
  tables : Memory c s
  values : s.getReg .x17 = valBase
  index : s.getReg .x10 = word (j+1)
  count : s.getReg .x12 = word (c.Y d).length

structure Loaded (c : Config) (s : MachineState) (d a j : ℕ) : Prop extends Fixed c s d a where
  tables : Memory c s
  values : s.getReg .x17 = valBase
  column : s.getReg .x20 = word (j+1)
  count : s.getReg .x12 = word (c.Y d).length

theorem ptr_minus (m : Word) (j : ℕ) :
    ((word (j+1) + m) <<< 2) + word Batch.firstBase + signExtend12 0xffc =
      word Batch.firstBase + ((m + word j) <<< 2) := by
  rw [show word (j+1) = word j + word 1 from (bv_ofNat_add _ _).symm,
    add_comm (word j + word 1) m,← add_assoc m,BitVec.shiftLeft_add_distrib,
    add_comm _ (word Batch.firstBase),add_assoc (word Batch.firstBase),add_assoc]
  rw [show (word 1 <<< 2) + signExtend12 0xffc = (0:Word) by decide, add_zero]

theorem load {c : Config} {s : MachineState} {d a j : ℕ} {y : Node}
    (hp : s.pc = 0x2794) (h : Inner c s d a j) (hy : (c.Y d)[j]? = some y) :
    ∃ u b, Steps keygenImage s 7 7 u ∧ Loaded c u d a j ∧ u.pc = 0x27b0 ∧
      u.mem = s.mem ∧ b < 160000 ∧ b < c.lo ∧ u.getReg .x10 = word b ∧
      (KeyRoot.stored s b).Holds y ∧ u.getReg .x11 = s.getReg .x11 := by
  obtain ⟨b,_,hb,blow,stored,ok,val⟩ := (h.tables.y d).data _ _ hy
  let v := fDstRun.res.toState s
  have off : s.getReg .x27 + 40#64 = rowAddr (c.dst d) 5 := by rw [h.dst];exact row_offset _ 5
  have ob : fDstRun.res.obligs s := by
    simp only [Result.obligs,fDstRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid (c.dst_lt d) (by decide)
  have ptr : v.getReg .x10 + signExtend12 0xffc = word Batch.firstBase +
      (((s.getMem (rowAddr (c.dst d) 5) >>> 1) + word j) <<< 2) := by
    change ((s.getReg .x10 + (s.getMem (s.getReg .x27 + 40#64) >>> 1)) <<< 2)
      + s.getReg .x24 + signExtend12 0xffc = _
    rw [off,h.index,h.cells,ptr_minus]
  have hs := symRun_sound fDstRun fDst_at s hp ob
  have hf : fetch keygenImage v = some (.base (.LWU .x10 .x10 0xffc)) :=
    CodeAt.fetch_at fRight_at 0 0xffc56503#32 rfl v rfl
  have hw := Pairs.lwu_offset hf ptr ok
  refine ⟨_,b,hs.trans hw,
    ⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.id,h.val,h.limit,h.parity,h.dst⟩,
    h.tables.move rfl,h.values,h.index,h.count⟩,rfl,rfl,hb,blow,val,stored,rfl⟩


theorem val_valid {i : ℕ} (h : i < 160000) : accessValid (valPtr i) 8 = true :=
  cell_valid val_room (by omega)

theorem compare_load {c : Config} {s : MachineState} {d a j b : ℕ} {x y : Node}
    (hp : s.pc = 0x27b0) (h : Loaded c s d a j)
    (ha : a < 160000) (hb : b < 160000) (hr : s.getReg .x10 = word b)
    (hx : (KeyRoot.stored s a).Holds x) (hy : (KeyRoot.stored s b).Holds y) :
    ∃ u, Steps keygenImage s 10 10 u ∧ Loaded c u d a j ∧
      u.getReg .x10 = word b ∧ u.mem = s.mem ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.pc = (if agree c.bits x y then 0x27d8 else 0x2830) := by
  let u := fCompareRun.res.toState s
  have row : s.getReg .x19 + 8#64 = rowAddr c.t 1 := by rw [h.row];exact row_offset _ 1
  have addr : s.getReg .x17 + ((s.getReg .x10 <<< 5) - (s.getReg .x10 <<< 3)) = valPtr b := by rw [h.values,hr,val_index]
  have ob : fCompareRun.res.obligs s := by
    simp only [Result.obligs,fCompareRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,row,show 0#64 = (0:Word) by rfl,add_zero,h.val,
      show (5#64).toNat % 64 = 5 by rfl,show (3#64).toNat % 64 = 3 by rfl,addr]
    exact ⟨row_valid c.range (by decide),val_valid hb,val_valid ha⟩
  refine ⟨u,symRun_sound fCompareRun fCompare_at s hp ob,
    ⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.id,h.val,h.limit,h.parity,h.dst⟩,
    h.tables.move rfl,h.values,h.column,h.count⟩,hr,rfl,rfl,?_⟩
  have eq := Queue.match_agree c.mask h.tables.mask hx hy
  change (if (((s.getMem (s.getReg .x17 + ((s.getReg .x10 <<< 5) -
    (s.getReg .x10 <<< 3))) ^^^ s.getMem (s.getReg .x25)) &&&
    s.getMem (s.getReg .x19 + 8#64)) != 0#64) then 0x2830#64 else 0x27d8#64) = _
  rw [addr,h.val,row,BitVec.xor_comm]
  change (if Fill.matchBits s c.t a b != 0#64 then 0x2830#64 else 0x27d8#64) = _
  by_cases he : agree c.bits x y = true
  · rw [if_pos he,eq.mpr he];rfl
  · rw [if_neg he,if_pos (bne_iff_ne.mpr (mt eq.mp he))];rfl




structure Arguments (c : Config) (s : MachineState) (d a b j : ℕ) : Prop
    extends Fixed c s d a where
  column : s.getReg .x20 = word (j+1)
  left : s.getReg .x11 = word (order d a b).1
  rightArg : s.getReg .x10 = word (order d a b).2

structure Push (c : Config) (s : MachineState) (d a b j : ℕ) : Prop
    extends Fixed c s d a where
  column : s.getReg .x20 = word (j+1)
  left : s.getReg .x11 = word (order d a b).1
  rightArg : s.getReg .x12 = word (order d a b).2
  treeArg : s.getReg .x10 = word c.t
  batch : s.getReg .x13 = 1
  link : s.getReg .x1 = 0x2804
  pc : s.pc = 0x295c

theorem arrange {c : Config} {s : MachineState} {d a b j : ℕ}
    (hp : s.pc = 0x27d8) (h : Loaded c s d a j) (hr : s.getReg .x10 = word b) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 4 ∧ u.pc = 0x27ec ∧
      Arguments c u d a b j ∧ u.mem = s.mem := by
  let v := fSelectRun.res.toState s
  have sv := symRun_sound fSelectRun fSelect_at s hp (by trivial)
  have pc : v.pc = if d%2 = 0 then 0x27e8 else 0x27dc := by
    change (if s.getReg .x26 == 0#64 then 0x27e8#64 else 0x27dc#64) = _
    rw [h.parity]
    have test : (word (d%2) == 0#64) = true ↔ d%2 = 0 := by
      rw [beq_iff_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero];omega
    simp only [test];rfl
  by_cases par : d%2 = 0
  · have vu := symRun_sound fNoSwapRun fNoSwap_at v (pc.trans (if_pos par)) (by trivial)
    exact ⟨_,2,sv.trans vu,by decide,rfl,⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.id,h.val,h.limit,h.parity,h.dst⟩,h.column,
      by rw [order,if_pos par];exact h.id,by rw [order,if_pos par];exact hr⟩,rfl⟩
  · have vu := symRun_sound fSwapRun fSwap_at v (pc.trans (if_neg par)) (by trivial)
    exact ⟨_,4,sv.trans vu,by decide,rfl,⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.id,h.val,h.limit,h.parity,h.dst⟩,h.column,
      by rw [order,if_neg par];exact hr,by rw [order,if_neg par];exact h.id⟩,rfl⟩

theorem request {c : Config} {s : MachineState} {d a b j : ℕ}
    (hp : s.pc = 0x27ec) (h : Arguments c s d a b j) (ha : a < 160000) (hb : b < 160000) :
    ∃ u, Steps keygenImage s 6 6 u ∧ Push c u d a b j ∧ u.mem = s.mem := by
  have st := symRun_sound fRequestRun fRequest_at s hp (by trivial)
  refine ⟨_,st,⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.id,h.val,h.limit,h.parity,h.dst⟩,h.column,?_,?_,h.tree,rfl,rfl,rfl⟩,rfl⟩
  · change (BinOp.w WordOp.add).eval (s.getReg .x11) 0#64 = _
    rw [h.left,Insert.sext_id (by unfold order;split <;> assumption)]
  · change (BinOp.w WordOp.add).eval (s.getReg .x10) 0#64 = _
    rw [h.rightArg,Insert.sext_id (by unfold order;split <;> assumption)]


structure Stop (c : Config) (s : MachineState) (d n : ℕ) : Prop extends Cursor c s d where
  tables : Memory c s
  values : s.getReg .x17 = valBase
  used : s.getReg .x11 = word n
  pc : s.pc = 0x283c

structure More (c : Config) (s : MachineState) (d a j n : ℕ) : Prop extends Inner c s d a j where
  used : s.getReg .x11 = word n
  pc : s.pc = 0x278c

structure Next (c : Config) (s : MachineState) (d a j n : ℕ) : Prop extends Loaded c s d a j where
  used : s.getReg .x11 = word n
  pc : s.pc = 0x2830

theorem gate {c : Config} {s : MachineState} {d a j n : ℕ} (h : More c s d a j n)
    (hn : n ≤ c.cap) :
    ∃ v, Steps keygenImage s 2 2 v ∧ v.mem = s.mem ∧
      (if n = c.cap then Stop c v d n else v.pc = 0x2794 ∧ Inner c v d a j ∧
        v.getReg .x11 = word n) := by
  let v := fLimitRun.res.toState s
  have ob : fLimitRun.res.obligs s := by
    simp only [Result.obligs,fLimitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.row,show 0#64 = (0:Word) by rfl,add_zero]
    exact row_valid c.range (by decide)
  have sv := symRun_sound fLimitRun fLimit_at s h.pc ob
  have pc : v.pc = if n = c.cap then 0x283c else 0x2794 := by
    change (if !(s.getReg .x11).ult (s.getMem (s.getReg .x19)) then
      0x283c#64 else 0x2794#64) = _
    have size := c.fits
    have test := index_lt (i:=n) (j:=c.cap) (by omega) (by omega)
    rw [h.used,h.row,h.tables.cap]
    simp only [Bool.not_eq_eq_eq_not,Bool.not_true,← Bool.not_eq_true,test]
    split <;> split <;> first | rfl | omega
  refine ⟨v,sv,rfl,?_⟩
  split
  next eq =>
    exact ⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.tables.move rfl,h.values,
      h.used,pc.trans (if_pos eq)⟩
  next eq =>
    exact ⟨pc.trans (if_neg eq),⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.id,h.val,h.limit,h.parity,h.dst⟩,h.tables.move rfl,h.values,
      h.index,h.count⟩,h.used⟩

theorem index_bound (c : Config) {s : MachineState} (h : Memory c s) {d : ℕ}
    (hd : d < c.count) : width d ≤ 86000 := by
  have := h.left.bound
  have := h.right.bound
  unfold width
  unfold Config.count at hd
  omega

theorem test {c : Config} {s : MachineState} {d a j n : ℕ} (h : Next c s d a j n)
    (hj : j < (visible c d).length) :
    ∃ v, Steps keygenImage s 1 1 v ∧ v.mem = s.mem ∧
      Loaded c v d a j ∧ v.getReg .x11 = word n ∧
      v.pc = (if j+1 < (c.Y d).length then 0x2834 else 0x283c) := by
  have sv := symRun_sound fTestRun fTest_at s h.pc (by trivial)
  have lim := (h.tables.y d).bound
  rw [visible_len] at hj
  have lt := index_lt (i:=j+1) (j:=(c.Y d).length) (by omega) (by omega)
  refine ⟨_,sv,rfl,⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.id,h.val,h.limit,h.parity,h.dst⟩,h.tables.move rfl,h.values,
    h.column,h.count⟩,h.used,?_⟩
  change (if !(s.getReg .x20).ult (s.getReg .x12) then 0x283c#64 else 0x2834#64) = _
  rw [h.column,h.count]
  simp only [Bool.not_eq_eq_eq_not,Bool.not_true,← Bool.not_eq_true,lt]
  by_cases x : j+1 < (c.Y d).length <;> simp only [x,not_true_eq_false,not_false_eq_true,if_pos,if_neg] <;> rfl

theorem more {c : Config} {s : MachineState} {d a j n : ℕ} (h : Next c s d a j n)
    (hd : d < c.count) (hj : j < (visible c d).length) :
    ∃ v k, Steps keygenImage s k k v ∧ k ≤ 3 ∧ v.mem = s.mem ∧
      if j+1 < (visible c d).length then More c v d a (j+1) n else Stop c v d n := by
  obtain ⟨u,su,mu,hu,used,pu⟩ := test h hj
  rw [visible_len] at hj ⊢
  by_cases hy : j+1 < (c.Y d).length
  · rw [if_pos hy] at pu
    let v := fMoreRun.res.toState u
    have uv := symRun_sound fMoreRun fMore_at u pu (by trivial)
    have pc : v.pc = if j+1 < width d then 0x278c else 0x283c := by
      change (if (u.getReg .x20).ult (u.getReg .x23) then 0x278c#64 else 0x283c#64) = _
      have bound := index_bound c h.tables hd
      have lt := index_lt (i:=j+1) (j:=width d) (by omega) (by omega)
      rw [hu.column,hu.limit]
      simp only [lt];rfl
    refine ⟨_,3,su.trans uv,by decide,mu,?_⟩
    split
    next yes =>
      refine ⟨⟨⟨⟨⟨hu.sp,hu.fp,hu.tree,hu.row,hu.right⟩,hu.stage,hu.cells⟩,hu.id,hu.val,hu.limit,hu.parity,hu.dst⟩,hu.tables.move rfl,
        hu.values,?_,hu.count⟩,used,pc.trans (if_pos (by omega))⟩
      change u.getReg .x20 + 1#64 = _
      rw [hu.column];exact bv_ofNat_add _ _
    next no =>
      exact ⟨⟨⟨hu.sp,hu.fp,hu.tree,hu.row,hu.right⟩,hu.stage,hu.cells⟩,
        hu.tables.move rfl,hu.values,used,pc.trans (if_neg (by omega))⟩
  · rw [if_neg hy] at pu
    refine ⟨_,1,su,by decide,mu,?_⟩
    rw [if_neg (by omega : ¬j+1 < min (width d) (c.Y d).length)]
    exact ⟨hu.toCursor,hu.tables,hu.values,used,pu⟩



structure Requested (c : Config) (s : MachineState) (d a b j : ℕ) (p : Node × Node) : Prop where
  push : Push c s d a b j
  tables : Memory c s
  index : j < (visible c d).length
  left : (order d a b).1 < 160000
  right : (order d a b).2 < 160000
  first : (KeyRoot.stored s (order d a b).1).Holds p.1
  second : (KeyRoot.stored s (order d a b).2).Holds p.2
  priorA : a < c.lo
  priorB : b < c.lo
  matchesKey : agree c.bits p.1 p.2 = true

theorem requested {c : Config} {s : MachineState} {d a b j : ℕ} {x y : Node}
    (h : Push c s d a b j) (hm : Memory c s) (hj : j < (visible c d).length)
    (ha : a < 160000) (hb : b < 160000)
    (hx : (KeyRoot.stored s a).Holds x) (hy : (KeyRoot.stored s b).Holds y)
    (alow : a < c.lo) (blow : b < c.lo) (hit : agree c.bits x y = true) : Requested c s d a b j (order d x y) := by
  have eq : agree c.bits y x = true := by
    rw [agree,beq_iff_eq] at hit ⊢
    exact hit.symm
  refine ⟨h,hm,hj,?_,?_,?_,?_,alow,blow,?_⟩
  · unfold order;split;exact ha;exact hb
  · unfold order;split;exact hb;exact ha
  · unfold order;split;exact hx;exact hy
  · unfold order;split;exact hy;exact hx
  · unfold order;split;exact hit;exact eq

theorem stored_move {s u : MachineState} {a : ℕ} {x : Node} (h : (KeyRoot.stored s a).Holds x)
    (m : u.mem = s.mem) : (KeyRoot.stored u a).Holds x := by
  simpa only [KeyRoot.stored,MachineState.getMem,m] using h

def Target (c : Config) (d a j n : ℕ) (x : Node) (u : MachineState) (spent m : ℕ)
    (zs : List (Node × Node)) : Prop :=
  match zs with
  | [] => Stop c u d n ∧ spent ≤ 22*m
  | p::ps => ∃ r b y, Requested c u d a b r p ∧ j ≤ r ∧
      (visible c d)[r]? = some y ∧ p = order d x y ∧
      ps = row c d x ((visible c d).drop (r+1)) ∧
      spent + 22*((visible c d).drop (r+1)).length ≤ 22*m + 7

theorem Target.skip {c : Config} {d a j n m k v : ℕ} {x : Node} {u : MachineState}
    {zs : List (Node × Node)} (h : Target c d a (j+1) n x u k m zs) (hv : v ≤ 22) :
    Target c d a j n x u (v+k) (m+1) zs := by
  cases zs with
  | nil =>
    obtain ⟨done,le⟩ := h
    exact ⟨done,by omega⟩
  | cons p ps =>
    obtain ⟨r,b,y,e,hr,hy,hp,tail,le⟩ := h
    exact ⟨_,_,_,e,by omega,hy,hp,tail,by omega⟩

theorem seek {c : Config} {s : MachineState} {d a j n : ℕ} {x : Node}
    (hd : d < c.count) (hn : n < c.cap) (ha : a < 160000) (alow : a < c.lo)
    (h : More c s d a j n) (hx : (KeyRoot.stored s a).Holds x)
    (todo : List Node) (ne : todo ≠ []) (rem : (visible c d).drop j = todo) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Target c d a j n x u k todo.length (row c d x todo) := by
  induction todo generalizing s j with
  | nil => contradiction
  | cons y todo ih =>
    have hy : (visible c d)[j]? = some y := by rw [← List.head?_drop,rem];rfl
    have hj := (List.getElem?_eq_some_iff.mp hy).choose
    have rest : (visible c d).drop (j+1) = todo := by rw [← List.drop_drop,rem];rfl
    obtain ⟨v,sv,mv,gv⟩ := gate h hn.le
    rw [if_neg hn.ne] at gv
    obtain ⟨w,b,vw,hw,pw,mw,hb,blow,rb,hyb,gw⟩ := load gv.1 gv.2.1 (visible_at hy).1
    have mg := mw.trans mv
    obtain ⟨t,wt,ht,rt,mt,gt,pt⟩ := compare_load pw hw ha hb rb (stored_move hx mg)
      (stored_move hyb mw)
    have eq := mt.trans mg
    have st := (sv.trans vw).trans wt
    rw [row,List.filter_cons]
    by_cases hit : agree c.bits x y = true
    · rw [if_pos hit,List.map_cons]
      obtain ⟨z,k,tz,hk,pz,gz,mz⟩ := arrange (pt.trans (if_pos hit)) ht rt
      obtain ⟨u,zu,hu,mu⟩ := request pz gz ha hb
      have mem := mu.trans (mz.trans eq)
      have req := requested hu (h.tables.move mem) hj ha hb (stored_move hx mem)
        (stored_move hyb (mu.trans (mz.trans (mt.trans mw)))) alow blow hit
      refine ⟨_,_,(st.trans tz).trans zu,mem,_,_,_,req,le_rfl,hy,rfl,?_,?_⟩
      · rw [rest];rfl
      · rw [rest,List.length_cons];omega
    · rw [if_neg hit]
      have reg : t.getReg .x11 = word n := by
        exact gt.trans (gw.trans gv.2.2)
      obtain ⟨u,k,tu,hk,mu,gu⟩ := more ⟨ht,reg,pt.trans (if_neg hit)⟩ hd hj
      have mem := mu.trans eq
      have len := congrArg List.length rest
      rw [List.length_drop] at len
      by_cases hj' : j+1 < (visible c d).length
      · rw [if_pos hj'] at gu
        obtain ⟨r,b',ur,mr,er⟩ := ih gu (stored_move hx mem)
          (by rw [ne_eq,← List.length_eq_zero_iff];omega) rest
        exact ⟨_,_,(st.trans tu).trans ur,mr.trans mem,er.skip (by omega)⟩
      · rw [if_neg hj'] at gu
        rw [show todo = [] by rw [← List.length_eq_zero_iff];omega]
        exact ⟨_,_,st.trans tu,mem,gu,by simp;omega⟩


structure Outer (c : Config) (s : MachineState) (d : ℕ) : Prop extends Cursor c s d where
  tables : Memory c s
  values : s.getReg .x17 = valBase
  left : s.getReg .x16 = rowAddr (2*c.t) 0

structure Picked (c : Config) (s : MachineState) (d : ℕ) : Prop extends Outer c s d where
  parity : s.getReg .x26 = word (d%2)
  src : s.getReg .x13 = rowAddr (c.src d) 0
  dst : s.getReg .x27 = rowAddr (c.dst d) 0

structure Source (c : Config) (s : MachineState) (d n : ℕ) : Prop extends Picked c s d where
  k : s.getReg .x14 = word (d/2)
  count : s.getReg .x12 = word (c.Y d).length
  used : s.getReg .x11 = word n
  limit : s.getReg .x23 = word (width d)

theorem read {c : Config} {s : MachineState} {d n : ℕ} {x : Node}
    (hp : s.pc = 0x2760) (h : Source c s d n) (hx : (c.X d)[d/2]? = some x) :
    ∃ u a, Steps keygenImage s 11 11 u ∧ u.mem = s.mem ∧ More c u d a 0 n ∧
      a < 160000 ∧ a < c.lo ∧ (KeyRoot.stored u a).Holds x := by
  obtain ⟨a,_,ha,alow,stored,ok,val⟩ := (h.tables.x d).data _ _ hx
  let v := fSrcRun.res.toState s
  have off : s.getReg .x13 + 40#64 = rowAddr (c.src d) 5 := by
    rw [h.src];exact row_offset _ 5
  have ob : fSrcRun.res.obligs s := by
    simp only [Result.obligs,fSrcRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid (c.src_lt d) (by decide)
  have sv := symRun_sound fSrcRun fSrc_at s hp ob
  have ptr : v.getReg .x10 = word Batch.firstBase +
      (((s.getMem (rowAddr (c.src d) 5) >>> 1) + word (d/2)) <<< 2) := by
    change s.getReg .x24 + (((s.getMem (s.getReg .x13 + 40#64) >>> 1)
      + s.getReg .x14) <<< 2) = _
    rw [h.cells,off,h.k]
  have hf : fetch keygenImage v = some (.base (.LWU .x21 .x10 0)) :=
    CodeAt.fetch_at fLeft_at 0 0x00056a83#32 rfl v rfl
  let w := (v.setReg .x21 (word a)).setPC 0x2778
  have vw : Steps keygenImage v 1 1 w := by
    have g := lwu_step hf ptr ok
    rw [show (v.getWord32 (word Batch.firstBase +
      (((s.getMem (rowAddr (c.src d) 5) >>> 1) + word (d/2)) <<< 2))).zeroExtend 64 = word a
      from val] at g
    exact g
  have wu := symRun_sound fHoldRun fHold_at w rfl (by trivial)
  refine ⟨_,a,(sv.trans vw).trans wu,rfl,⟨⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,
    h.cells⟩,rfl,?_,h.limit,h.parity,h.dst⟩,h.tables.move rfl,h.values,rfl,h.count⟩,
    h.used,rfl⟩,ha,alow,stored⟩
  change s.getReg .x17 + ((word a <<< 5) - (word a <<< 3)) = _
  rw [h.values,val_index]


theorem total {c : Config} {s : MachineState} (h : Memory c s) :
    c.count ≤ 172000 := by
  have := h.left.bound
  have := h.right.bound
  unfold Config.count
  omega

theorem low {d : ℕ} :
    word d &&& 1#64 = word (d%2) := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,show (1#64).toNat = 2^1-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem half {d : ℕ} (hd : d ≤ 172000) :
    word d >>> 1 = word (d/2) := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,word,word,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem flag {n : ℕ} (hn : n ≤ 172000) : (word n == 0#64) = true ↔ n = 0 := by
  rw [beq_iff_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero]
  omega

theorem select {c : Config} {s : MachineState} {d : ℕ}
    (hp : s.pc = 0x2728) (h : Outer c s d) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 6 ∧ u.mem = s.mem ∧ u.pc = 0x2740 ∧
      Picked c u d ∧ u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = s.getReg .x11 := by
  let v := fSideRun.res.toState s
  have sv := symRun_sound fSideRun fSide_at s hp (by trivial)
  have eq : v.getReg .x26 = word (d%2) := by
    change s.getReg .x18 &&& 1#64 = _
    rw [h.stage,low]
  have pc : v.pc = if d%2 = 0 then 0x2740 else 0x2738 := by
    change (if v.getReg .x26 == 0#64 then 0x2740#64 else 0x2738#64) = _
    simp only [eq,flag (by omega : d%2 ≤ 172000)];rfl
  by_cases par : d%2 = 0
  · refine ⟨v,4,sv,by decide,rfl,pc.trans (if_pos par),⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.tables.move rfl,h.values,h.left⟩,
      eq,?_,?_⟩,rfl,rfl⟩
    · rw [Config.src,if_pos par];exact h.left
    · rw [Config.dst,if_pos par];exact h.right
  · have vu := symRun_sound fOddRun fOdd_at v (pc.trans (if_neg par)) (by trivial)
    refine ⟨_,6,sv.trans vu,by decide,rfl,rfl,⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.tables.move rfl,h.values,h.left⟩,
      eq,?_,?_⟩,rfl,rfl⟩
    · rw [Config.src,if_neg par];exact h.right
    · rw [Config.dst,if_neg par];exact h.left

theorem bound {c : Config} {s : MachineState} {d : ℕ}
    (hp : s.pc = 0x2740) (h : Picked c s d) (hd : d < c.count) :
    ∃ u, Steps keygenImage s 3 3 u ∧ u.mem = s.mem ∧
      u.pc = (if d/2 < (c.X d).length then 0x274c else 0x271c) ∧
      Picked c u d ∧ u.getReg .x14 = word (d/2) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = s.getReg .x11 := by
  let u := fSizeRun.res.toState s
  have off : s.getReg .x13 + 80#64 = rowAddr (c.src d) 10 := by
    rw [h.src];exact row_offset _ 10
  have ob : fSizeRun.res.obligs s := by
    simp only [Result.obligs,fSizeRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid (c.src_lt d) (by decide)
  have size := total h.tables
  have ha : u.getReg .x14 = word (d/2) := by
    change s.getReg .x18 >>> 1 = _
    rw [h.stage,half (by omega)]
  refine ⟨u,symRun_sound fSizeRun fSize_at s hp ob,rfl,?_,⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.tables.move rfl,h.values,h.left⟩,h.parity,h.src,h.dst⟩,ha,rfl,rfl⟩
  have lim := (h.tables.x d).bound
  have lt := index_lt (i:=d/2) (j:=(c.X d).length) (by omega) (by omega)
  change (if !(u.getReg .x14).ult (s.getMem (s.getReg .x13 + 80#64))
    then 0x271c#64 else 0x274c#64) = _
  rw [ha,off,(h.tables.x d).count]
  simp only [Bool.not_eq_eq_eq_not,Bool.not_true,← Bool.not_eq_true,lt]
  by_cases x : d/2 < (c.X d).length <;> simp only [x,not_true_eq_false,not_false_eq_true,
    if_pos,if_neg] <;> rfl

theorem other {c : Config} {s : MachineState} {d n : ℕ}
    (hp : s.pc = 0x274c) (h : Picked c s d) (ha : s.getReg .x14 = word (d/2))
    (hn : s.getMem (rowAddr c.t 10) = word n) :
    ∃ v, Steps keygenImage s 3 3 v ∧ v.mem = s.mem ∧ Picked c v d ∧
      v.getReg .x14 = word (d/2) ∧ v.getReg .x12 = word (c.Y d).length ∧
      v.getReg .x11 = word n ∧ v.pc = (if (c.Y d).length = 0 then 0x283c else 0x2758) := by
  have t : s.getReg .x19 + 80#64 = rowAddr c.t 10 := by
    rw [h.row];exact row_offset _ 10
  have y : s.getReg .x27 + 80#64 = rowAddr (c.dst d) 10 := by
    rw [h.dst];exact row_offset _ 10
  have ob : fOtherRun.res.obligs s := by
    simp only [Result.obligs,fOtherRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,t,y]
    exact ⟨row_valid c.range (by decide),row_valid (c.dst_lt d) (by decide)⟩
  let v := fOtherRun.res.toState s
  have hv : v.getReg .x12 = word (c.Y d).length :=
    (congrArg s.getMem y).trans (h.tables.y d).count
  refine ⟨_,symRun_sound fOtherRun fOther_at s hp ob,rfl,⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.tables.move rfl,h.values,h.left⟩,h.parity,h.src,h.dst⟩,ha,hv,
    (congrArg s.getMem t).trans hn,?_⟩
  change (if v.getReg .x12 == 0#64 then 0x283c#64 else 0x2758#64) = _
  have hb := (h.tables.y d).bound
  simp only [hv,flag (by omega : (c.Y d).length ≤ 172000)]
  rfl

theorem init_width {c : Config} {s : MachineState} {d n : ℕ}
    (hp : s.pc = 0x2758) (h : Picked c s d) (hd : d < c.count)
    (ha : s.getReg .x14 = word (d/2)) (hc : s.getReg .x12 = word (c.Y d).length)
    (hn : s.getReg .x11 = word n) :
    ∃ v, Steps keygenImage s 2 2 v ∧ v.mem = s.mem ∧ Source c v d n ∧
      v.pc = (if width d = 0 then 0x283c else 0x2760) := by
  let v := fZeroRun.res.toState s
  have hw : v.getReg .x23 = word (width d) := by
    change s.getReg .x14 + s.getReg .x26 = _
    rw [ha,h.parity];exact bv_ofNat_add _ _
  refine ⟨_,symRun_sound fZeroRun fZero_at s hp (by trivial),rfl,
    ⟨⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.tables.move rfl,h.values,h.left⟩,h.parity,h.src,h.dst⟩,ha,hc,hn,hw⟩,?_⟩
  change (if v.getReg .x23 == 0#64 then 0x283c#64 else 0x2760#64) = _
  have hb := index_bound c h.tables hd
  simp only [hw,flag (by omega : width d ≤ 172000)]
  rfl


private theorem off (p : Word) (j : ℕ) (delta : Word)
    (he : delta = word (2^64-128+8*j)) : cell p 16 + delta = cell p j := by
  rw [he]
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

structure Sizes (c : Config) (s : MachineState) (d : ℕ) : Prop extends Outer c s d where
  m : s.getReg .x10 = word c.xs.length
  n : s.getReg .x11 = word c.ys.length

structure End (c : Config) (s : MachineState) : Prop extends Base c s where
  tables : Memory c s
  left : s.getReg .x16 = rowAddr (2*c.t) 0
  pc : s.pc = 0x2478

theorem close {c : Config} {s : MachineState} {d n : ℕ} (h : Stop c s d n)
    (hn : n ≤ c.cap) :
    ∃ v, Steps keygenImage s 3 3 v ∧ v.mem = s.mem ∧ Outer c v d ∧
      v.pc = if n = c.cap then 0x2478 else 0x2848 := by
  have slot : s.getReg .x8 + 0xffffffffffffff88#64 = cell c.p 1 := by
    rw [h.fp,off _ 1 18446744073709551496#64 rfl]
  have ob : fCloseRun.res.obligs s := by
    simp only [Result.obligs,fCloseRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      slot,h.row,show 0#64 = (0:Word) by rfl,add_zero]
    exact ⟨cell_valid c.stack (by decide),row_valid c.range (by decide)⟩
  let v := fCloseRun.res.toState s
  refine ⟨_,symRun_sound fCloseRun fClose_at s h.pc ob,rfl,⟨⟨⟨h.sp,h.fp,h.tree,h.row,
    h.right⟩,h.stage,h.cells⟩,h.tables.move rfl,h.values,(congrArg s.getMem slot).trans h.tables.ptr⟩,?_⟩
  change (if s.getReg .x11 == v.getReg .x10 then 0x2478#64 else 0x2848#64) = _
  have a : v.getReg .x10 = word c.cap := by
    simp only [v,Result.toState,SymState.toState_getReg,fCloseRun.res,RegFile.get,E.eval,
      h.row,h.tables.cap]
  have size := c.fits
  have test : (word n == word c.cap) = true ↔ n = c.cap := by
    rw [beq_iff_eq,BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  simp only [a,h.used,test]
  rfl

theorem restart {c : Config} {s : MachineState} {d n : ℕ} (h : Stop c s d n)
    (hn : n < c.cap) :
    ∃ u, Steps keygenImage s 6 6 u ∧ u.mem = s.mem ∧ Sizes c u d ∧ u.pc = 0x271c := by
  obtain ⟨v,sv,mv,g,pv⟩ := close h hn.le
  rw [if_neg hn.ne] at pv
  have x : v.getReg .x16 + 80#64 = rowAddr (2*c.t) 10 := by rw [g.left];exact row_offset _ 10
  have y : v.getReg .x22 + 80#64 = rowAddr (2*c.t+1) 10 := by rw [g.right];exact row_offset _ 10
  have ob : fRepeatRun.res.obligs v := by
    simp only [Result.obligs,fRepeatRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x,y]
    exact ⟨row_valid c.right (by decide),row_valid c.left (by decide)⟩
  have vu := symRun_sound fRepeatRun fRepeat_at v pv ob
  exact ⟨_,sv.trans vu,mv,⟨⟨⟨⟨g.sp,g.fp,g.tree,g.row,g.right⟩,g.stage,g.cells⟩,g.tables.move rfl,g.values,g.left⟩,
    (congrArg v.getMem x).trans g.tables.left.count,
    (congrArg v.getMem y).trans g.tables.right.count⟩,rfl⟩

theorem advance {c : Config} {s : MachineState} {d : ℕ}
    (h : Sizes c s d) (hp : s.pc = 0x271c) (hd : d < c.count) :
    ∃ u, Steps keygenImage s 3 3 u ∧ u.mem = s.mem ∧ Sizes c u (d+1) ∧
      u.pc = if d+1 < c.count then 0x2728 else 0x2478 := by
  let u := fNextRun.res.toState s
  have hstage : u.getReg .x18 = word (d+1) := by
    change s.getReg .x18 + 1#64 = _
    rw [h.stage];exact bv_ofNat_add _ _
  refine ⟨_,symRun_sound fNextRun fNext_at s hp (by trivial),rfl,
    ⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,hstage,h.cells⟩,h.tables.move rfl,h.values,h.left⟩,h.m,h.n⟩,?_⟩
  have sum : u.getReg .x12 = word c.count := by
    change s.getReg .x11 + s.getReg .x10 = _
    rw [h.m,h.n,add_comm];exact bv_ofNat_add _ _
  have bound := total h.tables
  have lt : (word (d+1)).ult (word c.count) = true ↔ d+1 < c.count := by
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  change (if !(u.getReg .x18).ult (u.getReg .x12) then 0x2478#64 else 0x2728#64) = _
  rw [hstage,sum]
  simp only [Bool.not_eq_eq_eq_not,Bool.not_true,← Bool.not_eq_true,lt]
  by_cases b : d+1 < c.count <;> simp only [b,not_true_eq_false,not_false_eq_true,
    if_pos,if_neg] <;> rfl


def Stage (c : Config) (d : ℕ) (u : MachineState) (k : ℕ) (zs : List (Node × Node)) : Prop :=
  match zs with
  | [] => Sizes c u d ∧ u.pc = 0x271c ∧ k ≤ 32 + 22*span c d
  | p::ps => ∃ a b j x y, Requested c u d a b j p ∧
      (c.X d)[d/2]? = some x ∧ (visible c d)[j]? = some y ∧ p = order d x y ∧
      ps = row c d x ((visible c d).drop (j+1)) ∧
      k + 22*((visible c d).drop (j+1)).length ≤ 32 + 22*span c d

theorem stage {c : Config} {s : MachineState} {d n : ℕ}
    (h : Sizes c s d) (hp : s.pc = 0x2728) (hd : d < c.count)
    (count : s.getMem (rowAddr c.t 10) = word n) (hn : n < c.cap) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Stage c d u k (newp (agree c.bits) c.xs c.ys d) := by
  rw [new_pairs]
  obtain ⟨v,k,sv,hk,mv,pv,gv,vx,vy⟩ := select hp h.toOuter
  obtain ⟨w,vw,mw,pw,gw,aw,wx,wy⟩ := bound pv gv hd
  have sw := sv.trans vw
  have ms := mw.trans mv
  by_cases fits : d/2 < (c.X d).length
  case neg =>
    rw [List.getElem?_eq_none (Nat.le_of_not_lt fits)]
    exact ⟨_,_,sw,ms,⟨gw.toOuter,wx.trans (vx.trans h.m),wy.trans (vy.trans h.n)⟩,
      pw.trans (if_neg fits),by omega⟩
  let x := (c.X d)[d/2]
  have hx : (c.X d)[d/2]? = some x := List.getElem?_eq_getElem fits
  rw [hx,Option.toList_some,List.flatMap_singleton]
  obtain ⟨t,wt,mt,gt,at',ct,nt,pt⟩ :=
    other (pw.trans (if_pos fits)) gw aw ((congrFun ms _).trans count)
  have st := sw.trans wt
  have eq := mt.trans ms
  by_cases empty : (c.Y d).length = 0
  · have e : c.Y d = [] := List.length_eq_zero_iff.mp empty
    rw [e,List.take_nil]
    have stop : Stop c t d n := ⟨gt.toCursor,gt.tables,gt.values,nt,pt.trans (if_pos empty)⟩
    obtain ⟨u,tu,mu,hu,pu⟩ := restart stop hn
    exact ⟨_,_,st.trans tu,mu.trans eq,hu,pu,by omega⟩
  obtain ⟨z,tz,mz,gz,pz⟩ := init_width (pt.trans (if_neg empty)) gt hd at' ct nt
  have sz := st.trans tz
  have eq' := mz.trans eq
  by_cases zero : width d = 0
  · rw [zero,List.take_zero]
    have stop : Stop c z d n := ⟨gz.toCursor,gz.tables,gz.values,gz.used,pz.trans (if_pos zero)⟩
    obtain ⟨u,zu,mu,hu,pu⟩ := restart stop hn
    exact ⟨_,_,sz.trans zu,mu.trans eq',hu,pu,by omega⟩
  obtain ⟨r,a,zr,mr,gr,ha,alow,hold⟩ := read (pz.trans (if_neg zero)) gz hx
  have ne : visible c d ≠ [] := by rw [ne_eq,← List.length_eq_zero_iff,visible_len];omega
  obtain ⟨u,l,ru,mu,hit⟩ := seek hd hn ha alow gr hold _ ne (List.drop_zero)
  have su := (sz.trans zr).trans ru
  have eu := mu.trans (mr.trans eq')
  change ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
    Stage c d u k (row c d x (visible c d))
  have val : span c d = (visible c d).length := if_pos fits
  cases he : row c d x (visible c d) with
  | nil =>
    rw [he] at hit
    obtain ⟨stop,le⟩ := hit
    obtain ⟨f,uf,mf,gf,pf⟩ := restart stop hn
    exact ⟨_,_,su.trans uf,mf.trans eu,gf,pf,by omega⟩
  | cons p ps =>
    rw [he] at hit
    obtain ⟨j,b,y,req,_,hy,hp,tail,ce⟩ := hit
    exact ⟨_,_,su,eu,a,b,j,x,y,req,hx,hy,hp,tail,by omega⟩


def suffix (c : Config) (d j : ℕ) (x : Node) :=
  row c d x ((visible c d).drop (j+1)) ++ rest c (d+1) (c.count-(d+1))

def remaining (c : Config) (d j : ℕ) :=
  22*((visible c d).drop (j+1)).length + 9 + fuel c (d+1)

def Exit (c : Config) (u : MachineState) (spent left : ℕ) (zs : List (Node × Node)) : Prop :=
  match zs with
  | [] => End c u ∧ spent ≤ left
  | p::ps => ∃ d a b j x y, Requested c u d a b j p ∧ d < c.count ∧
      (c.X d)[d/2]? = some x ∧ (visible c d)[j]? = some y ∧ p = order d x y ∧
      ps = suffix c d j x ∧ spent + remaining c d j ≤ left

theorem Exit.prefix {c : Config} {u : MachineState} {zs : List (Node × Node)}
    {spent cost left budget : ℕ} (h : Exit c u cost left zs) (le : spent+left ≤ budget) :
    Exit c u (spent+cost) budget zs := by
  cases zs with
  | nil =>
    obtain ⟨stop,lim⟩ := h
    exact ⟨stop,by omega⟩
  | cons p ps =>
    obtain ⟨d,a,b,j,x,y,req,hd,hx,hy,eq,tail,lim⟩ := h
    exact ⟨_,_,_,_,_,_,req,hd,hx,hy,eq,tail,by omega⟩

theorem rows {c : Config} {s : MachineState} {d n : ℕ} (m : ℕ)
    (h : Sizes c s d) (hp : s.pc = if d < c.count then 0x2728 else 0x2478)
    (len : d+m = c.count)
    (count : s.getMem (rowAddr c.t 10) = word n) (hn : n < c.cap) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Exit c u k (fuel c d) (rest c d m) := by
  induction m generalizing d s with
  | zero =>
    exact ⟨s,0,Steps.refl _,rfl,⟨h.toBase,h.tables,h.left,hp.trans (if_neg (by omega))⟩,
      Nat.zero_le _⟩
  | succ m ih =>
    have hd : d < c.count := by omega
    have cost := fuel_next c d hd
    obtain ⟨v,k,sv,mv,out⟩ := stage h (hp.trans (if_pos hd)) hd count hn
    rw [rest_cons]
    cases he : newp (agree c.bits) c.xs c.ys d with
    | nil =>
      rw [he] at out
      obtain ⟨gv,pv,hk⟩ := out
      obtain ⟨w,vw,mw,gw,pw⟩ := advance gv pv hd
      have mem := mw.trans mv
      obtain ⟨u,l,wu,mu,eu⟩ := ih gw pw (by omega) ((congrFun mem _).trans count)
      exact ⟨_,_,(sv.trans vw).trans wu,mu.trans mem,eu.prefix (by omega)⟩
    | cons p ps =>
      rw [he] at out
      obtain ⟨a,b,j,x,y,req,hx,hy,hp,tail,hk⟩ := out
      refine ⟨_,_,sv,mv,d,a,b,j,x,y,req,hd,hx,hy,hp,?_,?_⟩
      · rw [suffix,show c.count-(d+1) = m by omega,tail];rfl
      · unfold remaining;omega


def Capped (c : Config) (u : MachineState) (spent left n : ℕ) (zs : List (Node × Node)) : Prop :=
  match zs with
  | [] => End c u ∧ spent ≤ left
  | p::ps => ∃ d a b j x y, Requested c u d a b j p ∧ d < c.count ∧
      (c.X d)[d/2]? = some x ∧ (visible c d)[j]? = some y ∧ p = order d x y ∧
      ps = (suffix c d j x).take (n-1) ∧ spent + remaining c d j ≤ left ∧ 0 < n

theorem Exit.take {c : Config} {u : MachineState} {zs : List (Node × Node)} {k left n : ℕ}
    (h : Exit c u k left zs) (hn : 0 < n) : Capped c u k left n (zs.take n) := by
  cases n with
  | zero => omega
  | succ n =>
    cases zs with
    | nil => exact h
    | cons p ps =>
      obtain ⟨d,a,b,j,x,y,req,hd,hx,hy,eq,tail,lim⟩ := h
      exact ⟨_,_,_,_,_,_,req,hd,hx,hy,eq,by rw [tail];rfl,lim,hn⟩

theorem test_sum (c : Config) (lim : c.count ≤ 172000) :
    (word c.ys.length != (0#64 - word c.xs.length)) = true ↔ 0 < c.count := by
  have eq : word c.xs.length + word c.ys.length = word c.count := bv_ofNat_add _ _
  rw [bne_iff_ne,ne_eq,eq_sub_iff_add_eq,add_comm,eq,BitVec.toNat_eq,
    word,BitVec.toNat_ofNat,BitVec.toNat_zero]
  omega

theorem entry {c : Config} {s : MachineState} (h : Base c s) (hm : Memory c s)
    (hp : s.pc = 0x2468) (hl : s.getReg .x16 = rowAddr (2*c.t) 0)
    (count : s.getMem (rowAddr c.t 10) = 0) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Capped c u k (10+fuel c 0) c.cap (S2769.dl c.bits c.cap c.xs c.ys) := by
  let v := fSumRun.res.toState s
  have l : s.getReg .x16 + 80#64 = rowAddr (2*c.t) 10 := by rw [hl];exact row_offset _ 10
  have r : s.getReg .x22 + 80#64 = rowAddr (2*c.t+1) 10 := by rw [h.right];exact row_offset _ 10
  have ob : fSumRun.res.obligs s := by
    simp only [Result.obligs,fSumRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,l,r]
    exact ⟨row_valid c.right (by decide),row_valid c.left (by decide)⟩
  have sv := symRun_sound fSumRun fSum_at s hp ob
  have x : v.getReg .x10 = word c.xs.length := (congrArg s.getMem l).trans hm.left.count
  have y : v.getReg .x11 = word c.ys.length := (congrArg s.getMem r).trans hm.right.count
  have pc : v.pc = (if 0 < c.count then 0x2704 else 0x2478) := by
    change (if v.getReg .x11 != (0#64 - v.getReg .x10) then 0x2704#64 else 0x2478#64) = _
    simp only [x,y,test_sum c (total hm)]
    rfl
  rw [← full]
  by_cases pos : 0 < c.count
  · let w := fSetupRun.res.toState v
    have vw := symRun_sound fSetupRun fSetup_at v (pc.trans (if_pos pos)) (by trivial)
    have hw : Sizes c w 0 :=
      ⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,rfl,rfl⟩,hm.move rfl,rfl,hl⟩,x,y⟩
    have pw : w.pc = if 0 < c.count then 0x2728 else 0x2478 := by rw [if_pos pos];rfl
    obtain ⟨u,k,wu,mu,eu⟩ := rows c.count hw pw (by omega) count c.positive
    exact ⟨_,10+k,(sv.trans vw).trans wu,mu,(eu.prefix le_rfl).take c.positive⟩
  · have empty : rest c 0 c.count = [] := by rw [show c.count = 0 by omega];rfl
    rw [empty,List.take_nil]
    exact ⟨v,4,sv,rfl,⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,hm.move rfl,hl,pc.trans (if_neg pos)⟩,
      by omega⟩


structure Return (c : Config) (s : MachineState) (d a j x : ℕ) : Prop extends Fixed c s d a where
  column : s.getReg .x20 = word (j+1)
  pc : s.pc = 0x2804
  out : s.getReg .x10 = word x

theorem Push.back {c : Config} {s w : MachineState} {d a b j x : ℕ} {p : Word}
    (h : Push c s d a b j) (sp : cell p 20 = c.p) (r : Insert.Returned s w p x) :
    Return c w d a j x := by
  have g := r.keep
  refine ⟨⟨⟨⟨r.sp.trans sp,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,r.pc.trans h.link,r.out⟩
  all_goals rw [g _ (by decide)]
  · exact h.fp
  · exact h.tree
  · exact h.row
  · exact h.right
  · exact h.stage
  · exact h.cells
  · exact h.id
  · exact h.val
  · exact h.limit
  · exact h.parity
  · exact h.dst
  · exact h.column

def written (s : MachineState) (c : Config) (n x : ℕ) :=
  (s.setMem (rowAddr c.t 10) (word (n+1))).setWord32
    (ptr32 Batch.firstBase (c.mid+n)) (BitVec.ofNat 32 x)

theorem publish {c : Config} {s : MachineState} {d a j n x : ℕ}
    (h : Return c s d a j x) (hm : Memory c s)
    (hn : s.getMem (rowAddr c.t 10) = word n)
    (fit : n < c.cap) (above : 8609064 ≤ c.p.toNat)
    (fr : Memory c (written s c n x)) :
    ∃ u, Steps keygenImage s 11 11 u ∧ Next c u d a j (n+1) ∧
      u.mem = (written s c n x).mem := by
  let v := fCountRun.res.toState s
  have flags : s.getReg .x19 + 80#64 = rowAddr c.t 10 := by
    rw [h.row];exact row_offset _ 10
  have frame : s.getReg .x8 + 0xffffffffffffff90#64 = cell c.p 2 := by
    rw [h.fp,off _ 2 18446744073709551504#64 rfl]
  have dst : s.getReg .x27 + 80#64 = rowAddr (c.dst d) 10 := by
    rw [h.dst];exact row_offset _ 10
  have ob : fCountRun.res.obligs s := by
    simp only [Result.obligs,fCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      flags,frame,dst]
    have := c.branch
    have ht := c.range
    refine ⟨Init.row_distinct (c.dst_lt d) ht (by decide) (by decide)
      (Or.inl (by unfold Config.dst;split <;> omega)),row_valid (c.dst_lt d) (by decide),?_,
      cell_valid c.stack (by decide),row_valid ht (by decide)⟩
    rw [ne_eq,BitVec.toNat_eq,cell_nat c.stack (by decide : 2 ≤ 16),row_nat ht (by decide : 10 < 14)]
    omega
  have sv := symRun_sound fCountRun fCount_at s h.pc ob
  have ptr : v.getReg .x13 + signExtend12 0 = ptr32 Batch.firstBase (c.mid+n) := by
    change s.getReg .x24 + ((s.getMem (s.getReg .x19 + 80#64) +
      s.getMem (s.getReg .x8 + 0xffffffffffffff90#64)) <<< 2) +  (0 : Word) = _
    rw [add_zero,h.cells,flags,hn,frame,hm.mid,add_comm (word n),
      show word c.mid + word n = word (c.mid+n) from bv_ofNat_add _ _,index_shift]
  have hf : fetch keygenImage v = some (.base (.SW .x13 .x10 0)) :=
    CodeAt.fetch_at fWrite_at 0 0x00a6a023#32 rfl v rfl
  have size := c.fits
  have hw := sw_step hf ptr (show v.getReg .x10 = word x from h.out)
    (ptr32_valid Batch.firstRoom (by omega))
  rw [trunc_word] at hw
  let w := (v.setWord32 (ptr32 Batch.firstBase (c.mid+n)) (BitVec.ofNat 32 x)).setPC 0x2828
  have wu := symRun_sound fValueRun fValue_at w rfl (by trivial)
  have hv : v.mem = (s.setMem (rowAddr c.t 10) (word (n+1))).mem := by
    funext q
    change v.getMem q = (s.setMem (rowAddr c.t 10) (word (n+1))).getMem q
    simp only [v,Result.toState,SymState.toState_getMem,fCountRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,flags,hn]
    rw [show word n + 1#64 = word (n+1) from bv_ofNat_add n 1]
    by_cases he : q = rowAddr c.t 10
    · rw [he,if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg he,MachineState.getMem_setMem_ne he]
  have mem : w.mem = (written s c n x).mem := by
    change (v.setWord32 (ptr32 Batch.firstBase (c.mid+n)) (BitVec.ofNat 32 x)).mem = _
    simp only [written,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hv]
  refine ⟨_,(sv.trans hw).trans wu,⟨⟨⟨⟨⟨h.sp,h.fp,h.tree,h.row,h.right⟩,h.stage,h.cells⟩,h.id,h.val,h.limit,h.parity,h.dst⟩,fr.move mem,rfl,h.column,
    ?_⟩,?_,rfl⟩,mem⟩
  · change s.getMem (s.getReg .x27 + 80#64) = _
    rw [dst,(hm.y d).count]
  · change s.getMem (s.getReg .x19 + 80#64) + 1#64 = _
    rw [flags,hn];exact bv_ofNat_add _ _


theorem seg_mem {s u : MachineState} {b m : ℕ} {xs : List ℕ} (h : Batch.Segment s b m xs)
    (hm : u.mem = s.mem) : Batch.Segment u b m xs := by
  intro j hj
  exact Eq.trans (by simp only [MachineState.getWord32,MachineState.getMem,hm]) (h _ hj)

theorem written_count {c : Config} {s u : MachineState} {k x : ℕ}
    (hu : u.mem = (written s c k x).mem) (hk : k < c.cap) :
    u.getMem (rowAddr c.t 10) = word (k+1) := by
  have size := c.fits
  have h := Batch.write32_range (s:=s.setMem (rowAddr c.t 10) (word (k+1)))
    (i:=c.mid+k) Batch.firstRoom (by omega) (BitVec.ofNat 32 x)
  have ht := c.range
  have lt : (rowAddr c.t 10).toNat < Batch.firstBase := by
    rw [row_nat ht (show 10 < 14 by decide)]
    unfold Batch.firstBase
    omega
  exact (congrFun hu _).trans ((h _ (Or.inl lt)).trans MachineState.getMem_setMem_eq)

theorem written_segment {c : Config} {s u : MachineState} {xs : List ℕ} {x : ℕ}
    (hu : u.mem = (written s c xs.length x).mem) (hk : xs.length < c.cap)
    (hxs : Batch.Segment s Batch.firstBase c.mid xs) :
    Batch.Segment u Batch.firstBase c.mid (xs++[x]) := by
  have size := c.fits
  have h := Batch.row_store (s:=s) (k:=10) c.range (by decide) (word (xs.length+1))
  have hv := hxs.stable Batch.firstRoom (by omega) h (by decide)
  exact seg_mem (hv.extend Batch.firstRoom (by omega)) hu

theorem written_frame {c : Config} {s u : MachineState} {k x : ℕ}
    (hu : u.mem = (written s c k x).mem) (hk : k < c.cap)
    (q : Word) (hn : q ≠ rowAddr c.t 10)
    (hr : q.toNat < Batch.firstBase ∨ Batch.firstBase+4*86000 ≤ q.toNat) :
    u.getMem q = s.getMem q := by
  have size := c.fits
  have h := Batch.write32_range (s:=s.setMem (rowAddr c.t 10) (word (k+1)))
    (i:=c.mid+k) Batch.firstRoom (by omega) (BitVec.ofNat 32 x)
  exact (congrFun hu _).trans ((h _ hr).trans (MachineState.getMem_setMem_ne hn))
theorem saved_node {c : Config} {s u : MachineState} {k x a : ℕ} {v : Node}
    (hu : u.mem = (written s c k x).mem) (hk : k < c.cap)
    (ha : a < 160000) (h : (KeyRoot.stored s a).Holds v) :
    (KeyRoot.stored u a).Holds v := by
  have ht := c.range
  have hold (q : Word) (lo : 1361064 ≤ q.toNat) (hi : q.toNat < Batch.firstBase) :
      u.getMem q = s.getMem q := written_frame hu hk q (by
        rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 10 < 14)];omega) (.inl hi)
  rw [KeyRoot.stored,hold _ (by rw [value_nat ha];omega)
      (by rw [value_nat ha];unfold Batch.firstBase;omega),
    hold _ (by rw [second_nat ha];omega)
      (by rw [second_nat ha];unfold Batch.firstBase;omega)]
  exact h


theorem advance_stage {c : Config} {s : MachineState} {d n : ℕ}
    (hd : d < c.count) (h : Stop c s d n)
    (count : s.getMem (rowAddr c.t 10) = word n) (hn : n < c.cap) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Exit c u k (9+fuel c (d+1)) (rest c (d+1) (c.count-(d+1))) := by
  obtain ⟨v,sv,mv,gv,pv⟩ := restart h hn
  obtain ⟨w,vw,mw,gw,pw⟩ := advance gv pv hd
  have mem := mw.trans mv
  obtain ⟨u,k,wu,mu,eu⟩ := rows _ gw pw (Nat.add_sub_of_le hd)
    ((congrFun mem _).trans count) hn
  exact ⟨_,_,(sv.trans vw).trans wu,mu.trans mem,eu.prefix le_rfl⟩

theorem resume {c : Config} {s : MachineState} {d n a j : ℕ} {x : Node}
    (hd : d < c.count) (h : Next c s d a j n)
    (hx : (c.X d)[d/2]? = some x) (hj : j < (visible c d).length)
    (ha : a < 160000) (alow : a < c.lo) (val : (KeyRoot.stored s a).Holds x)
    (count : s.getMem (rowAddr c.t 10) = word n) (hn : n < c.cap) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Exit c u k (10+remaining c d j) (suffix c d j x) := by
  obtain ⟨v,k,sv,hk,mv,gv⟩ := more h hd hj
  have cnt : v.getMem (rowAddr c.t 10) = word n := (congrFun mv _).trans count
  unfold suffix
  by_cases fit : j+1 < (visible c d).length
  · rw [if_pos fit] at gv
    have ne : (visible c d).drop (j+1) ≠ [] := by
      rw [ne_eq,← List.length_eq_zero_iff,List.length_drop];omega
    obtain ⟨w,l,vw,mw,hw⟩ := seek hd hn ha alow gv (stored_move val mv) _ ne rfl
    have eq := mw.trans mv
    cases he : row c d x ((visible c d).drop (j+1)) with
    | nil =>
      rw [he] at hw
      obtain ⟨stop,lim⟩ := hw
      obtain ⟨u,b,wu,mu,eu⟩ := advance_stage hd stop ((congrFun mw _).trans cnt) hn
      exact ⟨_,_,(sv.trans vw).trans wu,mu.trans eq,eu.prefix (by unfold remaining;omega)⟩
    | cons p ps =>
      rw [he] at hw
      obtain ⟨r,b,y,req,_,hy,ord,tail,lim⟩ := hw
      refine ⟨_,_,sv.trans vw,eq,d,a,b,r,x,y,req,hd,hx,hy,ord,?_,?_⟩
      · rw [tail,suffix];rfl
      · unfold remaining;omega
  · rw [if_neg fit] at gv
    obtain ⟨u,b,vu,mu,eu⟩ := advance_stage hd gv cnt hn
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt fit)]
    exact ⟨_,_,sv.trans vu,mu.trans mv,eu.prefix (by unfold remaining;omega)⟩

theorem full_exit {c : Config} {s : MachineState} {d a j : ℕ}
    (hd : d < c.count) (h : Next c s d a j c.cap) (hj : j < (visible c d).length) :
    ∃ u k, Steps keygenImage s k k u ∧ u.mem = s.mem ∧ End c u ∧ k ≤ 8 := by
  obtain ⟨v,k,sv,hk,mv,gv⟩ := more h hd hj
  have finish {t : MachineState} (g : Stop c t d c.cap) :
      ∃ w, Steps keygenImage t 3 3 w ∧ w.mem = t.mem ∧ End c w := by
    obtain ⟨w,tw,mw,gw,pw⟩ := close g le_rfl
    exact ⟨_,tw,mw,gw.toBase,gw.tables,gw.left,pw.trans (if_pos rfl)⟩
  split at gv
  · obtain ⟨w,vw,mw,gw⟩ := gate gv le_rfl
    rw [if_pos rfl] at gw
    obtain ⟨u,wu,mu,eu⟩ := finish gw
    exact ⟨_,_,(sv.trans vw).trans wu,mu.trans (mw.trans mv),eu,by omega⟩
  · obtain ⟨u,vu,mu,eu⟩ := finish gv
    exact ⟨_,_,sv.trans vu,mu.trans mv,eu,by omega⟩

theorem after {c : Config} {s w : MachineState} {p : Word}
    {d a b j n id : ℕ} {x : Node} {z : Node × Node}
    (r : Requested c s d a b j z) (hd : d < c.count)
    (hx : (c.X d)[d/2]? = some x) (sp : cell p 20 = c.p)
    (ret : Insert.Returned s w p id) (hm : Memory c w)
    (above : 8609064 ≤ c.p.toNat) (fr : Memory c (written w c n id))
    (value : (KeyRoot.stored w a).Holds x)
    (cnt : w.getMem (rowAddr c.t 10) = word n) (lim : n < c.cap) :
    let m := c.cap-(n+1)
    ∃ u k, Steps keygenImage w k k u ∧ u.mem = (written w c n id).mem ∧
      Capped c u k (21+remaining c d j) m ((suffix c d j x).take m) := by
  have ha : a < 160000 := by
    have l := r.left
    have h := r.right
    by_cases par : d%2 = 0
    · rw [order,if_pos par] at l
      exact l
    · rw [order,if_neg par] at h
      exact h
  obtain ⟨v,wv,gv,mv⟩ := publish (r.push.back sp ret) hm cnt lim above fr
  dsimp only
  by_cases full : n+1 = c.cap
  · rw [full] at gv
    obtain ⟨u,k,vu,mu,eu,le⟩ := full_exit hd gv r.index
    rw [show c.cap-(n+1) = 0 by omega,List.take_zero]
    exact ⟨_,_,wv.trans vu,mu.trans mv,eu,by omega⟩
  · obtain ⟨u,k,vu,mu,eu⟩ := resume hd gv hx r.index ha r.priorA (saved_node mv lim ha value)
      (written_count mv lim) (by omega)
    exact ⟨_,_,wv.trans vu,mu.trans mv,(eu.prefix (by omega)).take (by omega)⟩

end Discover
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
