import ShrincsGolfCandidate.Match.Tapered.MachineReplay
import ShrincsGolfCandidate.Match.Tapered.MachineParent

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 3 instructions, 3 ordinary cycles. -/
def iKindCode : List (BitVec 32) := [
  0x0108bf83#32, 0x00100513#32, 0x14af9263#32]

shrincs_block iKindRun := symRun {noAlias := true} iKindCode 0x29d0#64 3

theorem iKind_at : CodeAt keygenImage 0x29d0#64 iKindCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def iShortCode : List (BitVec 32) := [
  0x0188ba03#32, 0x001a1513#32, 0x1680006f#32]

shrincs_block iShortRun := symRun {noAlias := true} iShortCode 0x29dc#64 3

theorem iShort_at : CodeAt keygenImage 0x29dc#64 iShortCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def iLayerCode : List (BitVec 32) := [
  0x00014537#32, 0x08054503#32]

shrincs_block iLayerRun := symRun {noAlias := true} iLayerCode 0x2b1c#64 2

theorem iLayer_at : CodeAt keygenImage 0x2b1c#64 iLayerCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def iDepthCode : List (BitVec 32) := [
  0x40a0053b#32, 0x01857513#32, 0x010005b7#32, 0xea058593#32, 0x00a58533#32,
  0x00053503#32, 0x0188ba03#32, 0x00155513#32, 0x001a1593#32, 0x00a58533#32]

shrincs_block iDepthRun := symRun {noAlias := true} iDepthCode 0x2b24#64 10

theorem iDepth_at : CodeAt keygenImage 0x2b24#64 iDepthCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def iChildrenCode : List (BitVec 32) := [
  0x00451513#32, 0x000105b7#32, 0x02058593#32, 0x00a58533#32, 0x00053583#32,
  0x00853e83#32, 0x01053603#32, 0x01853503#32, 0x0202d693#32]

shrincs_block iChildrenRun := symRun {noAlias := true} iChildrenCode 0x2b4c#64 9

theorem iChildren_at : CodeAt keygenImage 0x2b4c#64 iChildrenCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

/-- The last two levels use two different leaf address calculations. -/
structure Horizontal (a : Init.Args) : Prop where
  level : a.i < 2^a.d
  bottom : a.k = 1 → a.i < 156

theorem horizontal_root : Horizontal Init.root := ⟨by decide,by decide⟩

theorem Horizontal.children {a : Init.Args} (h : Horizontal a) (hn : Init.tip a = false)
    (b : ℕ) (l : S2769.Tr) :
    Horizontal (Init.left a b) ∧ Horizontal (Init.right a b l) := by
  have hi := h.level
  have he : a.k = 2 → 2*a.i < 156 := by
    simp only [Init.tip,decide_eq_false_iff_not,not_or] at hn
    omega
  constructor <;> constructor <;> simp only [Init.left,Init.right,pow_succ] <;> omega

def offset (k i : ℕ) := if k = 1 then 2*i else 156 + 2*i

theorem tip_range {a : Init.Args} (h : Horizontal a) (ht : Init.tip a = true)
    (ok : a.ok = true) : offset a.k a.i + 1 < 412 := by
  have he := Init.ok_iff.mp ok
  simp only [Init.tip,decide_eq_true_eq] at ht
  rcases ht with h1 | ⟨h2,_⟩
  · have := h.bottom h1
    rw [offset,if_pos h1];omega
  · have hh := h.level
    rw [show a.d = 7 by omega] at hh
    rw [offset,if_neg (by omega)];omega

theorem tip_pair {a : Init.Args} (ht : Init.tip a = true) (xs : List Leaf) :
    (ctx xs).lv a.k a.i =
      ((xs.map Leaf.node).getD (offset a.k a.i) 0,
       (xs.map Leaf.node).getD (offset a.k a.i + 1) 0) := by
  simp only [Init.tip,decide_eq_true_eq] at ht
  simp only [ctx,context,leafAt,offset,show deep 3 = 312 by decide]
  rcases ht with h1|⟨h2,h3⟩
  · rw [h1];rfl
  · rw [h2]
    simp only [show (2:ℕ)-1 = 1 by decide,show (1:ℕ) ≠ 0 by decide,
      show (2:ℕ) ≠ 1 by decide,if_false]
    rw [show 312+(2*a.i-312/2) = 156+2*a.i by omega,
      show 312+(2*a.i+1-312/2) = 156+2*a.i+1 by omega]

def kind (s : MachineState) := iKindRun.res.toState s
def sidePC (k : ℕ) : Word := if k = 1 then 0x29dc else 0x2b1c

theorem kind_steps {s : MachineState} {t k : ℕ} (hp : s.pc = 0x29d0)
    (ha : s.getReg .x17 = rowAddr t 0) (ht : t < 1024)
    (hk : s.getMem (rowAddr t 2) = word k) (hb : k ≤ 9) :
    Steps keygenImage s 3 3 (kind s) ∧ (kind s).pc = sidePC k ∧ (kind s).mem = s.mem ∧
      (kind s).getReg .x31 = word k ∧ RegsPreserved [.x10,.x31] s (kind s) := by
  have he : s.getReg .x17 + 16#64 = rowAddr t 2 := by rw [ha];exact row_offset t 2
  have ho : iKindRun.res.obligs s := by
    simp only [Result.obligs,iKindRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,he]
    exact row_valid ht (by decide : 2 < 14)
  refine ⟨symRun_sound iKindRun iKind_at s hp ho,?_,rfl,?_,
    SymState.regsPreserved (st:=iKindRun.res.st) rfl _ _⟩
  · have e : word k = 1#64 ↔ k = 1 := by
      rw [word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
    simp only [kind,Result.toState,SymState.toState_pc,iKindRun.res,E.eval,CmpOp.eval,BinOp.eval,he,hk,
      bne_iff_ne,ne_eq,e,sidePC]
    by_cases h : k = 1
    · rw [if_neg (not_not.mpr h),if_pos h];rfl
    · rw [if_pos h,if_neg h];rfl
  · change s.getMem (s.getReg .x17 + 16#64) = _
    rw [he,hk]

def sideRegs : List Reg := [.x10,.x11,.x20]

theorem offset_steps {s : MachineState} {k i t : ℕ} (hp : s.pc = sidePC k)
    (ha : s.getReg .x17 = rowAddr t 0) (ht : t < 1024)
    (hi : s.getMem (rowAddr t 3) = word i) (hl : s.getByte 82048 = 1)
    (hd : s.getMem 16776888 = 312) :
    ∃ u n, Steps keygenImage s n n u ∧ n ≤ 12 ∧ u.pc = 0x2b4c ∧
      u.getReg .x20 = word i ∧ u.getReg .x10 = word (offset k i) ∧
      RegsPreserved sideRegs s u ∧ u.mem = s.mem := by
  have he : s.getReg .x17 + 24#64 = rowAddr t 3 := by rw [ha];exact row_offset t 3
  have hs : word i <<< 1 = word (2*i) := by
    simp only [word,BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    omega
  by_cases h : k = 1
  · rw [sidePC,if_pos h] at hp
    have ho : iShortRun.res.obligs s := by
      simp only [Result.obligs,iShortRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,he]
      exact row_valid ht (by decide : 3 < 14)
    refine ⟨_,_,symRun_sound iShortRun iShort_at s hp ho,by decide,rfl,?_,?_,
      SymState.regsPreserved (st:=iShortRun.res.st) rfl _ _,rfl⟩
    · change s.getMem (s.getReg .x17 + 24#64) = _;rw [he,hi]
    · simp only [Result.toState,SymState.toState_getReg,iShortRun.res,RegFile.get,
        E.eval,BinOp.eval,he,hi,offset,if_pos h]
      exact hs
  rw [sidePC,if_neg h] at hp
  let v := iLayerRun.res.toState s
  have st : Steps keygenImage s 2 2 v := symRun_sound iLayerRun iLayer_at s hp (by trivial)
  have hv : v.getReg .x10 = 1#64 := Init.read_level hl
  have ea : v.getReg .x17 + 24#64 = rowAddr t 3 := he
  have ho : iDepthRun.res.obligs v := by
    simp only [Result.obligs,iDepthRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hv,ea]
    exact ⟨row_valid ht (by decide : 3 < 14),by decide⟩
  have sv : Steps keygenImage v 10 10 (iDepthRun.res.toState v) :=
    symRun_sound iDepthRun iDepth_at v rfl ho
  refine ⟨_,_,st.trans sv,by decide,rfl,?_,?_,?_,rfl⟩
  · change s.getMem (s.getReg .x17 + 24#64) = _;rw [he,hi]
  · have hv' : v.getMem (rowAddr t 3) = word i := hi
    have hd' : v.getMem 16776888 = 312 := hd
    simp only [Result.toState,SymState.toState_getReg,iDepthRun.res,RegFile.get,E.eval,hv]
    change (v.getMem (v.getReg .x17 + 24#64) <<< 1) +
      (v.getMem (((BinOp.w WordOp.sub).eval 0#64 1#64 &&& 24#64)+16776864#64) >>> 1) = _
    rw [ea,hv',hs,Init.deep_addr,hd',offset,if_neg h,add_comm,show (312:Word) >>> 1 = word 156 by rfl,
      word,word,bv_ofNat_add];rfl
  · intro r hr
    cases r <;> simp [sideRegs] at hr <;> rfl

end Insert
end Search

namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

def readLeaves (s : MachineState) := iChildrenRun.res.toState s
def readRegs : List Reg := [.x10,.x11,.x12,.x13,.x29]

theorem leaf_word {j : ℕ} (hj : j < 412) :
    accessValid (leafPtr j) 8 = true ∧ accessValid (leafPtr j + 8#64) 8 = true := by
  unfold leafPtr
  rw [cell_next]
  exact ⟨cell_valid leaf_room (by omega),cell_valid leaf_room (by omega)⟩

theorem leaf_index (j : ℕ) :
    (word j <<< ((4#64).toNat % 64)) + 65568#64 = leafPtr j := by
  rw [add_comm]
  unfold leafPtr cell
  congr 1
  rw [show (4#64).toNat % 64 = 4 by rfl]
  simp only [word,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem leaf_last (j : ℕ) : leafPtr j + 24#64 = leafPtr (j+1) + 8#64 := by
  rw [← leaf_advance,add_assoc];rfl

def leftNode (s : MachineState) : FtsVerify.Triple := ⟨s.getReg .x11,s.getReg .x29,0⟩
def rightNode (s : MachineState) : FtsVerify.Triple := ⟨s.getReg .x12,s.getReg .x10,0⟩

theorem read_steps {s : MachineState} {j idx : ℕ} (hp : s.pc = 0x2b4c)
    (hi : s.getReg .x10 = word j) (hj : j+1 < 412) (hn : s.getReg .x5 = word idx <<< 32)
    (hok : idx < 160000) :
    Steps keygenImage s 9 9 (readLeaves s) ∧ (readLeaves s).pc = 0x2b70 ∧
      (readLeaves s).getReg .x13 = word idx ∧ RegsPreserved readRegs s (readLeaves s) ∧
      (readLeaves s).mem = s.mem ∧ leftNode (readLeaves s) = leafWords s j ∧
      rightNode (readLeaves s) = leafWords s (j+1) := by
  have e8 : (word j <<< ((4#64).toNat % 64)) + 65576#64 = leafPtr j + 8#64 := by
    rw [show 65576#64 = 65568#64 + 8#64 by rfl,← add_assoc,leaf_index]
  have e16 : (word j <<< ((4#64).toNat % 64)) + 65584#64 = leafPtr (j+1) := by
    rw [show 65584#64 = 65568#64 + 16#64 by rfl,← add_assoc,leaf_index,leaf_advance]
  have e24 : (word j <<< ((4#64).toNat % 64)) + 65592#64 = leafPtr (j+1) + 8#64 := by
    rw [show 65592#64 = 65568#64 + 24#64 by rfl,← add_assoc,leaf_index,leaf_last]
  have ho : iChildrenRun.res.obligs s := by
    simp only [Result.obligs,iChildrenRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,hi,leaf_index,e8,e16,e24]
    have hv := leaf_word (show j < 412 by omega)
    exact ⟨(leaf_word hj).2,(leaf_word hj).1,hv.2,hv.1⟩
  refine ⟨symRun_sound iChildrenRun iChildren_at s hp ho,rfl,?_,
    SymState.regsPreserved (st:=iChildrenRun.res.st) rfl _ _,rfl,?_,?_⟩
  · simp only [readLeaves,Result.toState,SymState.toState_getReg,iChildrenRun.res,
      RegFile.get,E.eval,BinOp.eval,hn]
    exact id_shift hok
  all_goals simp only [leftNode,rightNode,readLeaves,Result.toState,SymState.toState_getReg,
    iChildrenRun.res,RegFile.get,E.eval,BinOp.eval,hi,leafWords,leaf_index,e8,e16,e24]

end Insert
end Search

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
