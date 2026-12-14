import ShrincsGolfCandidate.Match.Tapered.MachineReplay
import ShrincsGolfCandidate.Match.Tapered.MachineParent
import ShrincsGolfCandidate.Match.Tapered.MachineMore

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

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-! Leaf loading, stack preservation, and return from fresh insertion. -/
namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

theorem fuel_le {img : Image} {s u : MachineState} {n c : ℕ} (h : Steps img s n c u) :
    n ≤ c := by
  induction h with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have hi : 1 ≤ instructionCycles i := by unfold instructionCycles;split <;> decide
    omega

theorem word_nat {j : ℕ} (hj : j < 160000) : (word j).toNat = j := by
  rw [word,BitVec.toNat_ofNat];omega

structure AtTip (s : MachineState) (a : Init.Args) (idx : ℕ) (xs : List Leaf) : Prop where
  pc : s.pc = 0x29d0
  pos : Horizontal a
  tip : Init.tip a = true
  ok : a.ok = true
  row : s.getReg .x17 = rowAddr a.t 0
  high : s.getReg .x5 = word idx <<< 32
  idxOk : idx < 160000
  height : s.getMem (rowAddr a.t 2) = word a.k
  index : s.getMem (rowAddr a.t 3) = word a.i
  level : s.getByte 82048 = 1
  deep : s.getMem 16776888 = 312
  leaves : LeavesAt s xs

def changedTip := [Reg.x10,.x31] ++ (sideRegs ++ readRegs)

structure FromTip (s u : MachineState) (a : Init.Args) (idx : ℕ) (xs : List Leaf) : Prop where
  pc : u.pc = 0x2b70
  regs : RegsPreserved changedTip s u
  mem : u.mem = s.mem
  idxReg : u.getReg .x13 = word idx
  height : u.getReg .x31 = word a.k
  index : u.getReg .x20 = word a.i
  l : (leftNode u).Holds ((ctx xs).lv a.k a.i).1
  r : (rightNode u).Holds ((ctx xs).lv a.k a.i).2

theorem tip_steps {s : MachineState} {a : Init.Args} {idx : ℕ} {xs : List Leaf}
    (h : AtTip s a idx xs) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 24 ∧ FromTip s u a idx xs := by
  have ok := Init.ok_iff.mp h.ok
  have ht : a.t < 1024 := by omega
  have hj := tip_range h.pos h.tip h.ok
  obtain ⟨st,pt,mt,xt,rt⟩ := kind_steps h.pc h.row ht h.height (by omega)
  obtain ⟨v,n,sv,hn,pv,iv,jv,rv,mv⟩ := offset_steps pt ((rt _ (by decide)).trans h.row) ht
    (show (kind s).getMem (rowAddr a.t 3) = word a.i from h.index) h.level h.deep
  have hh := (rv .x5 (by decide)).trans ((rt _ (by decide)).trans h.high)
  obtain ⟨su,pu,iu,ru,mu,lu,qu⟩ := read_steps pv jv hj hh h.idxOk
  have rr : RegsPreserved (sideRegs ++ readRegs) (kind s) (readLeaves v) :=
    rv.trans ru (fun _ e => List.mem_append_left _ e) (fun _ e => List.mem_append_right _ e)
  have hm := mv.trans mt
  have he (j : ℕ) : leafWords v j = leafWords s j := by
    simp only [leafWords,MachineState.getMem,hm]
  refine ⟨_,_,st.trans (sv.trans su),by omega,pu,
    rt.trans rr (fun _ e => List.mem_append_left _ e) (fun _ e => List.mem_append_right _ e),
    mu.trans hm,iu,(rr _ (by decide)).trans xt,(ru _ (by decide)).trans iv,?_,?_⟩
  · rw [tip_pair h.tip,lu,he]
    exact h.leaves.data _ (by omega)
  · rw [tip_pair h.tip,qu,he]
    exact h.leaves.data _ hj

end Insert
end Search

namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

/-- All insertion tables lie strictly below the caller's stack and above the leaves. -/
def tableWrite (s u : MachineState) := Search.Stable s u 722072 7281064

theorem table_of_range {s u : MachineState} {b e : ℕ}
    (h : Search.Stable s u b e) (hb : 722072 ≤ b) (he : e ≤ 7281064) :
    tableWrite s u := by
  intro a ha
  exact h a (by omega)

theorem set32_table {s : MachineState} {i b n : ℕ} (hr : room32 b n)
    (hi : i < n) (hb : 722072 ≤ b) (he : b + 4*n ≤ 7281064) (v : BitVec 32) :
    tableWrite s (s.setWord32 (ptr32 b i) v) := by
  intro p hp
  apply MachineState.getMem_setMem_ne
  rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat hr hi.le]
  omega

theorem bindings {s : MachineState} {i z : ℕ} (hi : i < 160000) (hz : z < 65536)
    (j : ℕ) : tableWrite s (prepend s 6001064 722072 i z j) := by
  exact Search.Stable.trans (set32_table Pairs.roomNext hi (by decide) (by decide) _)
    (set32_table Pairs.roomHead hz (by decide) (by decide) _)

theorem rebound {s : MachineState} {i : ℕ} (hi : i < 160000) (l r : Word) :
    tableWrite s (setChildren s i l r) := by
  intro p hp
  exact children_mem hi s l r p (by omega)

theorem publication {s : MachineState} {t i z : ℕ} (ht : t < 1024)
    (hi : i < 160000) (hz : z < 65536) (j : ℕ) : tableWrite s (Seen.publish s t i z j) := by
  refine Search.Stable.trans
    (Search.Stable.trans (set32_table Seen.roomNext hi (by decide) (by decide) (BitVec.ofNat 32 j))
      (set32_table Seen.roomHead hz (by decide) (by decide) (BitVec.ofNat 32 i))) ?_
  intro p hp
  rw [Seen.publish,MachineState.getMem_setMem_ne]; · rfl
  rw [ne_eq,BitVec.toNat_eq,Init.row_nat ht (by decide : 7 < 14)];omega

theorem flags {s : MachineState} {a : Seen.Params} (hi : a.hi < 160000) (is : List ℕ) :
    tableWrite s (Seen.marked s a.hi (is.find? (Seen.twin s a))) := by
  cases he : is.find? (Seen.twin s a) with
  | none => exact fun _ _ => rfl
  | some j =>
    have hj := List.find?_some he
    simp only [Seen.twin,Bool.and_eq_true,Seen.localId,decide_eq_true_eq] at hj
    exact table_of_range (Seen.mark_stable s hi (hj.1.2.trans hi)) (by decide) (by decide)

theorem installed {s : MachineState} {a : Seen.Params} {t : ℕ}
    (ht : t < 1024) (hi : a.hi < 160000) (is : List ℕ) :
    tableWrite s (Seen.install s a t is) := by
  let v := Seen.save s a (s.getReg .x15) (s.getReg .x14)
  have hv : tableWrite s v := table_of_range
    (Seen.save_stable (s:=s) (u:=v) (a:=a) (l:=s.getReg .x15) (r:=s.getReg .x14) hi rfl)
      (by omega) (by omega)
  have hw : tableWrite v (Seen.clear v a.hi) := table_of_range
    (Seen.clear_stable (s:=v) (u:=Seen.clear v a.hi) hi rfl) (by decide) (by decide)
  exact Search.Stable.trans hv (Search.Stable.trans hw
    (Search.Stable.trans (flags (a:=a) hi is) (publication ht hi (Seen.hash_lt _ _) _)))


def protectedRegs : List Reg := [.x22,.x23,.x24,.x25,.x26,.x27]
def calleeRegs : List Reg := [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure FrameAt (s u : MachineState) (p : Word) : Prop where
  sp : u.getReg .x2 = p
  room : room p 20
  above : 7281064 ≤ p.toNat
  saved : Saved s u p
  link : Link (s.getReg .x1)
  keep : ∀ r ∈ protectedRegs, u.getReg r = s.getReg r

theorem FrameAt.move {s u v : MachineState} {p : Word} (h : FrameAt s u p)
    {rs : List Reg} (hr : RegsPreserved rs u v) (hsp : Reg.x2 ∉ rs)
    (hk : ∀ r ∈ protectedRegs, r ∉ rs)
    (hm : ∀ q : Word, p.toNat+104 ≤ q.toNat → v.getMem q = u.getMem q) : FrameAt s v p := by
  refine ⟨(hr _ hsp).trans h.sp,h.room,h.above,?_,h.link,
    fun r e => (hr r (hk r e)).trans (h.keep r e)⟩
  have he (j : ℕ) (hl : 13 ≤ j) (hj : j ≤ 19) :
      v.getMem (cell p j) = u.getMem (cell p j) :=
    hm _ (by rw [cell_nat h.room (by omega)];omega)
  rw [Saved,he 13 (by decide) (by decide),
    he 14 (by decide) (by decide),
    he 15 (by decide) (by decide),
    he 16 (by decide) (by decide),
    he 17 (by decide) (by decide),
    he 18 (by decide) (by decide),
    he 19 (by decide) (by decide)]
  exact h.saved

structure Returned (s u : MachineState) (p : Word) (i : ℕ) : Prop where
  pc : u.pc = s.getReg .x1
  sp : u.getReg .x2 = cell p 20
  out : u.getReg .x10 = word i
  keep : ∀ r ∈ calleeRegs, u.getReg r = s.getReg r

theorem return_step {s u : MachineState} {p : Word} {i : ℕ}
    (hf : FrameAt s u p) (hp : u.pc = 0x2d0c) (hi : i < 160000) (hr : u.getReg .x6 = word i) :
    Steps keygenImage u 10 10 (stackPop u) ∧ Returned s (stackPop u) p i ∧
      (stackPop u).mem = u.mem := by
  obtain ⟨st,pc,sp,ho,hm,h21,h20,h19,h18,h9,h8,_⟩ :=
    pop_steps hp hf.sp hf.room hf.saved hf.link hi hr
  refine ⟨st,⟨pc,sp,ho,?_⟩,hm⟩
  intro r he
  simp only [calleeRegs,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact h8
  · exact h9
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · have he := hf.keep r (by simpa [protectedRegs] using h)
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact he

theorem begin_frame {s : MachineState} {p : Word} {t lo n : ℕ} {tip : Bool}
    (h : Call s p t lo n tip) (ha : 7281064 ≤ p.toNat)
    (hs : (entered s).getReg .x2 = p) (hk : Saved s (entered s) p) :
    FrameAt s (entered s) p := by
  refine ⟨hs,h.space,ha,hk,h.link,?_⟩
  intro r hr
  simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Insert
end Search

namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

/-- Bucket invariant needed by a single insertion. The bound is uniform over oracle answers. -/
def Buckets (s : MachineState) (t lo idx limit : ℕ) :=
  ∀ x y : Word, ∃ is : List ℕ,
    s.getWord32 (ptr32 984216 (Seen.hash x t)) = BitVec.ofNat 32 (headId is) ∧
    Links s 6641064 is ∧ Seen.totalFee ⟨lo,idx,x,y⟩ is ≤ limit

theorem Buckets.keep {s u : MachineState} {t lo idx limit l r : ℕ}
    (h : Buckets s t lo idx limit) (hm : Search.Stable s u l r)
    (h1 : 1246360 ≤ l ∨ r ≤ 984216) (h2 : 7281064 ≤ l ∨ r ≤ 6641064) :
    Buckets u t lo idx limit := by
  intro x y
  obtain ⟨is,head,links,charge⟩ := h x y
  exact ⟨is,(hm.read32 Seen.roomHead (Seen.hash_lt _ _) h1).trans head,
    hm.links Seen.roomNext h2 links,charge⟩

structure Pending (s u : MachineState) (p : Word) (t lo idx limit : ℕ) : Prop where
  frame : FrameAt s u p
  tree : u.getReg .x17 = rowAddr t 0
  tag : u.getReg .x16 = word t
  mask : u.getReg .x28 = 65535#64
  val : u.getReg .x7 = valBase
  new : u.getReg .x13 = word idx
  idReg : u.getReg .x6 = word idx
  start : u.getMem (rowAddr t 5) = word lo
  chains : Buckets u t lo idx limit
  tok : t < 1024
  low : lo ≤ idx
  iok : idx < 160000

structure Created (s v u : MachineState) (p : Word) (t lo idx : ℕ) (x : Node) : Prop where
  result : Returned s u p idx
  effect : ∃ (a : Seen.Params) (is : List ℕ),
    a.lo = lo ∧ a.hi = idx ∧ registers a.x a.y 0 = x ∧
    v.getWord32 (ptr32 984216 (Seen.hash a.x t)) = BitVec.ofNat 32 (headId is) ∧
    Links v 6641064 is ∧ u.mem = (Seen.install v a t is).mem
  stable : tableWrite v u

theorem commit_steps {s v : MachineState} {p : Word} {t lo idx limit : ℕ} {x : Node}
    (h : Pending s v p t lo idx limit) (hp : v.pc = 0x2c34) (hx : (nodeRegs v).Holds x) :
    ∃ u n c, Steps keygenImage v n c u ∧ n ≤ limit + 51 ∧ c ≤ limit + 51 ∧
      Created s v u p t lo idx x := by
  let a : Seen.Params := ⟨lo,idx,v.getReg .x10,v.getReg .x11⟩
  obtain ⟨is,head,links,charge⟩ := h.chains a.x a.y
  have hv : Seen.AtValue v a t is :=
    ⟨hp,h.tree,h.tag,h.mask,h.val,rfl,rfl,h.new,h.idReg,h.start,head,links,h.tok,h.low,h.iok⟩
  obtain ⟨w,n,k,sw,hk,pw,rw',mw⟩ := Seen.install_steps hv
  have hs : tableWrite v w :=
    stable_move (installed (s:=v) (a:=a) h.tok h.iok is) mw
  have hf : FrameAt s w p := h.frame.move rw' (by decide) (by
    intro r e
    simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by
      intro q hq
      exact hs q (Or.inr (by have := h.frame.above;omega)))
  obtain ⟨su,hu,mu⟩ := return_step hf pw h.iok ((rw' _ (by decide)).trans h.idReg)
  have he : k ≤ limit + 41 := hk.trans (Nat.add_le_add_right charge _)
  have hn := fuel_le sw
  exact ⟨_,_,_,sw.trans su,by omega,by omega,hu,
    ⟨a,is,rfl,rfl,hx.1,head,links,mu.trans mw⟩,stable_move hs mu⟩


theorem Pending.after_hash {s u v : MachineState} {p : Word} {t lo idx limit : ℕ} {x : Node}
    (h : Pending s u p t lo idx limit) (g : Parent.Output u p v x) :
    Pending s v p t lo idx limit := by
  have ha := h.frame.above
  have ht := h.tok
  have hf := h.frame.move g.regs (by decide) (by
    intro r e
    simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (fun _ he => g.mem _ (Or.inr he))
  exact ⟨hf,(g.regs _ (by decide)).trans h.tree,(g.regs _ (by decide)).trans h.tag,
    (g.regs _ (by decide)).trans h.mask,(g.regs _ (by decide)).trans h.val,
    (g.regs _ (by decide)).trans h.new,(g.regs _ (by decide)).trans h.idReg,
    (g.mem _ (Or.inl (by rw [Init.row_nat ht (by decide : 5 < 14)];omega))).trans h.start,
    h.chains.keep g.mem (by omega) (by omega),ht,h.low,h.iok⟩

def fresh (xs : List Leaf) (k i salt : ℕ) (left right : Node) :=
  S2769.merkleNodeOf <$> S2795.Scheme.hQuery ((ctx xs).ask k i salt left right)

def Completed (s u : MachineState) (p : Word) (t lo idx : ℕ) (w : MachineState) (x : Node) :=
  ∃ v, Parent.Output u p v x ∧ Created s v w p t lo idx x

theorem finish {s u : MachineState} {p : Word} {t lo idx limit k i salt : ℕ} {left right : Node}
    (h : Pending s u p t lo idx limit) (ha : Parent.Input u p k i salt left right)
    (hk : 0 < k) (hh : k ≤ 32) (hi : i < 1024) (hn : salt < 2^42)
    (xs : List Leaf) :
    Within keygenImage u (fresh xs k i salt left right) (limit+232)
      (Completed s u p t lo idx) := by
  have hm := Parent.hash_context hk hh hi hn ha (xs.map Leaf.node)
  have hf := hm.suffix_steps (e:=limit+51) (Q:=Completed s u p t lo idx) ?_
  · rw [show 181+(limit+51) = limit+232 by omega] at hf
    exact hf
  · intro v x g
    obtain ⟨w,n,c,st,hs,hc,hw⟩ := commit_steps (h.after_hash g) g.pc g.node
    exact ⟨_,_,_,st,hs,hc,v,g,hw⟩

theorem Completed.result {s u w : MachineState} {p : Word} {t lo idx : ℕ} {x : Node}
    (h : Completed s u p t lo idx w x) : Returned s w p idx := by
  obtain ⟨_,_,hc⟩ := h
  exact hc.result

theorem Completed.rest {s u w : MachineState} {p : Word} {t lo idx : ℕ} {x : Node}
    (h : Completed s u p t lo idx w x) (hp : 7281064 ≤ p.toNat) :
    Search.Stable u w 722072 (p.toNat+104) := by
  obtain ⟨v,hv,hw⟩ := h
  intro q hq
  exact (hw.stable q (by omega)).trans (hv.mem q (by omega))

end Insert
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

/-! Full insertion for terminal tree records. -/
namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

structure Source (s : MachineState) (p : Word) (a : Init.Args) (lo n fee : ℕ) (tip : Bool)
    : Prop extends Call s p a.t lo n tip where
  frameLow : 7281064 ≤ p.toNat
  frameHigh : p.toNat + 160 ≤ 16776888
  ok : a.ok = true
  height : s.getMem (rowAddr a.t 2) = word a.k
  index : s.getMem (rowAddr a.t 3) = word a.i
  level : s.getByte 82048 = 1
  chains : Buckets s a.t lo (lo+n) fee

structure Started (s u : MachineState) (p : Word) (a : Init.Args) (lo n fee : ℕ) (tip : Bool)
    : Prop where
  source : Source s p a lo n fee tip
  frame : FrameAt s u p
  data : Data (stackPush s) u a.t lo n tip
  fp : u.getReg .x8 = cell p 20
  mem : Search.Stable s u (p.toNat+104) (p.toNat+160)
  left : u.getReg .x15 = s.getReg .x11
  right : u.getReg .x14 = s.getReg .x12
  batch : u.getReg .x13 = s.getReg .x13
  height : u.getMem (rowAddr a.t 2) = word a.k
  index : u.getMem (rowAddr a.t 3) = word a.i
  base : u.getMem (rowAddr a.t 5) = word lo
  level : u.getByte 82048 = 1
  chains : Buckets u a.t lo (lo+n) fee

theorem start {s : MachineState} {p : Word} {a : Init.Args} {lo n fee : ℕ} {tip : Bool}
    (h : Source s p a lo n fee tip) :
    ∃ u, Steps keygenImage s 29 29 u ∧ Started s u p a lo n fee tip := by
  obtain ⟨st,hd,hs,hb,hk,hm⟩ := enter_steps h.toCall
  have ha := h.frameLow
  have ht := h.tok
  have he (j : ℕ) (hj : j < 14) :
      (entered s).getMem (rowAddr a.t j) = s.getMem (rowAddr a.t j) := by
    exact hm _ (Or.inl (by rw [Init.row_nat ht hj];omega))
  refine ⟨_,st,h,begin_frame h.toCall ha hs hk,hd,hb,hm,hd.left,hd.right,
    hd.regs .x13 (by decide),(he 2 (by decide)).trans h.height,
    (he 3 (by decide)).trans h.index,(he 5 (by decide)).trans h.base,?_,
    h.chains.keep hm (by omega) (by omega)⟩
  rw [MachineState.getByte,hm _ (Or.inl (by
    change 82048 < p.toNat+104
    omega))]
  exact h.level


theorem Started.tip_pre {s u : MachineState} {p : Word} {a : Init.Args} {lo n fee : ℕ}
    {xs : List Leaf} (h : Started s u p a lo n fee true)
    (pos : Horizontal a) (tip : Init.tip a = true) (leaves : LeavesAt s xs)
    (deep : s.getMem 16776888 = 312) : AtTip u a (lo+n) xs := by
  have ha := h.frame.above
  have hb := h.source.frameHigh
  refine ⟨h.data.pc,pos,tip,h.source.ok,h.data.tree,h.data.high,h.source.limit,
    h.height,h.index,h.level,(h.mem 16776888 (Or.inr hb)).trans deep,leaves.len,?_⟩
  intro i hi
  have he : leafWords u i = leafWords s i := by
    rw [leafWords,h.mem _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      h.mem _ (Or.inl (by rw [leaf_mid hi];omega))];rfl
  rw [he]
  exact leaves.data _ hi

theorem tip_pending {s u v : MachineState} {p : Word} {a : Init.Args} {lo n fee : ℕ}
    {xs : List Leaf} (h : Started s u p a lo n fee true) (hv : FromTip u v a (lo+n) xs) :
    Pending s v p a.t lo (lo+n) fee ∧
    Parent.Input v p a.k a.i n ((ctx xs).lv a.k a.i).1 ((ctx xs).lv a.k a.i).2 := by
  have hf := h.frame.move hv.regs (by decide) (by
    intro r e
    simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (fun q _ => congrFun hv.mem q)
  have hm : Search.Stable u v 0 0 := fun q _ => congrFun hv.mem q
  have he := Init.ok_iff.mp h.source.ok
  have hi := h.source.limit
  refine ⟨⟨hf,(hv.regs _ (by decide)).trans h.data.tree,(hv.regs _ (by decide)).trans h.data.tag,
    (hv.regs _ (by decide)).trans h.data.mask,(hv.regs _ (by decide)).trans h.data.val,
    hv.idxReg,(hv.regs _ (by decide)).trans h.data.idx,(congrFun hv.mem _).trans h.base,
    h.chains.keep hm (by decide) (by decide),h.source.tok,by omega,hi⟩,
    ⟨hv.pc,hf.sp,(hv.regs _ (by decide)).trans h.fp,hf.room,?_,?_,?_,?_,hv.l,hv.r⟩⟩
  · simp only [MachineState.getByte,MachineState.getMem,hv.mem];exact h.level
  · rw [hv.height,word_nat (by omega)]
  · rw [hv.index,word_nat (by omega)]
  · rw [hv.regs _ (by decide),h.data.size,word_nat (by omega)]

def tipOracle (xs : List Leaf) (a : Init.Args) (n : ℕ) :=
  let pair := (ctx xs).lv a.k a.i
  fresh xs a.k a.i n pair.1 pair.2

def TipResult (s : MachineState) (p : Word) (a : Init.Args) (lo n : ℕ)
    (w : MachineState) (x : Node) :=
  ∃ v, Search.Stable s v (p.toNat+104) (p.toNat+160) ∧
    v.getReg .x15 = s.getReg .x11 ∧ v.getReg .x14 = s.getReg .x12 ∧
    Completed s v p a.t lo (lo+n) w x

/-- From the first instruction of insert through the caller's return address.
The two leaf addresses and the nonce are the ones used by the search oracle. -/
theorem tip_insert {s : MachineState} {p : Word} {a : Init.Args} {lo n fee : ℕ}
    {xs : List Leaf} (h : Source s p a lo n fee true)
    (pos : Horizontal a) (tip : Init.tip a = true) (leaves : LeavesAt s xs)
    (deep : s.getMem 16776888 = 312) :
    Within keygenImage s (tipOracle xs a n) (fee+285) (TipResult s p a lo n) := by
  obtain ⟨u,su,hu⟩ := start h
  obtain ⟨v,k,sv,hk,hv⟩ := tip_steps (hu.tip_pre pos tip leaves deep)
  obtain ⟨hp,ha⟩ := tip_pending hu hv
  have he := Init.ok_iff.mp h.ok
  have hi := h.limit
  have hw := finish hp ha (by omega) (by omega) (by omega) (by omega) xs
  have hr := Within.prefix_steps (e:=53) (su.trans sv) hw (by omega) (by omega)
  refine hr.weaken (by omega) ?_
  intro w x hc
  exact ⟨v,stable_move hu.mem hv.mem,(hv.regs _ (by decide)).trans hu.left,
    (hv.regs _ (by decide)).trans hu.right,hc⟩

end Insert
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

/-! Internal-node insertion on a table hit or a fresh parent query. -/
namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

theorem chain_writes {u v : MachineState} {t lo idx fee z j : ℕ}
    (h : Buckets u t lo idx fee) (hi : idx < 160000) (hz : z < 65536)
    (hm : v.mem = (prepend u 6001064 722072 idx z j).mem) : Buckets v t lo idx fee := by
  let w := u.setWord32 (ptr32 6001064 idx) (BitVec.ofNat 32 j)
  have hs : Search.Stable u w 6001064 6641064 := by
    intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Pairs.roomNext hi.le];omega
  have hv : Search.Stable w v 722072 984216 := by
    intro q hq
    rw [show v.getMem q = (prepend u 6001064 722072 idx z j).getMem q from congrFun hm q]
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Pairs.roomHead hz.le];omega
  exact (h.keep hs (by decide) (by decide)).keep hv (by decide) (by decide)

theorem chain_row {u v : MachineState} {idx z j t : ℕ} (hi : idx < 160000)
    (hz : z < 65536) (ht : t < 1024)
    (hm : v.mem = (prepend u 6001064 722072 idx z j).mem) :
    v.getMem (rowAddr t 5) = u.getMem (rowAddr t 5) := by
  rw [show v.getMem (rowAddr t 5) = (prepend u 6001064 722072 idx z j).getMem (rowAddr t 5)
    from congrFun hm _,prepend,MachineState.setWord32,MachineState.getMem_setMem_ne _,
    MachineState.setWord32,MachineState.getMem_setMem_ne _]
  · rw [ne_eq,BitVec.toNat_eq,Init.row_nat ht (by decide : 5 < 14),alignToDword_toNat,
      ptr32_nat Pairs.roomNext hi.le];omega
  · rw [ne_eq,BitVec.toNat_eq,Init.row_nat ht (by decide : 5 < 14),alignToDword_toNat,
      ptr32_nat Pairs.roomHead hz.le];omega

theorem Started.after_dispatch {s u v : MachineState} {p : Word} {a : Init.Args}
    {lo n fee : ℕ} (h : Started s u p a lo n fee false)
    (hr : RegsPreserved Pairs.allRegs u v) (hm : tableWrite u v) :
    FrameAt s v p := by
  refine h.frame.move hr (by decide) ?_ ?_
  · intro r e
    simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro q hq
    exact hm q (Or.inr (by have := h.frame.above;omega))


theorem join_pending {s u v : MachineState} {p : Word} {a : Init.Args} {lo n fee : ℕ}
    {q : Pairs.Params} {is : List ℕ} (h : Started s u p a lo n fee false)
    (idx : q.hi = lo+n) (hr : RegsPreserved Pairs.allRegs u v)
    (hv : Pairs.Outcome u v q a.t is none) :
    Pending s v p a.t lo (lo+n) fee ∧
    Parent.Input v p a.k a.i 0 (Pairs.key q).1 (Pairs.key q).2 := by
  rw [Pairs.Outcome,idx] at hv
  obtain ⟨hp,hj,hi,hk,hn,hx,hidx,hm⟩ := hv
  have hh := Pairs.hash_lt q a.t
  have he := Init.ok_iff.mp h.source.ok
  have ht := h.source.limit
  have hw : tableWrite u v := stable_move (bindings (s:=u) ht hh (headId is)) hm
  have hf := h.after_dispatch hr hw
  refine ⟨⟨hf,(hr _ (by decide)).trans h.data.tree,(hr _ (by decide)).trans h.data.tag,
    (hr _ (by decide)).trans h.data.mask,(hr _ (by decide)).trans h.data.val,
    hj,?_,(chain_row ht hh h.source.tok hm).trans h.base,
    chain_writes h.chains ht hh hm,h.source.tok,by omega,ht⟩,
    ⟨hp,hf.sp,(hr _ (by decide)).trans h.fp,hf.room,?_,?_,?_,?_,?_,?_⟩⟩
  · exact hidx
  · rw [MachineState.getByte,hw _ (Or.inl (by decide))];exact h.level
  · rw [hk,h.height,word_nat (by omega)]
  · rw [hi,h.index,word_nat (by omega)]
  · rw [hn];rfl
  · rw [Parent.leftRegs,hx.x,hx.y];exact ⟨rfl,by change (0:Word).toNat < 2;decide⟩
  · rw [Parent.rightRegs,hx.z,hx.w];exact ⟨rfl,by change (0:Word).toNat < 2;decide⟩

end Insert
end Search

namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

structure PairTable (s : MachineState) (a : Init.Args) (q : Pairs.Params)
    (b : Bool) (is : List ℕ) : Prop where
  batch : s.getReg .x13 = if b then 1#64 else 0#64
  left : firstId (s.getReg .x11) < 160000
  right : firstId (s.getReg .x12) < 160000
  x : s.getMem (valPtr (firstId (s.getReg .x11))) = q.x
  y : s.getMem (valPtr (firstId (s.getReg .x11))+8#64) = q.y
  z : s.getMem (valPtr (firstId (s.getReg .x12))) = q.z
  w : s.getMem (valPtr (firstId (s.getReg .x12))+8#64) = q.w
  head : s.getWord32 (ptr32 722072 (Pairs.hash q a.t)) = BitVec.ofNat 32 (headId is)
  links : Links s 6001064 is
  children : Pairs.children s q is

def Below (s u : MachineState) := ∀ p : Word, p.toNat < 7281064 → u.getMem p = s.getMem p

theorem Below.value {s u : MachineState} (h : Below s u) {i : ℕ} (hi : i < 160000) :
    u.getMem (valPtr i) = s.getMem (valPtr i) ∧
    u.getMem (valPtr i+8#64) = s.getMem (valPtr i+8#64) :=
  ⟨h _ (by rw [value_nat hi];omega),h _ (by rw [second_nat hi];omega)⟩

theorem Below.child {s u : MachineState} (h : Below s u) {i : ℕ} (hi : i < 160000)
    (b : Bool) : Pairs.child u i b = Pairs.child s i b := by
  rw [Pairs.child,MachineState.getWord32,h _ (by rw [child_align hi];omega)];rfl

theorem Below.pair_eq {s u : MachineState} (h : Below s u) {i : ℕ} (hi : i < 160000)
    (hv : Pairs.valid s i) (a : Pairs.Params) : Pairs.matchesPair u a i = Pairs.matchesPair s a i := by
  have hl := h.value (hv false)
  have hr := h.value (hv true)
  simp only [Pairs.matchesPair,h.child hi,Pairs.equalAt,hl.1,hl.2,hr.1,hr.2]

theorem Below.view {s u : MachineState} (h : Below s u) {a : Pairs.Params} {is : List ℕ}
    (hl : Links s 6001064 is) (hc : Pairs.children s a is) :
    Pairs.children u a is ∧ is.find? (Pairs.twin u a) = is.find? (Pairs.twin s a) ∧
      Pairs.charge u a is = Pairs.charge s a is := by
  induction is with
  | nil => exact ⟨by simp [Pairs.children],rfl,rfl⟩
  | cons i is ih =>
    rw [Links] at hl
    obtain ⟨c,e,q⟩ := ih hl.2.2.2 (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    have hv := hc i (by simp)
    have ht : Pairs.twin u a i = Pairs.twin s a i := by
      by_cases hloc : Pairs.localId a i = true
      · rw [Pairs.twin,Pairs.twin,h.pair_eq hl.2.1 (hv hloc)]
      · simp [Pairs.twin,hloc]
    refine ⟨?_,by rw [List.find?_cons,List.find?_cons,ht,e],by rw [Pairs.charge,Pairs.charge,ht,q]⟩
    intro z hz hloc b
    rcases List.mem_cons.mp hz with rfl|e
    · rw [h.child hl.2.1];exact hv hloc b
    · exact c z e hloc b


theorem Started.dispatch {s u : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {fee : ℕ} {b : Bool} {is : List ℕ} (h : Started s u p a q.lo (q.hi-q.lo) fee false)
    (hl : q.lo ≤ q.hi) (ht : PairTable s a q b is) :
    ∃ v n k, Steps keygenImage u n k v ∧ n ≤ k ∧ k ≤ Pairs.cost s q b is + 47 ∧
      RegsPreserved Pairs.allRegs u v ∧ Pairs.Outcome u v q a.t is (Pairs.lookup s q b is) := by
  have he := Nat.add_sub_of_le hl
  have ha := h.frame.above
  have hu : Below s u := fun r hr => h.mem r (Or.inl (by omega))
  have hv := hu.value ht.left
  have hw := hu.value ht.right
  have hi := h.source.limit
  have hp : Pairs.inputs u q.lo q.hi = q := by
    simp only [Pairs.inputs,h.left,h.right,hv.1,hv.2,hw.1,hw.2,ht.x,ht.y,ht.z,ht.w]
  have arg : Pairs.Input u q a.t b is :=
    ⟨h.data.pc,h.data.tree,h.data.tag,h.data.mask,h.data.val,by rw [h.data.high,he],
      h.data.loReg,by rw [h.data.idx,he],h.batch.trans ht.batch,
      by rw [h.left];exact ht.left,by rw [h.right];exact ht.right,hp,
      (h.mem.read32 Pairs.roomHead (Pairs.hash_lt q a.t) (by omega)).trans ht.head,
      h.mem.links Pairs.roomNext (by omega) ht.links,h.source.tok,hl,by omega⟩
  obtain ⟨hc,hf,hm⟩ := hu.view ht.links ht.children
  have hd := Pairs.dispatch arg hc
  simpa only [Pairs.cost,Pairs.lookup,hf,hm] using hd

theorem hit_local {s : MachineState} {q : Pairs.Params} {b : Bool} {is : List ℕ} {i : ℕ}
    (h : Pairs.lookup s q b is = some i) :
    q.lo ≤ i ∧ i < q.hi ∧ Pairs.pairAt s i = Pairs.key q := by
  rw [Pairs.lookup] at h
  split at h
  · have he := List.find?_some h
    simp only [Pairs.twin,Bool.and_eq_true,Pairs.localId,decide_eq_true_eq,Pairs.match_spec] at he
    exact ⟨he.1.1,he.1.2,he.2⟩
  · contradiction

end Insert
end Search

namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

structure HitResult (s w : MachineState) (p : Word) (i : ℕ) : Prop where
  result : Returned s w p i
  effect : ∃ u, Search.Stable s u (p.toNat+104) (p.toNat+160) ∧
    w.mem = (setChildren u i (s.getReg .x11) (s.getReg .x12)).mem

/-- The saved entry supplies both values. A hit changes the two child indices
and returns to the caller with no hash instruction on the path. -/
theorem hit_insert {s : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {fee i : ℕ} {b : Bool} {is : List ℕ}
    (h : Source s p a q.lo (q.hi-q.lo) fee false)
    (hl : q.lo ≤ q.hi) (ht : PairTable s a q b is)
    (hit : Pairs.lookup s q b is = some i) :
    ∃ w n k, Steps keygenImage s n k w ∧ n ≤ k ∧
      k ≤ Pairs.cost s q b is + 86 ∧ HitResult s w p i := by
  obtain ⟨u,su,hu⟩ := start h
  obtain ⟨v,n,k,sv,hn,hk,hr,hv⟩ := hu.dispatch hl ht
  rw [hit,Pairs.Outcome] at hv
  obtain ⟨pv,jv,mv⟩ := hv
  have hi : i < 160000 := by
    have := (hit_local hit).2.1
    have := h.limit
    omega
  have hf := hu.after_dispatch hr (stable_move (rebound (s:=u) hi _ _) mv)
  obtain ⟨sw,hw,mw⟩ := return_step hf pv hi jv
  rw [hu.left,hu.right] at mv
  exact ⟨_,_,_,su.trans (sv.trans sw),by omega,by omega,hw,⟨u,hu.mem,mw.trans mv⟩⟩


def MissResult (s : MachineState) (p : Word) (a : Init.Args) (q : Pairs.Params)
    (is : List ℕ) (w : MachineState) (x : Node) :=
  ∃ u v, Search.Stable s u (p.toNat+104) (p.toNat+160) ∧
    v.mem = (prepend u 6001064 722072 q.hi (Pairs.hash q a.t) (headId is)).mem ∧
    v.getReg .x15 = s.getReg .x11 ∧ v.getReg .x14 = s.getReg .x12 ∧
    Completed s v p a.t q.lo q.hi w x

theorem miss_insert {s : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {fee : ℕ} {b : Bool} {is : List ℕ}
    (h : Source s p a q.lo (q.hi-q.lo) fee false)
    (hl : q.lo ≤ q.hi) (ht : PairTable s a q b is)
    (miss : Pairs.lookup s q b is = none) (xs : List Leaf) :
    Within keygenImage s (fresh xs a.k a.i 0 (Pairs.key q).1 (Pairs.key q).2)
      (Pairs.cost s q b is + fee + 308) (MissResult s p a q is) := by
  obtain ⟨u,su,hu⟩ := start h
  obtain ⟨v,n,k,sv,hn,hk,hr,hv⟩ := hu.dispatch hl ht
  rw [miss] at hv
  obtain ⟨pending,hash⟩ := join_pending hu (Nat.add_sub_of_le hl).symm hr hv
  have he := Init.ok_iff.mp h.ok
  have hf := finish pending hash (by omega) (by omega) (by omega) (by decide) xs
  have hw := Within.prefix_steps (e:=Pairs.cost s q b is+76) (su.trans sv) hf (by omega) (by omega)
  refine hw.weaken (by omega) ?_
  intro w x hdone
  rw [Nat.add_sub_of_le hl] at hdone
  rw [Pairs.Outcome] at hv
  exact ⟨u,v,hu.mem,hv.2.2.2.2.2.2.2,(hr _ (by decide)).trans hu.left,
    (hr _ (by decide)).trans hu.right,hdone⟩

end Insert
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

/-! Relating the duplicate flag to the search history and the caller. -/
namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

theorem byte_unchanged {s u : MachineState} {i : ℕ} (hi : i < 160000)
    (h : ∀ q : Word, 5841064 ≤ q.toNat → q.toNat < 6001064 → u.getMem q = s.getMem q) :
    u.getByte (Seen.flag i) = s.getByte (Seen.flag i) := by
  rw [MachineState.getByte,h _ (by rw [alignToDword_toNat,Seen.flag_nat hi];omega)
    (by rw [alignToDword_toNat,Seen.flag_nat hi];omega)];rfl

theorem publish_byte {s : MachineState} {t i z j : ℕ}
    (ht : t < 1024) (hi : i < 160000) (hz : z < 65536) :
    (Seen.publish s t i z j).getByte (Seen.flag i) = s.getByte (Seen.flag i) := by
  apply byte_unchanged hi
  intro q hlo hhi
  have hn : q ≠ rowAddr t 7 := by
    rw [ne_eq,BitVec.toNat_eq,Init.row_nat ht (by decide : 7 < 14)];omega
  have he : q ≠ alignToDword (ptr32 984216 z) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Seen.roomHead hz.le];omega
  have hw : q ≠ alignToDword (ptr32 6641064 i) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Seen.roomNext hi.le];omega
  rw [Seen.publish,MachineState.getMem_setMem_ne hn,prepend,MachineState.setWord32,
    MachineState.getMem_setMem_ne he,MachineState.setWord32,MachineState.getMem_setMem_ne hw]

def checkedState (s : MachineState) (a : Seen.Params) :=
  Seen.clear (Seen.save s a (s.getReg .x15) (s.getReg .x14)) a.hi

theorem twin_before {s : MachineState} {a : Seen.Params} (hi : a.hi < 160000) :
    Seen.twin (checkedState s a) a = Seen.twin s a := by
  let v := Seen.save s a (s.getReg .x15) (s.getReg .x14)
  have hs := Seen.save_stable (a:=a) (s:=s) (u:=v) (l:=s.getReg .x15) (r:=s.getReg .x14) hi rfl
  have hv := Seen.clear_stable (s:=v) (u:=checkedState s a) hi rfl
  funext i
  by_cases h : Seen.localId a i = true
  · have hn : i < a.hi := (of_decide_eq_true h).2
    have hg := hn.trans hi
    have hm (q : Word) (hq : q.toNat < 1361064+24*a.hi) :
        (checkedState s a).getMem q = s.getMem q :=
      (hv q (by omega)).trans (hs q (Or.inl hq))
    rw [Seen.twin,Seen.twin,Seen.equalAt,Seen.equalAt,
      hm _ (by rw [value_nat hg];omega),hm _ (by rw [second_nat hg];omega)]
  · simp [Seen.twin,h]

theorem install_byte {s : MachineState} {a : Seen.Params} {t : ℕ} (ht : t < 1024)
    (hi : a.hi < 160000) (is : List ℕ) :
    (Seen.install s a t is).getByte (Seen.flag a.hi) =
      if (is.find? (Seen.twin s a)).isSome then 1 else 0 := by
  change (Seen.publish (Seen.marked (checkedState s a) a.hi
    (is.find? (Seen.twin (checkedState s a) a))) t a.hi (Seen.hash a.x t) (headId is)).getByte _ = _
  rw [publish_byte ht hi (Seen.hash_lt _ _),twin_before hi]
  cases is.find? (Seen.twin s a) with
  | none => exact getByte_setByte_eq _ _ _
  | some j => exact getByte_setByte_eq _ _ _


def value (s : MachineState) (i : ℕ) :=
  registers (s.getMem (valPtr i)) (s.getMem (valPtr i+8#64)) 0

theorem chains_unique {s : MachineState} {b : ℕ} {xs ys : List ℕ} (hx : Links s b xs)
    (hy : Links s b ys) (he : BitVec.ofNat 32 (headId xs) = BitVec.ofNat 32 (headId ys)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have ht := head_bounded hy
    have hz : headId ys = 0 := by
      change 0#32 = _ at he
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he
      omega
    exact ((zero_head hy).mp hz).symm
  | cons i xs ih =>
    rw [Links] at hx
    cases ys with
    | nil =>
      change BitVec.ofNat 32 i = 0#32 at he
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he
      omega
    | cons j ys =>
      rw [Links] at hy
      change BitVec.ofNat 32 i = BitVec.ofNat 32 j at he
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he
      have : i = j := by omega
      subst j
      rw [ih hx.2.2.2 hy.2.2.2 (hx.2.2.1.symm.trans hy.2.2.1)]

/-- Each value in the record appears in the bucket selected by its low word. -/
structure History (s : MachineState) (t lo idx : ℕ) (vs : List Node) : Prop where
  values : ∀ x, x ∈ vs ↔ ∃ j, lo ≤ j ∧ j < idx ∧ value s j = x
  cover : ∀ z, z < 65536 → ∃ is,
    s.getWord32 (ptr32 984216 z) = BitVec.ofNat 32 (headId is) ∧ Links s 6641064 is ∧
    ∀ j, lo ≤ j → j < idx → Seen.hash (s.getMem (valPtr j)) t = z → j ∈ is

theorem History.found {s : MachineState} {a : Seen.Params} {t : ℕ} {vs : List Node}
    {is : List ℕ} (h : History s t a.lo a.hi vs)
    (hh : s.getWord32 (ptr32 984216 (Seen.hash a.x t)) = BitVec.ofNat 32 (headId is))
    (hl : Links s 6641064 is) :
    (is.find? (Seen.twin s a)).isSome = true ↔ registers a.x a.y 0 ∈ vs := by
  rw [List.find?_isSome,h.values]
  simp only [Seen.twin,Seen.localId,Bool.and_eq_true,decide_eq_true_eq,Seen.equalAt,
    value,Pairs.word_pair_eq]
  constructor
  · rintro ⟨i,_,⟨h1,h2⟩,e⟩
    exact ⟨i,h1,h2,e⟩
  · rintro ⟨i,h1,h2,he⟩
    obtain ⟨js,hj,hk,hc⟩ := h.cover _ (Seen.hash_lt a.x t)
    have hm := chains_unique hl hk (hh.symm.trans hj)
    exact ⟨i,hm.symm ▸ hc i h1 h2 (by rw [he.1]),⟨h1,h2⟩,he⟩

theorem Created.duplicate {s v u : MachineState} {p : Word} {t lo idx : ℕ} {x : Node}
    {vs : List Node} (h : Created s v u p t lo idx x) (ht : t < 1024)
    (hi : idx < 160000) (hs : History v t lo idx vs) :
    u.getByte (Seen.flag idx) = if x ∈ vs then 1 else 0 := by
  obtain ⟨a,is,rfl,rfl,rfl,hh,hl,hm⟩ := h.effect
  rw [show u.getByte (Seen.flag a.hi) = (Seen.install v a t is).getByte (Seen.flag a.hi) from
    by simp only [MachineState.getByte,MachineState.getMem,hm],install_byte ht hi]
  simp only [hs.found hh hl]


theorem History.keep {s u : MachineState} {t lo idx l r : ℕ} {vs : List Node}
    (h : History s t lo idx vs) (hi : idx < 160000) (hm : Search.Stable s u l r)
    (h1 : 1246360 ≤ l ∨ r ≤ 984216) (h2 : 7281064 ≤ l ∨ r ≤ 6641064)
    (h3 : 5201064 ≤ l ∨ r ≤ 1361064) : History u t lo idx vs := by
  have hx (i : ℕ) (he : i < idx) : u.getMem (valPtr i) = s.getMem (valPtr i) :=
    hm _ (by rw [value_nat (he.trans hi)];omega)
  have hy (i : ℕ) (he : i < idx) : value u i = value s i := by
    rw [value,hx i he,hm _ (by rw [second_nat (he.trans hi)];omega)];rfl
  constructor
  · intro x
    rw [h.values]
    exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun e => by rw [hy i e]
  · intro z hz
    obtain ⟨is,head,links,cover⟩ := h.cover z hz
    refine ⟨is,(hm.read32 Seen.roomHead hz h1).trans head,hm.links Seen.roomNext h2 links,?_⟩
    intro j hj he
    rw [hx j he]
    exact cover j hj he

theorem History.pair_table {u v : MachineState} {t lo idx z j : ℕ} {vs : List Node}
    (h : History u t lo idx vs) (hi : idx < 160000) (hz : z < 65536)
    (hm : v.mem = (prepend u 6001064 722072 idx z j).mem) : History v t lo idx vs := by
  let w := u.setWord32 (ptr32 6001064 idx) (BitVec.ofNat 32 j)
  have hs : Search.Stable u w 6001064 6641064 := by
    intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Pairs.roomNext hi.le];omega
  have hv : Search.Stable w v 722072 984216 := by
    intro q hq
    rw [show v.getMem q = (prepend u 6001064 722072 idx z j).getMem q from congrFun hm q]
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Pairs.roomHead hz.le];omega
  exact (h.keep hi hs (by decide) (by decide) (by decide)).keep hi hv (by decide) (by decide)
    (by decide)

theorem Completed.duplicate {s u w : MachineState} {p : Word} {t lo idx : ℕ} {x : Node}
    {vs : List Node} (h : Completed s u p t lo idx w x)
    (ha : 7281064 ≤ p.toNat) (ht : t < 1024) (hi : idx < 160000) (hs : History u t lo idx vs) :
    w.getByte (Seen.flag idx) = if x ∈ vs then 1 else 0 := by
  obtain ⟨_,hh,hc⟩ := h
  exact hc.duplicate ht hi (hs.keep hi hh.mem (by omega) (by omega) (by omega))

end Insert
end Search

namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

theorem to_more {s w : MachineState} {p : Word} {idx : ℕ}
    {vs : List Node} {x : Node} (h : Returned s w p idx)
    (hr : room p 20) (hc : room (cell p 20) 4)
    (hs : s.getReg .x2 = cell p 20) (hl : s.getReg .x1 = 0x2924) (hi : idx < 160000)
    (hm : ∀ q : Word, p.toNat+160 ≤ q.toNat → w.getMem q = s.getMem q)
    (hf : w.getByte (Seen.flag idx) = if x ∈ vs then 1 else 0) :
    More.InsertReturn s w (cell p 20) idx (vs.contains x) := by
  refine ⟨More.CalleeReturn.of_frame hc (h.sp.trans hs.symm) h.keep ?_,h.pc.trans hl,h.out,hi,?_⟩
  · intro q hq
    rw [cell_nat hr le_rfl] at hq
    exact hm q (by omega)
  · rw [hf]
    by_cases he : x ∈ vs
    · rw [if_pos he,List.contains_iff_mem.mpr he];decide
    · have hh : vs.contains x = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp he)
      rw [if_neg he,hh];decide

theorem TipResult.to_more {s w : MachineState} {p : Word} {a : Init.Args} {lo n fee : ℕ}
    {vs : List Node} {x : Node} (hw : TipResult s p a lo n w x)
    (h : Source s p a lo n fee true) (hc : room (cell p 20) 4)
    (hl : s.getReg .x1 = 0x2924) (hist : History s a.t lo (lo+n) vs) :
    More.InsertReturn s w (cell p 20) (lo+n) (vs.contains x) := by
  obtain ⟨v,hv,_,_,hh⟩ := hw
  have ha := h.frameLow
  refine Insert.to_more hh.result h.space hc h.sp hl h.limit ?_ ?_
  · intro q hq
    exact (hh.rest ha q (Or.inr (by omega))).trans (hv q (Or.inr hq))
  · exact hh.duplicate ha h.tok h.limit
      (hist.keep h.limit hv (by omega) (by omega) (by omega))


theorem MissResult.to_more {s w : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {fee : ℕ} {vs : List Node} {x : Node} (hw : MissResult s p a q is w x)
    (h : Source s p a q.lo (q.hi-q.lo) fee false) (hle : q.lo ≤ q.hi)
    (hc : room (cell p 20) 4) (hl : s.getReg .x1 = 0x2924)
    (hist : History s a.t q.lo q.hi vs) :
    More.InsertReturn s w (cell p 20) q.hi (vs.contains x) := by
  obtain ⟨u,v,hu,hv,_,_,hh⟩ := hw
  have hi : q.hi < 160000 := by have := h.limit;omega
  have ha := h.frameLow
  have hpre := hist.keep hi hu (by omega) (by omega) (by omega)
  have hz := Pairs.hash_lt q a.t
  refine Insert.to_more hh.result h.space hc h.sp hl hi ?_ ?_
  · have hs : tableWrite u v := stable_move (bindings (s:=u) hi hz _) hv
    intro z he
    exact (hh.rest ha z (Or.inr (by omega))).trans
      ((hs z (Or.inr (by omega))).trans (hu z (Or.inr he)))
  · exact hh.duplicate ha h.tok hi (hpre.pair_table hi hz hv)

theorem tip_reserves {s : MachineState} {p : Word} {a : Init.Args}
    {lo n fee d : ℕ} {vs : List Node} {xs : List Leaf}
    (h : Source s p a lo n fee true) (pos : Horizontal a) (tip : Init.tip a = true)
    (leaves : LeavesAt s xs) (deep : s.getMem 16776888 = 312)
    (hc : room (cell p 20) 4) (hl : s.getReg .x1 = 0x2924)
    (hist : History s a.t lo (lo+n) vs) (hd : fee+285 ≤ d) :
    Reserves keygenImage s (tipOracle xs a n) d (fun w x r =>
      More.InsertReturn s w (cell p 20) (lo+n) (vs.contains x) ∧
      TipResult s p a lo n w x ∧ r = d-(fee+285)) := by
  have he := tip_insert h pos tip leaves deep
  have hg := Reserves.of_within (e:=d-(fee+285))
    (P:=fun w x r => More.InsertReturn s w (cell p 20) (lo+n) (vs.contains x) ∧
      TipResult s p a lo n w x ∧ r = d-(fee+285))
    he (fun _ _ hh => ⟨hh.to_more h hc hl hist,hh,rfl⟩)
  rw [Nat.add_sub_of_le hd] at hg
  exact hg

theorem pair_reserves {s : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {fee d : ℕ} {vs : List Node}
    (h : Source s p a q.lo (q.hi-q.lo) fee false) (hle : q.lo ≤ q.hi)
    (ht : PairTable s a q false is) (hc : room (cell p 20) 4) (hl : s.getReg .x1 = 0x2924)
    (hist : History s a.t q.lo q.hi vs) (hd : fee+308 ≤ d) (xs : List Leaf) :
    Reserves keygenImage s (fresh xs a.k a.i 0 (Pairs.key q).1 (Pairs.key q).2)
      d (fun w x r => More.InsertReturn s w (cell p 20) q.hi (vs.contains x) ∧
        MissResult s p a q is w x ∧ r = d-(fee+308)) := by
  have he := miss_insert h hle ht rfl xs
  rw [show Pairs.cost s q false is = 0 by rfl,zero_add] at he
  have hg := Reserves.of_within (e:=d-(fee+308))
    (P:=fun w x r => More.InsertReturn s w (cell p 20) q.hi (vs.contains x) ∧
      MissResult s p a q is w x ∧ r = d-(fee+308))
    he (fun _ _ hh => ⟨hh.to_more h hle hc hl hist,hh,rfl⟩)
  rw [Nat.add_sub_of_le hd] at hg
  exact hg

end Insert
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

/-! The terminal branch of lazy traversal. -/
namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert
open S2769 (VT St nextM)

/-- The stack base p belongs to insert. The four words immediately above it
are the caller's local frame. -/
structure TipCall (s : MachineState) (p : Word) (a : Init.Args)
    (xs : List Leaf) (vs : List Node) (lo fee : ℕ) : Prop where
  pc : s.pc = 0x289c
  arg : s.getReg .x10 = word a.t
  link : s.getReg .x1 = 0x2164
  sp : s.getReg .x2 = cell (cell p 20) 4
  roomInsert : room p 20
  roomCaller : room (cell p 20) 4
  lower : 7281064 ≤ p.toNat
  upper : p.toNat + 192 ≤ 16776888
  ok : a.ok = true
  pos : Horizontal a
  tip : Init.tip a = true
  cap : s.getMem (rowAddr a.t 0) = word 12
  height : s.getMem (rowAddr a.t 2) = word a.k
  index : s.getMem (rowAddr a.t 3) = word a.i
  kind : s.getMem (rowAddr a.t 4) = 1
  base : s.getMem (rowAddr a.t 5) = word lo
  size : s.getMem (rowAddr a.t 7) = word vs.length
  level : s.getByte 82048 = 1
  leaves : LeavesAt s xs
  deep : s.getMem 16776888 = 312
  limit : lo + vs.length < 160000
  hist : History s a.t lo (lo+vs.length) vs
  buckets : Buckets s a.t lo (lo+vs.length) fee

theorem TipCall.available {s : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {vs : List Node} {lo fee : ℕ}
    (h : TipCall s p a xs vs lo fee) : More.available s a.t ↔ vs.length < 12 := by
  have := h.limit
  rw [More.available,h.cap,h.size,word_nat (by omega),word_nat (by decide)]

def TipContinuation (s : MachineState) (p : Word) (a : Init.Args) (lo n fee d : ℕ)
    (w : MachineState) (x : Node) (r : ℕ) :=
  ∃ u, Search.Stable s u (p.toNat+168) (p.toNat+192) ∧
    TipResult u p a lo n w x ∧ r = d-(fee+323)

theorem tip_callee {s u : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {vs : List Node} {lo fee d : ℕ}
    (h : TipCall s p a xs vs lo fee) (hd : fee+323 ≤ d)
    (args : More.InsertArgs u a.t 0 0) (fr : More.Frame s u (cell p 20))
    (mem : Search.Stable s u ((cell p 20).toNat+8) ((cell p 20).toNat+32)) :
    Reserves keygenImage u (tipOracle xs a vs.length) (d-38) (fun w x r =>
      More.InsertReturn u w (cell p 20) (lo+vs.length) (vs.contains x) ∧
      TipContinuation s p a lo vs.length fee d w x r) := by
  have hm : Search.Stable s u (p.toNat+168) (p.toNat+192) := by
    rw [cell_nat h.roomInsert le_rfl] at mem
    exact mem
  have ha := h.lower
  have hb := h.upper
  have ht := Init.Args.tree h.ok
  have hr (j : ℕ) (hj : j < 14) :
      u.getMem (rowAddr a.t j) = s.getMem (rowAddr a.t j) :=
    hm _ (Or.inl (by rw [Init.row_nat ht hj];omega))
  have row : RowInfo u a.t lo vs.length true :=
    ⟨args.tree,(hr 4 (by decide)).trans h.kind,(hr 5 (by decide)).trans h.base,
      (hr 7 (by decide)).trans h.size,ht,h.limit⟩
  have hc : Call u p a.t lo vs.length true :=
    ⟨row,args.pc,fr.sp,h.roomInsert,by omega,Or.inr (Or.inr (Or.inr args.link))⟩
  have hu : Source u p a lo vs.length fee true :=
    ⟨hc,ha,by omega,h.ok,(hr 2 (by decide)).trans h.height,(hr 3 (by decide)).trans h.index,
      by rw [MachineState.getByte,hm _ (Or.inl (by change 82048 < p.toNat+168;omega))];exact h.level,
      h.buckets.keep hm (by omega) (by omega)⟩
  have hv : LeavesAt u xs := by
    refine ⟨h.leaves.len,?_⟩
    intro i hi
    rw [leafWords,hm _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      hm _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact h.leaves.data i hi
  have hh := tip_reserves (d:=d-38) hu h.pos h.tip hv
    ((hm 16776888 (Or.inr hb)).trans h.deep) h.roomCaller args.link
    (h.hist.keep h.limit hm (by omega) (by omega) (by omega)) (by omega)
  refine hh.spend le_rfl ?_
  rintro w x r ⟨ret,effect,he⟩
  exact ⟨r,⟨ret,u,hm,effect,by omega⟩,le_rfl⟩


def tipModel (s : MachineState) (a : Init.Args) (xs : List Leaf) (vs : List Node) :=
  More.model s a.t (pure ()) (fun _ _ _ => tipOracle xs a vs.length) (fun _ => 0)

def tipOut (vs : List Node) : More.Outcome Unit Node → Option VT × St
  | .exhausted | .stalled _ => (none,.tip vs)
  | .inserted _ v =>
    (if vs.contains v then none else some (.low v vs.length),.tip (vs ++ [v]))

theorem tip_model_eq {s : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {vs : List Node} {lo fee : ℕ}
    (h : TipCall s p a xs vs lo fee) :
    tipOut vs <$> tipModel s a xs vs = nextM (ctx xs) (.tip 12) a.k a.i (.tip vs) := by
  unfold tipModel
  rw [More.model,nextM]
  by_cases ha : More.available s a.t
  · rw [if_pos ha,if_pos (h.available.mp ha),h.kind,if_neg (by decide : (1:Word) ≠ 0)]
    simp only [tipOracle,fresh,map_eq_bind_pure_comp]
    rfl
  · rw [if_neg ha,if_neg (mt h.available.mpr ha),map_pure]
    rfl

def TipPost (s : MachineState) (p : Word) (a : Init.Args) (vs : List Node) (lo fee d : ℕ) :=
  More.Post (α:=Unit) s (fun _ : Node => lo+vs.length) vs.contains
    (fun _ _ _ => False) (fun _ => TipContinuation s p a lo vs.length fee d) (d-11)

theorem run_tip {s : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {vs : List Node} {lo fee d : ℕ}
    (h : TipCall s p a xs vs lo fee) (hd : 11 ≤ d) (he : vs.length < 12 → fee+323 ≤ d) :
    Reserves keygenImage s (tipModel s a xs vs) d (TipPost s p a vs lo fee d) := by
  have ha := h.lower
  have hi := cell_nat h.roomInsert le_rfl
  refine More.run h.pc h.arg (Init.Args.tree h.ok) h.link h.sp h.roomCaller (by omega)
    (fun _ => hd) (fun hv _ => by have := he (h.available.mp hv);omega) ?_ ?_ ?_ ?_
  · intro _ ht
    rw [h.kind] at ht;contradiction
  · intro _ ht
    rw [h.kind] at ht;contradiction
  · intro hv _ u args fr hm
    exact tip_callee h (he (h.available.mp hv)) args fr hm
  · intro _ ht
    rw [h.kind] at ht;contradiction


def TipShape (vs : List Node) : More.Outcome Unit Node → Prop
  | .exhausted => ¬vs.length < 12
  | .inserted none _ => vs.length < 12
  | _ => False

theorem tip_shape {s : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {vs : List Node} {lo fee : ℕ}
    (h : TipCall s p a xs vs lo fee) :
    PathInv (TipShape vs) (tipModel s a xs vs) := by
  unfold tipModel
  rw [More.model]
  by_cases ha : More.available s a.t
  · rw [if_pos ha,h.kind,if_neg (by decide : (1:Word) ≠ 0),map_eq_bind_pure_comp]
    exact (Out.all _).bind fun _ _ => h.available.mp ha
  · rw [if_neg ha]
    exact mt h.available.mpr ha

def TipEffect (s : MachineState) (p : Word) (a : Init.Args) (vs : List Node)
    (lo fee d : ℕ) (u : MachineState) (z : Option VT × St) (r : ℕ) : Prop :=
  More.Returned s u (word (if z.1.isSome then lo+vs.length else 0)) ∧
  (if vs.length < 12 then
     ∃ w x, TipContinuation s p a lo vs.length fee d w x r ∧
       u.mem = w.mem ∧ z = tipOut vs (.inserted none x)
   else u.mem = s.mem ∧ r = d-11 ∧ z = (none,.tip vs))

theorem next_tip {s : MachineState} {p : Word} {a : Init.Args}
    {xs : List Leaf} {vs : List Node} {lo fee d : ℕ}
    (h : TipCall s p a xs vs lo fee) (hd : 11 ≤ d) (he : vs.length < 12 → fee+323 ≤ d) :
    Reserves keygenImage s (nextM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
      (TipEffect s p a vs lo fee d) := by
  rw [← tip_model_eq h]
  have hm := SimRun.inv (run_tip h hd he) (tip_shape h)
  refine SimRun.conseq (SimRun.map (tipOut vs) hm) le_rfl ?_
  rintro u z c ⟨o,⟨⟨r,⟨hret,hpost⟩,hstep,hcy⟩,hok⟩,rfl⟩ _
  refine ⟨r,?_,hstep,hcy⟩
  unfold TipEffect
  cases o with
  | exhausted =>
    rw [if_neg (show ¬vs.length < 12 from hok)]
    exact ⟨hret,hpost.1,hpost.2,rfl⟩
  | stalled => exact False.elim hok
  | inserted arg x =>
    cases arg with
    | some => exact False.elim hok
    | none =>
      rw [if_pos (show vs.length < 12 from hok)]
      obtain ⟨w,hw,hm⟩ := hpost
      refine ⟨?_,w,x,hw,hm,rfl⟩
      cases heq : vs.contains x <;> simpa only [More.Outcome.id,tipOut,heq,
        Bool.false_eq_true,if_false,if_true,Option.isSome_none,Option.isSome_some] using hret

end Insert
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
open Init (word rowAddr row_valid row_offset)
namespace Insert
open S2769 (VT Half St Tr nextM fillM)
open Replay (Entry)

def joined (es : List Entry) (h : Half) : St := .join es h.l h.r h.xs h.ys h.q

structure Join where
  b : ℕ
  n : ℕ
  tl : Tr
  tr : Tr
  es : List Entry
  h : Half

def Join.tree (j : Join) : Tr := .join j.b j.n j.tl j.tr
def Join.fill (j : Join) (a : Init.Args) (xs : List Leaf) :=
  fillM j.b (nextM (ctx xs) j.tl (a.k-1) (2*a.i))
    (nextM (ctx xs) j.tr (a.k-1) (2*a.i+1)) (j.tl.cap+j.tr.cap) j.h

abbrev Pick := Half → VT × VT → Word

/-- On a successful read the low word is a positive child index. The sentinel
zero is reserved for failure, including an empty pending queue. -/
def packedHead (pick : Pick) (h : Half) (p : VT × VT) :=
  if firstId (pick h p) = 0 then (1:Word) else pick h p

theorem nonzero_head (pick : Pick) (h : Half) (p : VT × VT) :
    firstId (packedHead pick h p) ≠ 0 := by
  unfold packedHead
  split
  · decide
  · assumption

def packFill (pick : Pick) : Bool × Half → Word
  | (true,h) => match h.q with
    | p :: _ => packedHead pick h p
    | [] => 0
  | _ => 0

def joinInsert (xs : List Leaf) (a : Init.Args) :
    Option (Bool × Half) → ℕ → ℕ → OracleComp HashSpec Node
  | some (true,h), _, _ => match h.q with
    | p::_ => fresh xs a.k a.i 0 p.1.val p.2.val
    | [] => pure 0
  | _, _, _ => pure 0

def joinModel (s : MachineState) (a : Init.Args) (xs : List Leaf) (j : Join) (pick : Pick) :=
  More.model s a.t (j.fill a xs) (joinInsert xs a) (packFill pick)

def joinOut (j : Join) : More.Outcome (Bool × Half) Node → Option VT × St
  | .exhausted | .inserted none _ => (none,joined j.es j.h)
  | .stalled (_,h) => (none,joined j.es h)
  | .inserted (some (_,h)) x => match h.q with
    | [] => (none,joined j.es h)
    | p::q =>
      (if (j.es.map Prod.snd).contains x then none else some (.up x p.1 p.2),
       joined (j.es++[(nodes p,x)]) {h with q := q})

theorem join_model_eq {s : MachineState} {a : Init.Args} {xs : List Leaf} {j : Join} {pick : Pick}
    (hv : More.available s a.t ↔ j.es.length < j.n)
    (hk : s.getMem (rowAddr a.t 4) = 0) :
    joinOut j <$> joinModel s a xs j pick =
      nextM (ctx xs) j.tree a.k a.i (joined j.es j.h) := by
  unfold joinModel
  rw [More.model,hk,if_pos rfl,Join.tree,joined,nextM]
  simp only [hv]
  split
  · rw [map_eq_bind_pure_comp,bind_assoc]
    apply bind_congr
    rintro ⟨b,h⟩
    cases b
    · rw [if_pos (show firstId (packFill pick (false,h)) = 0 by rfl),pure_bind]
      rfl
    · cases hq : h.q with
      | nil =>
        have he : firstId (packFill pick (true,h)) = 0 := by rw [packFill,hq];rfl
        rw [if_pos he,pure_bind]
        simp only [Function.comp_apply,joinOut,joined,hq]
      | cons p q =>
        have he : firstId (packFill pick (true,h)) ≠ 0 := by
          rw [packFill,hq];exact nonzero_head _ _ _
        rw [if_neg he,joinInsert,hq]
        simp only [fresh,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply,
          joinOut,hq]
        rfl
  · rw [map_pure]
    rfl


/-- The memory data needed from a successful fill. The wrapper itself
loads the insertion registers after returning from fill. -/
structure PairReady (v : MachineState) (a : Init.Args) (lo n fee : ℕ)
    (vs : List Node) (pair : Word) (key : Node × Node) (q : Pairs.Params)
    (is : List ℕ) : Prop where
  kind : v.getMem (rowAddr a.t 4) = 0
  base : v.getMem (rowAddr a.t 5) = word lo
  size : v.getMem (rowAddr a.t 7) = word n
  height : v.getMem (rowAddr a.t 2) = word a.k
  index : v.getMem (rowAddr a.t 3) = word a.i
  level : v.getByte 82048 = 1
  hist : History v a.t lo (lo+n) vs
  buckets : Buckets v a.t lo (lo+n) fee
  lower : q.lo = lo
  upper : q.hi = lo+n
  exactKey : Pairs.key q = key
  left : firstId pair < 160000
  right : secondId pair < 160000
  x : v.getMem (valPtr (firstId pair)) = q.x
  y : v.getMem (valPtr (firstId pair)+8#64) = q.y
  z : v.getMem (valPtr (secondId pair)) = q.z
  w : v.getMem (valPtr (secondId pair)+8#64) = q.w
  head : v.getWord32 (ptr32 722072 (Pairs.hash q a.t)) = BitVec.ofNat 32 (headId is)
  links : Links v 6001064 is
  children : Pairs.children v q is

theorem PairReady.table {v u : MachineState} {a : Init.Args} {lo n fee : ℕ}
    {vs : List Node} {pair : Word} {key : Node × Node} {q : Pairs.Params} {is : List ℕ}
    (h : PairReady v a lo n fee vs pair key q is)
    (ha : More.InsertArgs u a.t (firstId pair) (secondId pair)) (hm : u.mem = v.mem) :
    PairTable u a q false is := by
  have each {i : ℕ} (hi : i < 160000) : firstId (word i) = i := by
    simp only [firstId,word,BitVec.toNat_ofNat]
    omega
  have hl := (congrArg firstId ha.left).trans (each h.left)
  have hr := (congrArg firstId ha.right).trans (each h.right)
  have hx : Search.Stable v u 0 0 := fun p _ => congrFun hm p
  have hb : Below v u := fun p _ => congrFun hm p
  refine ⟨ha.batch,hl.symm ▸ h.left,hr.symm ▸ h.right,?_,?_,?_,?_,?_,
    hx.links Pairs.roomNext (Or.inr (by decide)) h.links,(hb.view h.links h.children).1⟩
  · rw [hl,MachineState.getMem,hm];exact h.x
  · rw [hl,MachineState.getMem,hm];exact h.y
  · rw [hr,MachineState.getMem,hm];exact h.z
  · rw [hr,MachineState.getMem,hm];exact h.w
  · rw [hx.read32 Pairs.roomHead (Pairs.hash_lt _ _) (Or.inr (by decide))]
    exact h.head

structure JoinCall (s : MachineState) (p : Word) (a : Init.Args) (j : Join) (lo : ℕ) : Prop where
  pc : s.pc = 0x289c
  arg : s.getReg .x10 = word a.t
  link : s.getReg .x1 = 0x2164
  sp : s.getReg .x2 = cell (cell p 20) 4
  roomInsert : room p 20
  roomCaller : room (cell p 20) 4
  lower : 7281064 ≤ p.toNat
  upper : p.toNat + 192 ≤ 16776888
  ok : a.ok = true
  cap : s.getMem (rowAddr a.t 0) = word j.n
  size : s.getMem (rowAddr a.t 7) = word j.es.length
  kind : s.getMem (rowAddr a.t 4) = 0
  bound : j.n < 160000
  limit : lo+j.es.length < 160000

theorem JoinCall.available {s : MachineState} {p : Word} {a : Init.Args}
    {j : Join} {lo : ℕ} (h : JoinCall s p a j lo) :
    More.available s a.t ↔ j.es.length < j.n := by
  have := h.limit
  rw [More.available,h.cap,h.size,word_nat (by omega),word_nat h.bound]

theorem pair_callee {s u v : MachineState} {p : Word} {a : Init.Args}
    {j : Join} {lo fee d : ℕ} {pair : Word} {key : Node × Node}
    {q : Pairs.Params} {is : List ℕ} (h : JoinCall s p a j lo)
    (hr : PairReady v a lo j.es.length fee (j.es.map Prod.snd) pair key q is)
    (ha : More.InsertArgs u a.t (firstId pair) (secondId pair))
    (hf : More.Frame s u (cell p 20)) (hm : u.mem = v.mem)
    (hd : fee+332 ≤ d) (xs : List Leaf) :
    Reserves keygenImage u (fresh xs a.k a.i 0 key.1 key.2) (d-24) (fun w x r =>
      More.InsertReturn u w (cell p 20) (lo+j.es.length) ((j.es.map Prod.snd).contains x) ∧
      MissResult u p a q is w x ∧ r = d-(fee+332)) := by
  have hl := h.lower
  have hu := h.upper
  have hi := h.limit
  have ht := Init.Args.tree h.ok
  have hx : Search.Stable v u 0 0 := fun z _ => congrFun hm z
  have row : RowInfo u a.t lo j.es.length false :=
    ⟨ha.tree,(hx _ (Or.inr (Nat.zero_le _))).trans hr.kind,
      (hx _ (Or.inr (Nat.zero_le _))).trans hr.base,
      (hx _ (Or.inr (Nat.zero_le _))).trans hr.size,ht,hi⟩
  have hc : Call u p a.t lo j.es.length false :=
    ⟨row,ha.pc,hf.sp,h.roomInsert,by omega,Or.inr (Or.inr (Or.inr ha.link))⟩
  have hs : Source u p a q.lo (q.hi-q.lo) fee false := by
    rw [hr.lower,hr.upper,Nat.add_sub_cancel_left]
    refine ⟨hc,hl,by omega,h.ok,(hx _ (Or.inr (Nat.zero_le _))).trans hr.height,
      (hx _ (Or.inr (Nat.zero_le _))).trans hr.index,?_,
      hr.buckets.keep hx (by omega) (by omega)⟩
    rw [MachineState.getByte,hx _ (Or.inr (Nat.zero_le _))];exact hr.level
  have hist : History u a.t q.lo q.hi (j.es.map Prod.snd) := by
    rw [hr.lower,hr.upper]
    exact hr.hist.keep hi hx (by omega) (by omega) (by omega)
  have hh := pair_reserves (d:=d-24) hs (by rw [hr.lower,hr.upper];omega)
    (hr.table ha hm) h.roomCaller ha.link hist (by omega) xs
  rw [hr.exactKey,hr.upper] at hh
  refine hh.spend le_rfl ?_
  rintro w x r ⟨ret,effect,he⟩
  exact ⟨r,⟨ret,effect,by omega⟩,le_rfl⟩

abbrev FillEffect := MachineState → Bool × Half → ℕ → Prop

/-- An available row needs no insertion budget on a failed fill. On a
successful fill the stored head pair determines the charge for this call. -/
def Primed (a : Init.Args) (j : Join) (lo : ℕ) (pick : Pick) (F : FillEffect)
    (v : MachineState) (z : Bool × Half) (r : ℕ) :=
  F v z r ∧
  if firstId (packFill pick z) = 0 then 8 ≤ r
  else ∃ head tail fee q is, z.1 = true ∧ z.2.q = head :: tail ∧
    PairReady v a lo j.es.length fee (j.es.map Prod.snd) (packFill pick z) (nodes head) q is ∧
    fee+332 ≤ r

/-- Use the least valid bucket bound when charging the recursive caller.
An arbitrary larger witness could consume a sibling's remaining credit. -/
theorem PairReady.trim {v : MachineState} {a : Init.Args} {lo n fee : ℕ}
    {vs : List Node} {pair : Word} {key : Node × Node} {q : Pairs.Params} {is : List ℕ}
    (h : PairReady v a lo n fee vs pair key q is) :
    ∃ m, PairReady v a lo n m vs pair key q is ∧ m ≤ fee ∧
      ∀ k, Buckets v a.t lo (lo+n) k → m ≤ k := by
  classical
  have ex : ∃ k, Buckets v a.t lo (lo+n) k := ⟨_,h.buckets⟩
  exact ⟨Nat.find ex,{h with buckets := Nat.find_spec ex},Nat.find_min' ex h.buckets,
    fun _ hk => Nat.find_min' ex hk⟩

def JoinContinuation (p : Word) (a : Init.Args) (j : Join) (lo : ℕ) (pick : Pick)
    (F : FillEffect) (b : Option (Bool × Half)) (w : MachineState) (x : Node) (r : ℕ) :=
  ∃ v u h d head tail fee q is, b = some (true,h) ∧ h.q = head :: tail ∧
    F v (true,h) d ∧
    PairReady v a lo j.es.length fee (j.es.map Prod.snd) (packFill pick (true,h)) (nodes head) q is ∧
    More.InsertArgs u a.t (firstId (packFill pick (true,h))) (secondId (packFill pick (true,h))) ∧
    u.mem = v.mem ∧ MissResult u p a q is w x ∧
    (fee+332 ≤ d ∧ ∀ k, Buckets v a.t lo (lo+j.es.length) k → fee ≤ k) ∧ r = d-(fee+332)

def JoinPost (s : MachineState) (p : Word) (a : Init.Args) (j : Join)
    (lo d : ℕ) (pick : Pick) (F : FillEffect) :=
  More.Post s (fun _ : Node => lo+j.es.length) (j.es.map Prod.snd).contains
    (Primed a j lo pick F) (JoinContinuation p a j lo pick F) (d-11)

def FillSpec (s : MachineState) (p : Word) (a : Init.Args) (j : Join)
    (lo d : ℕ) (xs : List Leaf) (pick : Pick) (F : FillEffect) :=
  j.es.length < j.n → ∀ u, More.FillEntry s u (cell p 20) a.t →
    Reserves keygenImage u (j.fill a xs) (d-19) (fun v z r =>
      More.FillReturn u v (cell p 20) (packFill pick z) ∧ Primed a j lo pick F v z r)

theorem run_join {s : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {lo d : ℕ} {xs : List Leaf} {pick : Pick} {F : FillEffect}
    (h : JoinCall s p a j lo) (hd : 11 ≤ d) (he : j.es.length < j.n → 19 ≤ d)
    (fill : FillSpec s p a j lo d xs pick F) :
    Reserves keygenImage s (joinModel s a xs j pick) d (JoinPost s p a j lo d pick F) := by
  have ha := h.lower
  have hi := cell_nat h.roomInsert le_rfl
  refine More.run h.pc h.arg (Init.Args.tree h.ok) h.link h.sp h.roomCaller (by omega)
    (fun _ => hd) (fun _ ht => False.elim (ht h.kind))
    (fun hv _ => he (h.available.mp hv)) ?_ (fun _ ht => False.elim (ht h.kind)) ?_
  · intro hv _ u hu
    refine (fill (h.available.mp hv) u hu).spend le_rfl ?_
    rintro v z r ⟨ret,hz⟩
    refine ⟨r,⟨ret,hz,?_⟩,le_rfl⟩
    have hg := hz.2
    split at hg
    · rw [if_pos (by assumption)]
      exact hg
    · rw [if_neg (by assumption)]
      obtain ⟨_,_,fee,_,_,_,_,_,hr⟩ := hg
      omega
  · rintro _ _ v u ⟨b,z⟩ r ⟨hv,hg⟩ _ hp args fr hm
    rw [if_neg hp] at hg
    obtain ⟨head,tail,fee,q,is,hb,hq,hr,hd⟩ := hg
    change b = true at hb
    subst b
    change z.q = _ at hq
    rw [joinInsert,hq]
    obtain ⟨m,ready,le,minimal⟩ := hr.trim
    have cost : m+332 ≤ r := by omega
    refine (pair_callee h ready args fr hm cost xs).spend le_rfl ?_
    rintro w x k ⟨ret,hw,heq⟩
    exact ⟨k,⟨ret,v,u,z,r,head,tail,m,q,is,rfl,hq,hv,ready,args,hm,hw,⟨cost,minimal⟩,heq⟩,le_rfl⟩

def JoinShape (j : Join) (pick : Pick) : More.Outcome (Bool × Half) Node → Prop
  | .exhausted => ¬ j.es.length < j.n
  | .stalled z => j.es.length < j.n ∧ firstId (packFill pick z) = 0
  | .inserted (some z) _ => j.es.length < j.n ∧ firstId (packFill pick z) ≠ 0
  | .inserted none _ => False

theorem join_shape {s : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {lo : ℕ} {xs : List Leaf} {pick : Pick} (h : JoinCall s p a j lo) :
    PathInv (JoinShape j pick) (joinModel s a xs j pick) := by
  unfold joinModel
  rw [More.model]
  by_cases hv : More.available s a.t
  · rw [if_pos hv,h.kind,if_pos rfl]
    refine PathInv.bind (Out.all _) ?_
    intro z _
    split
    · exact ⟨h.available.mp hv,by assumption⟩
    · rw [map_eq_bind_pure_comp]
      exact (Out.all _).bind fun _ _ => ⟨h.available.mp hv,by assumption⟩
  · rw [if_neg hv]
    exact mt h.available.mpr hv

/-- The caller receives the local index only for a new value. In the
duplicate case the history still grows and the pair is consumed. -/
def JoinEffect (s : MachineState) (p : Word) (a : Init.Args) (j : Join)
    (lo d : ℕ) (pick : Pick) (F : FillEffect)
    (u : MachineState) (z : Option VT × St) (r : ℕ) : Prop :=
  More.Returned s u (word (if z.1.isSome then lo+j.es.length else 0)) ∧
  if j.es.length < j.n then
    (∃ v b, F v b (8+r) ∧ firstId (packFill pick b) = 0 ∧
       u.mem = v.mem ∧ z = (none,joined j.es b.2)) ∨
    (∃ w b x, JoinContinuation p a j lo pick F (some b) w x r ∧
       u.mem = w.mem ∧ z = joinOut j (.inserted (some b) x))
  else u.mem = s.mem ∧ r = d-11 ∧ z = (none,joined j.es j.h)

theorem next_join {s : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {lo d : ℕ} {xs : List Leaf} {pick : Pick} {F : FillEffect}
    (h : JoinCall s p a j lo) (hd : 11 ≤ d) (he : j.es.length < j.n → 19 ≤ d)
    (fill : FillSpec s p a j lo d xs pick F) :
    Reserves keygenImage s (nextM (ctx xs) j.tree a.k a.i (joined j.es j.h)) d
      (JoinEffect s p a j lo d pick F) := by
  rw [← join_model_eq (pick:=pick) h.available h.kind]
  have hm := SimRun.inv (run_join h hd he fill) (join_shape h)
  refine SimRun.conseq (SimRun.map (joinOut j) hm) le_rfl ?_
  rintro u z c ⟨o,⟨⟨r,⟨hret,hpost⟩,hstep,hcy⟩,hok⟩,rfl⟩ _
  refine ⟨r,?_,hstep,hcy⟩
  unfold JoinEffect
  cases o with
  | exhausted =>
    rw [if_neg (show ¬ j.es.length < j.n from hok)]
    exact ⟨hret,hpost.1,hpost.2,rfl⟩
  | stalled b =>
    obtain ⟨w,hw,hm⟩ := hpost
    rw [if_pos hok.1]
    exact ⟨hret,Or.inl ⟨w,b,hw.1,hok.2,hm,rfl⟩⟩
  | inserted ob x =>
    cases ob with
    | none => exact False.elim hok
    | some b =>
      rw [if_pos hok.1]
      obtain ⟨w,hw,hm⟩ := hpost
      refine ⟨?_,Or.inr ⟨w,b,x,hw,hm,rfl⟩⟩
      obtain ⟨_,_,z,_,head,tail,_,_,_,heq,hq,_⟩ := hw
      have hb := Option.some.inj heq
      subst b
      cases heq : (j.es.map Prod.snd).contains x <;> simpa only [More.Outcome.id,joinOut,hq,heq,
        Bool.false_eq_true,if_false,if_true,Option.isSome_none,Option.isSome_some] using hret

end Insert
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
