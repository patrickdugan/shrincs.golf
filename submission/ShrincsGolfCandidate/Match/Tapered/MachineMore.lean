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
namespace More
open Init (word rowAddr row_valid row_offset row_nat address_math)

/-- 9 instructions, 9 ordinary cycles. -/
def moreCheckCode : List (BitVec 32) := [
  0x00451593#32, 0x00751613#32, 0x40b605b3#32, 0x00130637#32, 0x49860613#32,
  0x00b605b3#32, 0x0385b603#32, 0x0005b683#32, 0x02d67663#32]

shrincs_block moreCheckRun := symRun {noAlias := true} moreCheckCode 0x289c#64 9

theorem moreCheck_at : CodeAt keygenImage 0x289c#64 moreCheckCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def morePushCode : List (BitVec 32) := [
  0xfe010113#32, 0x00113c23#32, 0x00813823#32, 0x00913423#32, 0x02010413#32]

shrincs_block morePushRun := symRun {noAlias := true} morePushCode 0x28c0#64 5

theorem morePush_at : CodeAt keygenImage 0x28c0#64 morePushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def moreTipCode : List (BitVec 32) := [
  0x0205b583#32, 0x00058c63#32]

shrincs_block moreTipRun := symRun {noAlias := true} moreTipCode 0x28d4#64 2

theorem moreTip_at : CodeAt keygenImage 0x28d4#64 moreTipCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def moreTipArgsCode : List (BitVec 32) := [
  0x00000593#32, 0x00000613#32, 0x02c0006f#32]

shrincs_block moreTipArgsRun := symRun {noAlias := true} moreTipArgsCode 0x28dc#64 3

theorem moreTipArgs_at : CodeAt keygenImage 0x28dc#64 moreTipArgsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def moreEmptyCode : List (BitVec 32) := [
  0x00000513#32, 0x00008067#32]

shrincs_block moreEmptyRun := symRun {noAlias := true} moreEmptyCode 0x28e8#64 2

theorem moreEmpty_at : CodeAt keygenImage 0x28e8#64 moreEmptyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def moreDoFillCode : List (BitVec 32) := [
  0x00050493#32, 0xfffff097#32, 0x7d8080e7#32]

shrincs_block moreDoFillRun := symRun {noAlias := true} moreDoFillCode 0x28f0#64 3

theorem moreDoFill_at : CodeAt keygenImage 0x28f0#64 moreDoFillCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def moreCheckFillCode : List (BitVec 32) := [
  0x00050593#32, 0x0005051b#32, 0x04050263#32]

shrincs_block moreCheckFillRun := symRun {noAlias := true} moreCheckFillCode 0x28fc#64 3

theorem moreCheckFill_at : CodeAt keygenImage 0x28fc#64 moreCheckFillCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def moreTipExtendCode : List (BitVec 32) := [
  0x0005859b#32, 0x0006061b#32]

shrincs_block moreTipExtendRun := symRun {noAlias := true} moreTipExtendCode 0x2910#64 2

theorem moreTipExtend_at : CodeAt keygenImage 0x2910#64 moreTipExtendCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def morePairArgsCode : List (BitVec 32) := [
  0x0205d613#32, 0x00048513#32, 0x0005859b#32, 0x0006061b#32]

shrincs_block morePairArgsRun := symRun {noAlias := true} morePairArgsCode 0x2908#64 4

theorem morePairArgs_at : CodeAt keygenImage 0x2908#64 morePairArgsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def moreDoInsertCode : List (BitVec 32) := [
  0x00000693#32, 0x00000097#32, 0x040080e7#32]

shrincs_block moreDoInsertRun := symRun {noAlias := true} moreDoInsertCode 0x2918#64 3

theorem moreDoInsert_at : CodeAt keygenImage 0x2918#64 moreDoInsertCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def moreFlagAddrCode : List (BitVec 32) := [
  0x02051593#32, 0x0205d593#32, 0x00592637#32, 0x0a860613#32, 0x00b605b3#32]

shrincs_block moreFlagAddrRun := symRun {noAlias := true} moreFlagAddrCode 0x2924#64 5

theorem moreFlagAddr_at : CodeAt keygenImage 0x2924#64 moreFlagAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- The unaligned byte load of the duplicate flag. -/
def moreFlagLoadCode : List (BitVec 32) := [
  0x0005c583#32]

theorem moreFlagLoad_at : CodeAt keygenImage 0x2938#64 moreFlagLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def moreMaskIdCode : List (BitVec 32) := [
  0x00b035b3#32, 0xfff5859b#32, 0x00a5f533#32]

shrincs_block moreMaskIdRun := symRun {noAlias := true} moreMaskIdCode 0x293c#64 3

theorem moreMaskId_at : CodeAt keygenImage 0x293c#64 moreMaskIdCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def morePopCode : List (BitVec 32) := [
  0x01813083#32, 0x01013403#32, 0x00813483#32, 0x02010113#32, 0x00008067#32]

shrincs_block morePopRun := symRun {noAlias := true} morePopCode 0x2948#64 5

theorem morePop_at : CodeAt keygenImage 0x2948#64 morePopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- Registers outside the wrapper’s stack and callee-save contract. -/
def callRegs : List Reg :=
  [.x1,.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]

/-- The three spills belonging to the wrapper's 32-byte stack frame. -/
structure Saved (s u : MachineState) (p : Word) : Prop where
  link : u.getMem (cell p 3) = s.getReg .x1
  fp : u.getMem (cell p 2) = s.getReg .x8
  tree : u.getMem (cell p 1) = s.getReg .x9

theorem Saved.move {s v u : MachineState} {p : Word} (h : Saved s v p)
    (hm : ∀ j, j = 1 ∨ j = 2 ∨ j = 3 → u.getMem (cell p j) = v.getMem (cell p j)) :
    Saved s u p :=
  ⟨(hm 3 (Or.inr (Or.inr rfl))).trans h.link,
    (hm 2 (Or.inr (Or.inl rfl))).trans h.fp,
    (hm 1 (Or.inl rfl)).trans h.tree⟩

theorem Saved.stable {s v u : MachineState} {p : Word} {lo hi : ℕ}
    (h : Saved s v p) (hr : room p 4) (hm : Search.Stable v u lo hi)
    (hd : hi ≤ p.toNat + 8 ∨ p.toNat + 32 ≤ lo) : Saved s u p := by
  apply h.move
  intro j hj
  apply hm
  rw [cell_nat hr (by omega)]
  omega

private theorem delta (p : Word) {j : ℕ} (_hj : j ≤ 4) :
    cell p 4 + word (2^64-32+8*j) = cell p j := by
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem check_address {s : MachineState} {t : ℕ}
    (ht : t < 1024) (ha : s.getReg .x10 = word t) :
    (1246360 : Word) + ((s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)) = rowAddr t 0 := by
  rw [ha, address_math ht]

private theorem check_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x289c)
    (ha : s.getReg .x10 = word t) (ht : t < 1024) :
    ∃ u, Steps keygenImage s 9 9 u ∧
      u.pc = (if (s.getMem (rowAddr t 7)).toNat < (s.getMem (rowAddr t 0)).toNat
        then 0x28c0 else 0x28e8) ∧
      u.getReg .x11 = rowAddr t 0 ∧
      RegsPreserved [.x11,.x12,.x13] s u ∧ u.mem = s.mem := by
  let u := moreCheckRun.res.toState s
  let d := (s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)
  have haddr : d + 1246360#64 = rowAddr t 0 := by
    rw [add_comm]
    exact check_address ht ha
  have hcount : d + 1246416#64 = rowAddr t 7 := by
    rw [show 1246416#64 = 1246360#64 + 56#64 by rfl,← add_assoc,haddr]
    exact row_offset t 7
  have ho : moreCheckRun.res.obligs s := by
    simp only [Result.obligs,moreCheckRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (d + 1246360#64) 8 = true ∧ accessValid (d + 1246416#64) 8 = true
    rw [haddr,hcount]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  refine ⟨u,symRun_sound moreCheckRun moreCheck_at s hp ho,?_,haddr,
    SymState.regsPreserved (st:=moreCheckRun.res.st) rfl _ _,rfl⟩
  change (if !(s.getMem (d + 1246416#64)).ult (s.getMem (d + 1246360#64))
    then 0x28e8 else 0x28c0) = _
  rw [haddr,hcount]
  by_cases h : (s.getMem (rowAddr t 7)).toNat < (s.getMem (rowAddr t 0)).toNat
  · rw [if_pos h,BitVec.ult_iff_toNat_lt.mpr h];rfl
  · have hh : (s.getMem (rowAddr t 7)).ult (s.getMem (rowAddr t 0)) = false :=
      Bool.eq_false_iff.mpr (fun he => h (BitVec.ult_iff_toNat_lt.mp he))
    rw [if_neg h,hh];rfl

private def push (s : MachineState) := morePushRun.res.toState s

private theorem push_mem {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 4)
    (q : Word) :
    (push s).getMem q = if q = cell p 1 then s.getReg .x9 else
      if q = cell p 2 then s.getReg .x8 else
      if q = cell p 3 then s.getReg .x1 else s.getMem q := by
  simp only [push,Result.toState,SymState.toState_getMem,morePushRun.res,memEval,
    Addr.eval,E.eval,hs]
  rw [← delta p (by decide : 1 ≤ 4),← delta p (by decide : 2 ≤ 4),
    ← delta p (by decide : 3 ≤ 4)]
  rfl

private theorem push_steps {s : MachineState} {p : Word} (hp : s.pc = 0x28c0)
    (hs : s.getReg .x2 = cell p 4) (hr : room p 4) :
    Steps keygenImage s 5 5 (push s) ∧ (push s).pc = 0x28d4 ∧
      (push s).getReg .x2 = p ∧ (push s).getReg .x8 = cell p 4 ∧
      RegsPreserved [.x2,.x8] s (push s) ∧ Saved s (push s) p ∧
      Search.Stable s (push s) (p.toNat+8) (p.toNat+32) := by
  have ho : morePushRun.res.obligs s := by
    simp only [Result.obligs,morePushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    have hv (i : ℕ) (hi : i < 4) :
        accessValid (cell p 4 + word (2^64-32+8*i)) 8 = true := by
      rw [delta p hi.le];exact cell_valid hr hi
    exact ⟨hv 1 (by decide),hv 2 (by decide),hv 3 (by decide)⟩
  refine ⟨symRun_sound morePushRun morePush_at s hp ho,rfl,?_,hs,
    SymState.regsPreserved (st:=morePushRun.res.st) rfl _ _,?_,?_⟩
  · change s.getReg .x2 + 0xffffffffffffffe0#64 = _
    rw [hs]
    exact (delta p (by decide : 0 ≤ 4)).trans (by simp [cell])
  · refine ⟨?_,?_,?_⟩
    · rw [push_mem hs,if_neg (cell_ne hr (by decide) (by decide) (by decide)),
        if_neg (cell_ne hr (by decide) (by decide) (by decide)),if_pos rfl]
    · rw [push_mem hs,if_neg (cell_ne hr (by decide) (by decide) (by decide)),if_pos rfl]
    · rw [push_mem hs,if_pos rfl]
  · intro q hq
    have hn (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 3) : q ≠ cell p i := by
      rw [ne_eq,BitVec.toNat_eq,cell_nat hr (by omega)];omega
    rw [push_mem hs,if_neg (hn 1 (by decide) (by decide)),
      if_neg (hn 2 (by decide) (by decide)),if_neg (hn 3 (by decide) (by decide))]

private theorem tip_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x28d4)
    (ha : s.getReg .x11 = rowAddr t 0) (ht : t < 1024) :
    ∃ u, Steps keygenImage s 2 2 u ∧
      u.pc = (if s.getMem (rowAddr t 4) = 0 then 0x28f0 else 0x28dc) ∧
      RegsPreserved [.x11] s u ∧ u.mem = s.mem := by
  let u := moreTipRun.res.toState s
  have hoff : rowAddr t 0 + 32#64 = rowAddr t 4 := row_offset t 4
  have ho : moreTipRun.res.obligs s := by
    simp only [Result.obligs,moreTipRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha,hoff]
    exact row_valid ht (by decide)
  refine ⟨u,symRun_sound moreTipRun moreTip_at s hp ho,?_,
    SymState.regsPreserved (st:=moreTipRun.res.st) rfl _ _,rfl⟩
  simp only [u,Result.toState,SymState.toState_pc,moreTipRun.res,E.eval,CmpOp.eval,BinOp.eval,ha,hoff,beq_iff_eq]
  rfl

/-- The result of the capacity and node-kind tests for an active node. -/
structure Ready (s u : MachineState) (p : Word) (t : ℕ) : Prop where
  pc : u.pc = if s.getMem (rowAddr t 4) = 0 then 0x28f0 else 0x28dc
  sp : u.getReg .x2 = p
  fp : u.getReg .x8 = cell p 4
  arg : u.getReg .x10 = word t
  saved : Saved s u p
  regs : RegsPreserved [.x2,.x8,.x11,.x12,.x13] s u
  mem : Search.Stable s u (p.toNat+8) (p.toNat+32)

/-- Capacity available at an unsigned tree row. -/
def available (s : MachineState) (t : ℕ) : Prop :=
  (s.getMem (rowAddr t 7)).toNat < (s.getMem (rowAddr t 0)).toNat

instance (s : MachineState) (t : ℕ) : Decidable (available s t) := by
  unfold available
  infer_instance

/-- Capacity exhaustion returns directly to the caller without allocating a frame. -/
theorem exhausted_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x289c)
    (ha : s.getReg .x10 = word t) (ht : t < 1024)
    (hl : s.getReg .x1 = 0x2164) (hn : ¬ available s t) :
    ∃ u, Steps keygenImage s 11 11 u ∧ u.pc = 0x2164 ∧ u.getReg .x10 = 0 ∧
      RegsPreserved [.x10,.x11,.x12,.x13] s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,hpc,_,hg,hm⟩ := check_steps hp ha ht
  change v.pc = (if available s t then 0x28c0 else 0x28e8) at hpc
  rw [if_neg hn] at hpc
  let u := moreEmptyRun.res.toState v
  have hu := symRun_sound moreEmptyRun moreEmpty_at v hpc (by trivial)
  have hlink := (hg .x1 (by decide)).trans hl
  have hret : u.pc = 0x2164 := by
    change (v.getReg .x1 &&& 0xfffffffffffffffe#64) = _
    rw [hlink];rfl
  refine ⟨u,hv.trans hu,hret,rfl,hg.trans
    (SymState.regsPreserved (clob:=[.x10]) (st:=moreEmptyRun.res.st) rfl _ _) ?_ ?_,hm⟩
  · intro r hr
    simp only [List.mem_cons] at hr ⊢
    tauto
  · intro r hr
    simp only [List.mem_cons] at hr ⊢
    tauto

/-- On an active row, the wrapper saves its frame and chooses the tip or fill path. -/
theorem ready_steps {s : MachineState} {p : Word} {t : ℕ} (hp : s.pc = 0x289c)
    (ha : s.getReg .x10 = word t) (ht : t < 1024)
    (hs : s.getReg .x2 = cell p 4) (hr : room p 4) (hbase : 1361064 ≤ p.toNat)
    (hn : available s t) :
    ∃ u, Steps keygenImage s 16 16 u ∧ Ready s u p t := by
  obtain ⟨v,hv,hpc,hrow,hregs,hmem⟩ := check_steps hp ha ht
  change v.pc = (if available s t then 0x28c0 else 0x28e8) at hpc
  rw [if_pos hn] at hpc
  obtain ⟨hw,hwp,hws,hwf,hwg,hwk,hwm⟩ :=
    push_steps hpc ((hregs .x2 (by decide)).trans hs) hr
  obtain ⟨u,hu,hup,hug,hum⟩ :=
    tip_steps hwp ((hwg .x11 (by decide)).trans hrow) ht
  have hread : (push v).getMem (rowAddr t 4) = s.getMem (rowAddr t 4) := by
    rw [hwm _ (by left;rw [row_nat ht (by decide)];omega),MachineState.getMem,hmem]
    rfl
  rw [hread] at hup
  have hg : RegsPreserved [.x2,.x8,.x11,.x12,.x13] s u := by
    apply (hregs.trans hwg (c:=[.x2,.x8,.x11,.x12,.x13]) ?_ ?_).trans hug
    all_goals intro r h
    all_goals cases r <;> first | decide | simp at h
  have hm (q : Word) (hq : q.toNat < p.toNat + 8 ∨ p.toNat + 32 ≤ q.toNat) :
      u.getMem q = s.getMem q := by
    rw [show u.getMem q = (push v).getMem q by simp only [MachineState.getMem,hum],
      hwm _ hq,MachineState.getMem,hmem]
    rfl
  have hk : Saved s u p := by
    refine ⟨?_,?_,?_⟩
    · rw [show u.getMem (cell p 3) = (push v).getMem (cell p 3) by
        simp only [MachineState.getMem,hum],hwk.link,hregs .x1 (by decide)]
    · rw [show u.getMem (cell p 2) = (push v).getMem (cell p 2) by
        simp only [MachineState.getMem,hum],hwk.fp,hregs .x8 (by decide)]
    · rw [show u.getMem (cell p 1) = (push v).getMem (cell p 1) by
        simp only [MachineState.getMem,hum],hwk.tree,hregs .x9 (by decide)]
  exact ⟨u,hv.trans (hw.trans hu),hup,(hug .x2 (by decide)).trans hws,
    (hug .x8 (by decide)).trans hwf,(hg .x10 (by decide)).trans ha,hk,hg,hm⟩

structure FillEntry (s u : MachineState) (p : Word) (t : ℕ) : Prop where
  pc : u.pc = 0x20cc
  link : u.getReg .x1 = 0x28fc
  arg : u.getReg .x10 = word t
  tree : u.getReg .x9 = word t
  sp : u.getReg .x2 = p
  fp : u.getReg .x8 = cell p 4
  saved : Saved s u p
  regs : RegsPreserved [.x1,.x2,.x8,.x9,.x11,.x12,.x13] s u
  mem : Search.Stable s u (p.toNat+8) (p.toNat+32)

/-- The non-tip branch calls fill(t). -/
theorem fill_call_steps {s v : MachineState} {p : Word} {t : ℕ}
    (h : Ready s v p t) (ht : s.getMem (rowAddr t 4) = 0) :
    ∃ u, Steps keygenImage v 3 3 u ∧ FillEntry s u p t := by
  let u := moreDoFillRun.res.toState v
  have hv := symRun_sound moreDoFillRun moreDoFill_at v (h.pc.trans (if_pos ht)) (by trivial)
  have hg : RegsPreserved [.x1,.x9] v u :=
    SymState.regsPreserved (st:=moreDoFillRun.res.st) rfl _ _
  refine ⟨u,hv,rfl,rfl,h.arg,h.arg,h.sp,h.fp,?_,?_,h.mem⟩
  · exact ⟨h.saved.link,h.saved.fp,h.saved.tree⟩
  · apply h.regs.trans hg
    all_goals intro r hr
    all_goals cases r <;> first | decide | simp at hr

structure InsertArgs (u : MachineState) (t a b : ℕ) : Prop where
  pc : u.pc = 0x295c
  link : u.getReg .x1 = 0x2924
  tree : u.getReg .x10 = word t
  left : u.getReg .x11 = word a
  right : u.getReg .x12 = word b
  batch : u.getReg .x13 = 0

private theorem insert_call_steps {s : MachineState} (hp : s.pc = 0x2918) :
    ∃ u, Steps keygenImage s 3 3 u ∧ u.pc = 0x295c ∧ u.getReg .x1 = 0x2924 ∧
      u.getReg .x13 = 0 ∧ RegsPreserved [.x1,.x13] s u ∧ u.mem = s.mem :=
  ⟨_,symRun_sound moreDoInsertRun moreDoInsert_at s hp (by trivial),rfl,rfl,rfl,
    SymState.regsPreserved (st:=moreDoInsertRun.res.st) rfl _ _,rfl⟩

/-- A tip enters insert with two zero child IDs and the batch flag clear. -/
theorem tip_call_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x28dc)
    (ht : s.getReg .x10 = word t) :
    ∃ u, Steps keygenImage s 8 8 u ∧ InsertArgs u t 0 0 ∧
      RegsPreserved [.x1,.x11,.x12,.x13] s u ∧ u.mem = s.mem := by
  let v := moreTipArgsRun.res.toState s
  have hv := symRun_sound moreTipArgsRun moreTipArgs_at s hp (by trivial)
  let w := moreTipExtendRun.res.toState v
  have hw := symRun_sound moreTipExtendRun moreTipExtend_at v rfl (by trivial)
  obtain ⟨u,hu,hp,hl,hb,hg,hm⟩ := insert_call_steps (s:=w) rfl
  have hr : RegsPreserved [.x11,.x12] s v :=
    SymState.regsPreserved (st:=moreTipArgsRun.res.st) rfl _ _
  have hwg : RegsPreserved [.x11,.x12] v w :=
    SymState.regsPreserved (st:=moreTipExtendRun.res.st) rfl _ _
  refine ⟨u,hv.trans (hw.trans hu),⟨hp,hl,(hg .x10 (by decide)).trans ht,hg .x11 (by decide),
    hg .x12 (by decide),hb⟩,(hr.trans hwg (fun _ h => h) (fun _ h => h)).trans hg ?_ ?_,hm⟩
  all_goals intro r h
  all_goals cases r <;> first | decide | simp at h


private theorem sext_low (w : Word) (h : firstId w < 160000) :
    (BinOp.w WordOp.add).eval w 0 = word (firstId w) := by
  have hv : w.truncate 32 = (word (firstId w)).truncate 32 := by
    rw [trunc_word, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm
  change ((w.truncate 32 + 0).signExtend 64) = _
  rw [hv]
  exact Insert.sext_id h

private theorem high_word (w : Word) : w >>> 32 = word (secondId w) := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,word,
    BitVec.toNat_ofNat,secondId,Nat.mod_eq_of_lt (by have := w.isLt; omega)]

private theorem word_zero {i : ℕ} (hi : i < 160000) : word i = 0#64 ↔ i = 0 := by
  rw [word,BitVec.toNat_eq,BitVec.toNat_ofNat]
  change i % 2^64 = 0 ↔ i = 0
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem fill_test_steps {s : MachineState} {w : Word} (hp : s.pc = 0x28fc)
    (ha : s.getReg .x10 = w) (hw : firstId w < 160000) :
    ∃ u, Steps keygenImage s 3 3 u ∧
      u.pc = (if firstId w = 0 then 0x2948 else 0x2908) ∧
      u.getReg .x10 = word (firstId w) ∧ u.getReg .x11 = w ∧
      RegsPreserved [.x10,.x11] s u ∧ u.mem = s.mem := by
  let u := moreCheckFillRun.res.toState s
  have hs : (BinOp.w WordOp.add).eval (s.getReg .x10) 0#64 = word (firstId w) := by
    rw [ha]
    exact sext_low w hw
  refine ⟨u,symRun_sound moreCheckFillRun moreCheckFill_at s hp (by trivial),?_,hs,ha,
    SymState.regsPreserved (st:=moreCheckFillRun.res.st) rfl _ _,rfl⟩
  simp only [u,Result.toState,SymState.toState_pc,moreCheckFillRun.res,E.eval,CmpOp.eval,hs,
    beq_iff_eq,word_zero hw]
  rfl

/-- A successful fill supplies both child IDs to a non-batch insertion. -/
theorem fill_success_steps {s : MachineState} {t : ℕ} {w : Word} (hp : s.pc = 0x28fc)
    (ha : s.getReg .x10 = w) (ht : s.getReg .x9 = word t)
    (hleft : firstId w < 160000) (hright : secondId w < 160000) (hn : firstId w ≠ 0) :
    ∃ u, Steps keygenImage s 10 10 u ∧ InsertArgs u t (firstId w) (secondId w) ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,hvp,_,hvl,hvg,hvm⟩ := fill_test_steps hp ha hleft
  rw [if_neg hn] at hvp
  let m := morePairArgsRun.res.toState v
  have hm := symRun_sound morePairArgsRun morePairArgs_at v hvp (by trivial)
  have hmg : RegsPreserved [.x10,.x11,.x12] v m :=
    SymState.regsPreserved (st:=morePairArgsRun.res.st) rfl _ _
  have hml : m.getReg .x11 = word (firstId w) := by
    change (BinOp.w WordOp.add).eval (v.getReg .x11) 0 = _
    rw [hvl]
    exact sext_low w hleft
  have hmr : m.getReg .x12 = word (secondId w) := by
    change (BinOp.w WordOp.add).eval (v.getReg .x11 >>> 32) 0 = _
    rw [hvl,high_word]
    exact Insert.sext_id hright
  obtain ⟨u,hu,hup,hl,hb,hug,hum⟩ := insert_call_steps (s:=m) rfl
  have hmt : m.getReg .x10 = word t := (hvg .x9 (by decide)).trans ht
  refine ⟨u,hv.trans (hm.trans hu),⟨hup,hl,(hug .x10 (by decide)).trans hmt,
    (hug .x11 (by decide)).trans hml,(hug .x12 (by decide)).trans hmr,hb⟩,?_,hum.trans hvm⟩
  apply hvg.trans (hmg.trans hug (c:=[.x1,.x10,.x11,.x12,.x13]) ?_ ?_)
  all_goals intro r h
  all_goals cases r <;> first | decide | simp at h

/-- State needed after returning from either callee. -/
structure Frame (s u : MachineState) (p : Word) : Prop where
  sp : u.getReg .x2 = p
  saved : Saved s u p
  regs : RegsPreserved ([.x2,.x8,.x9] ++ callRegs) s u

theorem Frame.move {s v u : MachineState} {p : Word} (h : Frame s v p)
    (hg : RegsPreserved callRegs v u)
    (hm : ∀ j, j = 1 ∨ j = 2 ∨ j = 3 → u.getMem (cell p j) = v.getMem (cell p j)) :
    Frame s u p :=
  ⟨(hg .x2 (by decide)).trans h.sp,h.saved.move hm,
    h.regs.trans hg (fun _ g => g) (by intro r g; exact List.mem_append.mpr (Or.inr g))⟩

structure Returned (s u : MachineState) (v : Word) : Prop where
  pc : u.pc = 0x2164
  val : u.getReg .x10 = v
  link : u.getReg .x1 = s.getReg .x1
  regs : RegsPreserved callRegs s u

private theorem pop_steps {s v : MachineState} {p : Word} {out : Word}
    (hp : v.pc = 0x2948) (ha : v.getReg .x10 = out) (hl : s.getReg .x1 = 0x2164)
    (hs : s.getReg .x2 = cell p 4) (hr : room p 4) (h : Frame s v p) :
    ∃ u, Steps keygenImage v 5 5 u ∧ Returned s u out ∧ u.mem = v.mem := by
  let u := morePopRun.res.toState v
  have ho : morePopRun.res.obligs v := by
    simp only [Result.obligs,morePopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    exact ⟨cell_valid (i:=1) hr (by decide),cell_valid (i:=2) hr (by decide),
      cell_valid (i:=3) hr (by decide)⟩
  have hlink : v.getMem (p+24#64) = s.getReg .x1 := h.saved.link
  have h8 : u.getReg .x8 = s.getReg .x8 := by
    change v.getMem (v.getReg .x2 + 16#64) = _
    rw [h.sp]
    exact h.saved.fp
  have h9 : u.getReg .x9 = s.getReg .x9 := by
    change v.getMem (v.getReg .x2 + 8#64) = _
    rw [h.sp]
    exact h.saved.tree
  have h2 : u.getReg .x2 = s.getReg .x2 := by
    change v.getReg .x2 + 32#64 = _
    rw [h.sp,hs]
    rfl
  have hg := SymState.regsPreserved (clob:=[.x1,.x2,.x8,.x9]) (st:=morePopRun.res.st)
    rfl v (morePopRun.res.pc.eval v)
  refine ⟨u,symRun_sound morePopRun morePop_at v hp ho,⟨?_,ha,?_,?_⟩,rfl⟩
  · change v.getMem (v.getReg .x2 + 24#64) &&& 0xfffffffffffffffe#64 = _
    rw [h.sp,hlink,hl]
    rfl
  · change v.getMem (v.getReg .x2 + 24#64) = _
    rw [h.sp,hlink]
  · intro r hrg
    by_cases h2r : r = .x2
    · subst r;exact h2
    by_cases h8r : r = .x8
    · subst r;exact h8
    by_cases h9r : r = .x9
    · subst r;exact h9
    have h1r : r ≠ .x1 := fun e => hrg (e ▸ (by decide : Reg.x1 ∈ callRegs))
    exact (hg r (by simp [h1r,h2r,h8r,h9r])).trans
      (h.regs r (by simp [h2r,h8r,h9r,hrg]))

/-- An empty fill goes straight to the epilogue and returns zero. -/
theorem fill_failure_steps {s v : MachineState} {p w : Word} (hp : v.pc = 0x28fc)
    (ha : v.getReg .x10 = w) (hn : firstId w = 0) (hl : s.getReg .x1 = 0x2164)
    (hs : s.getReg .x2 = cell p 4) (hr : room p 4) (h : Frame s v p) :
    ∃ u, Steps keygenImage v 8 8 u ∧ Returned s u 0 ∧ u.mem = v.mem := by
  obtain ⟨m,hm,hmp,hout,_,hmg,hmm⟩ := fill_test_steps hp ha (hn ▸ (by decide : 0 < 160000))
  rw [if_pos hn] at hmp
  rw [hn] at hout
  have hframe := h.move (hmg.mono (by
      intro r g
      cases r <;> first | decide | simp at g))
    (fun _ _ => by simp only [MachineState.getMem,hmm])
  obtain ⟨u,hu,hout,hmem⟩ := pop_steps hmp hout hl hs hr hframe
  exact ⟨u,hm.trans hu,hout,hmem.trans hmm⟩

/-- The wrapper exposes an inserted ID only when its duplicate byte is clear. -/
def visibleId (s : MachineState) (i : ℕ) : ℕ :=
  if s.getByte (Seen.flag i) = 0#8 then i else 0

private theorem low_shift {i : ℕ} (hi : i < 160000) :
    (word i <<< 32) >>> 32 = word i := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
  omega

private theorem check_dup_steps {s : MachineState} {i : ℕ} (hp : s.pc = 0x2924)
    (ha : s.getReg .x10 = word i) (hi : i < 160000) :
    ∃ u, Steps keygenImage s 9 9 u ∧ u.pc = 0x2948 ∧
      u.getReg .x10 = word (visibleId s i) ∧
      RegsPreserved [.x10,.x11,.x12] s u ∧ u.mem = s.mem := by
  let v := moreFlagAddrRun.res.toState s
  have hv := symRun_sound moreFlagAddrRun moreFlagAddr_at s hp (by trivial)
  have hvg : RegsPreserved [.x11,.x12] s v :=
    SymState.regsPreserved (st:=moreFlagAddrRun.res.st) rfl _ _
  have haddr : v.getReg .x11 + signExtend12 0 = Seen.flag i := by
    change ((s.getReg .x10 <<< 32) >>> 32) + 5841064#64 + 0 = _
    rw [ha,low_shift hi,add_zero,add_comm]
    rfl
  have hf : fetch keygenImage v = some (.base (.LBU .x11 .x11 0)) :=
    CodeAt.fetch_at moreFlagLoad_at 0 0x0005c583#32 rfl v rfl
  let b := s.getByte (Seen.flag i)
  let m := (v.setReg .x11 (b.zeroExtend 64)).setPC 0x293c
  have hm : Steps keygenImage v 1 1 m := by
    have hs := Steps.of_lbu hf (by rw [haddr];exact Seen.valid_flag hi)
    rw [haddr] at hs
    exact hs
  let u := moreMaskIdRun.res.toState m
  have hu := symRun_sound moreMaskIdRun moreMaskId_at m rfl (by trivial)
  have hcheck : (0#64).ult (b.zeroExtend 64) = true ↔ b ≠ 0#8 := by
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_zero,BitVec.toNat_setWidth,ne_eq,BitVec.toNat_eq,BitVec.toNat_zero]
    have hb := b.isLt
    omega
  have hmask :
      (BinOp.w WordOp.add).eval (BinOp.sltu.eval 0#64 (b.zeroExtend 64)) 0xffffffffffffffff#64
        &&& word i = word (visibleId s i) := by
    change (BinOp.w WordOp.add).eval (if (0#64).ult (b.zeroExtend 64) then 1#64 else 0#64)
      0xffffffffffffffff#64 &&& word i = _
    change _ = word (if b = 0#8 then i else 0)
    by_cases hb : b = 0#8
    · have hz : (0#64).ult (b.zeroExtend 64) = false :=
        Bool.eq_false_iff.mpr (fun g => hcheck.mp g hb)
      rw [if_pos hb,hz]
      exact BitVec.allOnes_and (x:=word i)
    · rw [if_neg hb,hcheck.mpr hb]
      change 0#64 &&& word i = _
      simp [word]
  refine ⟨u,hv.trans (hm.trans hu),rfl,?_,?_,rfl⟩
  · change (BinOp.w WordOp.add).eval (BinOp.sltu.eval 0#64 (b.zeroExtend 64))
      0xffffffffffffffff#64 &&& s.getReg .x10 = _
    rw [ha]
    exact hmask
  · have hmG : RegsPreserved [.x11] v m := by
      intro r h
      have hne : .x11 ≠ r := fun g => h (by simp [g])
      simp only [m,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hne]
    have huG : RegsPreserved [.x10,.x11] m u :=
      SymState.regsPreserved (st:=moreMaskIdRun.res.st) rfl _ _
    apply (hvg.trans hmG (c:=[.x11,.x12]) (fun _ h => h) ?_).trans huG
    all_goals intro r h
    all_goals cases r <;> first | decide | simp at h

/-- Both outcomes of the duplicate test restore the caller's frame. -/
theorem insert_return_steps {s v : MachineState} {p : Word} {i : ℕ} (hp : v.pc = 0x2924)
    (ha : v.getReg .x10 = word i) (hi : i < 160000) (hl : s.getReg .x1 = 0x2164)
    (hs : s.getReg .x2 = cell p 4) (hr : room p 4) (h : Frame s v p) :
    ∃ u, Steps keygenImage v 14 14 u ∧ Returned s u (word (visibleId v i)) ∧ u.mem = v.mem := by
  obtain ⟨m,hm,hmp,hout,hmg,hmm⟩ := check_dup_steps hp ha hi
  have hframe := h.move (hmg.mono (by intro r g;cases r <;> first | decide | simp at g))
    (fun _ _ => by simp only [MachineState.getMem,hmm])
  obtain ⟨u,hu,hout,hmem⟩ := pop_steps hmp hout hl hs hr hframe
  exact ⟨u,hm.trans hu,hout,hmem.trans hmm⟩


theorem Frame.of_ready {s v : MachineState} {p : Word} {t : ℕ} (h : Ready s v p t) :
    Frame s v p :=
  ⟨h.sp,h.saved,h.regs.mono (by intro r g;cases r <;> first | decide | simp at g)⟩

theorem Frame.of_fill {s v : MachineState} {p : Word} {t : ℕ} (h : FillEntry s v p t) :
    Frame s v p :=
  ⟨h.sp,h.saved,h.regs.mono (by intro r g;cases r <;> first | decide | simp at g)⟩

/-- Either callee leaves the wrapper's saved slots and callee-saved registers intact. -/
structure CalleeReturn (entry u : MachineState) (p : Word) : Prop where
  regs : RegsPreserved callRegs entry u
  saved : ∀ j, j = 1 ∨ j = 2 ∨ j = 3 → u.getMem (cell p j) = entry.getMem (cell p j)

theorem CalleeReturn.of_frame {entry u : MachineState} {p : Word}
    (hr : room p 4) (hsp : u.getReg .x2 = entry.getReg .x2)
    (hg : ∀ r : Reg, r ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] →
      u.getReg r = entry.getReg r)
    (hm : ∀ q : Word, p.toNat+8 ≤ q.toNat → u.getMem q = entry.getMem q) :
    CalleeReturn entry u p := by
  refine ⟨?_,?_⟩
  · intro r hn
    cases r <;> first | exact hsp | rfl | exact hg _ (by decide) | simp [callRegs] at hn
  · intro j hj
    apply hm
    rw [cell_nat hr (by omega)]
    omega

structure FillReturn (entry u : MachineState) (p w : Word) : Prop
    extends CalleeReturn entry u p where
  pc : u.pc = 0x28fc
  pair : u.getReg .x10 = w
  left : firstId w < 160000
  right : secondId w < 160000

structure InsertReturn (entry u : MachineState) (p : Word) (i : ℕ) (dup : Bool) : Prop
    extends CalleeReturn entry u p where
  pc : u.pc = 0x2924
  id : u.getReg .x10 = word i
  bound : i < 160000
  flag : dup = decide (u.getByte (Seen.flag i) ≠ 0#8)

inductive Outcome (α β : Type)
  | exhausted
  | stalled (fill : α)
  | inserted (fill : Option α) (insert : β)

def Outcome.id {α β : Type} (id : β → ℕ) (dup : β → Bool) : Outcome α β → ℕ
  | .exhausted | .stalled _ => 0
  | .inserted _ b => if dup b then 0 else id b

/-- Oracle-level control flow of more, parameterized by the two callees. -/
def model {α β : Type} (s : MachineState) (t : ℕ) (fill : OracleComp HashSpec α)
    (insert : Option α → ℕ → ℕ → OracleComp HashSpec β) (pair : α → Word) :
    OracleComp HashSpec (Outcome α β) :=
  if available s t then
    if s.getMem (rowAddr t 4) = 0 then do
      let a ← fill
      if firstId (pair a) = 0 then pure (.stalled a)
      else Outcome.inserted (some a) <$> insert (some a) (firstId (pair a)) (secondId (pair a))
    else Outcome.inserted none <$> insert none 0 0
  else pure .exhausted

/-- The wrapper's epilogue preserves the memory supplied by the last callee. -/
def Post {α β : Type} (s : MachineState) (id : β → ℕ) (dup : β → Bool)
    (F : MachineState → α → ℕ → Prop) (I : Option α → MachineState → β → ℕ → Prop)
    (onEmpty : ℕ) (u : MachineState) (o : Outcome α β) (r : ℕ) : Prop :=
  Returned s u (word (o.id id dup)) ∧
    match o with
    | .exhausted => u.mem = s.mem ∧ r = onEmpty
    | .stalled a => ∃ v, F v a (8+r) ∧ u.mem = v.mem
    | .inserted a b => ∃ v, I a v b r ∧ u.mem = v.mem

private theorem finish_insert {α β : Type} {s entry : MachineState} {p : Word} {onEmpty : ℕ}
    {I : Option α → MachineState → β → ℕ → Prop} {F : MachineState → α → ℕ → Prop}
    {id : β → ℕ} {dup : β → Bool} {a : Option α} {d : ℕ} {insert : OracleComp HashSpec β}
    (hr : room p 4) (hl : s.getReg .x1 = 0x2164) (hs : s.getReg .x2 = cell p 4)
    (hf : Frame s entry p)
    (h : Reserves keygenImage entry insert d
      (fun v b r => InsertReturn entry v p (id b) (dup b) ∧ I a v b r)) :
    Reserves keygenImage entry (Outcome.inserted a <$> insert) (14+d) (Post s id dup F I onEmpty) := by
  rw [Nat.add_comm 14 d]
  refine SimRun.then_steps_var (SimRun.map (Outcome.inserted a) h) ?_
  rintro v o c ⟨b,⟨r,⟨hv,hq⟩,hds,hdc⟩,rfl⟩ _
  obtain ⟨u,hu,hout,hm⟩ := insert_return_steps hv.pc hv.id hv.bound hl hs hr
    (hf.move hv.regs hv.saved)
  have ho : visibleId v (id b) = (Outcome.inserted a b).id id dup := by
    by_cases hclear : v.getByte (Seen.flag (id b)) = 0#8
    · simp [visibleId,Outcome.id,hv.flag,hclear]
    · simp [visibleId,Outcome.id,hv.flag,hclear]
  rw [ho] at hout
  refine ⟨14,14,u,le_rfl,hu,r,⟨hout,v,hq,hm⟩,?_,?_⟩
  all_goals simp only [ExecCost.add]
  all_goals omega


/-- Compose the ordinary instructions with specifications of the recursive fill and
insertion calls. The reserve after a fill pays eight wrapper cycles if it stopped
and twenty-four if it found a pair. The tip path spends thirty-eight wrapper cycles. -/
theorem run {α β : Type} {s : MachineState} {p : Word} {t d : ℕ}
    {fill : OracleComp HashSpec α} {insert : Option α → ℕ → ℕ → OracleComp HashSpec β}
    {pair : α → Word} {id : β → ℕ} {dup : β → Bool}
    {F : MachineState → α → ℕ → Prop} {I : Option α → MachineState → β → ℕ → Prop}
    (hp : s.pc = 0x289c) (ha : s.getReg .x10 = word t) (ht : t < 1024)
    (hl : s.getReg .x1 = 0x2164) (hs : s.getReg .x2 = cell p 4)
    (hr : room p 4) (hbase : 1361064 ≤ p.toNat)
    (hcap : ¬available s t → 11 ≤ d)
    (htip : available s t → s.getMem (rowAddr t 4) ≠ 0 → 38 ≤ d)
    (hpair : available s t → s.getMem (rowAddr t 4) = 0 → 19 ≤ d)
    (hfill : available s t → s.getMem (rowAddr t 4) = 0 → ∀ u, FillEntry s u p t →
      Reserves keygenImage u fill (d-19) (fun v a r =>
        FillReturn u v p (pair a) ∧ F v a r ∧ (if firstId (pair a) = 0 then 8 else 24) ≤ r))
    (hins_tip : available s t → s.getMem (rowAddr t 4) ≠ 0 → ∀ u, InsertArgs u t 0 0 → Frame s u p →
      Search.Stable s u (p.toNat+8) (p.toNat+32) →
      Reserves keygenImage u (insert none 0 0) (d-38) (fun v b r =>
        InsertReturn u v p (id b) (dup b) ∧ I none v b r))
    (hins_pair : available s t → s.getMem (rowAddr t 4) = 0 → ∀ v u a r, F v a r → 24 ≤ r → firstId (pair a) ≠ 0 →
      InsertArgs u t (firstId (pair a)) (secondId (pair a)) →
      Frame s u p → u.mem = v.mem →
      Reserves keygenImage u (insert (some a) (firstId (pair a)) (secondId (pair a))) (r-24)
        (fun w b k => InsertReturn u w p (id b) (dup b) ∧ I (some a) w b k)) :
    Reserves keygenImage s (model s t fill insert pair) d (Post s id dup F I (d-11)) := by
  unfold model
  by_cases hav : available s t
  · rw [if_pos hav]
    obtain ⟨v,hv,hready⟩ := ready_steps hp ha ht hs hr hbase hav
    by_cases htip0 : s.getMem (rowAddr t 4) = 0
    · rw [if_pos htip0]
      obtain ⟨entry,he,hentry⟩ := fill_call_steps hready htip0
      have hcont : ∀ u a r, FillReturn entry u p (pair a) ∧ F u a r ∧
          (if firstId (pair a) = 0 then 8 else 24) ≤ r →
          Reserves keygenImage u
            (if firstId (pair a) = 0 then pure (.stalled a) else
              Outcome.inserted (some a) <$> insert (some a) (firstId (pair a)) (secondId (pair a)))
            r (Post s id dup F I (d-11)) := by
        rintro u a r ⟨hret,hF,hfee⟩
        have hframe := (Frame.of_fill hentry).move hret.regs hret.saved
        by_cases hf : firstId (pair a) = 0
        · rw [if_pos hf] at hfee ⊢
          obtain ⟨w,hw,hout,hm⟩ := fill_failure_steps hret.pc hret.pair hf hl hs hr hframe
          have hpr : Post s id dup F I (d-11) w (.stalled a) (r-8) :=
            ⟨hout,u,(by simpa only [show 8+(r-8) = r by omega] using hF),hm⟩
          have hres := Reserves.prefix_steps hw (Reserves.pure_result _ hpr) le_rfl le_rfl
          rwa [show 8+(r-8) = r by omega] at hres
        · rw [if_neg hf] at hfee ⊢
          have htree := (hret.regs .x9 (by decide)).trans hentry.tree
          obtain ⟨w,hw,hargs,hg,hm⟩ := fill_success_steps hret.pc hret.pair htree hret.left hret.right hf
          have hframeW := hframe.move (hg.mono (by intro reg g;cases reg <;> first | decide | simp at g))
            (fun _ _ => by simp only [MachineState.getMem,hm])
          have hi := hins_pair hav htip0 u w a r hF hfee hf hargs hframeW hm
          have hres := Reserves.prefix_steps hw (finish_insert (onEmpty:=d-11) (F:=F) hr hl hs hframeW hi) le_rfl le_rfl
          rwa [show 10+(14+(r-24)) = r by omega] at hres
      have hres := Reserves.prefix_steps (hv.trans he) ((hfill hav htip0 entry hentry).bind hcont) le_rfl le_rfl
      have hd := hpair hav htip0
      rwa [show 19+(d-19) = d by omega] at hres
    · rw [if_neg htip0]
      obtain ⟨entry,he,hargs,hg,hm⟩ := tip_call_steps (hready.pc.trans (if_neg htip0)) hready.arg
      have hframe := (Frame.of_ready hready).move (hg.mono (by intro reg g;cases reg <;> first | decide | simp at g))
        (fun _ _ => by simp only [MachineState.getMem,hm])
      have hmem : Search.Stable s entry (p.toNat+8) (p.toNat+32) := by
        intro q hq
        rw [MachineState.getMem,hm]
        exact hready.mem q hq
      have hi := hins_tip hav htip0 entry hargs hframe hmem
      have hres := Reserves.prefix_steps (hv.trans he) (finish_insert (onEmpty:=d-11) (F:=F) hr hl hs hframe hi) le_rfl le_rfl
      have hd := htip hav htip0
      rwa [show 24+(14+(d-38)) = d by omega] at hres
  · rw [if_neg hav]
    obtain ⟨u,hu,hpc,hval,hg,hm⟩ := exhausted_steps hp ha ht hl hav
    have hret : Returned s u 0 :=
      ⟨hpc,hval,hg .x1 (by decide),hg.mono (by intro reg g;cases reg <;> first | decide | simp at g)⟩
    have hpr : Post s id dup F I (d-11) u .exhausted (d-11) := ⟨hret,hm,rfl⟩
    have hres := Reserves.prefix_steps hu (Reserves.pure_result _ hpr) le_rfl le_rfl
    have hd := hcap hav
    rwa [show 11+(d-11) = d by omega] at hres

end More
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
