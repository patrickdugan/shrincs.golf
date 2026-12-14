import ShrincsGolfCandidate.Match.Tapered.MachineLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 7 instructions, 7 ordinary cycles. -/
def srSaveCode : List (BitVec 32) := [
  0xfe010113#32, 0x00113c23#32, 0x00813823#32, 0x00913423#32, 0x02010413#32,
  0x00014537#32, 0x00100593#32]

shrincs_block srSaveRun := symRun {noAlias := true} srSaveCode 0x12c0#64 7

theorem srSave_at : CodeAt keygenImage 0x12c0#64 srSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def srInitCode : List (BitVec 32) := [
  0x00014537#32, 0x00200593#32, 0x08b53423#32, 0x000144b7#32, 0x0804b823#32,
  0x00100513#32, 0x00900593#32, 0x00000613#32, 0x00000693#32, 0x00000713#32,
  0x00001097#32, 0xb40080e7#32]

shrincs_block srInitRun := symRun {noAlias := true} srInitCode 0x12e0#64 12

theorem srInit_at : CodeAt keygenImage 0x12e0#64 srInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def srCountCode : List (BitVec 32) := [
  0x0904b503#32, 0x00050e63#32]

shrincs_block srCountRun := symRun {noAlias := true} srCountCode 0x1310#64 2

theorem srCount_at : CodeAt keygenImage 0x1310#64 srCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def srKeyInitCode : List (BitVec 32) := [
  0x000145b7#32, 0x09858593#32]

shrincs_block srKeyInitRun := symRun {noAlias := true} srKeyInitCode 0x1318#64 2

theorem srKeyInit_at : CodeAt keygenImage 0x1318#64 srKeyInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def srKeyLoopCode : List (BitVec 32) := [
  0x0005a023#32, 0xfff50513#32, 0x00458593#32, 0xfe051ae3#32]

shrincs_block srKeyLoopRun := symRun {noAlias := true} srKeyLoopCode 0x1320#64 4

theorem srKeyLoop_at : CodeAt keygenImage 0x1320#64 srKeyLoopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def srMapInitCode : List (BitVec 32) := [
  0x000f0537#32, 0x49850513#32, 0x000b05b7#32, 0x49858593#32, 0x00040637#32,
  0x00c50633#32]

shrincs_block srMapInitRun := symRun {noAlias := true} srMapInitCode 0x1330#64 6

theorem srMapInit_at : CodeAt keygenImage 0x1330#64 srMapInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def srMapLoopCode : List (BitVec 32) := [
  0x0005a023#32, 0x00052023#32, 0x00450513#32, 0x00458593#32, 0xfec518e3#32]

shrincs_block srMapLoopRun := symRun {noAlias := true} srMapLoopCode 0x1348#64 5

theorem srMapLoop_at : CodeAt keygenImage 0x1348#64 srMapLoopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def srFillCode : List (BitVec 32) := [
  0x00100513#32, 0x00100493#32, 0x00001097#32, 0xd68080e7#32]

shrincs_block srFillRun := symRun {noAlias := true} srFillCode 0x135c#64 4

theorem srFill_at : CodeAt keygenImage 0x135c#64 srFillCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def srCheckCode : List (BitVec 32) := [
  0x0005059b#32, 0x00058863#32]

shrincs_block srCheckRun := symRun {noAlias := true} srCheckCode 0x136c#64 2

theorem srCheck_at : CodeAt keygenImage 0x136c#64 srCheckCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def srOfferCode : List (BitVec 32) := [
  0x00001097#32, 0xf6c080e7#32]

shrincs_block srOfferRun := symRun {noAlias := true} srOfferCode 0x1374#64 2

theorem srOffer_at : CodeAt keygenImage 0x1374#64 srOfferCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def srBackCode : List (BitVec 32) := [
  0x0380006f#32]

shrincs_block srBackRun := symRun {noAlias := true} srBackCode 0x137c#64 1

theorem srBack_at : CodeAt keygenImage 0x137c#64 srBackCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def srBatchCode : List (BitVec 32) := [
  0x00130537#32, 0x53853503#32, 0x00150593#32, 0x0015d593#32, 0x0014c637#32,
  0x48b63c23#32, 0x00155513#32, 0x0014c5b7#32, 0x4aa5b023#32, 0x00100513#32,
  0x00001097#32, 0xf60080e7#32]

shrincs_block srBatchRun := symRun {noAlias := true} srBatchCode 0x1380#64 12

theorem srBatch_at : CodeAt keygenImage 0x1380#64 srBatchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def srFlagCode : List (BitVec 32) := [
  0x00a024b3#32]

shrincs_block srFlagRun := symRun {noAlias := true} srFlagCode 0x13b0#64 1

theorem srFlag_at : CodeAt keygenImage 0x13b0#64 srFlagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def srPopCode : List (BitVec 32) := [
  0x00048513#32, 0x01813083#32, 0x01013403#32, 0x00813483#32, 0x02010113#32,
  0x00008067#32]

shrincs_block srPopRun := symRun {noAlias := true} srPopCode 0x13b4#64 6

theorem srPop_at : CodeAt keygenImage 0x13b4#64 srPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def srAwardCode : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32, 0x000105b7#32,
  0x00a5b023#32, 0x00813083#32, 0x00013403#32, 0x01010113#32, 0x00008067#32]

shrincs_block srAwardRun := symRun {noAlias := true} srAwardCode 0x22e0#64 10

theorem srAward_at : CodeAt keygenImage 0x22e0#64 srAwardCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search
open S2769 (VT)

/-- Caller state live across the tree traversal. -/
structure Saved (s : MachineState) : Prop where
  sp : s.getReg .x2 = 16776704
  link : s.getMem 16776728 = 0x10b4
  fp : s.getMem 16776720 = 16776848
  outer : s.getMem 16776840 = 0x1018

def flag (p : Option (VT × VT)) : Word := if p.isSome then 1 else 0
def Best (s : MachineState) (p : Option (VT × VT)) : Prop :=
  ∀ a, p = some a → KeyRoot.Found s (nodes a)

def popped (s : MachineState) := srPopRun.res.toState s
theorem pop {s : MachineState} {p : Option (VT × VT)}
    (hp : s.pc = 0x13b4) (h : Saved s) (hf : s.getReg .x9 = flag p)
    (hb : Best s p) (xs : List Leaf) :
    Steps keygenImage s 6 6 (popped s) ∧ TopExit (popped s) (asTop xs p) := by
  have ho : srPopRun.res.obligs s := by
    simp only [Result.obligs,srPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  refine ⟨symRun_sound srPopRun srPop_at s hp ho,?_,⟨?_,h.outer⟩,?_,?_⟩
  · change srPopRun.res.pc.eval s = _
    simp only [srPopRun.res,E.eval,BinOp.eval,h.sp,
      show (16776704:Word)+24#64 = 16776728 from rfl,h.link]
    decide
  · simp only [popped,Result.toState,SymState.toState_getReg,srPopRun.res,
      RegFile.get,E.eval,BinOp.eval,h.sp]
    decide
  · simp only [popped,Result.toState,SymState.toState_getReg,srPopRun.res,
      RegFile.get,E.eval,BinOp.eval,h.sp]
    exact h.fp
  · cases p with
    | none => exact hf
    | some a =>
      have hv := hb a rfl
      exact ⟨show s.getReg .x9 ≠ 0 by rw [hf];exact (by decide : (1:Word) ≠ 0),
        hv.first,hv.second,hv.left,hv.right⟩

structure Chosen (s : MachineState) (w : Word) (p : VT × VT) : Prop where
  nonzero : firstId w ≠ 0
  first : firstId w < 160000
  second : secondId w < 160000
  left : (KeyRoot.stored s (firstId w)).Holds p.1.val
  right : (KeyRoot.stored s (secondId w)).Holds p.2.val

def awarded (s : MachineState) := srAwardRun.res.toState s

theorem award_mem {s : MachineState} (h : Saved s) (a : Word) :
    (awarded s).getMem a = if a = 65536 then s.getReg .x10 else
      if a = 16776688 then s.getReg .x8 else if a = 16776696 then s.getReg .x1
      else s.getMem a := by
  simp only [awarded,Result.toState,SymState.toState_getMem,srAwardRun.res,
    memEval,Addr.eval,E.eval,BinOp.eval,h.sp]
  rfl

theorem award_data {s : MachineState} (h : Saved s) {i : ℕ} (hi : i < 160000) :
    KeyRoot.stored (awarded s) i = KeyRoot.stored s i := by
  have hn := cell_nat val_room (i:=3*i) (by omega)
  have hm := cell_nat val_room (i:=3*i+1) (by omega)
  rw [show valBase.toNat = 1361064 by rfl] at hn hm
  unfold KeyRoot.stored valPtr
  rw [cell_next,award_mem h,award_mem h]
  have outside (a : Word) (ha : 1361064 ≤ a.toNat ∧ a.toNat < 5201064) :
      a ≠ 65536 ∧ a ≠ 16776688 ∧ a ≠ 16776696 := by
    refine ⟨?_,?_,?_⟩ <;> intro e <;> subst a <;> exact absurd ha (by decide)
  obtain ⟨h1,h2,h3⟩ := outside (cell valBase (3*i)) (by rw [hn];omega)
  obtain ⟨h4,h5,h6⟩ := outside (cell valBase (3*i+1)) (by rw [hm];omega)
  rw [if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6]

theorem award {s : MachineState} {p : VT × VT} (hp : s.pc = 0x22e0)
    (h : Saved s) (hl : s.getReg .x1 = 0x137c) (hc : Chosen s (s.getReg .x10) p) :
    Steps keygenImage s 10 10 (awarded s) ∧ (awarded s).pc = 0x137c ∧
    Saved (awarded s) ∧ Best (awarded s) (some p) := by
  have ho : srAwardRun.res.obligs s := by
    simp only [Result.obligs,srAwardRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  refine ⟨symRun_sound srAwardRun srAward_at s hp ho,?_,⟨h.sp,?_,?_,?_⟩,?_⟩
  · change srAwardRun.res.pc.eval s = _
    simp only [srAwardRun.res,E.eval,BinOp.eval,hl]
    decide
  · rw [award_mem h];exact h.link
  · rw [award_mem h];exact h.fp
  · rw [award_mem h];exact h.outer
  · rintro a ha
    cases ha
    have eq : (awarded s).getMem 65536 = s.getReg .x10 := by rw [award_mem h];rfl
    constructor <;> rw [eq]
    · exact hc.first
    · exact hc.second
    · rw [award_data h hc.first];exact hc.left
    · rw [award_data h hc.second];exact hc.right


theorem low_ne_zero {w : Word} (h : firstId w ≠ 0) :
    (BinOp.w WordOp.add).eval w 0#64 ≠ 0#64 := by
  change (w.truncate 32 + (0 : BitVec 32)).signExtend 64 ≠ 0#64
  rw [add_zero,ne_eq,BitVec.toNat_eq,BitVec.toNat_signExtend,BitVec.toNat_setWidth,
    BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  unfold firstId at h
  omega

def detected (s : MachineState) := srCheckRun.res.toState s
def calling (s : MachineState) := srOfferRun.res.toState (detected s)
def afterAward (s : MachineState) := srBackRun.res.toState (awarded (calling s))

theorem back {s : MachineState} {p : VT × VT} (hp : s.pc = 0x137c)
    (h : Saved s) (hf : s.getReg .x9 = 1) (hb : Best s (some p))
    (xs : List Leaf) :
    Steps keygenImage s 7 7 (popped (srBackRun.res.toState s)) ∧
    TopExit (popped (srBackRun.res.toState s)) (asTop xs (some p)) := by
  have hk := symRun_sound srBackRun srBack_at _ hp (by trivial)
  have hc := hb p rfl
  obtain ⟨hr,out⟩ := pop (s:=srBackRun.res.toState s) (p:=some p) rfl
    ⟨h.sp,h.link,h.fp,h.outer⟩ hf
    (by rintro a hpa;cases hpa;exact ⟨hc.first,hc.second,hc.left,hc.right⟩) xs
  exact ⟨hk.trans hr,out⟩

theorem first_pair {s : MachineState} {p : VT × VT} (hp : s.pc = 0x136c)
    (h : Saved s) (hf : s.getReg .x9 = 1) (hc : Chosen s (s.getReg .x10) p)
    (xs : List Leaf) :
    Steps keygenImage s 21 21 (popped (afterAward s)) ∧
    TopExit (popped (afterAward s)) (asTop xs (some p)) := by
  have ht := symRun_sound srCheckRun srCheck_at s hp (by trivial)
  have hn := low_ne_zero hc.nonzero
  have hd : (detected s).pc = 0x1374 := by
    change srCheckRun.res.pc.eval s = _
    simp only [srCheckRun.res,E.eval,CmpOp.eval,beq_iff_eq,hn,if_false]
    rfl
  have hj := symRun_sound srOfferRun srOffer_at (detected s) hd (by trivial)
  obtain ⟨ha,pa,sa,ba⟩ := award (s:=calling s) (p:=p) rfl
    ⟨h.sp,h.link,h.fp,h.outer⟩ rfl ⟨hc.nonzero,hc.first,hc.second,hc.left,hc.right⟩
  have he : (awarded (calling s)).getReg .x9 = 1 := by
    simp only [awarded,calling,detected,Result.toState,SymState.toState_getReg,
      srAwardRun.res,srOfferRun.res,srCheckRun.res,RegFile.get,E.eval,hf]
  obtain ⟨hr,out⟩ := back pa sa he ba xs
  exact ⟨ht.trans (hj.trans (ha.trans hr)),out⟩

structure BatchEnd (s : MachineState) (p : Option (VT × VT)) : Prop where
  pc : s.pc = 0x13b0
  saved : Saved s
  status : s.getReg .x10 = flag p
  best : Best s p

def flagged (s : MachineState) := srFlagRun.res.toState s

theorem finish_batch {s : MachineState} {p : Option (VT × VT)}
    (h : BatchEnd s p) (xs : List Leaf) :
    Steps keygenImage s 7 7 (popped (flagged s)) ∧
    TopExit (popped (flagged s)) (asTop xs p) := by
  have ht := symRun_sound srFlagRun srFlag_at s h.pc (by trivial)
  have hf : (flagged s).getReg .x9 = flag p := by
    simp only [flagged,Result.toState,SymState.toState_getReg,srFlagRun.res,
      RegFile.get,E.eval,BinOp.eval,h.status]
    cases p
    · decide
    · rfl
  obtain ⟨hr,out⟩ := pop (s:=flagged s) rfl
    ⟨h.saved.sp,h.saved.link,h.saved.fp,h.saved.outer⟩ hf
    (by intro a ha;have hb := h.best a ha;exact ⟨hb.first,hb.second,hb.left,hb.right⟩) xs
  exact ⟨ht.trans hr,out⟩

end Search

namespace Search
open S2769 (Tr VT St Half nextM fillM batchM pairs searchM)

def toBatch (s : MachineState) := srBatchRun.res.toState (detected s)

theorem batch_mem (s : MachineState) (a : Word)
    (l : a ≠ 1361048#64) (r : a ≠ 1361056#64) : (toBatch s).getMem a = s.getMem a := by
  simp only [toBatch,Result.toState,SymState.toState_getMem,srBatchRun.res,
    memEval,Addr.eval,E.eval,BinOp.eval]
  rw [if_neg r,if_neg l]
  rfl

structure BatchStart (s : MachineState) : Prop where
  pc : s.pc = 0x2308
  saved : Saved s
  link : s.getReg .x1 = 0x13b0
  tree : s.getReg .x10 = 1

theorem no_pair {s : MachineState} (hp : s.pc = 0x136c)
    (h : Saved s) (hz : s.getReg .x10 = 0) :
    Steps keygenImage s 14 14 (toBatch s) ∧ BatchStart (toBatch s) := by
  have ht := symRun_sound srCheckRun srCheck_at s hp (by trivial)
  have hd : (detected s).pc = 0x1380 := by
    change srCheckRun.res.pc.eval s = _
    simp only [srCheckRun.res,E.eval,CmpOp.eval,hz]
    decide
  have ho : srBatchRun.res.obligs (detected s) := by
    trivial
  have hu := symRun_sound srBatchRun srBatch_at _ hd ho
  refine ⟨ht.trans hu,rfl,⟨h.sp,?_,?_,?_⟩,rfl,rfl⟩
  · rw [batch_mem _ _ (by decide) (by decide)];exact h.link
  · rw [batch_mem _ _ (by decide) (by decide)];exact h.fp
  · rw [batch_mem _ _ (by decide) (by decide)];exact h.outer

def subTree (i : ℕ) := Contest.shape 3 156 7 1 i
theorem root_shape : treeShape 3 = Tr.join 19 1 (subTree 0) (subTree 1) := by
  rfl

def ctx (xs : List Leaf) := context origin 3 (xs.map Leaf.node)
def lazyTop (xs : List Leaf) :=
  fillM 19 (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1)
    ((subTree 0).cap + (subTree 1).cap)
    ⟨St.init (subTree 0),St.init (subTree 1),[],[],[]⟩
def batchTop (xs : List Leaf) (h : Half) :
    OracleComp HashSpec (Option (VT × VT)) := do
  let l ← batchM (ctx xs) (subTree 0) 8 0 h.l
  let r ← batchM (ctx xs) (subTree 1) 8 1 h.r
  pure (pairs 19 l.2 r.2).head?

def resume (xs : List Leaf) (v : Bool × Half) :
    OracleComp HashSpec (Option (VT × VT)) :=
  match v.2.q with
  | p :: _ => pure (some p)
  | [] => batchTop xs v.2

theorem split_top (xs : List Leaf) :
    findTop xs = (lazyTop xs >>= resume xs) := by
  rw [findTop,root_shape,searchM]
  rfl

structure FillStart (s : MachineState) : Prop where
  pc : s.pc = 0x20cc
  saved : Saved s
  link : s.getReg .x1 = 0x136c
  ok : s.getReg .x9 = 1
  tree : s.getReg .x10 = 1

abbrev Remainder := MachineState → List Leaf → Half → Prop

structure LazyEnd (R : Remainder) (xs : List Leaf) (s : MachineState)
    (v : Bool × Half) : Prop where
  pc : s.pc = 0x136c
  saved : Saved s
  ok : s.getReg .x9 = 1
  result : match v.2.q with
    | p :: _ => Chosen s (s.getReg .x10) p
    | [] => s.getReg .x10 = 0 ∧ R s xs v.2

def BatchSpec (R : Remainder) (d : ℕ) :=
  ∀ (s : MachineState) (xs : List Leaf) (h : Half), R s xs h → h.q = [] →
    BatchStart (toBatch s) → Within keygenImage (toBatch s) (batchTop xs h) d BatchEnd

def Returned (xs : List Leaf) (s : MachineState) (p : Option (VT × VT)) :=
  TopExit s (asTop xs p)

theorem resume_spec {R : Remainder} {d : ℕ} (hb : BatchSpec R d)
    {s : MachineState} {xs : List Leaf} {v : Bool × Half} (h : LazyEnd R xs s v) :
    Within keygenImage s (resume xs v) (21+d) (Returned xs) := by
  have hr := h.result
  unfold resume
  cases he : v.2.q with
  | cons p ps =>
    rw [he] at hr
    obtain ⟨st,out⟩ := first_pair h.pc h.saved h.ok hr xs
    have hp : Within keygenImage (popped (afterAward s)) (pure (some p)) 0 (Returned xs) :=
      Within.ret _ out
    exact (Within.prefix_steps st hp le_rfl le_rfl).weaken (by omega) (fun _ _ h => h)
  | nil =>
    rw [he] at hr
    obtain ⟨st,cs⟩ := no_pair h.pc h.saved hr.1
    have hm := hb s xs v.2 hr.2 he cs
    have ht := hm.suffix_steps (e:=7) (Q:=Returned xs) (by
      intro u p hu
      obtain ⟨sta,out⟩ := finish_batch hu xs
      exact ⟨_,_,_,sta,le_rfl,le_rfl,out⟩)
    exact (Within.prefix_steps st ht le_rfl le_rfl).weaken (by omega) (fun _ _ h => h)


abbrev Prepared := MachineState → List Leaf → Prop

def SetupSpec (P : Prepared) (d : ℕ) :=
  ∀ (s : MachineState) (xs : List Leaf), SearchStart s xs →
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ d ∧ c ≤ d ∧ FillStart u ∧ P u xs

def LazySpec (P : Prepared) (R : Remainder) (d : ℕ) :=
  ∀ (s : MachineState) (xs : List Leaf), FillStart s → P s xs →
    Within keygenImage s (lazyTop xs) d (LazyEnd R xs)

/-- Both outcomes of the root queue test include 21 cycles of overhead.
On a miss these split into 14 cycles before the fallback and 7 on return. -/
theorem search_spec {P : Prepared} {R : Remainder} {a b d : ℕ}
    (hs : SetupSpec P a) (hl : LazySpec P R b) (hb : BatchSpec R d) :
    SearchSpec (a+(b+(21+d))) := by
  intro s xs h
  obtain ⟨u,k,c,st,hk,hc,hu,hp⟩ := hs s xs h
  rw [split_top]
  have hm := (hl u xs hu hp).bind (f:=resume xs) (e:=21+d) (Q:=Returned xs)
    (fun _ _ hv => resume_spec hb hv)
  exact Within.prefix_steps st hm hk hc

end Search

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
