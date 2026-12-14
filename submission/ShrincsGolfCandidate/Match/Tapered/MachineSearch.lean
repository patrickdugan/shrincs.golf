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

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 1 instruction, 1 ordinary cycle. -/
def srLevelCode : List (BitVec 32) := [
  0x08b50023#32]

shrincs_block srLevelRun := symRun {noAlias := true} srLevelCode 0x12dc#64 1

theorem srLevel_at : CodeAt keygenImage 0x12dc#64 srLevelCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search

def booted (s : MachineState) :=
  srInitRun.res.toState (srLevelRun.res.toState (srSaveRun.res.toState s))

structure InitStart (s : MachineState) (xs : List Leaf) : Prop where
  pc : s.pc = 0x1e48
  link : s.getReg .x1 = 0x1310
  saved : Saved s
  base : s.getReg .x9 = 81920
  tree : s.getReg .x10 = 1
  height : s.getReg .x11 = 9
  index : s.getReg .x12 = 0
  depth : s.getReg .x13 = 0
  slots : s.getReg .x14 = 0
  level : s.getByte 82048 = 1
  tid : s.getMem 82056 = 2
  bid : s.getMem 82064 = 0
  tables : TablesOK s
  leaves : LeavesAt s xs

theorem pushed_mem {s : MachineState} {xs : List Leaf} (h : SearchStart s xs) (a : Word) :
    (srSaveRun.res.toState s).getMem a =
      if a = 16776712 then s.getReg .x9 else if a = 16776720 then 16776848 else
      if a = 16776728 then 0x10b4 else s.getMem a := by
  have he : s.getReg .x2 = 16776736 := h.frame.1
  simp only [Result.toState,SymState.toState_getMem,srSaveRun.res,memEval,Addr.eval,
    E.eval,he,h.fp,h.ret]
  rfl

theorem level_mem {u : MachineState} (hb : u.getReg .x10 = 81920)
    (hv : u.getReg .x11 = 1) (a : Word) :
    (srLevelRun.res.toState u).getMem a =
      if a = 82048 then replaceByte (u.getMem 82048) 0 1 else u.getMem a := by
  simp only [Result.toState,SymState.toState_getMem,srLevelRun.res,memEval,Addr.eval,
    E.eval,BinOp.eval,StoreKind.merge,hb,hv]
  rfl

theorem start_mem (u : MachineState) (a : Word) :
    (srInitRun.res.toState u).getMem a =
      if a = 82064 then 0 else if a = 82056 then 2 else u.getMem a := by
  simp only [Result.toState,SymState.toState_getMem,srInitRun.res,memEval,Addr.eval,E.eval]
  rfl

theorem boot_mem {s : MachineState} {xs : List Leaf} (h : SearchStart s xs) (a : Word) :
    (booted s).getMem a =
      if a = 82064 then 0 else if a = 82056 then 2 else
      if a = 82048 then replaceByte (s.getMem 82048) 0 1 else
      if a = 16776712 then s.getReg .x9 else if a = 16776720 then 16776848 else
      if a = 16776728 then 0x10b4 else s.getMem a := by
  rw [booted,start_mem,level_mem rfl rfl,pushed_mem h,pushed_mem h]
  rfl

theorem boot_preserves {s : MachineState} {xs : List Leaf} (h : SearchStart s xs)
    (a : Word) (ha : a.toNat < 82048 ∨ 16776864 ≤ a.toNat) :
    (booted s).getMem a = s.getMem a := by
  rw [boot_mem h]
  repeat' rw [if_neg (by intro e;subst a;exact absurd ha (by decide))]

theorem boot {s : MachineState} {xs : List Leaf} (h : SearchStart s xs) :
    Steps keygenImage s 20 20 (booted s) ∧ InitStart (booted s) xs := by
  have ho : srSaveRun.res.obligs s := by
    simp only [Result.obligs,srSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame.1]
    decide
  have hl : srLevelRun.res.obligs (srSaveRun.res.toState s) := by
    simp only [Result.obligs,srLevelRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      Result.toState,SymState.toState_getReg,srSaveRun.res,RegFile.get]
    decide
  have hs := symRun_sound srSaveRun srSave_at s h.pc ho
  have hv := symRun_sound srLevelRun srLevel_at (srSaveRun.res.toState s) rfl hl
  have hi := symRun_sound srInitRun srInit_at
    (srLevelRun.res.toState (srSaveRun.res.toState s)) rfl (by trivial)
  refine ⟨hs.trans (hv.trans hi),rfl,rfl,⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,
    ⟨h.leaves.len,?_⟩⟩
  · simp only [booted,Result.toState,SymState.toState_getReg,srInitRun.res,srLevelRun.res,
      srSaveRun.res,RegFile.get,E.eval,BinOp.eval,h.frame.1]
    decide
  · rw [boot_mem h];rfl
  · rw [boot_mem h];rfl
  · rw [boot_mem h];exact h.frame.2
  · change extractByte ((booted s).getMem 82048) 0 = _
    rw [boot_mem h]
    exact extractByte_replaceByte_eq (s.getMem 82048) 0 1 (by decide)
  · rw [boot_mem h];rfl
  · rw [boot_mem h];rfl
  · intro a ha
    rw [boot_preserves h a (Or.inr ha)]
    exact h.tables a ha
  · intro i hi
    rw [leafWords,boot_preserves h _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      boot_preserves h _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact h.leaves.data i hi

end Search

/-- 3 instructions, 3 ordinary cycles. -/
def srAdvanceKCode : List (BitVec 32) := [
  0xfff50513#32, 0x00458593#32, 0xfe051ae3#32]

shrincs_block srAdvanceKRun := symRun {noAlias := true} srAdvanceKCode 0x1324#64 3

theorem srAdvanceK_at : CodeAt keygenImage 0x1324#64 srAdvanceKCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def srAdvanceMCode : List (BitVec 32) := [
  0x00450513#32, 0x00458593#32, 0xfec518e3#32]

shrincs_block srAdvanceMRun := symRun {noAlias := true} srAdvanceMCode 0x1350#64 3

theorem srAdvanceM_at : CodeAt keygenImage 0x1350#64 srAdvanceMCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search

/-- A 32-bit array, indexed independently of the surrounding 64-bit words. -/
def ptr32 (b i : ℕ) := BitVec.ofNat 64 (b + 4*i)
def room32 (b n : ℕ) : Prop := b % 8 = 0 ∧ b + 4*n ≤ MEMORY_BYTES

theorem ptr32_nat {b n i : ℕ} (h : room32 b n) (hi : i ≤ n) :
    (ptr32 b i).toNat = b + 4*i := by
  unfold room32 MEMORY_BYTES at h
  rw [ptr32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem ptr32_next (b i : ℕ) : ptr32 b i + 4#64 = ptr32 b (i+1) := by
  rw [ptr32,ptr32,show 4#64 = BitVec.ofNat 64 4 from rfl,bv_ofNat_add,Nat.mul_succ,
    Nat.add_assoc]

theorem ptr32_valid {b n i : ℕ} (h : room32 b n) (hi : i < n) :
    accessValid (ptr32 b i) 4 = true := by
  apply accessValid_of_nat <;> rw [ptr32_nat h hi.le] <;> unfold room32 at h <;> omega

theorem replace32_read (x : Word) (v : BitVec 32) (p q : ℕ) (hp : p < 2) (hq : q < 2) :
    extractWord32 (replaceWord32 x p v) q = if q = p then v else extractWord32 x q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask (j : ℕ) (hj : j < 64) :
      (4294967295#64).getLsbD j = decide (j < 32) := by
    rw [show 4294967295#64 = BitVec.ofNat 64 (2^32-1) by rfl,BitVec.getLsbD_ofNat]
    simp only [hj,decide_true,Bool.true_and,Nat.testBit_two_pow_sub_one]
  have h1 : 32+i < 64 := by omega
  have h3 : i < 64 := by omega
  interval_cases p <;> interval_cases q <;>
    simp only [ite_true, ite_false, show (1:ℕ) ≠ 0 by decide, show (0:ℕ) ≠ 1 by decide, extractWord32,replaceWord32,
      BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
      Nat.zero_mul,Nat.one_mul,Nat.zero_add,
      Nat.sub_zero, Nat.add_sub_cancel_left, mask i h3, mask (32+i) h1] <;>
    simp [hi,h1,h3,show ¬32+i < 32 by omega]

theorem store32_same (s : MachineState) (a : Word) (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a = v := by
  have h := byteOffset_lt_8 a
  rw [MachineState.getWord32,MachineState.setWord32,MachineState.getMem_setMem_eq,
    replace32_read _ _ _ _ (by omega) (by omega),if_pos rfl]

theorem store32_other (s : MachineState) (a z : Word) (v : BitVec 32)
    (ha : a.toNat % 4 = 0) (hz : z.toNat % 4 = 0) (hne : z ≠ a) :
    (s.setWord32 a v).getWord32 z = s.getWord32 z := by
  unfold MachineState.getWord32 MachineState.setWord32
  by_cases he : alignToDword z = alignToDword a
  · have h1 := byteOffset_lt_8 a
    have h2 := byteOffset_lt_8 z
    have h3 : byteOffset z / 4 ≠ byteOffset a / 4 := by
      rw [BitVec.toNat_eq,alignToDword_toNat,alignToDword_toNat] at he
      rw [ne_eq,BitVec.toNat_eq] at hne
      rw [byteOffset_eq,byteOffset_eq]
      omega
    rw [he,MachineState.getMem_setMem_eq,replace32_read _ _ _ _ (by omega) (by omega),
      if_neg h3]
  · rw [MachineState.getMem_setMem_ne he]

theorem sw_zero {img : Image} {s : MachineState} {r : Reg} {a : Word}
    (hf : fetch img s = some (.base (.SW r .x0 0)))
    (hr : s.getReg r = a) (hv : accessValid a 4 = true) :
    Steps img s 1 1 ((s.setWord32 a 0).setPC (s.pc + 4#64)) := by
  have hz : s.getReg .x0 = 0 := rfl
  have hs : ordinaryStep s (.base (.SW r .x0 0)) =
      some ((s.setWord32 a 0).setPC (s.pc + 4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hr,hz,
      show signExtend12 0 = (0 : Word) by rfl,add_zero,hv]
    rfl
  exact Steps.step hf hs (Steps.refl _)


def Erased (s : MachineState) (b n : ℕ) :=
  ∀ j, j < n → s.getWord32 (ptr32 b j) = 0

def Stable (s u : MachineState) (lo hi : ℕ) :=
  ∀ a : Word, a.toNat < lo ∨ hi ≤ a.toNat → u.getMem a = s.getMem a

theorem Erased.next {s : MachineState} {b i n : ℕ} (h : Erased s b i)
    (hr : room32 b n) (hi : i < n) :
    Erased (s.setWord32 (ptr32 b i) 0) b (i+1) := by
  intro j hj
  by_cases he : j = i
  · subst j;exact store32_same _ _ _
  have h1 := ptr32_nat hr hi.le
  have h2 := ptr32_nat hr (i:=j) (by omega)
  have ha := hr.1
  rw [store32_other _ _ _ _ (by rw [h1];omega) (by rw [h2];omega)
    (by intro eq;rw [eq,h1] at h2;omega)]
  exact h _ (by omega)

theorem Stable.store {s : MachineState} {b n i : ℕ} (hr : room32 b n) (hi : i < n) :
    Stable s (s.setWord32 (ptr32 b i) 0) b (b+4*n) := by
  intro a ha
  unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  have hb := hr.1
  intro he
  rw [he,alignToDword_toNat,ptr32_nat hr hi.le] at ha
  omega

theorem Erased.retained {s u : MachineState} {b n i lo hi : ℕ}
    (h : Erased s b i) (hr : room32 b n) (hi' : i ≤ n) (hu : Stable s u lo hi)
    (hd : b + 4*n ≤ lo ∨ hi ≤ b) : Erased u b i := by
  intro j hj
  have hb := hr.1
  have hn := ptr32_nat hr (i:=j) (by omega)
  rw [MachineState.getWord32,hu _ (by rw [alignToDword_toNat,hn];omega)]
  exact h j hj

theorem Stable.trans {s t u : MachineState} {lo hi : ℕ} (h : Stable s t lo hi)
    (g : Stable t u lo hi) : Stable s u lo hi :=
  fun a ha => (g a ha).trans (h a ha)

theorem room_keys : room32 82072 8110 := by unfold room32;decide
theorem room_seen : room32 722072 65536 := by unfold room32;decide
theorem room_map : room32 984216 65536 := by unfold room32;decide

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

structure Allocated (s : MachineState) : Prop where
  pc : s.pc = 0x1310
  saved : Saved s
  base : s.getReg .x9 = 81920
  bid : s.getMem 82064 = 8110

def keyPC (i : ℕ) : Word := if i = 8110 then 0x1330 else 0x1320
structure KeyAt (s u : MachineState) (i : ℕ) : Prop where
  pc : u.pc = keyPC i
  sp : u.getReg .x2 = s.getReg .x2
  todo : u.getReg .x10 = BitVec.ofNat 64 (8110-i)
  dst : u.getReg .x11 = ptr32 82072 i
  zero : Erased u 82072 i
  rest : Stable s u 82072 114512

def counted (s : MachineState) := srCountRun.res.toState s
def beforeKeys (s : MachineState) := srKeyInitRun.res.toState (counted s)

theorem start_keys {s : MachineState} (h : Allocated s) :
    Steps keygenImage s 4 4 (beforeKeys s) ∧ KeyAt s (beforeKeys s) 0 := by
  have ho : srCountRun.res.obligs s := by
    simp only [Result.obligs,srCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.base]
    decide
  have step := symRun_sound srCountRun srCount_at s h.pc ho
  have read : (counted s).getReg .x10 = 8110 := by
    simp only [counted,Result.toState,SymState.toState_getReg,srCountRun.res,RegFile.get,
      E.eval,BinOp.eval,h.base]
    exact h.bid
  have pc : (counted s).pc = 0x1318 := by
    change srCountRun.res.pc.eval s = _
    simp only [srCountRun.res,E.eval,BinOp.eval,CmpOp.eval,h.base,
      show (81920:Word)+144#64 = 82064 by rfl,h.bid]
    decide
  have next := symRun_sound srKeyInitRun srKeyInit_at _ pc (by trivial)
  exact ⟨step.trans next,rfl,rfl,read,rfl,by intro j hj;omega,fun _ _ => rfl⟩

theorem key_step {s u : MachineState} {i : ℕ} (h : KeyAt s u i) (hi : i < 8110) :
    ∃ v, Steps keygenImage u 4 4 v ∧ KeyAt s v (i+1) := by
  have hp := h.pc.trans (if_neg hi.ne)
  have hf : fetch keygenImage u = some (.base (.SW .x11 .x0 0)) :=
    CodeAt.fetch_at srKeyLoop_at 0 0x0005a023#32 rfl u hp
  let z := (u.setWord32 (ptr32 82072 i) 0).setPC 0x1324
  have hw : Steps keygenImage u 1 1 z := by
    have hh := sw_zero hf h.dst (ptr32_valid room_keys hi)
    rw [hp] at hh
    exact hh
  have hh := symRun_sound srAdvanceKRun srAdvanceK_at z rfl (by trivial)
  have ht : z.getReg .x10 + 18446744073709551615#64 = BitVec.ofNat 64 (8110-(i+1)) := by
    rw [show z.getReg .x10 = BitVec.ofNat 64 (8110-i) from h.todo,BitVec.toNat_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  have he : BitVec.ofNat 64 (8110-(i+1)) = 0#64 ↔ i+1 = 8110 := by
    rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  refine ⟨_,hw.trans hh,?_,h.sp,ht,?_,?_,?_⟩
  · simp only [Result.toState,SymState.toState_pc,srAdvanceKRun.res,E.eval,BinOp.eval,
      CmpOp.eval,bne_iff_ne,ht,ne_eq,he,keyPC]
    by_cases e : i+1 = 8110
    · rw [if_neg (not_not.mpr e),if_pos e];rfl
    · rw [if_pos e,if_neg e];rfl
  · change u.getReg .x11 + 4#64 = _
    rw [h.dst,ptr32_next]
  · intro j hj
    exact h.zero.next room_keys hi j hj
  · intro a ha
    exact (Stable.store (s:=u) room_keys hi a ha).trans (h.rest a ha)

theorem keys {s : MachineState} (h : Allocated s) (i : ℕ) (hi : i ≤ 8110) :
    ∃ u, Steps keygenImage s (4+4*i) (4+4*i) u ∧ KeyAt s u i := by
  induction i with
  | zero => exact ⟨_,start_keys h⟩
  | succ i ih =>
    obtain ⟨u,st,hu⟩ := ih (by omega)
    obtain ⟨v,next,hv⟩ := key_step hu hi
    exact ⟨_,(st.trans next).of_eq (by omega) (by omega),hv⟩


def mapPC (i : ℕ) : Word := if i = 65536 then 0x135c else 0x1348
structure MapsAt (s u : MachineState) (i : ℕ) : Prop where
  pc : u.pc = mapPC i
  sp : u.getReg .x2 = s.getReg .x2
  dstM : u.getReg .x10 = ptr32 984216 i
  dstS : u.getReg .x11 = ptr32 722072 i
  stop : u.getReg .x12 = ptr32 984216 65536
  seen : Erased u 722072 i
  map : Erased u 984216 i
  keys : Erased u 82072 8110
  rest : Stable s u 82072 1246360

theorem start_maps {s u : MachineState} (h : KeyAt s u 8110) :
    Steps keygenImage u 6 6 (srMapInitRun.res.toState u) ∧
    MapsAt s (srMapInitRun.res.toState u) 0 := by
  refine ⟨symRun_sound srMapInitRun srMapInit_at u h.pc (by trivial),
    rfl,h.sp,rfl,rfl,rfl,by intro j hj;omega,by intro j hj;omega,?_,?_⟩
  · intro j hj;exact h.zero j hj
  · intro a ha;exact h.rest a (by omega)

def writeMaps (u : MachineState) (i : ℕ) :=
  ((u.setWord32 (ptr32 722072 i) 0).setWord32 (ptr32 984216 i) 0).setPC 0x1350

theorem clear_heads {s u : MachineState} {i : ℕ} (h : MapsAt s u i) (hi : i < 65536) :
    Steps keygenImage u 2 2 (writeMaps u i) ∧
    Erased (writeMaps u i) 722072 (i+1) ∧ Erased (writeMaps u i) 984216 (i+1) ∧
    Erased (writeMaps u i) 82072 8110 ∧ Stable s (writeMaps u i) 82072 1246360 := by
  have hp := h.pc.trans (if_neg hi.ne)
  have hf : fetch keygenImage u = some (.base (.SW .x11 .x0 0)) :=
    CodeAt.fetch_at srMapLoop_at 0 0x0005a023#32 rfl u hp
  let z := (u.setWord32 (ptr32 722072 i) 0).setPC 0x134c
  have hw : Steps keygenImage u 1 1 z := by
    have hh := sw_zero hf h.dstS (ptr32_valid room_seen hi)
    rw [hp] at hh
    exact hh
  have hf2 : fetch keygenImage z = some (.base (.SW .x10 .x0 0)) :=
    CodeAt.fetch_at srMapLoop_at 1 0x00052023#32 rfl z rfl
  have hw2 := sw_zero hf2 (a:=ptr32 984216 i) h.dstM (ptr32_valid room_map hi)
  have hs : Stable u z 722072 984216 := Stable.store room_seen hi
  have hm : Stable z (writeMaps u i) 984216 1246360 := Stable.store room_map hi
  have a : Erased z 722072 (i+1) := fun j hj => h.seen.next room_seen hi j hj
  have b := h.map.retained room_map hi.le hs (by decide)
  have c : Stable u (writeMaps u i) 722072 1246360 :=
    fun p hp => (hm p (by omega)).trans (hs p (by omega))
  refine ⟨hw.trans hw2,a.retained room_seen hi hm (by decide),?_,
    h.keys.retained room_keys le_rfl c (by decide),?_⟩
  · intro j hj;exact b.next room_map hi j hj
  · exact fun p hp => (c p (by omega)).trans (h.rest p hp)

theorem map_step {s u : MachineState} {i : ℕ} (h : MapsAt s u i) (hi : i < 65536) :
    ∃ v, Steps keygenImage u 5 5 v ∧ MapsAt s v (i+1) := by
  obtain ⟨hw,hs,hm,hk,hr⟩ := clear_heads h hi
  have hh := symRun_sound srAdvanceMRun srAdvanceM_at (writeMaps u i) rfl (by trivial)
  have ha : (writeMaps u i).getReg .x10 + 4#64 = ptr32 984216 (i+1) :=
    congrArg (· + 4#64) h.dstM |>.trans (ptr32_next _ _)
  have hb : (writeMaps u i).getReg .x11 + 4#64 = ptr32 722072 (i+1) :=
    congrArg (· + 4#64) h.dstS |>.trans (ptr32_next _ _)
  have he : ptr32 984216 (i+1) = (writeMaps u i).getReg .x12 ↔ i+1 = 65536 := by
    rw [show (writeMaps u i).getReg .x12 = ptr32 984216 65536 from h.stop,
      BitVec.toNat_eq,ptr32_nat room_map hi,ptr32_nat room_map le_rfl]
    omega
  refine ⟨_,hw.trans hh,?_,h.sp,ha,hb,h.stop,fun j hj => hs j hj,fun j hj => hm j hj,
    fun j hj => hk j hj,fun a ha => hr a ha⟩
  simp only [Result.toState,SymState.toState_pc,srAdvanceMRun.res,E.eval,BinOp.eval,
    CmpOp.eval,bne_iff_ne,ha,ne_eq,he,mapPC]
  by_cases e : i+1 = 65536
  · rw [if_neg (not_not.mpr e),if_pos e];rfl
  · rw [if_pos e,if_neg e];rfl

theorem maps {s : MachineState} (h : Allocated s) (i : ℕ) (hi : i ≤ 65536) :
    ∃ u, Steps keygenImage s (32450+5*i) (32450+5*i) u ∧ MapsAt s u i := by
  induction i with
  | zero =>
    obtain ⟨v,hv,kv⟩ := keys h 8110 le_rfl
    obtain ⟨st,hu⟩ := start_maps kv
    exact ⟨_,hv.trans st,hu⟩
  | succ i ih =>
    obtain ⟨u,st,hu⟩ := ih (by omega)
    obtain ⟨v,next,hv⟩ := map_step hu hi
    exact ⟨_,(st.trans next).of_eq (by omega) (by omega),hv⟩


/-- Three initially empty tables used by the lazy and fallback phases. -/
structure EmptyTables (u : MachineState) : Prop where
  keys : Erased u 82072 8110
  seen : Erased u 722072 65536
  map : Erased u 984216 65536

theorem clear {s : MachineState} (h : Allocated s) :
    ∃ v, Steps keygenImage s 360134 360134 v ∧ FillStart v ∧
      EmptyTables v ∧ Stable s v 82072 1246360 := by
  obtain ⟨u,st,hu⟩ := maps h 65536 le_rfl
  have hv := symRun_sound srFillRun srFill_at u hu.pc (by trivial)
  refine ⟨_,st.trans hv,⟨rfl,⟨hu.sp.trans h.saved.sp,?_,?_,?_⟩,rfl,rfl,rfl⟩,
    ⟨fun j hj => hu.keys j hj,fun j hj => hu.seen j hj,fun j hj => hu.map j hj⟩,
    fun a ha => hu.rest a ha⟩
  · exact (hu.rest 16776728 (by decide)).trans h.saved.link
  · exact (hu.rest 16776720 (by decide)).trans h.saved.fp
  · exact (hu.rest 16776840 (by decide)).trans h.saved.outer

def InitSpec (P : Prepared) (d : ℕ) :=
  ∀ (s : MachineState) (xs : List Leaf), InitStart s xs →
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ d ∧ c ≤ d ∧ Allocated u ∧
      ∀ v, Stable u v 82072 1246360 → EmptyTables v → P v xs

theorem setup_spec {P : Prepared} {d : ℕ} (h : InitSpec P d) :
    SetupSpec P (360154+d) := by
  intro s xs hs
  obtain ⟨st,ht⟩ := boot hs
  obtain ⟨u,k,c,su,hk,hc,hu,cont⟩ := h _ xs ht
  obtain ⟨v,sv,cv,ev,rv⟩ := clear hu
  exact ⟨_,_,_,st.trans (su.trans sv),by omega,by omega,cv,cont v rv ev⟩

theorem keygen_of_tree {P : Prepared} {R : Remainder} {a b d : ℕ}
    (hi : InitSpec P a) (hl : LazySpec P R b) (hb : BatchSpec R d)
    (limit : 115455823 + a + b + d < CYCLE_LIMIT) (sk : SecretKey) :
    Body .keygen sk := by
  apply keygen_of_search (search_spec (setup_spec hi) hl hb) _ sk
  omega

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
namespace Init
open S2769 (Tr)

/-- Tree number in the heap, height above leaves, horizontal index, depth,
incoming bucket count and both allocation cursors on entry. -/
structure Args where
  t : ℕ
  k : ℕ
  i : ℕ
  d : ℕ
  slots : ℕ
  tid : ℕ
  bid : ℕ

def root : Args := ⟨1,9,0,0,0,2,0⟩
def fan (b : ℕ) := 2 ^ min b 10
def rows : Tr → ℕ
  | .tip _ => 1
  | .join _ _ l r => 1 + rows l + rows r

/-- Each non-root record reserves disjoint space for two lists of its capacity. -/
def values : Tr → ℕ
  | .tip n => 2*n
  | .join _ n l r => values l + values r + 2*n

def buckets : Tr → ℕ
  | .tip _ => 0
  | .join b _ l r => fan b + buckets l + fan b + buckets r

def before (tr : Tr) (a : Args) := a.tid + (values tr - 2*tr.cap)
def base (tr : Tr) (a : Args) := if a.t = 1 then 0 else before tr a
def nextId (tr : Tr) (a : Args) := if a.t = 1 then before tr a else a.tid + values tr
def nextBucket (tr : Tr) (a : Args) := a.bid + a.slots + buckets tr
def left (a : Args) (b : ℕ) : Args :=
  ⟨2*a.t,a.k-1,2*a.i,a.d+1,fan b,a.tid,a.bid+a.slots⟩
def right (a : Args) (b : ℕ) (l : Tr) : Args :=
  ⟨2*a.t+1,a.k-1,2*a.i+1,a.d+1,fan b,a.tid+values l,a.bid+a.slots+fan b+buckets l⟩

def tip (a : Args) : Bool := decide (a.k = 1 ∨ a.k = 2 ∧ 156 ≤ 2*a.i)
def bits (a : Args) : ℕ :=
  if a.k = 2 ∨ a.k = 3 ∧ 156 ≤ 4*a.i then 0 else (mb.getD 3 []).getD a.d 0
def cap (a : Args) : ℕ :=
  if a.d = 0 then 1 else (ls.getD 3 []).getD (a.d-1) 1

def Args.ok (a : Args) : Bool :=
  decide (1 ≤ a.t ∧ a.t < 1024 ∧ 1 ≤ a.k ∧ a.k + a.d = 9 ∧ a.i < 256 ∧
    a.slots ≤ 1024 ∧ 2 ≤ a.tid ∧ a.tid ≤ 103838 ∧ a.bid+a.slots ≤ 8110)

/-- Check the compiler's two height tests and both table indices at each node. -/
def layout : Tr → Args → Bool
  | .tip n, a => a.ok && tip a && n == 12 && a.t != 1
  | .join b n l r, a => a.ok && !tip a && b == bits a && n == cap a &&
    layout l (left a b) && layout r (right a b l)

theorem top_sizes :
    rows (treeShape 3) = 411 ∧ nextId (treeShape 3) root = 103838 ∧
    nextBucket (treeShape 3) root = 8110 := by decide +kernel

theorem top_layout : layout (treeShape 3) root = true := by decide +kernel


theorem ok_iff {a : Args} : a.ok = true ↔
    1 ≤ a.t ∧ a.t < 1024 ∧ 1 ≤ a.k ∧ a.k+a.d = 9 ∧ a.i < 256 ∧
    a.slots ≤ 1024 ∧ 2 ≤ a.tid ∧ a.tid ≤ 103838 ∧ a.bid+a.slots ≤ 8110 :=
  decide_eq_true_iff

theorem layout_tip {a : Args} {n : ℕ} :
    layout (.tip n) a = true ↔ a.ok = true ∧ tip a = true ∧ n = 12 ∧ a.t ≠ 1 := by
  simp [layout,and_assoc]

theorem layout_join {a : Args} {b n : ℕ} {l r : Tr} :
    layout (.join b n l r) a = true ↔ a.ok = true ∧ tip a = false ∧
      b = bits a ∧ n = cap a ∧ layout l (left a b) = true ∧
      layout r (right a b l) = true := by
  simp [layout,and_assoc]

def word (n : ℕ) := BitVec.ofNat 64 n

theorem key_deep {s : MachineState} (h : TablesOK s) :
    s.getMem 16776888 = 312 := by
  rw [h _ (by decide)]
  decide +kernel

theorem key_nonce {s : MachineState} (h : TablesOK s) :
    s.getMem 16776920 = 12 := by
  rw [h _ (by decide)]
  decide +kernel

theorem key_bits {s : MachineState} (h : TablesOK s) :
    s.getMem 16776952 = 0x4040406070813 := by
  rw [h _ (by decide)]
  decide +kernel

theorem key_cap {s : MachineState} (h : TablesOK s) (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 7) :
    s.getMem (word (16777144+8*d)) = word ((ls.getD 3 []).getD (d-1) 1) := by
  rw [h _ (by interval_cases d <;> decide)]
  interval_cases d <;> decide +kernel

def rowAddr (t j : ℕ) := cell 1246360 (14*t+j)
theorem row_room : room 1246360 (14*1024) := by unfold room;decide

theorem row_nat {t j : ℕ} (ht : t < 1024) (hj : j < 14) :
    (rowAddr t j).toNat = 1246360 + 112*t + 8*j := by
  rw [rowAddr,cell_nat row_room (by omega),show (1246360:Word).toNat = 1246360 by rfl]
  omega

theorem row_valid {t j : ℕ} (ht : t < 1024) (hj : j < 14) :
    accessValid (rowAddr t j) 8 = true :=
  cell_valid row_room (by omega)

theorem row_offset (t j : ℕ) :
    rowAddr t 0 + word (8*j) = rowAddr t j := by
  rw [rowAddr,rowAddr,cell,cell,word,add_assoc,bv_ofNat_add,Nat.add_zero,Nat.mul_add]

theorem row_distinct {t j v k : ℕ} (ht : t < 1024) (hv : v < 1024)
    (hj : j < 14) (hk : k < 14) (hne : t ≠ v ∨ j ≠ k) :
    rowAddr t j ≠ rowAddr v k := by
  intro he
  have e := congrArg BitVec.toNat he
  rw [row_nat ht hj,row_nat hv hk] at e
  omega

def mask (tr : Tr) := match tr with
  | .tip _ => 0
  | .join b _ _ _ => 2^b-1

def header (tr : Tr) (a : Args) : ℕ → ℕ
  | 0 => tr.cap
  | 1 => mask tr
  | 2 => a.k
  | 3 => a.i
  | 4 => if tip a then 1 else 0
  | 5 => base tr a
  | 12 => a.bid
  | 13 => a.slots
  | _ => 0

def Row (s : MachineState) (tr : Tr) (a : Args) :=
  ∀ j, j < 14 → s.getMem (rowAddr a.t j) = word (header tr a j)

def Forest (s : MachineState) : Tr → Args → Prop
  | .tip n, a => Row s (.tip n) a
  | .join b n l r, a => Row s (.join b n l r) a ∧ Forest s l (left a b) ∧
    Forest s r (right a b l)

end Init
end Search

namespace Search
namespace Init
open S2769 (Tr)

/-- Descendants in the binary heap, including the node itself. -/
def Below (t x : ℕ) := ∃ n : ℕ, t*2^n ≤ x ∧ x < (t+1)*2^n

theorem Below.self (t : ℕ) : Below t t := ⟨0,by simp⟩

theorem Below.le {t x : ℕ} (h : Below t x) : t ≤ x := by
  obtain ⟨n,h,_⟩ := h
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans h

theorem Below.parent {t c x : ℕ} (h : Below c x) (hc : c = 2*t ∨ c = 2*t+1) :
    Below t x := by
  obtain ⟨n,hn,hu⟩ := h
  refine ⟨n+1,?_,?_⟩
  · rw [pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega)).trans hn
  · rw [pow_succ',← Nat.mul_assoc]
    exact hu.trans_le (Nat.mul_le_mul_right _ (by omega))

theorem Below.disjoint {t x : ℕ} (ht : 1 ≤ t) (hl : Below (2*t) x) :
    ¬ Below (2*t+1) x := by
  obtain ⟨m,lo,hi⟩ := hl
  rintro ⟨n,lo',hi'⟩
  by_cases h : m ≤ n
  · exact hi.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)).trans lo')
  · have he : (2*t+1+1)*2^n ≤ 2*t*2^m := by
      calc
        _ ≤ 2*t*2*2^n := Nat.mul_le_mul_right _ (by omega)
        _ = 2*t*2^(n+1) := by rw [pow_succ',Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact hi'.not_ge (he.trans lo)

def RowsSame (s u : MachineState) (t : ℕ) :=
  ∀ j, j < 14 → u.getMem (rowAddr t j) = s.getMem (rowAddr t j)

def RowsExcept (s u : MachineState) (t : ℕ) :=
  ∀ v, v < 1024 → ¬ Below t v → RowsSame s u v

theorem Forest.move {s u : MachineState} {tr : Tr} {a : Args}
    (h : Forest s tr a) (ok : layout tr a = true)
    (hu : ∀ v, v < 1024 → Below a.t v → RowsSame s u v) : Forest u tr a := by
  induction tr generalizing a with
  | tip n =>
    have ha := (ok_iff.mp (layout_tip.mp ok).1).2.1
    rw [Forest] at h ⊢
    exact fun j hj => (hu _ ha (Below.self _) _ hj).trans (h j hj)
  | join b n l r il ir =>
    obtain ⟨ha,_,_,_,hl,hr⟩ := layout_join.mp ok
    rw [Forest] at h ⊢
    exact ⟨fun j hj => (hu _ (ok_iff.mp ha).2.1 (Below.self _) _ hj).trans (h.1 j hj),
      il h.2.1 hl (fun v hv hb => hu v hv (hb.parent (Or.inl rfl))),
      ir h.2.2 hr (fun v hv hb => hu v hv (hb.parent (Or.inr rfl)))⟩

theorem Forest.sibling {s u : MachineState} {tr : Tr} {a : Args} {b : ℕ}
    (ha : a.ok = true) (h : Forest s tr (left a b)) (ok : layout tr (left a b) = true)
    (hu : RowsExcept s u (2*a.t+1)) : Forest u tr (left a b) :=
  h.move ok fun v hv hb => hu v hv (Below.disjoint (ok_iff.mp ha).1 hb)

/-- The clearing pass touches none of the 112-byte records. -/
theorem Forest.clear {s u : MachineState} (h : Forest s (treeShape 3) root)
    (hc : Stable s u 82072 1246360) : Forest u (treeShape 3) root := by
  apply h.move top_layout
  intro v hv _ j hj
  exact hc _ (Or.inr (by rw [row_nat hv hj];omega))

def stackAt (d : ℕ) := 16776704 - 80*d
def spAt (d : ℕ) := word (stackAt d)
def Keeps (s u : MachineState) (d : ℕ) :=
  ∀ a : Word, a.toNat < 82056 ∨ stackAt d ≤ a.toNat → u.getMem a = s.getMem a

theorem Keeps.trans {s u v : MachineState} {d : ℕ} (h : Keeps s u d)
    (g : Keeps u v d) : Keeps s v d := fun p hp => (g p hp).trans (h _ hp)

theorem Keeps.outer {s u : MachineState} {d : ℕ} (h : Keeps s u (d+1)) :
    Keeps s u d := by
  intro p hp
  apply h
  unfold stackAt at *
  omega

structure Input (s : MachineState) (a : Args) : Prop where
  pc : s.pc = 0x1e48
  sp : s.getReg .x2 = spAt a.d
  link : s.getReg .x1 = 0x1310 ∨ s.getReg .x1 = 0x20a4 ∨ s.getReg .x1 = 0x20c0
  tree : s.getReg .x10 = word a.t
  height : s.getReg .x11 = word a.k
  index : s.getReg .x12 = word a.i
  depth : s.getReg .x13 = word a.d
  slots : s.getReg .x14 = word a.slots
  level : s.getByte 82048 = 1
  tid : s.getMem 82056 = word a.tid
  bid : s.getMem 82064 = word a.bid
  tables : TablesOK s

def Preserved (s u : MachineState) :=
  ∀ r : Reg, r ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23] → u.getReg r = s.getReg r

structure Output (s u : MachineState) (tr : Tr) (a : Args) : Prop where
  pc : u.pc = s.getReg .x1
  sp : u.getReg .x2 = spAt a.d
  regs : Preserved s u
  tid : u.getMem 82056 = word (nextId tr a)
  bid : u.getMem 82064 = word (nextBucket tr a)
  forest : Forest u tr a
  rest : RowsExcept s u a.t
  keep : Keeps s u a.d

def Run (tr : Tr) (a : Args) :=
  ∀ s, Input s a → ∃ u k, Steps keygenImage s k k u ∧ k ≤ 160 * rows tr ∧ Output s u tr a


structure Ready (s : MachineState) (xs : List Leaf) : Prop where
  tables : TablesOK s
  level : s.getByte 82048 = 1
  leaves : LeavesAt s xs
  forest : Forest s (treeShape 3) root
  empty : EmptyTables s
  tid : s.getMem 82056 = 103838
  bid : s.getMem 82064 = 8110

theorem input_root {s : MachineState} {xs : List Leaf} (h : InitStart s xs) :
    Input s root :=
  ⟨h.pc,h.saved.sp,Or.inl h.link,h.tree,h.height,h.index,h.depth,h.slots,h.level,
    h.tid,h.bid,h.tables⟩

theorem Keeps.level {s u : MachineState} {d : ℕ} (h : Keeps s u d) :
    u.getByte 82048 = s.getByte 82048 := by
  unfold MachineState.getByte
  rw [h _ (Or.inl (by decide))]

theorem Keeps.tables {s u : MachineState} {d : ℕ} (h : Keeps s u d) (ht : TablesOK s) :
    TablesOK u := by
  intro p hp
  rw [h p (Or.inr (by unfold stackAt;omega))]
  exact ht p hp

theorem ready_of_output {s u v : MachineState} {xs : List Leaf} (h : InitStart s xs)
    (hu : Output s u (treeShape 3) root) (hv : Stable u v 82072 1246360)
    (he : EmptyTables v) : Ready v xs := by
  have hk : Keeps s v 0 := hu.keep.trans (by
    intro p hp
    apply hv
    rw [show stackAt root.d = 16776704 by rfl] at hp
    omega)
  refine ⟨hk.tables h.tables,hk.level.trans h.level,⟨h.leaves.len,?_⟩,hu.forest.clear hv,
    he,?_,?_⟩
  · intro i hi
    rw [leafWords,hk _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      hk _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact h.leaves.data i hi
  · rw [hv _ (by decide),hu.tid,top_sizes.2.1];rfl
  · rw [hv _ (by decide),hu.bid,top_sizes.2.2];rfl

theorem spec_of_run (hr : Run (treeShape 3) root) : InitSpec Ready 65760 := by
  intro s xs hs
  obtain ⟨u,k,st,hk,h⟩ := hr s (input_root hs)
  rw [top_sizes.1] at hk
  refine ⟨u,k,k,st,hk,hk,⟨h.pc.trans hs.link,⟨h.sp,?_,?_,?_⟩,
    (h.regs _ (by decide)).trans hs.base,?_⟩,fun _ hv he => ready_of_output hs h hv he⟩
  · exact (h.keep _ (Or.inr (by decide))).trans hs.saved.link
  · exact (h.keep _ (Or.inr (by decide))).trans hs.saved.fp
  · exact (h.keep _ (Or.inr (by decide))).trans hs.saved.outer
  · rw [h.bid,top_sizes.2.2];rfl

end Init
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

/-- 11 instructions, 11 ordinary cycles. -/
def iPushCode : List (BitVec 32) := [
  0xfb010113#32, 0x04113423#32, 0x04813023#32, 0x02913c23#32, 0x03213823#32,
  0x03313423#32, 0x03413023#32, 0x01513c23#32, 0x01613823#32, 0x01713423#32,
  0x05010413#32]

shrincs_block iPushRun := symRun {noAlias := true} iPushCode 0x1e48#64 11

theorem iPush_at : CodeAt keygenImage 0x1e48#64 iPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def iPopCode : List (BitVec 32) := [
  0x04813083#32, 0x04013403#32, 0x03813483#32, 0x03013903#32, 0x02813983#32,
  0x02013a03#32, 0x01813a83#32, 0x01013b03#32, 0x00813b83#32, 0x05010113#32,
  0x00008067#32]

shrincs_block iPopRun := symRun {noAlias := true} iPopCode 0x1f6c#64 11

theorem iPop_at : CodeAt keygenImage 0x1f6c#64 iPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search
namespace Init
open S2769 (Tr)

def pushed (s : MachineState) := iPushRun.res.toState s
def restored (s : MachineState) := iPopRun.res.toState s
def saveAddr (d j : ℕ) := spAt d + word (8*j)
def saveReg : ℕ → Reg
  | 1 => .x23 | 2 => .x22 | 3 => .x21 | 4 => .x20 | 5 => .x19
  | 6 => .x18 | 7 => .x9 | 8 => .x8 | _ => .x1

theorem stack_nat {d j : ℕ} (hd : d ≤ 8) (hj : j ≤ 10) :
    (saveAddr (d+1) j).toNat = stackAt (d+1) + 8*j := by
  unfold saveAddr spAt word stackAt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem stack_valid {d j : ℕ} (hd : d ≤ 8) (hj : j ≤ 9) :
    accessValid (saveAddr (d+1) j) 8 = true := by
  apply accessValid_of_nat <;> rw [stack_nat hd (by omega)] <;>
    unfold stackAt <;> try unfold MEMORY_BYTES
  all_goals omega

theorem stack_delta {d : ℕ} (hd : d ≤ 8) (j : ℕ) (hj : j ≤ 9) :
    spAt d + word (2^64-80+8*j) = saveAddr (d+1) j := by
  rw [BitVec.toNat_eq,stack_nat hd (by omega),spAt,word,word,BitVec.toNat_add,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  unfold stackAt
  omega

theorem push_sp {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt d) (hd : d ≤ 8) :
    (pushed s).getReg .x2 = spAt (d+1) := by
  have he := stack_delta hd 0 (by decide)
  rw [saveAddr,show word (8*0) = 0 from rfl,add_zero] at he
  simp only [pushed,Result.toState,SymState.toState_getReg,iPushRun.res,RegFile.get,
    E.eval,BinOp.eval,hs]
  exact he

theorem push_steps {s : MachineState} {d : ℕ} (hp : s.pc = 0x1e48)
    (hs : s.getReg .x2 = spAt d) (hd : d ≤ 8) :
    Steps keygenImage s 11 11 (pushed s) := by
  refine symRun_sound iPushRun iPush_at s hp ?_
  simp only [Result.obligs,iPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
  interval_cases d <;> decide

def saveMem (s : MachineState) (d : ℕ) (p : Word) :=
  if p = saveAddr (d+1) 1 then s.getReg .x23 else
  if p = saveAddr (d+1) 2 then s.getReg .x22 else
  if p = saveAddr (d+1) 3 then s.getReg .x21 else
  if p = saveAddr (d+1) 4 then s.getReg .x20 else
  if p = saveAddr (d+1) 5 then s.getReg .x19 else
  if p = saveAddr (d+1) 6 then s.getReg .x18 else
  if p = saveAddr (d+1) 7 then s.getReg .x9 else
  if p = saveAddr (d+1) 8 then s.getReg .x8 else
  if p = saveAddr (d+1) 9 then s.getReg .x1 else s.getMem p

theorem push_mem {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt d) (hd : d ≤ 8)
    (p : Word) : (pushed s).getMem p = saveMem s d p := by
  simp only [pushed,Result.toState,SymState.toState_getMem,iPushRun.res,memEval,
    Addr.eval,E.eval,hs,saveMem]
  rw [← stack_delta hd 1 (by decide),
    ← stack_delta hd 2 (by decide),
    ← stack_delta hd 3 (by decide),
    ← stack_delta hd 4 (by decide),
    ← stack_delta hd 5 (by decide),
    ← stack_delta hd 6 (by decide),
    ← stack_delta hd 7 (by decide),
    ← stack_delta hd 8 (by decide),
    ← stack_delta hd 9 (by decide)]
  rfl


theorem push_same {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt d) (hd : d ≤ 8)
    (p : Word) (hp : p.toNat < stackAt (d+1) ∨ stackAt d ≤ p.toNat) :
    (pushed s).getMem p = s.getMem p := by
  have h (j : ℕ) (hj : j ≤ 9) : p ≠ saveAddr (d+1) j := by
    intro e
    rw [e,stack_nat hd (by omega)] at hp
    unfold stackAt at hp
    omega
  rw [push_mem hs hd,saveMem]
  repeat' rw [if_neg (h _ (by decide))]

theorem push_keeps {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt d) (hd : d ≤ 8) :
    Keeps s (pushed s) d := by
  intro p hp
  apply push_same hs hd
  unfold stackAt at *
  omega

theorem push_rows {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt d) (hd : d ≤ 8)
    {t : ℕ} (ht : t < 1024) : RowsSame s (pushed s) t := by
  intro j hj
  apply push_same hs hd
  rw [row_nat ht hj]
  unfold stackAt
  omega

theorem stack_ne {d : ℕ} (hd : d ≤ 8) {j k : ℕ} (hj : j ≤ 9) (hk : k ≤ 9) (hne : j ≠ k) :
    saveAddr (d+1) j ≠ saveAddr (d+1) k := by
  rw [ne_eq,BitVec.toNat_eq,stack_nat hd (by omega),stack_nat hd (by omega)]
  omega

theorem push_saved {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt d) (hd : d ≤ 8)
    (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ 9) :
    (pushed s).getMem (saveAddr (d+1) j) = s.getReg (saveReg j) := by
  rw [push_mem hs hd,saveMem]
  have he (k : ℕ) (hle : k ≤ 9) : saveAddr (d+1) j = saveAddr (d+1) k ↔ j = k := by
    exact ⟨fun h => Classical.byContradiction fun ne => stack_ne hd hk hle ne h,fun e => by rw [e]⟩
  simp only [he 1 (by decide),
    he 2 (by decide),
    he 3 (by decide),
    he 4 (by decide),
    he 5 (by decide),
    he 6 (by decide),
    he 7 (by decide),
    he 8 (by decide),
    he 9 (by decide)]
  interval_cases j <;> simp [saveReg]

def Intact (s u : MachineState) (d : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 9 → u.getMem (saveAddr (d+1) j) = s.getReg (saveReg j)

theorem intact_of_keeps {s u : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt d)
    (hd : d ≤ 8) (hu : Keeps (pushed s) u (d+1)) : Intact s u d := by
  intro j hj hk
  rw [hu _ (Or.inr (by rw [stack_nat hd (by omega)];omega))]
  exact push_saved hs hd j hj hk

theorem pop_steps {s u : MachineState} {d : ℕ} (hd : d ≤ 8)
    (hp : u.pc = 0x1f6c) (hs : u.getReg .x2 = spAt (d+1)) (h : Intact s u d)
    (hl : s.getReg .x1 = 0x1310 ∨ s.getReg .x1 = 0x20a4 ∨ s.getReg .x1 = 0x20c0) :
    Steps keygenImage u 11 11 (restored u) ∧ (restored u).pc = s.getReg .x1 ∧
    (restored u).getReg .x2 = spAt d ∧ Preserved s (restored u) := by
  have ho : iPopRun.res.obligs u := by
    simp only [Result.obligs,iPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    interval_cases d <;> decide
  refine ⟨symRun_sound iPopRun iPop_at u hp ho,?_,?_,?_⟩
  · have hr : u.getMem (spAt (d+1)+72#64) = s.getReg .x1 := h 9 (by decide) (by decide)
    simp only [restored,Result.toState,SymState.toState_pc,iPopRun.res,E.eval,BinOp.eval,hs,hr]
    rcases hl with e|e|e <;> rw [e] <;> decide
  · simp only [restored,Result.toState,SymState.toState_getReg,iPopRun.res,RegFile.get,
      E.eval,BinOp.eval,hs]
    interval_cases d <;> decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [restored,Result.toState,SymState.toState_getReg,iPopRun.res,RegFile.get,
        E.eval,BinOp.eval,hs]
    · exact h 8 (by decide) (by decide)
    · exact h 7 (by decide) (by decide)
    · exact h 6 (by decide) (by decide)
    · exact h 5 (by decide) (by decide)
    · exact h 4 (by decide) (by decide)
    · exact h 3 (by decide) (by decide)
    · exact h 2 (by decide) (by decide)
    · exact h 1 (by decide) (by decide)


structure Common (s : MachineState) (a : Args) : Prop where
  sp : s.getReg .x2 = spAt (a.d+1)
  level : s.getByte 82048 = 1
  tables : TablesOK s

structure CoreStart (s : MachineState) (a : Args) : Prop extends Common s a where
  pc : s.pc = 0x1e74
  tree : s.getReg .x10 = word a.t
  height : s.getReg .x11 = word a.k
  index : s.getReg .x12 = word a.i
  depth : s.getReg .x13 = word a.d
  slots : s.getReg .x14 = word a.slots
  tid : s.getMem 82056 = word a.tid
  bid : s.getMem 82064 = word a.bid

structure CoreEnd (s u : MachineState) (tr : Tr) (a : Args) : Prop where
  pc : u.pc = 0x1f6c
  sp : u.getReg .x2 = spAt (a.d+1)
  tid : u.getMem 82056 = word (nextId tr a)
  bid : u.getMem 82064 = word (nextBucket tr a)
  forest : Forest u tr a
  rest : RowsExcept s u a.t
  keep : Keeps s u (a.d+1)

def Core (tr : Tr) (a : Args) :=
  ∀ s, CoreStart s a → ∃ u k, Steps keygenImage s k k u ∧
    22 + k ≤ 160 * rows tr ∧ CoreEnd s u tr a

theorem core_start {s : MachineState} {a : Args} (h : Input s a) (hd : a.d ≤ 8) :
    CoreStart (pushed s) a := by
  have hk := push_keeps h.sp hd
  refine ⟨⟨push_sp h.sp hd,hk.level.trans h.level,hk.tables h.tables⟩,rfl,
    h.tree,h.height,h.index,h.depth,h.slots,?_,?_⟩
  · rw [push_same h.sp hd _ (Or.inl (by
      rw [show (82056:Word).toNat = 82056 by rfl];unfold stackAt;omega)),h.tid]
  · rw [push_same h.sp hd _ (Or.inl (by
      rw [show (82064:Word).toNat = 82064 by rfl];unfold stackAt;omega)),h.bid]

theorem Forest.same {s u : MachineState} {tr : Tr} {a : Args} (h : Forest s tr a)
    (he : ∀ p, u.getMem p = s.getMem p) : Forest u tr a := by
  induction tr generalizing a with
  | tip n =>
    rw [Forest] at h ⊢
    exact fun j hj => (he _).trans (h j hj)
  | join b n l r il ir =>
    rw [Forest] at h ⊢
    exact ⟨fun j hj => (he _).trans (h.1 j hj),il h.2.1,ir h.2.2⟩

theorem run_of_core {tr : Tr} {a : Args} (ok : a.ok = true) (hc : Core tr a) : Run tr a := by
  intro s h
  have hd : a.d ≤ 8 := by have ho := ok_iff.mp ok;omega
  have h1 := push_steps h.pc h.sp hd
  obtain ⟨u,k,h2,hk,hu⟩ := hc _ (core_start h hd)
  obtain ⟨h3,hp,hsp,hr⟩ := pop_steps hd hu.pc hu.sp (intact_of_keeps h.sp hd hu.keep) h.link
  have he : ∀ p, (restored u).getMem p = u.getMem p := fun _ => rfl
  refine ⟨_,_,h1.trans (h2.trans h3),by omega,hp,hsp,hr,hu.tid,hu.bid,
    hu.forest.same he,?_,?_⟩
  · intro t ht hne j hj
    exact (hu.rest t ht hne j hj).trans (push_rows h.sp hd ht j hj)
  · intro p hp
    exact ((push_keeps h.sp hd).trans hu.keep.outer) p hp

end Init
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

/-- 10 instructions, 10 ordinary cycles. -/
def iAddrCode : List (BitVec 32) := [
  0x00050493#32, 0x00451513#32, 0x00749793#32, 0x40a787b3#32, 0x00130bb7#32,
  0x498b8b93#32, 0x00100813#32, 0x00fb8bb3#32, 0x00058513#32, 0x05058263#32]

shrincs_block iAddrRun := symRun {noAlias := true} iAddrCode 0x1e74#64 10

theorem iAddr_at : CodeAt keygenImage 0x1e74#64 iAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def iSmallCode : List (BitVec 32) := [
  0x00200513#32, 0x02a59c63#32]

shrincs_block iSmallRun := symRun {noAlias := true} iSmallCode 0x1e9c#64 2

theorem iSmall_at : CodeAt keygenImage 0x1e9c#64 iSmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def iShallowCode : List (BitVec 32) := [
  0x00014537#32, 0x08054503#32, 0x40a0053b#32, 0x01857513#32, 0x010007b7#32,
  0xea078793#32, 0x00a78533#32, 0x00053503#32, 0x00155513#32, 0x00161793#32,
  0x00a7b533#32, 0x00154513#32, 0x0080006f#32]

shrincs_block iShallowRun := symRun {noAlias := true} iShallowCode 0x1ea4#64 13

theorem iShallow_at : CodeAt keygenImage 0x1ea4#64 iShallowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def iLargeCode : List (BitVec 32) := [
  0x00000513#32]

shrincs_block iLargeRun := symRun {noAlias := true} iLargeCode 0x1ed8#64 1

theorem iLarge_at : CodeAt keygenImage 0x1ed8#64 iLargeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 18 instructions, 18 ordinary cycles. -/
def iHeaderCode : List (BitVec 32) := [
  0x000147b7#32, 0x0907b803#32, 0x000bb423#32, 0x00bbb823#32, 0x00cbbc23#32,
  0x02abb023#32, 0x020bb423#32, 0x020bb823#32, 0x020bbc23#32, 0x040bb023#32,
  0x040bb423#32, 0x040bb823#32, 0x040bbc23#32, 0x070bb023#32, 0x06ebb423#32,
  0x00e80733#32, 0x08e7b823#32, 0x06050c63#32]

shrincs_block iHeaderRun := symRun {noAlias := true} iHeaderCode 0x1edc#64 18

theorem iHeader_at : CodeAt keygenImage 0x1edc#64 iHeaderCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def iTerminalCode : List (BitVec 32) := [
  0x00014537#32, 0x08054503#32, 0x40a0053b#32, 0x01857513#32, 0x010005b7#32,
  0xec058593#32, 0x00a58533#32, 0x00053503#32, 0x00abb023#32, 0x00100513#32,
  0x02a48063#32]

shrincs_block iTerminalRun := symRun {noAlias := true} iTerminalCode 0x1f24#64 11

theorem iTerminal_at : CodeAt keygenImage 0x1f24#64 iTerminalCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def iCountCode : List (BitVec 32) := [
  0x00014537#32, 0x08853583#32, 0x000bb603#32, 0x02bbb423#32, 0x00161613#32,
  0x00b605b3#32, 0x08b53423#32]

shrincs_block iCountRun := symRun {noAlias := true} iCountCode 0x1f50#64 7

theorem iCount_at : CodeAt keygenImage 0x1f50#64 iCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search
namespace Init
open S2769 (Tr)

theorem Args.depth {a : Args} (h : a.ok = true) : a.d ≤ 8 := by
  have := ok_iff.mp h;omega

theorem Args.tree {a : Args} (h : a.ok = true) : a.t < 1024 :=
  (ok_iff.mp h).2.1

theorem address_math {t : ℕ} (h : t < 1024) :
    (1246360:Word) + ((word t <<< 7) - (word t <<< 4)) = rowAddr t 0 := by
  rw [BitVec.toNat_eq,row_nat h (by decide)]
  simp only [word,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,show (1246360:Word).toNat = 1246360 by rfl]
  omega

theorem height_is {a : Args} (h : a.ok = true) (n : ℕ) (hn : n ≤ 9) :
    word a.k = word n ↔ a.k = n := by
  have := ok_iff.mp h
  rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

structure PreHeader (s : MachineState) (a : Args) : Prop extends Common s a where
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  slots : s.getReg .x14 = word a.slots
  tid : s.getMem 82056 = word a.tid
  bid : s.getMem 82064 = word a.bid

def tipWord (a : Args) : Word := if tip a then 1 else 0
structure Tested (s : MachineState) (a : Args) : Prop extends PreHeader s a where
  pc : s.pc = 0x1edc
  flag : s.getReg .x10 = tipWord a


theorem read_level {s : MachineState} (h : s.getByte 82048 = 1) :
    (UnOp.ld LoadKind.bu 0).eval (s.getMem 82048#64) = 1#64 := by
  change BitVec.zeroExtend 64 (s.getByte 82048) = _
  rw [h];rfl

theorem deep_addr :
    ((BinOp.w WordOp.sub).eval 0#64 1#64 &&& 24#64) + 16776864#64 = 16776888 := rfl

theorem small_math {a : Args} (ok : a.ok = true) (h : a.k = 2) :
    ((if BitVec.ult (word a.i <<< 1) (156:Word) then 1 else 0) ^^^ 1#64) = tipWord a := by
  have ha := ok_iff.mp ok
  have he : BitVec.ult (word a.i <<< 1) (156:Word) = true ↔ 2*a.i < 156 := by
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,
      BitVec.toNat_ofNat,show (156:Word).toNat = 156 by rfl]
    omega
  by_cases hi : 2*a.i < 156
  · rw [if_pos (he.mpr hi),tipWord,if_neg (by simp [tip,h,hi])]
    rfl
  · rw [if_neg (mt he.mp hi),tipWord,if_pos (by simp [tip,h,not_lt.mp hi])]
    rfl

def onShallow (s : MachineState) := iShallowRun.res.toState s

theorem shallow {s : MachineState} {a : Args} (ok : a.ok = true) (h : PreHeader s a)
    (hp : s.pc = 0x1ea4) (hk : a.k = 2) :
    Steps keygenImage s 13 13 (onShallow s) ∧ Tested (onShallow s) a := by
  have ho : iShallowRun.res.obligs s := by
    simp only [Result.obligs,iShallowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      read_level h.level]
    decide
  refine ⟨symRun_sound iShallowRun iShallow_at _ hp ho,
    ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.slots,h.tid,h.bid⟩,rfl,?_⟩
  simp only [onShallow,Result.toState,SymState.toState_getReg,iShallowRun.res,RegFile.get,
    E.eval,read_level h.level,h.i]
  change ((if BitVec.ult (word a.i <<< 1)
    (s.getMem (((BinOp.w WordOp.sub).eval 0#64 1#64 &&& 24#64)+16776864#64) >>> 1)
    then 1 else 0) ^^^ 1#64) = _
  rw [deep_addr,key_deep h.tables]
  exact small_math ok hk

def onSmall (s : MachineState) := iSmallRun.res.toState s

theorem nonunit {s : MachineState} {a : Args} (ok : a.ok = true) (h : PreHeader s a)
    (hp : s.pc = 0x1e9c) (hk : a.k ≠ 1) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 15 ∧ Tested u a ∧
      ∀ p, u.getMem p = s.getMem p := by
  have st := symRun_sound iSmallRun iSmall_at s hp (by trivial)
  have he : s.getReg .x11 = 2#64 ↔ a.k = 2 := by
    rw [h.k];exact height_is ok 2 (by decide)
  have hc : PreHeader (onSmall s) a :=
    ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.slots,h.tid,h.bid⟩
  by_cases hh : a.k = 2
  · have pc : (onSmall s).pc = 0x1ea4 := by
      simp only [onSmall,Result.toState,SymState.toState_pc,iSmallRun.res,E.eval,CmpOp.eval,
        bne_iff_ne,ne_eq,he,hh,not_true_eq_false,if_false]
      rfl
    obtain ⟨ss,hs⟩ := shallow ok hc pc hh
    exact ⟨_,_,st.trans ss,by decide,hs,fun _ => rfl⟩
  · have pc : (onSmall s).pc = 0x1ed8 := by
      simp only [onSmall,Result.toState,SymState.toState_pc,iSmallRun.res,E.eval,CmpOp.eval,
        bne_iff_ne,ne_eq,he,if_pos hh]
      rfl
    have ss := symRun_sound iLargeRun iLarge_at _ pc (by trivial)
    refine ⟨_,_,st.trans ss,by decide,⟨⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,
      h.slots,h.tid,h.bid⟩,rfl,?_⟩,fun _ => rfl⟩
    rw [tipWord,if_neg (by simp [tip,hk,hh])]
    rfl

def addressed (s : MachineState) := iAddrRun.res.toState s

theorem test {s : MachineState} {a : Args} (ok : a.ok = true) (h : CoreStart s a) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 25 ∧ Tested u a ∧
      ∀ p, u.getMem p = s.getMem p := by
  have st := symRun_sound iAddrRun iAddr_at s h.pc (by trivial)
  have he : s.getReg .x11 = 1#64 ↔ a.k = 1 := by
    rw [h.height];exact height_is ok 1 (by decide)
  have hc : PreHeader (addressed s) a := by
    refine ⟨⟨h.sp,h.level,h.tables⟩,h.tree,?_,h.height,h.index,h.depth,h.slots,h.tid,h.bid⟩
    simp only [addressed,Result.toState,SymState.toState_getReg,iAddrRun.res,
      RegFile.get,E.eval,BinOp.eval,h.tree]
    rw [add_comm]
    exact address_math (Args.tree ok)
  by_cases hh : a.k = 1
  · refine ⟨_,_,st,by decide,⟨hc,?_,?_⟩,fun _ => rfl⟩
    · simp only [Result.toState,SymState.toState_pc,iAddrRun.res,E.eval,CmpOp.eval,
        beq_iff_eq,he,if_pos hh]
      rfl
    · rw [tipWord,if_pos (by simp [tip,hh])]
      exact he.mpr hh
  · have pc : (addressed s).pc = 0x1e9c := by
      simp only [addressed,Result.toState,SymState.toState_pc,iAddrRun.res,E.eval,CmpOp.eval,
        beq_iff_eq,he,if_neg hh]
      rfl
    obtain ⟨u,k,ss,hm,hu,hs⟩ := nonunit ok hc pc hh
    exact ⟨_,_,st.trans ss,Nat.add_le_add_left hm 10,hu,hs⟩

end Init
end Search

namespace Search
namespace Init
open S2769 (Tr)

def Alone (s u : MachineState) (t : ℕ) : Prop :=
  ∀ p : Word, p ≠ 82056 → p ≠ 82064 → (∀ j, j < 14 → p ≠ rowAddr t j) →
    u.getMem p = s.getMem p

theorem Alone.trans {s u v : MachineState} {t : ℕ} (h : Alone s u t)
    (g : Alone u v t) : Alone s v t :=
  fun p ha hb hj => (g p ha hb hj).trans (h p ha hb hj)

theorem Alone.keep {s u : MachineState} {a : Args} (ok : a.ok = true)
    (h : Alone s u a.t) : Keeps s u (a.d+1) := by
  intro p hp
  have hd := Args.depth ok
  unfold stackAt at hp
  apply h
  · intro e;rw [e,show (82056:Word).toNat = 82056 by rfl] at hp;omega
  · intro e;rw [e,show (82064:Word).toNat = 82064 by rfl] at hp;omega
  · intro j hj e;rw [e,row_nat (Args.tree ok) hj] at hp
    have ht := Args.tree ok
    omega

theorem row_above {t j : ℕ} (ht : t < 1024) (hj : j < 14) :
    rowAddr t j ≠ 82056 ∧ rowAddr t j ≠ 82064 := by
  rw [ne_eq,ne_eq,BitVec.toNat_eq,BitVec.toNat_eq,row_nat ht hj,
    show (82056:Word).toNat = 82056 by rfl,show (82064:Word).toNat = 82064 by rfl]
  omega

theorem Alone.rows {s u : MachineState} {t v : ℕ} (h : Alone s u t)
    (ht : t < 1024) (hv : v < 1024) (hn : v ≠ t) : RowsSame s u v := by
  intro j hj
  exact h _ (row_above hv hj).1 (row_above hv hj).2
    fun k hk => row_distinct hv ht hj hk (Or.inl hn)

theorem Alone.rest {s u : MachineState} {t : ℕ} (h : Alone s u t) (ht : t < 1024) :
    RowsExcept s u t := by
  intro v hv hn
  exact h.rows ht hv (by intro e;subst v;exact hn (Below.self _))

def installed (s : MachineState) := iHeaderRun.res.toState s

def initialField (a : Args) : ℕ → ℕ
  | 2 => a.k
  | 3 => a.i
  | 4 => if tip a then 1 else 0
  | 12 => a.bid
  | 13 => a.slots
  | _ => 0

def fieldsMem (s : MachineState) (a : Args) (p : Word) :=
  if p = 82064 then word (a.bid+a.slots) else
  if p = rowAddr a.t 13 then word (initialField a 13) else
  if p = rowAddr a.t 12 then word (initialField a 12) else
  if p = rowAddr a.t 11 then word (initialField a 11) else
  if p = rowAddr a.t 10 then word (initialField a 10) else
  if p = rowAddr a.t 9 then word (initialField a 9) else
  if p = rowAddr a.t 8 then word (initialField a 8) else
  if p = rowAddr a.t 7 then word (initialField a 7) else
  if p = rowAddr a.t 6 then word (initialField a 6) else
  if p = rowAddr a.t 5 then word (initialField a 5) else
  if p = rowAddr a.t 4 then word (initialField a 4) else
  if p = rowAddr a.t 3 then word (initialField a 3) else
  if p = rowAddr a.t 2 then word (initialField a 2) else
  if p = rowAddr a.t 1 then word (initialField a 1) else s.getMem p

theorem fields_mem {s : MachineState} {a : Args} (h : Tested s a) (p : Word) :
    (installed s).getMem p = fieldsMem s a p := by
  have hb : s.getMem 82064#64 = word a.bid := h.bid
  simp only [installed,Result.toState,SymState.toState_getMem,iHeaderRun.res,
    memEval,Addr.eval,E.eval,BinOp.eval,h.row,h.slots,h.flag,h.k,h.i,hb]
  rw [fieldsMem,word,word,word,bv_ofNat_add]
  rw [← row_offset a.t 13,
    ← row_offset a.t 12,
    ← row_offset a.t 11,
    ← row_offset a.t 10,
    ← row_offset a.t 9,
    ← row_offset a.t 8,
    ← row_offset a.t 7,
    ← row_offset a.t 6,
    ← row_offset a.t 5,
    ← row_offset a.t 4,
    ← row_offset a.t 3,
    ← row_offset a.t 2,
    ← row_offset a.t 1]
  have ht : tipWord a = word (initialField a 4) := by
    rw [tipWord,initialField];split <;> rfl
  rw [ht]
  rfl

theorem fields_alone {s : MachineState} {a : Args} (h : Tested s a) :
    Alone s (installed s) a.t := by
  intro p _ hb hj
  rw [fields_mem h,fieldsMem,if_neg hb]
  repeat' rw [if_neg (hj _ (by decide))]

theorem fields_row {s : MachineState} {a : Args} (ok : a.ok = true) (h : Tested s a)
    (j : ℕ) (hj : 1 ≤ j) (hk : j < 14) :
    (installed s).getMem (rowAddr a.t j) = word (initialField a j) := by
  have ht := Args.tree ok
  have he (k : ℕ) (hl : k < 14) : rowAddr a.t j = rowAddr a.t k ↔ j = k := by
    refine ⟨fun e => ?_,fun e => by rw [e]⟩
    by_contra ne
    exact row_distinct ht ht hk hl (Or.inr ne) e
  rw [fields_mem h,fieldsMem,if_neg (row_above ht hk).2]
  simp only [he 13 (by decide),
    he 12 (by decide),
    he 11 (by decide),
    he 10 (by decide),
    he 9 (by decide),
    he 8 (by decide),
    he 7 (by decide),
    he 6 (by decide),
    he 5 (by decide),
    he 4 (by decide),
    he 3 (by decide),
    he 2 (by decide),
    he 1 (by decide)]
  interval_cases j <;> simp


theorem offset_valid {t : ℕ} (ht : t < 1024) (j : ℕ) (hj : j < 14) :
    accessValid (rowAddr t 0 + word (8*j)) 8 = true := by
  rw [row_offset]
  exact row_valid ht hj

structure Initial (s : MachineState) (a : Args) : Prop extends Common s a where
  pc : s.pc = if tip a then 0x1f24 else 0x1f98
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  tid : s.getMem 82056 = word a.tid
  bid : s.getMem 82064 = word (a.bid+a.slots)
  fields : ∀ j, 1 ≤ j → j < 14 → s.getMem (rowAddr a.t j) = word (initialField a j)

theorem install {s : MachineState} {a : Args} (ok : a.ok = true) (h : Tested s a) :
    Steps keygenImage s 18 18 (installed s) ∧ Initial (installed s) a := by
  have ht := Args.tree ok
  have hv := offset_valid ht
  have ho : iHeaderRun.res.obligs s := by
    simp only [Result.obligs,iHeaderRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    exact ⟨hv 13 (by decide),
      hv 12 (by decide),
      hv 11 (by decide),
      hv 10 (by decide),
      hv 9 (by decide),
      hv 8 (by decide),
      hv 7 (by decide),
      hv 6 (by decide),
      hv 5 (by decide),
      hv 4 (by decide),
      hv 3 (by decide),
      hv 2 (by decide),
      hv 1 (by decide)⟩
  have hk := (fields_alone h).keep ok
  refine ⟨symRun_sound iHeaderRun iHeader_at s h.pc ho,
    ⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,?_,h.t,h.row,h.k,h.i,h.d,?_,?_,
    fields_row ok h⟩
  · simp only [installed,Result.toState,SymState.toState_pc,iHeaderRun.res,E.eval,
      CmpOp.eval,h.flag,tipWord]
    cases tip a <;> decide
  · rw [fields_mem h,fieldsMem,if_neg (by decide)]
    have hn (j : ℕ) (hj : j < 14) : (82056:Word) ≠ rowAddr a.t j := (row_above ht hj).1.symm
    repeat' rw [if_neg (hn _ (by decide))]
    exact h.tid
  · rw [fields_mem h,fieldsMem,if_pos rfl]

theorem header_start {s : MachineState} {a : Args} (ok : a.ok = true) (h : CoreStart s a) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 43 ∧ Initial u a ∧ Alone s u a.t := by
  obtain ⟨v,k,st,hk,hv,he⟩ := test ok h
  obtain ⟨ss,hu⟩ := install ok hv
  exact ⟨_,_,st.trans ss,by omega,hu,fun p ha hb hj =>
    (fields_alone hv p ha hb hj).trans (he _)⟩

end Init
end Search

namespace Search
namespace Init
open S2769 (Tr)

/-- At the postorder allocation point the child records already occupy
their ranges. Only the value base in field 5 remains to be written. -/
structure PreCount (s : MachineState) (tr : Tr) (a : Args) : Prop where
  pc : s.pc = 0x1f50
  sp : s.getReg .x2 = spAt (a.d+1)
  row : s.getReg .x23 = rowAddr a.t 0
  tid : s.getMem 82056 = word (before tr a)
  bid : s.getMem 82064 = word (nextBucket tr a)
  fields : ∀ j, j < 14 → j ≠ 5 → s.getMem (rowAddr a.t j) = word (header tr a j)

theorem count_math {tr : Tr} {a : Args} (hn : a.t ≠ 1) :
    (word tr.cap <<< 1) + word (before tr a) = word (nextId tr a) := by
  have hh : (word tr.cap <<< 1) = word (2*tr.cap) := by
    rw [word,word,BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  rw [hh,nextId,if_neg hn,word,word,word,bv_ofNat_add]
  have hv : 2*tr.cap ≤ values tr := by
    cases tr <;> simp [values,Tr.cap]
  unfold before
  congr 1
  omega

def countedRow (s : MachineState) := iCountRun.res.toState s

theorem count_mem {s : MachineState} {tr : Tr} {a : Args} (h : PreCount s tr a)
    (hn : a.t ≠ 1) (p : Word) : (countedRow s).getMem p =
      if p = 82056 then word (nextId tr a) else
      if p = rowAddr a.t 5 then word (before tr a) else s.getMem p := by
  have hc : s.getMem (rowAddr a.t 0) = word tr.cap := h.fields 0 (by decide) (by decide)
  have ht : s.getMem 82056#64 = word (before tr a) := h.tid
  simp only [countedRow,Result.toState,SymState.toState_getMem,iCountRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.row,hc,ht]
  rw [← row_offset a.t 5,← count_math hn]
  rfl

theorem count_row {s : MachineState} {tr : Tr} {a : Args} (h : PreCount s tr a)
    (ok : a.ok = true) (hn : a.t ≠ 1) :
    Steps keygenImage s 7 7 (countedRow s) ∧ (countedRow s).pc = 0x1f6c ∧
    (countedRow s).getReg .x2 = spAt (a.d+1) ∧
    (countedRow s).getMem 82056 = word (nextId tr a) ∧
    (countedRow s).getMem 82064 = word (nextBucket tr a) ∧ Row (countedRow s) tr a ∧
    Alone s (countedRow s) a.t := by
  have ht := Args.tree ok
  have ho : iCountRun.res.obligs s := by
    simp only [Result.obligs,iCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    exact ⟨offset_valid ht 5 (by decide),offset_valid ht 0 (by decide)⟩
  refine ⟨symRun_sound iCountRun iCount_at _ h.pc ho,rfl,h.sp,?_,?_,?_,?_⟩
  · rw [count_mem h hn,if_pos rfl]
  · rw [count_mem h hn,if_neg (by decide),if_neg (row_above ht (j:=5) (by decide)).2.symm,h.bid]
  · intro j hj
    rw [count_mem h hn,if_neg (row_above ht hj).1]
    by_cases he : j = 5
    · subst j;rw [if_pos rfl,header,base,if_neg hn]
    · rw [if_neg (row_distinct ht ht hj (by decide) (Or.inr he)),h.fields _ hj he]
  · intro p ha _ hj
    rw [count_mem h hn,if_neg ha,if_neg (hj 5 (by decide))]

def terminal (s : MachineState) := iTerminalRun.res.toState s

theorem terminal_mem {s : MachineState} {a : Args} (h : Initial s a) (p : Word) :
    (terminal s).getMem p = if p = rowAddr a.t 0 then 12 else s.getMem p := by
  simp only [terminal,Result.toState,SymState.toState_getMem,iTerminalRun.res,memEval,
    Addr.eval,E.eval,h.row,read_level h.level]
  change (if p = rowAddr a.t 0 + 0#64 then s.getMem 16776920 else s.getMem p) = _
  rw [key_nonce h.tables,show 0#64 = (0:Word) by rfl,add_zero]

theorem terminal_steps {s : MachineState} {a : Args} (h : Initial s a) (ok : a.ok = true)
    (htip : tip a = true) (hn : a.t ≠ 1) :
    Steps keygenImage s 11 11 (terminal s) ∧ PreCount (terminal s) (.tip 12) a ∧
    Alone s (terminal s) a.t := by
  have ht := Args.tree ok
  have hp := h.pc.trans (if_pos htip)
  have ho : iTerminalRun.res.obligs s := by
    simp only [Result.obligs,iTerminalRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      read_level h.level,h.row]
    exact ⟨offset_valid ht 0 (by decide),by decide⟩
  refine ⟨symRun_sound iTerminalRun iTerminal_at _ hp ho,⟨?_,h.sp,h.row,?_,?_,?_⟩,?_⟩
  · have ne : s.getReg .x9 ≠ 1#64 := by
      rw [h.t,word,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    simp only [terminal,Result.toState,SymState.toState_pc,iTerminalRun.res,E.eval,
      CmpOp.eval,beq_iff_eq,ne,if_false]
    rfl
  · rw [terminal_mem h,if_neg (row_above ht (j:=0) (by decide)).1.symm,h.tid]
    simp [before,values,Tr.cap]
  · rw [terminal_mem h,if_neg (row_above ht (j:=0) (by decide)).2.symm,h.bid]
    rfl
  · intro j hj hn
    rw [terminal_mem h]
    by_cases he : j = 0
    · subst j;rw [if_pos rfl];rfl
    · rw [if_neg (row_distinct ht ht hj (by decide) (Or.inr he)),
        h.fields j (by omega) hj]
      interval_cases j <;> first | rfl | omega
  · intro p _ _ hj
    rw [terminal_mem h,if_neg (hj 0 (by decide))]

theorem run_tip {a : Args} {n : ℕ} (hl : layout (.tip n) a = true) : Run (.tip n) a := by
  obtain ⟨ok,htip,rfl,hn⟩ := layout_tip.mp hl
  apply run_of_core ok
  intro s hs
  obtain ⟨u,k,st,hk,hu,h1⟩ := header_start ok hs
  obtain ⟨ss,hv,h2⟩ := terminal_steps hu ok htip hn
  obtain ⟨se,hp,hsp,ht,hb,hr,h3⟩ := count_row hv ok hn
  have hm := (h1.trans h2).trans h3
  refine ⟨_,_,st.trans (ss.trans se),?_,hp,hsp,ht,hb,?_,hm.rest (Args.tree ok),hm.keep ok⟩
  · rw [rows];omega
  · rw [Forest];exact hr

end Init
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

/-- 2 instructions, 2 ordinary cycles. -/
def iTwoCode : List (BitVec 32) := [
  0x00200513#32, 0x02a58e63#32]

shrincs_block iTwoRun := symRun {noAlias := true} iTwoCode 0x1f98#64 2

theorem iTwo_at : CodeAt keygenImage 0x1f98#64 iTwoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def iThreeCode : List (BitVec 32) := [
  0x00300513#32, 0x02a59e63#32]

shrincs_block iThreeRun := symRun {noAlias := true} iThreeCode 0x1fa0#64 2

theorem iThree_at : CodeAt keygenImage 0x1fa0#64 iThreeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def iDeepCode : List (BitVec 32) := [
  0x00014537#32, 0x08054503#32, 0x40a0053b#32, 0x00357513#32, 0x00351713#32,
  0x010007b7#32, 0xea078793#32, 0x00e78733#32, 0x00073703#32, 0x00175713#32,
  0x00261793#32, 0x00e7ee63#32]

shrincs_block iDeepRun := symRun {noAlias := true} iDeepCode 0x1fa8#64 12

theorem iDeep_at : CodeAt keygenImage 0x1fa8#64 iDeepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def iZeroCode : List (BitVec 32) := [
  0x00000513#32, 0x02c0006f#32]

shrincs_block iZeroRun := symRun {noAlias := true} iZeroCode 0x1fd8#64 2

theorem iZero_at : CodeAt keygenImage 0x1fd8#64 iZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def iIndexCode : List (BitVec 32) := [
  0x00014537#32, 0x08054503#32, 0x40a0053b#32, 0x00357513#32]

shrincs_block iIndexRun := symRun {noAlias := true} iIndexCode 0x1fe0#64 4

theorem iIndex_at : CodeAt keygenImage 0x1fe0#64 iIndexCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def iLocateCode : List (BitVec 32) := [
  0x00351513#32, 0x01000737#32, 0xee070713#32, 0x00d70733#32, 0x00a70533#32]

shrincs_block iLocateRun := symRun {noAlias := true} iLocateCode 0x1ff0#64 5

theorem iLocate_at : CodeAt keygenImage 0x1ff0#64 iLocateCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def iMaskCode : List (BitVec 32) := [
  0xfff00793#32, 0x00014737#32, 0x08074703#32, 0x00a797b3#32, 0xfff7c793#32,
  0x00fbb423#32, 0x02068663#32]

shrincs_block iMaskRun := symRun {noAlias := true} iMaskCode 0x2008#64 7

theorem iMask_at : CodeAt keygenImage 0x2008#64 iMaskCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def iLimitCode : List (BitVec 32) := [
  0x03f71713#32, 0x43f75713#32, 0x0c077713#32, 0x00369793#32, 0x01000837#32,
  0xf0080813#32, 0x010787b3#32, 0x00e78733#32, 0xff873703#32, 0x0180006f#32]

shrincs_block iLimitRun := symRun {noAlias := true} iLimitCode 0x2024#64 10

theorem iLimit_at : CodeAt keygenImage 0x2024#64 iLimitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def iRootCode : List (BitVec 32) := [
  0x00177793#32, 0x00100713#32, 0x00079663#32]

shrincs_block iRootRun := symRun {noAlias := true} iRootCode 0x204c#64 3

theorem iRoot_at : CodeAt keygenImage 0x204c#64 iRootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def iStoreCode : List (BitVec 32) := [
  0x00a00793#32, 0x00ebb023#32, 0x00f56463#32]

shrincs_block iStoreRun := symRun {noAlias := true} iStoreCode 0x2060#64 3

theorem iStore_at : CodeAt keygenImage 0x2060#64 iStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def iMaxCode : List (BitVec 32) := [
  0x00a00513#32]

shrincs_block iMaxRun := symRun {noAlias := true} iMaxCode 0x206c#64 1

theorem iMax_at : CodeAt keygenImage 0x206c#64 iMaxCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def iLeftCode : List (BitVec 32) := [
  0x00100713#32, 0x00a71933#32, 0x00149993#32, 0xfff58a13#32, 0x00161a93#32,
  0x00168b13#32, 0x00098513#32, 0x000a0593#32, 0x000a8613#32, 0x000b0693#32,
  0x00090713#32, 0x00000097#32, 0xdac080e7#32]

shrincs_block iLeftRun := symRun {noAlias := true} iLeftCode 0x2070#64 13

theorem iLeft_at : CodeAt keygenImage 0x2070#64 iLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def iRightCode : List (BitVec 32) := [
  0x00198513#32, 0x001a8613#32, 0x000a0593#32, 0x000b0693#32, 0x00090713#32,
  0x00000097#32, 0xd90080e7#32]

shrincs_block iRightRun := symRun {noAlias := true} iRightCode 0x20a4#64 7

theorem iRight_at : CodeAt keygenImage 0x20a4#64 iRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def iLastCode : List (BitVec 32) := [
  0x00100513#32, 0xe8a496e3#32]

shrincs_block iLastRun := symRun {noAlias := true} iLastCode 0x20c0#64 2

theorem iLast_at : CodeAt keygenImage 0x20c0#64 iLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def iEndCode : List (BitVec 32) := [
  0xea5ff06f#32]

shrincs_block iEndRun := symRun {noAlias := true} iEndCode 0x20c8#64 1

theorem iEnd_at : CodeAt keygenImage 0x20c8#64 iEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search
namespace Init
open S2769 (Tr)

structure JoinFields (s : MachineState) (a : Args) : Prop extends Common s a where
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  tid : s.getMem 82056 = word a.tid
  bid : s.getMem 82064 = word (a.bid+a.slots)
  fields : ∀ j, 1 ≤ j → j < 14 → s.getMem (rowAddr a.t j) = word (initialField a j)

def tableBits (d : ℕ) := (mb.getD 3 []).getD d 0
theorem bitDepth {a : Args} (ok : a.ok = true) (h : tip a = false) : a.d ≤ 7 := by
  have := ok_iff.mp ok
  have hn : a.k ≠ 1 := by intro e;simp [tip,e] at h
  omega

theorem bit_byte {s : MachineState} (h : TablesOK s) (d : ℕ) (hd : d ≤ 7) :
    (s.getByte (word (16776952+d))).zeroExtend 64 = word (tableBits d) := by
  have he : alignToDword (word (16776952+d)) = 16776952 := by
    interval_cases d <;> decide
  rw [MachineState.getByte,he,key_bits h]
  interval_cases d <;> decide

theorem width_bound {a : Args} (ok : a.ok = true) (h : tip a = false) :
    bits a ≤ 19 := by
  have hd := bitDepth ok h
  have he : tableBits a.d ≤ 19 := by
    generalize a.d = d at hd ⊢
    interval_cases d <;> decide
  unfold bits;split
  · decide
  · exact he

def WidthRead (s : MachineState) (a : Args) (n : ℕ) :=
  ∃ u k, Steps keygenImage s k k u ∧ k ≤ n ∧ u.pc = 0x2008 ∧
    u.getReg .x10 = word (bits a) ∧ JoinFields u a ∧ ∀ p, u.getMem p = s.getMem p

theorem WidthRead.pre {s u : MachineState} {a : Args} {n j m : ℕ}
    (h : WidthRead u a n) (hs : Steps keygenImage s j j u)
    (he : ∀ p, u.getMem p = s.getMem p) (hm : j+n ≤ m) : WidthRead s a m := by
  obtain ⟨v,k,st,hk,hp,hb,hv,hr⟩ := h
  exact ⟨_,_,hs.trans st,(Nat.add_le_add_left hk j).trans hm,hp,hb,hv,
    fun p => (hr p).trans (he p)⟩

theorem width_zero {s : MachineState} {a : Args} (h : JoinFields s a)
    (hp : s.pc = 0x1fd8) (he : bits a = 0) : WidthRead s a 2 := by
  have st := symRun_sound iZeroRun iZero_at s hp (by trivial)
  exact ⟨_,_,st,le_rfl,rfl,by rw [he];rfl,⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.tid,h.bid,h.fields⟩,fun _ => rfl⟩

theorem width_load {s : MachineState} {a : Args} (h : JoinFields s a) (hd : a.d ≤ 7)
    (hp : s.pc = 0x2004) (hx : s.getReg .x10 = word (16776952+a.d))
    (hb : bits a = tableBits a.d) : WidthRead s a 1 := by
  have hf : fetch keygenImage s = some (.base (.LBU .x10 .x10 0)) := by
    unfold fetch;rw [hp];rfl
  have ha : s.getReg .x10 + signExtend12 0 = word (16776952+a.d) := by
    rw [hx,show signExtend12 0 = (0:Word) by rfl,add_zero]
  have hv : accessValid (word (16776952+a.d)) 1 = true := by
    generalize a.d = d at hd ⊢
    interval_cases d <;> decide
  have st := Steps.of_lbu hf (by rw [ha];exact hv)
  rw [ha,hp,bit_byte h.tables _ hd,← hb] at st
  exact ⟨_,_,st,le_rfl,rfl,rfl,⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.tid,h.bid,h.fields⟩,fun _ => rfl⟩

theorem width_locate {s : MachineState} {a : Args} (h : JoinFields s a) (hd : a.d ≤ 7)
    (hp : s.pc = 0x1ff0) (hx : s.getReg .x10 = 3) (hb : bits a = tableBits a.d) :
    WidthRead s a 6 := by
  have st := symRun_sound iLocateRun iLocate_at s hp (by trivial)
  have he : (iLocateRun.res.toState s).getReg .x10 = word (16776952+a.d) := by
    simp only [Result.toState,SymState.toState_getReg,iLocateRun.res,RegFile.get,
      E.eval,BinOp.eval,h.d,hx]
    generalize a.d = d at hd ⊢
    interval_cases d <;> decide
  exact (width_load (s:=iLocateRun.res.toState s) ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.tid,h.bid,h.fields⟩ hd rfl he hb).pre st (fun _ => rfl) le_rfl

theorem width_index {s : MachineState} {a : Args} (h : JoinFields s a) (hd : a.d ≤ 7)
    (hp : s.pc = 0x1fe0) (hb : bits a = tableBits a.d) :
    WidthRead s a 10 := by
  have st := symRun_sound iIndexRun iIndex_at s hp (by trivial)
  have he : (iIndexRun.res.toState s).getReg .x10 = 3 := by
    simp only [Result.toState,SymState.toState_getReg,iIndexRun.res,RegFile.get,
      E.eval,read_level h.level]
    rfl
  exact (width_locate (s:=iIndexRun.res.toState s) ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.tid,h.bid,h.fields⟩ hd rfl he hb).pre st (fun _ => rfl) le_rfl


theorem width_deep {s : MachineState} {a : Args} (ok : a.ok = true)
    (h : JoinFields s a) (hp : s.pc = 0x1fa8) (hk : a.k = 3) :
    WidthRead s a 18 := by
  have hd : a.d ≤ 7 := by have := ok_iff.mp ok;omega
  have ho : iDeepRun.res.obligs s := by
    simp only [Result.obligs,iDeepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      read_level h.level]
    decide
  have st := symRun_sound iDeepRun iDeep_at s hp ho
  have hu : JoinFields (iDeepRun.res.toState s) a := ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.tid,h.bid,h.fields⟩
  have he : BitVec.ult (word a.i <<< 2) (156:Word) = true ↔ 4*a.i < 156 := by
    have := ok_iff.mp ok
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,
      BitVec.toNat_ofNat,show (156:Word).toNat = 156 by rfl]
    omega
  have pc : (iDeepRun.res.toState s).pc = if 4*a.i < 156 then 0x1ff0 else 0x1fd8 := by
    simp only [Result.toState,SymState.toState_pc,iDeepRun.res,E.eval,read_level h.level,
      CmpOp.eval,h.i]
    change (if BitVec.ult (word a.i <<< 2) (s.getMem 16776888 >>> 1)
      then 0x1ff0 else 0x1fd8) = _
    rw [key_deep h.tables]
    change (if BitVec.ult (word a.i <<< 2) (156:Word) then 0x1ff0 else 0x1fd8) = _
    simp only [he]
  by_cases hl : 4*a.i < 156
  · rw [if_pos hl] at pc
    have hx : (iDeepRun.res.toState s).getReg .x10 = 3 := by
      simp only [Result.toState,SymState.toState_getReg,iDeepRun.res,RegFile.get,
        E.eval,read_level h.level]
      rfl
    have hb : bits a = tableBits a.d := by simp [bits,tableBits,hk,hl]
    exact (width_locate hu hd pc hx hb).pre st (fun _ => rfl) le_rfl
  · rw [if_neg hl] at pc
    have hb : bits a = 0 := by simp [bits,hk,not_lt.mp hl]
    exact (width_zero hu pc hb).pre st (fun _ => rfl) (by decide)

theorem width_three {s : MachineState} {a : Args} (ok : a.ok = true)
    (nt : tip a = false) (h : JoinFields s a) (hp : s.pc = 0x1fa0) (hk : a.k ≠ 2) :
    WidthRead s a 20 := by
  have st := symRun_sound iThreeRun iThree_at s hp (by trivial)
  have hu : JoinFields (iThreeRun.res.toState s) a := ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.tid,h.bid,h.fields⟩
  have he : s.getReg .x11 = 3#64 ↔ a.k = 3 := by
    rw [h.k];exact height_is ok 3 (by decide)
  by_cases h3 : a.k = 3
  · have pc : (iThreeRun.res.toState s).pc = 0x1fa8 := by
      simp only [Result.toState,SymState.toState_pc,iThreeRun.res,E.eval,CmpOp.eval,
        bne_iff_ne,ne_eq,he,h3,not_true_eq_false,if_false]
      rfl
    exact (width_deep ok hu pc h3).pre st (fun _ => rfl) le_rfl
  · have pc : (iThreeRun.res.toState s).pc = 0x1fe0 := by
      simp only [Result.toState,SymState.toState_pc,iThreeRun.res,E.eval,CmpOp.eval,
        bne_iff_ne,ne_eq,he,if_pos h3]
      rfl
    have hb : bits a = tableBits a.d := by simp [bits,tableBits,hk,h3]
    exact (width_index hu (bitDepth ok nt) pc hb).pre st (fun _ => rfl) (by decide)

theorem width_read {s : MachineState} {a : Args} (ok : a.ok = true)
    (nt : tip a = false) (h : Initial s a) : WidthRead s a 22 := by
  have hp : s.pc = 0x1f98 := by rw [h.pc,nt];rfl
  have st := symRun_sound iTwoRun iTwo_at s hp (by trivial)
  have hu : JoinFields (iTwoRun.res.toState s) a := ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.tid,h.bid,h.fields⟩
  have he : s.getReg .x11 = 2#64 ↔ a.k = 2 := by
    rw [h.k];exact height_is ok 2 (by decide)
  by_cases h2 : a.k = 2
  · have pc : (iTwoRun.res.toState s).pc = 0x1fd8 := by
      simp only [Result.toState,SymState.toState_pc,iTwoRun.res,E.eval,CmpOp.eval,
        beq_iff_eq,he,if_pos h2]
      rfl
    exact (width_zero hu pc (by simp [bits,h2])).pre st (fun _ => rfl) (by decide)
  · have pc : (iTwoRun.res.toState s).pc = 0x1fa0 := by
      simp only [Result.toState,SymState.toState_pc,iTwoRun.res,E.eval,CmpOp.eval,
        beq_iff_eq,he,if_neg h2]
      rfl
    exact (width_three ok nt hu pc h2).pre st (fun _ => rfl) le_rfl

end Init
end Search

namespace Search
namespace Init
open S2769 (Tr)

theorem mask_math {b : ℕ} (hb : b ≤ 19) :
    (18446744073709551615#64 <<< ((word b).toNat % 64)) ^^^ 18446744073709551615#64 =
      word (2^b-1) := by
  interval_cases b <;> decide

def masked (s : MachineState) := iMaskRun.res.toState s
def partialField (a : Args) (j : ℕ) := if j = 1 then 2^(bits a)-1 else initialField a j

structure MaskFields (s : MachineState) (a : Args) : Prop extends Common s a where
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  width : s.getReg .x10 = word (bits a)
  tid : s.getMem 82056 = word a.tid
  bid : s.getMem 82064 = word (a.bid+a.slots)
  fields : ∀ j, 1 ≤ j → j < 14 → s.getMem (rowAddr a.t j) = word (partialField a j)

theorem mask_mem {s : MachineState} {a : Args} (ok : a.ok = true) (nt : tip a = false)
    (h : JoinFields s a) (hw : s.getReg .x10 = word (bits a)) (p : Word) :
    (masked s).getMem p =
      if p = rowAddr a.t 1 then word (2^(bits a)-1) else s.getMem p := by
  simp only [masked,Result.toState,SymState.toState_getMem,iMaskRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.row,hw,mask_math (width_bound ok nt)]
  rw [← row_offset a.t 1]
  rfl

theorem mask_steps {s : MachineState} {a : Args} (ok : a.ok = true) (nt : tip a = false)
    (h : JoinFields s a) (hp : s.pc = 0x2008) (hw : s.getReg .x10 = word (bits a)) :
    Steps keygenImage s 7 7 (masked s) ∧
    (masked s).pc = (if a.d = 0 then 0x204c else 0x2024) ∧
    (masked s).getReg .x14 = 1 ∧ MaskFields (masked s) a ∧ Alone s (masked s) a.t := by
  have ht := Args.tree ok
  have ho : iMaskRun.res.obligs s := by
    simp only [Result.obligs,iMaskRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    exact offset_valid ht 1 (by decide)
  have hm := mask_mem ok nt h hw
  have ha : Alone s (masked s) a.t := by
    intro p _ _ hj
    rw [hm,if_neg (hj 1 (by decide))]
  have hk := ha.keep ok
  refine ⟨symRun_sound iMaskRun iMask_at s hp ho,?_,?_,
    ⟨⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,h.t,h.row,h.k,h.i,h.d,hw,?_,?_,?_⟩,ha⟩
  · have he : s.getReg .x13 = 0#64 ↔ a.d = 0 := by
      have hd := Args.depth ok
      rw [h.d,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
    simp only [masked,Result.toState,SymState.toState_pc,iMaskRun.res,E.eval,CmpOp.eval,
      beq_iff_eq,he]
    rfl
  · simp only [masked,Result.toState,SymState.toState_getReg,iMaskRun.res,RegFile.get,
      E.eval,read_level h.level]
    rfl
  · rw [hm,if_neg (row_above ht (j:=1) (by decide)).1.symm,h.tid]
  · rw [hm,if_neg (row_above ht (j:=1) (by decide)).2.symm,h.bid]
  · intro j hj hu
    rw [hm,partialField]
    by_cases he : j = 1
    · subst j;rw [if_pos rfl,if_pos rfl]
    · rw [if_neg (row_distinct ht ht hu (by decide) (Or.inr he)),
        if_neg he,h.fields j hj hu]

def limitAddr (d : ℕ) : Word :=
  ((word d <<< 3) + 16776960#64 + 192#64) + 18446744073709551608#64

theorem limit_addr {d : ℕ} (hd : d ≤ 7) :
    limitAddr d = word (16777144+8*d) := by
  interval_cases d <;> decide

theorem limit_valid {d : ℕ} (hd : d ≤ 7) (h : 1 ≤ d) :
    accessValid (limitAddr d) 8 = true := by
  interval_cases d <;> decide

theorem limit_load {s : MachineState} {a : Args} (h : MaskFields s a)
    (hd : a.d ≤ 7) (hp : s.pc = if a.d = 0 then 0x204c else 0x2024)
    (hx : s.getReg .x14 = 1) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 10 ∧ u.pc = 0x2060 ∧
      u.getReg .x14 = word (cap a) ∧ MaskFields u a ∧ ∀ p, u.getMem p = s.getMem p := by
  by_cases he : a.d = 0
  · rw [if_pos he] at hp
    have st := symRun_sound iRootRun iRoot_at _ hp (by trivial)
    refine ⟨_,_,st,by decide,?_,?_,
      ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.width,h.tid,h.bid,h.fields⟩,
      fun _ => rfl⟩
    · simp only [Result.toState,SymState.toState_pc,iRootRun.res,E.eval,hx]
      decide
    · rw [cap,if_pos he];rfl
  · rw [if_neg he] at hp
    have ho : iLimitRun.res.obligs s := by
      simp only [Result.obligs,iLimitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.d,hx]
      exact limit_valid hd (by omega)
    have st := symRun_sound iLimitRun iLimit_at _ hp ho
    refine ⟨_,_,st,le_rfl,rfl,?_,
      ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.width,h.tid,h.bid,h.fields⟩,
      fun _ => rfl⟩
    simp only [Result.toState,SymState.toState_getReg,iLimitRun.res,RegFile.get,E.eval,hx,h.d]
    change s.getMem (limitAddr a.d) = _
    rw [limit_addr hd,key_cap h.tables a.d (by omega) hd,cap,if_neg he]


def branchField (a : Args) (j : ℕ) := if j = 0 then cap a else partialField a j
def branchFields (s : MachineState) (a : Args) :=
  ∀ j, j < 14 → s.getMem (rowAddr a.t j) = word (branchField a j)

structure Branch (s : MachineState) (a : Args) : Prop extends Common s a where
  pc : s.pc = 0x2070
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  width : s.getReg .x10 = word (min (bits a) 10)
  tid : s.getMem 82056 = word a.tid
  bid : s.getMem 82064 = word (a.bid+a.slots)
  fields : branchFields s a

def withLimit (s : MachineState) := iStoreRun.res.toState s

theorem limit_mem {s : MachineState} {a : Args} (h : MaskFields s a)
    (hl : s.getReg .x14 = word (cap a)) (p : Word) :
    (withLimit s).getMem p = if p = rowAddr a.t 0 then word (cap a) else s.getMem p := by
  simp only [withLimit,Result.toState,SymState.toState_getMem,iStoreRun.res,
    memEval,Addr.eval,E.eval,h.row,hl,show 0#64 = (0:Word) by rfl,add_zero]

theorem store_limit {s : MachineState} {a : Args} (ok : a.ok = true) (nt : tip a = false)
    (h : MaskFields s a) (hp : s.pc = 0x2060) (hl : s.getReg .x14 = word (cap a)) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 4 ∧ Branch u a ∧ Alone s u a.t := by
  have ht := Args.tree ok
  have ho : iStoreRun.res.obligs s := by
    simp only [Result.obligs,iStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    exact offset_valid ht 0 (by decide)
  have st := symRun_sound iStoreRun iStore_at _ hp ho
  have hm := limit_mem h hl
  have ha : Alone s (withLimit s) a.t := by
    intro p _ _ hj
    rw [hm,if_neg (hj 0 (by decide))]
  have hk := ha.keep ok
  have hf : branchFields (withLimit s) a := by
    intro j hj
    rw [hm,branchField]
    by_cases he : j = 0
    · subst j;rw [if_pos rfl,if_pos rfl]
    · rw [if_neg (row_distinct ht ht hj (by decide) (Or.inr he)),if_neg he,h.fields _ (by omega) hj]
  have tid : (withLimit s).getMem 82056 = word a.tid := by
    rw [hm,if_neg (row_above ht (j:=0) (by decide)).1.symm,h.tid]
  have bid : (withLimit s).getMem 82064 = word (a.bid+a.slots) := by
    rw [hm,if_neg (row_above ht (j:=0) (by decide)).2.symm,h.bid]
  have pc : (withLimit s).pc = if bits a < 10 then 0x2070 else 0x206c := by
    have he : BitVec.ult (word (bits a)) 10#64 = true ↔ bits a < 10 := by
      have := width_bound ok nt
      rw [BitVec.ult_iff_toNat_lt,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    simp only [withLimit,Result.toState,SymState.toState_pc,iStoreRun.res,E.eval,
      CmpOp.eval,h.width,he]
    rfl
  by_cases hb : bits a < 10
  · rw [if_pos hb] at pc
    refine ⟨_,_,st,by decide,⟨⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,pc,
      h.t,h.row,h.k,h.i,h.d,?_,tid,bid,hf⟩,ha⟩
    rw [min_eq_left hb.le];exact h.width
  · rw [if_neg hb] at pc
    have ss := symRun_sound iMaxRun iMax_at _ pc (by trivial)
    refine ⟨_,_,st.trans ss,by decide,⟨⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,
      rfl,h.t,h.row,h.k,h.i,h.d,?_,tid,bid,fun j hj => hf j hj⟩,
      fun p ht hb hj => ha p ht hb hj⟩
    rw [min_eq_right (not_lt.mp hb)];rfl

theorem branch_start {s : MachineState} {a : Args} (ok : a.ok = true)
    (nt : tip a = false) (hs : CoreStart s a) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 86 ∧ Branch u a ∧ Alone s u a.t := by
  obtain ⟨t,j,h1,hj,ht,ha⟩ := header_start ok hs
  obtain ⟨v,k,h2,hk,hp,hw,hv,he⟩ := width_read ok nt ht
  obtain ⟨h3,pc,hx,hh,hb⟩ := mask_steps ok nt hv hp hw
  obtain ⟨w,m,h4,hm,pw,hl,hu,hf⟩ := limit_load hh (bitDepth ok nt) pc hx
  obtain ⟨u,n,h5,hn,hr,hc⟩ := store_limit ok nt hu pw hl
  refine ⟨_,_,h1.trans (h2.trans (h3.trans (h4.trans h5))),?_,hr,?_⟩
  · omega
  · intro p a1 a2 a3
    rw [hc p a1 a2 a3,hf,hb p a1 a2 a3,he,ha p a1 a2 a3]

end Init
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

/-! Recursive allocator calls and the postorder assignment of value indices. -/
namespace Search
namespace Init
open S2769 (Tr)

theorem word_double (i : ℕ) : word i <<< 1 = word (2*i) := by
  rw [BitVec.toNat_eq,word,word,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem word_prev {i : ℕ} (hi : 1 ≤ i) :
    word i + 18446744073709551615#64 = word (i-1) := by
  rw [BitVec.toNat_eq,word,word,BitVec.toNat_add,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem word_next (i : ℕ) : word i + 1#64 = word (i+1) := by
  rw [word,word,show 1#64 = BitVec.ofNat 64 1 by rfl,bv_ofNat_add]

theorem word_fan (b : ℕ) :
    1#64 <<< ((word (min b 10)).toNat % 64) = word (fan b) := by
  have h : min b 10 ≤ 10 := Nat.min_le_right _ _
  unfold fan
  generalize min b 10 = k at h ⊢
  interval_cases k <;> decide

structure Context (s : MachineState) (a : Args) : Prop where
  t : s.getReg .x9 = word a.t
  slots : s.getReg .x18 = word (fan (bits a))
  tree : s.getReg .x19 = word (2*a.t)
  height : s.getReg .x20 = word (a.k-1)
  index : s.getReg .x21 = word (2*a.i)
  depth : s.getReg .x22 = word (a.d+1)
  row : s.getReg .x23 = rowAddr a.t 0

theorem Context.after {s u : MachineState} {a : Args} (h : Context s a)
    (hr : Preserved s u) : Context u a :=
  ⟨(hr _ (by decide)).trans h.t,(hr _ (by decide)).trans h.slots,
    (hr _ (by decide)).trans h.tree,(hr _ (by decide)).trans h.height,
    (hr _ (by decide)).trans h.index,(hr _ (by decide)).trans h.depth,
    (hr _ (by decide)).trans h.row⟩

def callL (s : MachineState) := iLeftRun.res.toState s
def callR (s : MachineState) := iRightRun.res.toState s

theorem left_call {s : MachineState} {a : Args} (ok : a.ok = true) (h : Branch s a) :
    Steps keygenImage s 13 13 (callL s) ∧ Input (callL s) (left a (bits a)) ∧
    Context (callL s) a := by
  have hk := (ok_iff.mp ok).2.2.1
  have hc : Context (callL s) a := by
    refine ⟨h.t,?_,?_,?_,?_,?_,h.row⟩
    all_goals simp only [callL,Result.toState,SymState.toState_getReg,iLeftRun.res,
      RegFile.get,E.eval,BinOp.eval,h.width,h.t,h.k,h.i,h.d]
    · exact word_fan _
    · exact word_double _
    · exact word_prev hk
    · exact word_double _
    · exact word_next _
  refine ⟨symRun_sound iLeftRun iLeft_at s h.pc (by trivial),
    ⟨rfl,h.sp,Or.inr (Or.inl rfl),?_,?_,?_,?_,?_,h.level,h.tid,h.bid,h.tables⟩,hc⟩
  all_goals simp only [callL,Result.toState,SymState.toState_getReg,iLeftRun.res,
    RegFile.get,E.eval,BinOp.eval,h.width,h.t,h.k,h.i,h.d]
  · exact word_double _
  · exact word_prev hk
  · exact word_double _
  · exact word_next _
  · exact word_fan _

theorem left_id {a : Args} (ok : a.ok = true) (l : Tr) (b : ℕ) :
    nextId l (left a b) = a.tid + values l := by
  have ht := (ok_iff.mp ok).1
  rw [nextId,if_neg (by simp only [left];omega)]
  rfl

theorem right_call {s u : MachineState} {a : Args} {l : Tr}
    (ok : a.ok = true) (h : Branch s a) (hc : Context (callL s) a)
    (hu : Output (callL s) u l (left a (bits a))) :
    Steps keygenImage u 7 7 (callR u) ∧ Input (callR u) (right a (bits a) l) ∧
    Context (callR u) a := by
  have hp : u.pc = 0x20a4 := hu.pc
  have hh := hc.after hu.regs
  have hr : Context (callR u) a :=
    ⟨hh.t,hh.slots,hh.tree,hh.height,hh.index,hh.depth,hh.row⟩
  refine ⟨symRun_sound iRightRun iRight_at u hp (by trivial),
    ⟨rfl,hu.sp,Or.inr (Or.inr rfl),?_,hh.height,?_,hh.depth,hh.slots,
      hu.keep.level.trans h.level,?_,?_,hu.keep.tables h.tables⟩,hr⟩
  · simp only [callR,Result.toState,SymState.toState_getReg,iRightRun.res,RegFile.get,
      E.eval,BinOp.eval,hh.tree]
    exact word_next _
  · simp only [callR,Result.toState,SymState.toState_getReg,iRightRun.res,RegFile.get,
      E.eval,BinOp.eval,hh.index]
    exact word_next _
  · exact hu.tid.trans (congrArg word (left_id ok _ _))
  · exact hu.bid

def joined (a : Args) (l r : Tr) := Tr.join (bits a) (cap a) l r

theorem right_id {a : Args} (ok : a.ok = true) (l r : Tr) :
    nextId r (right a (bits a) l) = before (joined a l r) a := by
  have ht := (ok_iff.mp ok).1
  rw [nextId,if_neg (by simp only [right];omega)]
  simp only [right,before,joined,values,Tr.cap]
  omega

theorem right_bucket (a : Args) (l r : Tr) :
    nextBucket r (right a (bits a) l) = nextBucket (joined a l r) a := by
  simp only [nextBucket,right,joined,buckets,Nat.add_assoc]


structure Children (s u : MachineState) (a : Args) (l r : Tr) : Prop where
  pc : u.pc = 0x20c0
  sp : u.getReg .x2 = spAt (a.d+1)
  ctx : Context u a
  tid : u.getMem 82056 = word (before (joined a l r) a)
  bid : u.getMem 82064 = word (nextBucket (joined a l r) a)
  fields : branchFields u a
  lforest : Forest u l (left a (bits a))
  rforest : Forest u r (right a (bits a) l)
  rest : RowsExcept s u a.t
  keep : Keeps s u (a.d+1)

theorem children {s : MachineState} {a : Args} {l r : Tr}
    (ok : a.ok = true) (h : Branch s a) (ol : layout l (left a (bits a)) = true)
    (hl : Run l (left a (bits a))) (hr : Run r (right a (bits a) l)) :
    ∃ v k, Steps keygenImage s k k v ∧ k ≤ 20+160*rows l+160*rows r ∧ Children s v a l r := by
  obtain ⟨s1,li,lc⟩ := left_call ok h
  obtain ⟨u,k,s2,hk,hu⟩ := hl _ li
  obtain ⟨s3,ri,rc⟩ := right_call ok h lc hu
  obtain ⟨v,m,s4,hm,hv⟩ := hr _ ri
  have ht := Args.tree ok
  have ht1 := (ok_iff.mp ok).1
  have keepL : RowsSame (callL s) u a.t :=
    hu.rest a.t ht (fun he => by have hx : 2*a.t ≤ a.t := he.le;omega)
  have keepR : RowsSame (callR u) v a.t :=
    hv.rest a.t ht (fun he => by have hx : 2*a.t+1 ≤ a.t := he.le;omega)
  have f : Forest (callR u) l (left a (bits a)) := hu.forest.same (fun _ => rfl)
  refine ⟨_,_,s1.trans (s2.trans (s3.trans s4)),by omega,hv.pc,hv.sp,rc.after hv.regs,
    hv.tid.trans (congrArg word (right_id ok l r)),
    hv.bid.trans (congrArg word (right_bucket a l r)),?_,f.sibling ok ol hv.rest,hv.forest,?_,?_⟩
  · intro j hj
    exact (keepR _ hj).trans ((keepL _ hj).trans (h.fields j hj))
  · intro t ht hn j hj
    have hl' : ¬ Below (left a (bits a)).t t := fun he => hn (he.parent (Or.inl rfl))
    have hr' : ¬ Below (right a (bits a) l).t t := fun he => hn (he.parent (Or.inr rfl))
    exact (hv.rest _ ht hr' j hj).trans (hu.rest _ ht hl' j hj)
  · intro p hp
    exact (hv.keep p hp).trans (hu.keep p hp)

theorem fields_match {a : Args} {l r : Tr} {j : ℕ} (hj : j < 14) (hn : j ≠ 5 ∨ a.t = 1) :
    branchField a j = header (joined a l r) a j := by
  by_cases h : j = 5
  · subst j
    rw [header,base,if_pos (hn.resolve_left (not_not.mpr rfl))]
    rfl
  · interval_cases j <;> first | rfl | omega

def lastTest (s : MachineState) := iLastRun.res.toState s
def lastRoot (s : MachineState) := iEndRun.res.toState (lastTest s)

theorem finish_root {s u : MachineState} {a : Args} {l r : Tr} (h : Children s u a l r)
    (ht : a.t = 1) :
    Steps keygenImage u 3 3 (lastRoot u) ∧ CoreEnd s (lastRoot u) (joined a l r) a := by
  have st := symRun_sound iLastRun iLast_at u h.pc (by trivial)
  have hp : (lastTest u).pc = 0x20c8 := by
    simp only [lastTest,Result.toState,SymState.toState_pc,iLastRun.res,E.eval,
      h.ctx.t,ht]
    decide
  have ss := symRun_sound iEndRun iEnd_at _ hp (by trivial)
  refine ⟨st.trans ss,rfl,h.sp,?_,h.bid,?_,fun v hv hn j hj => h.rest v hv hn j hj,
    fun p hp => h.keep p hp⟩
  · rw [nextId,if_pos ht];exact h.tid
  · refine Forest.same (s:=u) (u:=lastRoot u) ?_ (fun _ => rfl)
    rw [joined,Forest]
    refine ⟨?_,h.lforest,h.rforest⟩
    intro j hj
    exact (h.fields j hj).trans (congrArg word (fields_match hj (Or.inr ht)))


theorem finish_other {s u : MachineState} {a : Args} {l r : Tr} (ok : a.ok = true)
    (ol : layout l (left a (bits a)) = true) (or' : layout r (right a (bits a) l) = true)
    (h : Children s u a l r) (ht : a.t ≠ 1) :
    Steps keygenImage u 9 9 (countedRow (lastTest u)) ∧
    CoreEnd s (countedRow (lastTest u)) (joined a l r) a := by
  have st := symRun_sound iLastRun iLast_at u h.pc (by trivial)
  have h1 := (ok_iff.mp ok).1
  have h2 := Args.tree ok
  have hp : (lastTest u).pc = 0x1f50 := by
    have ne : u.getReg .x9 ≠ 1#64 := by
      rw [h.ctx.t,word,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    simp only [lastTest,Result.toState,SymState.toState_pc,iLastRun.res,E.eval,
      CmpOp.eval,bne_iff_ne,if_pos ne]
    rfl
  have pre : PreCount (lastTest u) (joined a l r) a := by
    refine ⟨hp,h.sp,h.ctx.row,h.tid,h.bid,?_⟩
    intro j hj hn
    exact (h.fields j hj).trans (congrArg word (fields_match hj (Or.inl hn)))
  obtain ⟨se,pc,sp,tid,bid,row,ha⟩ := count_row pre ok ht
  refine ⟨st.trans se,pc,sp,tid,bid,?_,?_,?_⟩
  · rw [joined,Forest]
    refine ⟨row,h.lforest.move ol ?_,h.rforest.move or' ?_⟩
    · intro v hv hn j hj
      have he : 2*a.t ≤ v := hn.le
      exact ha.rows h2 hv (by omega) j hj
    · intro v hv hn j hj
      have he : 2*a.t+1 ≤ v := hn.le
      exact ha.rows h2 hv (by omega) j hj
  · intro v hv hn j hj
    exact (ha.rest h2 v hv hn j hj).trans (h.rest v hv hn j hj)
  · intro p hp
    exact (ha.keep ok p hp).trans (h.keep p hp)

theorem run_join {a : Args} {l r : Tr} (ok : a.ok = true) (nt : tip a = false)
    (ol : layout l (left a (bits a)) = true) (or' : layout r (right a (bits a) l) = true)
    (hl : Run l (left a (bits a))) (hr : Run r (right a (bits a) l)) :
    Run (joined a l r) a := by
  apply run_of_core ok
  intro s hs
  obtain ⟨u,j,h1,hj,hu,ha⟩ := branch_start ok nt hs
  obtain ⟨v,k,h2,hk,hv⟩ := children ok hu ol hl hr
  have hf : ∃ w n, Steps keygenImage v n n w ∧ n ≤ 9 ∧ CoreEnd u w (joined a l r) a := by
    by_cases ht : a.t = 1
    · obtain ⟨st,h⟩ := finish_root hv ht
      exact ⟨_,_,st,by decide,h⟩
    · obtain ⟨st,h⟩ := finish_other ok ol or' hv ht
      exact ⟨_,_,st,le_rfl,h⟩
  obtain ⟨w,n,h3,hn,hw⟩ := hf
  refine ⟨_,_,h1.trans (h2.trans h3),?_,hw.pc,hw.sp,hw.tid,hw.bid,hw.forest,?_,
    (ha.keep ok).trans hw.keep⟩
  · rw [joined,rows];omega
  · intro v hv he i hi
    exact (hw.rest v hv he i hi).trans (ha.rest (Args.tree ok) v hv he i hi)

theorem run {a : Args} {tr : Tr} (h : layout tr a = true) : Run tr a := by
  induction tr generalizing a with
  | tip n => exact run_tip h
  | join b n l r il ir =>
    obtain ⟨ok,nt,rfl,rfl,ol,orr⟩ := layout_join.mp h
    exact run_join ok nt ol orr (il ol) (ir orr)

theorem init_verified : InitSpec Ready 65760 := spec_of_run (run top_layout)
theorem setup_verified : SetupSpec Ready 425914 := setup_spec init_verified

theorem keygen_of_traversal {R : Remainder} {b d : ℕ}
    (hl : LazySpec Ready R b) (hb : BatchSpec R d)
    (limit : 115521583+b+d < CYCLE_LIMIT) (sk : SecretKey) : Body .keygen sk :=
  keygen_of_tree init_verified hl hb (by omega) sk

end Init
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

/-- A run that reserves a result-dependent number of steps and cycles for
its continuation. This lets lazy insertion and batch completion share a bound. -/
def Reserves {α : Type} (img : Image) (s : MachineState) (p : OracleComp HashSpec α)
    (d : ℕ) (P : MachineState → α → ℕ → Prop) :=
  SimRun img s p d (fun u x c =>
    ∃ r, P u x r ∧ c.steps + r ≤ d ∧ c.cycles + r ≤ d)

namespace Reserves
variable {α β : Type} {img : Image} {s t : MachineState}
  {p : OracleComp HashSpec α} {d e k c : ℕ} {P : MachineState → α → ℕ → Prop}

theorem bind {f : α → OracleComp HashSpec β} {Q : MachineState → β → ℕ → Prop}
    (h : Reserves img s p d P)
    (g : ∀ u x r, P u x r → Reserves img u (f x) r Q) :
    Reserves img s (p >>= f) d Q := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h fuel hfuel (fun x => f x >>= cont) R
  rintro u x c1 ⟨⟨r,hp,h1,h2⟩,hx⟩ _
  apply g u x r hp (fuel-c1.steps) (by omega) cont
    (fun e b blks calls =>
      R (e.charge c1.cycles c1.blocks) b (c1.blocks + blks) (c1.calls + calls))
  rintro v y c2 ⟨⟨r',hq,h3,h4⟩,hy⟩ _
  have hc := hcont v y (c1.add c2)
    ⟨⟨r',hq,by simp only [ExecCost.add];omega,by simp only [ExecCost.add];omega⟩,
      hx.bind hy⟩ (by simp only [ExecCost.add];omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b blocks calls hr
  simpa [ExecCost.add,charge_charge,Nat.add_assoc] using hr

theorem spend {Q : MachineState → α → ℕ → Prop} (h : Reserves img s p d P)
    (he : d ≤ e) (g : ∀ u x r, P u x r → ∃ b, Q u x b ∧ d+b ≤ e+r) :
    Reserves img s p e Q := by
  refine SimRun.conseq h he ?_
  rintro u x c ⟨r,hp,hs,hc⟩ _
  obtain ⟨b,hb,hl⟩ := g u x r hp
  exact ⟨b,hb,by omega,by omega⟩

theorem of_within {Q : MachineState → α → Prop} (h : Within img s p d Q)
    (g : ∀ u x, Q u x → P u x e) : Reserves img s p (d+e) P := by
  refine SimRun.conseq h (by omega) ?_
  rintro u x c ⟨hq,hc⟩ hs
  exact ⟨e,g u x hq,by omega,by omega⟩

theorem finish {Q : MachineState → α → Prop} (h : Reserves img s p d P)
    (g : ∀ u x r, P u x r → Q u x) : Within img s p d Q := by
  refine SimRun.conseq h le_rfl ?_
  rintro u x c ⟨r,hp,_,hc⟩ _
  exact ⟨g u x r hp,by omega⟩

theorem prefix_steps (st : Steps img s k c t) (h : Reserves img t p d P)
    (hs : k ≤ e) (hc : c ≤ e) : Reserves img s p (e+d) P := by
  refine (SimRun.steps_then st h).conseq (Nat.add_le_add_right hs _) ?_
  rintro u x _ ⟨c',⟨r,hp,h1,h2⟩,_,rfl⟩ _
  exact ⟨r,hp,by simp only [ExecCost.add];omega,by simp only [ExecCost.add];omega⟩

theorem pure_result (x : α) (hp : P s x d) : Reserves img s (pure x) d P := by
  refine (SimRun.of_steps_val x (Steps.refl (image:=img) s)).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact ⟨d,hp,by simp,by simp⟩

end Reserves

namespace Search
open S2769 (Half VT)

abbrev Reserve := MachineState → List Leaf → Half → ℕ → Prop

def Remaining (R : Reserve) (xs : List Leaf) (s : MachineState) (v : Bool × Half)
    (r : ℕ) : Prop :=
  ∃ d, r = 21+d ∧ LazyEnd (fun u ys h => R u ys h d) xs s v

def SharedLazy (R : Reserve) (budget : ℕ) :=
  ∀ s xs, FillStart s → Init.Ready s xs →
    Reserves keygenImage s (lazyTop xs) (21+budget) (Remaining R xs)

def SharedBatch (R : Reserve) :=
  ∀ (s : MachineState) (xs : List Leaf) (h : Half) (d : ℕ), R s xs h d → h.q = [] →
    BatchStart (toBatch s) → Within keygenImage (toBatch s) (batchTop xs h) d BatchEnd

theorem shared_search {R : Reserve} {budget : ℕ}
    (hl : SharedLazy R budget) (hb : SharedBatch R) : SearchSpec (425914+(21+budget)) := by
  intro s xs h
  obtain ⟨u,k,c,st,hk,hc,hu,hp⟩ := Init.setup_verified s xs h
  rw [split_top]
  have hm := (hl u xs hu hp).bind (f:=resume xs)
    (Q:=fun v y _ => Returned xs v y) (by
      rintro v x _ ⟨d,rfl,hx⟩
      have hbd : BatchSpec (fun t ys z => R t ys z d) d :=
        fun t ys z => hb t ys z d
      exact Reserves.of_within (e:=0) (resume_spec hbd hx) (fun _ _ g => g))
  exact Within.prefix_steps st (hm.finish (Q:=Returned xs) (fun _ _ _ g => g)) hk hc

theorem keygen_shared {R : Reserve} {budget : ℕ}
    (hl : SharedLazy R budget) (hb : SharedBatch R)
    (limit : 115521583 + budget < CYCLE_LIMIT) (sk : SecretKey) : Body .keygen sk :=
  keygen_of_search (shared_search hl hb) (by omega) sk

end Search

namespace Search
namespace Budget
open S2769 (Tr)

/-- The number of pairs of distinct positions in a list of length n. -/
def tri (n : ℕ) := n*(n-1)/2

theorem tri_succ (n : ℕ) : tri (n+1) = tri n + n := by
  cases n with
  | zero => decide
  | succ n =>
    unfold tri
    simp only [Nat.succ_sub_one]
    have e : (n+1+1)*(n+1) = (n+1)*n+2*(n+1) := by ring
    rw [e]
    omega

theorem tri_mono {m n : ℕ} (h : m ≤ n) : tri m ≤ tri n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => rw [tri_succ];omega

theorem tri_add (m n : ℕ) : tri (m+n) = tri m + tri n + m*n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [← Nat.add_assoc,tri_succ,ih,tri_succ,Nat.mul_succ]
    omega

/-- Pair tags from positive-width matches have the parity of the tree index.
Zero-width matches can contribute to either parity. -/
structure Tags where
  even : ℕ
  odd : ℕ
  free : ℕ

def Tags.total (t : Tags) := t.even+t.odd+t.free
def Tags.plus (a b : Tags) : Tags := ⟨a.even+b.even,a.odd+b.odd,a.free+b.free⟩
def cross (a b : Tags) :=
  a.even * (b.even+b.free) + a.odd * (b.odd+b.free) + a.free * b.total

theorem cross_split (a b : Tags) :
    cross a b + a.even*b.odd + a.odd*b.even = a.total*b.total := by
  unfold cross Tags.total
  ring

theorem tag_parity {b x y t : ℕ} (hb : 0 < b) (h : x % 2^b = y % 2^b) :
    (x+293*y+37*t)%65536%2 = t%2 := by
  have hd : 2 ∣ (2:ℕ)^b := dvd_pow_self _ (by omega)
  have he := congrArg (· % 2) h
  simp only [Nat.mod_mod_of_dvd _ hd] at he
  omega

/-- Capacities in postorder. `later` counts earlier value slots paired with
one possible lazy entry at a later node. `between` counts compatible pairs
of lookup positions from distinct nodes. -/
structure Profile where
  values : ℕ
  lazySlots : ℕ
  tags : Tags
  localSeen : ℕ
  later : ℕ
  localMap : ℕ
  between : ℕ
  products : ℕ

def append (a b : Profile) : Profile :=
  ⟨a.values+b.values,a.lazySlots+b.lazySlots,a.tags.plus b.tags,a.localSeen+b.localSeen,
    a.later+b.later+a.values*b.lazySlots,a.localMap+b.localMap,
    a.between+b.between+cross a.tags b.tags,a.products+b.products⟩

def tagsFor (side : Bool) (b n : ℕ) : Tags :=
  if b = 0 then ⟨0,0,2*n⟩ else if side then ⟨0,2*n,0⟩ else ⟨2*n,0,0⟩

def record (side : Bool) (b n prod : ℕ) : Profile :=
  ⟨2*n,n,tagsFor side b n,tri (2*n),0,tri (2*n)+n,0,prod⟩

def profile : Tr → Bool → Profile
  | .tip n, _ => ⟨n,n,⟨0,0,0⟩,tri n,0,0,0,0⟩
  | .join b n l r, side =>
    append (append (profile l false) (profile r true)) (record side b n (l.cap*r.cap))

def top := append (profile (subTree 0) false) (profile (subTree 1) true)

theorem profile_values (tr : Tr) (side : Bool) : (profile tr side).values = tr.hardAt := by
  induction tr generalizing side with
  | tip => rfl
  | join b n l r il ir =>
    simp only [profile,append,record,Tr.hardAt,il,ir]
    omega

theorem total_values : top.values = (treeShape 3).hard := by
  rw [root_shape,Tr.hard,top,append,profile_values,profile_values]

def seenBudget (a : Profile) := 5*tri a.values + 11*a.localSeen + a.later
def mapBudget (a : Profile) := 8*a.between + 32*a.localMap
def scanBudget (a : Profile) (rootPairs : ℕ) := 55*(rootPairs+a.products) + 40*a.products
def total (a : Profile) (rootPairs : ℕ) :=
  seenBudget a + mapBudget a + scanBudget a rootPairs + 8000*a.values
def traversal := total top ((subTree 0).cap*(subTree 1).cap)

set_option maxHeartbeats 2400000 in
theorem top_numbers :
    top.values = 101364 ∧ top.localSeen = 236073482 ∧
    top.tags.even = 37950 ∧ top.tags.odd = 37720 ∧ top.tags.total = 98892 ∧
    top.between = 3222230500 ∧ top.products = 7446676 ∧
    seenBudget top = 30780029358 ∧ traversal = 68469470097 := by decide +kernel

theorem fits : 115521583 + traversal < CYCLE_LIMIT := by
  have ht := top_numbers
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := ht
  rw [he]
  decide

theorem keygen {R : Reserve}
    (hl : SharedLazy R traversal) (hb : SharedBatch R) (sk : SecretKey) :
    Body .keygen sk := keygen_shared hl hb fits sk

end Budget
end Search

namespace Search
namespace Budget
open S2769 (Tr)

def empty : Profile := ⟨0,0,⟨0,0,0⟩,0,0,0,0,0⟩

theorem cross_left (a b c : Tags) :
    cross (a.plus b) c = cross a c + cross b c := by
  simp only [cross,Tags.plus]
  ring

theorem cross_right (a b c : Tags) :
    cross a (b.plus c) = cross a b + cross a c := by
  simp only [cross,Tags.plus,Tags.total]
  ring

/-- The external terms distinguish completed records from later records
which have only their lazy prefix. The global triangular term for the
seen-value list is tracked separately by the total number of insertions. -/
def share (pre x post : Profile) :=
  11*x.localSeen + x.later + x.values*post.lazySlots +
  mapBudget x + 5*cross pre.tags x.tags + 3*cross x.tags post.tags +
  95*x.products + 8000*x.values

theorem share_append (pre x y post : Profile) :
    share pre (append x y) post =
    share pre x (append y post) + share (append pre x) y post := by
  simp only [share,mapBudget,append,cross_left,cross_right]
  ring

theorem split_total (x : Profile) (p : ℕ) :
    total x p = 5*tri x.values + share empty x empty + 55*p := by
  simp [share,total,seenBudget,mapBudget,scanBudget,empty,cross,Tags.total]
  ring

theorem split_root :
    traversal = 5*tri top.values +
      (share empty (profile (subTree 0) false) (append (profile (subTree 1) true) empty) +
       share (append empty (profile (subTree 0) false)) (profile (subTree 1) true) empty) +
      55*((subTree 0).cap*(subTree 1).cap) := by
  rw [traversal,split_total,top,share_append]

def compatible (side : Bool) (b : ℕ) (a : Tags) :=
  if b = 0 then a.total else (if side then a.odd else a.even) + a.free

theorem cross_record (side : Bool) (b n : ℕ) (a : Tags) :
    cross a (tagsFor side b n) = 2*n*compatible side b a ∧
    cross (tagsFor side b n) a = 2*n*compatible side b a := by
  cases side <;> by_cases he : b = 0 <;>
    simp [cross,tagsFor,compatible,Tags.total,he] <;> ring

def mapFixed (pre post : Profile) (side : Bool) (b : ℕ) :=
  5*compatible side b pre.tags + 3*compatible side b post.tags

theorem share_record (pre post : Profile) (side : Bool) (b n p : ℕ) :
    share pre (record side b n p) post =
    11*tri (2*n) + 2*n*post.lazySlots +
    32*(tri (2*n)+n) + 2*n*mapFixed pre post side b + 95*p + 8000*(2*n) := by
  simp only [share,record,mapBudget,mapFixed,(cross_record side b n pre.tags).1,
    (cross_record side b n post.tags).2]
  ring

theorem share_tip (pre post : Profile) (side : Bool) (n : ℕ) :
    share pre (profile (.tip n) side) post =
    11*tri n + n*post.lazySlots + 8000*n := by
  simp [share,profile,cross,Tags.total,mapBudget]

/-- A miss that traverses the full chain, or a hit at any earlier position. -/
def seenCharge (totalSeen localSeen later : ℕ) := 5*totalSeen + 11*localSeen + later

theorem seen_charge {earlier here later n j m : ℕ}
    (count : earlier + here + later ≤ n) (same : here ≤ j) (future : later ≤ m) :
    5*earlier + 16*here + 6*later ≤ seenCharge n j m := by
  unfold seenCharge
  omega

def seenSpent (n j m : ℕ) := 5*tri n + 11*tri j + j*m

theorem seen_next (n j m : ℕ) :
    seenSpent (n+1) (j+1) m = seenSpent n j m + seenCharge n j m := by
  simp only [seenSpent,seenCharge,tri_succ,Nat.succ_mul]
  omega

/-- In the replayed prefix, the j-th entry is L-j links from the head.
Subsequently at most j positions can precede the current probe. -/
def localLimit (L j : ℕ) := if j < L then L-j else j
def pairsSpent (L j : ℕ) :=
  if j < L then tri (L+1) - tri (L-j+1) else tri j + L

theorem pairs_zero (L : ℕ) : pairsSpent L 0 = 0 := by simp [pairsSpent,tri]

theorem pairs_next (L j : ℕ) :
    pairsSpent L (j+1) = pairsSpent L j + localLimit L j := by
  unfold pairsSpent localLimit
  by_cases hl : j < L
  · rw [if_pos hl,if_pos hl,tri_succ (L-j)]
    by_cases he : j+1 < L
    · rw [if_pos he,show L-(j+1)+1 = L-j by omega]
      have := tri_mono (m:=L-j+1) (n:=L+1) (by omega)
      rw [tri_succ (L-j)] at this
      omega
    · rw [if_neg he,show j+1=L by omega,show L-j=1 by omega,show tri 1 = 0 by decide,
        tri_succ L]
      omega
  · rw [if_neg hl,if_neg hl,if_neg (by omega),tri_succ];omega

theorem pairs_total {L n : ℕ} (h : L ≤ n) : pairsSpent L (2*n) ≤ tri (2*n) + n := by
  rw [pairsSpent,if_neg (by omega)];omega

theorem pair_charge {earlier here later L j : ℕ} {pre post : Profile} {side : Bool} {b : ℕ}
    (past : earlier ≤ compatible side b pre.tags)
    (same : here ≤ localLimit L j)
    (future : 2*later ≤ compatible side b post.tags) :
    5*earlier + 32*here + 6*later ≤ mapFixed pre post side b + 32*localLimit L j := by
  unfold mapFixed
  omega

end Budget
end Search

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
