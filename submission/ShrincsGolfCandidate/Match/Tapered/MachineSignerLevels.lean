import ShrincsGolfCandidate.Match.Tapered.MachineSignerAttempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

/-- 16 instructions, 16 ordinary cycles. -/
def openLevelsCode : List (BitVec 32) := [
  0x00000a93#32, 0x00000993#32, 0x00fffb37#32, 0x370b0b13#32, 0x00059bb7#32,
  0xfc0b8b93#32, 0x00c1f937#32, 0x78090913#32, 0x00100493#32, 0x10000c13#32,
  0x00323db7#32, 0xd90d8d93#32, 0x00c20cb7#32, 0x9c0c8c93#32, 0x01800d13#32,
  0x09c0006f#32]

shrincs_block openLevelsRun := symRun {noAlias := true} openLevelsCode 0x211c#64 16

theorem openLevels_at : CodeAt signImage 0x211c#64 openLevelsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def nextSaveCode : List (BitVec 32) := [
  0x00098a13#32, 0x00198993#32, 0x00098513#32, 0x00003097#32, 0x540080e7#32]

shrincs_block nextSaveRun := symRun {noAlias := true} nextSaveCode 0x21f4#64 5

theorem nextSave_at : CodeAt signImage 0x21f4#64 nextSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def callMakeCode : List (BitVec 32) := [
  0x000a0513#32, 0x00000097#32, 0x1cc080e7#32]

shrincs_block callMakeRun := symRun {noAlias := true} callMakeCode 0x2208#64 3

theorem callMake_at : CodeAt signImage 0x2208#64 callMakeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def callAboveCode : List (BitVec 32) := [
  0x008bb583#32, 0x000bb503#32, 0x00fff637#32, 0x11860613#32, 0x01560633#32,
  0x00863603#32, 0x00000097#32, 0x990080e7#32]

shrincs_block callAboveRun := symRun {noAlias := true} callAboveCode 0x2214#64 8

theorem callAbove_at : CodeAt signImage 0x2214#64 callAboveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def launchSearchCode : List (BitVec 32) := [
  0x00aff5b7#32, 0xdaa5b023#32, 0x000a0513#32, 0x00000097#32, 0x3d0080e7#32]

shrincs_block launchSearchRun := symRun {noAlias := true} launchSearchCode 0x2234#64 5

theorem launchSearch_at : CodeAt signImage 0x2234#64 launchSearchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure LoopRegs (s : MachineState) (l : ℕ) : Prop where
  r2 : s.getReg .x2 = sp
  r8 : s.getReg .x8 = 16769472
  r9 : s.getReg .x9 = BitVec.ofNat 64 (l+1)
  r18 : s.getReg .x18 = BitVec.ofNat 64 (12711808+144*l)
  r21 : s.getReg .x21 = BitVec.ofNat 64 (8*l)
  r22 : s.getReg .x22 = BitVec.ofNat 64 (16774000+16*l)
  r23 : s.getReg .x23 = siblingSlot (l+1)
  r24 : s.getReg .x24 = BitVec.ofNat 64 (256*(l+1))
  r25 : s.getReg .x25 = 12712384
  r26 : s.getReg .x26 = 24
  r27 : s.getReg .x27 = 3288464

structure InLayer (s : MachineState) (l : ℕ) : Prop extends LoopRegs s l where
  r19 : s.getReg .x19 = BitVec.ofNat 64 (l+1)
  r20 : s.getReg .x20 = BitVec.ofNat 64 l

structure AtHead (s : MachineState) (l : ℕ) : Prop extends LoopRegs s l where
  pc : s.pc = 0x21f4
  r19 : s.getReg .x19 = BitVec.ofNat 64 l

def loopRegs : List Reg := [.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def Preserves (s u : MachineState) := ∀ r ∈ loopRegs, u.getReg r = s.getReg r

theorem InLayer.keep (h : InLayer s l) (eq : Preserves s u) : InLayer u l :=
  ⟨⟨(eq _ (by decide)).trans h.r2,
    (eq _ (by decide)).trans h.r8,
    (eq _ (by decide)).trans h.r9,
    (eq _ (by decide)).trans h.r18,
    (eq _ (by decide)).trans h.r21,
    (eq _ (by decide)).trans h.r22,
    (eq _ (by decide)).trans h.r23,
    (eq _ (by decide)).trans h.r24,
    (eq _ (by decide)).trans h.r25,
    (eq _ (by decide)).trans h.r26,
    (eq _ (by decide)).trans h.r27⟩,
    (eq _ (by decide)).trans h.r19,(eq _ (by decide)).trans h.r20⟩

theorem callee (h : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r) : Preserves s u :=
  fun r hr => h r (.tail _ hr)

theorem driver_start (h : FirstHit s w p o f j ds) :
    ∃ u, Steps signImage w 16 16 u ∧ u.mem = w.mem ∧ AtHead u 0 := by
  refine ⟨_,symRun_sound openLevelsRun openLevels_at w h.pc (by trivial),rfl,
    ⟨h.stack,h.frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem save_next (h : AtHead s l) :
    ∃ u, Steps signImage s 5 5 u ∧ u.mem = s.mem ∧ InLayer u l ∧ u.pc = 0x5740 ∧
      u.getReg .x10 = BitVec.ofNat 64 (l+1) ∧ u.getReg .x1 = 0x2208 := by
  have a : (nextSaveRun.res.toState s).getReg .x19 = BitVec.ofNat 64 (l+1) := by
    change s.getReg .x19+1#64 = _
    rw [h.r19,BitVec.ofNat_add]
  exact ⟨_,symRun_sound nextSaveRun nextSave_at s h.pc (by trivial),rfl,
    ⟨⟨h.r2,h.r8,h.r9,h.r18,h.r21,h.r22,h.r23,h.r24,h.r25,h.r26,h.r27⟩,a,h.r19⟩,rfl,a,rfl⟩

theorem call_make (h : InLayer s l) (pc : s.pc = 0x2208) :
    ∃ u, Steps signImage s 3 3 u ∧ u.mem = s.mem ∧ InLayer u l ∧ u.pc = 0x23d8 ∧
      u.getReg .x10 = BitVec.ofNat 64 l ∧ u.getReg .x1 = 0x2214 :=
  ⟨_,symRun_sound callMakeRun callMake_at s pc (by trivial),rfl,
    ⟨⟨h.r2,h.r8,h.r9,h.r18,h.r21,h.r22,h.r23,h.r24,h.r25,h.r26,h.r27⟩,h.r19,h.r20⟩,rfl,h.r20,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

def remCall (s : MachineState) := callAboveRun.res.toState s

theorem above_ct (h : Counter.ConstantData s) (hl : l < 3) :
    s.getMem (BitVec.ofNat 64 (8*l)+16773408#64) = BitVec.ofNat 64 (CT (l+1)) := by
  rw [h _ (by interval_cases l <;> decide)]
  apply image_word .signer (30+l) _ _ (by interval_cases l <;> decide)
    (by change _ ≤ signData.length;rw [signData_length];omega)
  interval_cases l <;> decide +kernel

theorem rem_call (hp : s.pc = 0x2214) (hl : l < 3) (h : InLayer s l)
    (sib : SiblingAt s (l+1) n) (data : Counter.ConstantData s) :
    Steps signImage s 8 8 (remCall s) ∧ InLayer (remCall s) l ∧ (remCall s).mem = s.mem ∧
    (remCall s).pc = 0x1bbc ∧ (remCall s).getReg .x1 = 0x2234 ∧
    (⟨(remCall s).getReg .x10,(remCall s).getReg .x11,0⟩ : Triple).Holds n ∧
      (remCall s).getReg .x12 = BitVec.ofNat 64 (CT (l+1)) := by
  have ob : callAboveRun.res.obligs s := by
    simp only [Result.obligs,callAboveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.r23,h.r21]
    interval_cases l <;> decide
  refine ⟨symRun_sound callAboveRun callAbove_at s hp ob,⟨⟨h.r2,h.r8,h.r9,h.r18,h.r21,h.r22,h.r23,h.r24,h.r25,h.r26,h.r27⟩,h.r19,h.r20⟩,rfl,rfl,rfl,?_,?_⟩
  · change (⟨s.getMem (s.getReg .x23),s.getMem (s.getReg .x23+8#64),0⟩ : Triple).Holds n
    rw [h.r23];exact sib
  · change s.getMem (s.getReg .x21+16773408#64) = _
    rw [h.r21];exact above_ct data hl

def headFrame (s u : MachineState) := ∀ q : Word, (q.toNat < 16769072 ∨ 16769088 ≤ q.toNat) →
    q ≠ 11529632 → u.getMem q = s.getMem q

theorem call_rem (hp : s.pc = 0x2214) (hl : l < 3) (h : InLayer s l)
    (sib : SiblingAt s (l+1) n) (data : Counter.ConstantData s) :
    ∃ u, Steps signImage s 32 44 u ∧ u.pc = 0x2234 ∧ InLayer u l ∧
      u.getReg .x10 = BitVec.ofNat 64 (n.toNat % CT (l+1)) ∧ headFrame s u := by
  obtain ⟨start,regs,eq,pc,link,k,ct⟩ := rem_call hp hl h sib data
  obtain ⟨v,hs,pv,hv,rv,mv⟩ := Counter.remainder _ pc regs.r2 link (.inr rfl)
  have keep : Preserves (remCall s) v := by
    intro rr hr
    exact rv _ (by cases rr <;> first | decide | exact absurd hr (by decide))
  exact ⟨_,start.trans hs,pv,regs.keep keep,hv.trans (Counter.remainder_value (by omega) k ct),
    fun q hq _ => (mv _ hq).trans (congrFun eq q)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

def launched (s : MachineState) := launchSearchRun.res.toState s

theorem launch (h : InLayer s l) (pc : s.pc = 0x2234) :
    Steps signImage s 5 5 (launched s) ∧ (launched s).pc = 0x2610 ∧
    InLayer (launched s) l ∧ (launched s).getReg .x10 = BitVec.ofNat 64 l ∧
    (launched s).getReg .x1 = 0x2248 ∧ (launched s).getMem 11529632 = s.getReg .x10 ∧
    headFrame s (launched s) := by
  have ob : launchSearchRun.res.obligs s := by
    trivial
  have mem (q : Word) : (launched s).getMem q = if q = 11529632 then s.getReg .x10 else s.getMem q := by
    rw [launched,Result.toState,SymState.toState_getMem]
    rfl
  refine ⟨symRun_sound launchSearchRun launchSearch_at s pc ob,rfl,
    ⟨⟨h.r2,h.r8,h.r9,h.r18,h.r21,h.r22,h.r23,h.r24,h.r25,h.r26,h.r27⟩,h.r19,h.r20⟩,h.r20,rfl,?_,?_⟩
  · rw [mem,if_pos rfl]
  · intro q _ hq
    rw [mem,if_neg hq]

theorem headFrame.stable (h : headFrame s u) : Stable s u := by
  intro q hq
  unfold fixed at hq
  apply h q (by omega)
  intro e;subst q;exact absurd hq (by decide)

theorem headFrame.stack (h : headFrame s u) : slots s u := by
  intro q hl hh
  apply h q (by omega)
  intro e;subst q;exact absurd hl (by decide)

theorem headFrame.trans (h : headFrame s u) (e : headFrame u v) : headFrame s v :=
  fun q hq he => (e q hq he).trans (h q hq he)

structure SearchCall (s u : MachineState) (l : ℕ) (n : Node) : Prop where
  entry : AVL.TreeInit.Entry u l
  link : u.getReg .x1 = 0x2248
  regs : InLayer u l
  target : u.getMem 11529632 = BitVec.ofNat 64 (n.toNat % CT (l+1))
  frame : headFrame s u

theorem search_call (hp : s.pc = 0x2214) (hl : l < 3) (h : InLayer s l)
    (sib : SiblingAt s (l+1) n) (data : Init.Data seed t s) :
    ∃ u, Steps signImage s 37 49 u ∧ SearchCall s u l n := by
  obtain ⟨v,rem,pc,g,val,mem⟩ := call_rem hp hl h sib data.pre.high
  obtain ⟨su,pu,gu,arg,link,tar,mem'⟩ := launch g pc
  have fr := mem.trans mem'
  refine ⟨_,rem.trans su,⟨pu,?_,arg,(fr.stable.data data).pre.high⟩,link,gu,tar.trans val,fr⟩
  rw [gu.r2]
  interval_cases l <;> decide

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

variable {xs : List Leaf}

theorem row_frame (h : headFrame v w) (hl : l < 3) (mk : LowerMake.Returned s v p l sp xs) :
    AVL.SignerInsert.Leaves w (xs.map Leaf.node) := by
  intro b hb
  rw [List.length_map,mk.length] at hb
  have bn : b < xs.length := mk.length.symm ▸ hb
  have max := Universal.leaf_limit (by omega : l < 4)
  have hv := mk.values b hb
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bn,Option.getD_some] at hv
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem bn,
    Option.map_some,Option.getD_some]
  have a : (LowerMake.rowSlot b).toNat = 339552+16*b := LowerMake.row_nat (by omega)
  have e : (LowerMake.rowSlot b+8#64).toNat = 339552+16*b+8 := by
    rw [BitVec.toNat_add,a,show (8#64).toNat = 8 by rfl,Nat.mod_eq_of_lt (by omega)]
  have m (q : Word) (hq : q.toNat < 355424) : w.getMem q = v.getMem q := by
    apply h q (.inl (by omega))
    intro x;subst q;exact absurd hq (by decide)
  unfold AVL.SignerInsert.nodeAt AVL.SignerInsert.leafSlot
  change (⟨w.getMem (LowerMake.rowSlot b),w.getMem (BitVec.ofNat 64 (339552+16*b+8)),0⟩ :
    Triple).Holds _
  rw [BitVec.ofNat_add,show BitVec.ofNat 64 (339552+16*b) = LowerMake.rowSlot b from rfl,
    show BitVec.ofNat 64 8 = 8#64 from rfl,m _ (by omega),m _ (by omega)]
  exact hv

theorem make_frame (hl : l < 3) (h : LowerMake.Returned s v p l sp xs) (q : Word)
    (low : q.toNat < 339552 ∨ 355424 ≤ q.toNat)
    (stack : q.toNat < 16767888 ∨ 16769088 ≤ q.toNat)
    (cut : q.toNat < 1887488+24*layerOff l ∨ 1890368 ≤ q.toNat)
    (co : q.toNat < 362048 ∨ 362656 ≤ q.toNat) :
    v.getMem q = s.getMem q := by
  have len := Universal.leaf_limit (by omega : l < 4)
  have bound : 1887488+24*(layerOff l+L l) ≤ 1890368 := by interval_cases l <;> decide
  exact h.frame q (by omega) stack (by omega) co

theorem make_stable (hl : l < 3) (h : LowerMake.Returned s v p l sp xs) :
    Stable s v ∧ slots s v := by
  constructor
  · intro q hq
    unfold fixed at hq
    apply make_frame hl h <;> omega
  · intro q hq he
    apply make_frame hl h <;> omega

theorem make_sibling (hl : l < 3) (h : LowerMake.Returned s v p l sp xs)
    (sib : SiblingAt s (l+1) n) : SiblingAt v (l+1) n := by
  unfold SiblingAt
  rw [make_frame hl h,make_frame hl h]
  · exact sib
  all_goals interval_cases l <;> decide

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

/-- During a root offer, all tree data survive. Only the root cursor
may subsequently be cleared by the caller. -/
def area : Area := ⟨fun i => 1 < i,fun _ => True,fun _ => True,fun _ => True,True⟩

def Hold (s u : MachineState) :=
  ∀ q : Word, q.toNat < 12859520 → NotDigits q → q ≠ 2531696 → q ≠ 2646392 → q ≠ 11529624 →
    u.getMem q = s.getMem q

theorem holdOffer (h : Signer.Offer.Outcome s o l n k target a d u x) : Hold s u := by
  intro q lo digits sk co best
  refine h.keep q ⟨Signer.Offer.earlyCell _ lo,.inl ?_,digits,sk,co,best⟩
  exact lo.trans_le (by cases o <;> decide)

theorem Hold.ofMem (m : u.mem = s.mem) : Hold s u := fun _ _ _ _ _ _ => congrFun m _
theorem Hold.trans (h : Hold s u) (g : Hold u v) : Hold s v :=
  fun q l d a b c => (g q l d a b c).trans (h q l d a b c)

def Safe (q : Word) := q.toNat < 1887312 ∨
  (1887488 ≤ q.toNat ∧ q.toNat < 2531696) ∨
  (2531704 ≤ q.toNat ∧ q.toNat < 2646392) ∨
  (2646400 ≤ q.toNat ∧ q.toNat < 11529624) ∨
  (11529632 ≤ q.toNat ∧ q.toNat < 12859520)

theorem Hold.safe (h : Hold s u) (q : Word) (ok : Safe q) : u.getMem q = s.getMem q := by
  unfold Safe at ok
  apply h q (by omega) (by unfold NotDigits;omega)
  all_goals intro e;subst q;exact absurd ok (by decide)

theorem Hold.field (h : Hold s u) (i j : ℕ) (hi : i < 1024) (hj : j < 14) :
    u.getMem (SignerFill.field i j) = s.getMem (SignerFill.field i j) := by
  have ok := tree_valid hi hj
  exact h.safe _ (by rw [Safe,SignerFill.field,ok.1.nat];omega)

theorem Hold.val (h : Hold s u) {i : ℕ} {y : Node} (hi : i < 160000)
    (old : SignerInsert.Value s i y) : SignerInsert.Value u i y :=
  old.move hi (fun _ a _ _ => h.safe _ (by rw [Safe,a.nat];omega))

theorem Hold.archive (h : Hold s u) : Archive s u := by
  refine .ofRows (h.safe _ (by unfold Safe;decide)) (fun _ hi => h.field _ _ hi (by decide))
    (fun _ hi => h.field _ _ hi (by decide)) (fun _ _ hi => h.val hi) ?_
  intro i hi
  have ok := valueValid hi
  exact h.safe _ (by rw [Safe,ok.2.2.1.nat];omega)

theorem Hold.dirty (h : Hold s u) : Model.dirty u = Model.dirty s :=
  dirtyEq (h.safe _ (by unfold Safe;decide))

theorem Hold.same (h : Hold s u) : Same s u area := by
  refine ⟨h.archive,fun i hi _ => .isolated hi (fun _ _ _ => h.safe _ (by unfold Safe;omega)),
    fun _ => h.dirty,fun _ low => h.safe _ (by unfold Safe;omega),
    fun bad => (show ¬ 1 < 0 by decide) bad |>.elim,
    fun _ _ hi hj _ => h.field _ _ hi hj,fun _ _ hi _ => h.val hi,?_,?_,?_,?_,?_⟩
  · intro i base n tr _ _ rep
    exact rep.stable (fun _ _ _ => h.safe _ (by unfold Safe;omega))
  · intro j hj _
    have ok := keyBounds hj
    rw [SignerFill.entry,key,MachineState.getWord32,h.safe _ (by rw [Safe,ok.1.floor];omega)]
    rfl
  · intro j hj _
    have ok := tailBounds hj
    rw [lastId,tail,MachineState.getWord32,h.safe _ (by rw [Safe,ok.1.floor];omega)]
    rfl
  · intro j hj _
    have ok := linkBounds hj
    rw [nextId,MachineState.getWord32,show Search.ptr32 nextBase j = addr (nextBase+4*j) from rfl,
      h.safe _ (by rw [Safe,ok.1.floor];omega)]
    rfl
  · intro _ d tag hd ht
    have ok := bucketBounds hd ht
    rw [half,MachineState.getHalfword,h.safe _ (by rw [Safe,ok.1.floor];omega)]
    rfl

theorem areaChild {tree : Tr} {arg : Args} (hi : 1 < arg.t) : Inside (zone tree arg) area :=
  ⟨fun _ h => hi.trans_le (Below.le h),fun _ _ => trivial,fun _ _ => trivial,
    fun _ _ => trivial,fun _ => trivial⟩

theorem areaExcept : Inside area (exceptRow 1) :=
  ⟨fun _ h => (show 1 < _ from h).ne',fun _ _ => trivial,fun _ _ => trivial,
    fun _ _ => trivial,fun _ => trivial⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

/-- The row and both live subtrees, independent of the register-only
cursor used between two offers from the same FIFO. -/
structure Pending (s : MachineState) (pos : Pos) (l b n : ℕ) (lt rt : Tr)
    (es : List Search.Replay.Entry) (h : Half) : Prop where
  site : Site l (.join b n lt rt) (Alloc.start l)
  row : Static s pos l (.join b n lt rt) (Alloc.start l)
  count : s.getMem (field 1 6) = countOf h
  tables : Tables s l b lt rt (Alloc.start l) h
  records : Records s (Alloc.start l) b lt rt h
  lhs : Physical s pos l lt (left (Alloc.start l) b) h.l
  rhs : Physical s pos l rt (right (Alloc.start l) b lt) h.r
  replay : Search.Replay.Cursor b lt rt es true h

theorem Pending.move (r : Pending s pos l b n lt rt es h) (same : Same s u area)
    (count : u.getMem (field 1 6) = s.getMem (field 1 6)) : Pending u pos l b n lt rt es h := by
  have leftIn : Inside (zone lt (left (Alloc.start l) b)) area := areaChild (by change 1 < 2;decide)
  have rightIn : Inside (zone rt (right (Alloc.start l) b lt)) area := areaChild
    (by change 1 < 3;decide)
  exact ⟨r.site,r.row.move r.site.high same,count.trans r.count,
    r.tables.move r.site (semanticLengths r.replay) same (fun _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial),
    r.records.move same.archive,r.lhs.copy r.site.first r.replay.left (same.restrict leftIn),
    r.rhs.copy r.site.second r.replay.right (same.restrict rightIn),r.replay⟩

theorem Pending.keep (r : Pending s pos l b n lt rt es h) (same : Hold s u) :
    Pending u pos l b n lt rt es h := r.move same.same (same.field _ _ (by decide) (by decide))

theorem Pending.clear (r : Pending s pos l b n lt rt es h) :
    Pending (setCursorTo s 1 0) pos l b n lt rt es h :=
  r.move ((cellSet (by decide)).restrict areaExcept)
    (MachineState.getMem_setMem_ne (by decide))

theorem Pending.pop (r : Pending s pos l b n lt rt es h) (q : h.q = p::qs) :
    Pending s pos l b n lt rt (es++[(nodes p,0)]) {h with q:=qs} := by
  have ord := r.replay.order
  rw [q] at ord
  exact ⟨r.site,r.row,r.count,⟨r.tables.first,r.tables.second⟩,⟨r.records.first,r.records.second⟩,r.lhs,r.rhs,
    ord.pop 0,r.replay.x,r.replay.y,r.replay.left,r.replay.right⟩

theorem Pending.rejoin (r : Pending s pos l b n lt rt es h) (empty : h.q = [])
    (cur : s.getMem (field 1 8) = 0) :
    Physical s pos l (.join b n lt rt) (Alloc.start l) (waiting es h) := by
  have impossible : (Alloc.start l).t ≠ 1 → False := fun no => no rfl
  have row : Data s pos l (.join b n lt rt) (Alloc.start l) (waiting es h) :=
    ⟨r.row,fun no => (impossible no).elim,fun no => (impossible no).elim,
      fun no => (impossible no).elim,fun no => (impossible no).elim,fun no => (impossible no).elim⟩
  have loc : Local s l b n lt rt (Alloc.start l) h :=
    ⟨r.count,r.tables,r.records,.empty cur empty⟩
  rw [waiting,Physical];exact ⟨row,loc,r.lhs,r.rhs⟩

def remain (pos : Pos) (l b n : ℕ) (lt rt : Tr) (s : MachineState) (es : List Search.Replay.Entry) :=
  FilledAt s pos l b n lt rt (Alloc.start l) es .nil

theorem Pending.fill (r : Pending s pos l b n lt rt es h) (empty : h.q = [])
    (cur : s.getMem (field 1 8) = 0) (cap : es.length ≤ n)
    (ranges : Ranges l) (buf : Buffer s l xs) (room : Headroom sp (ht l)) (req : Request s sp 1) :
    Reserves signImage s (solve (context pos l xs) (ht l) 0 b lt rt h) (73 + both lt rt h)
      (Ended s sp (Done lt rt (remain pos l b n lt rt s es))) := by
  have site := r.site
  have laws := loopProof pos l xs
  have lhs := realized ranges laws site.first site.childIndices.1
  have rhs := realized ranges laws site.second site.childIndices.2
  obtain ⟨R,rules⟩ := laws (Alloc.start l) b n lt rt site lhs rhs s s sp es .nil room cap
  have live : LiveAt s pos l xs b n lt rt (Alloc.start l) es .nil h s :=
    ⟨Same.ofMem rfl,Iff.rfl,buf,fun ne => (ne rfl).elim,r.rejoin empty cur,r.replay⟩
  have := room.low
  have := room.high
  exact rules.start (recursive pos l xs lt) (recursive pos l xs rt) (h:=h) req cur r.count empty
    (fun _ m => live.move site cap m (by omega) (by omega))

theorem afterSuccess (site : Site l (.join b n lt rt) (Alloc.start l))
    (done : remain pos l b n lt rt s es u (true,h)) (hl : l < 3)
    (q : h.q = p::qs) :
    Pending u pos l b n lt rt (es++[(nodes p,0)]) {h with q:=qs} ∧
      Cursor u (.join b n lt rt) (Alloc.start l) {h with q:=qs} := by
  have st := done.state (.inr (.inr (by omega)))
  have pop : poppedHalf (true,h) = {h with q:=qs} := by simp [poppedHalf,q]
  rw [waiting,Physical,pop] at st
  have c : Search.Replay.Cursor b lt rt es true h := done.cursor
  have ord := c.order
  rw [q] at ord
  exact ⟨⟨site,st.1.toStatic,st.2.1.count,st.2.1.tables,st.2.1.recorded,
    st.2.2.1,st.2.2.2,ord.pop 0,c.x,c.y,c.left,c.right⟩,st.2.1.cursor⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open S2769 (tryM lastM restU fullU)
variable {c : Ctx}
theorem rootAsk (c : Ctx) (pos : Pos) (l k i : ℕ) (hk : k < ht l) :
    (up c pos l).ask k i = c.ask k i := by
  funext n x y
  simp only [up,if_neg hk.ne]

theorem rootNext (c : Ctx) (pos : Pos) (l : ℕ) (tr : Tr) (k i : ℕ) (hk : k < ht l) :
    nextM (up c pos l) tr k i = nextM c tr k i := by
  induction tr generalizing k i with
  | tip n =>
    funext st
    cases st <;> simp only [nextM,rootAsk c pos l k i hk,show (up c pos l).lv = c.lv from rfl]
  | join b n lt rt il ir =>
    funext st
    cases st <;> simp only [nextM,rootAsk c pos l k i hk,il (k-1) (2*i) (by omega),
      ir (k-1) (2*i+1) (by omega)]

theorem rootAdd (c : Ctx) (pos : Pos) (l k i : ℕ) (hk : k < ht l) :
    S2769.addM (up c pos l) k i = S2769.addM c k i := by
  funext ps
  induction ps with
  | nil => funext es;rw [S2769.addM,S2769.addM]
  | cons p ps ih =>
    funext es
    rw [S2769.addM,S2769.addM,rootAsk _ _ _ _ _ hk,ih]

theorem rootBatch (c : Ctx) (pos : Pos) (l : ℕ) (tr : Tr) (k i : ℕ) (hk : k < ht l) :
    batchM (up c pos l) tr k i = batchM c tr k i := by
  induction tr generalizing k i with
  | tip n =>
    funext st
    cases st <;> simp only [batchM,rootAsk c pos l k i hk,show (up c pos l).lv = c.lv from rfl]
  | join b n lt rt il ir =>
    funext st
    cases st <;> simp only [batchM,rootAdd c pos l k i hk,il (k-1) (2*i) (by omega),
      ir (k-1) (2*i+1) (by omega)]

structure Config where
  pos : Pos
  l : ℕ
  target : ℕ
  input : List Node
  b : ℕ
  n : ℕ
  lt : Tr
  rt : Tr

namespace Config
variable (g : Config)
def ctx := context g.pos g.l g.input
def higher := up g.ctx g.pos g.l
def test := judge (g.l+1) g.target
def finish := restU g.higher g.test g.b g.n g.lt g.rt (ht g.l)
def run := tryM g.higher g.test g.finish g.b g.lt g.rt (ht g.l)
def take (remain j : ℕ) (p : VT × VT) (h : Half) (x : BitVec 256) :=
  if g.test x then pure (some p) else if g.test.stop j x then pure none
  else g.run remain (g.test.left j x) h
def offer (remain j : ℕ) (p : VT × VT) (h : Half) :=
  ask (HT.wordBlock g.pos (g.l+1) 0 (nodes p)) >>= g.take remain j p h
def next (remain j : ℕ) (z : Bool × Half) :=
  match z.2.q with
  | [] => g.finish j z.2
  | p::q => g.offer remain j p {z.2 with q := q}
def seek (h : Half) := solve g.ctx (ht g.l) 0 g.b g.lt g.rt h

theorem initial (shape : treeShape g.l = .join g.b g.n g.lt g.rt) :
    fullU g.higher g.test (treeShape g.l) (ht g.l) =
    g.run g.n S2795.SKIP_K ⟨St.init g.lt,St.init g.rt,[],[],[]⟩ := by
  rw [shape,fullU,S2769.searchU]
  rfl

theorem depth (hl : g.l < 3) : ht g.l - 1 < ht g.l := by
  generalize g.l = l at *
  interval_cases l <;> decide

theorem query (x y : VT) :
    S2795.Scheme.hQuery (g.higher.ask (ht g.l) 0 0 x.val y.val) =
      ask (HT.wordBlock g.pos (g.l+1) 0 (nodes (x,y))) := by
  simp only [higher,up,if_true]
  rfl

theorem run_next (hl : g.l < 3) :
    g.run (n+1) j h = g.seek h >>= g.next n j := by
  rw [run,S2769.tryM,seek,solve,higher,rootNext _ _ _ _ _ _ (g.depth hl),rootNext _ _ _ _ _ _ (g.depth hl)]
  apply congrArg (fun f => Bind.bind _ f)
  funext z
  dsimp only [next]
  cases z.2.q with
  | nil => rfl
  | cons p q =>
    rcases p with ⟨x,y⟩
    simp only [offer,up,if_true]
    rfl

theorem run_queued (hl : g.l < 3) (hq : h.q = p :: qs) :
    g.run (n+1) j h = g.offer n j p {h with q:=qs} := by
  rw [g.run_next hl,seek,solve,fillReady (by rw [hq];simp),pure_bind]
  simp only [next,hq]

theorem run_none : g.run 0 j h = pure none := by rw [run,S2769.tryM]

theorem finish_clean (hl : g.l < 3) (clean : h.l.clean = true ∧ h.r.clean = true) :
    g.finish j h = (do
      let L ← batchM g.ctx g.lt (ht g.l-1) 0 h.l
      let R ← batchM g.ctx g.rt (ht g.l-1) 1 h.r
      lastM g.higher g.test (ht g.l) j (((S2769.pairs g.b L.2 R.2).filter (S2769.newPair h)).take
        (g.n - (S2769.pairs g.b h.xs h.ys).length))) := by
  rw [finish,restU,if_pos (by simp [clean]),higher,rootBatch _ _ _ _ _ _ (g.depth hl),
    rootBatch _ _ _ _ _ _ (g.depth hl)]
theorem finish_dirty (dirty : ¬(h.l.clean = true ∧ h.r.clean = true)) : g.finish j h = pure none := by
  rw [finish,restU,if_neg (by simpa only [Bool.and_eq_true] using dirty)]

end Config

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open Search.Replay (keys newRight newLeft add_left add_right)
open S2769 (pairs)
open ShrincsGolfCandidate.Match (disc)

theorem pairs_add_left (b : ℕ) (x : VT) (xs ys : List VT) :
    (pairs b (xs++[x]) ys).length =
    (pairs b xs ys).length + (keys (newLeft b x ys)).length := by
  simp [pairs,keys,newLeft]

theorem pairs_add_right (b : ℕ) (y : VT) (xs ys : List VT) :
    (pairs b xs (ys++[y])).length =
    (pairs b xs ys).length + (keys (newRight b xs y)).length := by
  induction xs with
  | nil => simp [pairs,newRight,keys]
  | cons x xs ih =>
    simp only [pairs,keys,newRight,List.length_map] at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih]
    simp only [List.filter_append,List.filter_cons,List.filter_nil,List.length_append]
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem last_split {α : Type} {xs : List α} (h : xs.length ≠ 0) : ∃ ys y, xs = ys ++ [y] := by
  generalize e : xs.reverse = vs
  have rev : vs.reverse = xs := by rw [← e,List.reverse_reverse]
  cases vs with
  | nil => simp at rev; exact (h (by rw [rev];rfl)).elim
  | cons y ys => exact ⟨ys.reverse,y,by simpa using rev.symm⟩

theorem count_pairs (b : ℕ) (xs ys : List VT)
    (bal : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    (disc (S2769.agree b) (Search.Replay.values xs) (Search.Replay.values ys)
      (xs.length+ys.length)).length = (pairs b xs ys).length := by
  generalize hs : xs.length + ys.length = m
  induction m generalizing xs ys with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hx,hy];rfl
  | succ m ih =>
  rw [← hs]
  by_cases h : xs.length = 0
  · have g : ys.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp h,List.length_eq_zero_iff.mp g]
    rfl
  rcases bal with eq|eq
  · obtain ⟨zs,y,rfl⟩ := last_split (xs:=ys) (by omega)
    simp only [List.length_append,List.length_nil,List.length_cons] at eq
    rw [add_right _ _ _ _ eq,pairs_add_right,List.length_append,show xs.length+zs.length = m by simp at hs;omega,ih xs zs (.inr eq) (by simp at hs;omega)]
  · obtain ⟨zs,x,rfl⟩ := last_split h
    simp only [List.length_append,List.length_nil,List.length_cons] at eq
    have same : zs.length = ys.length := by omega
    rw [add_left _ _ _ _ same,pairs_add_left,List.length_append,show zs.length+ys.length = m by simp at hs;omega,ih zs ys (.inl same) (by simp at hs;omega)]


theorem offered_count (c : Search.Replay.Cursor b lt rt es false h) (q : h.q = []) :
    (pairs b h.xs h.ys).length = es.length := by
  rw [← count_pairs _ _ _ c.order.balance,← c.order.log,q]
  simp [keys]

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}


def leadBootCode : List (BitVec 32) := [
  0xfff00593#32, 0x0205da93#32, 0x00010b37#32, 0xfffb0b1b#32,
  0x00affbb7#32, 0x001cec37#32, 0x00300c93#32, 0x00323d37#32,
  0xd90d0d13#32, 0x00058337#32, 0x62030313#32, 0x000593b7#32,
  0xff038393#32, 0x00fff9b7#32, 0x30098993#32, 0x00286e37#32,
  0x180e0e13#32, 0xf3543423#32]
shrincs_block leadBootRun := symRun {noAlias := true} leadBootCode 0x26f4#64 18
theorem leadBoot_at : CodeAt signImage 0x26f4#64 leadBootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def peekHeadCode : List (BitVec 32) := [
  0x0b092483#32]
theorem peekHead_at : CodeAt signImage 0x2990#64 peekHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem peekHead_fetch (s : MachineState) (h : s.pc = 0x2990) :
    fetch signImage s = some (.base (.LW .x9 .x18 176)) := by
  rw [CodeAt.fetch_at peekHead_at 0 0x0b092483#32 rfl s h];rfl

def peekTestCode : List (BitVec 32) := [
  0x28048a63#32]
shrincs_block peekTestRun := symRun {noAlias := true} peekTestCode 0x2994#64 1
theorem peekTest_at : CodeAt signImage 0x2994#64 peekTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def peekXCode : List (BitVec 32) := [
  0x0b893d83#32]
shrincs_block peekXRun := symRun {noAlias := true} peekXCode 0x2998#64 1
theorem peekX_at : CodeAt signImage 0x2998#64 peekXCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def parityCode : List (BitVec 32) := [
  0x0a093583#32, 0x0015f693#32, 0x000d8593#32, 0x00048613#32,
  0x00068663#32]
shrincs_block parityRun := symRun {noAlias := true} parityCode 0x299c#64 5
theorem parity_at : CodeAt signImage 0x299c#64 parityCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def swapXYCode : List (BitVec 32) := [
  0x00048593#32, 0x000d8613#32]
shrincs_block swapXYRun := symRun {noAlias := true} swapXYCode 0x29b0#64 2
theorem swapXY_at : CodeAt signImage 0x29b0#64 swapXYCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def followCode : List (BitVec 32) := [
  0x02049493#32, 0x01e4d493#32, 0x009e04b3#32]
shrincs_block followRun := symRun {noAlias := true} followCode 0x2c14#64 3
theorem follow_at : CodeAt signImage 0x2c14#64 followCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def followReadCode : List (BitVec 32) := [
  0x0004a483#32]
theorem followRead_at : CodeAt signImage 0x2c20#64 followReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem followRead_fetch (s : MachineState) (h : s.pc = 0x2c20) :
    fetch signImage s = some (.base (.LW .x9 .x9 0)) := by
  rw [CodeAt.fetch_at followRead_at 0 0x0004a483#32 rfl s h];rfl

def followTestCode : List (BitVec 32) := [
  0xd6049ce3#32]
shrincs_block followTestRun := symRun {noAlias := true} followTestCode 0x2c24#64 1
theorem followTest_at : CodeAt signImage 0x2c24#64 followTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def moreCallCode : List (BitVec 32) := [
  0x0a093823#32, 0x00100513#32, 0x00001097#32, 0x084080e7#32]
shrincs_block moreCallRun := symRun {noAlias := true} moreCallCode 0x2c28#64 4
theorem moreCall_at : CodeAt signImage 0x2c28#64 moreCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def moreBackCode : List (BitVec 32) := [
  0x00286e37#32, 0x180e0e13#32, 0x000593b7#32, 0xff038393#32,
  0x00058337#32, 0x62030313#32, 0xf2843a83#32, 0x015575b3#32,
  0xae0592e3#32]
shrincs_block moreBackRun := symRun {noAlias := true} moreBackCode 0x2c38#64 9
theorem moreBack_at : CodeAt signImage 0x2c38#64 moreBackCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def peekTwinCode : List (BitVec 32) := [
  0x001ce537#32]
shrincs_block peekTwinRun := symRun {noAlias := true} peekTwinCode 0x2c68#64 1
theorem peekTwin_at : CodeAt signImage 0x2c68#64 peekTwinCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def readTwinCode : List (BitVec 32) := [
  0xd6854503#32]
theorem readTwin_at : CodeAt signImage 0x2c6c#64 readTwinCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem readTwin_fetch (s : MachineState) (h : s.pc = 0x2c6c) :
    fetch signImage s = some (.base (.LBU .x10 .x10 0xd68)) := by
  rw [CodeAt.fetch_at readTwin_at 0 0xd6854503#32 rfl s h];rfl

def testTwinCode : List (BitVec 32) := [
  0x00157513#32, 0x00050c63#32]
shrincs_block testTwinRun := symRun {noAlias := true} testTwinCode 0x2c70#64 2
theorem testTwin_at : CodeAt signImage 0x2c70#64 testTwinCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def rootFailCode : List (BitVec 32) := [
  0x00000513#32, 0x0540006f#32]
shrincs_block rootFailRun := symRun {noAlias := true} rootFailCode 0x2c78#64 2
theorem rootFail_at : CodeAt signImage 0x2c78#64 rootFailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def emptyQueueCode : List (BitVec 32) := [
  0xffda8a93#32, 0x001ab513#32, 0x0480006f#32]
shrincs_block emptyQueueRun := symRun {noAlias := true} emptyQueueCode 0x2c80#64 3
theorem emptyQueue_at : CodeAt signImage 0x2c80#64 emptyQueueCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def rootWinCode : List (BitVec 32) := [
  0x00100513#32]
shrincs_block rootWinRun := symRun {noAlias := true} rootWinCode 0x2ccc#64 1
theorem rootWin_at : CodeAt signImage 0x2ccc#64 rootWinCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}

structure Valid (g : Config) : Prop where
  hl : g.l < 3
  bound : g.target < 2^64
  shape : treeShape g.l = .join g.b g.n g.lt g.rt
  cap : g.n < 2^64

structure Input (s : MachineState) (g : Config) : Prop extends Valid g where
  entry : TreeInit.Entry s g.l
  tree : s.getMem (addr (364528+8*g.l)) = addr (HT.tree g.pos g.l)
  leaves : SignerInsert.Leaves s g.input
  size : g.input.length = N g.l
  target : s.getMem 11529632 = addr g.target
  book : Signer.Init.Books s
  leaf : (s.getMem (addr (362016+8*(g.l+1)))).toNat = HT.leaf g.pos (g.l+1)
  next : (s.getMem (addr (364528+8*(g.l+1)))).toNat = HT.tree g.pos (g.l+1)

/-- Locations in the signer's caller and in the global tables. -/
def Payload (q : Word) := (q.toNat < 1891664 ∧ NotDigits q) ∨
  (11529632 ≤ q.toNat ∧ q.toNat < 12022128) ∨ (12710128 ≤ q.toNat ∧ q.toNat < 12859520)

theorem payload_pin {q : Word} (ok : Payload q) : SearchPin q := by
  unfold Payload at ok;unfold SearchPin;omega

theorem payload_safe {q : Word} (ok : Payload q) : Safe q := by
  unfold Payload NotDigits at ok;unfold Safe;omega

structure Shield (s u : MachineState) (g : Config) : Prop where
  low : ∀ q, Payload q → u.getMem q = s.getMem q
  high : ∀ q : Word, 16769088 ≤ q.toNat → u.getMem q = s.getMem q
  saved : TreeInit.Saved s u g.l
  level : u.getMem 1891664 = addr g.l

structure Protected (s u : MachineState) (g : Config) : Prop extends Shield s u g where
  localLevel : u.getMem 16768880 = addr g.l
  empty : ∀ {tree : Tr} {a : Args}, Site g.l tree a → EmptyCounts u a.t

theorem stack_of_lower (hl : l < 3) : TreeInit.stackAt l 0 = 16768864 := by
  unfold TreeInit.stackAt;rw [if_neg (by omega)]

theorem frame_of_lower (hl : l < 3) (hj : j ≤ 28) :
    (searchSlot l j).toNat = 16768864+8*j := by rw [frame_nat l hj,stack_of_lower hl]

theorem Protected.start (hl : g.l < 3) (h : AtFill s u g.l) : Protected s u g := by
  refine ⟨⟨?_,?_,h.saved,h.level⟩,?_,fun site => allocated_zeros h site⟩
  · intro q w
    rcases w with ⟨a,_⟩|x|x
    · exact h.outer q (.inl a)
    · exact h.middle q (by omega) (by omega)
    · exact h.middle q (by omega) (by omega)
  · intro q ge
    exact h.outer q (.inr (by rw [stack_of_lower hl];exact ge))
  · have eq : searchSlot g.l 2 = 16768880 := by
      rw [BitVec.toNat_eq,frame_of_lower hl (by decide)];rfl
    rw [← eq];exact h.localLevel

theorem Shield.move (a : Shield s u g) (hl : g.l < 3)
    (low : ∀ q, Payload q → v.getMem q = u.getMem q)
    (lvl : v.getMem 1891664 = u.getMem 1891664)
    (high : ∀ q : Word, 16768984 ≤ q.toNat → v.getMem q = u.getMem q) :
    Shield s v g := by
  refine ⟨fun q e => (low _ e).trans (a.low q e),fun q e => (high _ (by omega)).trans (a.high q e),
    ?_,lvl.trans a.level⟩
  exact fun j lo hi => (high _ (by rw [frame_of_lower hl (by omega)];omega)).trans (a.saved j lo hi)

theorem Shield.tables (p : Shield s u g) (a : Input s g) : TreeInit.TablesOK u :=
  fun q h => (p.high _ (by omega)).trans (a.entry.tables q h)

theorem Shield.books (p : Shield s u g) (a : Input s g) : Signer.Init.Books u :=
  a.book.keep (fun q lo hi => p.low q (.inr (.inl ⟨by omega,hi⟩)))

theorem Shield.buffer (p : Shield s u g) (a : Input s g) : Buffer u g.l g.input := by
  refine ⟨a.size,?_,(p.tables a).readDepth (by have := a.hl;omega)⟩
  intro j hj
  have := (SignerInsert.depthFacts (l:=g.l) (by have := a.hl;omega)).2.2
  have := a.size
  rw [SignerInsert.nodeAt,p.low _ (by unfold Payload NotDigits addr SignerInsert.leafSlot
                                      rw [BitVec.toNat_ofNat];omega),
    p.low _ (by unfold Payload NotDigits addr SignerInsert.leafSlot
                rw [BitVec.toNat_ofNat];omega)]
  exact a.leaves j hj

theorem Protected.same {ar : Area} (a : Protected s u g) (hl : g.l < 3)
    (low : ∀ q, Payload q → v.getMem q = u.getMem q)
    (pres : Same u v ar)
    (high : ∀ q : Word, q = 16768880 ∨ 16768984 ≤ q.toNat → v.getMem q = u.getMem q) :
    Protected s v g :=
  ⟨a.toShield.move hl low (pres.globals _ (by decide)) (fun q h => high q (.inr h)),
    (high _ (.inl rfl)).trans a.localLevel,fun site => (a.empty site).move site.high pres⟩

theorem Protected.hold (a : Protected s u g) (hl : g.l < 3) (m : Hold u v)
    (high : ∀ q : Word, q = 16768880 ∨ 16768984 ≤ q.toNat → v.getMem q = u.getMem q) :
    Protected s v g := a.same hl (fun _ h => m.safe _ (payload_safe h)) m.same high

theorem Protected.fill (a : Protected s u g) (hl : g.l < 3)
    (e : Ended u 16768752 (Done g.lt g.rt (remain g.pos g.l g.b g.n g.lt g.rt u es)) v z r) :
    Protected s v g := by
  have p := e.post.1.writes
  refine a.same hl (fun q h => p.pins ?_ q (payload_pin h)) p ?_
  · change ¬ Below 1 0;intro w;have := w.le;omega
  · rintro q (rfl|h)
    · exact e.keep _ (by decide)
    · exact e.keep _ (by omega)

theorem clean_high (o : Signer.Offer.Site) {q : Word} (m : 16768984 ≤ q.toNat) : Clean o q := by
  refine ⟨.inr ?_,.inr ?_,.inr (by omega),?_,?_,?_⟩
  · exact le_trans (by cases o <;> decide) m
  · exact le_trans (by cases o <;> decide) m
  all_goals intro eq;subst q;exact absurd m (by decide)

theorem clean_low (late : o ≠ .late) {q : Word}
    (lo : 16768864 ≤ q.toNat) (hi : q.toNat < 16768888) : Clean o q := by
  refine ⟨.inl ?_,.inr ?_,.inr (by omega),?_,?_,?_⟩
  · exact lt_of_lt_of_le hi (by cases o <;> first | decide | contradiction)
  · exact le_trans (by cases o <;> decide) lo
  all_goals intro eq;subst q;exact absurd lo (by decide)

theorem Protected.offer (a : Protected s u g) (hl : g.l < 3) (late : o ≠ .late)
    (z : Outcome u o g.l n j g.target i d v x) : Protected s v g := by
  refine a.hold hl (holdOffer z) ?_
  rintro q (rfl|h)
  · exact z.keep _ (clean_low late (by decide) (by decide))
  · exact z.keep _ (clean_high o h)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}

structure Counts (u : MachineState) (n k : ℕ) : Prop where
  count : u.getMem 2646392 = addr n
  skip : u.getMem 2531696 = addr k
  small : k < 2^64

structure SavedState (s u : MachineState) (g : Config) (n k : ℕ) : Prop
    extends Protected s u g, Counts u n k where
  clean : dirty u = 0

structure Core (u : MachineState) : Prop where
  sp : u.getReg .x2 = 16768864
  fp : u.getReg .x8 = 16769088
  table : u.getReg .x18 = 2531704
  counter : u.getReg .x20 = 2646016

structure Constants (u : MachineState) : Prop where
  bound : u.getReg .x19 = 16773888
  low : u.getReg .x22 = 65535
  gbest : u.getReg .x23 = 11530240
  level : u.getReg .x24 = 1892352
  three : u.getReg .x25 = 3
  vals : u.getReg .x26 = 3288464
  mask : u.getMem 16768872 = 0xffffffff

structure Stable (u : MachineState) : Prop extends Core u, Constants u where
  leaf : u.getReg .x6 = 362016
  tree : u.getReg .x7 = 364528
  linked : u.getReg .x28 = 2646400

def Link (pc : Word) (u : MachineState) := pc = 0x26ec ∨ (pc = 0x2c38 ∧ Constants u)

structure First (s u : MachineState) (g : Config) (n k : ℕ) : Prop
    extends SavedState s u g n k, Core u where
  request : Request u 16768752 1
  link : Link (u.getReg .x1) u

theorem Counts.after (z : Outcome u o g.l n k g.target a d v x) (h : Counts u (n+1) k)
    (bad : g.test.ok x = false) (more : g.test.stop k x = false) :
    Counts v n (g.test.left k x) := by
  refine ⟨z.count,(z.retry bad more).1,?_⟩
  have := h.small
  unfold S2769.Judge.left
  split <;> omega

theorem SavedState.after (z : Outcome u o g.l n k g.target a d v x) (h : SavedState s u g (n+1) k)
    (hl : g.l < 3) (site : o ≠ .late)
    (bad : g.test.ok x = false) (more : g.test.stop k x = false) :
    SavedState s v g n (g.test.left k x) :=
  ⟨h.toProtected.offer hl site z,Counts.after z h.toCounts bad more,(holdOffer z).dirty.trans h.clean⟩

theorem SavedState.same (h : SavedState s u g n k) (hl : g.l < 3) (mem : v.mem = u.mem) :
    SavedState s v g n k :=
  ⟨h.toProtected.hold hl (Hold.ofMem mem) (fun _ _ => congrFun mem _),
    ⟨(congrFun mem _).trans h.count,(congrFun mem _).trans h.skip,h.small⟩,
    (Hold.ofMem mem).dirty.trans h.clean⟩

theorem Stable.after (z : Outcome u o g.l n k g.target a d v x) (h : Stable u)
    (site : o ≠ .late) (bad : g.test.ok x = false) (more : g.test.stop k x = false) :
    Stable v := by
  have roots := (z.retry bad more).2.1
  have keep (r : Reg) (h : r ∈ FtsVerify.preserved ∧ r ≠ .x1 ∧
      r ≠ Signer.Offer.Site.lead.active ∧ r ≠ Signer.Offer.Site.drain.active) :
      v.getReg r = u.getReg r := by
    apply z.regs r h.1 h.2.1
    cases o
    · exact h.2.2.1
    · exact h.2.2.2
    · contradiction
  exact ⟨⟨(keep _ (by decide)).trans h.sp,(keep _ (by decide)).trans h.fp,
      (keep _ (by decide)).trans h.table,(keep _ (by decide)).trans h.counter⟩,
    ⟨(keep _ (by decide)).trans h.bound,(keep _ (by decide)).trans h.low,
      (keep _ (by decide)).trans h.gbest,(keep _ (by decide)).trans h.level,
      (keep _ (by decide)).trans h.three,(keep _ (by decide)).trans h.vals,
      (z.keep _ (clean_low site (by decide) (by decide))).trans h.mask⟩,
    roots.leaf site,roots.tree site,roots.link site⟩

def AtPair (o : Signer.Offer.Site) (u : MachineState) (n a d : ℕ) :=
  (o = .lead → u.getReg .x10 = packed a d ∧ u.getReg .x21 = 0xffffffff#64) ∧
  (o = .drain → u.getReg .x12 = addr a ∧ u.getReg .x11 = addr d ∧ u.getReg .x10 = addr (n+1))

theorem Shield.args (h : Shield s u g) (src : Input s g) (cnt : Counts u (n+1) k)
    (room : n+1 ≤ g.n) (site : o ≠ .late) (reg : Stable u)
    (pc : u.pc = o.start) (ids : AtPair o u n a d)
    (ra : Record u 2 a p.1) (rd : Record u 3 d p.2) :
    Signer.Offer.Args u o g.pos g.l n k g.target a d (nodes p) := by
  have co : Signer.Offer.Common u o :=
    ⟨by rw [Signer.Offer.Site.fp,if_neg site];exact reg.fp,fun _ => reg.bound,
      fun _ => reg.low,fun _ => reg.leaf,fun _ => reg.tree,fun _ => reg.vals⟩
  have start : Signer.Offer.Start u o g.l n a d :=
    ⟨co,pc,fun _ => reg.counter,fun _ => reg.gbest,fun _ => reg.level,fun _ => reg.three,
      ids.1,ids.2,fun e => (site e).elim,h.level,cnt.count⟩
  refine ⟨start,by rw [Signer.Offer.Site.sp,if_neg site];exact reg.sp,fun _ => reg.linked,src.hl,
    ra.bound.2,rd.bound.2,room.trans_lt src.cap,cnt.skip,cnt.small,
    (h.low _ (by unfold Payload NotDigits;decide)).trans src.target,src.bound,
    ⟨ra.value,rd.value,?_,?_⟩,h.books src,h.tables src⟩
  · have := src.hl
    rw [h.low _ (by unfold Payload NotDigits addr;rw [BitVec.toNat_ofNat];omega)]
    exact src.leaf
  · have := src.hl
    rw [h.low _ (by unfold Payload NotDigits addr;rw [BitVec.toNat_ofNat];omega)]
    exact src.next

structure Back (s u : MachineState) (g : Config) (n k : ℕ) : Prop
    extends Protected s u g, Counts u n k, Core u where
  link : Link u.pc u

theorem First.back (h : First s u g n k) (hl : g.l < 3)
    (e : Ended u 16768752 (Done g.lt g.rt (remain g.pos g.l g.b g.n g.lt g.rt u es)) v z r) :
    Back s v g n k := by
  have hold := e.post.1.writes.pins (by change ¬ Below 1 0;intro w;have := w.le;omega)
  refine ⟨h.toProtected.fill hl e,
    ⟨(hold _ (by unfold SearchPin;decide)).trans h.count,
     (hold _ (by unfold SearchPin;decide)).trans h.skip,h.small⟩,
    ⟨(e.regs _ (by decide)).trans h.sp,(e.regs _ (by decide)).trans h.fp,
     (e.regs _ (by decide)).trans h.table,(e.regs _ (by decide)).trans h.counter⟩,?_⟩
  rw [e.pc]
  rcases h.link with a|⟨a,c⟩
  · rw [a];exact .inl rfl
  · rw [a]
    exact .inr ⟨rfl,⟨(e.regs _ (by decide)).trans c.bound,(e.regs _ (by decide)).trans c.low,
      (e.regs _ (by decide)).trans c.gbest,(e.regs _ (by decide)).trans c.level,
      (e.regs _ (by decide)).trans c.three,(e.regs _ (by decide)).trans c.vals,
      (e.keep _ (by decide)).trans c.mask⟩⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open TreeInit.TopBatch (tested actual mTestRun mTest_at signed_eq_zero)

theorem checkRoot (pc : u.pc = 0x26ec) :
    Steps signImage u 2 2 (tested u) ∧
    (tested u).pc = if actual u = 0 then 0x2c5c else 0x26f4 := by
  refine ⟨symRun_sound mTestRun mTest_at _ pc (by trivial),?_⟩
  have eq (x : Word) : (wordResult WordOp.add (x.truncate 32) (BitVec.truncate 32 0#64)).signExtend 64 =
      0#64 ↔ x.toNat % 2^32 = 0 := by
    rw [signed_eq_zero]
    change x.truncate 32 + 0#32 = 0 ↔ _
    rw [BitVec.add_zero,BitVec.toNat_eq,BitVec.truncate,BitVec.toNat_setWidth]
    rfl
  simp only [tested,Result.toState,SymState.toState_pc,mTestRun.res,E.eval,BinOp.eval,
    CmpOp.eval,beq_iff_eq,actual,eq]
  rfl

def boot (u : MachineState) := leadBootRun.res.toState (tested u)
def recheck (u : MachineState) := moreBackRun.res.toState u

theorem boot_eq (core : Core u) (q : Word) :
    (boot u).getMem q = if q = 16768872 then 4294967295 else u.getMem q := by
  have fp : (tested u).getReg .x8 = 16769088 := core.fp
  simp only [boot,Result.toState,SymState.toState_getMem,leadBootRun.res,memEval,Addr.eval,
    E.eval,fp]
  rfl

theorem run_boot (core : Core u) (start : u.pc = 0x26ec) (yes : actual u ≠ 0) :
    Steps signImage u 20 20 (boot u) ∧ (boot u).pc = 0x273c ∧ Stable (boot u) ∧
    (boot u).getReg .x10 = u.getReg .x10 ∧ (boot u).getReg .x21 = 0xffffffff := by
  obtain ⟨st,pc⟩ := checkRoot start
  have fp : (tested u).getReg .x8 = 16769088 := core.fp
  have o : leadBootRun.res.obligs (tested u) := by
    simp only [Result.obligs,leadBootRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp];decide
  exact ⟨st.trans (symRun_sound leadBootRun leadBoot_at _ (pc.trans (if_neg yes)) o),
    rfl,⟨⟨core.sp,core.fp,core.table,core.counter⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,
    (boot_eq core _).trans (if_pos rfl)⟩,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem recheck_run (core : Core u) (start : u.pc = 0x2c38) (c : Constants u) :
    Steps signImage u 9 9 (recheck u) ∧
    (recheck u).pc = (if actual u = 0 then 0x2c5c else 0x273c) ∧ Stable (recheck u) ∧
    (recheck u).getReg .x10 = u.getReg .x10 ∧ (recheck u).getReg .x21 = 0xffffffff := by
  have o : moreBackRun.res.obligs u := by
    simp only [Result.obligs,moreBackRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,core.fp];decide
  have mask : u.getMem (16769088+18446744073709551400#64) = 0xffffffff#64 := c.mask
  refine ⟨symRun_sound moreBackRun moreBack_at _ start o,?_,
    ⟨⟨core.sp,core.fp,core.table,core.counter⟩,⟨c.bound,c.low,c.gbest,c.level,c.three,c.vals,c.mask⟩,
      rfl,rfl,rfl⟩,rfl,?_⟩
  · have eq (x : Word) : x &&& 0xffffffff#64 = 0#64 ↔ x.toNat%2^32 = 0 := by
      rw [BitVec.toNat_eq,BitVec.toNat_and,show (0xffffffff#64).toNat = 2^32-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      rfl
    simp only [recheck,Result.toState,SymState.toState_pc,moreBackRun.res,E.eval,BinOp.eval,
      CmpOp.eval,core.fp,mask,bne_iff_ne,ne_eq,eq]
    split <;> rename_i h
    · rw [if_neg (show actual u ≠ 0 from h)];rfl
    · rw [if_pos (show actual u = 0 from not_not.mp h)];rfl
  · simp only [recheck,Result.toState,SymState.toState_getReg,moreBackRun.res,RegFile.get,
      E.eval,BinOp.eval,core.fp,mask]
    rfl

theorem Back.yes (back : Back s u g n k) (yes : actual u ≠ 0) :
    ∃ v i, Steps signImage u i i v ∧ i ≤ 20 ∧ v.pc = 0x273c ∧ Stable v ∧
      v.getReg .x10 = u.getReg .x10 ∧ v.getReg .x21 = 0xffffffff ∧
      (∀ q, q ≠ (16768872:Word) → v.getMem q = u.getMem q) := by
  rcases back.link with a | ⟨a,c⟩
  · obtain ⟨st,pc,r,x,y⟩ := run_boot back.toCore a yes
    exact ⟨_,_,st,le_rfl,pc,r,x,y,fun q e => (boot_eq back.toCore q).trans (if_neg e)⟩
  · obtain ⟨st,pc,r,x,y⟩ := recheck_run back.toCore a c
    exact ⟨_,_,st,by decide,pc.trans (if_neg yes),r,x,y,fun _ _ => rfl⟩

theorem Back.no (back : Back s u g n k) (no : actual u = 0) :
    ∃ v i, Steps signImage u i i v ∧ i ≤ 9 ∧ v.pc = 0x2c5c ∧ Core v ∧ v.mem = u.mem := by
  rcases back.link with a | ⟨a,c⟩
  · have st := checkRoot a
    exact ⟨_,_,st.1,by decide,st.2.trans (if_pos no),⟨back.sp,back.fp,back.table,back.counter⟩,rfl⟩
  · obtain ⟨st,pc,r,-,-⟩ := recheck_run back.toCore a c
    exact ⟨_,_,st,le_rfl,pc.trans (if_pos no),r.toCore,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}

open TreeInit.Batch (idSign32 idSigned idNonzero)
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}

theorem lw_head (pc : u.pc = 0x2990) (tab : u.getReg .x18 = 2531704)
    (head : u.getMem (field 1 8) = addr i) (hi : i < 160000) :
    Steps signImage u 1 1 ((u.setReg .x9 (addr i)).setPC (u.pc+4#64)) := by
  have read : u.getWord32 (2531704 + signExtend12 176) = (addr i).truncate 32 := by
    unfold MachineState.getWord32
    rw [show alignToDword (2531704 + signExtend12 176) = field 1 8 from rfl,head]
    rfl
  have ok : accessValid (2531704 + signExtend12 176) 4 = true := by decide
  have ho : ordinaryStep u (.base (.LW .x9 .x18 176)) =
      some ((u.setReg .x9 (addr i)).setPC (u.pc+4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,tab,ok,read,idSigned hi]
    rfl
  exact Steps.step (peekHead_fetch u pc) ho (Steps.refl _)

theorem follow_ptr (hy : y < 160000) :
    (2646400 : Word) + ((addr y <<< 32) >>> 30) = Search.ptr32 nextBase y := by
  have e : (addr y <<< 32) >>> 30 = addr (4*y) := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  rw [e,show (2646400 : Word) = addr nextBase from rfl,Walk.plus];rfl

structure Point (s v : MachineState) (ids : List ℕ) (off : ℕ) : Prop where
  mem : v.mem = s.mem
  unchanged : RegsPreserved [.x9,.x27] s v
  empty : ids = [] → v.pc = 0x2c28
  ready : ids ≠ [] → v.pc = 0x299c ∧ v.getReg .x9 = addr (headId ids) ∧ v.getReg .x27 = addr off

theorem pickHead (pc : u.pc = 0x2990) (reg : Stable u) (links : Links u nextBase ids)
    (head : u.getMem (field 1 8) = addr (headId ids))
    (last : ids ≠ [] → u.getMem (field 1 9) = addr off) :
    ∃ v i, Steps signImage u i i v ∧ i ≤ 3 ∧ Point u v ids off := by
  let t := (u.setReg .x9 (addr (headId ids))).setPC (u.pc+4#64)
  have hi := Search.head_bounded links
  have st : Steps signImage u 1 1 t := lw_head pc reg.table head hi
  have pt : t.pc = 0x2994 := by change u.pc+4#64 = _;rw [pc];rfl
  let v := peekTestRun.res.toState t
  have test : Steps signImage t 1 1 v := symRun_sound peekTestRun peekTest_at _ pt (by trivial)
  have eq : v.pc = if ids = [] then 0x2c28 else 0x2998 := by
    have rv : t.getReg .x9 = addr (headId ids) := rfl
    simp only [v,Result.toState,SymState.toState_pc,peekTestRun.res,E.eval,CmpOp.eval,rv,
      beq_iff_eq,idNonzero hi,Search.zero_head links]
    rfl
  have init : RegsPreserved [.x9,.x27] u v := by
    intro i ne;revert ne;cases i <;> first | exact fun _ => rfl | exact fun e => absurd (by decide) e
  by_cases e : ids = []
  · exact ⟨_,_,st.trans test,by decide,rfl,init,fun _ => eq.trans (if_pos e),fun no => (no e).elim⟩
  · let w := peekXRun.res.toState v
    have tab : v.getReg .x18 = 2531704 := reg.table
    have ptr : v.getMem (2531704+184#64) = addr off := last e
    have ho : peekXRun.res.obligs v := by
      simp only [Result.obligs,peekXRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,tab];decide
    have step : Steps signImage v 1 1 w := symRun_sound peekXRun peekX_at _ (eq.trans (if_neg e)) ho
    refine ⟨_,_,(st.trans test).trans step,le_rfl,rfl,?_,fun x => (e x).elim,fun _ => ⟨rfl,rfl,?_⟩⟩
    · intro i ne
      refine Eq.trans ?_ (init i ne)
      revert ne;cases i <;> first | exact fun _ => rfl | exact fun e => absurd (by decide) e
    · simp only [w,Result.toState,SymState.toState_getReg,peekXRun.res,RegFile.get,E.eval,BinOp.eval,tab]
      exact ptr

theorem pickNext (pc : u.pc = 0x2c14) (reg : Stable u) (links : Links u nextBase (y::ids))
    (atY : u.getReg .x9 = addr y) (atX : u.getReg .x27 = addr off) :
    ∃ v, Steps signImage u 5 5 v ∧ Point u v ids off := by
  let t := followRun.res.toState u
  have st : Steps signImage u 3 3 t := symRun_sound followRun follow_at _ pc (by trivial)
  have pt : t.pc = 0x2c20 := rfl
  have ptr : t.getReg .x9 = Search.ptr32 nextBase y := by
    change u.getReg .x28 + ((u.getReg .x9 <<< 32) >>> 30) = _
    rw [atY,reg.linked];exact follow_ptr links.2.1
  let v := (t.setReg .x9 (addr (headId ids))).setPC (t.pc+4#64)
  have hi := Search.head_bounded links.2.2.2
  have read : Steps signImage t 1 1 v :=
    TreeInit.Batch.readSigned (followRead_fetch _ pt) ptr links.2.2.1
      (Search.ptr32_valid TreeInit.Batch.nextRoom links.2.1) hi
  let w := followTestRun.res.toState v
  have step : Steps signImage v 1 1 w := symRun_sound followTestRun followTest_at _ rfl (by trivial)
  have eq : w.pc = if ids = [] then 0x2c28 else 0x299c := by
    have rv : v.getReg .x9 = addr (headId ids) := rfl
    simp only [w,Result.toState,SymState.toState_pc,followTestRun.res,E.eval,CmpOp.eval,rv,
      bne_iff_ne,ne_eq,idNonzero hi,Search.zero_head links.2.2.2]
    split <;> rename_i h
    · rfl
    · rw [if_pos (not_not.mp h)];rfl
  refine ⟨_,(st.trans read).trans step,rfl,?_,fun e => eq.trans (if_pos e),
    fun e => ⟨eq.trans (if_neg e),rfl,atX⟩⟩
  intro i ne;revert ne;cases i <;> first | exact fun _ => rfl | exact fun e => absurd (by decide) e

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}

/-- Immediately after the first offered pair the cursor is in the
root descriptor. Following a drained pair it is held in x9 and x27. -/
def Place (u : MachineState) (o : Signer.Offer.Site) (off : ℕ) (ids : List ℕ) :=
  match o with
  | .lead => u.getMem (field 1 8) = addr (headId ids) ∧
      (ids ≠ [] → u.getMem (field 1 9) = addr off)
  | .drain => ∃ y, u.getReg .x9 = addr y ∧ u.getReg .x27 = addr off ∧ Links u nextBase (y::ids)
  | .late => False

def Trail (u : MachineState) (o : Signer.Offer.Site) (h : Half) :=
  ∃ off ids, Links u nextBase ids ∧ List.Forall₂ (Matches u 1 (countOf h) off) ids h.q ∧
      Place u o off ids

theorem Trail.lead (c : Cursor u (.join b n lt rt) (Alloc.start l) h) :
    Trail u .lead h := by
  obtain ⟨off,ids,e,l,last,-,r⟩ := c
  exact ⟨off,ids,l,r,e,fun ne => (last ne).1⟩

theorem Trail.early (c : Trail u o h) : o ≠ .late := by
  obtain ⟨_,_,-,-,p⟩ := c;intro e;subst o;exact p

theorem Hold.links (m : Hold u v) (h : Links u nextBase ids) : Links v nextBase ids := by
  apply chainMove h
  intro i hi
  have bound : ∀ {is : List ℕ}, Links u nextBase is → i ∈ is → i < 160000 := by
    intro is ls
    induction is with
    | nil => simp
    | cons j is ih =>
      intro mem
      rcases List.mem_cons.mp mem with e|a
      · subst i;exact ls.2.1
      · exact ih ls.2.2.2 a
  exact m.same.link i (bound h hi) trivial

theorem Trail.after (c : Trail u o h) (out : Outcome u o l n k target a d v x) :
    Trail v o h := by
  have m := holdOffer out
  obtain ⟨off,ids,links,rels,place⟩ := c
  refine ⟨off,ids,m.links links,Matches.all rels m.archive,?_⟩
  cases o with
  | late => exact place.elim
  | lead =>
    exact ⟨(m.field _ _ (by decide) (by decide)).trans place.1,
      fun ne => (m.field _ _ (by decide) (by decide)).trans (place.2 ne)⟩
  | drain =>
    obtain ⟨y,ry,rx,h⟩ := place
    exact ⟨y,(out.regs _ (by decide) (by decide) (by decide)).trans ry,
      (out.regs _ (by decide) (by decide) (by decide)).trans rx,m.links h⟩

theorem Trail.advance (c : Trail u o h) (pc : u.pc = o.nextPC) (reg : Stable u) :
    ∃ v i off ids, Steps signImage u i i v ∧ i ≤ 5 ∧ Point u v ids off ∧
      Links v nextBase ids ∧ List.Forall₂ (Matches v 1 (countOf h) off) ids h.q := by
  obtain ⟨off,ids,l,rel,place⟩ := c
  have next : ∃ v i, Steps signImage u i i v ∧ i ≤ 5 ∧ Point u v ids off := by
    cases o with
    | late => exact place.elim
    | lead =>
      obtain ⟨v,i,w,a,p⟩ := pickHead pc reg l place.1 place.2
      exact ⟨_,_,w,by omega,p⟩
    | drain =>
      obtain ⟨y,ry,rx,h⟩ := place
      obtain ⟨v,w,p⟩ := pickNext pc reg h ry rx
      exact ⟨_,_,w,le_rfl,p⟩
  obtain ⟨v,i,w,a,p⟩ := next
  have m := Hold.ofMem p.mem
  exact ⟨_,_,_,_,w,a,p,m.links l,Matches.all rel m.archive⟩

structure Packet (s u : MachineState) (g : Config) (o : Signer.Offer.Site)
    (n k a d : ℕ) (es : List Search.Replay.Entry) (h : Half) (p : VT × VT) : Prop
    extends SavedState s u g (n+1) k where
  toStable : Stable u
  pending : Pending u g.pos g.l g.b g.n g.lt g.rt es h
  trail : Trail u o h
  used : es.length+n = g.n
  room : n+1 ≤ g.n
  pc : u.pc = o.start
  ids : AtPair o u n a d
  left : Record u 2 a p.1
  right : Record u 3 d p.2

theorem Packet.args (h : Packet s u g o n k a d es h p) (src : Input s g) :
    Signer.Offer.Args u o g.pos g.l n k g.target a d (nodes p) :=
  h.toShield.args src h.toCounts h.room h.trail.early h.toStable h.pc h.ids h.left h.right

theorem lead_packet (hl : g.l < 3) (first : First s t g (n+1) k)
    (e : Ended t 16768752 (Done g.lt g.rt (remain g.pos g.l g.b g.n g.lt g.rt t es)) u (true,h) r)
    (site : Site g.l (.join g.b g.n g.lt g.rt) (Alloc.start g.l))
    (length : es.length+(n+1) = g.n) (q : h.q = p::qs) :
    ∃ v i a d, Steps signImage u i i v ∧ i ≤ 20 ∧
      Packet s v g .lead n k a d (es++[(nodes p,0)]) {h with q:=qs} p := by
  have done := e.post.1
  have clean := done.twin.mpr ⟨first.clean,cursorClean done.cursor⟩
  have result : Offers u 1 p.1 p.2 := by
    have res := done.result
    rcases p with ⟨x,y⟩
    simp only [advertised,q] at res;exact res
  obtain ⟨a,d,pa,ha,hd,lo,hi,ra,rd⟩ := result
  have back := first.back hl e
  obtain ⟨v,i,run,le,pc,st,x10,x21,mem⟩ := back.yes (by unfold TreeInit.TopBatch.actual;omega)
  have m : Hold u v :=
    fun q lo _ _ _ _ => mem q (by intro e;subst q;exact absurd lo (by decide))
  have frame := back.toProtected.hold hl m (fun q h => mem q
    (by intro eq;subst q;exact absurd h (by decide)))
  obtain ⟨hold,c⟩ := afterSuccess site done hl q
  have c' := c.move site (m.field 1 8 (by decide) (by decide)) (m.field 1 9 (by decide) (by decide))
    (fun _ _ up => m.same.link _ (by have := site.span.2;omega) trivial) m.archive
  exact ⟨_,_,a,d,run,le,⟨⟨frame,
      ⟨(mem _ (by decide)).trans back.count,(mem _ (by decide)).trans back.skip,back.small⟩,
       m.dirty.trans clean⟩,st,hold.keep m,Trail.lead c',by simp;omega,by omega,pc,
     ⟨fun _ => ⟨x10.trans (Signer.Offer.packed_eq ha hd lo hi),x21⟩,by simp⟩,
     m.archive _ _ _ ra,m.archive _ _ _ rd⟩⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}

theorem Stable.kept (a : Stable u) (mem : v.mem = u.mem)
    (reg : RegsPreserved [.x9,.x11,.x12,.x13,.x27] u v) : Stable v :=
  ⟨⟨(reg _ (by decide)).trans a.sp,(reg _ (by decide)).trans a.fp,
     (reg _ (by decide)).trans a.table,(reg _ (by decide)).trans a.counter⟩,
   ⟨(reg _ (by decide)).trans a.bound,(reg _ (by decide)).trans a.low,
     (reg _ (by decide)).trans a.gbest,(reg _ (by decide)).trans a.level,
     (reg _ (by decide)).trans a.three,(reg _ (by decide)).trans a.vals,
     (congrFun mem _).trans a.mask⟩,
    (reg _ (by decide)).trans a.leaf,(reg _ (by decide)).trans a.tree,(reg _ (by decide)).trans a.linked⟩

theorem Point.stable (p : Point u v ids off) (a : Stable u) : Stable v :=
  a.kept p.mem (fun _ n => p.unchanged _ (fun e => n (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢;tauto)))

theorem arrange (pc : u.pc = 0x299c) (reg : Stable u) (count : u.getMem (field 1 6) = countOf h)
    (atY : u.getReg .x9 = addr y) (atX : u.getReg .x27 = addr off)
    (remain : u.getReg .x10 = addr (n+1)) (match' : Matches u 1 (countOf h) off y p) :
    ∃ v i a d, Steps signImage u i i v ∧ i ≤ 7 ∧ v.mem = u.mem ∧ v.pc = 0x29b8 ∧ Stable v ∧
      v.getReg .x9 = addr y ∧ v.getReg .x27 = addr off ∧ AtPair .drain v n a d ∧
      Record v 2 a p.1 ∧ Record v 3 d p.2 := by
  let t := parityRun.res.toState u
  have tab := reg.table
  have ok : parityRun.res.obligs u := by
    simp only [Result.obligs,parityRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,tab];decide
  have run : Steps signImage u 5 5 t := symRun_sound parityRun parity_at _ pc ok
  have cnt : u.getMem (2531704+160#64) = countOf h := count
  have test : t.pc = if countOf h &&& 1#64 = 0 then 0x29b8 else 0x29b0 := by
    simp only [t,Result.toState,SymState.toState_pc,parityRun.res,E.eval,BinOp.eval,CmpOp.eval,tab,cnt,beq_iff_eq]
    rfl
  have keep : RegsPreserved [.x9,.x11,.x12,.x13,.x27] u t := by
    intro i ne;revert ne;cases i <;> first | exact fun _ => rfl | exact fun e => absurd (by decide) e
  have st := reg.kept (v:=t) rfl keep
  unfold Matches at match'
  split at match' <;> rename_i e
  · have m : Hold u t := Hold.ofMem rfl
    exact ⟨_,_,y,off,run,by decide,rfl,test.trans (if_pos e),st,atY,atX,
      ⟨by simp,fun _ => ⟨atY,atX,remain⟩⟩,m.archive _ _ _ match'.1,m.archive _ _ _ match'.2⟩
  · let v := swapXYRun.res.toState t
    have swap : Steps signImage t 2 2 v :=
      symRun_sound swapXYRun swapXY_at _ (test.trans (if_neg e)) (by trivial)
    have m : Hold u v := Hold.ofMem rfl
    refine ⟨_,_,off,y,run.trans swap,le_rfl,rfl,rfl,reg.kept rfl ?_,atY,atX,
      ⟨by simp,fun _ => ⟨atX,atY,remain⟩⟩,m.archive _ _ _ match'.1,m.archive _ _ _ match'.2⟩
    intro i ne;revert ne;cases i <;> first | exact fun _ => rfl | exact fun e => absurd (by decide) e

def again (u : MachineState) := moreCallRun.res.toState u

theorem again_run (pc : u.pc = 0x2c28) (reg : Stable u) :
    Steps signImage u 4 4 (again u) ∧ (again u).mem = (setCursorTo u 1 0).mem ∧
      (again u).getReg .x1 = 0x2c38 ∧ Request (again u) 16768752 1 ∧ Core (again u) ∧
      Constants (again u) := by
  have ok : moreCallRun.res.obligs u := by
    simp only [Result.obligs,moreCallRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg.table];decide
  have mem : (again u).mem = (setCursorTo u 1 0).mem := by
    funext q
    change (again u).getMem q = (setCursorTo u 1 0).getMem q
    simp only [again,Result.toState,SymState.toState_getMem,moreCallRun.res,memEval,Addr.eval,E.eval,
      reg.table]
    split <;> rename_i e
    · subst q;exact (MachineState.getMem_setMem_eq ..).symm
    · exact (MachineState.getMem_setMem_ne e).symm
  refine ⟨symRun_sound moreCallRun moreCall_at _ pc ok,mem,rfl,
    ⟨rfl,TreeInit.root_room 0,reg.sp,by decide,rfl⟩,
    ⟨reg.sp,reg.fp,reg.table,reg.counter⟩,
    ⟨reg.bound,reg.low,reg.gbest,reg.level,reg.three,reg.vals,?_⟩⟩
  exact (congrFun mem _).trans ((MachineState.getMem_setMem_ne (by decide)).trans reg.mask)

theorem SavedState.reset (a : SavedState s u g n k) (hl : g.l < 3) :
    SavedState s (setCursorTo u 1 0) g n k := by
  have m : Same u (setCursorTo u 1 0) (exceptRow 1) := cellSet (by decide)
  have eq (q : Word) (ne : q ≠ field 1 8) : (setCursorTo u 1 0).getMem q = u.getMem q :=
    MachineState.getMem_setMem_ne ne
  refine ⟨a.toProtected.same hl (fun _ ok => m.pins (by change 0 ≠ 1;decide) _ (payload_pin ok))
    m (fun q hi => eq _ ?_),⟨(eq _ (by decide)).trans a.count,(eq _ (by decide)).trans a.skip,a.small⟩,
    (m.clear (fun _ => trivial)).trans a.clean⟩
  intro e;subst q;exact absurd hi (by decide)

theorem again_first (pc : u.pc = 0x2c28) (reg : Stable u) (hl : g.l < 3)
    (a : SavedState s u g n k) (live : Pending u g.pos g.l g.b g.n g.lt g.rt es h) :
    Steps signImage u 4 4 (again u) ∧ First s (again u) g n k ∧
    Pending (again u) g.pos g.l g.b g.n g.lt g.rt es h ∧ (again u).getMem (field 1 8) = 0 := by
  obtain ⟨run,m,r,call,core,c⟩ := again_run pc reg
  refine ⟨run,⟨(a.reset hl).same hl m,core,call,.inr ⟨r,c⟩⟩,live.clear.keep (Hold.ofMem m),?_⟩
  exact (congrFun m _).trans (MachineState.getMem_setMem_eq ..)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}

/-- One prepared iteration with exactly n+1 offers left. -/
def Phase (s u : MachineState) (g : Config) (n k : ℕ) (es : List Search.Replay.Entry) (h : Half) :=
  (First s u g (n+1) k ∧ Pending u g.pos g.l g.b g.n g.lt g.rt es h ∧
    h.q = [] ∧ u.getMem (field 1 8) = 0) ∨
  (∃ p qs a d, h.q = p::qs ∧ Packet s u g .drain n k a d (es++[(nodes p,0)]) {h with q:=qs} p)

structure Retry (s u : MachineState) (g : Config) (o : Signer.Offer.Site)
    (n k : ℕ) (es : List Search.Replay.Entry) (h : Half) : Prop where
  saved : SavedState s u g (n+1) k
  reg : Stable u
  live : Pending u g.pos g.l g.b g.n g.lt g.rt es h
  trail : Trail u o h
  pc : u.pc = o.nextPC
  counter : u.getReg .x10 = addr (n+1)
  used : es.length+(n+1) = g.n

theorem Packet.retry (a : Packet s u g o (n+1) k i d es h p) (hl : g.l < 3)
    (z : Outcome u o g.l (n+1) k g.target i d v x)
    (bad : g.test.ok x = false) (more : g.test.stop k x = false) :
    Retry s v g o n (g.test.left k x) es h := by
  have early := a.trail.early
  refine ⟨SavedState.after z a.toSavedState hl early bad more,
    Stable.after z a.toStable early bad more,a.pending.keep (holdOffer z),a.trail.after z,?_,
    (z.retry bad more).2.2 early,a.used⟩
  have pc := z.pc
  unfold Signer.Offer.JPC Signer.Offer.failPC at pc
  unfold Config.test at bad more
  simpa only [bad,more,Bool.false_eq_true,if_false,Nat.succ_ne_zero] using pc

theorem Retry.dispatch (a : Retry s u g o n k es h) (hl : g.l < 3) :
    ∃ v i, Steps signImage u i i v ∧ i ≤ 12 ∧ Phase s v g n k es h := by
  obtain ⟨t,i,off,ids,st,le,point,links,rel⟩ := a.trail.advance a.pc a.reg
  have reg := point.stable a.reg
  have saved := a.saved.same hl point.mem
  have live := a.live.keep (Hold.ofMem point.mem)
  cases ids with
  | nil =>
    obtain ⟨run,w,p,c⟩ := again_first (point.empty rfl) reg hl saved live
    have q : h.q = [] := by
      have len := rel.length_eq
      exact List.length_eq_zero_iff.mp len.symm
    exact ⟨_,_,st.trans run,by omega,.inl ⟨w,p,q,c⟩⟩
  | cons y ids =>
    have at10 : t.getReg .x10 = addr (n+1) := (point.unchanged _ (by decide)).trans a.counter
    obtain ⟨pc,ry,rx⟩ := point.ready (by simp)
    cases q : h.q with
    | nil => rw [q] at rel;cases rel
    | cons p qs =>
      rw [q] at rel
      cases rel with
      | cons first rel =>
        obtain ⟨v,j,left,right,w,b,m,pv,stable,y',x',atp,ra,rd⟩ :=
          arrange pc reg live.count ry rx at10 first
        have hold := Hold.ofMem m
        have link := hold.links links
        have len := a.used
        have packet : Packet s v g .drain n k left right (es++[(nodes p,0)]) {h with q:=qs} p :=
          ⟨saved.same hl m,stable,(live.pop q).keep hold,
           ⟨off,ids,link.2.2.2,Matches.all rel hold.archive,y,y',x',link⟩,
           by simp;omega,by omega,pv,atp,ra,rd⟩
        exact ⟨_,_,st.trans w,by omega,.inr ⟨p,qs,left,right,q,packet⟩⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}

def examined (h : Half) := h.xs.length+h.ys.length

theorem fill_growth (b : ℕ) (nl nr : St → OracleComp HashSpec (Option VT × St))
    (bound fuel : ℕ) (h : Half) (base : bound < examined h ∨ bound = examined h ∧ h.q = []) :
    PathInv (fun z => z.1 = true → bound < examined z.2) (fillM b nl nr fuel h) := by
  induction fuel generalizing h with
  | zero =>
    rw [fillM]
    change (!h.q.isEmpty) = true → bound < examined h
    rcases base with p|⟨-,e⟩
    · exact fun _ => p
    · simp [e]
  | succ fuel ih =>
    rw [fillM];split
    · rename_i ne
      rcases base with p|⟨-,e⟩
      · exact fun _ => p
      · simp [e] at ne
    have le : bound ≤ examined h := by omega
    split
    · refine PathInv.bind (Out.all _) ?_
      rintro ⟨_|a,st⟩ _
      · exact fun e => Bool.noConfusion e
      · apply ih
        unfold examined at le
        exact .inl (by simp [examined];omega)
    · refine PathInv.bind (Out.all _) ?_
      rintro ⟨_|a,st⟩ _
      · exact fun e => Bool.noConfusion e
      · apply ih
        unfold examined at le
        exact .inl (by simp [examined];omega)

theorem reserveBind {α β : Type} {prog : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {d e : ℕ} {P : MachineState → α → ℕ → Prop} {Q : MachineState → β → Prop}
    (pr : Reserves signImage s prog d P)
    (next : ∀ t x r, P t x r → Out prog x → Within signImage t (f x) (r+e) Q) :
    Within signImage s (prog >>= f) (d+e) Q := by
  have good : Reserves signImage s prog d (fun t x r => P t x r ∧ Out prog x) := by
    refine (SimRun.inv pr (Out.all _)).conseq le_rfl ?_
    rintro t x c ⟨⟨r,post,i,j⟩,out⟩ _
    exact ⟨r,⟨post,out⟩,i,j⟩
  have more := good.spend (e:=d+e) (Q:=fun t x c => ∃ r, c = r+e ∧ P t x r ∧ Out prog x)
    (by omega) (fun t x r post => ⟨r+e,⟨r,rfl,post⟩,by omega⟩)
  apply Reserves.finish (P:=fun t x _ => Q t x) _ (fun _ _ _ a => a)
  apply more.bind
  rintro t x b ⟨r,rfl,post,out⟩
  simpa using Reserves.of_within (P:=fun t x _ => Q t x) (e:=0) (next t x r post out)
    (fun _ _ a => a)

/-- Every successful root refill consumes at least one child record.
The other pairs in the queue need only advance the linked list. -/
def extras (g : Config) (h : Half) :=
  both g.lt g.rt h + 93*(g.lt.cap+g.rt.cap-examined h)

theorem growth_paid {w : Half} (q : h.q = []) (out : Out (g.seek h) (true,w))
    (cur : Search.Replay.Cursor g.b g.lt g.rt es true w)
    (left : both g.lt g.rt w ≤ r) :
    93 + extras g w ≤ r + 93*(g.lt.cap+g.rt.cap-examined h) := by
  have grow := out _ (fill_growth g.b _ _ (examined h) _ _ (.inr ⟨rfl,q⟩)) rfl
  change examined h < examined w at grow
  have a := semanticLengths cur
  have le : examined w ≤ g.lt.cap+g.rt.cap := by unfold examined;omega
  unfold extras
  omega

def pay (k : ℕ) := 2788*(k+1)

theorem pay_retry (bad : g.test.ok x = false) (more : g.test.stop k x = false) :
    Signer.Offer.actualCost (g.l+1) g.target x + pay (g.test.left k x) ≤ 112 + pay k := by
  unfold Config.test at *
  unfold Signer.Offer.actualCost pay S2769.Judge.left
  cases e : Contest.hit (g.l+1) g.target x with
  | none => simp [judge,e]
  | some ds =>
    simp [judge,e] at bad
    simp [S2769.Judge.stop,judge,e,bad] at more
    simp [judge,e,bad]
    omega

theorem pay_end (g : Config) (k : ℕ) (x : BitVec 256) :
    Signer.Offer.actualCost (g.l+1) g.target x ≤ 112 + pay k := by
  unfold Signer.Offer.actualCost pay
  split <;> omega

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}

/-- Both branches retain the actual trails, together with the digits
read out of the accepted rank. -/
def Accepted (g : Config) (u : MachineState) (p : VT × VT) :=
  ∃ a d x ds, u.getMem 11529624 = Signer.Offer.packed a d ∧ Record u 2 a p.1 ∧ Record u 3 d p.2 ∧
    Contest.hit (g.l+1) g.target x = some ds ∧ HT.validDigits (g.l+1) ds = true ∧
    Signer.Offer.Digits u (g.l+1) ds

theorem Accepted.move (ok : Accepted g u p) (m : v.mem = u.mem) : Accepted g v p := by
  obtain ⟨a,d,x,ds,b,r,t,hit,good,digs⟩ := ok
  have arch := (Hold.ofMem m).archive
  refine ⟨a,d,x,ds,(congrFun m _).trans b,arch _ _ _ r,arch _ _ _ t,hit,good,⟨?_⟩⟩
  intro j hj
  rw [show v.getMem (Signer.Rank.digs j) = u.getMem (Signer.Rank.digs j) from congrFun m _]
  exact digs.read j hj

theorem accepted (out : Outcome u o g.l n k g.target a d v x)
    (ra : Record u 2 a p.1) (rd : Record u 3 d p.2) (yes : g.test.ok x = true) :
    Accepted g v p := by
  have arch := (holdOffer out).archive
  cases e : Contest.hit (g.l+1) g.target x with
  | none => simp [Config.test,judge,e] at yes
  | some ds =>
    exact ⟨a,d,x,ds,out.best,arch _ _ _ ra,arch _ _ _ rd,e,
      by simpa [Config.test,judge,e] using yes,out.success _ e⟩

def answerWord (z : Option (VT × VT)) : Word := if z.isSome then 1 else 0

structure Return (s : MachineState) (g : Config) (u : MachineState)
    (z : Option (VT × VT)) : Prop extends Shield s u g where
  pc : u.pc = 0x2cd0
  sp : u.getReg .x2 = 16768864
  value : u.getReg .x10 = answerWord z
  ok : ∀ p, z = some p → Accepted g u p

theorem Shield.same (h : Shield s u g) (m : v.mem = u.mem) : Shield s v g :=
  ⟨fun _ e => (congrFun m _).trans (h.low _ e),fun _ e => (congrFun m _).trans (h.high _ e),
    fun j x y => (congrFun m _).trans (h.saved j x y),(congrFun m _).trans h.level⟩

theorem exit_fail (h : Shield s u g) (sp : u.getReg .x2 = 16768864) (pc : u.pc = 0x2c78) :
    Within signImage u (pure none) 2 (Return s g) := by
  let v := rootFailRun.res.toState u
  have run : Steps signImage u 2 2 v := symRun_sound rootFailRun rootFail_at _ pc (by trivial)
  have ret : Return s g v none := ⟨h.same rfl,rfl,sp,rfl,by simp⟩
  exact Within.prefix_steps run (Within.ret none ret) le_rfl le_rfl

theorem exit_win (h : Shield s u g) (sp : u.getReg .x2 = 16768864) (pc : u.pc = 0x2ccc)
    (acc : Accepted g u p) :
    Within signImage u (pure (some p)) 1 (Return s g) := by
  let v := rootWinRun.res.toState u
  have run : Steps signImage u 1 1 v := symRun_sound rootWinRun rootWin_at _ pc (by trivial)
  have ret : Return s g v (some p) :=
    ⟨h.same rfl,rfl,sp,rfl,fun y e => by cases e;exact acc.move rfl⟩
  exact Within.prefix_steps run (Within.ret _ ret) le_rfl le_rfl

theorem exit_zero (h : Shield s u g) (sp : u.getReg .x2 = 16768864)
    (hl : g.l < 3) (early : o ≠ .late) (pc : u.pc = o.zero)
    (value : u.getReg o.active = o.changed g.l) :
    Within signImage u (pure none) 3 (Return s g) := by
  cases o with
  | late => contradiction
  | lead =>
    let v := TreeInit.TopBatch.mYesRun.res.toState u
    have r : u.getReg .x9 = addr g.l := value
    have run : Steps signImage u 3 3 v :=
      symRun_sound TreeInit.TopBatch.mYesRun TreeInit.TopBatch.mYes_at _ pc (by trivial)
    have zero : v.getReg .x10 = 0 := by
      simp only [v,Result.toState,SymState.toState_getReg,TreeInit.TopBatch.mYesRun.res,RegFile.get,
        E.eval,BinOp.eval,r]
      generalize g.l = i at hl ⊢
      interval_cases i <;> decide
    have ret : Return s g v none := ⟨h.same rfl,rfl,sp,zero,by simp⟩
    exact Within.prefix_steps run (Within.ret _ ret) le_rfl le_rfl
  | drain =>
    let v := emptyQueueRun.res.toState u
    have r : u.getReg .x21 = addr g.l := value
    have run : Steps signImage u 3 3 v :=
      symRun_sound emptyQueueRun emptyQueue_at _ pc (by trivial)
    have zero : v.getReg .x10 = 0 := by
      simp only [v,Result.toState,SymState.toState_getReg,emptyQueueRun.res,RegFile.get,
        E.eval,BinOp.eval,r]
      generalize g.l = i at hl ⊢
      interval_cases i <;> decide
    have ret : Return s g v none := ⟨h.same rfl,rfl,sp,zero,by simp⟩
    exact Within.prefix_steps run (Within.ret _ ret) le_rfl le_rfl

structure Complete (s : MachineState) (g : Config) (u : MachineState)
    (z : Option (VT × VT)) : Prop extends Shield s u g where
  back : TreeInit.Returned s u (answerWord z)
  ok : ∀ p, z = some p → Accepted g u p

theorem Return.complete {a : Option (VT × VT)} (h : Return s g u a) (src : Input s g)
    (aligned : s.getReg .x1 &&& 18446744073709551614#64 = s.getReg .x1) :
    Steps signImage u 15 15 (TreeInit.onReturn u) ∧ Complete s g (TreeInit.onReturn u) a := by
  obtain ⟨run,back,mem⟩ := TreeInit.return_steps src.entry h.saved h.pc
    (by rw [TreeInit.spAt,stack_of_lower src.hl];exact h.sp) aligned
  rw [h.value] at back
  exact ⟨run,h.toShield.same rfl,back,fun p e => (h.ok p e).move rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}
open TreeInit.TopBatch (mMissRun mMiss_at)

/-- Inspect the layer and the low duplicate bit, without touching the two subtrees. -/
theorem inspect_run (p : Protected s u g) (core : Core u) (pc : u.pc = 0x2c5c) (hl : g.l < 3) :
    ∃ v, Steps signImage u 7 7 v ∧ v.mem = u.mem ∧ Core v ∧
      v.pc = if dirty u = 0 then 0x2c8c else 0x2c78 := by
  let t := mMissRun.res.toState u
  have ok : mMissRun.res.obligs u := by
    simp only [Result.obligs,mMissRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,core.fp];decide
  have st : Steps signImage u 3 3 t := symRun_sound mMissRun mMiss_at _ pc ok
  have lvl : u.getMem (16769088+18446744073709551408#64) = addr g.l := p.localLevel
  have pt : t.pc = 0x2c68 := by
    simp only [t,Result.toState,SymState.toState_pc,mMissRun.res,E.eval,BinOp.eval,CmpOp.eval,core.fp,lvl]
    generalize g.l = i at hl ⊢
    interval_cases i <;> decide
  let b := peekTwinRun.res.toState t
  have step : Steps signImage t 1 1 b := symRun_sound peekTwinRun peekTwin_at _ pt (by trivial)
  have ptr : b.getReg .x10 = 1892352 := rfl
  let w := (b.setReg .x10 ((u.getByte (addr dirtyFlag)).zeroExtend 64)).setPC (b.pc+4#64)
  have read : Steps signImage b 1 1 w := by
    have valid : accessValid (1892352 + signExtend12 0xd68) 1 = true := by decide
    have ho : ordinaryStep b (.base (.LBU .x10 .x10 0xd68)) = some w := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ptr,valid]
      rfl
    exact Steps.step (readTwin_fetch _ rfl) ho (Steps.refl _)
  let v := testTwinRun.res.toState w
  have run : Steps signImage w 2 2 v := symRun_sound testTwinRun testTwin_at _ rfl (by trivial)
  refine ⟨v,((st.trans step).trans read).trans run,rfl,⟨core.sp,core.fp,core.table,core.counter⟩,?_⟩
  have rw' : w.getReg .x10 = (u.getByte (addr dirtyFlag)).zeroExtend 64 := rfl
  have low (x : BitVec 8) : x.zeroExtend 64 &&& 1#64 = 0#64 ↔ x &&& 1#8 = 0 := by
    rw [BitVec.toNat_eq,BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_and,BitVec.zeroExtend,
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := x.isLt;omega)]
    rfl
  simp only [v,Result.toState,SymState.toState_pc,testTwinRun.res,E.eval,BinOp.eval,CmpOp.eval,rw',
    beq_iff_eq,low,dirty]
  rfl

structure Backup (s u : MachineState) (g : Config) (n k : ℕ) (h : Half) : Prop
    extends Protected s u g, Counts u n k, Core u where
  pc : u.pc = 0x2c8c
  site : Site g.l (.join g.b g.n g.lt g.rt) (Alloc.start g.l)
  clean : h.l.clean = true ∧ h.r.clean = true
  endQueue : h.q = []
  exactCount : (S2769.pairs g.b h.xs h.ys).length+n = g.n
  data : ∃ es, Search.Replay.Cursor g.b g.lt g.rt es false h ∧
      es.length+n = g.n ∧ Physical u g.pos g.l (.join g.b g.n g.lt g.rt) (Alloc.start g.l)
        (waiting es h)

theorem Protected.mem (f : Protected s u g) (hl : g.l < 3) (mem : v.mem = u.mem) :
    Protected s v g := f.hold hl (Hold.ofMem mem) (fun _ _ => congrFun mem _)

theorem Counts.mem (f : Counts u n k) (mem : v.mem = u.mem) :
    Counts v n k :=
  ⟨(congrFun mem _).trans f.count,(congrFun mem _).trans f.skip,f.small⟩

def Fallback (s : MachineState) (g : Config) (d : ℕ) :=
  ∀ {u n k h}, Backup s u g n k h → 0 < n →
    Within signImage u (g.finish k h) (d + 323*n + pay k) (Return s g)

theorem first_miss (f : Fallback s g d) (hl : g.l < 3) (first : First s t g (n+1) k)
    (site : Site g.l (.join g.b g.n g.lt g.rt) (Alloc.start g.l))
    (e : Ended t 16768752 (Done g.lt g.rt (remain g.pos g.l g.b g.n g.lt g.rt t es)) u (false,h) r)
    (full : es.length + (n+1) = g.n) (empty : h.q = []) :
    Within signImage u (g.finish k h) (16+(d+323*(n+1)+pay k)) (Return s g) := by
  have back := first.back hl e
  have done := e.post.1
  have actual : TreeInit.TopBatch.actual u = 0 := done.result
  obtain ⟨v,i,step,cost,pc,core,mem⟩ := back.no actual
  have state := back.toProtected.mem hl mem
  obtain ⟨w,run,mem',last,branch⟩ := inspect_run state core pc hl
  refine Within.prefix_steps (step.trans run) ?_ (by omega) (by omega)
  have m := mem'.trans mem
  have preserved := state.mem hl mem'
  rw [(Hold.ofMem mem).dirty] at branch
  by_cases clean : dirty u = 0
  · have history : Search.Replay.Cursor g.b g.lt g.rt es false h := done.cursor
    have well : Search.Replay.Well (.join g.b g.n g.lt g.rt) false (waiting es h) := by
      rw [waiting,Search.Replay.Well]
      exact ⟨by omega,history.order,history.x,history.y,history.left,history.right⟩
    have data : Physical u g.pos g.l (.join g.b g.n g.lt g.rt) (Alloc.start g.l) (waiting es h) :=
      done.state (.inr (.inl rfl))
    exact f ⟨preserved,back.toCounts.mem m,last,branch.trans (if_pos clean),site,(done.twin.mp clean).2,
      empty,by rw [offered_count history empty,full],es,history,full,data.copy site well (.ofMem m)⟩
      (by omega)
  · have dirty : ¬(h.l.clean = true ∧ h.r.clean = true) :=
      fun c => clean (done.twin.mpr ⟨first.clean,c⟩)
    rw [g.finish_dirty dirty]
    exact (exit_fail preserved.toShield last.sp (branch.trans (if_neg clean))).weaken
      (by omega) (fun _ _ => id)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}

def spend (g : Config) (d n k : ℕ) (h : Half) :=
  (d+128+323*n+pay k) + extras g h

def Driver (s : MachineState) (g : Config) (d n : ℕ) :=
  ∀ {u k es h}, es.length + (n+1) = g.n → Phase s u g n k es h →
    Within signImage u (g.run (n+1) k h) (spend g d (n+1) k h) (Return s g)

theorem Packet.take (pkt : Packet s u g o n k a i es h p) (hl : g.l < 3)
    (out : Outcome u o g.l n k g.target a i v x) (prev : ∀ j, n = j+1 → Driver s g d j) :
    ∃ r, Signer.Offer.actualCost (g.l+1) g.target x + r ≤
        (d+128+323*n+pay k+124 + extras g h) ∧
      Within signImage v (g.take n k p h x) r (Return s g) := by
  have early := pkt.trail.early
  have sh := (pkt.toProtected.offer hl early out).toShield
  have sp : v.getReg .x2 = 16768864 :=
    (out.regs _ (by decide) (by decide) (by cases o <;> decide)).trans pkt.toStable.sp
  have pc := out.pc
  change v.pc = (if g.test.ok x then o.success else Signer.Offer.failPC o n (g.test.stop k x)) at pc
  unfold Config.take
  cases yes : g.test.ok x <;> rw [yes] at pc
  case true =>
    rw [if_pos rfl] at pc ⊢
    have winner : v.pc = 0x2ccc := by
      rw [pc,Signer.Offer.Site.success,if_neg early]
    have le := pay_end g k x
    exact ⟨1,by omega,exit_win sh sp winner (accepted out pkt.left pkt.right yes)⟩
  case false =>
    rw [if_neg Bool.false_ne_true] at pc ⊢
    cases stop : g.test.stop k x with
    | true =>
      rw [if_pos rfl]
      have fail : v.pc = 0x2c78 := by
        rw [pc,Signer.Offer.failPC,stop,if_pos rfl,Signer.Offer.Site.stop,if_neg early]
      have le := pay_end g k x
      exact ⟨2,by omega,exit_fail sh sp fail⟩
    | false =>
      rw [if_neg Bool.false_ne_true]
      cases n with
      | zero =>
        rw [g.run_none]
        have zero : v.pc = o.zero := by
          rw [pc,Signer.Offer.failPC,stop,if_neg Bool.false_ne_true,if_pos rfl]
        have le := pay_end g k x
        exact ⟨3,by omega,exit_zero sh sp hl early zero out.changed⟩
      | succ j =>
        have again := pkt.retry hl out yes stop
        obtain ⟨w,m,run,b,phase⟩ := again.dispatch hl
        have tail := prev j rfl again.used phase
        refine ⟨_,?_,Within.prefix_steps run tail b b⟩
        have le := pay_retry yes stop
        unfold spend
        omega

theorem Packet.run (pkt : Packet s u g o n k a i es h p) (src : Input s g)
    (prev : ∀ j, n = j+1 → Driver s g d j) :
    Within signImage u (g.offer n k p h) (spend g d (n+1) k h) (Return s g) := by
  have eq : spend g d (n+1) k h = 199+(d+128+323*n+pay k+124 + extras g h) := by unfold spend;omega
  rw [eq,Config.offer]
  exact (pkt.args src).offer (fun _ _ z => pkt.take src.hl z prev)

theorem live_run (src : Input s g) (ranges : Ranges g.l) (f : Fallback s g d)
    (prev : ∀ j, n = j+1 → Driver s g d j)
    (length : es.length + (n+1) = g.n) (first : First s u g (n+1) k)
    (live : Pending u g.pos g.l g.b g.n g.lt g.rt es h) (empty : h.q = [])
    (cur : u.getMem (field 1 8) = 0) :
    Within signImage u (g.run (n+1) k h) (spend g d (n+1) k h) (Return s g) := by
  have room : Headroom 16768752 (ht g.l) := by
    have hl := src.hl
    generalize g.l = j at hl ⊢
    interval_cases j <;> exact ⟨by decide,by decide⟩
  have run := live.fill empty cur (by omega) ranges (first.toShield.buffer src) room first.request
  have eq : spend g d (n+1) k h + 73 =
      73+both g.lt g.rt h+(d+128+323*(n+1)+pay k + 93*(g.lt.cap+g.rt.cap-examined h)) := by
    unfold spend extras;omega
  rw [g.run_next src.hl]
  let rest := d+128+323*(n+1)+pay k + 93*(g.lt.cap+g.rt.cap-examined h)-73
  have eq' : spend g d (n+1) k h = 73+both g.lt g.rt h+rest := by unfold rest;omega
  rw [eq']
  refine reserveBind run ?_
  rintro v ⟨ok,w⟩ r done out
  have stat : ok = true ↔ w.q ≠ [] := done.post.1.status
  cases q : w.q with
  | nil =>
    have no : ok = false := Bool.eq_false_iff.mpr (fun e => (stat.mp e) q)
    subst ok
    simp only [Config.next,q]
    exact (first_miss f src.hl first live.site done length q).weaken
      (by unfold rest;omega) (fun _ _ => id)
  | cons p qs =>
    have yes := stat.mpr (by rw [q];simp)
    subst ok
    have grow := growth_paid (g:=g) (w:=w) empty out done.post.1.cursor (done.post.2 rfl)
    obtain ⟨t,i,a,b,st,le,pkt⟩ := lead_packet src.hl first done live.site length q
    simp only [Config.next,q]
    have tail := pkt.run src prev
    refine (Within.prefix_steps st tail le le).weaken ?_ (fun _ _ => id)
    have same : extras g {w with q:=qs} = extras g w := rfl
    unfold rest spend;rw [same];omega

theorem driver (src : Input s g) (ranges : Ranges g.l) (f : Fallback s g d) (n : ℕ) :
    Driver s g d n := by
  induction n using Nat.strong_induction_on with
  | h n prev =>
    have run : ∀ j, n = j+1 → Driver s g d j := fun j e => prev j (by omega)
    intro u k es h used phase
    rcases phase with ⟨first,live,empty,cur⟩|⟨p,qs,a,i,q,pkt⟩
    · exact live_run src ranges f run used first live empty cur
    · rw [g.run_queued src.hl q]
      exact pkt.run src run

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
open S2769 (Tr St VT Ctx Half nextM fillM batchM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Replay (seen)
open Signer.Offer (NotDigits Clean)
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s t u v f : MachineState} {ix i j k b n l cap a d sp : ℕ}
  {es : List Search.Replay.Entry} {h : Half} {lt rt : Tr} {pos : Pos} {xs : List Node}
  {p : VT × VT} {qs : List (VT × VT)} {o : Signer.Offer.Site} {x : BitVec 256} {target : ℕ}

open TreeInit (Saved searchSlot AtFill TablesOK frame_nat Entry)
open TreeInit.Batch (EmptyCounts allocated_zeros)
open Signer.Offer (Outcome packed)
variable {g : Config} {r : ℕ} {z : Bool × Half}
open Search (headId Links)
variable {ids : List ℕ} {off y : ℕ}

theorem Input.start (src : Input s g) (cap : g.n = n+1) (f : TreeInit.LiveRoot s u g.pos g.l g.input) :
    Phase s u g n S2795.SKIP_K [] (emptyHalf g.lt g.rt) := by
  have hl := src.hl
  have init := f.frame.initial (pos:=g.pos) (by omega) src.tree (fun e => (hl.ne e).elim)
  have site : Site g.l (.join g.b g.n g.lt g.rt) (Alloc.start g.l) :=
    ⟨init.layer,by rw [src.shape];exact .here _ _⟩
  have full := init.subtree site.atTree
  rw [St.init,Physical] at full
  have saved := Protected.start src.hl f.frame
  have ctr : u.getMem 2646392 = addr (n+1) := by
    have c := f.frame.offers
    rw [src.shape,S2769.Tr.cap] at c
    exact cap ▸ c
  have clean : dirty u = 0 := by
    change u.getByte 1891688 &&& 1#8 = 0
    rw [f.frame.dirty];rfl
  have states : SavedState s u g (n+1) S2795.SKIP_K :=
    ⟨saved,⟨ctr,f.frame.skipped,by decide⟩,clean⟩
  have req : Request u 16768752 1 := by
    have req := f.request
    rw [TreeInit.fillSP,stack_of_lower hl] at req
    exact req
  have core : Core u := by
    have sp := f.frame.sp
    have fp := f.frame.fp
    rw [TreeInit.spAt,stack_of_lower hl] at sp
    rw [TreeInit.callerSP,TreeInit.spAt,stack_of_lower hl] at fp
    exact ⟨sp,fp,f.frame.table,f.frame.counter⟩
  exact .inl ⟨⟨states,core,req,.inl f.frame.ret⟩,
    ⟨site,full.1.toStatic,full.2.1.count,full.2.1.tables,full.2.1.recorded,
      full.2.2.1,full.2.2.2,Search.Replay.cursor_init ..⟩,
    rfl,(init.rows _ _ site.atTree).cursor⟩

def Config.cost (g : Config) (d : ℕ) :=
  245065+(d+128+323*g.n+pay S2795.SKIP_K +
    (total g.lt+total g.rt + 93*(g.lt.cap+g.rt.cap)))+15

theorem Config.positive (v : Valid g) : 0 < g.n := by
  have h : 0 < (treeShape g.l).cap := by
    have hl := v.hl
    generalize g.l = l at hl ⊢
    interval_cases l <;> decide
  rw [v.shape,S2769.Tr.cap] at h
  exact h

/-- Complete lower-layer lazy search. The continuation is called
only on a duplicate-free exhausted stream, with the exact residual budget. -/
theorem search_with_fallback (src : Input s g)
    (aligned : s.getReg .x1 &&& 18446744073709551614#64 = s.getReg .x1)
    (fallback : Fallback s g d) :
    Within signImage s (S2769.fullU g.higher g.test (treeShape g.l) (ht g.l))
      (g.cost d) (Complete s g) := by
  have hl := src.hl
  obtain ⟨u,i,start,le,live⟩ := TreeInit.root_ready (pos:=g.pos) src.entry (by omega)
    src.tree (fun e => (hl.ne e).elim) src.leaves src.size
  obtain ⟨n,cap⟩ := Nat.exists_eq_succ_of_ne_zero (Config.positive src.toValid).ne'
  have r := driver src live.paths fallback n (by simp [cap]) (src.start cap live)
  have eq : g.cost d = (245065+spend g d (n+1) S2795.SKIP_K (emptyHalf g.lt g.rt))+15 := by
    simp only [Config.cost,cap,spend,extras,both,emptyHalf,reserveStart,examined,List.length_nil,
      Nat.add_zero,Nat.sub_zero]
  rw [g.initial src.shape,cap,eq]
  refine (Within.prefix_steps start r le le).suffix_steps ?_
  intro u z h
  have back := h.complete src aligned
  exact ⟨_,_,_,back.1,le_rfl,le_rfl,back.2⟩

def config (pos : Pos) (l target : ℕ) (input : List Node) : Config :=
  let root := treeShape l
  ⟨pos,l,target,input,
    match root with | .join b _ _ _ => b | _ => 0,
    root.cap,
    match root with | .join _ _ a _ => a | _ => .tip 0,
    match root with | .join _ _ _ b => b | _ => .tip 0⟩

theorem valid_config (hl : l < 3) (small : target < 2^64) :
    Valid (config pos l target xs) := by
  refine ⟨hl,small,?_,?_⟩
  · interval_cases l <;> rfl
  · change (treeShape l).cap < _
    interval_cases l <;> decide

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill.Model.Lower

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

open AVL.SignerFill.Model
open S2769 (VT fullU)
variable {xs : List Leaf} {g : Lower.Config} {out : Option (VT × VT)} {c : ℕ}

def query (p : Pos) (l : ℕ) (xs : List Leaf) (n : Node) :=
  Lower.config p l (n.toNat % CT (l+1)) (xs.map Leaf.node)

theorem search_input (hl : l < 3) (h : SearchCall u v l n)
    (mk : LowerMake.Returned s u p l sp xs) (data : Init.Data seed t u)
    (path : Digits.PathData u p) : Lower.Input v (query p l xs n) := by
  have cf := h.frame.stable
  have pv := cf.path path
  have ct := (nx_bounds (l+1) (by omega)).2.2.2
  refine ⟨Lower.valid_config hl ((Nat.mod_lt _ ct.1).trans ct.2),h.entry,?_,
    row_frame h.frame hl mk,?_,h.target,(cf.data data).books,pv.leaves (l+1) (by omega),?_⟩
  · have r := pv.trees l (by omega)
    change v.getMem (BitVec.ofNat 64 (364528+8*l)) = BitVec.ofNat 64 (HT.tree p l)
    rw [← r,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    interval_cases l <;> rfl
  · exact (List.length_map Leaf.node).trans mk.length
  · have r := pv.trees (l+1) (by omega)
    change (v.getMem (BitVec.ofNat 64 (364528+8*(l+1)))).toNat = HT.tree p (l+1)
    interval_cases l <;> exact r

theorem preserved_search (h : AVL.TreeInit.Returned s u (Lower.answerWord out)) :
    Preserves s u := by
  intro rr hr
  simp only [loopRegs,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.sp
  · exact h.saved 26 (by decide) (by decide)
  · exact h.saved 25 (by decide) (by decide)
  · exact h.saved 24 (by decide) (by decide)
  · exact h.saved 23 (by decide) (by decide)
  · exact h.saved 22 (by decide) (by decide)
  · exact h.saved 21 (by decide) (by decide)
  · exact h.saved 20 (by decide) (by decide)
  · exact h.saved 19 (by decide) (by decide)
  · exact h.saved 18 (by decide) (by decide)
  · exact h.saved 17 (by decide) (by decide)
  · exact h.saved 16 (by decide) (by decide)
  · exact h.saved 15 (by decide) (by decide)

theorem shield_stable (h : Lower.Shield s u g) : Stable s u ∧ slots s u := by
  constructor
  · intro q hq
    unfold fixed at hq
    by_cases high : 16769088 ≤ q.toNat
    · exact h.high _ high
    apply h.low
    unfold Lower.Payload Offer.NotDigits
    omega
  · intro q hq _
    exact h.high q (by omega)

structure Searched (s v : MachineState) (p : Pos) (l : ℕ) (n : Node) (xs : List Leaf)
    (out : Option (VT × VT)) : Prop where
  pc : v.pc = 0x2248
  regs : InLayer v l
  result : v.getReg .x10 = Lower.answerWord out
  stable : Stable s v
  frame : slots s v
  hold : ∀ q, Lower.Payload q → q ≠ 11529632 → v.getMem q = s.getMem q
  win : ∀ pair, out = some pair → Lower.Accepted (query p l xs n) v pair

theorem search_result (h : SearchCall s u l n)
    (res : Lower.Complete u (query p l xs n) v out) : Searched s v p l n xs out := by
  obtain ⟨st,sl⟩ := shield_stable res.toShield
  refine ⟨res.back.pc.trans h.link,h.regs.keep (preserved_search res.back),
    res.back.result,h.frame.stable.trans st,h.frame.stack.trans sl,?_,res.ok⟩
  intro q hq ne
  rw [res.low _ hq]
  apply h.frame
  · unfold Lower.Payload at hq;omega
  · exact ne

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

open AVL.SignerFill.Model
open S2769 (VT fullU)
variable {xs : List Leaf} {g : Lower.Config} {out : Option (VT × VT)} {c : ℕ}

def SearchReady (p : Pos) (l : ℕ) (xs : List Leaf) (n : Node) (c : ℕ) :=
  ∀ {s}, Lower.Input s (query p l xs n) → s.getReg .x1 = 0x2248 →
    Lower.Fallback s (query p l xs n) c

theorem lower_search (hl : l < 3) (hp : u.pc = 0x2214) (h : InLayer u l)
    (mk : LowerMake.Returned s u p l sp xs) (data : Init.Data seed t u)
    (path : Digits.PathData u p) (sib : SiblingAt u (l+1) n)
    (fallback : SearchReady p l xs n c) :
    Within signImage u (fullU (up (context p l (xs.map Leaf.node)) p l)
      (judge (l+1) (n.toNat % CT (l+1))) (treeShape l) (ht l))
      (49+(query p l xs n).cost c) (fun v y => Searched u v p l n xs y) := by
  obtain ⟨v,call,start⟩ := search_call hp hl h sib data
  have input := search_input hl start mk data path
  have run := Lower.search_with_fallback input (by rw [start.link];rfl) (fallback input start.link)
  exact Within.prefix_steps call (run.weaken le_rfl (fun _ _ res => search_result start res))
    (e:=49) (by decide) le_rfl

theorem call_search (hl : l < 3) (h : InLayer s l) (spc : s.getReg .x1 = 0x2214)
    (mk : LowerMake.Returned s u p l sp xs) (data : Init.Data seed t s)
    (path : Digits.PathData s p) (sib : SiblingAt s (l+1) n)
    (fallback : SearchReady p l xs n c) :
    Within signImage u (fullU (up (context p l (xs.map Leaf.node)) p l)
      (judge (l+1) (n.toNat % CT (l+1))) (treeShape l) (ht l))
      (49+(query p l xs n).cost c) (fun v y => Searched u v p l n xs y) := by
  have stable := (make_stable hl mk).1
  exact lower_search hl (by rw [mk.pc,spc];rfl) (h.keep (callee mk.regs)) mk
    (stable.data data) (stable.path path) (make_sibling hl mk sib) fallback

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
