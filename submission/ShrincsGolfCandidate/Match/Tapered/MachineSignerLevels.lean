import ShrincsGolfCandidate.Match.Tapered.MachineLazy
import ShrincsGolfCandidate.Match.Tapered.MachineUnpack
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
  level : v.getMem 1891664 = AVL.Memory.addr l
  stable : Stable s v
  frame : slots s v
  hold : ∀ q, Lower.Payload q → q ≠ 11529632 → v.getMem q = s.getMem q
  win : ∀ pair, out = some pair → Lower.Accepted (query p l xs n) v pair

theorem search_result (h : SearchCall s u l n)
    (res : Lower.Complete u (query p l xs n) v out) : Searched s v p l n xs out := by
  obtain ⟨st,sl⟩ := shield_stable res.toShield
  refine ⟨res.back.pc.trans h.link,h.regs.keep (preserved_search res.back),
    res.back.result,res.level,h.frame.stable.trans st,h.frame.stack.trans sl,?_,res.ok⟩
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

def estimated (l : ℕ) := (Lower.config ⟨0,by decide⟩ l 0 []).cost 0

theorem exact_search_cost (p : Pos) (l : ℕ) (xs : List Leaf) (n : Node) (c : ℕ) :
    (query p l xs n).cost c = c + estimated l := by
  change 245065 + (c + 128 + _ + _ + _) + 15 = _
  unfold estimated Lower.Config.cost query Lower.config
  dsimp only
  omega

theorem search_cost : estimated 0 + estimated 1 + estimated 2 = 1431711144 := by decide +kernel

theorem leaves_cost (p : Pos) :
    LowerMake.makeCost p 0 + LowerMake.makeCost p 1 + LowerMake.makeCost p 2 = 502525392 := by
  rw [LowerMake.remaining_calls p (by decide : 0<3),LowerMake.remaining_calls p (by decide : 1<3),
    LowerMake.remaining_calls p (by decide : 2<3)]
  rfl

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

/-- 1 instructions, 1 ordinary cycles. -/
def layerFlagCode : List (BitVec 32) := [
  0x14050863#32]

shrincs_block layerFlagRun := symRun {noAlias := true} layerFlagCode 0x2248#64 1

theorem layerFlag_at : CodeAt signImage 0x2248#64 layerFlagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def checked (v : MachineState) := layerFlagRun.res.toState v

theorem check_none (h : Searched u v p l n xs none) :
    Steps signImage v 1 1 (checked v) ∧ (checked v).pc = 0x2398 := by
  have eq : v.getReg .x10 = 0 := h.result
  refine ⟨symRun_sound layerFlagRun layerFlag_at v h.pc (by trivial),?_⟩
  simp only [checked,Result.toState,SymState.toState_pc,layerFlagRun.res,E.eval,CmpOp.eval,eq]
  rfl

theorem check_some {pair : VT × VT} (h : Searched u v p l n xs (some pair)) :
    Steps signImage v 1 1 (checked v) ∧ (checked v).pc = 0x224c ∧
    (checked v).mem = v.mem ∧ InLayer (checked v) l ∧
    Lower.Accepted (query p l xs n) (checked v) pair := by
  have eq : v.getReg .x10 = 1 := h.result
  refine ⟨symRun_sound layerFlagRun layerFlag_at v h.pc (by trivial),?_,rfl,
    h.regs.keep (fun rr _ => by cases rr <;> rfl),(h.win _ rfl).move rfl⟩
  simp only [checked,Result.toState,SymState.toState_pc,layerFlagRun.res,E.eval,CmpOp.eval,eq]
  rfl

theorem layer_fail (entry : AttemptEntry (Init.region seed t) t m r i left a b d s)
    (hl : l < 3) (st : Stable s u) (push : Pushed s u)
    (h : Searched u v d.1 l n xs none) :
    Within signImage v (pure (Sum.inl (l+1) : ℕ ⊕ Sig)) 17
      (AttemptResult (Init.region seed t) t m r i left a b d) := by
  obtain ⟨k,pc⟩ := check_none h
  have ex : Exit s (checked v) (l+1) :=
    ⟨pc,h.regs.r2,h.regs.r9,push.keep (fun q e f => h.frame q e f),
      fun q hq => st.trans h.stable q hq⟩
  obtain ⟨ret,post⟩ := failure entry ex (by omega)
  exact Within.prefix_steps (k.trans ret)
    (Within.ret (P:=AttemptResult (Init.region seed t) t m r i left a b d) (.inl (l+1)) post)
    (e:=17) le_rfl le_rfl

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

def LookupSpec (p : Pos) (l : ℕ) (n : Node) (c : ℕ) :=
  ∀ xs : List Leaf, xs.length = N l → SearchReady p l xs n c

def layerQuery (p : Pos) (l : ℕ) (xs : List Leaf) (n : Node) :=
  fullU (up (context p l (xs.map Leaf.node)) p l)
    (judge (l+1) (n.toNat % CT (l+1))) (treeShape l) (ht l)

structure Made (s v : MachineState) (p : Pos) (l : ℕ) (n : Node) (xs : List Leaf)
    (out : Option (VT × VT)) : Prop where
  evidence : ∃ u, LowerMake.Returned s u p l sp xs ∧ Searched u v p l n xs out
  stable : Stable s v
  stack : slots s v

theorem run_made (hl : l < 3) (h : InLayer s l) (spc : s.getReg .x1 = 0x2214)
    (mk : LowerMake.Returned s u p l sp xs) (data : Init.Data seed t s)
    (path : Digits.PathData s p) (sib : SiblingAt s (l+1) n)
    (fallback : LookupSpec p l n c) :
    Within signImage u (layerQuery p l xs n) (49+(c+estimated l))
      (fun v y => Made s v p l n xs y) := by
  obtain ⟨stable,frame⟩ := make_stable hl mk
  have run := call_search hl h spc mk data path sib (fallback xs mk.length)
  rw [exact_search_cost] at run
  exact run.weaken le_rfl fun _ _ z => ⟨⟨_,mk,z⟩,stable.trans z.stable,frame.trans z.frame⟩

theorem made_fail (entry : AttemptEntry (Init.region seed t) t m r i left a b d s)
    (hl : l < 3) (st : Stable s u) (push : Pushed s u)
    (h : Made u v d.1 l n xs none) :
    Within signImage v (pure (Sum.inl (l+1) : ℕ ⊕ Sig)) 17
      (AttemptResult (Init.region seed t) t m r i left a b d) := by
  obtain ⟨w,mk,sr⟩ := h.evidence
  obtain ⟨stable,frame⟩ := make_stable hl mk
  exact layer_fail entry hl (st.trans stable) (push.keep frame) sr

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


variable {s u v z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

open AVL.SignerFill.Model
open S2769 (VT fullU)
variable {xs : List Leaf} {g : Lower.Config} {out : Option (VT × VT)} {c : ℕ}

def recovered (p : Pos) (l : ℕ) (xs : List Leaf) (pair : VT × VT) : OpenLayer :=
  let path := topPath p l pair
  ⟨(xs.getD (sibIndex p l) default).node,path.1,path.2,
    (xs.getD (HT.leaf p l) default).chains.map Chain.cut⟩

def reread (p : Pos) (l : ℕ) (xs : List Leaf) (pair : VT × VT) :
    OracleComp HashSpec (Option (OpenLayer × List ℕ)) := do
  let ans ← ask (HT.wordBlock p (l+1) 0 (nodes pair))
  pure (some (recovered p l xs pair,HT.unrank (w (l+1)) (L (l+1)) (V (l+1))
    (ans.toNat % 2^144 % NX (l+1))))

def afterSearch (p : Pos) (l : ℕ) (xs : List Leaf) :
    Option (VT × VT) → OracleComp HashSpec (Option (OpenLayer × List ℕ))
  | none => pure none
  | some pair => reread p l xs pair

theorem tree_eq (seed : Seed) (p : Pos) (l : ℕ) (o : Contest.Saved) (ds : List ℕ) (n : Node) :
    traceTree seed p l o ds n = (remainingM seed p l ds o >>= fun xs =>
      layerQuery p l xs n >>= afterSearch p l xs) := by
  unfold traceTree
  apply congrArg (Bind.bind (remainingM seed p l ds o))
  funext xs
  apply congrArg (Bind.bind (layerQuery p l xs n))
  funext y
  cases y <;> rfl

variable {P : MachineState → Option (OpenLayer × List ℕ) → Prop} {cost : ℕ}

/-- Compose both search outcomes with the successful path extractor. -/
theorem run_tree (hl : l < 3) (h : InLayer s l) (spc : s.getReg .x1 = 0x2214)
    (input : LowerMake.Input s seed p l sp ds o) (data : Init.Data seed t s)
    (path : Digits.PathData s p) (sib : SiblingAt s (l+1) n)
    (fallback : LookupSpec p l n c)
    (miss : ∀ u xs, Made s u p l n xs none → P u none)
    (take : ∀ u xs pair, Made s u p l n xs (some pair) →
      Within signImage u (reread p l xs pair) cost P) :
    Within signImage s (traceTree seed p l o ds n)
      (LowerMake.makeCost p l+(49+(c+estimated l)+cost)) P := by
  rw [tree_eq]
  refine Within.bind (LowerMake.make_leaves input) ?_
  intro u xs mk
  refine Within.bind (run_made hl h spc mk data path sib fallback) ?_
  intro v y z
  cases y with
  | none =>
    exact (Within.ret (P:=P) none (miss v xs z)).weaken (Nat.zero_le _) (fun _ _ ok => ok)
  | some pair => exact take v xs pair z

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

def noOverwrite (l : ℕ) (q : Word) :=
  (q.toNat < 16768000 ∨ 16769088 ≤ q.toNat) ∧
    (q.toNat < 362048 ∨ 362656 ≤ q.toNat) ∧
    (l = 2 ∨ q.toNat < frameLow (l+1) ∨ frameLow (l+1)+600 ≤ q.toNat) ∧
    (q.toNat < 364480+16*l ∨ 364496+16*l ≤ q.toNat)

def savedFrame (l : ℕ) (s u : MachineState) :=
  ∀ q : Word, noOverwrite l q → u.getMem q = s.getMem q

theorem savedFrame.meta (hl : l < 3) (e : savedFrame l s u) :
    Stable s u ∧ slots s u := by
  constructor
  · intro q hq
    unfold fixed at hq
    apply e
    unfold noOverwrite frameLow
    by_cases last : l = 2
    · subst l
      omega
    · omega
  · intro q hl hh
    apply e
    unfold noOverwrite frameLow
    omega

theorem savedFrame.cache (hl : l < 3) (e : savedFrame l s u) (h : Loaded s p l o) :
    Loaded u p l o := by
  refine h.keep hl (fun q hq => e q ?_)
  unfold hasSaved frameLow at hq
  unfold noOverwrite frameLow
  omega

theorem savedFrame.digits (hl : l < 3) (e : savedFrame l s u) (h : LowerLeaf.Digits s l ds) :
    LowerLeaf.Digits u l ds := by
  refine ⟨h.size,h.bound,?_,?_⟩
  · intro c hc
    rw [e _ ?_,h.data c hc]
    have hn := (LowerLeaf.length_limit (by omega : l < 4)).2
    have addr : (digitsAt c).toNat = 1887312+8*c := by
      rw [digitsAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold noOverwrite frameLow
    omega
  · rw [e _ ?_,h.offset]
    unfold noOverwrite frameLow
    rw [LowerLeaf.cut_offset_addr (by omega : l < 4)]
    omega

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

structure Ahead (s u : MachineState) (l : ℕ) (n : Node) : Prop where
  pc : u.pc = 0x2208
  regs : InLayer u l
  sib : SiblingAt u (l+1) n
  frame : savedFrame l s u

theorem prep_saved (h : InLayer s l) (link : s.getReg .x1 = 0x2208)
    (hl : l+1 < 3) (post : LowerSave.Returned s u (l+1) sp o) :
    Ahead s u l o.leaf.node := by
  refine ⟨by rw [post.pc,link];rfl,h.keep (callee post.regs),post.sibling,?_⟩
  rintro q ⟨st,co,b,sh⟩
  exact post.frame q st co (by omega) (by omega)

theorem prep_top (h : InLayer s 2) (link : s.getReg .x1 = 0x2208)
    (post : TopCopied s u n) : Ahead s u 2 n := by
  refine ⟨by rw [post.pc,link];rfl,h.keep (callee post.regs),post.sibling,?_⟩
  rintro q ⟨st,_,_,sh⟩
  exact post.mem q (by unfold copied;omega) (by omega)

theorem saved_same {l : ℕ} (eq : u.mem = s.mem) : savedFrame l s u :=
  fun q _ => congrFun eq q

theorem savedFrame.trans (h : savedFrame l s u) (e : savedFrame l u v) : savedFrame l s v :=
  fun q hq => (e q hq).trans (h q hq)

theorem Ahead.before (h : Ahead u v l n) (eq : u.mem = s.mem) : Ahead s v l n :=
  ⟨h.pc,h.regs,h.sib,(saved_same eq).trans h.frame⟩

theorem save_ahead (h : AtHead s l) (hl : l+1 < 3)
    (data : Init.Data seed t s) (path : Digits.PathData s p) :
    Within signImage s (saveM seed p (l+1)) 524405
      (fun u o => Ahead s u l o.leaf.node ∧ Loaded u p (l+1) o) := by
  obtain ⟨u,steps,mem,regs,pc,arg,link⟩ := save_next h
  have su : Stable s u := fun q _ => congrFun mem q
  have v := su.path path
  have input := save_input (su.data data) v pc hl regs.r2 arg
  refine (Within.prefix_steps steps (LowerSave.save_spec input) (e:=5) le_rfl le_rfl).weaken le_rfl ?_
  intro w o ret
  exact ⟨(prep_saved regs link hl ret).before mem,load_saved ret hl v⟩

theorem top_ahead (h : AtHead s 2) (data : Init.Data seed t s) (path : Digits.PathData s p) :
    Within signImage s (siblingM seed t p 3) 37 (fun u n => Ahead s u 2 n) := by
  obtain ⟨u,steps,mem,regs,pc,arg,link⟩ := save_next h
  have su : Stable s u := fun q _ => congrFun mem q
  have run := top_save pc regs.r2 arg (su.path path) (su.data data)
  exact (Within.prefix_steps steps run (e:=5) le_rfl le_rfl).weaken le_rfl
    fun _ _ z => (prep_top regs link z).before mem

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

structure RowEntry (s u : MachineState) (seed : Seed) (t : Top) (p : Pos) (l : ℕ)
    (o : Contest.Saved) (ds : List ℕ) (n : Node) : Prop where
  regs : InLayer u l
  link : u.getReg .x1 = 0x2214
  input : LowerMake.Input u seed p l sp ds o
  data : Init.Data seed t u
  path : Digits.PathData u p
  sib : SiblingAt u (l+1) n
  frame : savedFrame l s u

theorem start_rows (hl : l < 3) (h : Ahead s u l n)
    (loaded : Loaded s p l o) (data : Init.Data seed t s)
    (path : Digits.PathData s p) (digits : LowerLeaf.Digits s l ds) :
    ∃ v, Steps signImage u 3 3 v ∧ v.mem = u.mem ∧ RowEntry s v seed t p l o ds n := by
  obtain ⟨v,hv,eq,regs,pc,arg,link⟩ := call_make h.regs h.pc
  have fr := h.frame.trans (saved_same eq)
  have st := (fr.meta hl).1
  have sib : SiblingAt v (l+1) n := by
    unfold SiblingAt MachineState.getMem
    rw [eq];exact h.sib
  have dv := st.data data
  have pv := st.path path
  exact ⟨_,hv,eq,regs,link,make_input (fr.cache hl loaded) hl dv pv
    (fr.digits hl digits) pc regs.r2 arg,dv,pv,sib,fr⟩

variable {P : MachineState → Option (OpenLayer × List ℕ) → Prop} {cost : ℕ}

def layerCost (p : Pos) (l c cost : ℕ) :=
  3+(LowerMake.makeCost p l+(49+(c+estimated l)+cost))

theorem at_layer (hl : l < 3) (h : Ahead s u l n) (loaded : Loaded s p l o)
    (data : Init.Data seed t s) (path : Digits.PathData s p) (digits : LowerLeaf.Digits s l ds)
    (fallback : LookupSpec p l n c)
    (miss : ∀ v w xs, RowEntry s v seed t p l o ds n → v.mem = u.mem →
      Made v w p l n xs none → P w none)
    (take : ∀ v w xs pair, RowEntry s v seed t p l o ds n → v.mem = u.mem →
      Made v w p l n xs (some pair) → Within signImage w (reread p l xs pair) cost P) :
    Within signImage u (traceTree seed p l o ds n) (layerCost p l c cost) P := by
  obtain ⟨v,steps,mem,entry⟩ := start_rows hl h loaded data path digits
  exact Within.prefix_steps steps (run_tree hl entry.regs entry.link entry.input entry.data entry.path
    entry.sib fallback (fun _ _ => miss _ _ _ entry mem) (fun _ _ _ => take _ _ _ _ entry mem))
    (e:=3) le_rfl le_rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical)
open KeyRoot.Search.Queue.World (SubtreeAt)
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 950000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i g k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}

/-- The root compares a record ID with the length of the original
lazy prefix. Expose uniqueness in the same ledger that supplies the ID. -/
def Single (vs : List Node) (xs : List VT) := ∀ x ∈ xs, vs.count x.val = 1

structure ExactRow (u : MachineState) (tree : Tr) (a : KeyRoot.Search.Init.Args) (st : St)
    (out : Lists) : Prop where
  distinct : DistinctVals out.2
  values : ∃ vs, seen st <+: vs ∧ vs.length ≤ 2*tree.cap ∧
    RowLedger u a.t (kBase tree a) vs ∧ RowResult u a.t (kBase tree a) tree.cap vs out ∧
    Single vs out.2

structure ExactDone (s : MachineState) (sp : ℕ) (tree : Tr) (a : KeyRoot.Search.Init.Args)
    (st : St) (f : MachineState) (out : Lists) : Prop where
  returned : Returned s f
  status : f.getReg .x10 = 0
  outer : ∀ p : Word, sp+416 ≤ p.toNat → f.getMem p = s.getMem p
  frame : BatchScope s f tree a
  rows : ExactRow f tree a st out

theorem single_joined (es : Entries) (F : List Key) (C : List VTKey) :
    Single (es.map Prod.snd) (joinedLists es F C).2 := by
  intro x hx
  exact beq_iff_eq.mp (List.mem_filter.mp hx).2

structure ExactJoin (d : DiscPlan) (xs ys : List VT) (o s : MachineState) (es : Entries)
    (f : MachineState) (out : Lists) : Prop where
  returned : Returned o f
  status : f.getReg .x10 = 0
  outer : ∀ p : Word, d.sp+416 ≤ p.toNat → f.getMem p = o.getMem p
  distinct : DistinctVals out.2
  ledger : ∃ u final, JoinEffects d xs ys s es u final ∧ f.mem = u.mem ∧
    es <+: final ∧ final.length ≤ 2*d.cap ∧ RowResult f d.ix d.base d.cap (final.map Prod.snd) out ∧ Single (final.map Prod.snd) out.2

theorem AtHistory.runExact (atH : AtHistory o s dp.sp dp.ix dp.m)
    (ok : dp.Safe) (space : BatchRoom dp.sp) (mid : dp.m = dp.base/2)
    (prior : Data o dp.pos dp.l dp.tree dp.a (.join es st₁ st₂ ws zs ps'))
    (state : JoinPrepared dp o s es lc rc xs ys) (input : List Node)
    (stk : o.getReg .x2 = cell (batchBase dp.sp) 28) (ret : Link (o.getReg .x1)) :
    Within signImage s (afterChildren (context dp.pos dp.l input) dp.a.k dp.a.i dp.b dp.cap es
        (dp.left.first,xs) (dp.right.first,ys))
      (dp.work xs ys es + 15) (ExactJoin dp xs ys o s es) := by
  have both := atH.loops ok space mid prior state input
  have safe := state.kids.safe ok mid (distinct_take state.distinctL state.distinctR)
  let out := fun final => joinedLists final dp.full (dp.clean xs ys).full
  have run : Within signImage s
      (out <$> dp.add input (dp.full ++ (dp.clean xs ys).full.map pairInputKey) es)
      (dp.work xs ys es + 15) (ExactJoin dp xs ys o s es) := by
    apply Within.map (Q:=ExactJoin dp xs ys o s es)
      (P:=fun f final => ExactJoin dp xs ys o s es f (out final)) _ out (fun _ _ h => h)
    have kept : Within signImage s _ _ (fun u final => JoinEffects dp xs ys s es u final ∧ es <+: final) :=
      within_invariant both (KeyRoot.Search.Replay.extend_mem _ _ _ _ _)
    apply kept.suffix_steps
    rintro u final ⟨h,pre⟩
    obtain ⟨_,_,_,_,_,_,tr⟩ := h.steps
    obtain ⟨pc,status,rsp,rows,size,uniq⟩ := tr.results state.distinctL state.distinctR
    obtain ⟨f,uf,back,reg,mem,outer⟩ := atH.pop space pc (rsp.trans atH.spAt.symm)
      (h.stack ok safe space) stk ret
    have frame := BucketFrame.ofMem (start:=0) (n:=0) (base:=0) (endId:=0) mem
    exact ⟨f,15,15,uf,le_rfl,le_rfl,back,reg.trans status,outer,uniq,u,final,h,mem,pre,size,
      frame.rowResult rows,single_joined final dp.full (dp.clean xs ys).full⟩
  rw [map_eq_bind_pure_comp] at run
  exact run


theorem ExactJoin.done (h : ExactJoin dp xs ys o s es f out)
    (ok : dp.Safe) (safe : (dp.clean xs ys).Safe) (mid : dp.m = dp.base/2)
    (earlier : BatchScope o s dp.tree dp.a) :
    ExactDone o dp.sp dp.tree dp.a (.join es st₁ st₂ ws zs ps') f out := by
  obtain ⟨u,final,effects,mem,pre,size,rows,single⟩ := h.ledger
  have frame := (effects.batch ok safe mid).toScope ok.ne
  refine ⟨h.returned,h.status,h.outer,earlier.trans (frame.trans (.low (fun _ _ =>
    mem_same mem _))),h.distinct,final.map Prod.snd,pre.map _,by rw [List.length_map];exact size,
    ?_,rows,single⟩
  obtain ⟨_,_,_,_,_,_,tr⟩ := effects.steps
  obtain ⟨_,_,_,_,_,_,endState⟩ := tr.steps
  obtain ⟨v,_,ready,a⟩ := endState.effects
  have bank : RowLedger v dp.ix dp.base (final.map Prod.snd) := ⟨ready.data.stored,ready.data.book⟩
  exact bank.arrays (a.trans (.ofMem mem)) ok.high

theorem ExactRow.keep (old : ExactRow s tree arg st out) (h : BatchFrame s u ix lo stop)
    (sep : SeparateRow ix arg.t) (lim : kBase tree arg+2*tree.cap ≤ lo) :
    ExactRow u tree arg st out := by
  obtain ⟨vs,pre,size,bank,rows,single⟩ := old.values
  exact ⟨old.distinct,vs,pre,size,bank.move h (sep _ (Below.self _)) (.inl (by omega)),
    h.rows rows sep lim size,single⟩

theorem ExactRow.move (old : ExactRow s tree arg st out) (h : PairMemory s u) :
    ExactRow u tree arg st out := by
  obtain ⟨vs,pre,size,bank,rows,single⟩ := old.values
  obtain ⟨_,_,rep⟩ := bank.book.tree
  have bound := rep.layout.2.2.2.2
  exact ⟨old.distinct,vs,pre,size,
    ⟨fun _ hi => h.value (by omega) (bank.stored _ hi),h.book bank.book⟩,h.rowResult rows,single⟩

theorem BothDone.finishExact (h : BothDone s u arg b lt rt st₁ st₂ zL zR)
    (space : BatchRoom sp) (site : SignerFill.Model.Site l (.join b cap lt rt) arg) (ne : arg.t ≠ 1)
    (src : BeforeTree s pos l (.join b cap lt rt) arg (.join es st₁ st₂ ws zs ps'))
    (well : Well (.join b cap lt rt) false (.join es st₁ st₂ ws zs ps'))
    (atH : AtHistory s u sp arg.t (joinBase arg b cap lt rt/2))
    (stk : s.getReg .x2 = cell (batchBase sp) 28) (ret : Link (s.getReg .x1)) (input : List Node) :
    Within signImage u (afterChildren (context pos l input) arg.k arg.i b cap es zL zR)
      (joinLimit b cap lt rt) (ExactDone s sp (.join b cap lt rt) arg (.join es st₁ st₂ ws zs ps')) := by
  obtain ⟨frame,vs,rs,ok,prep⟩ := h.prepare space site ne src well
  have safe := prep.kids.safe ok rfl (distinct_take prep.distinctL prep.distinctR)
  have run := AtHistory.runExact (dp:=childPlan sp pos l arg b cap lt rt vs rs zL zR)
    atH ok space rfl src.here.data prep input stk ret
  exact run.weaken (childPlan_cost prep) (fun _ _ post => post.done ok safe rfl frame)

def ExactAlgorithm (tree : Tr) := ∀ {s : MachineState} {sp l : ℕ} {link : Word} {pos : Pos}
    {input : List Node} {arg : KeyRoot.Search.Init.Args} {st : St},
    Call s arg.t link → Link link → BatchRoom sp → 12859520+304+224*arg.k ≤ sp →
    s.getReg .x2 = cell (batchBase sp) 28 → SignerFill.Model.Site l tree arg → arg.t ≠ 1 →
    SignerFill.Model.Ranges l → Buffer s l input → BeforeTree s pos l tree arg st →
    Well tree false st → Within signImage s (batchM (context pos l input) tree arg.k arg.i st)
      (batchBound tree) (ExactDone s sp tree arg st)


theorem exact_algorithm (b cap : ℕ) (lt rt : Tr) : ExactAlgorithm (.join b cap lt rt) := by
  intro s sp l link pos input a st call ret space deep stk site ne ranges buf src well
  cases st with
  | tip => cases well
  | join es x y xs ys zs =>
    let calls := batchCalls (recursiveBatch lt) (recursiveBatch rt) space deep site ne ranges buf src well
    rw [batchBound]
    apply batch_join_children call space stk site ne src.here.data.toStatic site.second.high calls
    intro w L R u prior atH saved
    have both : BothDone s w a b lt rt x y L R := prior
    exact (both.dispatched space saved).finishExact space site ne src well atH stk
      (by rw [call.link];exact ret) input

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical)
open KeyRoot.Search.Queue.World (SubtreeAt)
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 950000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i g k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
open SignerFill.Model.Lower (Hold Safe)
variable {old : List VT} {endId : ℕ}

/-- The old ID segment matches membership in the lazy prefix, for
each value returned by the clean pass. -/
theorem prefix_test (pre : input <+: vs) (hi : i < vs.length) (eq : vs[i] = x)
    (only : vs.count x = 1) : i < input.length ↔ x ∈ input := by
  constructor
  · intro lt
    rw [← eq,← pre.getElem lt]
    exact List.getElem_mem _
  · intro mem
    rw [SignerFill.Model.uniqueIndex hi eq only]
    obtain ⟨ys,rfl⟩ := pre
    rw [List.idxOf_append,if_pos mem]
    exact List.idxOf_lt_length_of_mem mem

structure Tagged (s : MachineState) (t lo : ℕ) (old xs : List VT) : Prop where
  high : t < 1024
  base : s.getMem (rowAddr t 5) = word lo
  size : s.getMem (rowAddr t 11) = word xs.length
  oldEnd : lo+old.length ≤ 160000
  limit : xs.length ≤ 7859
  stop : lo/2+xs.length ≤ 86000
  read : ∀ i, (hi : i < xs.length) → ∃ id,
    s.getWord32 (ptr32 cleanBase (lo/2+i)) = BitVec.ofNat 32 id ∧
    Record s t id xs[i] ∧ (id < lo+old.length ↔ xs[i].val ∈ old.map VT.val)

theorem ExactRow.classify (r : ExactRow s tree arg st out)
    (pre : old.map VT.val <+: seen st) :
    Tagged s arg.t (kBase tree arg) old out.2 := by
  obtain ⟨vs,start,size,bank,res,unique⟩ := r.values
  have incl := pre.trans start
  have len := incl.length_le
  rw [List.length_map] at len
  obtain ⟨_,_,rep⟩ := bank.book.tree
  have full := rep.layout.2.2.2.2
  refine ⟨res.high,res.base,res.cc,by omega,res.cs.trans res.limit,res.end_bound,?_⟩
  intro j hj
  obtain ⟨id,read,lo,hi,data,record⟩ := res.clean j hj
  obtain ⟨k,rfl,hk⟩ : ∃ k, id = kBase tree arg+k ∧ k < vs.length :=
    ⟨id-kBase tree arg,by omega,by omega⟩
  have eq : vs[k] = out.2[j].val :=
    BitVec.eq_of_toNat_eq ((Triple.value (bank.stored _ hk)).trans (Triple.value data.value).symm)
  have test := prefix_test incl hk eq (unique _ (List.getElem_mem hj))
  rw [List.length_map] at test
  exact ⟨_,read,record,by rw [Nat.add_lt_add_iff_left];exact test⟩

theorem Tagged.keep (a : Tagged s t lo old xs) (mem : Hold s u) : Tagged u t lo old xs := by
  have eq (j : ℕ) (hj : j < 14) : u.getMem (rowAddr t j) = s.getMem (rowAddr t j) := by
    rw [row_at];exact mem.field t j a.high hj
  refine ⟨a.high,(eq 5 (by decide)).trans a.base,(eq 11 (by decide)).trans a.size,
    a.oldEnd,a.limit,a.stop,?_⟩
  intro i hi
  obtain ⟨id,rd,r,test⟩ := a.read _ hi
  refine ⟨id,?_,mem.archive _ _ _ r,test⟩
  have ok : lo/2+i < 86000 := by have := a.stop;omega
  rw [MachineState.getWord32,mem.safe _ (by
    rw [SignerFill.Model.Lower.Safe,alignToDword_toNat,ptr32_nat cleanRoom ok.le];unfold cleanBase;omega)]
  exact rd

theorem Tagged.bucket (a : Tagged s t lo old xs) (m : BucketFrame s u start n base endId) :
    Tagged u t lo old xs := by
  refine ⟨a.high,(m.discRow a.high (by decide)).trans a.base,
    (m.discRow a.high (by decide)).trans a.size,a.oldEnd,a.limit,a.stop,?_⟩
  intro j hj
  obtain ⟨id,rd,r,test⟩ := a.read _ hj
  exact ⟨id,(m.discArray .clean (by have := a.stop;omega)).trans rd,m.archive _ _ _ r,test⟩

theorem ExactDone.basic (a : ExactDone s sp tree arg st u out) : BatchDone s sp tree arg st u out := by
  obtain ⟨vs,pre,size,bank,rows,-⟩ := a.rows.values
  exact ⟨a.returned,a.status,a.outer,a.frame,a.rows.distinct,vs,pre,size,bank,rows⟩

theorem exact_children (h : treeShape l = .join b cap lt rt) (hl : l < 3) :
    ExactAlgorithm lt ∧ ExactAlgorithm rt := by
  interval_cases l <;> cases h <;> exact ⟨exact_algorithm _ _ _ _,exact_algorithm _ _ _ _⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}

def sent (u : MachineState) := TopBatch.mBatchRun.res.toState u

theorem sent_mem (u : MachineState) (q : Word) (a : q ≠ 3286400) (b : q ≠ 3286408) :
    (sent u).getMem q = u.getMem q := by
  simp only [sent,Result.toState,SymState.toState_getMem,TopBatch.mBatchRun.res,memEval,Addr.eval,E.eval,
    show (3286400#64) = (3286400:Word) by rfl,show (3286408#64) = (3286408:Word) by rfl,
    if_neg a,if_neg b]

theorem sent_same
    (area : Area) (free : ¬ area.row 0) : Same f (sent f) area := by
  have keep (q : Word) (away : q.toNat < 3286400 ∨ 3286416 ≤ q.toNat) :
      (sent f).getMem q = f.getMem q := by
    apply sent_mem f q
    · rintro rfl;exact (by decide : ¬ ((3286400:Word).toNat < 3286400 ∨ 3286416 ≤ (3286400:Word).toNat)) away
    · rintro rfl;exact (by decide : ¬ ((3286408:Word).toNat < 3286400 ∨ 3286416 ≤ (3286408:Word).toNat)) away
  have fieldEq (i j : ℕ) (hi : i < 1024) (hj : j < 14) :
      (sent f).getMem (SignerFill.field i j) = f.getMem (SignerFill.field i j) := by
    have a := keep (rowAddr i j) (by rw [row_nat hi hj];omega)
    rw [row_at] at a;exact a
  have vals (i : ℕ) (x : Node) (hi : i < 160000) (old : SignerInsert.Value f i x) :
      SignerInsert.Value (sent f) i x :=
    old.move hi (fun _ a _ _ => keep _ (by rw [a.nat];omega))
  have archive : Archive f (sent f) := by
    refine SignerFill.Model.Archive.ofRows (keep _ (.inl (by decide)))
      (fun _ hi => fieldEq _ _ hi (by decide)) (fun _ hi => fieldEq _ _ hi (by decide)) vals ?_
    intro i hi
    obtain ⟨_,_,kids,_,_,eq⟩ := Unwind.valueValid hi
    have low := (Unwind.valueValid hi).2.2.2.1
    exact keep _ (by rw [kids.nat];omega)
  refine ⟨archive,fun i hi _ => .isolated hi (fun _ _ _ => keep _ (by omega)),
    fun _ => SignerFill.Model.dirtyEq (keep _ (.inl (by decide))),
    fun _ _ => keep _ (by omega),fun z => (free z).elim,fun _ _ hi hj _ => fieldEq _ _ hi hj,
    fun _ _ hi _ old => vals _ _ hi old,
    fun _ _ _ _ _ _ rep => rep.stable (fun _ low _ => keep _ (.inr low)),?_,?_,?_,?_⟩
  · intro j hj _
    have ok := SignerFill.keyBounds hj
    rw [SignerFill.entry,SignerFill.key,MachineState.getWord32,keep _ (by rw [ok.1.floor];omega)]
    rfl
  · intro j hj _
    have ok := SignerFill.tailBounds hj
    rw [SignerFill.lastId,SignerFill.tail,MachineState.getWord32,keep _ (by rw [ok.1.floor];omega)]
    rfl
  · intro j hj _
    have ok := SignerFill.linkBounds hj
    rw [SignerFill.nextId,show KeyRoot.Search.ptr32 SignerFill.nextBase j = addr (SignerFill.nextBase+4*j) from rfl,
      MachineState.getWord32,keep _ (by rw [ok.1.floor];omega)]
    rfl
  · intro _ d pairCode hd ht
    have ok := SignerFill.bucketBounds hd ht
    rw [half,MachineState.getHalfword,keep _ (by rw [ok.1.floor];omega)]
    rfl

abbrev lhs (g : LowerCfg) := kLeft (Alloc.start g.l) g.b
abbrev rhs (g : LowerCfg) := kRight (Alloc.start g.l) g.b g.lt
abbrev firstLo (g : LowerCfg) := kBase g.lt (lhs g)
abbrev secondLo (g : LowerCfg) := kBase g.rt (rhs g)

structure Authority (s u : MachineState) (g : LowerCfg) (h : Half) : Prop
    extends Shield s u g where
  oldL : u.getMem 3286400 = addr h.xs.length
  oldR : u.getMem 3286408 = addr h.ys.length
  limit : u.getMem (rowAddr 1 0) = addr g.n
  zero : u.getMem (rowAddr 1 11) = 0

structure Sent (s u : MachineState) (g : LowerCfg) (n k : ℕ) (h : Half) : Prop
    extends Authority s u g h, Counts u n k where
  call : Call u 1 0x2cb8
  sp : u.getReg .x2 = 16768864
  flag : u.getMem (rowAddr 1 4) = 0
  mid : u.getMem (rowAddr 1 5) = 0
  first : BeforeTree u g.pos g.l g.lt (lhs g) h.l
  second : BeforeTree u g.pos g.l g.rt (rhs g) h.r

theorem sent_counts (a : Backup s u g n k h) :
    (sent u).getMem 3286400 = addr h.xs.length ∧ (sent u).getMem 3286408 = addr h.ys.length := by
  obtain ⟨_,cur,_,state⟩ := a.data
  rw [SignerFill.Model.waiting,Physical] at state
  have count : u.getMem (2531704+160#64) = addr (h.xs.length+h.ys.length) := state.2.1.count
  have sizes := SignerFill.Model.semanticLengths cur
  have bounds := a.site.first.room a.site.childIndices.1
  have bounds' := a.site.second.room a.site.childIndices.2
  have := bounds.last
  have := bounds'.last
  have bal := cur.order.balance
  have eq : (sent u).getMem 3286400 = (u.getMem (2531704+160#64)+1#64) >>> 1 ∧
      (sent u).getMem 3286408 = u.getMem (2531704+160#64) >>> 1 := by
    simp only [sent,Result.toState,SymState.toState_getMem,TopBatch.mBatchRun.res,memEval,Addr.eval,E.eval,
      BinOp.eval,a.table]
    constructor <;> rfl
  rw [eq.1,eq.2,count]
  constructor <;> rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  · rw [BitVec.toNat_add,show (1#64).toNat = 1 from rfl,addr,addr,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  · rw [addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

theorem send_backup (a : Backup s u g n k h) (hl : g.l < 3) :
    Steps signImage u 11 11 (sent u) ∧ Sent s (sent u) g n k h := by
  have ok : TopBatch.mBatchRun.res.obligs u := by
    simp only [Result.obligs,TopBatch.mBatchRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.table]
    all_goals decide
  obtain ⟨_,cur,_,state⟩ := a.data
  rw [SignerFill.Model.waiting,Physical] at state
  have low (q : Word) (h : q.toNat < 3286400 ∨ 3286416 ≤ q.toNat) :
      (sent u).getMem q = u.getMem q := by
    apply sent_mem
    all_goals rintro rfl;exact absurd h (by decide)
  have frame := a.toShield.move (v:=sent u) hl
    (fun q h => low _ (by unfold SignerFill.Model.Lower.Payload at h;omega))
    (low _ (by decide)) (fun _ _ => low _ (by omega))
  have zero {tree : Tr} {arg : KeyRoot.Search.Init.Args}
      (site : SignerFill.Model.Site g.l tree arg) : EmptyCounts (sent u) arg.t :=
    (a.empty site).move site.high (sent_same SignerFill.Model.Lower.area (by change ¬1<0;decide))
  have left := state.2.2.1.copy a.site.first cur.left (sent_same (f:=u) _
    (by change ¬ Below 2 0;intro e;have := e.le;omega))
  have right := state.2.2.2.copy a.site.second cur.right (sent_same (f:=u) _
    (by change ¬ Below 3 0;intro e;have := e.le;omega))
  have eq := sent_counts a
  refine ⟨symRun_sound TopBatch.mBatchRun TopBatch.mBatch_at _ a.pc ok,
    ⟨⟨frame,eq.1,eq.2,?_,(zero a.site).2⟩,
      ⟨(low _ (by decide)).trans a.count,(low _ (by decide)).trans a.skip,a.small⟩,?_,a.sp,
      ?_,?_,BeforeTree.initial left a.site.first zero,BeforeTree.initial right a.site.second zero⟩⟩
  · exact (low _ (by decide)).trans state.1.cap
  · exact ⟨rfl,rfl,rfl⟩
  · exact (low _ (by decide)).trans state.1.flag
  · exact (low _ (by decide)).trans state.1.base

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
open SignerFill.Model (Site)

theorem root_space : BatchRoom 16768448 :=
  ⟨⟨⟨⟨by decide,by decide,by decide⟩,by decide⟩,by unfold room;decide⟩,by decide⟩

theorem Sent.begin (a : Sent s o g n k h) :
    ∃ u, Steps signImage o 31 31 u ∧ Call u 2 0x3fe8 ∧ JoinWait o u 16768448 1 0 ∧
      Stable o u 16768760 16768864 := by
  obtain ⟨v,sv,pc,rsp,fp,id,tree,table,middle,save,mem,_⟩ := enter_steps (t:=1) (p:=batchBase 16768448)
    a.call.pc a.call.tree (by decide) a.sp (batch_room root_space) (by decide)
  rw [if_pos (show o.getMem (rowAddr 1 4) = 0#64 from a.flag)] at pc
  have midAt : v.getReg .x21 = word 0 := by rw [middle,Batch.mid,a.mid];rfl
  obtain ⟨u,vu,step,lhs,rhs,eq,r⟩ := left_steps pc id
  have keep : Stable o u 16768760 16768864 := fun q hq => (congrFun eq q).trans (mem q hq)
  exact ⟨u,sv.trans vu,step,⟨(r _ (by decide)).trans rsp,(r _ (by decide)).trans fp,
    (r _ (by decide)).trans id,(r _ (by decide)).trans tree,(r _ (by decide)).trans midAt,
    (r _ (by decide)).trans table,lhs,rhs,save.move (batch_room root_space) (fun q _ => congrFun eq q),
    fun q hq => keep q (.inr hq)⟩,keep⟩

theorem Authority.frame (a : Authority s u g h) (hl : g.l < 3) (fr : BatchFrame u v ix base stop)
    (gt : 1 < ix) (high : ∀ q : Word, 16768984 ≤ q.toNat → v.getMem q = u.getMem q) :
    Authority s v g h := by
  have off : ¬ Below ix 1 := fun e => (Nat.not_le.mpr gt) e.le
  exact ⟨a.toShield.move hl (fun q ok => fr.pins q (payload_pin ok))
      (fr.globals _ (by decide)) high,
    (fr.pins _ (by unfold SignerFill.Model.SearchPin;decide)).trans a.oldL,
    (fr.pins _ (by unfold SignerFill.Model.SearchPin;decide)).trans a.oldR,
    (fr.row (by decide) (by decide) (.inl off)).trans a.limit,
    (fr.row (by decide) (by decide) (.inl off)).trans a.zero⟩

theorem count_keep (a : Counts u n k) (fr : BatchFrame u v ix base stop) : Counts v n k :=
  ⟨(fr.pins _ (by unfold SignerFill.Model.SearchPin;decide)).trans a.count,
   (fr.pins _ (by unfold SignerFill.Model.SearchPin;decide)).trans a.skip,a.small⟩

theorem bits_small (hl : g.l < 3) (shape : treeShape g.l = .join g.b g.n g.lt g.rt) : g.b ≤ 10 := by
  suffices ∀ l < 3, ∀ b n lt rt, treeShape l = .join b n lt rt → b ≤ 10 from
    this _ hl _ _ _ _ shape
  intro l h b n lt rt he
  interval_cases l <;> cases he <;> decide

theorem first_limit (g : LowerCfg) : firstLo g + 2*g.lt.cap ≤ (rhs g).tid := by
  have := SignerFill.Model.valuesCap g.lt
  rw [firstLo,KeyRoot.Search.Init.base,if_neg (show (lhs g).t ≠ 1 from by change 2 ≠ 1;decide),
    KeyRoot.Search.Init.before]
  change 2 + (values g.lt - 2*g.lt.cap) + 2*g.lt.cap ≤ 2 + values g.lt
  omega

theorem row_sites (src : LowerValid g) :
    SignerFill.Model.Site g.l g.lt (lhs g) ∧ SignerFill.Model.Site g.l g.rt (rhs g) := by
  have r : SignerFill.Model.Site g.l (.join g.b g.n g.lt g.rt) (Alloc.start g.l) :=
    ⟨by have := src.hl;omega,by rw [src.shape];exact .here _ _⟩
  exact ⟨r.first,r.second⟩

theorem Sent.bucket (a : Sent s o g n k h) (src : LowerValid g)
    (fr : BatchFrame o u ix base stop) (frame : BatchFrame u v t lo j) :
    BucketRow v 3 (rhs g).bid (2^g.b) := by
  have row := a.second.here.data
  have size : (rhs g).slots = 2^g.b := by
    change fan g.b = _
    rw [fan,min_eq_left (bits_small src.hl src.shape)]
  have upper := (row_sites src).2.upper
  unfold KeyRoot.Search.Init.nextBucket at upper
  rw [size] at upper
  have keep (j) (ok : j < 14) (c : ConstantField j) :
      v.getMem (rowAddr 3 j) = o.getMem (rowAddr 3 j) :=
    (frame.row (by decide) ok (.inr c)).trans (fr.row (by decide) ok (.inr c))
  refine ⟨by decide,by positivity,by omega,(keep _ (by decide) (.inr (by decide))).trans ?_,
    (keep _ (by decide) (.inr (by decide))).trans ?_⟩
  · rw [row_at];exact row.bid
  · rw [row_at,← size];exact row.slots

structure ChildRows (s o u : MachineState) (g : LowerCfg) (n k : ℕ) (h : Half) (L R : Lists) :
    Prop extends Authority s u g h, Counts u n k where
  pc : u.pc = 0x3ff4
  wait : JoinWait o u 16768448 1 0
  bucket : BucketRow u 3 (rhs g).bid (2^g.b)
  first : ExactRow u g.lt (lhs g) h.l L
  second : ExactRow u g.rt (rhs g) h.r R

def LRun (g : LowerCfg) (h : Half) := batchM g.ctx g.lt (ht g.l-1) 0 h.l
def RRun (g : LowerCfg) (h : Half) := batchM g.ctx g.rt (ht g.l-1) 1 h.r

theorem batch_children {post : MachineState → Option VTKey → Prop}
    {next : Lists → Lists → OracleComp HashSpec (Option VTKey)}
    (src : LowerInput s g) (a : Sent s o g n k h) (ranges : Ranges g.l)
    (wl : Well g.lt false h.l) (wr : Well g.rt false h.r)
    (tail : ∀ u L R, ChildRows s o u g n k h L R → Within signImage u (next L R) d post) :
    Within signImage o (do
      let L ← LRun g h
      let R ← RRun g h
      next L R) (31+batchBound g.lt + (3+batchBound g.rt+d)) post := by
  obtain ⟨u,step,call,ctrl,push⟩ := a.begin
  have hl := src.hl
  have low : 12859520+304+224*(ht g.l-1) ≤ 16768224 := by
    generalize g.l = l at hl ⊢;interval_cases l <;> decide
  obtain ⟨lsite,rsite⟩ := row_sites src.toValid
  obtain ⟨il,ir⟩ := exact_children src.shape hl
  have early : BatchScope o u g.lt (lhs g) := .low (fun _ h => push _ (.inl (by omega)))
  have other : BatchFrame o u 3 0 0 := .low (fun _ h => push _ (.inl (by omega)))
  have data := a.toShield.buffer src
  have buf := data.stable lsite.layer push (by decide) (by decide)
  have first := a.first.keep other lsite (by change 2 ≠ 1;decide) second_away (Nat.zero_le _)
  have run := il (arg:=lhs g) call (.inr (.inl rfl)) batched_stack.2.2.1 low
    (ctrl.spAt.trans batched_stack.2.2.2) lsite (by change 2 ≠ 1;decide) ranges buf first wl
  apply (Within.prefix_steps step run le_rfl le_rfl).bind
  intro v L left
  have back := left.basic.child (sp:=16768448) root_space
  obtain ⟨w,stepR,callR,ctrlR,mem⟩ := (ctrl.returned root_space back).right root_space
    (back.pc.trans call.link)
  have fl : BatchScope o w g.lt (lhs g) :=
    (early.trans left.frame).trans (BatchFrame.low (fun _ _ => mem_same mem _))
  have high (p : Word) (h : 16768864 ≤ p.toNat) := ctrlR.outer p h
  have buf' := fl.buffer rsite.layer data (fun p h => high p (by omega))
  have second := a.second.keep fl rsite (by change 3 ≠ 1;decide) first_away le_rfl
  have runR := ir (arg:=rhs g) callR (.inr (.inr rfl)) batched_stack.2.2.1 low
    (ctrlR.spAt.trans batched_stack.2.2.2) rsite (by change 3 ≠ 1;decide) ranges buf' second wr
  apply (Within.prefix_steps stepR runR le_rfl le_rfl).bind
  intro z R right
  have ret := right.basic.child (sp:=16768448) root_space
  have fr : BatchScope v z g.rt (rhs g) :=
    (BatchFrame.low (fun _ _ => mem_same mem _)).trans right.frame
  have old := left.rows.keep fr second_away (first_limit g)
  have auth := a.toAuthority.frame hl fl (by change 1 < 2;decide) (fun _ h => high _ (by omega))
  exact tail z L R ⟨auth.frame hl right.frame (by change 1 < 3;decide)
      (fun _ h => right.outer _ (by omega)),count_keep (count_keep a.toCounts fl) right.frame,
      ret.pc.trans callR.link,ctrlR.returned root_space ret,a.bucket src.toValid fl right.frame,
      old,right.rows⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)

abbrev rootFrame : Word := batchBase 16768448

structure BatchRegs (u : MachineState) : Prop where
  sp : u.getReg .x2 = rootFrame
  fp : u.getReg .x8 = cell rootFrame 28
  root : u.getReg .x9 = word 1
  row : u.getReg .x20 = rowAddr 1 0
  rt : u.getReg .x23 = rowAddr 3 0

structure AfterFrame (s o u : MachineState) (g : LowerCfg) (h : Half) : Prop
    extends Authority s u g h where
  regs : BatchRegs u
  snapshot : Saved o u rootFrame
  left : u.getMem (cell rootFrame 2) = rowAddr 2 0

theorem Authority.kept (a : Authority s u g h) (hl : g.l < 3) (mem : Hold u v)
    (high : ∀ q : Word, 16768984 ≤ q.toNat → v.getMem q = u.getMem q) : Authority s v g h :=
  ⟨a.toShield.move hl (fun q ok => mem.safe _ (SignerFill.Model.Lower.payload_safe ok))
      (mem.safe _ (by unfold SignerFill.Model.Lower.Safe;decide)) high,
    (mem.safe _ (by unfold SignerFill.Model.Lower.Safe;decide)).trans a.oldL,
    (mem.safe _ (by unfold SignerFill.Model.Lower.Safe;decide)).trans a.oldR,
    (mem.safe _ (by unfold SignerFill.Model.Lower.Safe;decide)).trans a.limit,
    (mem.safe _ (by unfold SignerFill.Model.Lower.Safe;decide)).trans a.zero⟩

theorem AfterFrame.kept (a : AfterFrame s o u g h) (hl : g.l < 3)
    (mem : Hold u v) (high : ∀ q : Word, q = cell rootFrame 2 ∨ 16768760 ≤ q.toNat →
      v.getMem q = u.getMem q) (reg : BatchRegs v) :
    AfterFrame s o v g h :=
  ⟨a.toAuthority.kept hl mem (fun _ h => high _ (.inr (by omega))),reg,
   a.snapshot.move (batch_room root_space) (fun q h => high q (.inr h)),
   (high _ (.inl rfl)).trans a.left⟩

structure EnterBucket (s o u : MachineState) (g : LowerCfg) (n k : ℕ) (h : Half) (L R : Lists) :
    Prop extends AfterFrame s o u g h, Counts u n k where
  pc : u.pc = 0x42f0
  keys : u.getReg .x26 = 1891692
  bucket : BucketRow u 3 (rhs g).bid (2^g.b)
  lhs : ExactRow u g.lt (lhs g) h.l L
  rhs : ExactRow u g.rt (rhs g) h.r R

theorem ChildRows.dispatch (r : ChildRows s o u g n k h zL zR) (hl : g.l < 3) :
    ∃ v, Steps signImage u 18 18 v ∧ EnterBucket s o v g n k h zL zR := by
  have ho : bJoinRowRun.res.obligs u := by
    simp only [Result.obligs,bJoinRowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.wait.fp]
    decide
  let a := bJoinRowRun.res.toState u
  have sa : Steps signImage u 11 11 a := symRun_sound bJoinRowRun bJoinRow_at _ r.pc ho
  have pa : a.pc = 0x4020 := by
    simp only [a,Result.toState,SymState.toState_pc,bJoinRowRun.res,E.eval,CmpOp.eval,r.wait.tree]
    rfl
  have eq (q : Word) : a.getMem q =
      if q = cell rootFrame 2 then rowAddr 2 0 else u.getMem q := by
    rw [show a = bJoinRowRun.res.toState u from rfl,Result.toState_getMem]
    simp only [bJoinRowRun.res,memEval,Addr.eval,E.eval,BinOp.eval,r.wait.fp,r.wait.table,r.wait.tree]
    rfl
  have lvl : a.getMem 1891664 = addr g.l := (eq _).trans ((if_neg (by decide)).trans r.level)
  let b := bJoinLayerRun.res.toState a
  have ab : Steps signImage a 4 4 b := symRun_sound bJoinLayerRun bJoinLayer_at _ pa (by trivial)
  have pb : b.pc = 0x41f8 := by
    simp only [b,Result.toState,SymState.toState_pc,bJoinLayerRun.res,E.eval,CmpOp.eval]
    change (if a.getMem 1891664 != 3#64 then 0x41f8#64 else 0x4030#64) = _
    rw [lvl]
    generalize g.l = i at hl ⊢
    interval_cases i <;> decide
  let v := kidNonrootRun.res.toState b
  have bv : Steps signImage b 3 3 v := symRun_sound kidNonrootRun kidNonroot_at _ pb (by trivial)
  have pv : v.pc = 0x42f0 := by
    change (if u.getReg .x9 == 1#64 then 0x42f0#64 else 0x4204#64) = _
    rw [r.wait.tree];rfl
  have rt : v.getReg .x23 = rowAddr 3 0 := by
    change u.getReg .x23 + ((u.getReg .x19 <<< 7) - (u.getReg .x19 <<< 4)) = _
    rw [r.wait.table,r.wait.rhs];rfl
  have low (q : Word) (h : q.toNat < 12859520) : v.getMem q = u.getMem q :=
    (eq _).trans (if_neg (by rintro rfl;exact absurd h (by decide)))
  have high (q : Word) (h : 16768760 ≤ q.toNat) : v.getMem q = u.getMem q :=
    (eq _).trans (if_neg (by rintro rfl;exact absurd h (by decide)))
  have frame : PairMemory u v := PairMemory.low low
  have hold : Hold u v := fun q l _ _ _ _ => low q l
  have key : v.getReg .x26 = 1891692 := rfl
  have mem : v.mem = a.mem := rfl
  have stored : v.getMem (cell rootFrame 2) = rowAddr 2 0 := by
    rw [mem_same mem,eq,if_pos rfl]
  refine ⟨v,(sa.trans ab).trans bv,
    ⟨⟨r.toAuthority.kept hl hold (fun q e => high q (by omega)),
      ⟨r.wait.spAt,r.wait.fp,r.wait.tree,r.wait.row,rt⟩,
      r.wait.saved.move (batch_room root_space) high,stored⟩,
      ⟨(low _ (by decide)).trans r.count,(low _ (by decide)).trans r.skip,r.small⟩,
      pv,key,?_,r.first.move frame,r.second.move frame⟩⟩
  exact ⟨r.bucket.high,r.bucket.pos,r.bucket.limit,(low _ (by decide)).trans r.bucket.base,
    (low _ (by decide)).trans r.bucket.size⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)

def Peer (u : MachineState) (lo : ℕ) (old : List VT) (i : ℕ) (x : VT) :=
  i < 86000 ∧ ∃ id, u.getWord32 (ptr32 cleanBase i) = BitVec.ofNat 32 id ∧
    Record u 3 id x ∧ (id < lo+old.length ↔ x.val ∈ old.map VT.val)

theorem Peer.keep (m : Hold s u) (h : Peer s lo old i peer) : Peer u lo old i peer := by
  obtain ⟨ok,id,read,rec',tag⟩ := h
  refine ⟨ok,id,?_,m.archive _ _ _ rec',tag⟩
  rw [MachineState.getWord32,m.safe _ (by
    rw [SignerFill.Model.Lower.Safe,alignToDword_toNat,ptr32_nat cleanRoom ok.le]
    unfold cleanBase;omega)]
  exact read

theorem Peer.all (m : Hold s u) (h : List.Forall₂ (Peer s lo old) ids ys) :
    List.Forall₂ (Peer u lo old) ids ys := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (Peer.keep m e) ih

def peers (b : ℕ) (x : VT) (ys : List VT) := ys.filter fun y => agree b x.val y.val

theorem Peer.group (cur : VT) (b : ℕ) (tagged : ∀ i, (hi : i < ys.length) →
    Peer s lo old (start+i) ys[i]) :
    List.Forall₂ (Peer s lo old) (group b (cur.val.toNat % 2^b) start ys) (peers b cur ys) := by
  unfold peers
  induction ys generalizing start with
  | nil => exact .nil
  | cons y ys ih =>
    have tail : ∀ i, (hi : i < ys.length) → Peer s lo old (start+1+i) ys[i] := by
      intro i hi
      have a := tagged (i+1) (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm 1] using a
    have eq (x : VT) : agree b cur.val x.val = true ↔ x.val.toNat % 2^b = cur.val.toNat % 2^b := by
      rw [agree,beq_iff_eq];exact eq_comm
    simp only [SignerFill.Model.group,List.filter_cons,eq]
    split
    · exact .cons (tagged 0 (by simp)) (ih tail)
    · exact ih tail

theorem Tagged.group (tag : Tagged s 3 lo old ys) (cur : VT) (b : ℕ) :
    List.Forall₂ (Peer s lo old) (group b (cur.val.toNat % 2^b) (lo/2) ys) (peers b cur ys) := by
  apply Peer.group
  intro i hi
  exact ⟨by have := tag.stop;omega,tag.read _ hi⟩

theorem Peer.head_bound (h : List.Forall₂ (Peer s lo old) ids ys) : headId ids < 86000 := by
  cases h with
  | nil => exact (by decide : 0 < 86000)
  | cons a _ => exact a.1

structure Inventory (s o u : MachineState) (g : LowerCfg) (h : Half) (xs ys : List VT) : Prop
    extends AfterFrame s o u g h where
  source : Tagged u 2 (firstLo g) h.xs xs
  target : Tagged u 3 (secondLo g) h.ys ys
  row : BucketRow u 3 (rhs g).bid (2^g.b)
  buckets : Buckets u (rhs g).bid (secondLo g / 2) g.b ys

theorem BatchRegs.move {mod : List Reg} (r : BatchRegs u)
    (ok : RegsPreserved mod u v)
    (free : ∀ d ∈ ([.x2,.x8,.x9,.x20,.x23] : List Reg), d ∉ mod) :
    BatchRegs v :=
  ⟨(ok _ (free _ (by decide))).trans r.sp,(ok _ (free _ (by decide))).trans r.fp,
   (ok _ (free _ (by decide))).trans r.root,(ok _ (free _ (by decide))).trans r.row,
   (ok _ (free _ (by decide))).trans r.rt⟩

theorem Inventory.keep (r : Inventory s o u g h xs ys) (hl : g.l < 3)
    (m : Hold u v) (high : ∀ q : Word, q = cell rootFrame 2 ∨ 16768760 ≤ q.toNat →
      v.getMem q = u.getMem q) (reg : BatchRegs v) :
    Inventory s o v g h xs ys := by
  refine ⟨r.toAfterFrame.kept hl m high reg,r.source.keep m,r.target.keep m,
    ⟨r.row.high,r.row.pos,r.row.limit,
      (m.safe _ (by unfold SignerFill.Model.Lower.Safe;decide)).trans r.row.base,
      (m.safe _ (by unfold SignerFill.Model.Lower.Safe;decide)).trans r.row.size⟩,?_⟩
  intro tag ht
  have a := r.buckets _ ht
  have small : (rhs g).bid+tag < 160000 := by have := r.row.limit;omega
  exact ⟨m.links a.links,(m.same.entry _ small trivial).trans a.head,
    fun ne => (m.same.last _ small trivial).trans (a.tail ne)⟩

theorem Inventory.mem {mod : List Reg} (r : Inventory s o u g h xs ys) (hl : g.l < 3)
    (m : v.mem = u.mem) (ok : RegsPreserved mod u v)
    (free : ∀ d ∈ ([.x2,.x8,.x9,.x20,.x23] : List Reg), d ∉ mod) :
    Inventory s o v g h xs ys :=
  r.keep hl (Hold.ofMem m) (fun _ _ => congrFun m _) (r.regs.move ok free)

theorem Inventory.offer {ans : BitVec 256} (r : Inventory s o u g h xs ys) (hl : g.l < 3)
    (out : Outcome u .late g.l n k g.target a d v ans) :
    Inventory s o v g h xs ys := by
  refine r.keep hl (SignerFill.Model.Lower.holdOffer out) ?_
    ⟨(out.regs _ (by decide) (by decide) (by decide)).trans r.regs.sp,
      (out.regs _ (by decide) (by decide) (by decide)).trans r.regs.fp,
      (out.regs _ (by decide) (by decide) (by decide)).trans r.regs.root,
      (out.regs _ (by decide) (by decide) (by decide)).trans r.regs.row,
      (out.regs _ (by decide) (by decide) (by decide)).trans r.regs.rt⟩
  rintro q (rfl|e)
  · exact out.keep _ ⟨.inl (by decide),.inr (by decide),.inr (by decide),by decide,by decide,by decide⟩
  · refine out.keep _ ⟨.inr e,.inr ?_,.inr (by omega),?_,?_,?_⟩
    · exact le_trans (by decide) e
    all_goals rintro rfl;exact absurd e (by decide)

theorem Authority.bucket (a : Authority s u g h) (hl : g.l < 3)
    (m : BucketFrame u v start n base endId) : Authority s v g h := by
  refine ⟨a.toShield.move hl (fun q x => m.mem _ ?_) (m.mem _ (by decide))
    (fun _ _ => m.mem _ (by omega)),(m.mem _ (by decide)).trans a.oldL,
    (m.mem _ (by decide)).trans a.oldR,(m.mem _ (by decide)).trans a.limit,
    (m.mem _ (by decide)).trans a.zero⟩
  unfold Payload at x
  omega

theorem EnterBucket.build (e : EnterBucket s o u g n k h zL zR) (src : LowerValid g)
    (cur : KeyRoot.Search.Replay.Cursor g.b g.lt g.rt es false h) :
    ∃ v i, Steps signImage u i i v ∧ i ≤ 26+4*2^g.b+29*g.rt.cap ∧
      v.pc = 0x43dc ∧ v.getReg .x19 = rowAddr 2 0 ∧ v.getReg .x30 = 3288464 ∧ Counts v n k ∧
      Inventory s o v g h zL.2 zR.2 := by
  obtain ⟨_,_,_,_,rows,_⟩ := e.rhs.values
  have pos : 0 < secondLo g / 2 := by
    have bound := (row_sites src).2.span.1
    rw [secondLo,KeyRoot.Search.Init.base,if_neg (show (Batch.rhs g).t ≠ 1 from by change 3≠1;decide),
      KeyRoot.Search.Init.before]
    omega
  obtain ⟨v,i,st,le,pc,left,vals,regs,buck,m⟩ := build_clean e.pc e.regs.fp (batch_room root_space)
    (by decide) e.regs.rt e.keys e.bucket (bits_small src.hl src.shape) rows pos
  have frame : AfterFrame s o v g h :=
    ⟨e.toAuthority.bucket src.hl m,e.regs.move regs (by decide),
      e.snapshot.move (batch_room root_space) (fun q h => m.mem q (by
        change 16768760 ≤ q.toNat at h;omega)),(m.mem _ (by decide)).trans e.left⟩
  have limit := rows.cs
  refine ⟨v,i,st,by omega,pc,left.trans e.left,vals,
    ⟨(m.mem _ (by decide)).trans e.count,(m.mem _ (by decide)).trans e.skip,e.small⟩,
    ⟨frame,(e.lhs.classify cur.x.incl).bucket m,(e.rhs.classify cur.y.incl).bucket m,
      ?_,buck⟩⟩
  exact ⟨e.bucket.high,e.bucket.pos,e.bucket.limit,(m.mem _ (by decide)).trans e.bucket.base,
    (m.mem _ (by decide)).trans e.bucket.size⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

def repeats (h : Half) (ps : List VTKey) := (ps.filter fun p => !newPair h p).length

theorem repeats_bound (hx : DistinctVals xs) (hy : DistinctVals ys) (b : ℕ) (h : Half) :
    repeats h (pairs b xs ys) ≤ (pairs b h.xs h.ys).length := by
  let old := (pairs b xs ys).filter fun p => !newPair h p
  have nd : (old.map pairInputKey).Nodup := by
    have all := distinct_pairs (b:=b) hx hy
    rw [List.Nodup,List.pairwise_map] at all ⊢
    exact all.filter _
  have sub : old.map pairInputKey ⊆ (pairs b h.xs h.ys).map pairInputKey := by
    intro p hp
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := List.mem_map.mp hp
    obtain ⟨mem,known⟩ := List.mem_filter.mp mem
    simp only [newPair,Bool.not_not,Bool.and_eq_true,decide_eq_true_eq] at known
    obtain ⟨a,ha,eqA⟩ := List.mem_map.mp known.1
    obtain ⟨d,hd,eqD⟩ := List.mem_map.mp known.2
    obtain ⟨x',_,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨y',ok,eq⟩ := List.mem_map.mp hit
    cases eq
    have match' := (List.mem_filter.mp ok).2
    refine List.mem_map.mpr ⟨(a,d),List.mem_flatMap.mpr ⟨a,ha,?_⟩,?_⟩
    · exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,by rw [eqA,eqD];exact match'⟩,rfl⟩
    · simp only [pairInputKey,eqA,eqD]
  simpa only [List.length_map,repeats,old] using nd.length_le_of_subset sub

def jobs (g : LowerCfg) (h : Half) (n k : ℕ) (ps : List VTKey) :=
  lastM g.higher g.test (ht g.l) k ((ps.filter (newPair h)).take n)

def bill (m : ℕ) (h : Half) (n k : ℕ) (ps : List VTKey) :=
  m + 335*n + pay k + 20*repeats h ps

def decideLast (g : LowerCfg) (h : Half) (n k : ℕ) (x : VTKey) (ps : List VTKey)
    (ans : BitVec 256) :=
  if g.test ans then pure (some x) else if g.test.stop k ans then pure none
  else jobs g h n (g.test.left k ans) ps

theorem jobs_old (g : LowerCfg) (n k : ℕ) (ps : List VTKey) {p : VTKey}
    (old : newPair h p = false) : jobs g h n k (p::ps) = jobs g h n k ps ∧
    bill m h n k (p::ps) = 20+bill m h n k ps := by
  simp [jobs,bill,repeats,old];omega

theorem jobs_new (g : LowerCfg) (n k : ℕ) (ps : List VTKey) {p : VTKey}
    (fresh : newPair h p = true) :
    jobs g h (n+1) k (p::ps) =
      (ask (HT.wordBlock g.pos (g.l+1) 0 (nodes p)) >>= decideLast g h n k p ps) ∧
    bill m h (n+1) k (p::ps) = 199+(m+335*n+pay k+20*repeats h ps+136) := by
  refine ⟨?_,?_⟩
  · rw [jobs,List.filter_cons,if_pos fresh,List.take_succ_cons,lastM,g.query]
    rfl
  · simp [bill,repeats,fresh];omega

theorem jobs_empty (g : LowerCfg) (h : Half) (n k : ℕ) :
    jobs g h n k [] = pure none := by simp [jobs,lastM]

theorem jobs_zero (g : LowerCfg) (h : Half) (ps : List VTKey) (k : ℕ) :
    jobs g h 0 k ps = pure none := by simp [jobs,lastM]

theorem jobs_step (b : ℕ) (xs ys : List VT) (hj : j < xs.length) :
    pairs b (xs.drop j) ys =
      ((peers b xs[j] ys).map fun y => (xs[j],y)) ++ pairs b (xs.drop (j+1)) ys := by
  rw [List.drop_eq_getElem_cons hj,pairs,List.flatMap_cons]
  rfl

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

def testOldLCode : List (BitVec 32) := [
  0x0289b503#32, 0x003225b7#32, 0x5805b583#32, 0x00a58533#32,
  0x00a97c63#32]
shrincs_block testOldLRun := symRun {noAlias := true} testOldLCode 0x44b4#64 5
theorem testOldL_at : CodeAt signImage 0x44b4#64 testOldLCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testOldRCode : List (BitVec 32) := [
  0x028bb503#32, 0x003225b7#32, 0x5885b583#32, 0x00a58533#32,
  0xfaa66ae3#32]
shrincs_block testOldRRun := symRun {noAlias := true} testOldRCode 0x44c8#64 5
theorem testOldR_at : CodeAt signImage 0x44c8#64 testOldRCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def checkBudgetCode : List (BitVec 32) := [
  0x058a3583#32, 0xf3043983#32, 0x000a3503#32, 0xd4a592e3#32]
shrincs_block checkBudgetRun := symRun {noAlias := true} checkBudgetCode 0x473c#64 4
theorem checkBudget_at : CodeAt signImage 0x473c#64 checkBudgetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def rootTailCode : List (BitVec 32) := [
  0x00000993#32, 0x00098513#32]
shrincs_block rootTailRun := symRun {noAlias := true} rootTailCode 0x4774#64 2
theorem rootTail_at : CodeAt signImage 0x4774#64 rootTailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def resultCopyCode : List (BitVec 32) := [
  0x00098513#32]
shrincs_block resultCopyRun := symRun {noAlias := true} resultCopyCode 0x4778#64 1
theorem resultCopy_at : CodeAt signImage 0x4778#64 resultCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def rootPassCode : List (BitVec 32) := [
  0x00100993#32, 0xd4dff06f#32]
shrincs_block rootPassRun := symRun {noAlias := true} rootPassCode 0x4a28#64 2
theorem rootPass_at : CodeAt signImage 0x4a28#64 rootPassCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def rootStopCode : List (BitVec 32) := [
  0xfff00993#32, 0xd45ff06f#32]
shrincs_block rootStopRun := symRun {noAlias := true} rootStopCode 0x4a30#64 2
theorem rootStop_at : CodeAt signImage 0x4a30#64 rootStopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

/-- Compare the global ID with the first possible newly inserted record. -/
theorem is_prior {x : VT} (hi : i < 160000) (endId : lo+old.length ≤ 160000)
    (hit : i < lo+old.length ↔ x.val ∈ old.map VT.val) :
    (addr i).ult (addr old.length + word lo) = true ↔ x.val ∈ old.map VT.val := by
  rw [← hit,BitVec.ult_iff_toNat_lt,BitVec.toNat_add,word,addr,addr,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem compare_first (pc : u.pc = 0x44b4) (left : u.getReg .x19 = rowAddr 2 0)
    (src : Tagged u 2 lo h.xs xs) (saved : u.getMem 3286400 = addr h.xs.length)
    (x : u.getReg .x18 = addr a) (hi : a < 160000)
    (test : a < lo+h.xs.length ↔ cur.val ∈ h.xs.map VT.val) :
    ∃ v, Steps signImage u 5 5 v ∧
      v.pc = (if cur.val ∈ h.xs.map VT.val then 0x44c8 else 0x44dc) ∧
      RegsPreserved [.x10,.x11] u v ∧ v.mem = u.mem := by
  have ok : testOldLRun.res.obligs u := by
    simp only [Result.obligs,testOldLRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,left]
    decide
  have last : u.getMem (rowAddr 2 0+40#64) = word lo := src.base
  have old : u.getMem 3286400#64 = addr h.xs.length := saved
  refine ⟨_,symRun_sound testOldLRun testOldL_at _ pc ok,?_,
    SymState.regsPreserved (st:=testOldLRun.res.st) rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,testOldLRun.res,E.eval,CmpOp.eval,BinOp.eval,
    left,last,old,x]
  have lt := is_prior hi src.oldEnd test
  by_cases e : cur.val ∈ h.xs.map VT.val
  · rw [lt.mpr e,if_pos e];rfl
  · rw [Bool.eq_false_iff.mpr (mt lt.mp e),if_neg e];rfl

theorem compare_second (pc : u.pc = 0x44c8) (right : u.getReg .x23 = rowAddr 3 0)
    (src : Tagged u 3 lo h.ys ys) (saved : u.getMem 3286408 = addr h.ys.length)
    (x : u.getReg .x12 = addr d) (hi : d < 160000)
    (test : d < lo+h.ys.length ↔ peer.val ∈ h.ys.map VT.val) :
    ∃ v, Steps signImage u 5 5 v ∧
      v.pc = (if peer.val ∈ h.ys.map VT.val then 0x448c else 0x44dc) ∧
      RegsPreserved [.x10,.x11] u v ∧ v.mem = u.mem := by
  have ok : testOldRRun.res.obligs u := by
    simp only [Result.obligs,testOldRRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,right]
    decide
  have last : u.getMem (rowAddr 3 0+40#64) = word lo := src.base
  have old : u.getMem 3286408#64 = addr h.ys.length := saved
  refine ⟨_,symRun_sound testOldRRun testOldR_at _ pc ok,?_,
    SymState.regsPreserved (st:=testOldRRun.res.st) rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,testOldRRun.res,E.eval,CmpOp.eval,BinOp.eval,
    right,last,old,x,is_prior hi src.oldEnd test]
  split <;> rfl

theorem compare_pair (pc : u.pc = 0x44b4) (inv : Inventory s o u g h xs ys)
    (left : u.getReg .x19 = rowAddr 2 0) (x : u.getReg .x18 = addr a)
    (y : u.getReg .x12 = addr d) (ax : Record u 2 a cur) (dy : Record u 3 d peer)
    (ta : a < firstLo g+h.xs.length ↔ cur.val ∈ h.xs.map VT.val)
    (td : d < secondLo g+h.ys.length ↔ peer.val ∈ h.ys.map VT.val) :
    ∃ v i, Steps signImage u i i v ∧ i ≤ 10 ∧
      v.pc = (if newPair h (cur,peer) then 0x44dc else 0x448c) ∧
      RegsPreserved [.x10,.x11] u v ∧ v.mem = u.mem := by
  obtain ⟨t,w,r,regs,m⟩ := compare_first pc left inv.source inv.oldL x ax.bound.2 ta
  by_cases l : cur.val ∈ h.xs.map VT.val
  · obtain ⟨v,z,pv,reg,mem⟩ := compare_second (r.trans (if_pos l))
      ((regs _ (by decide)).trans inv.regs.rt) (inv.target.keep (Hold.ofMem m))
      ((mem_same m _).trans inv.oldR) ((regs _ (by decide)).trans y) dy.bound.2 td
    refine ⟨_,_,w.trans z,le_rfl,?_,regs.trans reg (fun _ => id) (fun _ => id),mem.trans m⟩
    by_cases q : peer.val ∈ h.ys.map VT.val <;> simpa [newPair,l,q] using pv
  · refine ⟨_,_,w,by decide,?_,regs,m⟩
    simpa [newPair,l] using r

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}
open TopBatch (mBackRun mBack_at backState)
open SignerFill.Model.Lower (answerWord)

structure Caller (s : MachineState) : Prop where
  link : s.getReg .x1 = 0x2cb8
  sp : s.getReg .x2 = 16768864

def ExitValue (g : LowerCfg) (u : MachineState) (z : Option VTKey) :=
  match z with
  | none => u.getReg .x10 = 0 ∨ u.getReg .x10 = -1
  | some p => u.getReg .x10 = 1 ∧ Accepted g u p

theorem late_return {z : Option VTKey} (caller : Caller o) (mem : Shield s u g)
    (pc : u.pc = 0x477c) (stack : u.getReg .x2 = rootFrame) (save : Saved o u rootFrame)
    (status : ExitValue g u z) :
    Within signImage u (pure z) 17 (Return s g) := by
  obtain ⟨run,back,r,m⟩ := pop_steps pc stack (batch_room root_space) save
    (.inl caller.link) caller.sp
  have next := symRun_sound mBackRun mBack_at _ (back.pc.trans caller.link) (by trivial)
  let v := backState (popped u)
  have st : Steps signImage u 17 17 v := run.trans next
  have result : Return s g v z := by
    refine ⟨mem.same m,rfl,back.sp.trans caller.sp,?_,?_⟩
    · cases z with
      | none =>
        rcases status with e|e <;>
          simp only [v,backState,Result.toState,SymState.toState_getReg,mBackRun.res,
            RegFile.get,E.eval,BinOp.eval,r,e] <;> decide
      | some p =>
        have yes : u.getReg .x10 = 1 := status.1
        simp only [v,backState,Result.toState,SymState.toState_getReg,mBackRun.res,
          RegFile.get,E.eval,BinOp.eval,r,yes]
        rfl
    · intro p e;subst z;exact status.2.move m
  exact Within.prefix_steps st (Within.ret _ result) le_rfl le_rfl

theorem batch_exit (caller : Caller o) (frame : AfterFrame s o u g h) (pc : u.pc = 0x476c) :
    Within signImage u (pure none) 21 (Return s g) := by
  obtain ⟨v,st,pc',r,m⟩ := clean_exit (t:=1) pc frame.regs.root (by decide)
  let w := rootTailRun.res.toState v
  have t : Steps signImage v 2 2 w := symRun_sound rootTailRun rootTail_at _
    (pc'.trans (if_pos rfl)) (by trivial)
  have tail : Within signImage w (pure none) 17 (Return s g) :=
    late_return caller (frame.toShield.same m) rfl ((r _ (by decide)).trans frame.regs.sp)
      (frame.snapshot.move (batch_room root_space) (fun _ _ => congrFun m _)) (.inl rfl)
  exact Within.prefix_steps (st.trans t) tail le_rfl le_rfl

theorem batch_success (caller : Caller o) (frame : AfterFrame s o u g h)
    (pc : u.pc = 0x4a28) (a : Accepted g u (cur,peer)) :
    Within signImage u (pure (some (cur,peer))) 20 (Return s g) := by
  let v := rootPassRun.res.toState u
  let w := resultCopyRun.res.toState v
  have st : Steps signImage u 2 2 v := symRun_sound rootPassRun rootPass_at _ pc (by trivial)
  have t : Steps signImage v 1 1 w := symRun_sound resultCopyRun resultCopy_at _ rfl (by trivial)
  have tail : Within signImage w (pure (some (cur,peer))) 17 (Return s g) :=
    late_return caller (frame.toShield.same rfl) rfl frame.regs.sp
      (frame.snapshot.move (batch_room root_space) (fun _ _ => rfl)) ⟨rfl,a.move rfl⟩
  exact Within.prefix_steps (st.trans t) tail le_rfl le_rfl

theorem batch_negative (caller : Caller o) (frame : AfterFrame s o u g h)
    (pc : u.pc = 0x4778) (bad : u.getReg .x19 = -1) :
    Within signImage u (pure none) 18 (Return s g) := by
  let v := resultCopyRun.res.toState u
  have st : Steps signImage u 1 1 v := symRun_sound resultCopyRun resultCopy_at _ pc (by trivial)
  have tail : Within signImage v (pure none) 17 (Return s g) :=
    late_return caller (frame.toShield.same rfl) rfl frame.regs.sp
      (frame.snapshot.move (batch_room root_space) (fun _ _ => rfl)) (.inr bad)
  exact Within.prefix_steps st tail le_rfl le_rfl

theorem batch_reject (hl : g.l < 3) (caller : Caller o) (frame : AfterFrame s o u g h)
    (pc : u.pc = 0x4a30) :
    Within signImage u (pure none) 20 (Return s g) := by
  let v := rootStopRun.res.toState u
  have st : Steps signImage u 2 2 v := symRun_sound rootStopRun rootStop_at _ pc (by trivial)
  have kept : AfterFrame s o v g h :=
    ⟨frame.toAuthority.kept hl
      (Hold.ofMem rfl) (fun _ _ => rfl),
      ⟨frame.regs.sp,frame.regs.fp,frame.regs.root,frame.regs.row,frame.regs.rt⟩,
      frame.snapshot.move (batch_room root_space) (fun _ _ => rfl),frame.left⟩
  exact Within.prefix_steps st (batch_negative caller kept rfl rfl) le_rfl le_rfl

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

structure TurnState (s o u : MachineState) (g : LowerCfg) (h : Half) (xs ys : List VT)
    (n k j : ℕ) : Prop extends Inventory s o u g h xs ys, Counts u n k where
  cursor : u.getReg .x26 = word j
  listBase : u.getReg .x27 = word cleanBase
  leftRow : u.getReg .x19 = rowAddr 2 0

structure LeftItem (s o u : MachineState) (g : LowerCfg) (h : Half) (xs ys : List VT)
    (n k j : ℕ) (cur : VT) (a : ℕ) : Prop extends TurnState s o u g h xs ys n k j where
  id : u.getReg .x18 = addr a
  data : u.getReg .x25 = addr (valueAt a)
  recA : Record u 2 a cur
  seenA : a < firstLo g+h.xs.length ↔ cur.val ∈ h.xs.map VT.val

structure Selected (s o u : MachineState) (g : LowerCfg) (h : Half) (xs ys : List VT)
    (n k j : ℕ) (cur peer : VT) (a d i : ℕ) : Prop extends LeftItem s o u g h xs ys n k j cur a where
  pc : u.pc = if newPair h (cur,peer) then 0x44dc else 0x448c
  offset : u.getReg .x22 = addr i <<< 2
  other : u.getReg .x12 = addr d
  recD : Record u 3 d peer

theorem TurnState.mem {mod : List Reg} (a : TurnState s o u g h xs ys n k j) (hl : g.l < 3)
    (m : v.mem = u.mem) (regs : RegsPreserved mod u v)
    (free : ∀ d ∈ ([.x2,.x8,.x9,.x20,.x23,.x26,.x27,.x19] : List Reg), d ∉ mod) :
    TurnState s o v g h xs ys n k j :=
  ⟨a.toInventory.mem hl m regs (fun _ e => free _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢;tauto)),a.toCounts.mem m,
      (regs _ (free _ (by decide))).trans a.cursor,(regs _ (free _ (by decide))).trans a.listBase,
      (regs _ (free _ (by decide))).trans a.leftRow⟩

theorem LeftItem.mem {mod : List Reg} (item : LeftItem s o u g h xs ys n k j cur a) (hl : g.l < 3)
    (m : v.mem = u.mem) (regs : RegsPreserved mod u v)
    (free : ∀ d ∈ ([.x2,.x8,.x9,.x20,.x23,.x26,.x27,.x19,.x18,.x25] : List Reg), d ∉ mod) :
    LeftItem s o v g h xs ys n k j cur a :=
  ⟨item.toTurnState.mem hl m regs (fun _ e => free _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢;tauto)),
    (regs _ (free _ (by decide))).trans item.id,(regs _ (free _ (by decide))).trans item.data,
    (Hold.ofMem m).archive _ _ _ item.recA,item.seenA⟩

theorem LeftItem.select (item : LeftItem s o u g h xs ys n k j cur a)
    (hl : g.l < 3) (pc : u.pc = 0x44a0) (slot : u.getReg .x22 = addr i)
    (right : Peer u (secondLo g) h.ys i peer) :
    ∃ v l d, Steps signImage u l l v ∧ l ≤ 15 ∧ v.mem = u.mem ∧
      Selected s o v g h xs ys n k j cur peer a d i := by
  obtain ⟨bound,d,read,recD,tag⟩ := right
  obtain ⟨t,st,p,off,ry,r,m⟩ :=
    cleanSelect pc item.listBase slot bound read recD.bound.2
  rw [if_pos (show u.getReg .x9 = 1 from item.regs.root)] at p
  have inv := item.mem hl m r (by decide)
  have rD := (Hold.ofMem m).archive _ _ _ recD
  obtain ⟨v,l,checkStep,le,pv,regs,mem⟩ :=
    compare_pair p inv.toInventory inv.leftRow inv.id ry inv.recA rD inv.seenA tag
  exact ⟨_,_,d,st.trans checkStep,by omega,mem.trans m,inv.mem hl mem regs (by decide),
    pv,(regs _ (by decide)).trans off,(regs _ (by decide)).trans ry,(Hold.ofMem mem).archive _ _ _ rD⟩

theorem Selected.args (sel : Selected s o u g h xs ys (n+1) k j cur peer a d i)
    (src : LowerInput s g) (bound : n+1 ≤ g.n) (fresh : newPair h (cur,peer) = true) :
    Signer.Offer.Args u .late g.pos g.l n k g.target a d (nodes (cur,peer)) := by
  have common : Signer.Offer.Common u .late :=
    ⟨sel.regs.fp,by simp,by simp,by simp,by simp,by simp⟩
  have start : Signer.Offer.Start u .late g.l n a d :=
    ⟨common,sel.pc.trans (if_pos fresh),by simp,by simp,by simp,by simp,by simp,by simp,
      fun _ => ⟨sel.id,sel.other,sel.data⟩,sel.level,sel.count⟩
  have frame := sel.toShield
  refine ⟨start,sel.regs.sp,by simp,src.hl,sel.recA.bound.2,sel.recD.bound.2,bound.trans_lt src.cap,
    sel.skip,sel.small,(frame.low _ (by unfold Payload Signer.Offer.NotDigits;decide)).trans src.target,
    src.bound,⟨sel.recA.value,sel.recD.value,?_,?_⟩,frame.books src,frame.tables src⟩
  · have := src.hl
    rw [frame.low _ (by unfold Payload Signer.Offer.NotDigits addr;rw [BitVec.toNat_ofNat];omega)]
    exact src.leaf
  · have := src.hl
    rw [frame.low _ (by unfold Payload Signer.Offer.NotDigits addr;rw [BitVec.toNat_ofNat];omega)]
    exact src.next

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

theorem nonzero_cap (src : LowerValid g) : (0 : Word) ≠ addr g.n := by
  have pos := SignerFill.Model.Lower.Config.positive src
  have lim := src.cap
  intro eq
  rw [BitVec.toNat_eq,addr,BitVec.toNat_ofNat] at eq
  change 0 = _ at eq
  omega

theorem Inventory.reload (inv : Inventory s o u g h xs ys) (src : LowerValid g)
    (pc : u.pc = 0x473c) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = 0x448c ∧ v.getReg .x19 = rowAddr 2 0 ∧
      RegsPreserved [.x10,.x11,.x19] u v ∧ v.mem = u.mem := by
  have ho : checkBudgetRun.res.obligs u := by
    simp only [Result.obligs,checkBudgetRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      inv.regs.row,inv.regs.fp]
    decide
  refine ⟨_,symRun_sound checkBudgetRun checkBudget_at u pc ho,?_,?_,
    SymState.regsPreserved (st:=checkBudgetRun.res.st) rfl _ _,rfl⟩
  · change (if u.getMem (u.getReg .x20 + 88#64) != u.getMem (u.getReg .x20)
      then 0x448c#64 else 0x474c#64) = _
    have read : u.getMem (rowAddr 1 0 + 88#64) = 0 := inv.zero
    rw [inv.regs.row,read,inv.limit,if_pos (bne_iff_ne.mpr (nonzero_cap src))]
    rfl
  · change u.getMem (u.getReg .x8+18446744073709551408#64) = _
    rw [inv.regs.fp]
    exact inv.left

theorem Selected.after (sel : Selected s o u g h xs ys (n+1+1) k j cur peer a d i)
    (src : LowerValid g) (out : Outcome u .late g.l (n+1) k g.target a d v ans)
    (bad : g.test.ok ans = false) (more : g.test.stop k ans = false) :
    ∃ w, Steps signImage v 4 4 w ∧ w.pc = 0x448c ∧ w.getReg .x22 = addr i <<< 2 ∧
      Hold u w ∧ LeftItem s o w g h xs ys (n+1) (g.test.left k ans) j cur a := by
  have pc : v.pc = 0x473c := by
    have pc := out.pc
    change v.pc = (if g.test.ok ans then 0x4a28 else Signer.Offer.failPC .late (n+1)
      (g.test.stop k ans)) at pc
    rw [pc,bad,if_neg Bool.false_ne_true,Signer.Offer.failPC,more,if_neg Bool.false_ne_true,
      if_neg (Nat.succ_ne_zero _)]
    rfl
  have inv := sel.toInventory.offer src.hl out
  obtain ⟨w,st,p,left,regs,mem⟩ := inv.reload src pc
  have hold := (SignerFill.Model.Lower.holdOffer out).trans (Hold.ofMem mem)
  refine ⟨w,st,p,?_,hold,⟨inv.mem src.hl mem regs (by decide),
    (Counts.after out sel.toCounts bad more).mem mem,?_,?_,left⟩,?_,?_,
      hold.archive _ _ _ sel.recA,sel.seenA⟩
  · exact (regs _ (by decide)).trans ((out.regs _ (by decide) (by decide) (by decide)).trans sel.offset)
  · exact (regs _ (by decide)).trans ((out.regs _ (by decide) (by decide) (by decide)).trans sel.cursor)
  · exact (regs _ (by decide)).trans ((out.regs _ (by decide) (by decide) (by decide)).trans sel.listBase)
  · exact (regs _ (by decide)).trans ((out.regs _ (by decide) (by decide) (by decide)).trans sel.id)
  · exact (regs _ (by decide)).trans ((out.regs _ (by decide) (by decide) (by decide)).trans sel.data)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

def Follow (s o u : MachineState) (g : LowerCfg) (h : Half) (xs ys : List VT)
    (j : ℕ) (cur : VT) (a i m : ℕ) (ps : List VTKey) :=
  ∀ {v n k}, LeftItem s o v g h xs ys (n+1) k j cur a → n+1 ≤ g.n → Hold u v →
    v.pc = 0x448c → v.getReg .x22 = addr i <<< 2 →
      Within signImage v (jobs g h (n+1) k ps) (5 + bill m h (n+1) k ps) (Return s g)

theorem Selected.take (sel : Selected s o u g h xs ys (n+1) k j cur peer a d i)
    (src : LowerValid g) (caller : Caller o) (hm : 21 ≤ m) (cap : n+1 ≤ g.n)
    (next : Follow s o u g h xs ys j cur a i m ps)
    (out : Outcome u .late g.l n k g.target a d v ans) :
    ∃ r, Signer.Offer.actualCost (g.l+1) g.target ans + r ≤
        m + 335*n + pay k + 20*repeats h ps + 121 ∧
      Within signImage v (decideLast g h n k (cur,peer) ps ans) r (Return s g) := by
  have frame := (sel.toInventory.offer src.hl out).toAfterFrame
  have pc := out.pc
  change v.pc = (if g.test.ok ans then 0x4a28 else
    Signer.Offer.failPC .late n (g.test.stop k ans)) at pc
  unfold decideLast
  cases yes : g.test.ok ans <;> rw [yes] at pc
  case true =>
    rw [if_pos rfl] at pc ⊢
    have le := pay_end g k ans
    exact ⟨20,by omega,batch_success caller frame pc
      (SignerFill.Model.Lower.accepted out sel.recA sel.recD yes)⟩
  case false =>
    rw [if_neg Bool.false_ne_true] at pc ⊢
    cases stop : g.test.stop k ans with
    | true =>
      rw [if_pos rfl]
      rw [Signer.Offer.failPC,stop,if_pos rfl] at pc
      have le := pay_end g k ans
      exact ⟨20,by omega,batch_reject src.hl caller frame pc⟩
    | false =>
      rw [if_neg Bool.false_ne_true]
      cases n with
      | zero =>
        rw [jobs_zero]
        rw [Signer.Offer.failPC,stop,if_neg Bool.false_ne_true,if_pos rfl] at pc
        have le := pay_end g k ans
        exact ⟨18,by omega,batch_negative caller frame pc out.changed⟩
      | succ n =>
        obtain ⟨w,st,pc',slot,mov,item⟩ := sel.after src out yes stop
        have tail := next item (by omega) mov pc' slot
        refine ⟨_,?_,Within.prefix_steps st tail le_rfl le_rfl⟩
        have le := pay_retry yes stop
        unfold bill
        omega

theorem Selected.run (sel : Selected s o u g h xs ys (n+1) k j cur peer a d i)
    (src : LowerInput s g) (caller : Caller o) (hm : 21 ≤ m) (cap : n+1 ≤ g.n)
    (next : Follow s o u g h xs ys j cur a i m ps) :
    ∃ b, 15 + b ≤ bill m h (n+1) k ((cur,peer)::ps) ∧
      Within signImage u (jobs g h (n+1) k ((cur,peer)::ps)) b (Return s g) := by
  cases fresh : newPair h (cur,peer) with
  | false =>
    obtain ⟨eq,cost⟩ := jobs_old (m:=m) g (n+1) k ps fresh
    rw [eq,cost]
    have pc : u.pc = 0x448c := by rw [sel.pc,fresh,if_neg Bool.false_ne_true]
    exact ⟨_,le_of_eq (by omega),next sel.toLeftItem cap (Hold.ofMem rfl) pc sel.offset⟩
  | true =>
    obtain ⟨eq,cost⟩ := jobs_new (m:=m) g n k ps fresh
    rw [eq,cost]
    exact ⟨199+(m+335*n+pay k+20*repeats h ps+121),by omega,
      (sel.args src cap fresh).offer (fun _ _ z => sel.take src.toValid caller hm cap next z)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

def Footer (s o : MachineState) (g : LowerCfg) (h : Half) (xs ys : List VT)
    (j m : ℕ) (ps : List VTKey) :=
  ∀ {v n k}, TurnState s o v g h xs ys (n+1) k j → v.pc = 0x474c → n+1 ≤ g.n →
    Within signImage v (jobs g h (n+1) k ps) (bill m h (n+1) k ps) (Return s g)

theorem scan_bucket (src : LowerInput s g) (caller : Caller o) (hm : 21 ≤ m)
    (foot : Footer s o g h xs ys j m ps)
    (item : LeftItem s o u g h xs ys (n+1) k j cur a) (cap : n+1 ≤ g.n)
    (pc : u.pc = if headId ids = 0 then 0x474c else 0x44a0)
    (slot : u.getReg .x22 = addr (headId ids))
    (links : KeyRoot.Search.Links u nextBase ids)
    (rel : List.Forall₂ (Peer u (secondLo g) h.ys) ids zs) :
    Within signImage u (jobs g h (n+1) k ((zs.map fun y => (cur,y)) ++ ps))
      (bill m h (n+1) k ((zs.map fun y => (cur,y)) ++ ps)) (Return s g) := by
  induction ids generalizing u n k zs with
  | nil =>
    cases rel
    rw [if_pos (show headId [] = 0 from rfl)] at pc
    exact foot item.toTurnState pc cap
  | cons i ids ih =>
    cases rel with
    | @cons _ peer _ zs read rtail =>
      have ne : headId (i::ids) ≠ 0 := Nat.ne_of_gt links.1
      obtain ⟨v,l,d,st,le,mem,sel⟩ := item.select src.hl (pc.trans (if_neg ne)) slot read
      have next : Follow s o v g h xs ys j cur a i m
          ((zs.map fun y => (cur,y)) ++ ps) := by
        intro w n' k' item' cap' keep ready index
        have mov := (Hold.ofMem mem).trans keep
        have path := mov.links links
        have tagged := Peer.all mov rtail
        obtain ⟨w',step,pc',idx,reg,eq⟩ :=
          cleanAdvance ready index read.1 path.2.2.1 (Peer.head_bound tagged)
        have same := Hold.ofMem eq
        have loop := ih (item'.mem src.hl eq reg (by decide)) cap' pc' idx
          (same.links path.2.2.2) (Peer.all same tagged)
        exact Within.prefix_steps step loop le_rfl le_rfl
      obtain ⟨b,hb,run⟩ := sel.run src caller hm cap next
      rw [List.map_cons,List.cons_append]
      exact (Within.prefix_steps st run le_rfl le_rfl).weaken (by omega) (fun _ _ => id)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

def side (g : LowerCfg) (cur : VT) (ys : List VT) :=
  group g.b (cur.val.toNat % 2^g.b) (secondLo g / 2) ys

theorem TurnState.invoke (src : LowerValid g) (state : TurnState s o u g h xs ys n k j)
    (pc : u.pc = 0x43f0) (vals : u.getReg .x30 = 3288464) (hj : j < xs.length) :
    ∃ v i a, Steps signImage u i i v ∧ i ≤ 24 ∧ LeftItem s o v g h xs ys n k j xs[j] a ∧
      v.pc = (if headId (side g xs[j] ys) = 0 then 0x474c else 0x44a0) ∧
      v.getReg .x22 = addr (headId (side g xs[j] ys)) := by
  obtain ⟨a,read,recA,known⟩ := state.source.read j hj
  have bound := state.source.oldEnd
  have stop := state.source.stop
  obtain ⟨w,st,p,id,r,mem⟩ := clean_read pc state.leftRow (by decide) state.source.base
    (by omega) state.cursor state.listBase (by omega) read recA.bound.2
  have inv := state.mem src.hl mem r (by decide)
  have arc := (Hold.ofMem mem).archive _ _ _ recA
  have chain := inv.buckets _ (Nat.mod_lt xs[j].val.toNat (Nat.two_pow_pos _))
  obtain ⟨v,step,pc',slot,data,r',mem'⟩ := clean_lookup p inv.regs.rt id
    ((r _ (by decide)).trans vals) recA.bound.2 arc.value inv.row (bits_small src.hl src.shape)
    rfl chain
  have item : LeftItem s o v g h xs ys n k j xs[j] a :=
    ⟨inv.mem src.hl mem' r' (by decide),(r' _ (by decide)).trans id,data,
      (Hold.ofMem mem').archive _ _ _ arc,known⟩
  have small := Peer.head_bound (item.target.group xs[j] g.b)
  obtain ⟨f,step',pc'',r'',mem''⟩ := cleanBegin pc' slot small
  have pre := item.mem src.hl mem'' r'' (by decide)
  have index := (r'' _ (by decide)).trans slot
  unfold side
  split at pc'' <;> rename_i test
  · exact ⟨_,_,_,(st.trans step).trans step',by decide,pre,pc''.trans (if_pos test).symm,index⟩
  · obtain ⟨v',set,point,_,reg,eq⟩ := cleanSetup pc'' pre.id recA.bound.2
    exact ⟨_,_,_,((st.trans step).trans step').trans set,by decide,pre.mem src.hl eq reg (by decide),
      point.trans (if_neg test).symm,(reg _ (by decide)).trans index⟩

theorem TurnState.advance (src : LowerValid g) (state : TurnState s o u g h xs ys n k j)
    (pc : u.pc = 0x474c) (hj : j < xs.length) :
    ∃ v, Steps signImage u 8 8 v ∧ TurnState s o v g h xs ys n k (j+1) ∧
      v.pc = (if j+1 < xs.length then 0x43f0 else 0x476c) ∧ v.getReg .x30 = 3288464 := by
  have ho : jCCheckRun.res.obligs u := by
    simp only [Result.obligs,jCCheckRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,state.regs.row]
    decide
  let w := jCCheckRun.res.toState u
  have st : Steps signImage u 5 5 w := symRun_sound jCCheckRun jCCheck_at u pc ho
  have r : RegsPreserved [.x10,.x11,.x30] u w :=
    SymState.regsPreserved (st:=jCCheckRun.res.st) rfl _ _
  have p : w.pc = 0x4760 := by
    change (if u.getMem (u.getReg .x20 + 88#64) == u.getMem (u.getReg .x20)
      then 0x476c#64 else 0x4760#64) = _
    have read : u.getMem (rowAddr 1 0 + 88#64) = 0 := state.zero
    rw [state.regs.row,read,state.limit,if_neg (mt beq_iff_eq.mp (nonzero_cap src))]
    rfl
  have turn := state.mem (v:=w) src.hl rfl r (by decide)
  obtain ⟨v,step,pc',cursor,regs,mem⟩ := clean_advance p turn.leftRow (by decide)
    turn.source.size turn.source.limit turn.cursor hj
  exact ⟨v,st.trans step,⟨turn.toInventory.mem src.hl mem regs (by decide),turn.toCounts.mem mem,
    cursor,(regs _ (by decide)).trans turn.listBase,(regs _ (by decide)).trans turn.leftRow⟩,
    pc',(regs _ (by decide)).trans rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

def finalCost (h : Half) (n k b : ℕ) (xs ys : List VT) :=
  5 + bill (21 + 32*xs.length) h n k (pairs b xs ys)

theorem scan_outer (src : LowerInput s g) (caller : Caller o)
    (turn : TurnState s o u g h xs ys (n+1) k j)
    (pc : u.pc = if j < xs.length then 0x43f0 else 0x476c)
    (vals : u.getReg .x30 = 3288464) (hj : j ≤ xs.length) (remaining : j+i = xs.length)
    (cap : n+1 ≤ g.n) :
    Within signImage u (jobs g h (n+1) k (pairs g.b (xs.drop j) ys))
      (bill (21+32*i) h (n+1) k (pairs g.b (xs.drop j) ys)) (Return s g) := by
  induction i generalizing u j n k with
  | zero =>
    have eq : j = xs.length := by omega
    rw [if_neg (by omega : ¬ j < xs.length)] at pc
    rw [eq,List.drop_length,pairs,List.flatMap_nil,jobs_empty]
    exact (batch_exit caller turn.toAfterFrame pc).weaken (by unfold bill;omega) (fun _ _ => id)
  | succ i ih =>
    have lt : j < xs.length := by omega
    rw [if_pos lt] at pc
    rw [jobs_step _ xs ys lt]
    have next : Footer s o g h xs ys j (8+(21+32*i)) (pairs g.b (xs.drop (j+1)) ys) := by
      intro v n' k' state p cap'
      obtain ⟨w,st,turn',pc',vals'⟩ := state.advance src.toValid p lt
      have run := ih turn' pc' vals' (by omega) (by omega) cap'
      exact (Within.prefix_steps st run le_rfl le_rfl).weaken (by unfold bill;omega) (fun _ _ => id)
    obtain ⟨v,l,a,st,le,item,pc',index⟩ := turn.invoke src.toValid pc vals lt
    have links := item.buckets _ (Nat.mod_lt xs[j].val.toNat (Nat.two_pow_pos _))
    have run := scan_bucket src caller (by omega) next item cap pc' index links.links
      (item.target.group xs[j] g.b)
    exact (Within.prefix_steps st run le_rfl le_rfl).weaken (by unfold bill;omega) (fun _ _ => id)

theorem scan_all (src : LowerInput s g) (caller : Caller o)
    (inv : Inventory s o u g h xs ys) (count : Counts u (n+1) k)
    (pc : u.pc = 0x43dc) (left : u.getReg .x19 = rowAddr 2 0) (vals : u.getReg .x30 = 3288464)
    (cap : n+1 ≤ g.n) :
    Within signImage u (jobs g h (n+1) k (pairs g.b xs ys))
      (finalCost h (n+1) k g.b xs ys) (Return s g) := by
  obtain ⟨v,st,pc',r,m⟩ := clean_begin pc left (by decide) inv.source.size inv.source.limit
  have inv' := inv.mem src.hl m r (by decide)
  split at pc' <;> rename_i test
  · have eq : xs = [] := List.length_eq_zero_iff.mp test
    rw [eq,pairs,List.flatMap_nil,jobs_empty]
    have run := batch_exit caller inv'.toAfterFrame pc'
    exact (Within.prefix_steps st run le_rfl le_rfl).weaken (by unfold finalCost bill;omega) (fun _ _ => id)
  · obtain ⟨w,step,pc'',cursor,base,r',m'⟩ := clean_boot pc'
    have first : TurnState s o w g h xs ys (n+1) k 0 :=
      ⟨inv'.mem src.hl m' r' (by decide),count.mem (m'.trans m),cursor,base,
        (r' _ (by decide)).trans ((r _ (by decide)).trans left)⟩
    have run := scan_outer (i:=xs.length) src caller first (pc''.trans (if_pos (by omega)).symm)
      ((r' _ (by decide)).trans ((r _ (by decide)).trans vals)) (by omega) (by omega) cap
    rw [List.drop_zero] at run
    exact Within.prefix_steps (st.trans step) run le_rfl le_rfl

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

open SignerFill.Model.Lower (Fallback Complete search_with_fallback config)

def rootExtra (g : LowerCfg) :=
  18+26+4*2^g.b+29*g.rt.cap+5+21+32*g.lt.cap+20*g.n

def fallbackCost (g : LowerCfg) :=
  11+31+batchBound g.lt+(3+batchBound g.rt+rootExtra g)

/-- Every old pair skipped by this pass has already consumed a lazy offer.
A fresh pair costs at most twelve cycles more here than in the lazy pass. -/
theorem ChildRows.last (rows : ChildRows s o u g (n+1) k h zL zR)
    (src : LowerInput s g) (caller : Caller o)
    (cur : KeyRoot.Search.Replay.Cursor g.b g.lt g.rt es false h)
    (exactCount : (pairs g.b h.xs h.ys).length+(n+1) = g.n) :
    Within signImage u (jobs g h (n+1) k (pairs g.b zL.2 zR.2))
      (rootExtra g + 323*(n+1) + pay k) (Return s g) := by
  obtain ⟨v,st,enter⟩ := rows.dispatch src.hl
  obtain ⟨w,i,step,le,pc,left,vals,count,inv⟩ := enter.build src.toValid cur
  have run := scan_all src caller inv count pc left vals (by omega)
  have old := repeats_bound rows.first.distinct rows.second.distinct g.b h
  obtain ⟨_,_,_,_,ok,_⟩ := rows.first.values
  have lim := ok.cs
  refine (Within.prefix_steps (st.trans step) run le_rfl le_rfl).weaken ?_ (fun _ _ => id)
  unfold rootExtra finalCost bill
  omega

theorem solve_fallback (src : LowerInput s g) (ranges : Ranges g.l) :
    Fallback s g (fallbackCost g) := by
  intro u n k h a pos
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨es,cur,_⟩ := a.data
    obtain ⟨st,send⟩ := send_backup a src.hl
    have call : Caller (sent u) := ⟨send.call.link,send.sp⟩
    have rest : g.n - (pairs g.b h.xs h.ys).length = n+1 := by have := a.exactCount;omega
    rw [g.finish_clean src.hl a.clean,rest]
    have run := batch_children (next:=fun L R => jobs g h (n+1) k (pairs g.b L.2 R.2))
      (d:=rootExtra g + 323*(n+1) + pay k) (post:=Return s g) src send ranges cur.left cur.right
      (fun _ _ _ rows => rows.last src call cur a.exactCount)
    exact (Within.prefix_steps st run le_rfl le_rfl).weaken
      (by unfold fallbackCost;omega) (fun _ _ => id)

/-- Covers the entire lower-layer search, including an exhausted lazy
queue and the two recursive batch calls when the queue stayed clean. -/
theorem lower_search (src : LowerInput s g)
    (aligned : s.getReg .x1 &&& 18446744073709551614#64 = s.getReg .x1) :
    Within signImage s (S2769.fullU g.higher g.test (treeShape g.l) (ht g.l))
      (g.cost (fallbackCost g)) (Complete s g) := by
  have hl := src.hl
  obtain ⟨_,_,_,_,live⟩ := TreeInit.root_ready (pos:=g.pos) src.entry (by omega)
    src.tree (fun e => (hl.ne e).elim) src.leaves src.size
  exact search_with_fallback src aligned (solve_fallback src live.paths)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open S2769 (VT St Half Tr batchM pairs agree lone lastM newPair)
open KeyRoot (Within)
open KeyRoot.Search (Stable ptr32 room32 ptr32_nat ptr32_valid headId)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open KeyRoot.Search.Replay (seen Well Completed)
open Memory (addr half treeAt Rep)
open SignerFill (bucket bucketBounds field)
open Unwind (valueAt childrenAt)
open SignerFill.Model (Data Buffer Book Record Same Area Static Current Archive Stored Physical
  Buckets group Chain group_range Ranges)
open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model.Lower (Shield Counts Backup Hold Return Accepted)
local notation "LowerCfg" => SignerFill.Model.Lower.Config
local notation "LowerInput" => SignerFill.Model.Lower.Input
local notation "LowerValid" => SignerFill.Model.Lower.Valid
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {s u v o w f : MachineState} {p link : Word} {t b n start i k lo count : ℕ} {x : Node}
  {sp ix l cap rbase base stop j : ℕ} {pos : Pos} {arg : KeyRoot.Search.Init.Args}
  {lt rt tree : Tr} {es final : Entries} {st₁ st₂ st : St} {ws zs xs ys : List VT}
  {ps' : List VTKey} {input vs : List Node} {dp : DiscPlan} {lc rc : ℕ} {out zL zR : Lists}
  {g : LowerCfg} {h : Half} {id a d : ℕ}
open SignerFill.Model.Lower (Payload payload_pin)
variable {ids : List ℕ} {cur peer : VT} {old : List VT} {endId : ℕ}
open Signer.Offer (Outcome)
open SignerFill.Model.Lower (pay pay_retry pay_end)
variable {ps qs : List VTKey} {ans : BitVec 256} {m : ℕ}

open SignerFill.Model.Lower (Fallback config)

/-- Only the layer selects the tree shape and reserve. -/
def layerReserve (l : ℕ) := fallbackCost (config ⟨0,by decide⟩ l 0 [])
def layerCharge (l : ℕ) := (config ⟨0,by decide⟩ l 0 []).cost (layerReserve l)

theorem layer_cost (l target : ℕ) (pos : Pos) (input : List Node) :
    (config pos l target input).cost (layerReserve l) = layerCharge l := rfl

theorem fallback_ready (src : LowerInput s g) : Fallback s g (fallbackCost g) := by
  have hl := src.hl
  obtain ⟨_,_,_,_,live⟩ := TreeInit.root_ready (pos:=g.pos) src.entry (by omega)
    src.tree (fun e => (hl.ne e).elim) src.leaves src.size
  intro _ _ _ _ a p
  exact solve_fallback src live.paths a p

theorem layer_ready {target : ℕ} (src : LowerInput s (config pos l target input)) :
    Fallback s (config pos l target input) (layerReserve l) :=
  fallback_ready src

set_option maxHeartbeats 2800000 in
theorem lower_charges :
    layerCharge 0 = 860115129 ∧ layerCharge 1 = 1005073361 ∧
    layerCharge 2 = 1008489137 := by decide +kernel

theorem all_lower_charges : layerCharge 0 + layerCharge 1 + layerCharge 2 = 2873677627 := by
  rw [lower_charges.1,lower_charges.2.1,lower_charges.2.2]

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.Batch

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

/-- 24 instructions, 24 ordinary cycles. -/
def winLoadCode : List (BitVec 32) := [
  0x00aff537#32, 0xd9853503#32, 0x02055593#32, 0x02051513#32, 0x01d55613#32,
  0x01b55513#32, 0x40c50533#32, 0x00ad8533#32, 0x00053603#32, 0x00853503#32,
  0x00359693#32, 0x00559593#32, 0x40d585b3#32, 0x00bd85b3#32, 0x000586b7#32,
  0x62068693#32, 0x015686b3#32, 0x00059737#32, 0xff070713#32, 0x01570733#32,
  0x00873703#32, 0x0086b683#32, 0x0005b783#32, 0x0085b583#32]

shrincs_block winLoadRun := symRun {noAlias := true} winLoadCode 0x224c#64 24

theorem winLoad_at : CodeAt signImage 0x224c#64 winLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 28 instructions, 28 ordinary cycles. -/
def winSendCode : List (BitVec 32) := [
  0x00a71713#32, 0x02f69693#32, 0x00dc66b3#32, 0x00e6e6b3#32, 0x00868693#32,
  0xead43423#32, 0x02861693#32, 0xead43823#32, 0x01865613#32, 0x02851693#32,
  0x00c6e633#32, 0xeac43c23#32, 0x01855513#32, 0x02979613#32, 0x00a66533#32,
  0xeca43023#32, 0x0177d793#32, 0x02959513#32, 0x00f56533#32, 0xeca43423#32,
  0x0175d593#32, 0xecb43823#32, 0xec043c23#32, 0xee043023#32, 0xea840513#32,
  0x04000593#32, 0xee840613#32, 0x00000293#32]

shrincs_block winSendRun := symRun {noAlias := true} winSendCode 0x22ac#64 28

theorem winSend_at : CodeAt signImage 0x22ac#64 winSendCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 22 instructions, 34 ordinary cycles. -/
def winEstimateCode : List (BitVec 32) := [
  0xef043603#32, 0xef843503#32, 0xee843683#32, 0x01065593#32, 0x03051513#32,
  0x00fff737#32, 0x0f870713#32, 0x01570733#32, 0x00873703#32, 0x00b567b3#32,
  0x008b3583#32, 0x000b3503#32, 0x02e7b733#32, 0x01075713#32, 0x02b707b3#32,
  0x02a73833#32, 0x00f807b3#32, 0x02a70733#32, 0x40f60633#32, 0x00e6b7b3#32,
  0x40f60633#32, 0x40e686b3#32]

shrincs_block winEstimateRun := symRun {noAlias := true} winEstimateCode 0x2320#64 22

theorem winEstimate_at : CodeAt signImage 0x2320#64 winEstimateCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def winCmpCode : List (BitVec 32) := [
  0xdeb612e3#32]

shrincs_block winCmpRun := symRun {noAlias := true} winCmpCode 0x2378#64 1

theorem winCmp_at : CodeAt signImage 0x2378#64 winCmpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def winEqCode : List (BitVec 32) := [
  0x00a6b733#32, 0xde1ff06f#32]

shrincs_block winEqRun := symRun {noAlias := true} winEqCode 0x237c#64 2

theorem winEq_at : CodeAt signImage 0x237c#64 winEqCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def winNeCode : List (BitVec 32) := [
  0x00b63733#32]

shrincs_block winNeRun := symRun {noAlias := true} winNeCode 0x215c#64 1

theorem winNe_at : CodeAt signImage 0x215c#64 winNeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def winRankCode : List (BitVec 32) := [
  0x00174713#32, 0x40e00733#32, 0x00b775b3#32, 0x00a77533#32, 0x00a6b733#32,
  0x40b60633#32, 0x40e60633#32, 0x40a685b3#32, 0x00098513#32, 0x00003097#32,
  0x384080e7#32]

shrincs_block winRankRun := symRun {noAlias := true} winRankCode 0x2160#64 11

theorem winRank_at : CodeAt signImage 0x2160#64 winRankCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 17 instructions, 17 ordinary cycles. -/
def winOpenCode : List (BitVec 32) := [
  0x00c1f537#32, 0x11850513#32, 0x01550533#32, 0x00fff5b7#32, 0x19858593#32,
  0x015585b3#32, 0x00c1f637#32, 0x0f860613#32, 0x01560633#32, 0x00063603#32,
  0x0005b583#32, 0x00053503#32, 0xfff64613#32, 0x00c585b3#32, 0x00090613#32,
  0x00000097#32, 0x8fc080e7#32]

shrincs_block winOpenRun := symRun {noAlias := true} winOpenCode 0x218c#64 17

theorem winOpen_at : CodeAt signImage 0x218c#64 winOpenCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def winEndCode : List (BitVec 32) := [
  0x015c85b3#32, 0x00a5b023#32, 0x008a8a93#32, 0x09090913#32, 0x0014849b#32,
  0x010b0b13#32, 0x100c0c13#32, 0x010b8b93#32, 0x19aa8a63#32]

shrincs_block winEndRun := symRun {noAlias := true} winEndCode 0x21d0#64 9

theorem winEnd_at : CodeAt signImage 0x21d0#64 winEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem winECALL : CodeAt signImage 0x231c#64 [0x00000073#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem winFetch (s : MachineState) (pc : s.pc = 0x231c) :
    fetch signImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at winECALL 0 0x00000073#32 rfl s pc];rfl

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

theorem winFirst (ha : id₁ < 160000) (hb : id₂ < 160000) :
    Init.record (Offer.packed id₁ id₂) = addr (valueAt id₁) := by
  have e : Offer.packed id₁ id₂ <<< 32 = addr id₁ <<< 32 := by
    rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      Nat.shiftLeft_eq,Offer.packed_nat ha hb,addr,BitVec.toNat_ofNat]
    omega
  rw [Init.record,e]
  exact AVL.TreeInit.PathRead.stored_at ha

theorem winSecond (_hb : id₂ < 160000) :
    3288464#64 + ((addr id₂ <<< 5) - (addr id₂ <<< 3)) = addr (valueAt id₂) := by
  simp only [valueAt,addr,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_sub,
    BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem winReadValid (ha : id₁ < 160000) :
    accessValid (addr (valueAt id₁)) 8 = true ∧
    accessValid (addr (valueAt id₁)+8#64) 8 = true := by
  have e : (addr (valueAt id₁)).toNat = 3288464+24*id₁ := by
    rw [addr,BitVec.toNat_ofNat,valueAt,Nat.mod_eq_of_lt (by omega)]
  have h : (addr (valueAt id₁)+8#64).toNat = 3288464+24*id₁+8 := by
    rw [BitVec.toNat_add,e,show (8#64).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  constructor <;> apply accessValid_of_nat <;> simp only [e,h,MEMORY_BYTES] <;> omega

def winLow (s : MachineState) := Init.record (s.getMem 11529624)
def winHigh (s : MachineState) :=
  let x := s.getMem 11529624 >>> 32
  3288464#64 + ((x <<< 5) - (x <<< 3))

theorem winAddr (ha : id₁ < 160000) (hb : id₂ < 160000)
    (h : s.getMem 11529624 = Offer.packed id₁ id₂) :
    winLow s = addr (valueAt id₁) ∧ winHigh s = addr (valueAt id₂) := by
  simp only [winLow,winHigh,h,winFirst ha hb,Offer.packed_hi ha hb,winSecond hb,and_self]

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

def winner (s : MachineState) := winLoadRun.res.toState s

structure AtWin (s : MachineState) (p : Pos) (l : ℕ) (pair : VT × VT) : Prop where
  regs : InLayer s l
  pc : s.pc = 0x22ac
  leaf : (s.getReg .x13).toNat = HT.leaf p (l+1)
  tree : (s.getReg .x14).toNat = HT.tree p (l+1)
  lhs : (⟨s.getReg .x12,s.getReg .x10,0⟩ : Triple).Holds pair.1.val
  rhs : (⟨s.getReg .x15,s.getReg .x11,0⟩ : Triple).Holds pair.2.val

theorem win_load (hl : l < 3) (pc : s.pc = 0x224c) (h : InLayer s l)
    (path : Digits.PathData s p) (ok : Lower.Accepted g s pair) :
    Steps signImage s 24 24 (winner s) ∧ (winner s).mem = s.mem ∧ AtWin (winner s) p l pair := by
  obtain ⟨a,b,_,_,best,left,right,_⟩ := ok
  obtain ⟨lo,hi⟩ := winAddr left.bound.2 right.bound.2 best
  have v1 := winReadValid left.bound.2
  have v2 := winReadValid right.bound.2
  unfold winLow Init.record at lo
  unfold winHigh at hi
  dsimp only at hi
  have ob : winLoadRun.res.obligs s := by
    simp only [Result.obligs,winLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.r21,h.r27,BitVec.add_zero]
    rw [← hi] at v2
    rw [← lo] at v1
    exact ⟨v2.2,v2.1,by interval_cases l <;> decide,by interval_cases l <;> decide,v1.2,v1.1⟩
  refine ⟨symRun_sound winLoadRun winLoad_at s pc ob,rfl,⟨⟨h.r2,h.r8,h.r9,h.r18,h.r21,h.r22,h.r23,h.r24,h.r25,h.r26,h.r27⟩,h.r19,h.r20⟩,rfl,?_,?_,?_,?_⟩
  · change (s.getMem (s.getReg .x21 + 362024#64)).toNat = _
    have e := path.leaves (l+1) (by omega)
    rw [h.r21];interval_cases l <;> exact e
  · change (s.getMem (s.getReg .x21 + 364536#64)).toNat = _
    have e := path.trees (l+1) (by omega)
    rw [h.r21];interval_cases l <;> exact e
  · let q := s.getMem 11529624
    let ptr := s.getReg .x27 + ((q <<< 32 >>> 27) - (q <<< 32 >>> 29))
    change (⟨s.getMem ptr,s.getMem (ptr+8#64),0⟩ : Triple).Holds _
    have eq : ptr = addr (valueAt a) := by unfold ptr q;rw [h.r27];exact lo
    rw [eq,show addr (valueAt a) + 8#64 = addr (valueAt a + 8) from by unfold addr;rw [BitVec.ofNat_add]];exact left.value
  · let q := s.getMem 11529624 >>> 32
    let ptr := s.getReg .x27 + ((q <<< 5) - (q <<< 3))
    change (⟨s.getMem ptr,s.getMem (ptr+8#64),0⟩ : Triple).Holds _
    have eq : ptr = addr (valueAt b) := by unfold ptr q;rw [h.r27];exact hi
    rw [eq,show addr (valueAt b) + 8#64 = addr (valueAt b + 8) from by unfold addr;rw [BitVec.ofNat_add]];exact right.value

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

def winHeader (s : MachineState) :=
  (s.getReg .x24 ||| (s.getReg .x13 <<< 47) ||| (s.getReg .x14 <<< 10)) + 8#64

def winPacket (s : MachineState) :=
  Levels.words (winHeader s) 0 ⟨s.getReg .x12,s.getReg .x10,0⟩ ⟨s.getReg .x15,s.getReg .x11,0⟩

theorem win_packet (h : AtWin s p l pair) (hl : l < 3) :
    S2795.Wire.packWords 8 (winPacket s) = HT.wordBlock p (l+1) 0 (nodes pair) := by
  have tag : (s.getReg .x24).toNat = 256*(l+1) := by
    rw [h.regs.r24];interval_cases l <;> decide
  have extra : wordExtra (addr (8*(l+1))) 0 = 0 := by
    unfold wordExtra
    rw [show (0:Word) <<< 5 = 0#64 from rfl,BitVec.and_zero];rfl
  have add : s.getReg .x24 ||| (s.getReg .x14 <<< 10) =
      s.getReg .x24 + (s.getReg .x14 <<< 10) := by
    rw [BitVec.toNat_eq,concatenate _ _ 10 54 rfl (by omega),BitVec.toNat_add,
      BitVec.toNat_shiftLeft (x:=s.getReg .x14),Nat.shiftLeft_eq,tag,h.tree]
    have := Address.tree_lt p (l+1)
    omega
  have hh : winHeader s = wordHead (s.getReg .x24) (s.getReg .x14) (s.getReg .x13) := by
    rw [winHeader,wordHead,← add,BitVec.or_comm (s.getReg .x24),BitVec.or_assoc]
  have off : (addr (8*(l+1))).toNat = 8*(l+1) := by
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have packed := word_block (pair:=nodes pair) (by omega : l+1 < 4) tag h.tree h.leaf off
    (show (0:Word).toNat = 0 from rfl) (by decide) h.lhs h.rhs
  rw [extra,← hh] at packed
  exact packed

def winSent (s : MachineState) := winSendRun.res.toState s

theorem win_send_mem (h : InLayer s l) (q : Word) :
    (winSent s).getMem q = storeBlock s 16769128 (winPacket s) q := by
  simp only [winSent,Result.toState_getMem,winSendRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    h.r8,storeBlock,winPacket,Levels.words,winHeader,mix40,mix41,
    show 0#64 <<< 41 = 0#64 from rfl,show 0#64 <<< 40 = 0#64 from rfl,
    show (0 : Word) = 0#64 from rfl,BitVec.zero_or,BitVec.or_zero]
  rfl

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

def winAway (q : Word) := q.toNat < 16769128 ∨ 16769224 ≤ q.toNat
def winFrame (s u : MachineState) := ∀ q, winAway q → u.getMem q = s.getMem q

structure WinAnswer (s : MachineState) (l : ℕ) (u : MachineState) (x : Answer) : Prop where
  pc : u.pc = 0x2320
  regs : InLayer u l
  low : u.getMem 16769192 = lowWord x
  mid : u.getMem 16769200 = Limbs.b x
  high : u.getMem 16769208 = Limbs.c x
  mem : winFrame s u

theorem win_send (h : AtWin s p l pair) (hl : l < 3) :
    Within signImage s (ask (HT.wordBlock p (l+1) 0 (nodes pair))) 158 (WinAnswer s l) := by
  have ob : winSendRun.res.obligs s := by
    simp only [Result.obligs,winSendRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.regs.r8]
    decide
  have run : Steps signImage s 28 28 (winSent s) := symRun_sound winSendRun winSend_at s h.pc ob
  have p₁ : (winSent s).getReg .x10 = 16769128 := by
    change s.getReg .x8 + 18446744073709551272#64 = _
    rw [h.regs.r8];rfl
  have p₂ : (winSent s).getReg .x11 = 64 := rfl
  have p₃ : (winSent s).getReg .x12 = 16769192 := by
    change s.getReg .x8 + 18446744073709551336#64 = _
    rw [h.regs.r8];rfl
  have p₅ : (winSent s).getReg .x5 = 0 := rfl
  have valid : hashArgumentsValid (winSent s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 p₁ p₂ p₃ <;> decide
  have hash : hashInput (winSent s) = asQuery (HT.wordBlock p (l+1) 0 (nodes pair)) := by
    rw [read_block (win_send_mem h.regs) _ _ p₁ p₂,win_packet h hl] <;> decide
  have fetch := winFetch (winSent s) rfl
  refine (SimRun.steps_then run (SimRun.of_hash fetch p₅ valid hash)).conseq (by decide) ?_
  rintro u x fee ⟨cost,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (winSent s) x
  rw [p₃] at hw
  refine ⟨⟨(writeHash_pc _ _).trans rfl,h.regs.keep ?_,hw.1,hw.2.1,hw.2.2.1,?_⟩,le_rfl⟩
  · intro rr hr
    rw [writeHash_getReg]
    simp only [loopRegs,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro q away
    rw [writeHash_getMem_ne,win_send_mem h.regs,storeBlock]
    · repeat' rw [if_neg (by intro e;subst q;exact absurd away (by unfold winAway;decide))]
    all_goals rw [p₃];intro e;subst q;exact absurd away (by unfold winAway;decide)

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

structure WinRem (s : MachineState) (l : ℕ) (x : Answer) : Prop where
  regs : InLayer s l
  low : s.getReg .x13 = lo64 (residual (l+1) x)
  high : s.getReg .x12 = hi64 (residual (l+1) x)
  lo : s.getReg .x10 = lo64 (NX (l+1))
  hi : s.getReg .x11 = hi64 (NX (l+1))

theorem win_estimate (hl : l < 3) (ans : WinAnswer s l u x) (tb : AVL.TreeInit.TablesOK u) :
    ∃ v, Steps signImage u 22 34 v ∧ v.mem = u.mem ∧ v.pc = 0x2378 ∧ WinRem v l x := by
  have h := ans.regs
  have ob : winEstimateRun.res.obligs u := by
    simp only [Result.obligs,winEstimateRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.r8,h.r21,h.r22]
    interval_cases l <;> decide
  let v := winEstimateRun.res.toState u
  have lo : v.getReg .x10 = lo64 (NX (l+1)) := by
    change u.getMem (u.getReg .x22) = _
    rw [h.r22]
    have e := Offer.nx_lo tb (by omega : l+1 < 4)
    interval_cases l <;> exact e
  have hi : v.getReg .x11 = hi64 (NX (l+1)) := by
    change u.getMem (u.getReg .x22 + 8#64) = _
    rw [h.r22]
    have e := Offer.nx_hi tb (by omega : l+1 < 4)
    interval_cases l <;> exact e
  let q := rv64_mulhu
    ((u.getMem (u.getReg .x8 + 18446744073709551352#64) <<< 48) |||
     (u.getMem (u.getReg .x8 + 18446744073709551344#64) >>> 16)) (u.getMem (u.getReg .x21 + 16773376#64)) >>> 16
  have mid : u.getMem (u.getReg .x8 + 18446744073709551344#64) = Limbs.b x := by
    rw [h.r8];exact ans.mid
  have low : u.getMem (u.getReg .x8 + 18446744073709551336#64) = lowWord x := by
    rw [h.r8];exact ans.low
  have high : u.getMem (u.getReg .x8 + 18446744073709551352#64) = Limbs.c x := by
    rw [h.r8];exact ans.high
  have qeq : q = wordQ (l+1) x := by
    have eq : u.getReg .x21 + 16773376#64 = Offer.invAddress (l+1) := by
      rw [h.r21];interval_cases l <;> rfl
    unfold q
    have comm (a b : Word) : rv64_mulhu a b = rv64_mulhu b a := by
      rw [BitVec.toNat_eq,mulhu_toNat,mulhu_toNat,Nat.mul_comm]
    rw [eq,Offer.inv_table tb (by omega),high,mid,comm];rfl
  obtain ⟨e,f⟩ := first_subtraction (l+1) (by omega) x
  refine ⟨v,symRun_sound winEstimateRun winEstimate_at u ans.pc ob,rfl,rfl,
    ⟨⟨h.r2,h.r8,h.r9,h.r18,h.r21,h.r22,h.r23,h.r24,h.r25,h.r26,h.r27⟩,h.r19,h.r20⟩,?_,?_,lo,hi⟩
  · have a : v.getReg .x13 =
        u.getMem (u.getReg .x8 + 18446744073709551336#64) - q * v.getReg .x10 := rfl
    rw [a,low,qeq,lo];exact e
  · have a : v.getReg .x12 = u.getMem (u.getReg .x8 + 18446744073709551344#64) -
        (rv64_mulhu q (v.getReg .x10) + q * v.getReg .x11) -
        borrow (u.getMem (u.getReg .x8 + 18446744073709551336#64)) (q * v.getReg .x10) := rfl
    rw [a,mid,low,qeq,lo,hi];exact f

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

theorem win_compare (pc : s.pc = 0x2378) (hl : l < 3) (h : WinRem s l x) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 3 ∧ u.mem = s.mem ∧ u.pc = 0x2160 ∧
      WinRem u l x ∧ u.getReg .x14 = takeWord (residual (l+1) x) (NX (l+1)) := by
  let v := winCmpRun.res.toState s
  have run : Steps signImage s 1 1 v := symRun_sound winCmpRun winCmp_at _ pc (by trivial)
  have pv : v.pc = if hi64 (residual (l+1) x) = hi64 (NX (l+1)) then 0x237c else 0x215c := by
    have g : v.pc = if s.getReg .x12 != s.getReg .x11 then 0x215c else 0x237c := rfl
    simp only [g,h.high,h.hi,bne_iff_ne,ne_eq,ite_not]
  have hr := (residual_spec (l+1) (by omega) x).2.2
  have hn : NX (l+1) < 2^128 := by have := (nx_bounds (l+1) (by omega)).2.1;omega
  split at pv
  · rename_i eq
    refine ⟨_,_,run.trans (symRun_sound winEqRun winEq_at v pv (by trivial)),by decide,rfl,rfl,
      ⟨⟨⟨h.regs.r2,h.regs.r8,h.regs.r9,h.regs.r18,h.regs.r21,h.regs.r22,h.regs.r23,h.regs.r24,h.regs.r25,h.regs.r26,h.regs.r27⟩,h.regs.r19,h.regs.r20⟩,h.low,h.high,h.lo,h.hi⟩,?_⟩
    rw [← compare_low hr hn eq,← h.low,← h.lo];rfl
  · rename_i ne
    refine ⟨_,_,run.trans (symRun_sound winNeRun winNe_at v pv (by trivial)),by decide,rfl,rfl,
      ⟨⟨⟨h.regs.r2,h.regs.r8,h.regs.r9,h.regs.r18,h.regs.r21,h.regs.r22,h.regs.r23,h.regs.r24,h.regs.r25,h.regs.r26,h.regs.r27⟩,h.regs.r19,h.regs.r20⟩,h.low,h.high,h.lo,h.hi⟩,?_⟩
    rw [← compare_high hr hn ne,← h.high,← h.hi];rfl

theorem win_rank (hl : l < 3) (pc : s.pc = 0x2160) (h : WinRem s l x)
    (test : s.getReg .x14 = takeWord (residual (l+1) x) (NX (l+1))) :
    ∃ u, Steps signImage s 11 11 u ∧ u.mem = s.mem ∧ u.getReg .x1 = 0x218c ∧
    InLayer u l ∧ Rank.Start u (l+1) (input x % NX (l+1)) := by
  let u := winRankRun.res.toState s
  let mask := -(s.getReg .x14 ^^^ 1#64)
  have eq : mask = 0#64 - (s.getReg .x14 ^^^ 1#64) := by
    rw [show 0#64 = (0:Word) from rfl,zero_sub]
  have lo : u.getReg .x11 = s.getReg .x13 - (mask &&& s.getReg .x10) := by rw [eq];rfl
  have hi : u.getReg .x12 = s.getReg .x12 - (mask &&& s.getReg .x11) -
      borrow (s.getReg .x13) (mask &&& s.getReg .x10) := by rw [eq];rfl
  obtain ⟨a,b⟩ := Rank.offer_rank (l+1) (by omega) x
  unfold mask at lo hi
  rw [h.low,test,h.lo,a] at lo
  rw [h.high,h.low,test,h.hi,h.lo,b] at hi
  exact ⟨u,symRun_sound winRankRun winRank_at s pc (by trivial),rfl,rfl,
    ⟨⟨h.regs.r2,h.regs.r8,h.regs.r9,h.regs.r18,h.regs.r21,h.regs.r22,h.regs.r23,h.regs.r24,h.regs.r25,h.regs.r26,h.regs.r27⟩,h.regs.r19,h.regs.r20⟩,rfl,h.regs.r19,lo,hi⟩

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

def winSafe (s u : MachineState) :=
  ∀ q : Word, (q.toNat < 16769024 ∨ 16769088 ≤ q.toNat) →
    Offer.NotDigits q → u.getMem q = s.getMem q

theorem win_unrank (hl : l < 3) (h : WinAnswer s l u x) (data : Init.Data seed t u) :
    ∃ v k c, Steps signImage u k c v ∧ k ≤ 2824 ∧ c ≤ 2824 ∧ v.pc = 0x218c ∧
      InLayer v l ∧ LowerLeaf.Digits v (l+1) (wordDigits (l+1) (input x % NX (l+1))) ∧
      winSafe u v := by
  obtain ⟨v,sv,mv,pv,hv⟩ := win_estimate hl h data.pre.high
  obtain ⟨w,k,sw,hk,mw,pw,hw,test⟩ := win_compare pv hl hv
  obtain ⟨z,sz,mz,link,hz,start⟩ := win_rank hl pw hw test
  have mem := mz.trans (mw.trans mv)
  have du := Stable.data (s:=u) (u:=z) (fun q _ => congrFun mem q) data
  have next : l+1 < 4 := by omega
  have room : Rank.FrameBase 16769024 := .inl rfl
  have rsp : z.getReg .x2 = 16769024 + 64#64 := hz.r2
  obtain ⟨y,n,c,sy,hn,hc,hy⟩ := Rank.unrank_run start next
    (Offer.rank_params du.pre.high next) rsp room
    (Nat.mod_lt _ (nx_bounds _ next).1) du.books
  refine ⟨_,_,_,((sv.trans sw).trans sz).trans sy,by omega,by omega,?_,
    hz.keep (callee hy.regs),Counter.digits_at hy next (Counter.ranks_preserve hy room du.pre.high),
    fun q hq hd => (hy.mem _ hq hd).trans (congrFun mem _)⟩
  rw [hy.pc,link];rfl

def winFixed (s u : MachineState) :=
  ∀ q : Word, (q.toNat < 16769024 ∨ 16769224 ≤ q.toNat) →
    Offer.NotDigits q → u.getMem q = s.getMem q

structure WinPost (s : MachineState) (l : ℕ) (u : MachineState) (x : Answer) : Prop where
  pc : u.pc = 0x218c
  regs : InLayer u l
  digits : LowerLeaf.Digits u (l+1) (wordDigits (l+1) (input x % NX (l+1)))
  mem : winFixed s u

theorem run_winner (hl : l < 3) (pc : s.pc = 0x224c) (h : InLayer s l)
    (path : Digits.PathData s p) (ok : Lower.Accepted g s pair) (data : Init.Data seed t s) :
    Within signImage s (ask (HT.wordBlock p (l+1) 0 (nodes pair))) 3006 (WinPost s l) := by
  obtain ⟨steps,mem,loaded⟩ := win_load hl pc h path ok
  refine Within.prefix_steps steps (Within.suffix_steps (win_send loaded hl) (e:=2824) ?_)
    (e:=24) le_rfl le_rfl
  intro u x ans
  have keep : Stable s u := by
    intro q hq
    unfold fixed at hq
    exact (ans.mem q (by unfold winAway;omega)).trans (congrFun mem q)
  obtain ⟨v,k,c,sv,hk,hc,pv,regs,digs,fr⟩ := win_unrank hl ans (keep.data data)
  refine ⟨_,_,_,sv,hk,hc,pv,regs,digs,?_⟩
  intro q hq hd
  exact (fr q (by omega) hd).trans ((ans.mem q (by unfold winAway;omega)).trans (congrFun mem _))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowExtract

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Init (iw nodeAt Trail src safeRecords links record unsigned clobber temp choiceRegs
  walkRegs store2 lw load_at pickRun pick_at leftRun left_at rightRun right_at saveRun save_at
  downRun down_at headRun head_at pushRun push_at popRun pop_at)

set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def buf (l : ℕ) := iw (12711808 + 144*l)
def slot (l j : ℕ) := iw (12711808 + 144*l + 16*j)

def checkpoint (idx h : ℕ) :=
  let x := (1#64 <<< ((iw h).toNat % 64)) + (iw idx >>> 1)
  2531704#64 + ((x <<< 7) - (x <<< 4)) + 40#64

def goesLeft (idx d : ℕ) :=
  ((iw idx >>> ((iw d).toNat % 64)) &&& 1#64) = 0#64

instance (idx d : ℕ) : Decidable (goesLeft idx d) := by unfold goesLeft;infer_instance

/-- The pair at depth d+1 selects the record of the next pair and
the sibling saved at path index d. Only the reached records matter. -/
structure Readable (s : MachineState) (idx h : ℕ) (z : Trail) : Prop where
  root : z.atDepth h = 11529624
  link : ∀ d, d < h → 0 < d → z.atDepth d = links (z.chosen d)
  pairs : ∀ d, d < h →
    let a := z.atDepth (d+1)
    let b := record (z.other d)
    accessValid a 4 = true ∧ accessValid (a+4#64) 4 = true ∧
    src (alignToDword a) ∧ src (alignToDword (a+4#64)) ∧
    accessValid b 8 = true ∧ accessValid (b+8#64) 8 = true ∧
    src b ∧ src (b+8#64) ∧
    ((s.getWord32 a).signExtend 64, (s.getWord32 (a+4#64)).signExtend 64) =
      (if goesLeft idx (d+1) then (z.chosen d,z.other d) else (z.other d,z.chosen d)) ∧
    nodeAt s b (z.path d)
  last : accessValid (checkpoint idx h) 8 = true ∧ src (checkpoint idx h) ∧
    (unsigned (z.chosen 0) - s.getMem (checkpoint idx h)).toNat = z.offset

theorem Readable.keep {s u : MachineState} {idx h : ℕ} {z : Trail}
    (read : Readable s idx h z) (hm : safeRecords s u) : Readable u idx h z := by
  refine ⟨read.root,read.link,?_,?_⟩
  · intro d hd
    obtain ⟨av,bv,aa,bb,nv,mv,nn,mm,eq,e⟩ := read.pairs d hd
    refine ⟨av,bv,aa,bb,nv,mv,nn,mm,?_,?_⟩
    · unfold MachineState.getWord32
      rw [hm _ aa,hm _ bb];exact eq
    · rw [nodeAt,hm _ nn,hm _ mm];exact e
  · refine ⟨read.last.1,read.last.2.1,?_⟩
    rw [hm _ read.last.2.1];exact read.last.2.2

theorem slot_nat {l d : ℕ} (hl : l < 3) (hd : d < 9) :
    (slot l d).toNat = 12711808 + 144*l + 16*d ∧
    (slot l d + 8#64).toNat = 12711808 + 144*l + 16*d + 8 := by
  rw [slot,iw,BitVec.toNat_add,BitVec.toNat_ofNat,show (8#64).toNat = 8 by rfl]
  omega

theorem slot_valid {l d : ℕ} (hl : l < 3) (hd : d < 9) :
    accessValid (slot l d) 8 = true ∧ accessValid (slot l d + 8#64) 8 = true := by
  obtain ⟨ha,hb⟩ := slot_nat hl hd
  constructor <;> apply accessValid_of_nat <;> try unfold MEMORY_BYTES
  all_goals omega

theorem prev_slot (l d : ℕ) : slot l (d+1) + (-16#64) = slot l d := by
  rw [slot,slot,iw,iw,Nat.mul_succ,← Nat.add_assoc,← bv_ofNat_add]
  rw [add_assoc,show BitVec.ofNat 64 16 + -16#64 = 0 by rfl,add_zero]

theorem load_pair {s : MachineState} {idx h d : ℕ} {z : Trail}
    (hd : d < h) (read : Readable s idx h z)
    (hp : s.pc = 0x1afc)
    (h15 : s.getReg .x15 = z.atDepth (d+1))
    (h16 : s.getReg .x16 = z.atDepth (d+1) + 4#64) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x1b04 ∧
      (u.getReg .x16,u.getReg .x17) =
      (if goesLeft idx (d+1) then (z.chosen d,z.other d) else (z.other d,z.chosen d)) ∧
      RegsPreserved choiceRegs s u ∧ u.mem = s.mem := by
  obtain ⟨av,bv,_,_,_,_,_,_,he,_⟩ := read.pairs d hd
  have hf : fetch signImage s = some (.base (.LW .x17 .x16 0)) :=
    CodeAt.fetch_at load_at 0 0x00082883#32 rfl s hp
  have hv := lw hf h16 bv
  let v := (s.setReg .x17 ((s.getWord32 (z.atDepth (d+1)+4#64)).signExtend 64)).setPC (s.pc+4#64)
  have pv : v.pc = 0x1b00 := by change s.pc + 4#64 = _;rw [hp];rfl
  have hg : fetch signImage v = some (.base (.LW .x16 .x15 0)) :=
    CodeAt.fetch_at load_at 1 0x0007a803#32 rfl v pv
  have hw := lw hg (show v.getReg .x15 = _ from h15) av
  let w := (v.setReg .x16 ((v.getWord32 (z.atDepth (d+1))).signExtend 64)).setPC (v.pc+4#64)
  have pw : w.pc = 0x1b04 := by change v.pc + 4#64 = _;rw [pv];rfl
  refine ⟨w,hv.trans hw,pw,he,?_,rfl⟩
  intro a ha
  have e : a ≠ .x16 ∧ a ≠ .x17 := by simp [choiceRegs] at ha;tauto
  simp only [w,v,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ e.1.symm,
    MachineState.getReg_setReg_ne _ _ _ _ e.2.symm]


theorem order_pair {x : MachineState} {idx d : ℕ} {z : Trail}
    (px : x.pc = if goesLeft idx (d+1) then 0x1b18 else 0x1b10)
    (eq : (x.getReg .x16,x.getReg .x17) =
      (if goesLeft idx (d+1) then (z.chosen d,z.other d) else (z.other d,z.chosen d))) :
    ∃ u, Steps signImage x 2 2 u ∧ u.pc = 0x1b20 ∧
      u.getReg .x15 = z.chosen d ∧ u.getReg .x16 = z.other d ∧
      RegsPreserved choiceRegs x u ∧ u.mem = x.mem := by
  split at px
  · rename_i hl
    rw [if_pos hl,Prod.mk.injEq] at eq
    have hu := symRun_sound leftRun left_at x px (by trivial)
    exact ⟨_,hu,rfl,eq.1,eq.2,SymState.regsPreserved rfl x _,rfl⟩
  · rename_i hl
    rw [if_neg hl,Prod.mk.injEq] at eq
    have hu := symRun_sound rightRun right_at x px (by trivial)
    exact ⟨_,hu,rfl,eq.2,eq.1,SymState.regsPreserved rfl x _,rfl⟩

theorem pick_pair {s : MachineState} {idx h d : ℕ} {z : Trail}
    (hd : d < h) (read : Readable s idx h z)
    (hp : s.pc = 0x1afc) (h10 : s.getReg .x10 = iw idx)
    (h14 : s.getReg .x14 = iw (d+1))
    (h15 : s.getReg .x15 = z.atDepth (d+1))
    (h16 : s.getReg .x16 = z.atDepth (d+1) + 4#64) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x1b20 ∧
      u.getReg .x15 = z.chosen d ∧ u.getReg .x16 = z.other d ∧
      RegsPreserved choiceRegs s u ∧ u.mem = s.mem := by
  obtain ⟨w,hw,pw,he,rw',mw⟩ := load_pair hd read hp h15 h16
  have hx := symRun_sound pickRun pick_at w pw (by trivial)
  let x := pickRun.res.toState w
  have px : x.pc = if goesLeft idx (d+1) then 0x1b18 else 0x1b10 := by
    have e10 := (rw' _ (by decide)).trans h10
    have e14 := (rw' _ (by decide)).trans h14
    simp only [x,Result.toState,SymState.toState_pc,pickRun.res,E.eval,BinOp.eval,CmpOp.eval,
      beq_iff_eq,e10,e14,goesLeft]
    split <;> rfl
  have eq : (x.getReg .x16,x.getReg .x17) =
      (if goesLeft idx (d+1) then (z.chosen d,z.other d) else (z.other d,z.chosen d)) := he
  have rx : RegsPreserved choiceRegs w x := SymState.regsPreserved rfl w _
  have reg : RegsPreserved choiceRegs s x := rw'.trans rx (fun _ e => e) (fun _ e => e)
  obtain ⟨u,hu,pu,a,b,ru,mu⟩ := order_pair px eq
  exact ⟨u,(hw.trans hx).trans hu,pu,a,b,
    reg.trans ru (fun _ e => e) (fun _ e => e),mu.trans mw⟩

theorem save_pair {s : MachineState} {idx h l d : ℕ} {z : Trail}
    (hl : l < 3) (hb : h ≤ 9) (hd : d < h) (read : Readable s idx h z)
    (hp : s.pc = 0x1b20) (h12 : s.getReg .x12 = slot l d)
    (h13 : s.getReg .x13 = 3288464#64) (h14 : s.getReg .x14 = iw (d+1))
    (h15 : s.getReg .x15 = z.chosen d) (h16 : s.getReg .x16 = z.other d) :
    ∃ u, Steps signImage s 13 13 u ∧ u.pc = (if d = 0 then 0x1b74 else 0x1b54) ∧
      u.getReg .x15 = unsigned (z.chosen d) ∧ u.getReg .x14 = iw d ∧
      u.getReg .x12 = slot l d ∧ RegsPreserved walkRegs s u ∧
      ∀ p, u.getMem p = store2 s (slot l d) (record (z.other d)) p := by
  obtain ⟨_,_,_,_,av,bv,_⟩ := read.pairs d hd
  obtain ⟨cv,dv⟩ := slot_valid hl (by omega : d < 9)
  have ho : saveRun.res.obligs s := by
    simp only [Result.obligs,saveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h12,h13,h16,BitVec.add_zero]
    exact ⟨cv,dv,av,bv⟩
  have he : iw (d+1) + 0xffffffffffffffff#64 = iw d := by
    unfold iw
    rw [← bv_ofNat_add,add_assoc,show BitVec.ofNat 64 1 + 0xffffffffffffffff#64 = 0 by rfl,add_zero]
  have hz : iw d = 0#64 ↔ d = 0 := by
    rw [BitVec.toNat_eq,iw,BitVec.toNat_ofNat,show (0#64).toNat = 0 from rfl];omega
  have hu := symRun_sound saveRun save_at s hp ho
  refine ⟨_,hu,?_,?_,?_,h12,SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.toState,SymState.toState_pc,saveRun.res,E.eval,BinOp.eval,CmpOp.eval,
      h14,he,beq_iff_eq,hz]
    split <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,saveRun.res,RegFile.get,E.eval,
      BinOp.eval,h15]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,saveRun.res,RegFile.get,E.eval,
      BinOp.eval,h14,he]
  · intro p
    simp only [Result.toState,SymState.toState_getMem,saveRun.res,memEval,Addr.eval,E.eval,
      BinOp.eval,h12,h13,h16,BitVec.add_zero]
    rfl

theorem step_down {s : MachineState} {idx h l d : ℕ} {z : Trail}
    (hd : d+1 < h) (read : Readable s idx h z)
    (hp : s.pc = 0x1b54) (h12 : s.getReg .x12 = slot l (d+1))
    (h13 : s.getReg .x13 = 3288464#64) (h15 : s.getReg .x15 = unsigned (z.chosen (d+1))) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = 0x1afc ∧ u.getReg .x12 = slot l d ∧
      u.getReg .x15 = z.atDepth (d+1) ∧ u.getReg .x16 = z.atDepth (d+1) + 4#64 ∧
      u.getReg .x14 = s.getReg .x14 ∧ RegsPreserved walkRegs s u ∧ u.mem = s.mem := by
  have hu := symRun_sound downRun down_at s hp (by trivial)
  refine ⟨_,hu,rfl,?_,?_,?_,rfl,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [Result.toState,SymState.toState_getReg,downRun.res,RegFile.get,E.eval,
      BinOp.eval,h12]
    exact prev_slot _ _
  · rw [read.link _ hd (by omega)]
    simp only [Result.toState,SymState.toState_getReg,downRun.res,RegFile.get,E.eval,
      BinOp.eval,h15,h13]
    rfl
  · rw [read.link _ hd (by omega),links,add_assoc _ 16#64 4#64]
    simp only [Result.toState,SymState.toState_getReg,downRun.res,RegFile.get,E.eval,
      BinOp.eval,h15,h13]
    rfl

def slots (s u : MachineState) (l n : ℕ) : Prop :=
  ∀ p : Word, p.toNat < 12711808 + 144*l ∨ 12711808 + 144*l + 16*n ≤ p.toNat →
    u.getMem p = s.getMem p

theorem slots.safe {s u : MachineState} {l n : ℕ} (hk : slots s u l n) :
    safeRecords s u := by
  intro p hp
  exact hk p (by have := hp.2; omega)

theorem walk {idx h l : ℕ} {z : Trail} (hl : l < 3) (hb : h ≤ 9) (d : ℕ) (hd : d < h)
    {s : MachineState} (read : Readable s idx h z)
    (hp : s.pc = 0x1afc) (h10 : s.getReg .x10 = iw idx)
    (h12 : s.getReg .x12 = slot l d) (h13 : s.getReg .x13 = 3288464#64)
    (h14 : s.getReg .x14 = iw (d+1)) (h15 : s.getReg .x15 = z.atDepth (d+1))
    (h16 : s.getReg .x16 = z.atDepth (d+1) + 4#64) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 28*d + 20 ∧ u.pc = 0x1b74 ∧
      u.getReg .x15 = unsigned (z.chosen 0) ∧ RegsPreserved walkRegs s u ∧
      slots s u l (d+1) ∧ ∀ j, j ≤ d → nodeAt u (slot l j) (z.path j) := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    obtain ⟨v,hv,pv,c,o,rv,mv⟩ := pick_pair hd read hp h10 h14 h15 h16
    have hh := read.keep (u := v) (fun p _ => congrFun mv p)
    obtain ⟨w,hw,pw,cw,ew,aw,rw',mw⟩ := save_pair hl hb hd hh pv
      ((rv _ (by decide)).trans h12) ((rv _ (by decide)).trans h13)
      ((rv _ (by decide)).trans h14) c o
    have reg : RegsPreserved walkRegs s w :=
      rv.trans rw' (by simp [choiceRegs,walkRegs]) (fun _ x => x)
    obtain ⟨ha,hb⟩ := slot_nat hl (by omega : d < 9)
    have changed : slots s w l (d+1) := by
      intro p ph
      have na : p ≠ slot l d := by rw [ne_eq,BitVec.toNat_eq,ha];omega
      have nb : p ≠ slot l d + 8#64 := by rw [ne_eq,BitVec.toNat_eq,hb];omega
      rw [mw,store2,if_neg na,if_neg nb];exact congrFun mv p
    have fresh : nodeAt w (slot l d) (z.path d) := by
      have ne : slot l d + 8#64 ≠ slot l d := by rw [ne_eq,BitVec.toNat_eq,ha,hb];omega
      rw [nodeAt,mw,mw,store2,if_pos rfl,store2,if_neg ne,if_pos rfl]
      exact (hh.pairs d hd).2.2.2.2.2.2.2.2.2
    cases d with
    | zero =>
      refine ⟨_,_,hv.trans hw,by decide,pw,cw,reg,changed,?_⟩
      intro j hj
      rw [show j = 0 by omega]
      exact fresh
    | succ d =>
      have h' := read.keep changed.safe
      have a13 := (reg _ (by decide)).trans h13
      obtain ⟨x,hx,px,ax,lx,bx,ex,rx,mx⟩ := step_down hd h' pw aw a13 cw
      have total : RegsPreserved walkRegs s x :=
        reg.trans rx (fun _ e => e) (fun _ e => e)
      have h'' := h'.keep (u := x) (fun p _ => congrFun mx p)
      obtain ⟨u,k,hu,hk,pu,cu,ru,mu,done⟩ := ih d (by omega) (by omega) h'' px
        ((total _ (by decide)).trans h10) ax ((total _ (by decide)).trans h13)
        (ex.trans ew) lx bx
      refine ⟨_,_,((hv.trans hw).trans hx).trans hu,by omega,pu,cu,
        total.trans ru (fun _ e => e) (fun _ e => e),?_,?_⟩
      · intro p ph
        exact (mu p (by omega)).trans ((congrFun mx p).trans (changed p ph))
      · intro j hj
        by_cases le : j ≤ d
        · exact done j le
        rw [show j = d+1 by omega,nodeAt,mu _ (by omega),mu _ (by omega),
          show x.getMem = w.getMem from mx]
        exact fresh

def scratch (s u : MachineState) : Prop :=
  MemEqOutside [(16769072,16769088)] s u

theorem next_pc {s : MachineState} {h : ℕ} (hn : 0 < h) (hb : h ≤ 9)
    (hp : s.pc = 0x1ac4) (h11 : s.getReg .x11 = iw h) :
    ∃ v, Steps signImage s 1 1 v ∧ v.pc = 0x1ac8 ∧ RegsPreserved [] s v ∧ v.mem = s.mem := by
  have hv := symRun_sound headRun head_at s hp (by trivial)
  let v := headRun.res.toState s
  have hz : iw h ≠ 0#64 := by
    rw [ne_eq,BitVec.toNat_eq,iw,BitVec.toNat_ofNat,show (0#64).toNat = 0 from rfl]
    omega
  have pv : v.pc = 0x1ac8 := by
    simp only [v,Result.toState,SymState.toState_pc,headRun.res,E.eval,CmpOp.eval,
      h11,beq_iff_eq,show 0#64 = (0 : Word) from rfl]
    exact if_neg hz
  exact ⟨v,hv,pv,SymState.regsPreserved rfl s _,rfl⟩

theorem buf_end {l h d : ℕ} (hd : h = d+1) :
    (iw h <<< ((4#64).toNat % 64)) + buf l + 0xfffffffffffffff0#64 = slot l d := by
    have eq : iw h <<< ((4#64).toNat % 64) = iw (16*h) := by
      rw [BitVec.toNat_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, iw, iw,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      change (h % 2^64 * 16) % 2^64 = (16*h) % 2^64
      rw [Nat.mul_comm _ 16, Nat.mul_mod_mod]
    rw [eq,add_comm (iw _),buf,iw,iw,bv_ofNat_add,hd]
    exact prev_slot _ _

theorem push_mem (v : MachineState) (hs : v.getReg .x2 = 16769088)
    (hf : v.getReg .x8 = 16769472) (hr : v.getReg .x1 = 0x21d0) (p : Word) :
    (pushRun.res.toState v).getMem p =
      if p = 16769072 then 16769472 else if p = 16769080 then 0x21d0 else v.getMem p := by
  simp only [Result.toState,SymState.toState_getMem,pushRun.res,memEval,Addr.eval,E.eval,
    hs,hf,hr]
  rfl

theorem push_path {s : MachineState} {l h d : ℕ} (hb : h ≤ 9) (hd : h = d+1)
    (hp : s.pc = 0x1ac4) (hs : s.getReg .x2 = 16769088)
    (hf : s.getReg .x8 = 16769472) (hr : s.getReg .x1 = 0x21d0)
    (h11 : s.getReg .x11 = iw h) (h12 : s.getReg .x12 = buf l) :
    ∃ u, Steps signImage s 14 14 u ∧ u.pc = 0x1afc ∧ u.getReg .x2 = 16769072 ∧
      u.getReg .x12 = slot l d ∧ u.getReg .x13 = 3288464#64 ∧
      u.getReg .x14 = iw (d+1) ∧ u.getReg .x15 = 11529624 ∧
      u.getReg .x16 = 11529624 + 4#64 ∧ u.getMem 16769072 = 16769472 ∧
      u.getMem 16769080 = 0x21d0 ∧ RegsPreserved (.x2::.x8::.x13::walkRegs) s u ∧
      scratch s u := by
  obtain ⟨v,hv,pv,rv,mv⟩ := next_pc (by omega) hb hp h11
  have hs' : v.getReg .x2 = _ := (rv _ (by decide)).trans hs
  have hf' : v.getReg .x8 = _ := (rv _ (by decide)).trans hf
  have hr' : v.getReg .x1 = _ := (rv _ (by decide)).trans hr
  have ho : pushRun.res.obligs v := by
    simp only [Result.obligs,pushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs']
    decide
  have hu := symRun_sound pushRun push_at v pv ho
  have mm := push_mem v hs' hf' hr'
  refine ⟨_,hv.trans hu,rfl,?_,?_,rfl,((rv _ (by decide)).trans h11).trans (congrArg iw hd),rfl,rfl,?_,?_,?_,?_⟩
  · simp only [Result.toState,SymState.toState_getReg,pushRun.res,RegFile.get,E.eval,
      BinOp.eval,hs']
    rfl
  · have e11 : v.getReg .x11 = _ := (rv _ (by decide)).trans h11
    have e12 : v.getReg .x12 = _ := (rv _ (by decide)).trans h12
    simp only [Result.toState,SymState.toState_getReg,pushRun.res,RegFile.get,E.eval,
      BinOp.eval,e11,e12]
    exact buf_end hd
  · rw [mm];rfl
  · rw [mm];rfl
  · exact rv.trans (SymState.regsPreserved (clob := .x2::.x8::.x13::walkRegs) rfl v _)
      (by simp) (fun _ e => e)
  · intro p ph
    have hw : p.toNat < 16769072 ∨ 16769088 ≤ p.toNat := ph (16769072,16769088) (by simp)
    rw [mm,if_neg (by intro e;rw [e] at hw;revert hw;decide),
      if_neg (by intro e;rw [e] at hw;revert hw;decide)]
    exact congrFun mv p

theorem checkpoint_eq (idx h : ℕ) :
    checkpoint idx h =
      let x := (1#64 <<< ((iw h).toNat % 64)) + (iw idx >>> 1)
      ((x <<< 7) - (x <<< 4)) + 2531744#64 := by
  dsimp only [checkpoint]
  rw [add_comm 2531704#64,add_assoc]
  rfl

theorem pop_path {s : MachineState} {idx h : ℕ} {z : Trail} (read : Readable s idx h z)
    (hp : s.pc = 0x1b74) (hs : s.getReg .x2 = 16769072)
    (h10 : s.getReg .x10 = iw idx) (h11 : s.getReg .x11 = iw h)
    (h15 : s.getReg .x15 = unsigned (z.chosen 0))
    (hf : s.getMem 16769072 = 16769472) (hr : s.getMem 16769080 = 0x21d0) :
    ∃ u, Steps signImage s 16 16 u ∧ u.pc = 0x21d0 ∧
      u.getReg .x2 = 16769088 ∧ u.getReg .x8 = 16769472 ∧
      (u.getReg .x10).toNat = z.offset ∧ RegsPreserved temp s u ∧ u.mem = s.mem := by
  have ho : popRun.res.obligs s := by
    simp only [Result.obligs,popRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,hs,h10,h11]
    refine ⟨by decide,by decide,?_⟩
    have he := read.last.1
    rw [checkpoint_eq] at he
    exact he
  have hu := symRun_sound popRun pop_at s hp ho
  refine ⟨_,hu,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,popRun.res,E.eval,BinOp.eval,hs]
    change s.getMem 16769080 &&& _ = _
    rw [hr];rfl
  · simp only [Result.toState,SymState.toState_getReg,popRun.res,RegFile.get,E.eval,
      BinOp.eval,hs]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,popRun.res,RegFile.get,E.eval,hs]
    exact hf
  · simp only [Result.toState,SymState.toState_getReg,popRun.res,RegFile.get,E.eval,
      BinOp.eval,h10,h11,h15]
    have he := read.last.2.2
    rw [checkpoint_eq] at he
    exact he

def pathWrites (l : ℕ) (s u : MachineState) : Prop :=
  MemEqOutside [(16769072,16769088),(12711808+144*l,12711808+144*(l+1))] s u

theorem extract {s : MachineState} {idx h l : ℕ} {z : Trail}
    (hl : l < 3) (hh : 0 < h) (hb : h ≤ 9) (read : Readable s idx h z)
    (hp : s.pc = 0x1ac4) (hs : s.getReg .x2 = 16769088)
    (hf : s.getReg .x8 = 16769472) (hr : s.getReg .x1 = 0x21d0)
    (h10 : s.getReg .x10 = iw idx)
    (h11 : s.getReg .x11 = iw h) (h12 : s.getReg .x12 = buf l) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 28*h+22 ∧ u.pc = 0x21d0 ∧
      (u.getReg .x10).toNat = z.offset ∧ RegsPreserved clobber s u ∧
      pathWrites l s u ∧ ∀ j, j < h → nodeAt u (slot l j) (z.path j) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨v,hv,pv,sv,a,b,c,e,f,g,link,rv,mv⟩ := push_path hb hd hp hs hf hr h11 h12
  have h' := read.keep (u := v) (by
    intro p hh
    exact mv p (by have := hh.2;simp;omega))
  have hv10 := (rv _ (by decide)).trans h10
  have hv11 := (rv _ (by decide)).trans h11
  have root := hd ▸ read.root
  obtain ⟨w,k,hw,hk,pw,cw,rw',mw,done⟩ := walk hl hb d (by omega) h' pv hv10 a b c
    (e.trans root.symm) (by rw [root];exact f)
  have h'' := h'.keep mw.safe
  obtain ⟨u,hu,pu,su,fu,ou,ru,mu⟩ := pop_path h'' pw ((rw' _ (by decide)).trans sv)
    ((rw' _ (by decide)).trans hv10) ((rw' _ (by decide)).trans hv11) cw
    ((mw _ (by change (16769072:Word).toNat < _ ∨ _ ≤ 16769072;omega)).trans g)
    ((mw _ (by change (16769080:Word).toNat < _ ∨ _ ≤ 16769080;omega)).trans link)
  have reg : RegsPreserved temp s w := rv.trans rw'
    (by simp [temp,walkRegs,clobber]) (by simp [temp,walkRegs,clobber])
  refine ⟨_,_,(hv.trans hw).trans hu,by omega,pu,ou,?_,?_,?_⟩
  · intro a ha
    by_cases h2 : a = .x2
    · subst a;exact su.trans hs.symm
    by_cases h8 : a = .x8
    · subst a;exact fu.trans hf.symm
    exact (reg.trans ru (fun _ x => x) (fun _ x => x)) a (by simp [temp,h2,h8,ha])
  · intro p ph
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ph
    exact (congrFun mu p).trans ((mw p (by omega)).trans (mv p (by simp [ph.1])))
  · intro j hj
    rw [nodeAt,show u.getMem = w.getMem from mu]
    exact done j (by omega)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowExtract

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

namespace LowPath
open AVL
open AVL.Memory (addr treeAt)
open AVL.Unwind (childrenAt valueAt)
open AVL.TreeInit (address_math row_offset row_nat)
open AVL.TreeInit.PathRead (baseOf PairAt pair_at node_read read_links read_root narrow)
open KeyRoot.Search.Init (word Args)
open KeyRoot.Search.Queue.World (SubtreeAt)
open Init (iw record links unsigned src nodeAt Trail)
open Contest.Path (route openPair)
open S2769 (Tr VT)
variable {s u : MachineState} {l i h d : ℕ}

def dest (i h : ℕ) := 2^h + i / 2
def row (i h d : ℕ) := dest i h / 2^d

structure Geometry (l i h : ℕ) : Prop where
  layer : l < 3
  idx : i < 1024
  depth : h = 8 ∨ h = 9
  leaf : N l / 2 ≤ dest i h
  last : dest i h < N l
  start : row i h h = 1

theorem geometry (p : Pos) (hl : l < 3) :
    Geometry l (HT.index p l) (HT.pathLen p l - 1) := by
  have e := Contest.Path.leaf_lt p l
  refine ⟨hl,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [HT.index,HT.pathLen,HT.shallow]
    interval_cases l <;> simp only [row,dest,ht,N,deep] at * <;> split_ifs <;> norm_num <;> omega

theorem Geometry.inside (g : Geometry l i h) (hd : d < h) :
    row i h (d+1) < N l / 2 := by
  have a := g.last
  have u := g.layer
  have e := g.depth
  have b : d < 9 := by omega
  unfold row
  interval_cases l <;> interval_cases d <;> norm_num [N] at * <;> omega

theorem Geometry.navigate (g : Geometry l i h) (hd : d < h) :
    row i h d = 2 * row i h (d+1) + (if (i/2).testBit d then 1 else 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [row,dest,decide_eq_true_eq]
  rcases g.depth with w|w <;> rw [w] at hd ⊢ <;> interval_cases d <;> norm_num <;> split <;> omega

def conform (l : ℕ) : Tr → ℕ → Bool
  | .tip _, t => decide (N l / 2 ≤ t ∧ t < N l)
  | .join _ _ x y, t => decide (t < N l / 2) && conform l x (2*t) && conform l y (2*t+1)

set_option maxHeartbeats 3000000 in
theorem conform_root (hl : l < 3) : conform l (treeShape l) 1 = true := by
  interval_cases l <;> decide +kernel

theorem conform_at {tr full : Tr} {a base : Args} (h : SubtreeAt full base tr a)
    (e : conform l full base.t = true) : conform l tr a.t = true := by
  induction h with
  | here => exact e
  | left _ ih =>
    simp only [conform,Bool.and_eq_true] at e
    exact ih e.1.2
  | right _ ih =>
    simp only [conform,Bool.and_eq_true] at e
    exact ih e.2

end LowPath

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

namespace LowPath
open AVL
open AVL.Memory (addr treeAt)
open AVL.Unwind (childrenAt valueAt)
open AVL.TreeInit (address_math row_offset row_nat)
open AVL.TreeInit.PathRead (baseOf PairAt pair_at node_read read_links read_root narrow)
open KeyRoot.Search.Init (word Args)
open KeyRoot.Search.Queue.World (SubtreeAt)
open Init (iw record links unsigned src nodeAt Trail)
open Contest.Path (route openPair)
open S2769 (Tr VT)
variable {s u : MachineState} {l i h d : ℕ}
open LowExtract (goesLeft checkpoint Readable)
inductive Linked (s : MachineState) (layer : ℕ) : ℕ → ℕ → VT → Prop where
  | low {j g n : ℕ} {v : Node} (tip : N layer / 2 ≤ j) (limit : g < 160000)
      (val : SignerInsert.Value s g v) (offset : g = (s.getMem (baseOf j)).toNat + n) :
      Linked s layer j g (.low v n)
  | up {j g x y : ℕ} {v : Node} {l r : VT} (inner : j < N layer / 2) (limit : g < 160000)
      (val : SignerInsert.Value s g v) (child : s.getMem (addr (childrenAt g)) = Unwind.children x y)
      (left : Linked s layer (2*j) x l) (right : Linked s layer (2*j+1) y r) :
      Linked s layer j g (.up v l r)

theorem Linked.data {layer : ℕ} {s : MachineState} {j g : ℕ} {x : VT} (h : Linked s layer j g x) :
    g < 160000 ∧ SignerInsert.Value s g x.val := by
  cases h with
  | low _ hg v _ => exact ⟨hg,v⟩
  | up _ hg v _ _ _ => exact ⟨hg,v⟩


open AVL.SignerFill.Model (Record Current)
open AVL.TreeInit.PathRead (Unchanged keep_value)
variable {j g : ℕ} {v : VT} {layer : ℕ}

theorem current_shape (h : Current s j g v) (hlayer : layer < 3) (level : s.getMem 1891664 = addr layer) :
    match v with
    | .low .. => N layer / 2 ≤ j
    | .up .. => j < N layer / 2 := by
  obtain ⟨l,tr,a,site,eq,_,lev,_,_,_,_,kind⟩ := h.origin
  have hl := site.layer
  have e : l = layer := by
    rw [level,BitVec.toNat_eq,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at lev
    omega
  subst l
  have f := conform_at site.atTree (conform_root hlayer)
  rw [eq] at f
  cases tr <;> cases v <;> simp only [SignerFill.Model.Kind,conform,Bool.and_eq_true,
    decide_eq_true_eq] at f kind ⊢ <;> tauto
theorem of_record (hlayer : layer < 3) (level : s.getMem 1891664 = addr layer) (a : Unchanged s u)
    (h : Record s j g v) : Linked u layer j g v := by
  induction h with
  | @low j g n x data off =>
    have b := data.bounds
    refine .low (current_shape data hlayer level) b.2.2 (keep_value b.2.2 a data.value) ?_
    have ptr : (baseOf j).toNat = 2531704 + 112*j + 40 := by
      rw [baseOf,addr,treeAt,BitVec.toNat_ofNat];omega
    rw [a _ (by omega) (by omega)]
    exact off
  | @up j g l r v x y data ch _ _ il ir =>
    have b := data.bounds
    refine .up (current_shape data hlayer level) b.2.2 (keep_value b.2.2 a data.value) ?_ il ir
    have ptr : (addr (childrenAt g)).toNat = 3288464+24*g+16 := by
      rw [addr,childrenAt,BitVec.toNat_ofNat];omega
    exact (a _ (by omega) (by omega)).trans ch


end LowPath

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

namespace LowPath
open AVL
open AVL.Memory (addr treeAt)
open AVL.Unwind (childrenAt valueAt)
open AVL.TreeInit (address_math row_offset row_nat)
open AVL.TreeInit.PathRead (baseOf PairAt pair_at node_read read_links read_root narrow)
open KeyRoot.Search.Init (word Args)
open KeyRoot.Search.Queue.World (SubtreeAt)
open Init (iw record links unsigned src nodeAt Trail)
open Contest.Path (route openPair)
open S2769 (Tr VT)
variable {s u : MachineState} {l i h d : ℕ}
open LowExtract (goesLeft checkpoint Readable)
theorem choose (g : Geometry l i h) (hd : d < h) :
    goesLeft i (d+1) ↔ (i/2).testBit d = false := by
  have bound := g.idx
  have dh := g.depth
  have hd' : d < 9 := by omega
  rw [goesLeft,BitVec.toNat_eq,BitVec.toNat_and,show (1#64).toNat = 2^1-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_zero,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    iw,iw,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : d+1 < 2^64),Nat.mod_eq_of_lt (by omega : d+1 < 64),
    Nat.testBit_eq_decide_div_mod_eq,Nat.div_div_eq_div_mul,pow_succ',decide_eq_false_iff_not]
  omega


theorem Geometry.lt (g : Geometry l i h) : dest i h < 1024 := by
  have b := g.last
  have a := g.layer
  interval_cases l <;> simp only [N] at b <;> omega

theorem checkpoint_eq (hi : Geometry l i h) : checkpoint i h = baseOf (dest i h) := by
  have b := hi.lt
  have a := hi.depth
  have e := hi.idx
  have ix : (1#64 <<< ((iw h).toNat % 64)) + (iw i >>> 1) =
      word (dest i h) := by
    rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,word,iw,iw,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change ((1 * 2 ^ (((h) % 2^64) % 64) % 2^64 + i / 2) % 2^64) = _
    rw [Nat.mod_eq_of_lt (by omega : h < 2^64),Nat.mod_eq_of_lt (by omega : h < 64),
      Nat.one_mul,Nat.mod_eq_of_lt (show 2^h < 2^64 from Nat.pow_lt_pow_right (by decide) (by omega))]
    rfl
  unfold checkpoint
  dsimp only
  rw [ix,show 2531704#64 = (2531704:Word) from rfl,address_math (by omega),
    show 40#64 = word (8*5) from rfl,row_offset]
  rw [BitVec.toNat_eq,row_nat (by omega) (by decide),baseOf,addr,treeAt,BitVec.toNat_ofNat]
  omega

theorem read_last {s : MachineState} {i g n : ℕ} (hi : Geometry l i h) (hg : g < 160000)
    (off : g = (s.getMem (baseOf (row i h 0))).toNat + n) :
    accessValid (checkpoint i h) 8 = true ∧ src (checkpoint i h) ∧
    (unsigned (addr g) - s.getMem (checkpoint i h)).toNat = n := by
  have bd := hi.lt
  rw [checkpoint_eq hi,narrow hg]
  rw [row,pow_zero,Nat.div_one] at off
  refine ⟨?_,?_,?_⟩
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;>
      rw [baseOf,addr,treeAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2531704+112*dest i h+8*5 < 2^64)] <;> omega
  · rw [src,baseOf,addr,treeAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2531704+112*dest i h+8*5 < 2^64)];omega
  · rw [BitVec.toNat_sub,addr,BitVec.toNat_ofNat];omega


end LowPath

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

namespace LowPath
open AVL
open AVL.Memory (addr treeAt)
open AVL.Unwind (childrenAt valueAt)
open AVL.TreeInit (address_math row_offset row_nat)
open AVL.TreeInit.PathRead (baseOf PairAt pair_at node_read read_links read_root narrow)
open KeyRoot.Search.Init (word Args)
open KeyRoot.Search.Queue.World (SubtreeAt)
open Init (iw record links unsigned src nodeAt Trail)
open Contest.Path (route openPair)
open S2769 (Tr VT)
variable {s u : MachineState} {l i h d : ℕ}
open LowExtract (goesLeft checkpoint Readable)
def ReadStep (s : MachineState) (i d : ℕ) (next chosen other : Word) (v : Node) : Prop :=
  accessValid next 4 = true ∧ accessValid (next+4#64) 4 = true ∧
  src (alignToDword next) ∧ src (alignToDword (next+4#64)) ∧
  accessValid (record other) 8 = true ∧ accessValid (record other+8#64) 8 = true ∧
  src (record other) ∧ src (record other+8#64) ∧
  ((s.getWord32 next).signExtend 64, (s.getWord32 (next+4#64)).signExtend 64) =
    (if goesLeft i (d+1) then (chosen,other) else (other,chosen)) ∧ nodeAt s (record other) v

structure Segment (s : MachineState) (i h n : ℕ) (a : Word) (out : List Node × ℕ) (z : Trail) : Prop where
  root : z.atDepth n = a
  link : ∀ d, d < n → 0 < d → z.atDepth d = links (z.chosen d)
  step : ∀ d, d < n → ReadStep s i d (z.atDepth (d+1)) (z.chosen d) (z.other d) (z.path d)
  stop : accessValid (checkpoint i h) 8 = true ∧ src (checkpoint i h) ∧
    (unsigned (z.chosen 0) - s.getMem (checkpoint i h)).toNat = z.offset
  logical : out = ((List.range n).map z.path,z.offset)

def extend (z : Trail) (n : ℕ) (a b c : Word) (v : Node) : Trail :=
  ⟨fun d => if d = n+1 then a else z.atDepth d,
   fun d => if d = n then b else z.chosen d,
   fun d => if d = n then c else z.other d,
   fun d => if d = n then v else z.path d,z.offset⟩

variable {s : MachineState} {i n : ℕ} {a b c : Word} {v : Node}
  {z : Trail} {out : List Node × ℕ}

theorem Segment.extend (seg : Segment s i h n (links b) out z) (pos : 0 < n)
    (read : ReadStep s i n a b c v) :
    Segment s i h (n+1) a (out.1++[v],out.2) (LowPath.extend z n a b c v) := by
  refine ⟨by simp [LowPath.extend],?_,?_,?_,?_⟩
  · intro d hd dp
    by_cases e : d = n
    · subst d
      simpa [LowPath.extend] using seg.root
    · simpa only [LowPath.extend,if_neg e,if_neg hd.ne] using seg.link d (by omega) dp
  · intro d hd
    by_cases e : d = n
    · subst d
      simpa [LowPath.extend] using read
    · simpa only [LowPath.extend,if_neg e,if_neg (show d+1 ≠ n+1 by omega)] using seg.step d (by omega)
  · simpa only [LowPath.extend,if_neg pos.ne] using seg.stop
  · have eq : (List.range n).map (LowPath.extend z n a b c v).path = (List.range n).map z.path := by
      apply List.map_congr_left
      intro d hd
      exact if_neg (List.mem_range.mp hd).ne
    rw [seg.logical,List.range_succ,List.map_append,eq]
    simp [LowPath.extend]


end LowPath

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

namespace LowPath
open AVL
open AVL.Memory (addr treeAt)
open AVL.Unwind (childrenAt valueAt)
open AVL.TreeInit (address_math row_offset row_nat)
open AVL.TreeInit.PathRead (baseOf PairAt pair_at node_read read_links read_root narrow)
open KeyRoot.Search.Init (word Args)
open KeyRoot.Search.Queue.World (SubtreeAt)
open Init (iw record links unsigned src nodeAt Trail)
open Contest.Path (route openPair)
open S2769 (Tr VT)
variable {s u : MachineState} {l i h d : ℕ}
open LowExtract (goesLeft checkpoint Readable)
variable {s : MachineState} {i n g k : ℕ} {a : Word} {x y : VT}

theorem select {d : ℕ} (hi : Geometry l i h) (hd : d < h)
    (mem : PairAt s a g k) (lhs : Linked s l (2*row i h (d+1)) g x)
    (r : Linked s l (2*row i h (d+1)+1) k y) :
    ∃ j w v u, Linked s l (row i h d) j v ∧ ReadStep s i d a (addr j) w u ∧
      openPair (x,y) (route (d+1) (i/2)) =
        ((v.path (route d (i/2))).1 ++ [u],(v.path (route d (i/2))).2) := by
  have test := choose hi hd
  rw [Contest.Path.route_succ,openPair]
  by_cases bit : (i/2).testBit d = true
  · have no : ¬ goesLeft i (d+1) := by rw [test,bit];decide
    have val := node_read lhs.data.1 lhs.data.2
    refine ⟨k,addr g,y,x.val,by rw [hi.navigate hd,if_pos bit];exact r,
      ⟨mem.room,mem.high,mem.lo,mem.hi,val.room,val.high,val.lo,val.hi,?_,val.load⟩,?_⟩
    · rw [if_neg no];exact mem.load
    · simp [bit]
  · have yes := test.mpr (Bool.eq_false_iff.mpr bit)
    have val := node_read r.data.1 r.data.2
    refine ⟨g,addr k,x,y.val,by rw [hi.navigate hd,if_neg bit,Nat.add_zero];exact lhs,
      ⟨mem.room,mem.high,mem.lo,mem.hi,val.room,val.high,val.lo,val.hi,?_,val.load⟩,?_⟩
    · rw [if_pos yes];exact mem.load
    · simp [bit]

theorem trace_pair (hi : Geometry l i h) (n : ℕ) (hn : n < h)
    (mem : PairAt s a g k) (lhs : Linked s l (2*row i h (n+1)) g x)
    (r : Linked s l (2*row i h (n+1)+1) k y) :
    ∃ z, Segment s i h (n+1) a (openPair (x,y) (route (n+1) (i/2))) z := by
  induction n generalizing a g k x y with
  | zero =>
    obtain ⟨j,w,v,u,link,read,e⟩ := select hi hn mem lhs r
    rw [e]
    cases link with
    | low tip limit val off =>
      refine ⟨⟨fun _ => a,fun _ => addr j,fun _ => w,fun _ => u,_⟩,rfl,?_,?_,read_last hi limit off,?_⟩
      · intros;omega
      · intro d hd
        have : d = 0 := by omega
        subst d;exact read
      · rfl
    | up inner =>
      rw [row,pow_zero,Nat.div_one] at inner
      exact (not_lt_of_ge hi.leaf inner).elim
  | succ n ih =>
    obtain ⟨j,w,v,u,link,read,e⟩ := select hi hn mem lhs r
    rw [e]
    cases link with
    | low tip => exact (not_lt_of_ge tip (hi.inside (by omega : n < h))).elim
    | up _ limit _ child first second =>
      have here := read_links limit first.data.1 second.data.1 child
      obtain ⟨z,hz⟩ := ih (by omega) here first second
      refine ⟨LowPath.extend z (n+1) a (addr j) w u,?_⟩
      simpa only [Contest.Path.route_succ,VT.path,openPair] using hz.extend (Nat.succ_pos n) read


end LowPath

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

namespace LowPath
open AVL
open AVL.Memory (addr treeAt)
open AVL.Unwind (childrenAt valueAt)
open AVL.TreeInit (address_math row_offset row_nat)
open AVL.TreeInit.PathRead (baseOf PairAt pair_at node_read read_links read_root narrow)
open KeyRoot.Search.Init (word Args)
open KeyRoot.Search.Queue.World (SubtreeAt)
open Init (iw record links unsigned src nodeAt Trail)
open Contest.Path (route openPair)
open S2769 (Tr VT)
variable {s u : MachineState} {l i h d : ℕ}
open LowExtract (goesLeft checkpoint Readable)

variable {g k : ℕ} {x y : VT} {p : Pos} {pair : VT × VT} {cfg : AVL.SignerFill.Model.Lower.Config}

theorem readable_pair (hi : Geometry l i h) (mem : PairAt s 11529624 g k)
    (lhs : Linked s l 2 g x) (rhs : Linked s l 3 k y) :
    ∃ z : Trail, Readable s i h z ∧ openPair (x,y) (route h (i/2)) =
      ((List.range h).map z.path,z.offset) := by
  have first := hi.start
  have pos : 0 < h := by have := hi.depth;omega
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change h = n+1 at e
  have a : 2*row i h (n+1) = 2 := by rw [← e,first]
  have b : 2*row i h (n+1)+1 = 3 := by rw [a]
  obtain ⟨z,hz⟩ := trace_pair (x:=x) (y:=y) hi n (by omega) mem (by rw [a];exact lhs) (by rw [b];exact rhs)
  rw [← e] at hz
  exact ⟨z,⟨hz.root,hz.link,hz.step,hz.stop⟩,hz.logical⟩

theorem selected_path (p : Pos) (hl : l < 3) (level : s.getMem 1891664 = addr l)
    (ok : AVL.SignerFill.Model.Lower.Accepted cfg s pair) (frame : winFixed s u) :
    ∃ z : Trail, Readable u (HT.index p l) (HT.pathLen p l - 1) z ∧
      topPath p l pair = ((List.range (HT.pathLen p l - 1)).map z.path,z.offset) := by
  obtain ⟨a,b,_,_,best,lhs,rhs,_⟩ := ok
  have same : TreeInit.PathRead.Unchanged s u :=
    fun q lo hi => frame _ (by omega) (by unfold Offer.NotDigits;omega)
  have val : (u.getMem 11529624).toNat = a+b*2^32 := by
    rw [frame _ (by decide) (by unfold Offer.NotDigits;decide),best,Offer.packed_nat lhs.bound.2 rhs.bound.2]
  have low := lhs.bound.2
  have high := rhs.bound.2
  have root := read_root (s:=u) low high (by omega) (by omega)
  obtain ⟨z,read,out⟩ := readable_pair (geometry p hl) root
    (of_record hl level same lhs) (of_record hl level same rhs)
  have eq := Contest.Path.openPair_eq p pair (by omega : l < 4)
  have depth := (geometry p hl).depth
  rw [show HT.pathLen p l - 2 + 1 = HT.pathLen p l - 1 by omega] at eq
  exact ⟨z,read,eq.symm.trans out⟩

end LowPath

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

theorem layer_depth (p : Pos) (hl : l < 3) :
    Init.iw (ht l) + ~~~(Init.iw (HT.shallow p l)) = Init.iw (HT.pathLen p l-1) := by
  unfold HT.pathLen HT.shallow
  interval_cases l <;> split <;> rfl

theorem open_args (hl : l < 3) (pc : s.pc = 0x218c) (h : InLayer s l)
    (path : Digits.PathData s p) (tb : AVL.TreeInit.TablesOK s) :
    ∃ u, Steps signImage s 17 17 u ∧ u.mem = s.mem ∧ InLayer u l ∧ u.pc = 0x1ac4 ∧
      u.getReg .x1 = 0x21d0 ∧ u.getReg .x10 = Init.iw (HT.index p l) ∧
      u.getReg .x11 = Init.iw (HT.pathLen p l - 1) ∧ u.getReg .x12 = LowExtract.buf l := by
  have ob : winOpenRun.res.obligs s := by
    simp only [Result.obligs,winOpenRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.r21]
    interval_cases l <;> decide
  have idx : s.getMem (s.getReg .x21 + 12710168#64) = Init.iw (HT.index p l) := by
    rw [h.r21,← path.indices l (by omega),Init.iw,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    interval_cases l <;> rfl
  have dep : s.getMem (s.getReg .x21 + 12710136#64) = Init.iw (HT.shallow p l) := by
    rw [h.r21,← path.depths l (by omega),Init.iw,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    interval_cases l <;> rfl
  have tree : s.getMem (s.getReg .x21 + 16773528#64) = Init.iw (ht l) := by
    have e := tb.height (by omega : l < 4)
    rw [h.r21];interval_cases l <;> exact e
  refine ⟨_,symRun_sound winOpenRun winOpen_at _ pc ob,rfl,⟨⟨h.r2,h.r8,h.r9,h.r18,h.r21,h.r22,h.r23,h.r24,h.r25,h.r26,h.r27⟩,h.r19,h.r20⟩,rfl,rfl,idx,?_,h.r18⟩
  change s.getMem (s.getReg .x21 + 16773528#64) + (s.getMem (s.getReg .x21 + 12710136#64) ^^^ 18446744073709551615#64) = _
  rw [tree,dep,show 18446744073709551615#64 = BitVec.allOnes 64 from rfl,BitVec.xor_allOnes,layer_depth p hl]

theorem open_path {tr : Init.Trail} (hl : l < 3) (pc : s.pc = 0x218c) (h : InLayer s l)
    (path : Digits.PathData s p) (tb : AVL.TreeInit.TablesOK s)
    (read : LowExtract.Readable s (HT.index p l) (HT.pathLen p l - 1) tr) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 291 ∧ u.pc = 0x21d0 ∧
      (u.getReg .x10).toNat = tr.offset ∧ InLayer u l ∧ LowExtract.pathWrites l s u ∧
      ∀ j, j < HT.pathLen p l-1 → Init.nodeAt u (LowExtract.slot l j) (tr.path j) := by
  obtain ⟨v,a,b,c,e,f,g,i,dst⟩ := open_args hl pc h path tb
  have next := read.keep (u:=v) (fun q _ => congrFun b q)
  have depth := (LowPath.geometry p hl).depth
  obtain ⟨u,k,su,hk,back,o,regs,fr,out⟩ := LowExtract.extract hl (by omega) (by omega)
    next e c.r2 c.r8 f g i dst
  have same : Preserves v u := by
    intro r hr
    apply regs
    simp only [loopRegs,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨_,_,a.trans su,by omega,back,o,c.keep same,
    fun q hq => (fr q hq).trans (congrFun b _),out⟩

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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

def winOffset (l : ℕ) := BitVec.ofNat 64 (12712384+8*l)

theorem end_layer (hl : l < 3) (pc : s.pc = 0x21d0) (h : InLayer s l) :
    ∃ u, Steps signImage s 9 9 u ∧ u.getMem (winOffset l) = s.getReg .x10 ∧
      (∀ q, q ≠ winOffset l → u.getMem q = s.getMem q) ∧
      (l < 2 → AtHead u (l+1)) ∧ (l = 2 → u.pc = 0x2384) ∧
      u.getReg .x2 = sp ∧ u.getReg .x8 = 16769472 := by
  have ob : winEndRun.res.obligs s := by
    simp only [Result.obligs,winEndRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.r21,h.r25]
    interval_cases l <;> decide
  have eq : s.getReg .x25 + s.getReg .x21 = winOffset l := by
    rw [h.r25,h.r21];interval_cases l <;> rfl
  have mem : (winEndRun.res.toState s).mem = (s.setMem (winOffset l) (s.getReg .x10)).mem := by
    funext q
    change (winEndRun.res.toState s).getMem q = _
    simp only [Result.toState,SymState.toState_getMem,winEndRun.res,memEval,Addr.eval,E.eval,
      BinOp.eval,eq,BitVec.add_zero]
    split
    · subst q;exact (MachineState.getMem_setMem_eq ..).symm
    · rename_i e;exact (MachineState.getMem_setMem_ne e).symm
  have pos : (winEndRun.res.toState s).pc = if l = 2 then 0x2384 else 0x21f4 := by
    change (if (s.getReg .x21 + 8#64 == s.getReg .x26) then 0x2384#64 else 0x21f4#64) = _
    rw [h.r21,h.r26];interval_cases l <;> rfl
  refine ⟨_,symRun_sound winEndRun winEnd_at s pc ob,?_,?_,?_,fun e => pos.trans (if_pos e),h.r2,h.r8⟩
  · exact (congrFun mem _).trans MachineState.getMem_setMem_eq
  · exact fun q hq => (congrFun mem q).trans (MachineState.getMem_setMem_ne hq)
  · intro b
    refine ⟨⟨h.r2,h.r8,?_,?_,?_,?_,?_,?_,h.r25,h.r26,h.r27⟩,pos.trans (if_neg (by omega)),h.r19⟩
    · change BinOp.eval (.w .add) (s.getReg .x9) 1#64 = _
      rw [h.r9];interval_cases l <;> rfl
    · change s.getReg .x18 + 144#64 = _
      rw [h.r18];interval_cases l <;> rfl
    · change s.getReg .x21 + 8#64 = _
      rw [h.r21];interval_cases l <;> rfl
    · change s.getReg .x22 + 16#64 = _
      rw [h.r22];interval_cases l <;> rfl
    · change s.getReg .x23 + 16#64 = _
      rw [h.r23];interval_cases l <;> rfl
    · change s.getReg .x24 + 256#64 = _
      rw [h.r24];interval_cases l <;> rfl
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

namespace RowFacts
open S2795.Scheme (seqM)
open S2769 (nGrps grpLeaves)
open LowerMake (residueRow residueGroup residueCoefficients)

-- Indexed sequence and flattening lemmas as in Match.Machine.HtSignStep.
theorem inv_seqM {α : Type} {f : Nat → OracleComp HashSpec α} {P : Nat → α → Prop} (d : α) : ∀ n i, (∀ k, i ≤ k → k < i + n → PathInv (P k) (f k)) →
    PathInv (fun xs : List α => xs.length = n ∧ ∀ j < n, P (i + j) (xs.getD j d)) (seqM f n i)
  | 0, _, _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, i, h => by
    rw [seqM]
    refine (h i le_rfl (by omega)).bind fun a ha => (inv_seqM d n (i + 1) fun k h1 h2 => h k (by omega) (by omega)).bind fun xs hx => ?_
    refine ⟨by rw [List.length_cons, hx.1], fun j hj => ?_⟩
    rcases j with _ | j
    · exact ha
    · rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]; exact hx.2 j (by omega)

theorem flatten_getD {α : Type} (d : α) : ∀ (xss : List (List α)) (g j : Nat),
    (∀ i < g, (xss.getD i []).length = 12) → j < (xss.getD g []).length →
    xss.flatten.getD (12 * g + j) d = (xss.getD g []).getD j d
  | [], g, j, _, hj => by simp at hj
  | ys :: xss, 0, j, _, hj => by
    rw [List.getD_cons_zero] at hj
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ hj, List.getD_cons_zero]
  | ys :: xss, g + 1, j, h, hj => by
    have h12 := h 0 (by omega)
    rw [List.getD_cons_zero] at h12
    rw [List.getD_cons_succ] at hj
    rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), h12,
      show 12 * (g + 1) + j - 12 = 12 * g + j by omega, List.getD_cons_succ]
    exact flatten_getD d xss g j (fun i hi => by simpa only [List.getD_cons_succ] using h (i+1) (by omega)) hj

theorem sizes {α : Type} [Inhabited α] (f : ℕ → OracleComp HashSpec α) (n i : ℕ) :
    PathInv (fun xs => xs.length = n) (seqM f n i) := by
  refine (inv_seqM (f:=f) (P:=fun _ _ => True) default n i ?_).mono (fun _ a => a.1)
  exact fun k _ _ => (Out.all _).mono (fun _ _ => trivial)

theorem chain_len (hl : l < 3) (p : Pos) (co ds : List ℕ) :
    PathInv (fun x => x.chains.length = L l) (buildLeafM p l co ds) := by
  unfold buildLeafM
  refine (sizes _ _ _).bind fun ys hy => (sizes _ _ _).bind fun zs hz =>
    (Out.all _).bind fun _ _ => ?_
  change (ys++zs).length = L l
  rw [List.length_append,hy,hz]
  interval_cases l <;> rfl

def RowOK (p : Pos) (l : ℕ) (o : Contest.Saved) (k : ℕ) (y : Leaf) :=
  (k = sibIndex p l → y = o.leaf) ∧ (k = HT.leaf p l → y.chains.length = L l)

theorem row (hl : l < 3) (p : Pos) (o : Contest.Saved) (co ds : List ℕ) (g j : ℕ) :
    PathInv (RowOK p l o (12*g+j)) (residueRow p l g j co ds o) := by
  unfold residueRow
  dsimp only
  split
  · rename_i e
    exact ⟨fun _ => rfl,fun h => (LowerMake.sibling_ne_target p l (e.symm.trans h)).elim⟩
  · rename_i e
    exact (chain_len hl _ _ _).mono fun _ h => ⟨fun a => (e a).elim,fun _ => h⟩

theorem rows (hl : l < 3) (p : Pos) (o : Contest.Saved) (seed : Seed) (ds : List ℕ) :
    PathInv (fun xs => ∀ i < N l, RowOK p l o i (xs.getD i default)) (remainingM seed p l ds o) := by
  rw [LowerMake.remaining_shape,map_eq_bind_pure_comp]
  refine (inv_seqM (P:=fun g ys => ys.length = grpLeaves l g ∧
    ∀ j < grpLeaves l g, RowOK p l o (12*g+j) (ys.getD j default)) [] _ _ ?_).bind ?_
  · intro g _ _
    unfold residueGroup
    refine (Out.all _).bind fun co _ => ?_
    refine (inv_seqM (P:=fun j => RowOK p l o (12*g+j)) default _ _ ?_).mono ?_
    · exact fun j _ _ => row hl p o co ds g j
    · intro ys hy
      simpa only [Nat.zero_add] using hy
  · intro ys hy
    simp only [Nat.zero_add] at hy
    change ∀ i < N l, RowOK p l o i (ys.flatten.getD i default)
    intro i hi
    obtain ⟨hg,hj,idx⟩ := LowerArithmetic.indexed_leaf hl hi
    have here := hy.2 _ hg
    have eq := flatten_getD (α:=Leaf) default ys (i/12) (i%12)
      (fun k hk => by rw [(hy.2 k (by omega)).1,LowerMake.grp_min hl];omega)
      (by rw [here.1];exact hj)
    have hit := here.2 _ hj
    rw [idx] at hit eq
    rw [eq];exact hit

end RowFacts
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

def outsidePath (l : ℕ) (q : Word) :=
  (q.toNat < 16769024 ∨ 16769224 ≤ q.toNat) ∧
  (q.toNat < 12711808+144*l ∨ 12711808+144*(l+1) ≤ q.toNat) ∧ q ≠ winOffset l

structure ReadPath (v : MachineState) (l : ℕ) (y : OpenLayer) : Prop where
  salt : (v.getMem (winOffset l)).toNat = y.salt
  nodes : ∀ j < y.path.length, Init.nodeAt v (LowExtract.slot l j) (y.path.getD j 0)
  length : y.path.length ≤ 9

structure Advanced (s v : MachineState) (l : ℕ) (y : OpenLayer) (ds : List ℕ) : Prop where
  read : ReadPath v l y
  next : l < 2 → AtHead v (l+1)
  top : l = 2 → v.pc = 0x2384
  r2 : v.getReg .x2 = sp
  r8 : v.getReg .x8 = 16769472
  digits : LowerLeaf.Digits v (l+1) ds
  frame : ∀ q, outsidePath l q → Offer.NotDigits q → v.getMem q = s.getMem q

theorem offset_nat (hl : l < 3) : (winOffset l).toNat = 12712384+8*l := by
  interval_cases l <;> rfl

theorem no_offset {q : Word} (hl : l < 3)
    (hq : q.toNat < 12712384+8*l ∨ 12712384+8*l < q.toNat) : q ≠ winOffset l := by
  rintro rfl
  rw [offset_nat hl] at hq
  omega

theorem post_digits (hl : l < 3) (d : LowerLeaf.Digits s (l+1) ds)
    (mem : ∀ q, outsidePath l q → u.getMem q = s.getMem q) :
    LowerLeaf.Digits u (l+1) ds := by
  refine ⟨d.size,d.bound,?_,?_⟩
  · intro c hc
    have hn := (LowerLeaf.length_limit (by omega : l+1 < 4)).2
    have addr : (digitsAt c).toNat = 1887312+8*c := by
      rw [digitsAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [mem _ ⟨by omega,by omega,no_offset hl (by omega)⟩,d.data c hc]
  · rw [mem _ ?_,d.offset]
    have hp := LowerLeaf.cut_offset_addr (show l+1 < 4 by omega)
    exact ⟨by omega,by omega,no_offset hl (by omega)⟩

theorem win_stable (fr : winFixed s u) : Stable s u := by
  intro q hq
  unfold fixed at hq
  exact fr _ (by omega) (by unfold Offer.NotDigits;omega)

theorem advance (hl : l < 3) (level : s.getMem 1891664 = addr l)
    (ok : Lower.Accepted (query p l xs n) s pair) (h : WinPost s l u x)
    (data : Init.Data seed t s) (path : Digits.PathData s p) :
    ∃ v k, Steps signImage u k k v ∧ k ≤ 300 ∧ Advanced s v l (recovered p l xs pair)
      (wordDigits (l+1) (input x % NX (l+1))) := by
  obtain ⟨tr,read,out⟩ := LowPath.selected_path p hl level ok h.mem
  have st := win_stable h.mem
  obtain ⟨w,k,sw,hk,pw,off,reg,fr,nodes⟩ := open_path hl h.pc h.regs
    (st.path path) (st.data data).pre.high read
  obtain ⟨v,sv,salt,mv,next,top,r2,r8⟩ := end_layer hl pw reg
  have hold : ∀ q, outsidePath l q → v.getMem q = u.getMem q := by
    rintro q ⟨ha,hb,hc⟩
    rw [mv q hc]
    apply fr q
    intro rng hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl <;> dsimp only <;> omega
  refine ⟨_,_,sw.trans sv,by omega,?_,next,top,r2,r8,post_digits hl h.digits hold,
    fun q hq hd => (hold _ hq).trans (h.mem _ hq.1 hd)⟩
  have lim := (LowPath.geometry p hl).depth
  refine ⟨?_,?_,?_⟩
  · simp only [recovered,out,salt,off]
  case refine_3 => simp only [recovered,out,List.length_map,List.length_range];omega
  simp only [recovered,out,List.length_map,List.length_range]
  intro j hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hj),
    Option.getD_some,List.getElem_map,List.getElem_range]
  have base : (LowExtract.slot l j).toNat = 12711808+144*l+16*j := by
    rw [LowExtract.slot,Init.iw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have plus : (LowExtract.slot l j+8#64).toNat = 12711808+144*l+16*j+8 := by
    rw [BitVec.toNat_add,base,show (8#64).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [Init.nodeAt,mv _ (no_offset hl (by omega)),mv _ (no_offset hl (by omega))]
  exact nodes j hj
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

def corridor (l : ℕ) (q : Word) :=
  (362656 ≤ q.toNat ∧ q.toNat < 364528) ∨
  (1887488 ≤ q.toNat ∧ q.toNat < 1887488 + 24*layerOff l) ∨
  (12711792 ≤ q.toNat ∧ q.toNat < 12711808+144*l) ∨
  (12712384 ≤ q.toNat ∧ q.toNat < 12712384+8*l)

theorem corridor_bounds (hl : l < 3) :
    57 ≤ layerOff l ∧ layerOff l+L l = layerOff (l+1) ∧ layerOff (l+1) ≤ 120 := by
  interval_cases l <;> decide

theorem corridor_pred (hl : l < 3) (q : Word) (h : corridor l q) :
    outsidePath l q ∧ Offer.NotDigits q ∧ Lower.Payload q ∧ q ≠ 11529632 := by
  unfold corridor at h
  obtain ⟨_,_,_⟩ := corridor_bounds hl
  refine ⟨⟨by omega,by omega,no_offset hl (by omega)⟩,by unfold Offer.NotDigits;omega,
    by unfold Lower.Payload Offer.NotDigits;omega,?_⟩
  rintro rfl;rw [show (11529632:Word).toNat = 11529632 from rfl] at h;omega

structure Keeps (l : ℕ) (s u : MachineState) : Prop where
  stable : Stable s u
  stack : slots s u
  localMem : ∀ q, corridor l q → u.getMem q = s.getMem q

theorem Advanced.keeps (hl : l < 3) (h : Advanced s u l y ds) : Keeps l s u := by
  constructor
  · intro q hq
    unfold fixed at hq
    exact h.frame _ ⟨by omega,by omega,no_offset hl (by omega)⟩ (by unfold Offer.NotDigits;omega)
  · intro q hq hh
    exact h.frame _ ⟨by omega,by omega,no_offset hl (by omega)⟩ (by unfold Offer.NotDigits;omega)
  · intro q hq
    obtain ⟨a,b,_⟩ := corridor_pred hl q hq
    exact h.frame _ a b

theorem Made.keeps (hl : l < 3) (h : Made s u p l n xs out) : Keeps l s u := by
  refine ⟨h.stable,h.stack,?_⟩
  obtain ⟨v,mk,sr⟩ := h.evidence
  intro q hq
  obtain ⟨_,_,a,b⟩ := corridor_pred hl q hq
  rw [sr.hold _ a b]
  unfold corridor at hq
  obtain ⟨_,_,_⟩ := corridor_bounds hl
  have val : sp.toNat = 16769088 := rfl
  have size : N l ≤ 992 := by interval_cases l <;> decide
  exact mk.frame _ (by omega) (by omega) (by omega) (by omega)

theorem Keeps.trans (h : Keeps l s u) (g : Keeps l u v) : Keeps l s v :=
  ⟨h.stable.trans g.stable,h.stack.trans g.stack,fun q hq => (g.localMem q hq).trans (h.localMem q hq)⟩

theorem Keeps.cache (h : Keeps l s u) (hk : k < 3) (a : Loaded s p k o) : Loaded u p k o := by
  apply a.keep hk
  intro q hq
  unfold hasSaved frameLow at hq
  exact h.localMem q (Or.inl (by omega))

theorem Keeps.sibling (h : Keeps l s u) (hk : k < 4) (a : SiblingAt s k n) : SiblingAt u k n := by
  have a0 : corridor l (siblingSlot k) := Or.inl (by interval_cases k <;> decide)
  have a1 : corridor l (siblingSlot k+8#64) := Or.inl (by interval_cases k <;> decide)
  rw [SiblingAt,h.localMem _ a0,h.localMem _ a1];exact a

theorem Keeps.of_eq (l : ℕ) (h : u.mem = s.mem) : Keeps l s u :=
  ⟨fun q _ => congrFun h q,fun q _ _ => congrFun h q,fun q _ => congrFun h q⟩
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

structure LayerFields (s : MachineState) (l : ℕ) (y : OpenLayer) : Prop extends ReadPath s l y where
  sibling : SiblingAt s l y.sibling
  size : y.cuts.length = L l
  cuts : ∀ j < L l, NodeAt s (cutAt l j) (y.cuts.getD j 0)

theorem hold_cut (hl : l < 3) (hj : j < L l) (a : NodeAt s (cutAt l j) n)
    (eq : ∀ q : Word, 1887488+24*layerOff l ≤ q.toNat →
      q.toNat < 1887488+24*(layerOff l+L l) → u.getMem q = s.getMem q) :
    NodeAt u (cutAt l j) n := by
  obtain ⟨low,mid,high⟩ := LowerLeaf.cut_layout hl hj
  rw [NodeAt,eq _ (by omega) (by omega),eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
  exact a

theorem win_fields (hl : l < 3) (cache : Loaded s p l o)
    (mk : LowerMake.Returned s u p l sp xs) (sr : Searched u v p l n xs (some pair))
    (facts : ∀ i < N l, RowFacts.RowOK p l o i (xs.getD i default))
    (h : Advanced (checked v) w l (recovered p l xs pair) ds) :
    LayerFields w l (recovered p l xs pair) := by
  have made : Made s v p l n xs (some pair) := by
    obtain ⟨a,b⟩ := make_stable hl mk
    exact ⟨⟨_,mk,sr⟩,a.trans sr.stable,b.trans sr.frame⟩
  have keep := ((made.keeps hl).trans (Keeps.of_eq l (check_some sr).2.2.1)).trans (h.keeps hl)
  have size := (facts _ (show HT.leaf p l < N l from
    Nat.mod_lt _ (by interval_cases l <;> decide))).2 rfl
  refine ⟨h.read,?_,?_,?_⟩
  · simp only [recovered,(facts _ (LowerSave.sibling_index_bound (p:=p) hl).1).1 rfl]
    exact (keep.cache hl cache).sibling
  · simp only [recovered,List.length_map,size]
  · intro j hj
    have bound : j < (xs.getD (HT.leaf p l) default).chains.length := by omega
    have eq : (recovered p l xs pair).cuts.getD j 0 =
        ((xs.getD (HT.leaf p l) default).chains.getD j default).cut := by
      generalize hz : (xs.getD (HT.leaf p l) default).chains = zs at bound ⊢
      simp only [recovered,hz]
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using bound),
        Option.getD_some,List.getElem_map,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem bound,Option.getD_some]
    rw [eq]
    apply hold_cut hl hj (mk.cuts j hj)
    intro q lo hi
    obtain ⟨_,_,_⟩ := corridor_bounds hl
    have nd : Offer.NotDigits q := Or.inr (by omega)
    have tag : q ≠ 11529632 := by
      rintro rfl;rw [show (11529632:Word).toNat = 11529632 from rfl] at hi;omega
    exact (h.frame _ ⟨by omega,by omega,no_offset hl (by omega)⟩ nd).trans
      (sr.hold _ (.inl ⟨by omega,nd⟩) tag)

def earlier (l : ℕ) (q : Word) :=
  corridor l q ∧ 364464 ≤ q.toNat ∧ (q.toNat < 364464+16*l ∨ 364528 ≤ q.toNat)

theorem saved_earlier (hl : l < 3) (h : savedFrame l s u) :
    ∀ q, earlier l q → u.getMem q = s.getMem q := by
  rintro q ⟨b,e⟩
  unfold corridor at b
  obtain ⟨_,_,_⟩ := corridor_bounds hl
  apply h
  unfold noOverwrite frameLow
  omega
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

structure Succeeded (s v : MachineState) (l : ℕ) (y : OpenLayer) (ds : List ℕ) : Prop where
  fields : LayerFields v l y
  next : l < 2 → AtHead v (l+1)
  top : l = 2 → v.pc = 0x2384
  r2 : v.getReg .x2 = sp
  r8 : v.getReg .x8 = 16769472
  digits : LowerLeaf.Digits v (l+1) ds
  keep : Keeps l s v

def layerPost (s : MachineState) (p : Pos) (l : ℕ) (n : Node) (v : MachineState) :
    Option (OpenLayer × List ℕ) → Prop
  | none => ∃ xs, Made s v p l n xs none
  | some (y,ds) => Succeeded s v l y ds ∧ y.path.length = HT.pathLen p l-1

theorem winner_done (hl : l < 3) (cache : Loaded s p l o)
    (data : Init.Data seed t s) (path : Digits.PathData s p)
    (facts : ∀ i < N l, RowFacts.RowOK p l o i (xs.getD i default))
    (made : Made s u p l n xs (some pair)) :
    Within signImage u (reread p l xs pair) 3307 (layerPost s p l n) := by
  obtain ⟨v,mk,sr⟩ := made.evidence
  obtain ⟨step,pc,hm,reg,ok⟩ := check_some sr
  have keep := (made.keeps hl).trans (Keeps.of_eq l hm)
  have du := keep.stable.data data
  have pu := keep.stable.path path
  have level : (checked u).getMem 1891664 = addr l := sr.level
  unfold reread
  refine Within.prefix_steps step (Within.bind (run_winner hl pc reg pu ok du) ?_ (e:=300))
    (e:=1) le_rfl le_rfl
  intro w x win
  obtain ⟨z,k,sk,hk,a⟩ := advance hl level ok win du pu
  have fields := win_fields hl cache mk sr facts a
  have done : Succeeded s z l (recovered p l xs pair) (wordDigits (l+1) (input x % NX (l+1))) :=
    ⟨fields,a.next,a.top,a.r2,a.r8,a.digits,keep.trans (a.keeps hl)⟩
  have len : (recovered p l xs pair).path.length = HT.pathLen p l-1 := by
    obtain ⟨_,_,out⟩ := LowPath.selected_path p hl level ok win.mem
    simp only [recovered,out,List.length_map,List.length_range]
  exact Within.prefix_steps sk (Within.ret (P:=layerPost s p l n)
    (some (recovered p l xs pair,wordDigits (l+1) (input x % NX (l+1)))) ⟨done,len⟩) (e:=300) hk hk

theorem layer_lookup (p : Pos) (l : ℕ) (n : Node) : LookupSpec p l n (layerReserve l) := by
  intro xs _ u src _
  exact AVL.TreeInit.Batch.layer_ready src

theorem make_rows (hl : l < 3) (inp : LowerMake.Input s seed p l sp ds o) :
    Within signImage s (remainingM seed p l ds o) (LowerMake.makeCost p l)
      (fun u xs => LowerMake.Returned s u p l sp xs ∧ ∀ i < N l, RowFacts.RowOK p l o i (xs.getD i default)) := by
  refine SimRun0.conseq (LowerMake.make_leaves inp) le_rfl ?_
  rintro v ys c ⟨⟨h,b⟩,a⟩ _
  exact ⟨⟨⟨h,a _ (RowFacts.rows hl p o seed ds)⟩,b⟩,a⟩

def rowCost (l : ℕ) :=
  3+(([147747800,223262240,131515352] : List ℕ).getD l 0+(49+layerCharge l+3307))

theorem layer_done (hl : l < 3) (h : RowEntry s u seed t p l o ds n)
    (cache : Loaded u p l o) :
    Within signImage u (traceTree seed p l o ds n)
      (LowerMake.makeCost p l+(49+(layerReserve l+estimated l)+3307)) (layerPost u p l n) := by
  rw [tree_eq]
  refine Within.bind (make_rows hl h.input) ?_
  rintro v xs ⟨mk,rows⟩
  refine Within.bind (run_made hl h.regs h.link mk h.data h.path h.sib (layer_lookup p l n)) ?_
  intro w y z
  cases y with
  | none =>
    exact (Within.ret (P:=layerPost u p l n) none ⟨xs,z⟩).weaken (Nat.zero_le _) (fun _ _ ok => ok)
  | some pair => exact winner_done hl cache h.data h.path rows z

theorem row_cost (p : Pos) (hl : l < 3) :
    3+(LowerMake.makeCost p l+(49+(layerReserve l+estimated l)+3307)) = rowCost l := by
  have eq : layerReserve l+estimated l = layerCharge l :=
    (exact_search_cost p l [] 0 (layerReserve l)).symm
  rw [rowCost,eq,LowerMake.remaining_calls p hl]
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

def arm (l : ℕ) (q : Word) :=
  (364464 ≤ q.toNat ∧ q.toNat < 364480+16*l) ∨
  (1887488 ≤ q.toNat ∧ q.toNat < 1887488+24*(layerOff l+L l)) ∨
  (12711808 ≤ q.toNat ∧ q.toNat < 12711808+144*(l+1)) ∨ q = winOffset l

theorem LayerFields.keep (hl : l < 3) (a : LayerFields s l y)
    (eq : ∀ q : Word, arm l q → u.getMem q = s.getMem q) : LayerFields u l y := by
  refine ⟨⟨by rw [eq _ (.inr (.inr (.inr rfl))),a.salt],?_,a.length⟩,?_,a.size,?_⟩
  · intro i hi
    have := a.length
    have b : (LowExtract.slot l i).toNat = 12711808+144*l+16*i := by
      rw [LowExtract.slot,Init.iw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have c : (LowExtract.slot l i+8#64).toNat = 12711808+144*l+16*i+8 := by
      rw [BitVec.toNat_add,b,show (8#64).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
    rw [Init.nodeAt,eq _ (.inr (.inr (.inl (by omega)))),eq _ (.inr (.inr (.inl (by omega))))]
    exact a.nodes i hi
  · have lo : arm l (siblingSlot l) := Or.inl (by interval_cases l <;> decide)
    have hi : arm l (siblingSlot l+8#64) := Or.inl (by interval_cases l <;> decide)
    rw [SiblingAt,eq _ lo,eq _ hi];exact a.sibling
  · exact fun j hj => hold_cut hl hj (a.cuts j hj) (fun q a b => eq q (.inr (.inl (by omega))))

theorem arm_earlier (hl : l < 3) (hk : k < l) {q : Word} (a : arm k q) : earlier l q := by
  have off : layerOff k+L k ≤ layerOff l := by
    interval_cases l <;> interval_cases k <;> decide
  unfold arm at a
  unfold earlier corridor
  rcases a with a|a|a|rfl
  · omega
  · omega
  · omega
  · rw [offset_nat (by omega : k < 3)];omega

structure Archive (s u : MachineState) (f : Signed) (j : ℕ) : Prop where
  fields : RingFields u f
  count : u.getMem 12711792 = BitVec.ofNat 64 j
  stable : Stable s u
  pushed : Pushed s u

structure Follow (u v : MachineState) (l : ℕ) : Prop where
  stable : Stable u v
  stack : slots u v
  prior : ∀ q, earlier l q → v.getMem q = u.getMem q

theorem Follow.archive (hl : l < 3) (h : Follow u v l) (a : Archive s u f j) :
    Archive s v f j := by
  have off := (corridor_bounds hl).1
  refine ⟨a.fields.keep ?_,?_,a.stable.trans h.stable,a.pushed.keep h.stack⟩
  · intro q lo hi
    exact h.prior _ ⟨.inr (.inl (by omega)),by omega⟩
  · rw [h.prior _ ?_,a.count]
    unfold earlier corridor
    rw [show (12711792:Word).toNat = 12711792 from rfl]
    omega

theorem Follow.layer (hl : l < 3) (h : Follow u v l) (hk : k < l) (pr : LayerFields u k y) :
    LayerFields v k y := pr.keep (by omega) fun q a => h.prior q (arm_earlier hl hk a)

theorem Follow.extend (h : Follow s u l) (fr : Keeps l u v) : Follow s v l :=
  ⟨h.stable.trans fr.stable,h.stack.trans fr.stack,
    fun q a => (fr.localMem q a.1).trans (h.prior q a)⟩

theorem Ahead.follow (hl : l < 3) (a : Ahead s u l n) : Follow s u l :=
  ⟨(a.frame.meta hl).1,(a.frame.meta hl).2,saved_earlier hl a.frame⟩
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

def completed (s : MachineState) (p : Pos) (l : ℕ) (n : Node) (u : MachineState) :
    Option (OpenLayer × List ℕ) → Prop
  | none => ∃ v xs, v.mem = s.mem ∧ Made v u p l n xs none
  | some (y,ds) => Succeeded s u l y ds ∧ y.path.length = HT.pathLen p l-1

theorem run_row (hl : l < 3) (h : Ahead s u l n) (cache : Loaded s p l o)
    (data : Init.Data seed t s) (path : Digits.PathData s p) (digits : LowerLeaf.Digits s l ds) :
    Within signImage u (traceTree seed p l o ds n) (rowCost l) (completed u p l n) := by
  obtain ⟨v,steps,mem,entry⟩ := start_rows hl h cache data path digits
  rw [← row_cost p hl]
  refine Within.prefix_steps steps ((layer_done hl entry (entry.frame.cache hl cache)).weaken le_rfl ?_)
    (e:=3) le_rfl le_rfl
  intro w y z
  rcases y with _|⟨y,ys⟩
  · obtain ⟨xs,made⟩ := z
    exact ⟨v,xs,mem,made⟩
  · change Succeeded v w l y ys ∧ y.path.length = HT.pathLen p l-1 at z
    obtain ⟨z,len⟩ := z
    refine ⟨?_,len⟩
    exact ⟨z.fields,z.next,z.top,z.r2,z.r8,z.digits,(Keeps.of_eq _ mem).trans z.keep⟩

theorem row_miss (entry : AttemptEntry (Init.region seed t) t m r i left a b d s)
    (hl : l < 3) (archive : Archive s u f j) (h : Ahead u v l n)
    (out : completed v d.1 l n w none) :
    Within signImage w (pure (Sum.inl (l+1) : ℕ ⊕ Sig)) 17
      (AttemptResult (Init.region seed t) t m r i left a b d) := by
  obtain ⟨z,xs,mem,made⟩ := out
  have fr := ((h.follow hl).extend (Keeps.of_eq _ mem)).archive hl archive
  exact made_fail entry hl fr.stable fr.pushed made

theorem top_ready (h : AtHead s 2) (data : Init.Data seed t s) (path : Digits.PathData s p) :
    Within signImage s (siblingM seed t p 3) 37
      (fun u n => Ahead s u 2 n ∧ n = (Init.child t (sibIndex p 3)).node) := by
  refine SimRun0.conseq (top_ahead h data path) le_rfl ?_
  rintro v y c ⟨⟨h,b⟩,a⟩ _
  have eq : y = (Init.child t (sibIndex p 3)).node := by
    rw [top_program] at a
    exact a (fun x => x = (Init.child t (sibIndex p 3)).node) (by exact rfl)
  exact ⟨⟨⟨h,eq⟩,b⟩,a⟩

theorem top_sibling (h : SiblingAt s 3 n) : Init.nodeAt s OpenTop.siblingSlot n := by
  have eq := h.1
  change registers (s.getMem OpenTop.siblingSlot) (s.getMem (OpenTop.siblingSlot+8#64)) 0 = n at eq
  rw [Init.nodeAt,← eq,registers,BitVec.toNat_ofNat,show (0:Word).toNat = 0 from rfl,
    Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]

theorem open_last (pc : s.pc = 0x2384) (rsp : s.getReg .x2 = sp)
    (data : Init.Data seed t s) (path : Digits.PathData s p)
    (sib : SiblingAt s 3 (Init.child t (sibIndex p 3)).node) (digits : LowerLeaf.Digits s 3 ds) :
    Within signImage s (openTopM t p ds) 37277
      (fun u y => u.pc = 0x238c ∧ OpenTop.Returned (OpenTop.attemptOpenState s) u sp y) := by
  have fr := (Keeps.of_eq 2 (OpenTop.attempt_enter pc).2.2.2).stable
  have du := fr.data data
  have pu := fr.path path
  apply OpenTop.attempt_open (seed:=seed) pc
  refine ⟨(OpenTop.attempt_enter pc).2.1,rsp,⟨room.toRoom,by decide⟩,du.pre,du.paths,
    top_sibling sib,chain_meta du.pre.high pu (by decide),?_,⟨digits.size,digits.bound,digits.data,digits.offset⟩⟩
  change s.getMem (Digits.leafAddr 3) = _
  rw [← path.leaves 3 (by decide),BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem last_shape (data : Init.Data seed t s) (p : Pos) (ds : List ℕ) :
    PathInv (fun y => y.path.length = HT.pathLen p 3 - 1 ∧ y.cuts.length = 22)
      (openTopM t p ds) := by
  obtain ⟨tr,h,_⟩ := data.paths _ (OpenTop.leaf_lt p)
  rw [OpenTop.open_program,map_eq_bind_pure_comp]
  refine (RowFacts.sizes _ _ _).bind ?_
  intro cs hc
  change (topPath p 3 t.pair).1.length = HT.pathLen p 3 - 1 ∧ cs.length = 22
  refine ⟨?_,hc⟩
  rw [h p rfl]
  simp only [List.length_map,List.length_range,Init.height,HT.pathLen,HT.shallow]
  change (if HT.leaf p 3 < 312 then 8 else 7) =
    9 - (if 312 ≤ HT.leaf p 3 then 1 else 0) - 1
  split_ifs <;> omega

theorem open_shaped (pc : s.pc = 0x2384) (rsp : s.getReg .x2 = sp)
    (data : Init.Data seed t s) (path : Digits.PathData s p)
    (sib : SiblingAt s 3 (Init.child t (sibIndex p 3)).node) (digits : LowerLeaf.Digits s 3 ds) :
    Within signImage s (openTopM t p ds) 37277
      (fun u y => u.pc = 0x238c ∧ OpenTop.Returned (OpenTop.attemptOpenState s) u sp y ∧
        y.path.length = HT.pathLen p 3 - 1 ∧ y.cuts.length = 22) := by
  refine SimRun0.conseq (open_last pc rsp data path sib digits) le_rfl ?_
  rintro u y c ⟨⟨⟨pc,h⟩,b⟩,a⟩ _
  exact ⟨⟨⟨pc,h,a _ (last_shape data p ds)⟩,b⟩,a⟩

theorem row_budget : rowCost 0 = 1007866288 ∧ rowCost 1 = 1228338960 ∧ rowCost 2 = 1140007848 := by
  unfold rowCost
  rw [AVL.TreeInit.Batch.lower_charges.1,AVL.TreeInit.Batch.lower_charges.2.1,AVL.TreeInit.Batch.lower_charges.2.2]
  decide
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

def packedResult (r : Salt) (i : Trial) (j : ℕ) (p : Pos) (f : Signed)
    (a b c y : OpenLayer) : ParsedSig :=
  let n := trialNonce r i
  let hd : Header := (n.1,n.2,low (2^24) j)
  (hd,packFts f,packHT p a b c y)

structure Opened (s u : MachineState) (p : Pos) (f : Signed) (j : ℕ) (a b c : OpenLayer) : Prop where
  archive : Archive s u f j
  bound : j < CR 0
  first : LayerFields u 0 a
  second : LayerFields u 1 b
  third : LayerFields u 2 c
  lenA : a.path.length = HT.pathLen p 0-1
  lenB : b.path.length = HT.pathLen p 1-1
  lenC : c.path.length = HT.pathLen p 2-1
  pc : u.pc = 0x2384
  stack : u.getReg .x2 = sp
  base : u.getReg .x8 = 16769472

/-- The remaining native packing call and the successful attempt epilogue. -/
def PackGoal (codec : Serializer) (seed : Seed) (t : Top) (m : Answer) :=
  ∀ {s u v : MachineState} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs} {d : Digest}
    {f : Signed} {j : ℕ} {x y z top : OpenLayer},
    AttemptEntry (Init.region seed t) t m r i left a b d s →
    Opened s u d.1 f j x y z → v.pc = 0x238c →
    OpenTop.Returned (OpenTop.attemptOpenState u) v sp top →
    top.path.length = HT.pathLen d.1 3 - 1 → top.cuts.length = 22 →
    Within signImage v (pure (Sum.inr (codec.write (trialNonce r i) j d.1 f x y z top) : ℕ ⊕ Sig))
      54833465 (AttemptResult (Init.region seed t) t m r i left a b d)

theorem budgeted_row (hl : l < 3) (h : Ahead s u l n) (cache : Loaded s p l o)
    (data : Init.Data seed t s) (path : Digits.PathData s p) (digits : LowerLeaf.Digits s l ds)
    {fee : ℕ} (cost : rowCost l = fee) :
    Within signImage u (traceTree seed p l o ds n) fee (completed u p l n) :=
  cost ▸ run_row hl h cache data path digits

theorem start_lower (entry : AttemptEntry (Init.region seed t) t m r i left a b d s)
    (h : FirstHit s w d.1 o f j ds) :
    Within signImage w (saveM seed d.1 1) 524421
      (fun u z => ∃ v, Archive s v f j ∧ Loaded v d.1 0 o ∧ LowerLeaf.Digits v 0 ds ∧
        Ahead v u 0 z.leaf.node ∧ Loaded u d.1 1 z) := by
  obtain ⟨v,sv,mem,head⟩ := driver_start h
  have hold := Keeps.of_eq 0 mem
  have fr := h.stable.trans hold.stable
  have c := state entry
  have data : Init.Data seed t s := c.core.mem
  refine Within.prefix_steps sv ((save_ahead head (by decide) (fr.data data) (fr.path c.path)).weaken
    le_rfl ?_) (e:=16) le_rfl le_rfl
  intro u z a
  exact ⟨v,⟨h.fields.keep (fun q _ _ => congrFun mem q),(congrFun mem _).trans h.count,
    fr,h.saved.keep hold.stack⟩,hold.cache (by decide) (h.load entry),
    (saved_same mem).digits (by decide) h.digits,a⟩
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

set_option maxHeartbeats 3600000 in
theorem lower_of_pack (codec : Serializer) (pack : PackGoal codec seed t m) : ChargedLower codec seed t m := by
  intro s w r i left a b d o f j ds _ entry hit
  have initial := state entry
  have data : Init.Data seed t s := initial.core.mem
  unfold lowerM
  refine Priced.prepend (start_lower entry hit) (e:=3431608280) ?_
  rintro u0 o1 ⟨v0,ar0,cache0,dig0,h0,cache1⟩
  refine Priced.prepend (budgeted_row (by decide) h0 cache0 (ar0.stable.data data)
    (ar0.stable.path initial.path) dig0 row_budget.1) (e:=2423741992) ?_
  intro v1 out0 ret0
  rcases out0 with _|⟨x,d1⟩
  · exact Priced.finish (cap:=2423741992) (used:=1296258008) (price:=price) (Sum.inl 1) (row_miss entry (by decide) ar0 h0 ret0)
      (by decide) (by decide)
  change Succeeded u0 v1 0 x d1 ∧ _ at ret0
  obtain ⟨z0,len0⟩ := ret0
  have ar1 := ((h0.follow (by decide)).extend z0.keep).archive (by decide) ar0
  have da1 := ar1.stable.data data
  have p1 := ar1.stable.path initial.path
  refine Priced.prepend (save_ahead (z0.next (by decide)) (by decide) da1 p1)
    (e:=2423217587) ?_
  rintro u1 o2 ⟨h1,cache2⟩
  refine Priced.prepend (budgeted_row (by decide) h1 (z0.keep.cache (by decide) cache1) da1 p1
    z0.digits row_budget.2.1) (e:=1194878627) ?_
  intro v2 out1 ret1
  rcases out1 with _|⟨y,d2⟩
  · exact Priced.finish (cap:=1194878627) (used:=2525121373) (price:=price) (Sum.inl 2) (row_miss entry (by decide) ar1 h1 ret1)
      (by decide) (by decide)
  change Succeeded u1 v2 1 y d2 ∧ _ at ret1
  obtain ⟨z1,len1⟩ := ret1
  have carry1 := (h1.follow (by decide)).extend z1.keep
  have ar2 := carry1.archive (by decide) ar1
  have da2 := ar2.stable.data data
  have p2 := ar2.stable.path initial.path
  refine Priced.prepend (top_ready (z1.next (by decide)) da2 p2) (e:=1194878590) ?_
  rintro u2 n ⟨h2,rfl⟩
  refine Priced.prepend (budgeted_row (by decide) h2 (z1.keep.cache (by decide) cache2) da2 p2
    z1.digits row_budget.2.2) (e:=54870742) ?_
  intro v3 out2 ret2
  rcases out2 with _|⟨z,d3⟩
  · exact Priced.finish (cap:=54870742) (used:=3665129258) (price:=price) (Sum.inl 3) (row_miss entry (by decide) ar2 h2 ret2)
      (by decide) (by decide)
  change Succeeded u2 v3 2 z d3 ∧ _ at ret2
  obtain ⟨z2,len2⟩ := ret2
  have carry2 := (h2.follow (by decide)).extend z2.keep
  have ar3 := carry2.archive (by decide) ar2
  have saved0 := carry1.layer (by decide) (by decide) z0.fields
  have result : Opened s v3 d.1 f j x y z :=
    ⟨ar3,hit.bound,carry2.layer (by decide) (by decide) saved0,
      carry2.layer (by decide) (by decide) z1.fields,z2.fields,len0,len1,len2,
      z2.top rfl,z2.r2,z2.r8⟩
  refine Priced.prepend (open_shaped result.pc result.stack (ar3.stable.data data)
    (ar3.stable.path initial.path) (z2.keep.sibling (by decide) h2.sib) z2.digits)
    (e:=54833465) ?_
  rintro v4 top ⟨pc,opened,len,size⟩
  exact Priced.finish (cap:=54833465) (used:=3665166535) (price:=price) (Sum.inr (codec.write (trialNonce r i) j d.1 f x y z top))
    (pack entry result pc opened len size) le_rfl le_rfl

theorem body_of_pack (codec : Serializer) {sk : SecretKey} {msg : Message}
    (packer : ∀ t, PackGoal codec (ShrincsGolfCandidate.S2795.skSeedOf sk) t msg) :
    Body .sign (sk,msg) := body_of_lower codec fun t => lower_of_pack codec (packer t)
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

open AVL.Memory (addr)
open AVL.Unwind (valueAt)
variable {pair : VT × VT} {id₁ id₂ : ℕ}

variable {y : OpenLayer} {ys : List ℕ} {o' : Contest.Saved}
open AVL.TreeInit.Batch (layerCharge layerReserve)

def packCallCode : List (BitVec 32) := [0x00004097#32,0xf58080e7#32]
def packReturnCode : List (BitVec 32) := [0x00400493#32]

shrincs_block packCallRun := symRun {noAlias := true} packCallCode 0x238c#64 2
shrincs_block packReturnRun := symRun {noAlias := true} packReturnCode 0x2394#64 1

theorem packCall_at : CodeAt signImage 0x238c#64 packCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem packReturn_at : CodeAt signImage 0x2394#64 packReturnCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def packStart (s : MachineState) := packCallRun.res.toState s
def packed (s : MachineState) := packReturnRun.res.toState s

theorem call_pack (pc : s.pc = 0x238c) :
    Steps signImage s 2 2 (packStart s) ∧ (packStart s).pc = 0x62e4 ∧
      (packStart s).getReg .x1 = 0x2394 ∧ (packStart s).mem = s.mem :=
  ⟨symRun_sound packCallRun packCall_at s pc (by trivial),rfl,rfl,rfl⟩

def outerLink := stack .sign - 24

structure PackReturn (s u : MachineState) (sig : Sig) : Prop where
  pc : u.pc = 0x2394
  stack : u.getReg .x2 = sp
  data : readBuffer u 80 SZ = sig
  frame : slots s u
  link : u.getMem outerLink = s.getMem outerLink

theorem return_saved {sig : Sig} (entry : AttemptEntry (Init.region seed t) t m r i left a b d s)
    (saved : Pushed s u) (link : u.getMem outerLink = 0x1018) (h : PackReturn u v sig) :
    Steps signImage v 17 17 (done (packed v)) ∧
    AttemptResult (Init.region seed t) t m r i left a b d (done (packed v)) (.inr sig) := by
  have flag : Steps signImage v 1 1 (packed v) :=
    symRun_sound packReturnRun packReturn_at v h.pc (by trivial)
  have rsp : (packed v).getReg .x2 = 16769088 := h.stack
  have pu : Pushed s (packed v) := saved.keep (v:=packed v) (fun q lo hi => h.frame q lo hi)
  have ho : leaveAttemptRun.res.obligs (packed v) := by
    simp only [Result.obligs,leaveAttemptRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,rsp]
    decide
  have ret : Steps signImage (packed v) 16 16 (done (packed v)) :=
    symRun_sound leaveAttemptRun leaveAttempt_at _ rfl ho
  have target : (done (packed v)).pc = 0x1720 := by
    simp only [done,Result.toState,SymState.toState_pc,leaveAttemptRun.res,E.eval,BinOp.eval,rsp]
    change (packed v).getMem 16769464 &&& ~~~1#64 = _
    rw [pu.r1,entry.link];rfl
  have sp' : (done (packed v)).getReg .x2 = frameSP .sign := by
    change (packed v).getReg .x2 + 384#64 = _
    rw [rsp];rfl
  exact ⟨flag.trans ret,target,⟨sp',h.link.trans link⟩,rfl,h.data⟩
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 3 instructions, 3 ordinary cycles. -/
def initCopyCode : List (BitVec 32) := [
  0x05000593#32, 0x00001637#32, 0xb086061b#32]

shrincs_block initCopyRun := symRun {noAlias := true} initCopyCode 0x6bc4#64 3

theorem initCopy_at : CodeAt signImage 0x6bc4#64 initCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def copyWordCode : List (BitVec 32) := [
  0x00053683#32, 0x00d5b023#32, 0x00858593#32, 0x00850513#32, 0xfec598e3#32]

shrincs_block copyWordRun := symRun {noAlias := true} copyWordCode 0x6bd0#64 5

theorem copyWord_at : CodeAt signImage 0x6bd0#64 copyWordCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def tailLoadCode : List (BitVec 32) := [
  0x00c44537#32, 0x84853503#32, 0x000015b7#32]

shrincs_block tailLoadRun := symRun {noAlias := true} tailLoadCode 0x6be4#64 3

theorem tailLoad_at : CodeAt signImage 0x6be4#64 tailLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def packPopCode : List (BitVec 32) := [
  0x06813083#32, 0x06013403#32, 0x05813483#32, 0x05013903#32, 0x04813983#32,
  0x04013a03#32, 0x03813a83#32, 0x03013b03#32, 0x02813b83#32, 0x02013c03#32,
  0x01813c83#32, 0x01013d03#32, 0x00813d83#32, 0x07010113#32, 0x00008067#32]

shrincs_block packPopRun := symRun {noAlias := true} packPopCode 0x6bf4#64 15

theorem packPop_at : CodeAt signImage 0x6bf4#64 packPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def tempBase : Word := 12856720
def accumBase : Word := 12853424
def signatureBase : Word := 80
def tempAt (j : ℕ) : Word := Routing.cell tempBase j
def signatureAt (j : ℕ) : Word := Routing.cell signatureBase j
def signatureSlot (q : Word) : Prop := q.toNat < 80 ∨ 2832 ≤ q.toNat

theorem tmpRoom : Routing.room tempBase 345 := by unfold Routing.room tempBase; decide
theorem signatureRoom : Routing.room signatureBase 344 := by unfold Routing.room signatureBase; decide

theorem tempNat {i : ℕ} (hi : i ≤ 345) : (tempAt i).toNat = 12856720+8*i := Routing.cell_nat tmpRoom hi
theorem signatureNat {i : ℕ} (hi : i ≤ 344) : (signatureAt i).toNat = 80+8*i := Routing.cell_nat signatureRoom hi

structure TempWords (s : MachineState) (sig : Sig) : Prop where
  words : ∀ j < 343, s.getMem (tempAt j) = sig.extractLsb' (64*j) 64
  tail : (s.getMem (tempAt 343)).truncate 32 = sig.extractLsb' (64*343) 32

structure SignatureWords (s : MachineState) (sig : Sig) : Prop where
  words : ∀ j < 343, s.getMem (signatureAt j) = sig.extractLsb' (64*j) 64
  tail : (s.getMem (signatureAt 343)).truncate 32 = sig.extractLsb' (64*343) 32

theorem SignatureWords.read {s : MachineState} {sig : Sig} (h : SignatureWords s sig) :
    readBuffer s 80 SZ = sig := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have size : 8*SZ = 21984 := rfl
  rw [size] at hi
  let m := i/64
  let b := (i/8)%8
  let r := i%8
  have hb : b < 8 := Nat.mod_lt _ (by decide)
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have mc : m ≤ 343 := by omega
  have splitIndex : i/8 = 8*m+b := by omega
  have bit : b*8+r < 64 := by omega
  have e : 64*m+(b*8+r) = i := by omega
  rw [readBuffer_getLsbD s 80 SZ i (by omega),splitIndex,← show (80:Word).toNat=80 from rfl,
    getByte_aligned_eq s (80:Word) (by decide) m b hb (by change 80+8*m+b<2^64;omega),extractByte_getLsbD]
  change (decide (r < 8) && (s.getMem (signatureAt m)).getLsbD (b*8+r)) = _
  simp only [hr,decide_true,Bool.true_and]
  rcases Nat.lt_or_eq_of_le mc with hlt|eq
  · rw [h.words m hlt,BitVec.getLsbD_extractLsb']
    simp only [bit,decide_true,Bool.true_and,e]
  · have low : b*8+r < 32 := by omega
    have t := congrArg (fun w : BitVec 32 => w.getLsbD (b*8+r)) h.tail
    rw [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb'] at t
    simp only [low,decide_true,Bool.true_and,show 64*343+(b*8+r)=i by omega] at t
    exact eq ▸ t

structure CopyState (s : MachineState) (sig : Sig) (i : ℕ) : Prop where
  pc : s.pc = if i=343 then 0x6be4 else 0x6bd0
  source : s.getReg .x10 = tempAt i
  dest : s.getReg .x11 = signatureAt i
  stop : s.getReg .x12 = signatureAt 343
  input : TempWords s sig
  done : ∀ j < i, s.getMem (signatureAt j) = sig.extractLsb' (64*j) 64

def CopyFrame (s u : MachineState) : Prop :=
  RegsPreserved [.x10,.x11,.x13] s u ∧ ∀ q, q.toNat < 80 ∨ 2824 ≤ q.toNat → u.getMem q = s.getMem q

theorem copy_step {s : MachineState} {sig : Sig} {i : ℕ} (hi : i < 343) (h : CopyState s sig i) :
    ∃ u, Steps signImage s 5 5 u ∧ CopyState u sig (i+1) ∧ CopyFrame s u := by
  let u := copyWordRun.res.toState s
  have av : accessValid (tempAt i) 8 = true := Routing.cell_valid tmpRoom (by omega)
  have wr : accessValid (signatureAt i) 8 = true := Routing.cell_valid signatureRoom (by omega)
  have ob : copyWordRun.res.obligs s := by
    simp only [Result.obligs,copyWordRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.source,h.dest,
      show 0#64=(0:Word) from rfl,add_zero,av,wr,and_self]
  have run : Steps signImage s 5 5 u := symRun_sound copyWordRun copyWord_at s (h.pc.trans (if_neg hi.ne)) ob
  have eq : s.getReg .x11+8#64 = s.getReg .x12 ↔ i+1=343 := by
    rw [h.dest,h.stop,signatureAt,Routing.cell_next]
    change signatureAt (i+1) = signatureAt 343 ↔ _
    rw [BitVec.toNat_eq,signatureNat (by omega),signatureNat (by decide)]
    omega
  have up : u.pc = if i+1=343 then 0x6be4 else 0x6bd0 := by
    simp only [u,Result.toState,SymState.toState_pc,copyWordRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,eq,ite_not]
    split <;> rfl
  have data (q : Word) :
      u.getMem q = if q=signatureAt i then s.getMem (tempAt i) else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,copyWordRun.res,memEval,Addr.eval,E.eval,h.source,h.dest,
      show 0#64=(0:Word) from rfl,add_zero]
  have off (q : Word) (hq : q.toNat < 80 ∨ 2824 ≤ q.toNat) : u.getMem q = s.getMem q := by
    rw [data,if_neg]
    rw [BitVec.toNat_eq,signatureNat (by omega)]
    omega
  refine ⟨u,run,⟨up,?_,?_,h.stop,?_,?_⟩,SymState.regsPreserved rfl _ _,off⟩
  · change s.getReg .x10+8#64 = _
    rw [h.source,tempAt,Routing.cell_next]
    rfl
  · change s.getReg .x11+8#64 = _
    rw [h.dest,signatureAt,Routing.cell_next]
    rfl
  · exact ⟨fun j hj => (off _ (.inr (by rw [tempNat (by omega)];omega))).trans (h.input.words j hj),
      (congrArg (fun x : Word => x.truncate 32) (off _ (.inr (by rw [tempNat (by decide)];omega)))).trans h.input.tail⟩
  · intro j hj
    by_cases e : j=i
    · subst j
      rw [data,if_pos rfl]
      exact h.input.words i hi
    · rw [data,if_neg (show signatureAt j ≠ signatureAt i from
        Routing.cell_ne signatureRoom (by omega) (by omega) e)]
      exact h.done j (by omega)

theorem copy_words {s : MachineState} {sig : Sig} {i n : ℕ}
    (h : CopyState s sig i) (hn : i+n ≤ 343) :
    ∃ u, Steps signImage s (5*n) (5*n) u ∧ CopyState u sig (i+n) ∧ CopyFrame s u := by
  induction n generalizing s i with
  | zero => exact ⟨s,Steps.refl s,h,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,hv,step,keep,mem⟩ := copy_step (by omega : i<343) h
    obtain ⟨u,hu,out,regs,frame⟩ := ih step (by omega)
    have sum : 5+5*n=5*(n+1) := by omega
    rw [show i+(n+1)=i+1+n by omega]
    refine ⟨u,?_,out,keep.trans regs (fun _ hp => hp) (fun _ hp => hp),fun q hq => (frame q hq).trans (mem q hq)⟩
    rw [← sum]
    exact hv.trans hu

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def adjusted (fp : Word) := back fp 112
def unpacked (s : MachineState) := packPopRun.res.toState s

theorem pack_pop {s u : MachineState} {fp : Word} (room : LowerLeaf.Room fp)
    (pc : u.pc = 0x6bf4) (sp : u.getReg .x2 = adjusted fp) (old : s.getReg .x2 = fp)
    (h : LowerLeaf.Saved s u fp) :
    Steps signImage u 15 15 (unpacked u) ∧ (unpacked u).pc = s.getReg .x1 &&& ~~~1#64 ∧
      (unpacked u).getReg .x2 = fp ∧ (∀ r ∈ FtsVerify.preserved, (unpacked u).getReg r = s.getReg r) ∧
      (unpacked u).mem = u.mem := by
  have st : u.getReg .x2 = back fp 112 := sp
  have a8 : back fp 112+104#64 = back fp 8 := slot_add (d:=112) (k:=104) (by decide) (by decide)
  have a16 : back fp 112+96#64 = back fp 16 := slot_add (d:=112) (k:=96) (by decide) (by decide)
  have a24 : back fp 112+88#64 = back fp 24 := slot_add (d:=112) (k:=88) (by decide) (by decide)
  have a32 : back fp 112+80#64 = back fp 32 := slot_add (d:=112) (k:=80) (by decide) (by decide)
  have a40 : back fp 112+72#64 = back fp 40 := slot_add (d:=112) (k:=72) (by decide) (by decide)
  have a48 : back fp 112+64#64 = back fp 48 := slot_add (d:=112) (k:=64) (by decide) (by decide)
  have a56 : back fp 112+56#64 = back fp 56 := slot_add (d:=112) (k:=56) (by decide) (by decide)
  have a64 : back fp 112+48#64 = back fp 64 := slot_add (d:=112) (k:=48) (by decide) (by decide)
  have a72 : back fp 112+40#64 = back fp 72 := slot_add (d:=112) (k:=40) (by decide) (by decide)
  have a80 : back fp 112+32#64 = back fp 80 := slot_add (d:=112) (k:=32) (by decide) (by decide)
  have a88 : back fp 112+24#64 = back fp 88 := slot_add (d:=112) (k:=24) (by decide) (by decide)
  have a96 : back fp 112+16#64 = back fp 96 := slot_add (d:=112) (k:=16) (by decide) (by decide)
  have a104 : back fp 112+8#64 = back fp 104 := slot_add (d:=112) (k:=8) (by decide) (by decide)
  have ob : packPopRun.res.obligs u := by
    simp only [Result.obligs,packPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,a8,a16,a24,a32,a40,a48,a56,a64,a72,a80,a88,a96,a104]
    exact ⟨slot_access room (d:=104) (by decide) (by decide) (by decide),
      slot_access room (d:=96) (by decide) (by decide) (by decide),
      slot_access room (d:=88) (by decide) (by decide) (by decide),
      slot_access room (d:=80) (by decide) (by decide) (by decide),
      slot_access room (d:=72) (by decide) (by decide) (by decide),
      slot_access room (d:=64) (by decide) (by decide) (by decide),
      slot_access room (d:=56) (by decide) (by decide) (by decide),
      slot_access room (d:=48) (by decide) (by decide) (by decide),
      slot_access room (d:=40) (by decide) (by decide) (by decide),
      slot_access room (d:=32) (by decide) (by decide) (by decide),
      slot_access room (d:=24) (by decide) (by decide) (by decide),
      slot_access room (d:=16) (by decide) (by decide) (by decide),
      slot_access room (d:=8) (by decide) (by decide) (by decide)⟩
  have restore : back fp 112+112#64=fp := by unfold back;rw [add_assoc];exact add_zero _
  have ra : u.getMem (back fp 8) = s.getReg .x1 := h .x1 (by decide)
  have spOld : (unpacked u).getReg .x2 = fp := by
    change u.getReg .x2+112#64 = _
    rw [st,restore]
  refine ⟨symRun_sound packPopRun packPop_at u pc ob,?_,spOld,?_,rfl⟩
  · change u.getMem (u.getReg .x2+104#64) &&& ~~~1#64 = _
    rw [st,a8,ra]
  · intro rr hr
    cases rr <;> simp only [FtsVerify.preserved,List.mem_cons,List.mem_nil_iff] at hr
    all_goals try contradiction
    all_goals try exact spOld.trans old.symm
    all_goals simp only [unpacked,Result.toState,SymState.toState_getReg,packPopRun.res,RegFile.get,E.eval,BinOp.eval,st,
      a8,a16,a24,a32,a40,a48,a56,a64,a72,a80,a88,a96,a104]
    · exact h .x1 (by decide)
    · exact h .x8 (by decide)
    · exact h .x9 (by decide)
    · exact h .x18 (by decide)
    · exact h .x19 (by decide)
    · exact h .x20 (by decide)
    · exact h .x21 (by decide)
    · exact h .x22 (by decide)
    · exact h .x23 (by decide)
    · exact h .x24 (by decide)
    · exact h .x25 (by decide)
    · exact h .x26 (by decide)
    · exact h .x27 (by decide)

theorem tail_store_at : CodeAt signImage 0x6bf0#64 [0xb0a5a423#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem finish_copy {s : MachineState} {sig : Sig} (h : CopyState s sig 343) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x6bf4 ∧ SignatureWords u sig ∧
      RegsPreserved [.x10,.x11] s u ∧ (∀ q, q ≠ signatureAt 343 → u.getMem q = s.getMem q) := by
  let t := tailLoadRun.res.toState s
  let u := (t.setWord32 (signatureAt 343) ((s.getMem (tempAt 343)).truncate 32)).setPC 0x6bf4
  have ht : Steps signImage s 3 3 t := symRun_sound tailLoadRun tailLoad_at s h.pc (by
    simp only [Result.obligs,tailLoadRun.res,Oblig.all])
  have tf : t.getReg .x10 = s.getMem (tempAt 343) := rfl
  have ta : t.getReg .x11+signExtend12 2824#12=signatureAt 343 := by
    change (4096:Word)+signExtend12 2824#12=signatureAt 343
    decide
  have fetch : fetch signImage t = some (.base (.SW .x11 .x10 2824#12)) :=
    CodeAt.fetch_at tail_store_at 0 0xb0a5a423#32 rfl t rfl
  have hw : Steps signImage t 1 1 u := by
    have hv : accessValid (signatureAt 343) 4 = true := by decide
    have hs : ordinaryStep t (.base (.SW .x11 .x10 2824#12)) = some u := by
      simp only [u,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ta,tf,hv]
      rfl
    exact Steps.step fetch hs (Steps.refl _)
  have rs : RegsPreserved [.x10,.x11] s t := SymState.regsPreserved rfl _ _
  have su : ∀ rr, u.getReg rr = t.getReg rr := by intro r; rfl
  have write : u.getMem = (t.setMem (signatureAt 343)
      (replaceWord32 (t.getMem (signatureAt 343)) 0 ((s.getMem (tempAt 343)).truncate 32))).getMem := rfl
  have mem (q : Word) (hq : q ≠ signatureAt 343) : u.getMem q = s.getMem q := by
    rw [write,MachineState.getMem_setMem_ne hq]
    rfl
  refine ⟨u,ht.trans hw,rfl,⟨?_,?_⟩,fun r hr => (su r).trans (rs r hr),mem⟩
  · intro j hj
    exact (mem _ (Routing.cell_ne signatureRoom (by omega) (by decide) hj.ne)).trans (h.done j hj)
  · rw [write,MachineState.getMem_setMem_eq]
    rw [show (replaceWord32 (t.getMem (signatureAt 343)) 0 ((s.getMem (tempAt 343)).truncate 32)).truncate 32 =
        (s.getMem (tempAt 343)).truncate 32 from by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [replaceWord32,zero_mul,BitVec.shiftLeft_zero,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.zeroExtend, hj,decide_true,Bool.true_and]
      have jj : j < 64 := by omega
      have mask : (0xFFFFFFFF#64).getLsbD j = true := by
        change (2^32-1 : Nat).testBit j = true
        simp only [Nat.testBit_two_pow_sub_one,hj,decide_true]
      simp [mask,jj]]
    exact h.input.tail

structure CopiedSig (s u : MachineState) (fp : Word) (sig : Sig) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  sp : u.getReg .x2 = fp
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  data : SignatureWords u sig
  result : readBuffer u 80 SZ = sig
  frame : ∀ q, signatureSlot q → u.getMem q = s.getMem q

theorem pack_copy_return {s t : MachineState} {fp : Word} {sig : Sig} (room : LowerLeaf.Room fp)
    (old : s.getReg .x2 = fp) (sp : t.getReg .x2 = adjusted fp)
    (link : LowerLeaf.Saved s t fp) (pc : t.pc = 0x6bc4) (ptr : t.getReg .x10 = tempBase)
    (input : TempWords t sig) :
    ∃ u, Steps signImage t 1737 1737 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x2 = fp ∧ (∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r) ∧
      SignatureWords u sig ∧ readBuffer u 80 SZ = sig ∧
      (∀ q, signatureSlot q → u.getMem q = t.getMem q) := by
  let v := initCopyRun.res.toState t
  have step : Steps signImage t 3 3 v := symRun_sound initCopyRun initCopy_at t pc (by trivial)
  have vs : RegsPreserved [.x11,.x12] t v := SymState.regsPreserved rfl _ _
  have state : CopyState v sig 0 :=
    ⟨rfl,ptr.trans (by rw [tempAt,Routing.cell];exact (add_zero _).symm),rfl,rfl,⟨input.words,input.tail⟩,
      fun _ impossible => (Nat.not_lt_zero _ impossible).elim⟩
  obtain ⟨w,hw,done,wregs,wmem⟩ := copy_words (n:=343) state (by decide)
  obtain ⟨x,hx,xf,out,xregs,xmem⟩ := finish_copy done
  have regs (r : Reg) (ha : r ∉ ([.x10,.x11] : List Reg)) (hb : r ∉ ([.x10,.x11,.x13] : List Reg))
      (hc : r ∉ ([.x11,.x12] : List Reg)) : x.getReg r = t.getReg r :=
    (xregs r ha).trans ((wregs r hb).trans (vs r hc))
  have mem (q : Word) (hq : signatureSlot q) : x.getMem q = t.getMem q := by
    have he : q ≠ signatureAt 343 := by rw [ne_eq,BitVec.toNat_eq,signatureNat (by decide)];unfold signatureSlot at hq;omega
    exact (xmem q he).trans (wmem q (by unfold signatureSlot at hq;omega))
  have frame : LowerLeaf.Saved s x fp := by
    intro rr hr
    have b : BuildFrame.saveOffset rr ≤ 104 := by cases rr <;> decide
    have low := room.chainLow
    have e := slot_nat room (d:=BuildFrame.saveOffset rr) (by omega)
    exact (mem _ (.inr (by omega))).trans (link rr hr)
  obtain ⟨pop,ret,outSP,preserved,popMem⟩ := pack_pop room xf ((regs .x2 (by decide) (by decide) (by decide)).trans sp) old frame
  have finalData : SignatureWords (unpacked x) sig :=
    ⟨fun j hj => (congrFun popMem _).trans (out.words j hj),
      (congrArg (fun w : Word => w.truncate 32) (congrFun popMem _)).trans out.tail⟩
  exact ⟨_,((step.trans hw).trans hx).trans pop,ret,outSP,preserved,finalData,finalData.read,
    fun q hq => (congrFun popMem q).trans (mem q hq)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 21 instructions, 21 ordinary cycles. -/
def prepareHeaderCode : List (BitVec 32) := [
  0x0001f537#32, 0x4a853603#32, 0x4a053583#32, 0x03e61513#32, 0x0025d693#32,
  0x00a6e6b3#32, 0x00265513#32, 0xff000637#32, 0x00c6f633#32, 0x00759693#32,
  0x00c1f737#32, 0x77073703#32, 0x00300793#32, 0x01f79793#32, 0x00f6f6b3#32,
  0x02171713#32, 0x00d766b3#32, 0x00c43737#32, 0xd9070713#32, 0x7ff70793#32,
  0x2c978793#32]

shrincs_block prepareHeaderRun := symRun {noAlias := true} prepareHeaderCode 0x6aac#64 21

theorem prepareHeader_at : CodeAt signImage 0x6aac#64 prepareHeaderCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def resetTempCode : List (BitVec 32) := [
  0x00073023#32, 0x00870713#32, 0xfef71ce3#32]

shrincs_block resetTempRun := symRun {noAlias := true} resetTempCode 0x6b00#64 3

theorem resetTemp_at : CodeAt signImage 0x6b00#64 resetTempCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 16 instructions, 16 ordinary cycles. -/
def seedHeaderCode : List (BitVec 32) := [
  0x02859593#32, 0x0285d593#32, 0x00b665b3#32, 0x00c43637#32, 0xd9063703#32,
  0xd9060793#32, 0x0087b803#32, 0x00a6e533#32, 0x00b765b3#32, 0xd8b63823#32,
  0x00a86633#32, 0x00c7b423#32, 0x01078513#32, 0x00c435b7#32, 0xba058593#32,
  0x1d058693#32]

shrincs_block seedHeaderRun := symRun {noAlias := true} seedHeaderCode 0x6b0c#64 16

theorem seedHeader_at : CodeAt signImage 0x6b0c#64 seedHeaderCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def prepareBodyCode : List (BitVec 32) := [
  0x00c43537#32, 0xd9050513#32, 0x1e050593#32, 0x1d853703#32, 0x00c42637#32,
  0x0b060613#32, 0x7ff60693#32, 0x0e968693#32]

shrincs_block prepareBodyRun := symRun {noAlias := true} prepareBodyCode 0x6b78#64 8

theorem prepareBody_at : CodeAt signImage 0x6b78#64 prepareBodyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def tempFrame (q : Word) : Prop := q.toNat < 12856720 ∨ 12859472 < q.toNat

structure ResetCursor (s : MachineState) (i : ℕ) : Prop where
  pc : s.pc = if i=345 then 0x6b0c else 0x6b00
  here : s.getReg .x14 = tempAt i
  stop : s.getReg .x15 = tempAt 345
  blank : ∀ j < i, s.getMem (tempAt j) = 0

theorem resetTemp_step {s : MachineState} {i : ℕ} (hi : i < 345) (h : ResetCursor s i) :
    ∃ u, Steps signImage s 3 3 u ∧ ResetCursor u (i+1) ∧ RegsPreserved [.x14] s u ∧
      ∀ q, tempFrame q → u.getMem q = s.getMem q := by
  let u := resetTempRun.res.toState s
  have av : accessValid (tempAt i) 8 = true := Routing.cell_valid tmpRoom hi
  have ob : resetTempRun.res.obligs s := by
    simp only [Result.obligs,resetTempRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.here,av]
  have run := symRun_sound resetTempRun resetTemp_at s (h.pc.trans (if_neg hi.ne)) ob
  have stop : s.getReg .x14 + 8#64 = s.getReg .x15 ↔ i+1=345 := by
    rw [h.here,h.stop,tempAt,Routing.cell_next]
    change tempAt (i+1) = tempAt 345 ↔ _
    rw [BitVec.toNat_eq,tempNat (by omega),tempNat (by decide)]
    omega
  have pc : u.pc = if i+1=345 then 0x6b0c else 0x6b00 := by
    simp only [u,Result.toState,SymState.toState_pc,resetTempRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,
      ne_eq,stop,ite_not]
    split <;> rfl
  have ptr : u.getReg .x14 = tempAt (i+1) := by
    change s.getReg .x14+8#64 = _
    rw [h.here,tempAt,Routing.cell_next]
    rfl
  have data (q : Word) : u.getMem q = if q=tempAt i then 0 else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,resetTempRun.res,memEval,Addr.eval,E.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.here]
  refine ⟨u,run,⟨pc,ptr,h.stop,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
  · intro j hj
    by_cases same : j=i
    · subst j
      rw [data,if_pos rfl]
    · rw [data,if_neg (show tempAt j ≠ tempAt i from Routing.cell_ne tmpRoom (by omega) (by omega) same)]
      exact h.blank j (by omega)
  · intro q hq
    rw [data,if_neg]
    rw [BitVec.toNat_eq,tempNat (by omega)]
    unfold tempFrame at hq
    omega

theorem resetTemp_steps {s : MachineState} {i n : ℕ} (h : ResetCursor s i) (hn : i+n ≤ 345) :
    ∃ u, Steps signImage s (3*n) (3*n) u ∧ ResetCursor u (i+n) ∧ RegsPreserved [.x14] s u ∧
      ∀ q, tempFrame q → u.getMem q = s.getMem q := by
  induction n generalizing s i with
  | zero => exact ⟨s,Steps.refl s,h,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,hv,hvSt,hvReg,hvMem⟩ := resetTemp_step (by omega : i < 345) h
    obtain ⟨u,hu,huSt,huReg,huMem⟩ := ih hvSt (by omega)
    rw [show i+(n+1)=i+1+n by omega,show 3*(n+1)=3+3*n by omega]
    exact ⟨u,hv.trans hu,huSt,hvReg.trans huReg (fun _ h => h) (fun _ h => h),
      fun q hq => (huMem q hq).trans (hvMem q hq)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 11 instructions, 11 ordinary cycles. -/
def stitchStreamCode : List (BitVec 32) := [
  0x0005b703#32, 0x03971793#32, 0x00053803#32, 0x00f66633#32, 0xfec53c23#32,
  0x00775713#32, 0x00e86633#32, 0x00c53023#32, 0x00858593#32, 0x00850513#32,
  0xfcd59ce3#32]

shrincs_block stitchStreamRun := symRun {noAlias := true} stitchStreamCode 0x6b4c#64 11

theorem stitchStream_at : CodeAt signImage 0x6b4c#64 stitchStreamCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def stitchBodyCode : List (BitVec 32) := [
  0x00063783#32, 0x00c79813#32, 0x0005b883#32, 0x01076733#32, 0xfee5bc23#32,
  0x0347d793#32, 0x00f8e733#32, 0x00e5b023#32, 0x00860613#32, 0x00858593#32,
  0xfcd61ce3#32]

shrincs_block stitchBodyRun := symRun {noAlias := true} stitchBodyCode 0x6b98#64 11

theorem stitchBody_at : CodeAt signImage 0x6b98#64 stitchBodyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

inductive Span
  | stream
  | body

def Span.base : Span → Word
  | .stream => 12856224
  | .body => accumBase

def Span.offset : Span → ℕ
  | .stream => 1
  | .body => 59

def Span.count : Span → ℕ
  | .stream => 58
  | .body => 285

def Span.bits : Span → ℕ
  | .stream => 57
  | .body => 12

def Span.entry : Span → Word
  | .stream => 0x6b4c
  | .body => 0x6b98

def Span.exit : Span → Word
  | .stream => 0x6b78
  | .body => 0x6bc4

def Span.src : Span → Reg
  | .stream => .x11
  | .body => .x12

def Span.dst : Span → Reg
  | .stream => .x10
  | .body => .x11

def Span.carry : Span → Reg
  | .stream => .x12
  | .body => .x14

def Span.atWord (m : Span) (i : ℕ) : Word := Routing.cell m.base i

theorem Span.room (m : Span) : Routing.room m.base m.count := by
  cases m <;> unfold Routing.room Span.base Span.count accumBase <;> decide

theorem Span.temp_limit (m : Span) : m.offset + m.count ≤ 344 := by cases m <;> decide

theorem Span.srcEnd (m : Span) {i : ℕ} (hi : i ≤ m.count) :
    (m.atWord i).toNat = m.base.toNat + 8*i := Routing.cell_nat m.room hi

theorem Span.source_lt (m : Span) {i : ℕ} (hi : i ≤ m.count) :
    (m.atWord i).toNat < 12856720 := by
  rw [m.srcEnd hi]
  cases m <;> simp [Span.base,Span.count,accumBase] at * <;> omega

def carryWord (m : Span) (head : Word) (xs : ℕ → Word) (i : ℕ) : Word :=
  if i = 0 then head else xs (i-1) >>> (64-m.bits)

def mergedWord (m : Span) (head : Word) (xs : ℕ → Word) (i : ℕ) : Word :=
  carryWord m head xs i ||| (xs i <<< m.bits)

structure SpanIO (m : Span) (s : MachineState) (i : ℕ) where
  pc : s.pc = if i=m.count then m.exit else m.entry
  src : s.getReg m.src = m.atWord i
  dst : s.getReg m.dst = tempAt (m.offset+i+1)
  endPtr : s.getReg .x13 = m.atWord m.count

def spanRegs : List Reg := [.x10,.x11,.x12,.x14,.x15,.x16,.x17]

def Span.clobbered : Span → List Reg
  | .stream => [.x10,.x11,.x12,.x14,.x15,.x16]
  | .body => [.x11,.x12,.x14,.x15,.x16,.x17]

def SpanMem (m : Span) (s u : MachineState) : Prop :=
  ∀ q, q.toNat < 12856720+8*m.offset ∨ 12856720+8*(m.offset+m.count) < q.toNat →
    u.getMem q = s.getMem q

structure SpanPatch (m : Span) (s u : MachineState) (i : ℕ) : Prop where
  io : Nonempty (SpanIO m u (i+1))
  carry : u.getReg m.carry = s.getMem (tempAt (m.offset+i+1)) |||
    (s.getMem (m.atWord i) >>> (64-m.bits))
  data : ∀ q,
    u.getMem q = if q=tempAt (m.offset+i+1) then u.getReg m.carry
      else if q=tempAt (m.offset+i) then s.getReg m.carry ||| (s.getMem (m.atWord i) <<< m.bits)
      else s.getMem q
  regs : RegsPreserved m.clobbered s u

theorem span_step {m : Span} {s : MachineState} {i : ℕ} (hi : i < m.count) (h : SpanIO m s i) :
    ∃ u, Steps signImage s 11 11 u ∧ SpanPatch m s u i := by
  have hs : accessValid (m.atWord i) 8 = true := Routing.cell_valid m.room hi
  have bound := m.temp_limit
  have hp : accessValid (tempAt (m.offset+i)) 8 = true := Routing.cell_valid tmpRoom (by omega)
  have hn : accessValid (tempAt (m.offset+i+1)) 8 = true := Routing.cell_valid tmpRoom (by omega)
  have addr : tempAt (m.offset+i+1) + 18446744073709551608#64 = tempAt (m.offset+i) := by
    rw [tempAt,← Routing.cell_next,add_assoc]
    exact add_zero _
  have eq : m.atWord i + 8#64 = m.atWord m.count ↔ i+1=m.count := by
    change Routing.cell m.base i+8#64 = m.atWord m.count ↔ _
    rw [Routing.cell_next]
    change m.atWord (i+1) = m.atWord m.count ↔ _
    rw [BitVec.toNat_eq,m.srcEnd (by omega),m.srcEnd (by omega)]
    omega
  have epc := h.pc.trans (if_neg hi.ne)
  have rsrc := h.src
  have rdst := h.dst
  have rend := h.endPtr



  cases m with
  | stream =>
    let u := stitchStreamRun.res.toState s
    have canon : s.getReg .x10 + 18446744073709551608#64 =
        tempAt (1+i) := by
      simp only [Span.dst,Span.offset] at rdst addr
      rw [rdst]
      exact addr
    have ob : stitchStreamRun.res.obligs s := by
      simp only [Result.obligs,stitchStreamRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,show 0#64=(0:Word) from rfl,
        add_zero]
      simp only [Span.src,Span.dst,Span.offset] at rsrc rdst hp hn addr ⊢
      simp only [addr,rsrc,rdst,hs,hp,hn,and_self]
    have nextPC : u.pc = if i+1=Span.stream.count then Span.stream.exit else Span.stream.entry := by
      simp only [u,Result.toState,SymState.toState_pc,stitchStreamRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq]
      simp only [Span.src] at rsrc
      rw [rsrc,rend]
      simp only [eq,ite_not]
      split <;> rfl
    have ptr : u.getReg Span.stream.src = Span.stream.atWord (i+1) := by
      change s.getReg .x11 + 8#64 = _
      simp only [Span.src] at rsrc
      rw [rsrc,Span.atWord,Routing.cell_next]
      rfl
    have dst : u.getReg Span.stream.dst = tempAt (Span.stream.offset+(i+1)+1) := by
      change s.getReg .x10 + 8#64 = _
      simp only [Span.dst] at rdst
      rw [rdst,tempAt,Routing.cell_next]
      rfl
    have ca : u.getReg Span.stream.carry =
        s.getMem (tempAt (Span.stream.offset+i+1)) ||| (s.getMem (Span.stream.atWord i) >>> (64-Span.stream.bits)) := by
      simp only [u,Result.toState,SymState.toState_getReg,stitchStreamRun.res,RegFile.get,E.eval,BinOp.eval,Span.carry,Span.offset,Span.bits]
      simp only [Span.src,Span.dst,Span.offset] at rsrc rdst
      rw [rsrc,rdst]
      rfl
    refine ⟨u,symRun_sound stitchStreamRun stitchStream_at s epc ob,⟨⟨⟨nextPC,ptr,dst,h.endPtr⟩⟩,ca,?_,?_⟩⟩
    · intro q
      rw [ca]
      simp only [u,Result.toState,SymState.toState_getMem,stitchStreamRun.res,memEval,Addr.eval,E.eval,BinOp.eval,Span.carry,Span.offset,Span.bits]
      simp only [Span.src,Span.dst,Span.offset] at rsrc rdst
      rw [show 0#64=(0:Word) from rfl,add_zero,canon,rdst,rsrc]
      rfl
    · apply SymState.regsPreserved _ _ _
      rfl

    | body =>
    let u := stitchBodyRun.res.toState s
    have canon : s.getReg .x11 + 18446744073709551608#64 =
        tempAt (59+i) := by
      simp only [Span.dst,Span.offset] at rdst addr
      rw [rdst]
      exact addr
    have ob : stitchBodyRun.res.obligs s := by
      simp only [Result.obligs,stitchBodyRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,show 0#64=(0:Word) from rfl,
        add_zero]
      simp only [Span.src,Span.dst,Span.offset] at rsrc rdst hp hn addr ⊢
      simp only [addr,rsrc,rdst,hs,hp,hn,and_self]
    have nextPC : u.pc = if i+1=Span.body.count then Span.body.exit else Span.body.entry := by
      simp only [u,Result.toState,SymState.toState_pc,stitchBodyRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq]
      simp only [Span.src] at rsrc
      rw [rsrc,rend]
      simp only [eq,ite_not]
      split <;> rfl
    have ptr : u.getReg Span.body.src = Span.body.atWord (i+1) := by
      change s.getReg .x12 + 8#64 = _
      simp only [Span.src] at rsrc
      rw [rsrc,Span.atWord,Routing.cell_next]
      rfl
    have dst : u.getReg Span.body.dst = tempAt (Span.body.offset+(i+1)+1) := by
      change s.getReg .x11 + 8#64 = _
      simp only [Span.dst] at rdst
      rw [rdst,tempAt,Routing.cell_next]
      rfl
    have ca : u.getReg Span.body.carry =
        s.getMem (tempAt (Span.body.offset+i+1)) ||| (s.getMem (Span.body.atWord i) >>> (64-Span.body.bits)) := by
      simp only [u,Result.toState,SymState.toState_getReg,stitchBodyRun.res,RegFile.get,E.eval,BinOp.eval,Span.carry,Span.offset,Span.bits]
      simp only [Span.src,Span.dst,Span.offset] at rsrc rdst
      rw [rsrc,rdst]
      rfl
    refine ⟨u,symRun_sound stitchBodyRun stitchBody_at s epc ob,⟨⟨⟨nextPC,ptr,dst,h.endPtr⟩⟩,ca,?_,?_⟩⟩
    · intro q
      rw [ca]
      simp only [u,Result.toState,SymState.toState_getMem,stitchBodyRun.res,memEval,Addr.eval,E.eval,BinOp.eval,Span.carry,Span.offset,Span.bits]
      simp only [Span.src,Span.dst,Span.offset] at rsrc rdst
      rw [show 0#64=(0:Word) from rfl,add_zero,canon,rdst,rsrc]
      rfl
    · apply SymState.regsPreserved _ _ _
      rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


abbrev WireHeader := BitVec 121
abbrev WireStream := BitVec 3667
abbrev WireBody := BitVec 18196

def wireWord {n : ℕ} (data : BitVec n) (i : ℕ) : Word := data.extractLsb' (64*i) 64

def assembly (h : WireHeader) (ss : WireStream) (body : WireBody) : Sig := body ++ (ss ++ h)

theorem wireWord_append_left {n p : ℕ} (x : BitVec n) (y : BitVec p) {i : ℕ} (h : 64*(i+1) ≤ p) :
    wireWord (x ++ y) i = wireWord y i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [wireWord,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,BitVec.getLsbD_append]
  rw [if_pos (by omega)]

theorem splice_word {m : Span} {p n : ℕ} (head : BitVec p) (src : BitVec n)
    (hp : p = 64*m.offset + m.bits) (i : ℕ) :
    mergedWord m (wireWord head m.offset) (wireWord src) i = wireWord (src ++ head) (m.offset+i) := by
  have bitsPos : 0 < m.bits := by cases m <;> decide
  have bitsLt : m.bits < 64 := by cases m <;> decide
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [mergedWord,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    wireWord,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,BitVec.getLsbD_append]
  by_cases hki : k < m.bits
  · simp only [hki,decide_true,Bool.not_true,Bool.false_and,Bool.or_false]
    by_cases he : i=0
    · subst i
      simp only [carryWord,if_pos True.intro,Nat.add_zero,wireWord,BitVec.getLsbD_extractLsb',hk,decide_true,
        Bool.true_and,if_pos (by omega : 64*m.offset+k < p)]
    · simp only [carryWord,if_neg he,wireWord,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',
        show 64-m.bits+k < 64 by omega,decide_true,Bool.true_and]
      rw [if_neg (by omega : ¬64*(m.offset+i)+k < p)]
      rw [show 64*(i-1)+(64-m.bits+k)=64*(m.offset+i)+k-p by omega]
  · have off : k-m.bits < 64 := by omega
    simp only [hki,decide_false,Bool.not_false,Bool.true_and,off,decide_true]
    rw [if_neg (by omega : ¬64*(m.offset+i)+k < p)]
    have offeq : 64*i+(k-m.bits)=64*(m.offset+i)+k-p := by omega
    rw [offeq]
    by_cases he : i=0
    · subst i
      simp only [carryWord,if_pos True.intro,wireWord,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and]
      rw [BitVec.getLsbD_of_ge _ _ (by omega : p ≤ 64*m.offset+k),Bool.false_or]
    · simp only [carryWord,if_neg he,wireWord,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',
        show ¬64-m.bits+k < 64 by omega,decide_false,Bool.false_and,Bool.false_or]

theorem stream_carry (h : WireHeader) (ss : WireStream) :
    carryWord .stream (wireWord h 1) (wireWord ss) 58 = wireWord (ss ++ h) 59 := by
  have e := splice_word (m:=Span.stream) h ss rfl 58
  have zero : wireWord ss 58 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [wireWord,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,BitVec.getLsbD_zero]
    exact BitVec.getLsbD_of_ge ss (64*58+k) (by omega)
  rw [mergedWord,zero,BitVec.zero_shiftLeft,BitVec.or_zero] at e
  exact e

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure SpanState (m : Span) (s : MachineState) (xs : ℕ → Word) (head : Word) (i : ℕ) : Prop where
  io : Nonempty (SpanIO m s i)
  carry : s.getReg m.carry = carryWord m head xs i
  input : ∀ j < m.count, s.getMem (m.atWord j) = xs j
  done : ∀ j < i, s.getMem (tempAt (m.offset+j)) = mergedWord m head xs j
  here : s.getMem (tempAt (m.offset+i)) = carryWord m head xs i
  empty : ∀ j, i < j → j ≤ m.count → s.getMem (tempAt (m.offset+j)) = 0

theorem SpanPatch.unchanged {m : Span} {s u : MachineState} {i : ℕ} (h : SpanPatch m s u i)
    (hi : i < m.count) : SpanMem m s u := by
  intro q hq
  have bound := m.temp_limit
  rw [h.data,if_neg,if_neg]
  all_goals rw [BitVec.toNat_eq,tempNat (by omega)]; omega

theorem tempAt_ne {i j : ℕ} (hi : i ≤ 345) (hj : j ≤ 345) (hij : i ≠ j) :
    tempAt i ≠ tempAt j := Routing.cell_ne tmpRoom hi hj hij

theorem blend_step {m : Span} {s : MachineState} {i : ℕ} {xs : ℕ → Word} {head : Word}
    (hi : i < m.count) (h : SpanState m s xs head i) :
    ∃ u, Steps signImage s 11 11 u ∧ SpanState m u xs head (i+1) ∧
      RegsPreserved m.clobbered s u ∧ SpanMem m s u := by
  obtain ⟨io⟩ := h.io
  obtain ⟨u,run,patch⟩ := span_step hi io
  have off := patch.unchanged hi
  have bound := m.temp_limit
  have hereNext : u.getReg m.carry = carryWord m head xs (i+1) := by
    rw [patch.carry,Nat.add_assoc,h.empty (i+1) (by omega) (by omega),h.input i hi,show (0:Word)=0#64 from rfl,BitVec.zero_or,carryWord,if_neg (by omega)]
    rw [show i+1-1=i by omega]
  refine ⟨u,run,⟨patch.io,hereNext,?_,?_,?_,?_⟩,patch.regs,off⟩
  · intro j hj
    exact (off _ (.inl (by have ht := m.source_lt (Nat.le_of_lt hj);omega))).trans (h.input j hj)
  · intro j hj
    by_cases eq : j=i
    · subst j
      rw [patch.data,if_neg (tempAt_ne (by omega) (by omega) (by omega)),if_pos rfl,h.carry,h.input i hi]
      rfl
    · rw [patch.data,if_neg (tempAt_ne (by omega) (by omega) (by omega)),
        if_neg (tempAt_ne (by omega) (by omega) (by omega))]
      exact h.done j (by omega)
  · rw [patch.data,← Nat.add_assoc,if_pos rfl]
    exact hereNext
  · intro j hj he
    rw [patch.data,if_neg (tempAt_ne (by omega) (by omega) (by omega)),
      if_neg (tempAt_ne (by omega) (by omega) (by omega))]
    exact h.empty j (by omega) he

theorem blend_steps {m : Span} {s : MachineState} {i n : ℕ} {xs : ℕ → Word} {head : Word}
    (hn : i+n ≤ m.count) (h : SpanState m s xs head i) :
    ∃ u, Steps signImage s (11*n) (11*n) u ∧ SpanState m u xs head (i+n) ∧
      RegsPreserved m.clobbered s u ∧ SpanMem m s u := by
  induction n generalizing s i with
  | zero => exact ⟨s,Steps.refl s,h,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,hv,hvSt,hvReg,hvMem⟩ := blend_step (by omega : i<m.count) h
    obtain ⟨u,hu,huSt,huReg,huMem⟩ := ih (by omega) hvSt
    have count : 11+11*n=11*(n+1) := by omega
    rw [show i+(n+1)=i+1+n by omega,← count]
    exact ⟨u,hv.trans hu,huSt,hvReg.trans huReg (fun _ h => h) (fun _ h => h),
      fun q hq => (huMem q hq).trans (hvMem q hq)⟩

theorem SpanState.initial {m : Span} {s : MachineState} {xs : ℕ → Word} {head : Word}
    (io : SpanIO m s 0) (carry : s.getReg m.carry = head) (here : s.getMem (tempAt m.offset) = head)
    (input : ∀ j < m.count, s.getMem (m.atWord j) = xs j)
    (empty : ∀ j, 0 < j → j ≤ m.count → s.getMem (tempAt (m.offset+j)) = 0) :
    SpanState m s xs head 0 :=
  ⟨⟨io⟩,by simp [carryWord,carry],input,fun _ h => (Nat.not_lt_zero _ h).elim,
    by simp [carryWord,here],empty⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def stageRegs : List Reg := .x13 :: spanRegs

def nonceLoAddr : Word := 128160
def nonceHiAddr : Word := 128168
def counterAddr : Word := 12711792

def headerLow (lo hi : Word) : Word :=
  (((lo <<< (40:ℕ)) >>> (40:ℕ)) ||| (((lo >>> (2:ℕ)) ||| (hi <<< (62:ℕ))) &&& 0xffffffffff000000#64))

def headerHigh (lo hi counter : Word) : Word :=
  ((counter <<< (33:ℕ)) ||| ((lo <<< (7:ℕ)) &&& 0x180000000#64)) ||| (hi >>> (2:ℕ))

structure HeaderParts (s : MachineState) (h : WireHeader) : Prop where
  low : (s.getReg .x11 <<< (40:ℕ)) >>> (40:ℕ) ||| s.getReg .x12 = wireWord h 0
  high : s.getReg .x13 ||| s.getReg .x10 = wireWord h 1

theorem prepare_header {s : MachineState} {h : WireHeader}
    (pc : s.pc = 0x6aac)
    (lo : headerLow (s.getMem nonceLoAddr) (s.getMem nonceHiAddr) = wireWord h 0)
    (hi : headerHigh (s.getMem nonceLoAddr) (s.getMem nonceHiAddr) (s.getMem counterAddr) = wireWord h 1) :
    ∃ u, Steps signImage s 21 21 u ∧ ResetCursor u 0 ∧ HeaderParts u h ∧
      RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15] s u ∧ u.mem = s.mem := by
  let u := prepareHeaderRun.res.toState s
  have ob : prepareHeaderRun.res.obligs s := by
    simp only [Result.obligs,prepareHeaderRun.res,Oblig.all]
  exact ⟨u,symRun_sound prepareHeaderRun prepareHeader_at s pc ob,
    ⟨rfl,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩,⟨lo,hi⟩,SymState.regsPreserved rfl _ _,rfl⟩

theorem HeaderParts.move {s u : MachineState} {h : WireHeader} (a : HeaderParts s h)
    (keep : RegsPreserved [.x14] s u) : HeaderParts u h := by
  constructor
  · rw [keep .x11 (by decide),keep .x12 (by decide)]
    exact a.low
  · rw [keep .x13 (by decide),keep .x10 (by decide)]
    exact a.high

theorem seed_header {s : MachineState} {h : WireHeader} {ss : WireStream}
    (now : ResetCursor s 345) (hdr : HeaderParts s h)
    (input : ∀ j < 58, s.getMem (Span.stream.atWord j) = wireWord ss j) :
    ∃ u, Steps signImage s 16 16 u ∧ SpanState .stream u (wireWord ss) (wireWord h 1) 0 ∧
      u.getMem (tempAt 0) = wireWord h 0 ∧
      (∀ j, 2 ≤ j → j ≤ 344 → u.getMem (tempAt j) = 0) ∧
      RegsPreserved stageRegs s u ∧ (∀ q, tempFrame q → u.getMem q = s.getMem q) := by
  let u := seedHeaderRun.res.toState s
  have z0 := now.blank 0 (by decide)
  have z1 := now.blank 1 (by decide)
  have a0 : tempAt 0 = 12856720#64 := rfl
  have a1 : tempAt 1 = 12856728#64 := rfl
  have ob : seedHeaderRun.res.obligs s := by
    simp only [Result.obligs,seedHeaderRun.res,Oblig.all]
  have io : SpanIO .stream u 0 := ⟨rfl,rfl,rfl,rfl⟩
  have cr : u.getReg .x12 = wireWord h 1 := by
    change s.getMem (tempAt 1) ||| (s.getReg .x13 ||| s.getReg .x10) = _
    rw [z1,show (0:Word)=0#64 from rfl,BitVec.zero_or,hdr.high]
  have data (q : Word) : u.getMem q =
      if q=tempAt 1 then wireWord h 1 else if q=tempAt 0 then wireWord h 0 else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,seedHeaderRun.res,memEval,Addr.eval,E.eval,BinOp.eval]
    have hh := hdr.low
    rw [BitVec.or_comm] at hh
    rw [show (40#64).toNat%64=40 from rfl,← a0,← a1,z0,z1,show (0:Word)=0#64 from rfl,
      BitVec.zero_or,BitVec.zero_or,hh,hdr.high]
  have free (q : Word) (hq : q.toNat < 12856720 ∨ 12856728 < q.toNat) : u.getMem q = s.getMem q := by
    rw [data,if_neg,if_neg]
    all_goals rw [BitVec.toNat_eq,tempNat (by decide)]; omega
  have zero (j : ℕ) (hj : 2 ≤ j) (hn : j ≤ 344) : u.getMem (tempAt j) = 0 :=
    (free _ (.inr (by rw [tempNat (by omega)];omega))).trans (now.blank _ (by omega))
  have here : u.getMem (tempAt 1) = wireWord h 1 := by rw [data,if_pos rfl]
  have init : SpanState .stream u (wireWord ss) (wireWord h 1) 0 :=
    SpanState.initial io cr here
      (fun j hj => (free _ (.inl (Span.source_lt .stream (Nat.le_of_lt hj)))).trans (input j hj))
      (fun j hj hn => zero (1+j) (by omega) (by change j ≤ 58 at hn;omega))
  refine ⟨u,symRun_sound seedHeaderRun seedHeader_at s now.pc ob,init,?_,zero,SymState.regsPreserved rfl _ _,
    fun q hq => free q (by unfold tempFrame at hq; omega)⟩
  rw [data,if_neg (show tempAt 0 ≠ tempAt 1 from by decide),if_pos rfl]

structure BodyReady (s : MachineState) (hdr : WireHeader) (ss : WireStream) (body : WireBody) : Prop where
  iter : SpanState .body s (wireWord body) (wireWord (ss ++ hdr) 59) 0
  base : s.getReg .x10 = tempBase
  prefixWords : ∀ j < 59, s.getMem (tempAt j) = wireWord (ss ++ hdr) j

theorem prepare_body {s : MachineState} {hdr : WireHeader} {ss : WireStream} {body : WireBody}
    (last : SpanState .stream s (wireWord ss) (wireWord hdr 1) 58)
    (first : s.getMem (tempAt 0) = wireWord hdr 0)
    (zero : ∀ j, 60 ≤ j → j ≤ 344 → s.getMem (tempAt j) = 0)
    (src : ∀ j < 285, s.getMem (Span.body.atWord j) = wireWord body j) :
    ∃ u, Steps signImage s 8 8 u ∧ BodyReady u hdr ss body ∧ RegsPreserved stageRegs s u ∧ u.mem = s.mem := by
  let u := prepareBodyRun.res.toState s
  obtain ⟨lastIO⟩ := last.io
  have ob : prepareBodyRun.res.obligs s := by
    simp only [Result.obligs,prepareBodyRun.res,Oblig.all]
  have io : SpanIO .body u 0 := ⟨rfl,rfl,rfl,rfl⟩
  have here : s.getMem (tempAt 59) = wireWord (ss ++ hdr) 59 := last.here.trans (stream_carry hdr ss)
  have initial := SpanState.initial io
      (show u.getReg Span.body.carry = wireWord (ss ++ hdr) 59 from here)
      (show u.getMem (tempAt Span.body.offset) = wireWord (ss ++ hdr) 59 from here)
      src (fun j hn hb => zero (59+j) (by omega) (by change j ≤ 285 at hb;omega))
  refine ⟨u,symRun_sound prepareBodyRun prepareBody_at s lastIO.pc ob,⟨initial,rfl,?_⟩,
    SymState.regsPreserved rfl _ _,rfl⟩
  intro j hj
  cases j with
  | zero => exact first.trans (wireWord_append_left ss hdr (by decide)).symm
  | succ j =>
    rw [Nat.add_comm j 1]
    change s.getMem (tempAt (1+j)) = wireWord (ss ++ hdr) (1+j)
    exact (last.done j (by omega)).trans (splice_word (m:=Span.stream) hdr ss rfl j)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def finishRegs : List Reg := spanRegs

theorem finish_assembly {s : MachineState} {h : WireHeader} {ss : WireStream} {body : WireBody}
    (hs : BodyReady s h ss body) :
    ∃ u, Steps signImage s 3135 3135 u ∧ u.pc = 0x6bc4 ∧ u.getReg .x10 = tempBase ∧
      TempWords u (assembly h ss body) ∧ RegsPreserved [.x11,.x12,.x14,.x15,.x16,.x17] s u ∧ SpanMem .body s u := by
  obtain ⟨u,hu,finish,regs,mem⟩ := blend_steps (n:=285) (by decide) hs.iter
  obtain ⟨io⟩ := finish.io
  have ptr : u.getReg .x10 = tempBase := (regs .x10 (by decide)).trans hs.base
  have allWords (j : ℕ) (hj : j ≤ 343) : u.getMem (tempAt j) = wireWord (assembly h ss body) j := by
    by_cases hpre : j<59
    · have off : (tempAt j).toNat < 12856720+8*Span.body.offset := by rw [tempNat (by omega)]; change _ < 12856720+8*59; omega
      exact ((mem _ (.inl off)).trans (hs.prefixWords _ hpre)).trans (wireWord_append_left body (ss ++ h) (by omega)).symm
    · let k := j-59
      have kBound : k < Span.body.count := by change k < 285; omega
      have hj' : Span.body.offset+k=j := by change 59+k=j; omega
      rw [← hj']
      exact (finish.done k kBound).trans (splice_word (m:=Span.body) (ss ++ h) body rfl k)
  have words : TempWords u (assembly h ss body) :=
    ⟨fun j hj => allWords j (by omega),by
      rw [allWords 343 (by decide),wireWord,BitVec.truncate_eq_setWidth,BitVec.setWidth_extractLsb'_of_le (by decide)]⟩
  exact ⟨u,hu,io.pc,ptr,words,regs,mem⟩

theorem assemble_return {s t : MachineState} {fp : Word} {h : WireHeader} {ss : WireStream} {body : WireBody}
    (room : LowerLeaf.Room fp) (deep : 12859576 < fp.toNat)
    (old : s.getReg .x2 = fp) (sp : t.getReg .x2 = adjusted fp) (link : LowerLeaf.Saved s t fp)
    (pc : t.pc = 0x6aac)
    (lo : headerLow (t.getMem nonceLoAddr) (t.getMem nonceHiAddr) = wireWord h 0)
    (hi : headerHigh (t.getMem nonceLoAddr) (t.getMem nonceHiAddr) (t.getMem counterAddr) = wireWord h 1)
    (rawStream : ∀ j < 58, t.getMem (Span.stream.atWord j) = wireWord ss j)
    (rawBody : ∀ j < 285, t.getMem (Span.body.atWord j) = wireWord body j) :
    ∃ u, Steps signImage t 6590 6590 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x2 = fp ∧ (∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r) ∧
      SignatureWords u (assembly h ss body) ∧ readBuffer u 80 SZ = assembly h ss body ∧
      (∀ q, signatureSlot q → tempFrame q → u.getMem q = t.getMem q) := by
  obtain ⟨a,ra,asys,hdr,aReg,aMem⟩ := prepare_header pc lo hi
  obtain ⟨b,rb,bsys,bReg,bMem⟩ := resetTemp_steps (n:=345) asys (by decide)
  have outside (m : Span) {j : ℕ} (hj : j ≤ m.count) : tempFrame (m.atWord j) :=
    .inl (m.source_lt hj)
  have fromA (q : Word) (hq : tempFrame q) : b.getMem q = t.getMem q :=
    (bMem q hq).trans (congrFun aMem q)
  obtain ⟨c,rc,cIter,first,zero,cReg,cMem⟩ := seed_header bsys (hdr.move bReg)
    (fun j hj => (fromA _ (outside .stream (Nat.le_of_lt hj))).trans (rawStream j hj))
  obtain ⟨d,rd,dIter,dReg,dMem⟩ := blend_steps (n:=58) (by decide) cIter
  have subFrame (m : Span) (q : Word) (hq : tempFrame q) :
      q.toNat < 12856720+8*m.offset ∨ 12856720+8*(m.offset+m.count) < q.toNat := by
    have bound := m.temp_limit
    unfold tempFrame at hq
    omega
  have fromC (q : Word) (hq : tempFrame q) : d.getMem q = t.getMem q :=
    (dMem q (subFrame .stream q hq)).trans ((cMem q hq).trans (fromA q hq))
  obtain ⟨e,re,eInit,eReg,eMem⟩ := prepare_body dIter
    (show d.getMem (tempAt 0) = wireWord h 0 from (dMem _ (.inl (by decide))).trans first)
    (fun j hlo hup =>
      (dMem _ (.inr (by rw [tempNat (by omega)]; change 12856720+8*(1+58)<_; omega))).trans (zero j (by omega) hup))
    (fun j hj => (fromC _ (outside .body (Nat.le_of_lt hj))).trans (rawBody j hj))
  obtain ⟨f,rf,fpc,fptr,fData,fReg,fMem⟩ := finish_assembly eInit
  have fromF (q : Word) (hq : tempFrame q) : f.getMem q = t.getMem q :=
    (fMem q (subFrame .body q hq)).trans ((congrFun eMem q).trans (fromC q hq))
  have fLink : LowerLeaf.Saved s f fp := by
    intro r hr
    have bound : BuildFrame.saveOffset r ≤ 104 := by cases r <;> decide
    have save := slot_nat room (d:=BuildFrame.saveOffset r) (by omega)
    exact (fromF _ (.inr (by omega))).trans (link r hr)
  have fSP : f.getReg .x2 = adjusted fp :=
    (fReg .x2 (by decide)).trans ((eReg .x2 (by decide)).trans ((dReg .x2 (by decide)).trans
      ((cReg .x2 (by decide)).trans ((bReg .x2 (by decide)).trans ((aReg .x2 (by decide)).trans sp)))))
  obtain ⟨u,ru,upc,usp,urs,udata,read,umem⟩ := pack_copy_return room old fSP fLink fpc fptr fData
  exact ⟨u,((((((ra.trans rb).trans rc).trans rd).trans re).trans rf).trans ru),upc,usp,urs,udata,read,
    fun q hq hqt => (umem q hq).trans (fromF q hqt)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


open Radix
local infixr:35 " ×ᵣ " => Radix.prod

def bodyRadix :=
  vec (2^121) 49 ×ᵣ vec (2^121) htChains ×ᵣ
  digit merkleRadix ×ᵣ digit guardRadix ×ᵣ four R_nonce ×ᵣ four authRadix ×ᵣ
  digit (THI * 2^TLO) ×ᵣ vec A 49 ×ᵣ vec A htChains ×ᵣ vec A authSlots

def headerPart (x : ParsedSig) : WireHeader := BitVec.ofNat 121 (header.pack x.1).val

def streamPart (x : ParsedSig) : WireStream := BitVec.ofNat 3667 (partitionFields x).2.1.val

def bodyPart (x : ParsedSig) : WireBody := BitVec.ofNat 18196 (bodyRadix.pack (partitionFields x).2.2).val

set_option exponentiation.threshold 30000 in
theorem bodyRadix_bound : bodyRadix.size ≤ 2^18196 := by
  have h := wire_size.1
  change (2^121*(2^3667*bodyRadix.size)) ≤ 2^21984 at h
  rw [← Nat.mul_assoc,← pow_add, show 121+3667=3788 by decide] at h
  rw [show (2:ℕ)^21984=2^3788*2^18196 from pow_add 2 3788 18196] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)

theorem appendNat {n m : ℕ} (x : BitVec n) (y : BitVec m) :
    (x ++ y).toNat = y.toNat + 2^m*x.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq,Nat.mul_comm,Nat.add_comm]

theorem header_size_pack : header.size = 2^121 := rfl
theorem stream_size_pack : 2^streamBits = 2^3667 :=
  congrArg (fun j : ℕ => 2^j) slot_counts.2.2.1

theorem layout_nat (x : ParsedSig) :
    (layout.pack x).val = (header.pack x.1).val + header.size*((partitionFields x).2.1.val +
      2^streamBits*(bodyRadix.pack (partitionFields x).2.2).val) := rfl

set_option exponentiation.threshold 30000 in
theorem assembly_encode (x : ParsedSig) : assembly (headerPart x) (streamPart x) (bodyPart x) = encode x := by
  apply BitVec.eq_of_toNat_eq
  have hH : (header.pack x.1).val < 2^121 := lt_of_lt_of_eq (header.pack x.1).isLt header_size_pack
  have hS : (partitionFields x).2.1.val < 2^3667 :=
    lt_of_lt_of_eq (partitionFields x).2.1.isLt stream_size_pack
  have hB : (bodyRadix.pack (partitionFields x).2.2).val < 2^18196 :=
    lt_of_lt_of_le (bodyRadix.pack _).isLt bodyRadix_bound
  have hEnc : (layout.pack x).val < 2^(8*SZ) := lt_of_lt_of_le (layout.pack x).isLt wire_size.1
  have aH : (headerPart x).toNat = (header.pack x.1).val := Nat.mod_eq_of_lt hH
  have aS : (streamPart x).toNat = (partitionFields x).2.1.val := Nat.mod_eq_of_lt hS
  have aB : (bodyPart x).toNat = (bodyRadix.pack (partitionFields x).2.2).val := Nat.mod_eq_of_lt hB
  have aEnc : (encode x).toNat = (layout.pack x).val := Nat.mod_eq_of_lt hEnc
  rw [assembly,appendNat,appendNat,aH,aS,aB,aEnc,layout_nat x]
  let l := (header.pack x.1).val
  let ss := (partitionFields x).2.1.val
  let b := (bodyRadix.pack (partitionFields x).2.2).val
  have core (l ss b P Q : ℕ) : l+P*ss+(Q*P)*b = l+P*(ss+Q*b) := by ring
  change l+2^121*ss+2^(3667+121)*b = l+header.size*(ss+2^streamBits*b)
  calc
    _ = l+2^121*(ss+2^3667*b) := by rw [pow_add]; exact core _ _ _ _ _
    _ = _ := congrArg₂ (fun P Q : ℕ => l+P*(ss+Q*b)) header_size_pack.symm stream_size_pack.symm

theorem assemble_encode_return {s t : MachineState} {fp : Word} {x : ParsedSig}
    (room : LowerLeaf.Room fp) (deep : 12859576 < fp.toNat)
    (old : s.getReg .x2 = fp) (sp : t.getReg .x2 = adjusted fp) (link : LowerLeaf.Saved s t fp)
    (pc : t.pc = 0x6aac)
    (lo : headerLow (t.getMem nonceLoAddr) (t.getMem nonceHiAddr) = wireWord (headerPart x) 0)
    (hi : headerHigh (t.getMem nonceLoAddr) (t.getMem nonceHiAddr) (t.getMem counterAddr) = wireWord (headerPart x) 1)
    (rawStream : ∀ j < 58, t.getMem (Span.stream.atWord j) = wireWord (streamPart x) j)
    (rawBody : ∀ j < 285, t.getMem (Span.body.atWord j) = wireWord (bodyPart x) j) :
    ∃ u, Steps signImage t 6590 6590 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x2 = fp ∧ (∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r) ∧
      SignatureWords u (encode x) ∧ readBuffer u 80 SZ = encode x ∧
      (∀ q, signatureSlot q → tempFrame q → u.getMem q = t.getMem q) := by
  rw [← assembly_encode x]
  exact assemble_return room deep old sp link pc lo hi rawStream rawBody

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


abbrev WireNonce := BitVec 97
abbrev SaltBits := BitVec 95
abbrev ScanBits := BitVec 2
abbrev CtrBits := BitVec 24

def shapedNonce (rest : SaltBits) (scan : ScanBits) : WireNonce :=
  (rest.extractLsb' 24 71) ++ (scan ++ rest.extractLsb' 0 24)

def shapedHeader (rest : SaltBits) (scan : ScanBits) (ctr : CtrBits) : WireHeader :=
  ctr ++ (scan ++ rest)

theorem shapedNonce_nat (rest : SaltBits) (scan : ScanBits) :
    (shapedNonce rest scan).toNat =
      rest.toNat % 2^24 + 2^24*scan.toNat + 2^26*(rest.toNat / 2^24) := by
  have bound : rest.toNat / 2^24 < 2^71 := Nat.div_lt_of_lt_mul (by
    rw [← pow_add]
    exact rest.isLt)
  rw [shapedNonce,appendNat,appendNat,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt bound]

theorem lowNonce_shift (n : WireNonce) :
    ((wireWord n 0 >>> (2:ℕ)) ||| (wireWord n 1 <<< (62:ℕ))) = n.extractLsb' 2 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,wireWord,
    BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,Nat.mul_zero,Nat.zero_add]
  by_cases low : k<62
  · simp only [low,decide_true,Bool.not_true,Bool.false_and,Bool.or_false,
      show 2+k<64 by omega,Bool.true_and]
  · simp only [low,decide_false,Bool.not_false,Bool.true_and,show ¬2+k<64 by omega,Bool.false_and,Bool.false_or,
      show k-62<64 by omega,decide_true,Bool.true_and]
    rw [show 64*1+(k-62)=2+k by omega]

theorem headerLow_shape (rest : SaltBits) (scan : ScanBits) (ctr : CtrBits) :
    headerLow (wireWord (shapedNonce rest scan) 0) (wireWord (shapedNonce rest scan) 1) =
      wireWord (shapedHeader rest scan ctr) 0 := by
  rw [headerLow,lowNonce_shift]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have mask (i : ℕ) (hi : i < 64) : (0xffffffffff000000#64).getLsbD i = !decide (i<24) := by
    rw [show 0xffffffffff000000#64 = ~~~0xffffff#64 from rfl,BitVec.getLsbD_not]
    change (decide (i<64) && !Nat.testBit (2^24-1) i) = _
    simp only [hi,decide_true,Bool.true_and,Nat.testBit_two_pow_sub_one]
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,mask _ hk,
    wireWord,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,shapedHeader,shapedNonce,
    BitVec.getLsbD_append,Nat.mul_zero,Nat.zero_add,show k < 97 by omega,show k < 95 by omega]

  by_cases low : k < 24
  · simp only [low,decide_true,Bool.not_true,Bool.and_false,Bool.or_false,show 40+k<64 by omega,show ¬40+k<40 by omega,
      decide_false,Bool.not_false,Bool.true_and,show 40+k-40=k by omega,if_pos (show k<26 by omega),
      if_pos True.intro,hk]
  · simp only [low,decide_false,Bool.not_false,Bool.and_true,show ¬40+k<64 by omega,Bool.false_and,Bool.false_or,
      if_neg (show ¬2+k<26 by omega),show 2+k-26<71 by omega,decide_true,Bool.true_and]
    rw [show 24+(2+k-26)=k by omega]
    simp only [if_pos True.intro]

theorem headerHigh_shape (rest : SaltBits) (scan : ScanBits) (ctr : CtrBits) :
    headerHigh (wireWord (shapedNonce rest scan) 0) (wireWord (shapedNonce rest scan) 1) (ctr.setWidth 64) =
      wireWord (shapedHeader rest scan ctr) 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have mask (i : ℕ) (hi : i < 64) :
      (0x180000000#64).getLsbD i = (decide (31 ≤ i) && decide (i < 33)) := by
    rw [show 0x180000000#64 = (3#64 <<< (31:ℕ)) from rfl,BitVec.getLsbD_shiftLeft]
    change (decide (i < 64) && !decide (i < 31) && Nat.testBit (2^2-1) (i-31)) = _
    by_cases b : i<31
    · simp [hi,b,show ¬31 ≤ i by omega]
    · simp only [hi,decide_true,Bool.true_and,b,decide_false,Bool.not_false,show 31 ≤ i by omega]

      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_decide.mpr (by omega)
  simp only [headerHigh,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth,mask _ hk,wireWord,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,
    shapedNonce,shapedHeader,BitVec.getLsbD_append,Nat.mul_zero,Nat.zero_add]
  by_cases low : k < 31
  · simp only [if_pos (show 64*1+k<97 by omega),if_pos (show 64*1+k<95 by omega),
      decide_false,show ¬31 ≤ k by omega,show k<33 by omega,decide_true,Bool.not_true,Bool.false_and,
      Bool.and_false,Bool.false_or,show 2+k<64 by omega,if_neg (show ¬64*1+(2+k)<26 by omega),
      show 64*1+(2+k)-26<71 by omega,Bool.true_and]
    rw [show 24+(64*1+(2+k)-26)=64*1+k by omega]
  · have none : (shapedNonce rest scan).getLsbD (64*1+(2+k)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have highGone : ¬64*1+(2+k) < 26 := by omega
    have veryHigh : ¬64*1+(2+k)-(2+24)<71 := by omega
    by_cases mid : k<33
    · simp only [if_pos (show 64*1+k<97 by omega),if_neg (show ¬64*1+k<95 by omega),
        decide_false,show 31 ≤ k by omega,mid,decide_true,Bool.not_true,Bool.false_and,
        Bool.and_true,Bool.false_or,show k-7<64 by omega,show ¬k<7 by omega,Bool.not_false,
        show k-7<26 by omega,if_neg (show ¬k-7<24 by omega)]

      rw [show k-7-24=64*1+k-95 by omega]
      simp only [if_pos True.intro,if_neg highGone,veryHigh,decide_false,Bool.false_and,Bool.true_and,Bool.or_false,
        Bool.and_false]
    · simp only [if_neg (show ¬64*1+k<97 by omega),mid,decide_false,show 31 ≤ k by omega,
        decide_true,Bool.not_false,Bool.true_and,Bool.and_false,Bool.or_false]
      rw [show k-33=64*1+k-97 by omega]
      simp only [show 64*1+k-97<64 by omega,decide_true,Bool.true_and,if_neg highGone,veryHigh,decide_false,
        Bool.false_and,Bool.and_false,Bool.or_false]

def noncePart (x : ParsedSig) : WireNonce := BitVec.ofNat 97 (nonceNum (x.1.1,x.1.2.1))
def ctrPart (x : ParsedSig) : CtrBits := BitVec.ofNat 24 x.1.2.2.val

theorem nonce_shape (x : ParsedSig) :
    shapedNonce (BitVec.ofNat 95 x.1.1.val) (BitVec.ofNat 2 x.1.2.1.val) = noncePart x := by
  apply BitVec.eq_of_toNat_eq
  rw [shapedNonce_nat,noncePart,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x.1.1.val<2^95 from x.1.1.isLt),
    Nat.mod_eq_of_lt (show x.1.2.1.val<2^2 from x.1.2.1.isLt),
    Nat.mod_eq_of_lt (nonce_lt (x.1.1,x.1.2.1))]
  rfl

theorem header_shape (x : ParsedSig) :
    shapedHeader (BitVec.ofNat 95 x.1.1.val) (BitVec.ofNat 2 x.1.2.1.val) (ctrPart x) = headerPart x := by
  apply BitVec.eq_of_toNat_eq
  have h : (header.pack x.1).val<2^121 := (header.pack x.1).isLt
  rw [shapedHeader,appendNat,appendNat,ctrPart,headerPart,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show x.1.1.val<2^95 from x.1.1.isLt),
    Nat.mod_eq_of_lt (show x.1.2.1.val<2^2 from x.1.2.1.isLt),Nat.mod_eq_of_lt x.1.2.2.isLt,Nat.mod_eq_of_lt h]
  change x.1.1.val+2^95*x.1.2.1.val+2^(2+95)*x.1.2.2.val =
    x.1.1.val+2^95*(x.1.2.1.val+2^2*x.1.2.2.val)
  ring

theorem headerLow_part (x : ParsedSig) :
    headerLow (wireWord (noncePart x) 0) (wireWord (noncePart x) 1) = wireWord (headerPart x) 0 := by
  simpa only [nonce_shape,header_shape] using
    (headerLow_shape (BitVec.ofNat 95 x.1.1.val) (BitVec.ofNat 2 x.1.2.1.val) (ctrPart x))

theorem headerHigh_part (x : ParsedSig) :
    headerHigh (wireWord (noncePart x) 0) (wireWord (noncePart x) 1) ((ctrPart x).setWidth 64) =
      wireWord (headerPart x) 1 := by
  simpa only [nonce_shape,header_shape] using
    (headerHigh_shape (BitVec.ofNat 95 x.1.1.val) (BitVec.ofNat 2 x.1.2.1.val) (ctrPart x))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 3 instructions, 3 ordinary cycles. -/
def initMulCode : List (BitVec 32) := [
  0x00000c93#32, 0x00078b93#32, 0x00070c13#32]

shrincs_block initMulRun := symRun {noAlias := true} initMulCode 0x6998#64 3

theorem initMul_at : CodeAt signImage 0x6998#64 initMulCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 16 ordinary cycles. -/
def mulCellCode : List (BitVec 32) := [
  0x000bbd03#32, 0x035d3db3#32, 0x035d0d33#32, 0x019d00b3#32, 0x01a0bcb3#32,
  0x019d8cb3#32, 0x001c3023#32, 0x008c0c13#32, 0x008b8b93#32, 0xfd0c1ee3#32]

shrincs_block mulCellRun := symRun {noAlias := true} mulCellCode 0x69a4#64 10

theorem mulCell_at : CodeAt signImage 0x69a4#64 mulCellCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def limbBase : ℕ := 2^64

def limbValue (xs : ℕ → Word) : ℕ → ℕ
  | 0 => 0
  | i+1 => limbValue xs i + limbBase^i*(xs i).toNat

theorem limbValue_lt (xs : ℕ → Word) (i : ℕ) : limbValue xs i < limbBase^i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [limbValue,pow_succ]
    have hlt : (xs i).toNat+1 ≤ limbBase := (xs i).isLt
    calc
      _ < limbBase^i + limbBase^i*(xs i).toNat := Nat.add_lt_add_right ih _
      _ = limbBase^i*((xs i).toNat+1) := by ring
      _ ≤ limbBase^i*limbBase := Nat.mul_le_mul_left _ hlt

def wordMul (x a c : Word) : Word := x*a+c
def mulCarry (x a c : Word) : Word := rv64_mulhu x a + (if (wordMul x a c).ult (x*a) then 1 else 0)

theorem wordMul_toNat (x a c : Word) :
    (wordMul x a c).toNat = (x.toNat*a.toNat+c.toNat)%limbBase := by
  simp only [wordMul,BitVec.toNat_add,BitVec.toNat_mul,limbBase]
  rw [Nat.mod_add_mod]

theorem wordMul_carry (x a c : Word) (hc : c.toNat ≤ a.toNat) :
    (mulCarry x a c).toNat = (x.toNat*a.toNat+c.toNat)/limbBase ∧
      (mulCarry x a c).toNat ≤ a.toNat := by
  have split (n d : ℕ) : (n+d)/limbBase = n/limbBase+(n%limbBase+d)/limbBase := by
    conv_lhs => rw [← Nat.mod_add_div n limbBase,add_right_comm,Nat.add_mul_div_left _ _ (by decide)]
    omega
  have hmul := Nat.mul_le_mul_right a.toNat (show x.toNat+1 ≤ limbBase from x.isLt)
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have sumLe : x.toNat*a.toNat+c.toNat ≤ limbBase*a.toNat := by omega
  have quotientLe : (x.toNat*a.toNat+c.toNat)/limbBase ≤ a.toNat := Nat.div_le_of_le_mul sumLe
  have aLt : a.toNat < limbBase := a.isLt
  have cLt : c.toNat < limbBase := c.isLt
  have modLt : x.toNat*a.toNat%limbBase < limbBase := Nat.mod_lt _ (by decide)
  have carryBool : (if (wordMul x a c).ult (x*a) then (1:Word) else 0).toNat =
      (x.toNat*a.toNat%limbBase+c.toNat)/limbBase := by
    simp only [BitVec.ult_eq_decide,wordMul_toNat,BitVec.toNat_mul]
    rw [← show limbBase=2^64 from rfl,← Nat.mod_add_mod]
    by_cases h : x.toNat*a.toNat%limbBase+c.toNat < limbBase
    · rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
      have no : ¬x.toNat*a.toNat%limbBase+c.toNat < x.toNat*a.toNat%limbBase := by omega
      simp [no]
    · have e : (x.toNat*a.toNat%limbBase+c.toNat)%limbBase =
          x.toNat*a.toNat%limbBase+c.toNat-limbBase := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      have yes : x.toNat*a.toNat%limbBase+c.toNat-limbBase < x.toNat*a.toNat%limbBase := by omega
      have one : (x.toNat*a.toNat%limbBase+c.toNat)/limbBase = 1 := by
        change (x.toNat*a.toNat%18446744073709551616+c.toNat)/18446744073709551616 = 1
        change x.toNat*a.toNat%18446744073709551616 < 18446744073709551616 at modLt
        change c.toNat < 18446744073709551616 at cLt
        change ¬x.toNat*a.toNat%18446744073709551616+c.toNat < 18446744073709551616 at h
        omega
      simp [e,yes,one]
  have exactNat : (mulCarry x a c).toNat = (x.toNat*a.toNat+c.toNat)/limbBase := by
    rw [mulCarry,BitVec.toNat_add,CarryWord.mulhu_toNat,carryBool,← show limbBase=2^64 from rfl,
      ← split,Nat.mod_eq_of_lt (lt_of_le_of_lt quotientLe aLt)]
  exact ⟨exactNat,exactNat ▸ quotientLe⟩

theorem wordMul_exact (x a c : Word) (hc : c.toNat ≤ a.toNat) :
    (wordMul x a c).toNat + limbBase*(mulCarry x a c).toNat = x.toNat*a.toNat+c.toNat := by
  rw [wordMul_toNat,(wordMul_carry x a c hc).1,Nat.mod_add_div]

def accumAt (j : ℕ) : Word := Routing.cell accumBase j

theorem accumRoom : Routing.room accumBase 350 := by unfold Routing.room accumBase; decide

theorem accumNat {j : ℕ} (hj : j ≤ 350) : (accumAt j).toNat = 12853424+8*j :=
  Routing.cell_nat accumRoom hj

structure MulCursor (s : MachineState) (xs ys : ℕ → Word) (a c : Word) (i : ℕ) : Prop where
  pc : s.pc = if i=345 then 0x69cc else 0x69a4
  src : s.getReg .x23 = accumAt i
  dst : s.getReg .x24 = tempAt i
  stop : s.getReg .x16 = tempAt 345
  factor : s.getReg .x21 = a
  carry : s.getReg .x25 = c
  bound : c.toNat ≤ a.toNat
  read : ∀ j < 345, s.getMem (accumAt j) = xs j
  done : ∀ j < i, s.getMem (tempAt j) = ys j
  exactProduct : limbValue xs i * a.toNat = limbValue ys i + limbBase^i*c.toNat

def mulRegs : List Reg := [.x1,.x23,.x24,.x25,.x26,.x27]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem mulCell_step {s : MachineState} {xs ys : ℕ → Word} {a c : Word} {i : ℕ}
    (hi : i < 345) (h : MulCursor s xs ys a c i) :
    ∃ u, Steps signImage s 10 16 u ∧
      MulCursor u xs (fun j => if j=i then wordMul (xs i) a c else ys j) a (mulCarry (xs i) a c) (i+1) ∧
      RegsPreserved mulRegs s u ∧ (∀ q, q ≠ tempAt i → u.getMem q = s.getMem q) := by
  let u := mulCellRun.res.toState s
  have av : accessValid (accumAt i) 8 = true := Routing.cell_valid accumRoom (by omega)
  have wr : accessValid (tempAt i) 8 = true := Routing.cell_valid tmpRoom hi
  have ob : mulCellRun.res.obligs s := by
    simp only [Result.obligs,mulCellRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.src,h.dst,av,wr,and_self]
  have eq : s.getReg .x24+8#64 = s.getReg .x16 ↔ i+1=345 := by
    rw [h.dst,h.stop,tempAt,Routing.cell_next]
    change tempAt (i+1) = tempAt 345 ↔ _
    rw [BitVec.toNat_eq,tempNat (by omega),tempNat (by decide)]
    omega
  have pc : u.pc = if i+1=345 then 0x69cc else 0x69a4 := by
    simp only [u,Result.toState,SymState.toState_pc,mulCellRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,eq,ite_not]
    split <;> rfl
  have src : u.getReg .x23 = accumAt (i+1) := by
    change s.getReg .x23+8#64 = _
    rw [h.src,accumAt,Routing.cell_next]
    rfl
  have dst : u.getReg .x24 = tempAt (i+1) := by
    change s.getReg .x24+8#64 = _
    rw [h.dst,tempAt,Routing.cell_next]
    rfl
  have carry : u.getReg .x25 = mulCarry (xs i) a c := by
    simp only [u,Result.toState,SymState.toState_getReg,mulCellRun.res,RegFile.get,E.eval,BinOp.eval,h.src,h.factor,h.carry,h.read _ hi,mulCarry,wordMul]
  have data (q : Word) : u.getMem q = if q=tempAt i then wordMul (xs i) a c else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,mulCellRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.src,h.dst,h.factor,h.carry,h.read _ hi,wordMul]
  have frame (q : Word) (hq : q ≠ tempAt i) : u.getMem q = s.getMem q := by rw [data,if_neg hq]
  have changed (j : ℕ) (hj : j ≤ i) :
      limbValue (fun k => if k=i then wordMul (xs i) a c else ys k) j = limbValue ys j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [limbValue,limbValue,ih (by omega),if_neg (by omega)]
  refine ⟨u,symRun_sound mulCellRun mulCell_at s (h.pc.trans (if_neg hi.ne)) ob,
    ⟨pc,src,dst,h.stop,h.factor,carry,(wordMul_carry _ _ _ h.bound).2,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,frame⟩
  · intro j hj
    have different : accumAt j ≠ tempAt i := by
      rw [ne_eq,BitVec.toNat_eq,accumNat (by omega),tempNat (by omega)]
      omega
    exact (frame _ different).trans (h.read j hj)
  · intro j hj
    by_cases he : j=i
    · subst j
      rw [data,if_pos rfl,if_pos rfl]
    · rw [data,if_neg (show tempAt j ≠ tempAt i from Routing.cell_ne tmpRoom (by omega) (by omega) he),
        if_neg he]
      exact h.done j (by omega)
  · rw [limbValue,limbValue,changed i (by omega),if_pos rfl,pow_succ,add_mul,h.exactProduct]
    calc
      limbValue ys i + limbBase^i*c.toNat + limbBase^i*(xs i).toNat*a.toNat =
          limbValue ys i + limbBase^i*((xs i).toNat*a.toNat+c.toNat) := by ring
      _ = limbValue ys i + limbBase^i*((wordMul (xs i) a c).toNat+limbBase*(mulCarry (xs i) a c).toNat) := by
        rw [wordMul_exact _ _ _ h.bound]
      _ = limbValue ys i + limbBase^i*(wordMul (xs i) a c).toNat +
          (limbBase^i*limbBase)*(mulCarry (xs i) a c).toNat := by ring

def MulFrame (s u : MachineState) (i n : ℕ) : Prop :=
  ∀ q, q.toNat < 12856720+8*i ∨ 12856720+8*(i+n) ≤ q.toNat → u.getMem q = s.getMem q

theorem mul_cells {s : MachineState} {xs ys : ℕ → Word} {a c : Word} {i n : ℕ}
    (hn : i+n ≤ 345) (h : MulCursor s xs ys a c i) :
    ∃ u out carry, Steps signImage s (10*n) (16*n) u ∧ MulCursor u xs out a carry (i+n) ∧
      RegsPreserved mulRegs s u ∧ MulFrame s u i n := by
  induction n generalizing s ys c i with
  | zero => exact ⟨s,ys,c,Steps.refl s,h,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,hv,hvSt,hvReg,hvMem⟩ := mulCell_step (by omega : i < 345) h
    obtain ⟨u,out,carry,hu,huSt,huReg,huMem⟩ := ih (by omega) hvSt
    rw [show 10*(n+1)=10+10*n by omega,show 16*(n+1)=16+16*n by omega,
      show i+(n+1)=i+1+n by omega]
    exact ⟨u,out,carry,hv.trans hu,huSt,hvReg.trans huReg (fun _ h => h) (fun _ h => h),
      fun q hq => (huMem q (by omega)).trans (hvMem q (by rw [ne_eq,BitVec.toNat_eq,tempNat (by omega)];omega))⟩

theorem multiply_limbs {s : MachineState} {xs : ℕ → Word} {a : Word}
    (pc : s.pc = 0x6998) (src : s.getReg .x15 = accumBase) (dst : s.getReg .x14 = tempBase)
    (stop : s.getReg .x16 = tempAt 345) (factor : s.getReg .x21 = a)
    (data : ∀ j < 345, s.getMem (accumAt j) = xs j) :
    ∃ u out, Steps signImage s 3453 5523 u ∧ u.pc = 0x69cc ∧
      (∀ j < 345, u.getMem (tempAt j) = out j) ∧
      limbValue out 345 = (limbValue xs 345 * a.toNat) % limbBase^345 ∧
      RegsPreserved mulRegs s u ∧ MulFrame s u 0 345 := by
  let v := initMulRun.res.toState s
  have h0 : MulCursor v xs (fun _ => 0#64) a (0#64) 0 :=
    ⟨rfl,src.trans (by simp [accumAt,Routing.cell]),dst.trans (by simp [tempAt,Routing.cell]),
      stop,factor,rfl,Nat.zero_le _,data,fun _ h => (Nat.not_lt_zero _ h).elim,by simp [limbValue]⟩
  obtain ⟨u,out,c,hu,hf,regs,frame⟩ := mul_cells (n:=345) (by decide) h0
  refine ⟨u,out,(symRun_sound initMulRun initMul_at s pc trivial).trans hu,hf.pc,hf.done,?_,
    (SymState.regsPreserved rfl _ _).trans regs (fun _ h => h) (fun _ h => h),frame⟩
  rw [hf.exactProduct,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (limbValue_lt _ _)]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 8 instructions, 8 ordinary cycles. -/
def beginShiftCode : List (BitVec 32) := [
  0x00000a93#32, 0x006b5b93#32, 0x03fb7b13#32, 0x41688c33#32, 0x003b9c93#32,
  0x41970cb3#32, 0x00078d13#32, 0x0240006f#32]

shrincs_block beginShiftRun := symRun {noAlias := true} beginShiftCode 0x69cc#64 8

theorem beginShift_at : CodeAt signImage 0x69cc#64 beginShiftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def shiftGuardCode : List (BitVec 32) := [
  0x00000d93#32, 0xff7ae4e3#32]

shrincs_block shiftGuardRun := symRun {noAlias := true} shiftGuardCode 0x6a0c#64 2

theorem shiftGuard_at : CodeAt signImage 0x6a0c#64 shiftGuardCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def shiftIsZeroCode : List (BitVec 32) := [
  0xfc0b0ce3#32]

shrincs_block shiftIsZeroRun := symRun {noAlias := true} shiftIsZeroCode 0x6a14#64 1

theorem shiftIsZero_at : CodeAt signImage 0x6a14#64 shiftIsZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def shiftAtFirstCode : List (BitVec 32) := [
  0xfd5bfae3#32]

shrincs_block shiftAtFirstRun := symRun {noAlias := true} shiftAtFirstCode 0x6a18#64 1

theorem shiftAtFirst_at : CodeAt signImage 0x6a18#64 shiftAtFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def shiftPreviousCode : List (BitVec 32) := [
  0xff8cbd83#32, 0x018dddb3#32, 0xfc9ff06f#32]

shrincs_block shiftPreviousRun := symRun {noAlias := true} shiftPreviousCode 0x6a1c#64 3

theorem shiftPrevious_at : CodeAt signImage 0x6a1c#64 shiftPreviousCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def shiftWriteCode : List (BitVec 32) := [
  0x000cb083#32, 0x016090b3#32, 0x001dedb3#32, 0x01bd3023#32, 0x001a8a93#32,
  0x008d0d13#32, 0x008c8c93#32, 0x025a8063#32]

shrincs_block shiftWriteRun := symRun {noAlias := true} shiftWriteCode 0x69ec#64 8

theorem shiftWrite_at : CodeAt signImage 0x69ec#64 shiftWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def shiftWriteEmptyCode : List (BitVec 32) := [
  0x01bd3023#32, 0x001a8a93#32, 0x008d0d13#32, 0x008c8c93#32, 0x025a8063#32]

shrincs_block shiftWriteEmptyRun := symRun {noAlias := true} shiftWriteEmptyCode 0x69f8#64 5

theorem shiftWriteEmpty_at : CodeAt signImage 0x69f8#64 shiftWriteEmptyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def shiftOffset (b : ℕ) : Word := BitVec.ofNat 64 (8*(b/64))

def shiftSource (b i : ℕ) : Word := tempAt i-shiftOffset b

theorem shiftSource_valid {b i : ℕ} (lo : b/64 ≤ i) :
    shiftSource b i = tempAt (i-b/64) := by
  symm
  apply (BitVec.eq_sub_iff_add_eq).2
  unfold tempAt Routing.cell shiftOffset
  rw [add_assoc,← BitVec.ofNat_add,← Nat.mul_add,Nat.sub_add_cancel lo]

theorem shiftSource_next (b i : ℕ) : shiftSource b i + 8#64 = shiftSource b (i+1) := by
  unfold shiftSource tempAt
  rw [← Routing.cell_next,sub_add_eq_add_sub]

theorem shiftSource_prev {b i : ℕ} (lo : b/64 < i) :
    shiftSource b i + 18446744073709551608#64 = tempAt (i-b/64-1) := by
  rw [shiftSource_valid (Nat.le_of_lt lo)]
  change tempAt (i-b/64)+(-8#64)=_
  rw [show i-b/64=(i-b/64-1)+1 by omega, tempAt,← Routing.cell_next,add_assoc]
  simp [tempAt]

def shiftUpper (b : ℕ) (xs : ℕ → Word) (i : ℕ) : Word :=
  if i≤b/64 ∨ b%64=0 then 0#64 else xs (i-b/64-1) >>> (64-b%64)

def shiftLimb (b : ℕ) (xs : ℕ → Word) (i : ℕ) : Word :=
  if i<b/64 then 0#64 else shiftUpper b xs i ||| (xs (i-b/64) <<< (b%64))

structure ShiftArgs (s : MachineState) (b i : ℕ) : Prop where
  index : s.getReg .x21 = BitVec.ofNat 64 i
  offset : s.getReg .x23 = BitVec.ofNat 64 (b/64)
  shift : s.getReg .x22 = BitVec.ofNat 64 (b%64)
  reverse : s.getReg .x24 = BitVec.ofNat 64 (64-b%64)
  src : s.getReg .x25 = shiftSource b i
  dst : s.getReg .x26 = accumAt i
  stop : s.getReg .x5 = 345

theorem ShiftArgs.keep {s u : MachineState} {b i : ℕ} (h : ShiftArgs s b i)
    (reg : RegsPreserved [.x27] s u) : ShiftArgs u b i :=
  ⟨(reg .x21 (by decide)).trans h.index,(reg .x23 (by decide)).trans h.offset,
    (reg .x22 (by decide)).trans h.shift,(reg .x24 (by decide)).trans h.reverse,
    (reg .x25 (by decide)).trans h.src,(reg .x26 (by decide)).trans h.dst,
    (reg .x5 (by decide)).trans h.stop⟩

theorem shift_nat (b : ℕ) : (BitVec.ofNat 64 (b%64)).toNat % 64 = b%64 := by
  have h := Nat.mod_lt b (by decide : 0<64)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b%64 < 2^64 by omega),Nat.mod_eq_of_lt h]

theorem shift_rev_nat {b : ℕ} (ne : b%64 ≠ 0) :
    (BitVec.ofNat 64 (64-b%64)).toNat % 64 = 64-b%64 := by
  have h := Nat.mod_lt b (by decide : 0<64)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem shift_choose {s : MachineState} {b i : ℕ} {xs : ℕ → Word}
    (hb : b ≤ 121) (hi : i < 345) (pc : s.pc = 0x6a0c) (h : ShiftArgs s b i)
    (data : ∀ j < 345, s.getMem (tempAt j) = xs j) :
    ∃ u k, Steps signImage s k k u ∧ k≤7 ∧
      u.pc = (if i<b/64 then 0x69f8 else 0x69ec) ∧
      u.getReg .x27 = shiftUpper b xs i ∧ RegsPreserved [.x27] s u ∧ u.mem = s.mem := by
  let a := shiftGuardRun.res.toState s
  have ra := symRun_sound shiftGuardRun shiftGuard_at s pc (by trivial)
  have aReg : RegsPreserved [.x27] s a := SymState.regsPreserved rfl _ _
  have guard : (s.getReg .x21).ult (s.getReg .x23) = true ↔ i<b/64 := by
    rw [h.index,h.offset,BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have aPC : a.pc = (if i<b/64 then 0x69f8 else 0x6a14) := by
    simp only [a,Result.toState,SymState.toState_pc,shiftGuardRun.res,E.eval,CmpOp.eval,guard]
    split <;> rfl
  have zeroA : a.getReg .x27 = 0#64 := rfl
  by_cases lo : i<b/64
  · exact ⟨a,2,ra,by decide,by rw [aPC,if_pos lo,if_pos lo],by
      rw [zeroA,shiftUpper,if_pos (.inl (by omega))],aReg,rfl⟩
  let t := shiftIsZeroRun.res.toState a
  have rt := symRun_sound shiftIsZeroRun shiftIsZero_at a (aPC.trans (if_neg lo)) (by trivial)
  have tReg : RegsPreserved [.x27] a t := SymState.regsPreserved rfl _ _
  have az : a.getReg .x22 = 0#64 ↔ b%64=0 := by
    rw [(h.keep aReg).shift,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have tPC : t.pc = if b%64=0 then 0x69ec else 0x6a18 := by
    simp only [t,Result.toState,SymState.toState_pc,shiftIsZeroRun.res,E.eval,CmpOp.eval,beq_iff_eq,az]
    split <;> rfl
  have regsT := aReg.trans tReg (fun _ h => h) (fun _ h => h)
  have zeroT : t.getReg .x27 = 0#64 := zeroA
  by_cases zr : b%64=0
  · exact ⟨t,3,ra.trans rt,by decide,by rw [tPC,if_pos zr,if_neg lo],by
      rw [zeroT,shiftUpper,if_pos (.inr zr)],regsT,rfl⟩
  let v := shiftAtFirstRun.res.toState t
  have rv := symRun_sound shiftAtFirstRun shiftAtFirst_at t (tPC.trans (if_neg zr)) (by trivial)
  have vReg : RegsPreserved [.x27] t v := SymState.regsPreserved rfl _ _
  have hT := h.keep regsT
  have first : (t.getReg .x23).ult (t.getReg .x21) = false ↔ i≤b/64 := by
    rw [hT.index,hT.offset,BitVec.ult_eq_decide,decide_eq_false_iff_not,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have vPC : v.pc = if i≤b/64 then 0x69ec else 0x6a1c := by
    simp only [v,Result.toState,SymState.toState_pc,shiftAtFirstRun.res,E.eval,CmpOp.eval,
      ]
    by_cases yes : i≤b/64
    · rw [first.mpr yes,if_pos yes]
      rfl
    · have tru : (t.getReg .x23).ult (t.getReg .x21)=true := by
        cases he : (t.getReg .x23).ult (t.getReg .x21)
        · exact (yes (first.mp he)).elim
        · rfl
      rw [tru,if_neg yes]
      rfl
  have regsV := regsT.trans vReg (fun _ h => h) (fun _ h => h)
  have zeroV : v.getReg .x27 = 0#64 := zeroT
  by_cases equal : i≤b/64
  · exact ⟨v,4,(ra.trans rt).trans rv,by decide,by rw [vPC,if_pos equal,if_neg lo],by
      rw [zeroV,shiftUpper,if_pos (.inl equal)],regsV,rfl⟩
  let u := shiftPreviousRun.res.toState v
  have hV := h.keep regsV
  have hp : v.getReg .x25 + 18446744073709551608#64 = tempAt (i-b/64-1) :=
    congrArg (fun w : Word => w+18446744073709551608#64) hV.src |>.trans (shiftSource_prev (by omega))
  have av : accessValid (tempAt (i-b/64-1)) 8 = true := Routing.cell_valid tmpRoom (by omega)
  have ob : shiftPreviousRun.res.obligs v := by
    simp only [Result.obligs,shiftPreviousRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hp,av]
  have ru := symRun_sound shiftPreviousRun shiftPrevious_at v (vPC.trans (if_neg equal)) ob
  have uReg : RegsPreserved [.x27] v u := SymState.regsPreserved rfl _ _
  refine ⟨u,7,((ra.trans rt).trans rv).trans ru,by decide,by rw [if_neg lo];rfl,?_,
    regsV.trans uReg (fun _ h => h) (fun _ h => h),rfl⟩
  change v.getMem (v.getReg .x25+18446744073709551608#64) >>> ((v.getReg .x24).toNat%64) = _
  rw [hp,hV.reverse,shift_rev_nat zr,show v.getMem (tempAt (i-b/64-1))=xs (i-b/64-1) from data _ (by omega),
    shiftUpper,if_neg (by omega)]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def shiftRegs : List Reg := [.x1,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure ShiftWriteEffect (s u : MachineState) (b i : ℕ) (v : Word) : Prop where
  pc : u.pc = if i+1=345 then 0x6a28 else 0x6a0c
  args : ShiftArgs u b (i+1)
  mem : ∀ q, u.getMem q = if q=accumAt i then v else s.getMem q
  regs : RegsPreserved shiftRegs s u

theorem shiftEnd {s : MachineState} {b i : ℕ} (hi : i < 345) (h : ShiftArgs s b i) :
    s.getReg .x21+1#64 = s.getReg .x5 ↔ i+1=345 := by
  rw [h.index,h.stop,← BitVec.ofNat_add,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem shiftWrite_lt {s : MachineState} {b i : ℕ} {xs : ℕ → Word}
    (hi : i<345) (lt : i<b/64) (pc : s.pc = 0x69f8) (h : ShiftArgs s b i)
    (prev : s.getReg .x27 = shiftUpper b xs i) :
    ∃ u, Steps signImage s 5 5 u ∧ ShiftWriteEffect s u b i (shiftLimb b xs i) := by
  let u := shiftWriteEmptyRun.res.toState s
  have valid : accessValid (accumAt i) 8 = true := Routing.cell_valid accumRoom (by omega)
  have ob : shiftWriteEmptyRun.res.obligs s := by
    simp only [Result.obligs,shiftWriteEmptyRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.dst,valid]
  have upc : u.pc = if i+1=345 then 0x6a28 else 0x6a0c := by
    simp only [u,Result.toState,SymState.toState_pc,shiftWriteEmptyRun.res,E.eval,BinOp.eval,CmpOp.eval,
      beq_iff_eq,shiftEnd hi h]
    split <;> rfl
  have ind : u.getReg .x21 = BitVec.ofNat 64 (i+1) := by
    change s.getReg .x21+1#64 = _
    rw [h.index,← BitVec.ofNat_add]
  have src : u.getReg .x25 = shiftSource b (i+1) := by
    change s.getReg .x25+8#64 = _
    rw [h.src,shiftSource_next]
  have dst : u.getReg .x26 = accumAt (i+1) := by
    change s.getReg .x26+8#64 = _
    rw [h.dst,accumAt,Routing.cell_next]
    rfl
  have zero : s.getReg .x27 = shiftLimb b xs i := by
    rw [prev,shiftUpper,if_pos (.inl (by omega)),shiftLimb,if_pos lt]
  refine ⟨u,symRun_sound shiftWriteEmptyRun shiftWriteEmpty_at s pc ob,
    ⟨upc,⟨ind,h.offset,h.shift,h.reverse,src,dst,h.stop⟩,?_,SymState.regsPreserved rfl _ _⟩⟩
  intro q
  simp only [u,Result.toState,SymState.toState_getMem,shiftWriteEmptyRun.res,memEval,Addr.eval,E.eval, h.dst,
    show 0#64=(0:Word) from rfl,add_zero,zero]

theorem shiftWrite_le {s : MachineState} {b i : ℕ} {xs : ℕ → Word}
    (hi : i<345) (geIndex : b / 64 ≤ i) (pc : s.pc = 0x69ec) (h : ShiftArgs s b i)
    (prev : s.getReg .x27 = shiftUpper b xs i) (data : ∀ j < 345, s.getMem (tempAt j) = xs j) :
    ∃ u, Steps signImage s 8 8 u ∧ ShiftWriteEffect s u b i (shiftLimb b xs i) := by
  let u := shiftWriteRun.res.toState s
  have valid : accessValid (accumAt i) 8 = true := Routing.cell_valid accumRoom (by omega)
  have hs := h.src.trans (shiftSource_valid geIndex)
  have rd : accessValid (tempAt (i-b/64)) 8 = true := Routing.cell_valid tmpRoom (by omega)
  have ob : shiftWriteRun.res.obligs s := by
    simp only [Result.obligs,shiftWriteRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.dst,hs,valid,rd,and_self]
  have upc : u.pc = if i+1=345 then 0x6a28 else 0x6a0c := by
    simp only [u,Result.toState,SymState.toState_pc,shiftWriteRun.res,E.eval,BinOp.eval,CmpOp.eval,
      beq_iff_eq,shiftEnd hi h]
    split <;> rfl
  have ind : u.getReg .x21 = BitVec.ofNat 64 (i+1) := by
    change s.getReg .x21+1#64 = _
    rw [h.index,← BitVec.ofNat_add]
  have src : u.getReg .x25 = shiftSource b (i+1) := by
    change s.getReg .x25+8#64 = _
    rw [h.src,shiftSource_next]
  have dst : u.getReg .x26 = accumAt (i+1) := by
    change s.getReg .x26+8#64 = _
    rw [h.dst,accumAt,Routing.cell_next]
    rfl
  refine ⟨u,symRun_sound shiftWriteRun shiftWrite_at s pc ob,
    ⟨upc,⟨ind,h.offset,h.shift,h.reverse,src,dst,h.stop⟩,?_,SymState.regsPreserved rfl _ _⟩⟩
  intro q
  simp only [u,Result.toState,SymState.toState_getMem,shiftWriteRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    show 0#64=(0:Word) from rfl,add_zero,h.dst,hs,prev,h.shift,shift_nat,data _ (by omega : i-b/64<345),
    shiftLimb,if_neg (Nat.not_lt.mpr geIndex)]

structure ShiftCursor (s : MachineState) (b i : ℕ) (xs : ℕ → Word) : Prop where
  pc : s.pc = if i=345 then 0x6a28 else 0x6a0c
  args : ShiftArgs s b i
  data : ∀ j < 345, s.getMem (tempAt j) = xs j
  done : ∀ j < i, s.getMem (accumAt j) = shiftLimb b xs j

theorem shift_step {s : MachineState} {b i : ℕ} {xs : ℕ → Word}
    (hb : b≤121) (hi : i<345) (h : ShiftCursor s b i xs) :
    ∃ u k, Steps signImage s k k u ∧ k≤15 ∧ ShiftCursor u b (i+1) xs ∧
      RegsPreserved shiftRegs s u ∧ (∀ q, q ≠ accumAt i → u.getMem q=s.getMem q) := by
  obtain ⟨v,k,hv,bk,pv,prev,rv,mem⟩ := shift_choose hb hi (h.pc.trans (if_neg hi.ne)) h.args h.data
  have next : ∃ w z, Steps signImage v z z w ∧ z≤8 ∧ ShiftWriteEffect v w b i (shiftLimb b xs i) := by
    by_cases lo : i<b/64
    · obtain ⟨w,run,eff⟩ := shiftWrite_lt hi lo (pv.trans (if_pos lo)) (h.args.keep rv) prev
      exact ⟨w,5,run,by decide,eff⟩
    · obtain ⟨w,run,eff⟩ := shiftWrite_le hi (Nat.le_of_not_gt lo) (pv.trans (if_neg lo)) (h.args.keep rv)
        prev (fun _ hj => (congrFun mem _).trans (h.data _ hj))
      exact ⟨w,8,run,by decide,eff⟩
  obtain ⟨u,z,hu,bz,eff⟩ := next
  have frame (q : Word) (hq : q ≠ accumAt i) : u.getMem q = s.getMem q := by
    rw [eff.mem,if_neg hq]
    exact congrFun mem q
  refine ⟨u,k+z,hv.trans hu,by omega,⟨eff.pc,eff.args,?_,?_⟩,
    fun r hr => (eff.regs r hr).trans (rv r (fun e => hr (by simp only [shiftRegs,List.mem_cons] at *;tauto))),frame⟩
  · intro j hj
    have ne : tempAt j ≠ accumAt i := by rw [ne_eq,BitVec.toNat_eq,tempNat (by omega),accumNat (by omega)];omega
    exact (frame _ ne).trans (h.data j hj)
  · intro j hj
    by_cases he : j=i
    · subst j
      rw [eff.mem,if_pos rfl]
    · exact (frame _ (Routing.cell_ne accumRoom (by omega) (by omega) he)).trans (h.done j (by omega))

def ShiftFrame (s u : MachineState) (i n : ℕ) : Prop :=
  ∀ q, q.toNat < 12853424+8*i ∨ 12853424+8*(i+n) ≤ q.toNat → u.getMem q = s.getMem q

theorem shift_steps {s : MachineState} {b i n : ℕ} {xs : ℕ → Word}
    (hb : b≤121) (hn : i+n≤345) (h : ShiftCursor s b i xs) :
    ∃ u k, Steps signImage s k k u ∧ k≤15*n ∧ ShiftCursor u b (i+n) xs ∧
      RegsPreserved shiftRegs s u ∧ ShiftFrame s u i n := by
  induction n generalizing s i with
  | zero => exact ⟨s,0,Steps.refl s,by simp,h,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,k,hv,hk,hvv,hvReg,hvm⟩ := shift_step hb (by omega : i<345) h
    obtain ⟨u,z,hu,hz,huu,huReg,hum⟩ := ih (by omega) hvv
    refine ⟨u,k+z,hv.trans hu,by omega,(show i+(n+1)=i+1+n by omega) ▸ huu,
      hvReg.trans huReg (fun _ h => h) (fun _ h => h),?_⟩
    intro q hq
    exact (hum q (by omega)).trans (hvm q (by rw [ne_eq,BitVec.toNat_eq,accumNat (by omega)];omega))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem limbValue_wireWord {n : ℕ} (x : BitVec n) (j : ℕ) :
    limbValue (wireWord x) j = x.toNat % limbBase^j := by
  induction j with
  | zero => simp only [limbValue,pow_zero,Nat.mod_one]
  | succ j ih =>
    rw [limbValue,ih,Nat.mod_pow_succ,wireWord,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
      limbBase,← pow_mul]

theorem limbValue_agree {xs ys : ℕ→Word} (n : ℕ) (eq : ∀ j<n, xs j=ys j) :
    limbValue xs n = limbValue ys n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [limbValue,limbValue,eq n (by omega),ih (fun j hj => eq j (by omega))]

theorem limbValue_prefix (xs : ℕ→Word) {n j : ℕ} (hj : j≤n) :
    limbValue xs n % limbBase^j = limbValue xs j := by
  induction n with
  | zero => obtain rfl : j=0 := by omega
            rfl
  | succ n ih =>
    by_cases h : j≤n
    · have e : limbBase^n=limbBase^j*limbBase^(n-j) := by rw [← pow_add,Nat.add_sub_of_le h]
      rw [limbValue,e,mul_assoc,Nat.add_mul_mod_self_left,ih h]
    · obtain rfl : j=n+1 := by omega
      exact Nat.mod_eq_of_lt (limbValue_lt xs _)

theorem limbValue_word {xs : ℕ→Word} {n j : ℕ} (hi : j<n) :
    wireWord (BitVec.ofNat (64*n) (limbValue xs n)) j = xs j := by
  apply BitVec.eq_of_toNat_eq
  rw [wireWord,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
    ← show limbBase^j=2^(64*j) from (pow_mul 2 64 j).symm,
    ← show limbBase^n=2^(64*n) from (pow_mul 2 64 n).symm,Nat.mod_eq_of_lt (limbValue_lt _ _)]
  change limbValue xs n / limbBase^j % limbBase = _
  rw [← Nat.mod_mul_right_div_self,← pow_succ,limbValue_prefix xs (show j+1≤n by omega),limbValue,
    Nat.add_mul_div_left _ _ (pow_pos (by decide : 0<limbBase) _),Nat.div_eq_of_lt (limbValue_lt _ _),Nat.zero_add]

theorem shiftLimb_wireWord {n j : ℕ} (x : BitVec n) (b : ℕ) (hj : 64*(j+1)≤n) :
    shiftLimb b (wireWord x) j = wireWord (x <<< b) j := by
  have eql := Nat.mod_add_div b 64
  have mlt := Nat.mod_lt b (by decide : 0<64)
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have full : 64*j+k<n := by omega
  simp only [shiftLimb,wireWord,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,BitVec.getLsbD_shiftLeft,full]
  by_cases jlo : j<b/64
  · simp only [if_pos jlo,BitVec.getLsbD_zero,show 64*j+k<b by omega,decide_true,Bool.not_true,Bool.false_and]
  · simp only [if_neg jlo,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,hk,decide_true,Bool.true_and]
    by_cases klo : k<b%64
    · simp only [klo,decide_true,Bool.not_true,Bool.false_and,Bool.or_false]
      by_cases jeq : j=b/64
      · have z : 64*j+k<b := by omega
        simp only [shiftUpper,if_pos (show j≤b/64 ∨ b%64=0 from .inl (Nat.le_of_eq jeq)),BitVec.getLsbD_zero,z,decide_true,Bool.not_true,Bool.false_and]
      · have good : ¬(j≤b/64 ∨ b%64=0) := by omega
        have global : ¬64*j+k<b := by omega
        simp only [shiftUpper,if_neg good,wireWord,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',global,
          show 64-b%64+k < 64 by omega,decide_false,decide_true,Bool.not_false,Bool.true_and]
        rw [show 64*(j-b/64-1)+(64-b%64+k)=64*j+k-b by omega]
    · have global : ¬64*j+k<b := by omega
      simp only [klo,global,decide_false,Bool.not_false,Bool.true_and,BitVec.getLsbD_extractLsb',
        show k-b%64<64 by omega,decide_true,Bool.true_and]
      rw [show 64*(j-b/64)+(k-b%64)=64*j+k-b by omega]
      by_cases good : j≤b/64 ∨ b%64=0
      · simp [shiftUpper,good]
      · simp only [shiftUpper,if_neg good,wireWord,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',
          show ¬64-b%64+k < 64 by omega,decide_false,Bool.false_and,Bool.false_or]

theorem wordVector_toNat (xs : ℕ→Word) (n : ℕ) :
    (BitVec.ofNat (64*n) (limbValue xs n)).toNat = limbValue xs n := by
  rw [BitVec.toNat_ofNat,pow_mul]
  exact Nat.mod_eq_of_lt (limbValue_lt xs n)

set_option exponentiation.threshold 30000 in
theorem shiftLimb_nat (xs : ℕ→Word) (b : ℕ) :
    limbValue (shiftLimb b xs) 345 = (limbValue xs 345 * 2^b) % limbBase^345 := by
  let x := BitVec.ofNat (64*345) (limbValue xs 345)
  have native (j : ℕ) (hj : j < 345) : shiftLimb b xs j = wireWord (x <<< b) j := by
    by_cases h : j < b/64
    · rw [← shiftLimb_wireWord x b (by omega : 64*(j+1) ≤ 64*345),shiftLimb,shiftLimb,if_pos h,if_pos h]
    · rw [← shiftLimb_wireWord x b (by omega : 64*(j+1) ≤ 64*345),shiftLimb,shiftLimb,if_neg h,if_neg h,
        limbValue_word (by omega : j-b/64<345),shiftUpper,shiftUpper]
      by_cases he : j≤b/64 ∨ b%64=0
      · rw [if_pos he,if_pos he]
      · rw [if_neg he,if_neg he,limbValue_word (by omega : j-b/64-1<345)]
  rw [limbValue_agree 345 native,limbValue_wireWord,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  have value : x.toNat = limbValue xs 345 := wordVector_toNat xs 345
  rw [value,pow_mul]
  exact Nat.mod_mod ..

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 20 instructions, 20 ordinary cycles. -/
def addThreeCode : List (BitVec 32) := [
  0x0b033a83#32, 0x0b030b13#32, 0x008b3b83#32, 0x014a8a33#32, 0x015a3ab3#32,
  0x0b433823#32, 0x015b8ab3#32, 0x017aba33#32, 0x013a89b3#32, 0x010b3b83#32,
  0x0159bab3#32, 0x015a0a33#32, 0x013b3423#32, 0x017a0bb3#32, 0x014bb9b3#32,
  0x012b8933#32, 0x01793a33#32, 0x014989b3#32, 0x012b3823#32, 0xe0098ce3#32]

shrincs_block addThreeRun := symRun {noAlias := true} addThreeCode 0x6a28#64 20

theorem addThree_at : CodeAt signImage 0x6a28#64 addThreeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def addContinueCode : List (BitVec 32) := [
  0x01878913#32, 0x00100993#32, 0x00300a13#32]

shrincs_block addContinueRun := symRun {noAlias := true} addContinueCode 0x6a78#64 3

theorem addContinue_at : CodeAt signImage 0x6a78#64 addContinueCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def addCarryWordCode : List (BitVec 32) := [
  0x00093b03#32, 0x013b09b3#32, 0x01393023#32, 0xdf69fee3#32]

shrincs_block addCarryWordRun := symRun {noAlias := true} addCarryWordCode 0x6a84#64 4

theorem addCarryWord_at : CodeAt signImage 0x6a84#64 addCarryWordCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def advanceCarryCode : List (BitVec 32) := [
  0x000a0a93#32, 0x0169b9b3#32, 0x001a0a13#32, 0x00890913#32, 0xfe7ae0e3#32]

shrincs_block advanceCarryRun := symRun {noAlias := true} advanceCarryCode 0x6a94#64 5

theorem advanceCarry_at : CodeAt signImage 0x6a94#64 advanceCarryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def endCarryCode : List (BitVec 32) := [
  0xde5ff06f#32]

shrincs_block endCarryRun := symRun {noAlias := true} endCarryCode 0x6aa8#64 1

theorem endCarry_at : CodeAt signImage 0x6aa8#64 endCarryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def overflowAdd (x y : Word) : Word := if (x+y).ult x then 1#64 else 0#64

theorem overflowAdd_eq (x y : Word) :
    (x+y).toNat + limbBase*(overflowAdd x y).toNat = x.toNat+y.toNat := by
  have hx : x.toNat < limbBase := x.isLt
  have hy : y.toNat < limbBase := y.isLt
  rw [overflowAdd,BitVec.ult_eq_decide,BitVec.toNat_add,← show limbBase=2^64 from rfl]
  by_cases h : x.toNat+y.toNat<limbBase
  · rw [Nat.mod_eq_of_lt h]
    simp [show ¬x.toNat+y.toNat<x.toNat by omega]
  · have r : (x.toNat+y.toNat)%limbBase=x.toNat+y.toNat-limbBase := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [r]
    simp [show x.toNat+y.toNat-limbBase<x.toNat by omega]
    omega

theorem overflowAdd_comm (x y : Word) : overflowAdd x y = overflowAdd y x := by
  apply BitVec.eq_of_toNat_eq
  have a := overflowAdd_eq x y
  have b := overflowAdd_eq y x
  rw [add_comm y x] at b
  have e : limbBase*(overflowAdd x y).toNat = limbBase*(overflowAdd y x).toNat := by omega
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<limbBase) e

theorem overflowAdd_bound (x y : Word) : (overflowAdd x y).toNat ≤ 1 := by
  unfold overflowAdd
  split <;> decide

def plusWord (x value carry : Word) : Word := (x+carry)+value

def plusCarry (x value carry : Word) : Word := overflowAdd x carry + overflowAdd (x+carry) value

theorem plusWord_exact (x v c : Word) :
    (plusWord x v c).toNat + limbBase*(plusCarry x v c).toNat = x.toNat+v.toNat+c.toNat := by
  have h1 := overflowAdd_eq x c
  have h2 := overflowAdd_eq (x+c) v
  have h3 := overflowAdd_bound x c
  have h4 := overflowAdd_bound (x+c) v
  have noWrap : (overflowAdd x c).toNat+(overflowAdd (x+c) v).toNat < 2^64 := by omega
  rw [plusWord,plusCarry,BitVec.toNat_add (x := overflowAdd x c),Nat.mod_eq_of_lt noWrap,Nat.mul_add]
  omega

theorem plusCarry_bound (x v c : Word) (hc : c.toNat≤1) : (plusCarry x v c).toNat ≤ 1 := by
  have h := plusWord_exact x v c
  have hx : x.toNat < limbBase := x.isLt
  have hv : v.toNat < limbBase := v.isLt
  by_contra! large
  have hlarge := Nat.mul_le_mul_left limbBase (show 2≤(plusCarry x v c).toNat by omega)
  rw [Nat.mul_succ,Nat.mul_one] at hlarge
  omega

theorem plusCarry_zero (x v : Word) : plusCarry x v (0#64) = overflowAdd x v := by
  unfold plusCarry overflowAdd
  simp [BitVec.ult_eq_decide]

def firstThree (x y z : Word) (i : ℕ) : Word :=
  if i=0 then x else if i=1 then y else if i=2 then z else 0#64

def sum0 (xs : ℕ→Word) (a : Word) : Word := xs 0+a
def carry0 (xs : ℕ→Word) (a : Word) : Word := overflowAdd (xs 0) a
def sum1 (xs : ℕ→Word) (a b : Word) : Word := plusWord (xs 1) b (carry0 xs a)
def carry1 (xs : ℕ→Word) (a b : Word) : Word := plusCarry (xs 1) b (carry0 xs a)
def sum2 (xs : ℕ→Word) (a b c : Word) : Word := plusWord (xs 2) c (carry1 xs a b)
def carry2 (xs : ℕ→Word) (a b c : Word) : Word := plusCarry (xs 2) c (carry1 xs a b)

def lowerSum (xs : ℕ→Word) (a b c : Word) (i : ℕ) : Word :=
  if i=0 then sum0 xs a else if i=1 then sum1 xs a b else if i=2 then sum2 xs a b c else xs i

theorem addThree_math (xs : ℕ→Word) (a b c : Word) :
    limbValue (lowerSum xs a b c) 3 + limbBase^3*(carry2 xs a b c).toNat =
      limbValue xs 3 + limbValue (firstThree a b c) 3 := by
  simp only [limbValue,lowerSum,firstThree,show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,
    show (2:ℕ)≠1 by decide,↓reduceIte,pow_zero,pow_one,Nat.one_mul,Nat.zero_add]
  have h0 := overflowAdd_eq (xs 0) a
  have h1 := plusWord_exact (xs 1) b (carry0 xs a)
  have h2 := plusWord_exact (xs 2) c (carry1 xs a b)
  change (sum0 xs a).toNat+limbBase*(carry0 xs a).toNat = _ at h0
  change (sum1 xs a b).toNat+limbBase*(carry1 xs a b).toNat = _ at h1
  change (sum2 xs a b c).toNat+limbBase*(carry2 xs a b c).toNat = _ at h2
  linear_combination h0 + limbBase*h1 + limbBase^2*h2

def addFrontRegs : List Reg := [.x18,.x19,.x20,.x21,.x22,.x23]

structure ThreeEffect (s u : MachineState) (xs : ℕ→Word) (a b c : Word) : Prop where
  pc : u.pc = if carry2 xs a b c=0#64 then 0x688c else 0x6a78
  carry : u.getReg .x19 = carry2 xs a b c
  cells : ∀ j < 345, u.getMem (accumAt j) = lowerSum xs a b c j
  frame : ∀ q, (q.toNat<12853424 ∨ 12853448≤q.toNat) → u.getMem q=s.getMem q
  regs : RegsPreserved addFrontRegs s u

theorem add_three {s : MachineState} {xs : ℕ→Word} {a b c : Word}
    (pc : s.pc=0x6a28) (base : s.getReg .x6=12853248#64)
    (ra : s.getReg .x20=a) (rb : s.getReg .x19=b) (rc : s.getReg .x18=c)
    (data : ∀ j < 345, s.getMem (accumAt j)=xs j) :
    ∃ u, Steps signImage s 20 20 u ∧ ThreeEffect s u xs a b c := by
  let u := addThreeRun.res.toState s
  have ob : addThreeRun.res.obligs s := by
    simp only [Result.obligs,addThreeRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
    decide
  have a0 : 12853424#64=accumAt 0 := rfl
  have a1 : 12853432#64=accumAt 1 := rfl
  have a2 : 12853440#64=accumAt 2 := rfl
  have x0 : s.getMem 12853424#64=xs 0 := data 0 (by decide)
  have x1 : s.getMem 12853432#64=xs 1 := data 1 (by decide)
  have x2 : s.getMem 12853440#64=xs 2 := data 2 (by decide)
  have q0 : 12853248#64+176#64=12853424#64 := rfl
  have q1 : 12853248#64+184#64=12853432#64 := rfl
  have q2 : 12853248#64+192#64=12853440#64 := rfl
  have arith : u.getReg .x19 = carry2 xs a b c := by
    simp only [u,Result.toState,SymState.toState_getReg,addThreeRun.res,RegFile.get,E.eval,BinOp.eval,base,ra,rb,rc,q0,q1,q2,x0,x1,x2]
    change overflowAdd (carry1 xs a b) (xs 2) + overflowAdd (carry1 xs a b+xs 2) c = _
    rw [overflowAdd_comm (carry1 xs a b),add_comm (carry1 xs a b)]
    rfl
  have upc : u.pc = if carry2 xs a b c=0#64 then 0x688c else 0x6a78 := by
    change (if u.getReg .x19 == 0#64 then 0x688c#64 else 0x6a78#64) = _
    simp only [arith,beq_iff_eq]
    split <;> rfl
  have patch (q : Word) : u.getMem q = if q=accumAt 2 then sum2 xs a b c
      else if q=accumAt 1 then sum1 xs a b else if q=accumAt 0 then sum0 xs a else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,addThreeRun.res,memEval,Addr.eval,E.eval,BinOp.eval,base,ra,rb,rc]
    have swap : carry1 xs a b + xs 2 + c = sum2 xs a b c := by
      rw [add_comm (carry1 xs a b)]
      rfl
    rw [q0,q1,q2,x0,x1,x2,a0,a1,a2]
    change (if q=accumAt 2 then carry1 xs a b + xs 2 + c else
      if q=accumAt 1 then sum1 xs a b else if q=accumAt 0 then sum0 xs a else s.getMem q) = _
    rw [swap]
  refine ⟨u,symRun_sound addThreeRun addThree_at s pc ob,⟨upc,arith,?_,?_,SymState.regsPreserved rfl _ _⟩⟩
  · intro j hj
    have eq (k : ℕ) (hk : k≤2) : accumAt j=accumAt k ↔ j=k := by
      rw [BitVec.toNat_eq,accumNat (by omega),accumNat (by omega)]
      omega
    simp only [patch,eq 2 (by decide),eq 1 (by decide),eq 0 (by decide),lowerSum]
    by_cases e : j=0
    · subst j
      rfl
    by_cases f : j=1
    · subst j
      simp
    by_cases g : j=2
    · subst j
      simp
    simp [e,f,g,data j hj]
  · intro q hq
    rw [patch,if_neg,if_neg,if_neg]
    all_goals rw [BitVec.toNat_eq,accumNat (by decide)];omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


structure CarryArgs (s : MachineState) (i : ℕ) : Prop where
  addr : s.getReg .x18 = accumAt i
  one : s.getReg .x19 = 1#64
  index : s.getReg .x20 = BitVec.ofNat 64 i
  endIndex : s.getReg .x7 = 344#64

def carryRegs : List Reg := [.x18,.x19,.x20,.x21,.x22]

structure CarryEffect (s u : MachineState) (i : ℕ) : Prop where
  next : u.pc = if overflowAdd (s.getMem (accumAt i)) 1#64=0#64 ∨ i=344 then 0x688c else 0x6a84
  again : overflowAdd (s.getMem (accumAt i)) 1#64 ≠ 0#64 → i<344 → CarryArgs u (i+1)
  mem : ∀ q, u.getMem q = if q=accumAt i then s.getMem (accumAt i)+1#64 else s.getMem q
  regs : RegsPreserved carryRegs s u

theorem carry_step {s : MachineState} {i : ℕ} (hi : i < 345) (pc : s.pc = 0x6a84) (args : CarryArgs s i) :
    ∃ u k, Steps signImage s k k u ∧ k≤10 ∧ CarryEffect s u i := by
  let v := addCarryWordRun.res.toState s
  let old := s.getMem (accumAt i)
  let ov := overflowAdd old 1#64
  have readAddr : accessValid (accumAt i) 8 = true := Routing.cell_valid accumRoom (by omega)
  have ob : addCarryWordRun.res.obligs s := by
    simp only [Result.obligs,addCarryWordRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,args.addr,
      show 0#64=(0:Word) from rfl,add_zero,readAddr]
  have rv := symRun_sound addCarryWordRun addCarryWord_at s pc ob
  have regsV : RegsPreserved carryRegs s v := SymState.regsPreserved rfl _ _
  have clobber (q : Word) : v.getMem q = if q=accumAt i then old+1#64 else s.getMem q := by
    simp only [v,Result.toState,SymState.toState_getMem,addCarryWordRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      args.addr,args.one,show 0#64=(0:Word) from rfl,add_zero,old]
  have cmp : (!(old+1#64).ult old)=true ↔ ov=0#64 := by
    unfold ov overflowAdd
    cases (old+1#64).ult old <;> decide
  have vp : v.pc = if ov=0#64 then 0x688c else 0x6a94 := by
    change (if !(s.getMem (s.getReg .x18) + s.getReg .x19).ult (s.getMem (s.getReg .x18))
      then 0x688c#64 else 0x6a94#64) = _
    rw [args.addr,args.one]
    change (if (!(old+1#64).ult old)=true then 0x688c#64 else 0x6a94#64) = _
    simp only [cmp]
    split <;> rfl
  by_cases hzero : ov=0#64
  · exact ⟨v,4,rv,by decide,⟨by rw [vp,if_pos hzero,if_pos (.inl hzero)],
      fun hc _ => (hc hzero).elim,clobber,regsV⟩⟩
  let w := advanceCarryRun.res.toState v
  have rwv := symRun_sound advanceCarryRun advanceCarry_at v (vp.trans (if_neg hzero)) (by trivial)
  have regsW : RegsPreserved carryRegs v w := SymState.regsPreserved rfl _ _
  have waddr : w.getReg .x18 = accumAt (i+1) := by
    change s.getReg .x18+8#64=_
    rw [args.addr,accumAt,Routing.cell_next]
    rfl
  have wcarry : w.getReg .x19 = 1#64 := by
    have ovReg : w.getReg .x19 = ov := by
      simp only [w,v,Result.toState,SymState.toState_getReg,advanceCarryRun.res,addCarryWordRun.res,
        RegFile.get,E.eval,BinOp.eval,args.addr,args.one,old,ov,overflowAdd]
      rfl
    rw [ovReg]
    cases he : (old+1#64).ult old <;> simp [ov,overflowAdd,he] at hzero ⊢
  have wi : w.getReg .x20 = BitVec.ofNat 64 (i+1) := by
    change s.getReg .x20+1#64=_
    rw [args.index,← BitVec.ofNat_add]
  have wp : w.pc = if i<344 then 0x6a84 else 0x6aa8 := by
    have cond : BitVec.ult (s.getReg .x20) (s.getReg .x7) = true ↔ i < 344 := by
      rw [args.index,args.endIndex,BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rfl
    change (if (s.getReg .x20).ult (s.getReg .x7) then 0x6a84#64 else 0x6aa8#64) = _
    simp only [cond]
    split <;> rfl
  have frame := regsV.trans regsW (fun _ h => h) (fun _ h => h)
  by_cases hnext : i<344
  · have no : ¬(ov=0#64 ∨ i=344) := fun d => d.elim hzero (by omega)
    exact ⟨w,9,rv.trans rwv,by decide,⟨by rw [wp,if_pos hnext,if_neg no],
      fun _ _ => ⟨waddr,wcarry,wi,args.endIndex⟩,clobber,frame⟩⟩
  · let u := endCarryRun.res.toState w
    have ru := symRun_sound endCarryRun endCarry_at w (wp.trans (if_neg hnext)) (by trivial)
    have regsU : RegsPreserved carryRegs w u := SymState.regsPreserved rfl _ _
    have last : i=344 := by omega
    exact ⟨u,10,(rv.trans rwv).trans ru,by decide,⟨by rw [if_pos (.inr last)];rfl,
      fun _ bad => (hnext bad).elim,clobber,frame.trans regsU (fun _ h => h) (fun _ h => h)⟩⟩

theorem addContinue_enter {s : MachineState} (pc : s.pc = 0x6a78)
    (base : s.getReg .x15 = accumBase) (stop : s.getReg .x7 = 344#64) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc=0x6a84 ∧ CarryArgs u 3 ∧
      RegsPreserved carryRegs s u ∧ u.mem=s.mem := by
  let u := addContinueRun.res.toState s
  have addr : u.getReg .x18 = accumAt 3 := by
    change s.getReg .x15+24#64=_
    rw [base]
    rfl
  exact ⟨u,symRun_sound addContinueRun addContinue_at s pc trivial,rfl,⟨addr,rfl,rfl,stop⟩,
    SymState.regsPreserved rfl _ _,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def bumpWord (xs : ℕ→Word) (i : ℕ) (v : Word) (j : ℕ) : Word :=
  if j=i then v else xs j

theorem limbValue_bump (xs : ℕ→Word) {i n : ℕ} (hi : i<n) (v : Word) :
    limbValue (bumpWord xs i v) n + limbBase^i*(xs i).toNat = limbValue xs n + limbBase^i*v.toNat := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst n
      rw [limbValue,limbValue,bumpWord,if_pos rfl]
      have eq : limbValue (bumpWord xs i v) i = limbValue xs i :=
        limbValue_agree i (fun j hj => by simp [bumpWord,hj.ne])
      rw [eq]
      omega
    · have q : bumpWord xs i v n = xs n := if_neg (Ne.symm he)
      rw [limbValue,limbValue,q]
      omega

theorem carry_nat_step (ys : ℕ→Word) {i : ℕ} (hi : i<345) :
    limbValue ys 345 + limbBase^i =
      limbValue (bumpWord ys i (ys i+1#64)) 345 +
        limbBase^(i+1)*(overflowAdd (ys i) 1#64).toNat := by
  have hp := limbValue_bump ys hi (ys i+1#64)
  have hv := overflowAdd_eq (ys i) 1#64
  have hvMul := congrArg (fun n : ℕ => limbBase^i*n) hv
  change limbBase^i*((ys i+1#64).toNat + limbBase*(overflowAdd (ys i) 1#64).toNat) =
    limbBase^i*((ys i).toNat+1) at hvMul
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hvMul
  rw [pow_succ,Nat.mul_assoc]
  omega

theorem overflowAdd_nonzero {x y : Word} (hn : overflowAdd x y ≠ 0#64) : overflowAdd x y = 1#64 := by
  unfold overflowAdd at *
  by_cases h : (x+y).ult x <;> simp [h] at hn ⊢

def AccumWords (s : MachineState) (xs : ℕ→Word) : Prop :=
  ∀ j < 345, s.getMem (accumAt j) = xs j

theorem add_continue {s : MachineState} {xs : ℕ→Word} {i : ℕ}
    (hi : i < 345) (pc : s.pc = 0x6a84) (args : CarryArgs s i) (words : AccumWords s xs) :
    ∃ u k ys, Steps signImage s k k u ∧ k≤10*(345-i) ∧ u.pc=0x688c ∧ AccumWords u ys ∧
      limbValue ys 345 = (limbValue xs 345+limbBase^i)%limbBase^345 ∧
      RegsPreserved carryRegs s u ∧ ShiftFrame s u i (345-i) := by
  obtain ⟨v,k,hv,hk,c⟩ := carry_step hi pc args
  let ov := overflowAdd (xs i) 1#64
  let ys := bumpWord xs i (xs i+1#64)
  have vWords : AccumWords v ys := by
    intro j hj
    change v.getMem (accumAt j) = bumpWord xs i (xs i+1#64) j
    by_cases he : j=i
    · subst j
      rw [c.mem,if_pos rfl,words _ hi]
      exact (if_pos rfl).symm
    · rw [c.mem,if_neg (show accumAt j ≠ accumAt i from Routing.cell_ne accumRoom (by omega) (by omega) he),
        words _ hj,bumpWord,if_neg he]
  have hm : limbValue xs 345+limbBase^i = limbValue ys 345+limbBase^(i+1)*ov.toNat :=
    carry_nat_step xs hi
  have vMem : ShiftFrame s v i (345-i) := by
    intro q hq
    rw [c.mem,if_neg]
    rw [BitVec.toNat_eq,accumNat (by omega)]
    omega
  by_cases done : ov=0#64 ∨ i=344
  · have last : limbValue ys 345 = (limbValue xs 345+limbBase^i)%limbBase^345 := by
      rw [hm]
      rcases done with zero | endPt
      · rw [zero,show (0#64).toNat=0 from rfl,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (limbValue_lt _ _)]
      · rw [endPt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (limbValue_lt _ _)]
    refine ⟨v,k,ys,hv,by omega,?_,vWords,last,c.regs,vMem⟩
    rw [c.next,words _ hi,if_pos done]
  · have small : i+1 < 345 := by omega
    have one : ov=1#64 := overflowAdd_nonzero (fun e => done (.inl e))
    have vPC : v.pc=0x6a84 := by rw [c.next,words _ hi,if_neg done]
    have vArgs : CarryArgs v (i+1) := c.again
      (by rw [words _ hi]; exact fun e => done (.inl e)) (by omega)
    obtain ⟨u,z,out,hu,hz,upc,outWords,num,outReg,outMem⟩ := add_continue small vPC vArgs vWords
    rw [hm,one,show (1#64).toNat=1 from rfl,Nat.mul_one]
    exact ⟨u,k+z,out,hv.trans hu,by omega,upc,outWords,num,
      c.regs.trans outReg (fun _ h=>h) (fun _ h=>h),fun q hq => (outMem q (by omega)).trans (vMem q hq)⟩
termination_by 345-i
decreasing_by omega

theorem firstThree_total {xs : ℕ→Word} (a b c : Word) {n : ℕ} (lo : 3≤n) :
    limbValue (lowerSum xs a b c) n + limbBase^3*(carry2 xs a b c).toNat =
      limbValue xs n + limbValue (firstThree a b c) 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · rw [limbValue,limbValue]
      have clear : lowerSum xs a b c n = xs n := by
        simp [lowerSum,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega]
      rw [clear,add_right_comm,ih h,add_right_comm]
    · obtain rfl : n=2 := by omega
      exact addThree_math xs a b c

def addRegs : List Reg := [.x18,.x19,.x20,.x21,.x22,.x23]

theorem add_limbs {s : MachineState} {xs : ℕ→Word} {a b c : Word}
    (pc : s.pc=0x6a28) (base : s.getReg .x6=12853248#64)
    (src : s.getReg .x15=accumBase) (endPtr : s.getReg .x7=344#64)
    (ra : s.getReg .x20=a) (rb : s.getReg .x19=b) (rc : s.getReg .x18=c) (data : AccumWords s xs) :
    ∃ u k ys, Steps signImage s k k u ∧ k≤3443 ∧ u.pc=0x688c ∧ AccumWords u ys ∧
      limbValue ys 345 = (limbValue xs 345+limbValue (firstThree a b c) 3)%limbBase^345 ∧
      RegsPreserved addRegs s u ∧ ShiftFrame s u 0 345 := by
  obtain ⟨v,hv,h⟩ := add_three pc base ra rb rc data
  have main := firstThree_total (xs:=xs) a b c (n:=345) (by decide)
  have frame : ShiftFrame s v 0 345 := by
    intro q hq
    exact h.frame q (by omega)
  by_cases h0 : carry2 xs a b c=0#64
  · have m : (limbValue xs 345+limbValue (firstThree a b c) 3)%limbBase^345 = limbValue (lowerSum xs a b c) 345 := by
      rw [← main,h0,show (0#64).toNat=0 from rfl,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (limbValue_lt _ _)]
    exact ⟨v,20,lowerSum xs a b c,hv,by decide,h.pc.trans (if_pos h0),h.cells,m.symm,h.regs,frame⟩
  have carrySmall := plusCarry_bound (xs 2) c (carry1 xs a b) (plusCarry_bound _ _ _ (overflowAdd_bound _ _))
  have h1 : carry2 xs a b c=1#64 := by
    change (carry2 xs a b c).toNat≤1 at carrySmall
    apply BitVec.eq_of_toNat_eq
    have ne : (carry2 xs a b c).toNat≠0 := by
      intro hz
      exact h0 (BitVec.eq_of_toNat_eq hz)
    change _=1
    omega
  obtain ⟨w,hw,wpc,args,wr,wm⟩ := addContinue_enter (h.pc.trans (if_neg h0))
    ((h.regs .x15 (by decide)).trans src) ((h.regs .x7 (by decide)).trans endPtr)
  obtain ⟨u,k,out,hu,hk,upc,words,m,regs,mem⟩ := add_continue (i:=3) (by decide) wpc args
    (fun j hj => (congrFun wm _).trans (h.cells j hj))
  rw [h1,show (1#64).toNat=1 from rfl,Nat.mul_one] at main
  refine ⟨u,23+k,out,(hv.trans hw).trans hu,by omega,upc,words,m.trans (congrArg (fun z => z%limbBase^345) main),
    ?_,?_⟩
  · intro r hr
    have sub : r ∉ carryRegs := by
      exact fun yes => hr (by simp only [carryRegs,addRegs,List.mem_cons,List.mem_nil_iff] at *;tauto)
    exact (regs r sub).trans ((wr r sub).trans (h.regs r hr))
  · intro q hq
    exact (mem q (by omega)).trans ((congrFun wm q).trans (frame q hq))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def shiftInitRegs : List Reg := [.x21,.x22,.x23,.x24,.x25,.x26]

theorem begin_shift {s : MachineState} {b : ℕ} {xs : ℕ → Word}
    (hb : b ≤ 121) (pc : s.pc = 0x69cc)
    (src : s.getReg .x14 = tempBase) (dst : s.getReg .x15 = accumBase)
    (width : s.getReg .x17 = 64) (count : s.getReg .x5 = 345)
    (amount : s.getReg .x22 = BitVec.ofNat 64 b)
    (data : ∀ j < 345, s.getMem (tempAt j) = xs j) :
    ∃ u, Steps signImage s 8 8 u ∧ ShiftCursor u b 0 xs ∧
      RegsPreserved shiftInitRegs s u ∧ u.mem = s.mem := by
  let u := beginShiftRun.res.toState s
  have hq : (BitVec.ofNat 64 b >>> (6:ℕ)) = BitVec.ofNat 64 (b/64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show b<2^64 by omega),Nat.mod_eq_of_lt (show b/64<2^64 by omega),
      Nat.shiftRight_eq_div_pow]
  have hr : BitVec.ofNat 64 b &&& 63#64 = BitVec.ofNat 64 (b%64) := by
    rw [← BitVec.ofNat_and (y:=63),show (63:ℕ) = 2^6-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have ho : BitVec.ofNat 64 (b/64) <<< (3:ℕ) = shiftOffset b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b/64<2^64 by omega),
      Nat.shiftLeft_eq,shiftOffset,BitVec.toNat_ofNat]
    congr 1
    omega
  have hRev : (64#64 : Word) - BitVec.ofNat 64 (b%64) = BitVec.ofNat 64 (64-b%64) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  have args : ShiftArgs u b 0 := by
    refine ⟨rfl,?_,?_,?_,?_,?_,count⟩
    · change s.getReg .x22 >>> (6:ℕ) = _
      rw [amount,hq]
    · change s.getReg .x22 &&& 63#64 = _
      rw [amount,hr]
    · change s.getReg .x17 - (s.getReg .x22 &&& 63#64) = _
      rw [width,amount,hr]
      exact hRev
    · change s.getReg .x14 - (s.getReg .x22 >>> (6:ℕ) <<< (3:ℕ)) = _
      rw [src,amount,hq,ho]
      rfl
    · exact dst
  exact ⟨u,symRun_sound beginShiftRun beginShift_at s pc trivial,
    ⟨rfl,args,data,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩,SymState.regsPreserved rfl _ _,rfl⟩

def roundRegs : List Reg := [.x1,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

def RoundFrame (s u : MachineState) : Prop :=
  ∀ q, (q.toNat < 12853424 ∨ 12856184 ≤ q.toNat) →
    (q.toNat < 12856720 ∨ 12859480 ≤ q.toNat) → u.getMem q = s.getMem q

structure RoundSetup (s : MachineState) : Prop where
  src : s.getReg .x15 = accumBase
  dst : s.getReg .x14 = tempBase
  stop : s.getReg .x16 = tempAt 345
  width : s.getReg .x17 = 64
  count : s.getReg .x5 = 345
  base : s.getReg .x6 = 12853248#64
  last : s.getReg .x7 = 344

theorem pack_round {s : MachineState} {xs : ℕ → Word} {factor a b c : Word} {shift : ℕ}
    (pc : s.pc = 0x6998) (cfg : RoundSetup s) (bound : shift ≤ 121)
    (fac : s.getReg .x21 = factor) (sh : s.getReg .x22 = BitVec.ofNat 64 shift)
    (ra : s.getReg .x20 = a) (rb : s.getReg .x19 = b) (rc : s.getReg .x18 = c)
    (data : AccumWords s xs) :
    ∃ u steps cycles out, Steps signImage s steps cycles u ∧ steps ≤ 12079 ∧ cycles ≤ 14149 ∧
      u.pc = 0x688c ∧ AccumWords u out ∧
      limbValue out 345 =
        (limbValue xs 345 * factor.toNat * 2^shift + limbValue (firstThree a b c) 3) % limbBase^345 ∧
      RegsPreserved roundRegs s u ∧ RoundFrame s u := by
  obtain ⟨v,product,hm,vpc,vdata,hProduct,mReg,mMem⟩ :=
    multiply_limbs pc cfg.src cfg.dst cfg.stop fac data
  obtain ⟨w,hw,wCur,wReg,wMem⟩ := begin_shift bound vpc
    ((mReg .x14 (by decide)).trans cfg.dst) ((mReg .x15 (by decide)).trans cfg.src)
    ((mReg .x17 (by decide)).trans cfg.width) ((mReg .x5 (by decide)).trans cfg.count)
    ((mReg .x22 (by decide)).trans sh) vdata
  obtain ⟨x,k,hx,hk,xCur,xReg,xMem⟩ := shift_steps (n:=345) bound (by decide) wCur
  have wkeep (r : Reg) (hr : r ∉ shiftInitRegs) (hm : r ∉ mulRegs) :
      w.getReg r = s.getReg r := (wReg r hr).trans (mReg r hm)
  have xkeep (r : Reg) (hr : r ∉ shiftRegs) (hi : r ∉ shiftInitRegs) (hm : r ∉ mulRegs) :
      x.getReg r = s.getReg r := (xReg r hr).trans (wkeep r hi hm)
  obtain ⟨u,z,out,hu,hz,upc,udata,num,uReg,uMem⟩ := add_limbs xCur.pc
    ((xkeep .x6 (by decide) (by decide) (by decide)).trans cfg.base)
    ((xkeep .x15 (by decide) (by decide) (by decide)).trans cfg.src)
    ((xkeep .x7 (by decide) (by decide) (by decide)).trans cfg.last)
    ((xkeep .x20 (by decide) (by decide) (by decide)).trans ra)
    ((xkeep .x19 (by decide) (by decide) (by decide)).trans rb)
    ((xkeep .x18 (by decide) (by decide) (by decide)).trans rc) xCur.done
  rw [shiftLimb_nat,hProduct,Nat.mod_mul_mod,Nat.mod_add_mod] at num
  refine ⟨u,3453+8+k+z,5523+8+k+z,out,((hm.trans hw).trans hx).trans hu,by omega,by omega,
    upc,udata,num,?_,?_⟩
  · intro r hr
    have ca : r ∉ addRegs := by simp [addRegs,roundRegs] at hr ⊢; tauto
    have cs : r ∉ shiftRegs := by simp [shiftRegs,roundRegs] at hr ⊢; tauto
    have ci : r ∉ shiftInitRegs := by simp [shiftInitRegs,roundRegs] at hr ⊢; tauto
    have cm : r ∉ mulRegs := by simp [mulRegs,roundRegs] at hr ⊢; tauto
    exact (uReg r ca).trans (xkeep r cs ci cm)
  · intro q hacc htmp
    exact (uMem q (by omega)).trans ((xMem q (by omega)).trans ((congrFun wMem q).trans (mMem q (by omega))))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def entryPushCode : List (BitVec 32) := [
  0xf9010113#32, 0x06113423#32, 0x06813023#32, 0x04913c23#32, 0x05213823#32,
  0x05313423#32, 0x05413023#32, 0x03513c23#32, 0x03613823#32, 0x03713423#32,
  0x03813023#32, 0x01913c23#32, 0x01a13823#32, 0x01b13423#32, 0x07010413#32,
  0x00c42537#32, 0x0b050513#32, 0x7ff50593#32, 0x2f158593#32]

shrincs_block entryPushRun := symRun {noAlias := true} entryPushCode 0x62e4#64 19

theorem entryPush_at : CodeAt signImage 0x62e4#64 entryPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def accumClearCode : List (BitVec 32) := [
  0x00053023#32, 0x00850513#32, 0xfeb51ce3#32]

shrincs_block accumClearRun := symRun {noAlias := true} accumClearCode 0x6330#64 3

theorem accumClear_at : CodeAt signImage 0x6330#64 accumClearCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure AccumClear (s : MachineState) (i : ℕ) : Prop where
  pc : s.pc = if i=350 then 0x633c else 0x6330
  cursor : s.getReg .x10 = accumAt i
  stop : s.getReg .x11 = accumAt 350
  blank : ∀ j < i, s.getMem (accumAt j) = 0

theorem accumClear_step {s : MachineState} {i : ℕ} (hi : i<350) (h : AccumClear s i) :
    ∃ u, Steps signImage s 3 3 u ∧ AccumClear u (i+1) ∧ RegsPreserved [.x10] s u ∧
      ∀ q, q.toNat < 12853424 ∨ 12856224 ≤ q.toNat → u.getMem q = s.getMem q := by
  let u := accumClearRun.res.toState s
  have av : accessValid (accumAt i) 8 = true := Routing.cell_valid accumRoom hi
  have ob : accumClearRun.res.obligs s := by
    simp only [Result.obligs,accumClearRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.cursor,av]
  have eq : s.getReg .x10 + 8#64 = s.getReg .x11 ↔ i+1=350 := by
    rw [h.cursor,h.stop,accumAt,Routing.cell_next]
    change accumAt (i+1) = accumAt 350 ↔ _
    rw [BitVec.toNat_eq,accumNat (by omega),accumNat (by decide)]
    omega
  have upc : u.pc = if i+1=350 then 0x633c else 0x6330 := by
    simp only [u,Result.toState,SymState.toState_pc,accumClearRun.res,E.eval,BinOp.eval,CmpOp.eval,
      bne_iff_ne,ne_eq,eq,ite_not]
    split <;> rfl
  have ptr : u.getReg .x10 = accumAt (i+1) := by
    change s.getReg .x10+8#64 = _
    rw [h.cursor,accumAt,Routing.cell_next]
    rfl
  have mem (q : Word) : u.getMem q = if q=accumAt i then 0 else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,accumClearRun.res,memEval,Addr.eval,E.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.cursor]
  refine ⟨u,symRun_sound accumClearRun accumClear_at s (h.pc.trans (if_neg hi.ne)) ob,
    ⟨upc,ptr,h.stop,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
  · intro j hj
    by_cases he : j=i
    · subst j; rw [mem,if_pos rfl]
    · rw [mem,if_neg (show accumAt j ≠ accumAt i from Routing.cell_ne accumRoom (by omega) (by omega) he)]
      exact h.blank j (by omega)
  · intro q hq
    rw [mem,if_neg]
    rw [BitVec.toNat_eq,accumNat (by omega)]
    omega

theorem accumClear_steps {s : MachineState} {i n : ℕ} (h : AccumClear s i) (hn : i+n≤350) :
    ∃ u, Steps signImage s (3*n) (3*n) u ∧ AccumClear u (i+n) ∧ RegsPreserved [.x10] s u ∧
      ∀ q, q.toNat < 12853424 ∨ 12856224 ≤ q.toNat → u.getMem q = s.getMem q := by
  induction n generalizing s i with
  | zero => exact ⟨s,Steps.refl s,h,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,hv,vState,vReg,vMem⟩ := accumClear_step (by omega : i<350) h
    obtain ⟨u,hu,uState,uReg,uMem⟩ := ih vState (by omega)
    rw [show 3*(n+1)=3+3*n by omega,show i+(n+1)=i+1+n by omega]
    exact ⟨u,hv.trans hu,uState,vReg.trans uReg (fun _ h => h) (fun _ h => h),
      fun q hq => (uMem q hq).trans (vMem q hq)⟩

structure PackEntry (s u : MachineState) (fp : Word) : Prop where
  stack : u.getReg .x2 = adjusted fp
  frame : u.getReg .x8 = fp
  saved : LowerLeaf.Saved s u fp
  outside : ∀ q, (q.toNat < fp.toNat-104 ∨ fp.toNat ≤ q.toNat) →
    (q.toNat < 12853424 ∨ 12856224 ≤ q.toNat) → u.getMem q = s.getMem q

theorem push_pack {s : MachineState} {fp : Word} (room : LowerLeaf.Room fp)
    (pc : s.pc=0x62e4) (old : s.getReg .x2=fp) :
    ∃ u, Steps signImage s 19 19 u ∧ PackEntry s u fp ∧ AccumClear u 0 ∧
      RegsPreserved [.x2,.x8,.x10,.x11] s u := by
  let u := entryPushRun.res.toState s
  have base : s.getReg .x2 + 18446744073709551504#64 = back fp 112 := by rw [old]; rfl
  have ob : entryPushRun.res.obligs s := by
    simp only [Result.obligs,entryPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,old]
    have access8 : accessValid (fp + 18446744073709551608#64) 8 = true :=
      slot_access room (d:=8) (by decide) (by decide) (by decide)
    have access16 : accessValid (fp + 18446744073709551600#64) 8 = true :=
      slot_access room (d:=16) (by decide) (by decide) (by decide)
    have access24 : accessValid (fp + 18446744073709551592#64) 8 = true :=
      slot_access room (d:=24) (by decide) (by decide) (by decide)
    have access32 : accessValid (fp + 18446744073709551584#64) 8 = true :=
      slot_access room (d:=32) (by decide) (by decide) (by decide)
    have access40 : accessValid (fp + 18446744073709551576#64) 8 = true :=
      slot_access room (d:=40) (by decide) (by decide) (by decide)
    have access48 : accessValid (fp + 18446744073709551568#64) 8 = true :=
      slot_access room (d:=48) (by decide) (by decide) (by decide)
    have access56 : accessValid (fp + 18446744073709551560#64) 8 = true :=
      slot_access room (d:=56) (by decide) (by decide) (by decide)
    have access64 : accessValid (fp + 18446744073709551552#64) 8 = true :=
      slot_access room (d:=64) (by decide) (by decide) (by decide)
    have access72 : accessValid (fp + 18446744073709551544#64) 8 = true :=
      slot_access room (d:=72) (by decide) (by decide) (by decide)
    have access80 : accessValid (fp + 18446744073709551536#64) 8 = true :=
      slot_access room (d:=80) (by decide) (by decide) (by decide)
    have access88 : accessValid (fp + 18446744073709551528#64) 8 = true :=
      slot_access room (d:=88) (by decide) (by decide) (by decide)
    have access96 : accessValid (fp + 18446744073709551520#64) 8 = true :=
      slot_access room (d:=96) (by decide) (by decide) (by decide)
    have access104 : accessValid (fp + 18446744073709551512#64) 8 = true :=
      slot_access room (d:=104) (by decide) (by decide) (by decide)
    simp only [access8,access16,access24,access32,access40,access48,access56,access64,access72,access80,access88,access96,access104,and_self]
  have mem (q : Word) : u.getMem q =
      if q = back fp 104 then s.getReg .x27 else
      if q = back fp 96 then s.getReg .x26 else
      if q = back fp 88 then s.getReg .x25 else
      if q = back fp 80 then s.getReg .x24 else
      if q = back fp 72 then s.getReg .x23 else
      if q = back fp 64 then s.getReg .x22 else
      if q = back fp 56 then s.getReg .x21 else
      if q = back fp 48 then s.getReg .x20 else
      if q = back fp 40 then s.getReg .x19 else
      if q = back fp 32 then s.getReg .x18 else
      if q = back fp 24 then s.getReg .x9 else
      if q = back fp 16 then s.getReg .x8 else
      if q = back fp 8 then s.getReg .x1 else
      s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,entryPushRun.res,memEval,Addr.eval,E.eval,old]
    rfl
  have diff {i j : ℕ} (hi : i≤104) (hj : j≤104) (h : i≠j) : back fp i ≠ back fp j := by
    rw [ne_eq,BitVec.toNat_eq,slot_nat room (by omega),slot_nat room (by omega)]
    have size := slot_nat room (d:=104) (by decide)
    have big := room.chainLow
    omega
  have saved : LowerLeaf.Saved s u fp := by
    intro r hr
    rw [mem]
    simp only [BuildFrame.saved,List.mem_cons,List.mem_nil_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=8) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=80) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=72) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=64) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=56) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=48) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=40) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=32) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=24) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=8) (j:=16) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=16) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=80) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=72) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=64) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=56) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=48) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=40) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=32) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=16) (j:=24) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=24) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=80) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=72) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=64) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=56) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=48) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=40) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=24) (j:=32) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=32) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=32) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=32) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=32) (j:=80) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=32) (j:=72) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=32) (j:=64) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=32) (j:=56) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=32) (j:=48) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=32) (j:=40) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=40) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=40) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=40) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=40) (j:=80) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=40) (j:=72) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=40) (j:=64) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=40) (j:=56) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=40) (j:=48) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=48) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=48) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=48) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=48) (j:=80) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=48) (j:=72) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=48) (j:=64) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=48) (j:=56) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=56) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=56) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=56) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=56) (j:=80) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=56) (j:=72) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=56) (j:=64) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=64) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=64) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=64) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=64) (j:=80) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=64) (j:=72) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=72) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=72) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=72) (j:=88) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=72) (j:=80) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=80) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=80) (j:=96) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=80) (j:=88) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=88) (j:=104) (by decide) (by decide) (by decide)),
        if_neg (diff (i:=88) (j:=96) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_neg (diff (i:=96) (j:=104) (by decide) (by decide) (by decide)),
        if_pos rfl]
    · dsimp only [BuildFrame.saveOffset]
      rw [if_pos rfl]
    · exact h.elim
  have roomOut (q : Word) (hq : q.toNat < fp.toNat-104 ∨ fp.toNat ≤ q.toNat)
      {d : ℕ} (hd : d ≤ 104) (pos : 0<d) : q ≠ back fp d := by
    rw [ne_eq,BitVec.toNat_eq,slot_nat room (by omega)]
    have big := room.chainLow
    omega
  have frame (q : Word) (hq : q.toNat < fp.toNat-104 ∨ fp.toNat ≤ q.toNat) : u.getMem q = s.getMem q := by
    rw [mem]
    simp only [if_neg (roomOut q hq (d:=8) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=16) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=24) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=32) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=40) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=48) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=56) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=64) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=72) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=80) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=88) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=96) (by decide) (by decide)),
      if_neg (roomOut q hq (d:=104) (by decide) (by decide))]
  have top : u.getReg .x8 = fp := by
    simpa only [u,Result.toState,SymState.toState_getReg,entryPushRun.res,RegFile.get,E.eval,BinOp.eval] using old
  exact ⟨u,symRun_sound entryPushRun entryPush_at s pc ob,⟨base,top,saved,fun q hq _ => frame q hq⟩,
    ⟨rfl,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩,SymState.regsPreserved rfl _ _⟩

theorem pack_entry {s : MachineState} {fp : Word} (room : LowerLeaf.Room fp)
    (deep : 12856328 < fp.toNat) (pc : s.pc=0x62e4) (old : s.getReg .x2=fp) :
    ∃ u, Steps signImage s 1069 1069 u ∧ PackEntry s u fp ∧ AccumClear u 350 ∧
      RegsPreserved [.x2,.x8,.x10,.x11] s u := by
  obtain ⟨t,ht,tPush,tClear,tReg⟩ := push_pack room pc old
  obtain ⟨u,hu,uClear,uReg,uMem⟩ := accumClear_steps (n:=350) tClear (by decide)
  have ur : RegsPreserved [.x2,.x8,.x10,.x11] s u :=
    tReg.trans uReg (fun _ h => h) (fun r h => by simp at h ⊢; tauto)
  have links : LowerLeaf.Saved s u fp := by
    intro r hr
    have hd : BuildFrame.saveOffset r ≤ 104 := by cases r <;> decide
    have haddr := slot_nat room (d:=BuildFrame.saveOffset r) (by omega)
    exact (uMem _ (.inr (by omega))).trans (tPush.saved r hr)
  exact ⟨u,ht.trans hu,⟨(uReg _ (by decide)).trans tPush.stack,
    (uReg _ (by decide)).trans tPush.frame,links,fun q hq ha => (uMem q ha).trans (tPush.outside q hq ha)⟩,uClear,ur⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def prepareStreamCopyCode : List (BitVec 32) := [
  0x00c435b7#32, 0xba058593#32, 0x1d058613#32]

shrincs_block prepareStreamCopyRun := symRun {noAlias := true} prepareStreamCopyCode 0x6814#64 3

theorem prepareStreamCopy_at : CodeAt signImage 0x6814#64 prepareStreamCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def streamCopyCellCode : List (BitVec 32) := [
  0x0007b683#32, 0x00d5b023#32, 0x0007b023#32, 0x00858593#32, 0x00878793#32,
  0xfec596e3#32]

shrincs_block streamCopyCellRun := symRun {noAlias := true} streamCopyCellCode 0x6820#64 6

theorem streamCopyCell_at : CodeAt signImage 0x6820#64 streamCopyCellCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def bodySetupCode : List (BitVec 32) := [
  0x13400593#32, 0x13300993#32, 0x08600613#32, 0x03200693#32, 0x00c43737#32,
  0xd9070713#32, 0x00c427b7#32, 0x0b078793#32, 0x7ff70813#32, 0x2c980813#32,
  0x04000893#32, 0x15900293#32, 0x00c42337#32, 0x15800393#32, 0x08e00e13#32,
  0x08900e93#32, 0x01000f37#32, 0xd3af0f13#32, 0x08500f93#32, 0x03100493#32,
  0x00c0006f#32]

shrincs_block bodySetupRun := symRun {noAlias := true} bodySetupCode 0x6838#64 21

theorem bodySetup_at : CodeAt signImage 0x6838#64 bodySetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def bodyNextCode : List (BitVec 32) := [
  0xfff58993#32, 0x20058e63#32]

shrincs_block bodyNextRun := symRun {noAlias := true} bodyNextCode 0x688c#64 2

theorem bodyNext_at : CodeAt signImage 0x688c#64 bodyNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def StreamCopyFrame (s u : MachineState) : Prop :=
  ∀ q, (q.toNat < 12853424 ∨ 12853888 ≤ q.toNat) →
    (q.toNat < 12856224 ∨ 12856688 ≤ q.toNat) → u.getMem q = s.getMem q

structure StreamCopy (s : MachineState) (data : ℕ → Word) (i : ℕ) : Prop where
  pc : s.pc = if i = 58 then 0x6838 else 0x6820
  src : s.getReg .x15 = accumAt i
  dst : s.getReg .x11 = Span.stream.atWord i
  stop : s.getReg .x12 = Span.stream.atWord 58
  pending : ∀ j, i ≤ j → j < 58 → s.getMem (accumAt j) = data j
  copied : ∀ j < i, s.getMem (Span.stream.atWord j) = data j
  blank : ∀ j < i, s.getMem (accumAt j) = 0

theorem streamCopyNat {i : ℕ} (hi : i ≤ 58) :
    (Span.stream.atWord i).toNat = 12856224+8*i := Span.srcEnd .stream hi

theorem streamCopy_step {s : MachineState} {data : ℕ → Word} {i : ℕ}
    (hi : i < 58) (h : StreamCopy s data i) :
    ∃ u, Steps signImage s 6 6 u ∧ StreamCopy u data (i+1) ∧
      RegsPreserved [.x11,.x13,.x15] s u ∧
      ∀ q, q ≠ accumAt i → q ≠ Span.stream.atWord i → u.getMem q = s.getMem q := by
  let u := streamCopyCellRun.res.toState s
  have srcValid : accessValid (accumAt i) 8 = true := Routing.cell_valid accumRoom (by omega)
  have dstValid : accessValid (Span.stream.atWord i) 8 = true :=
    Routing.cell_valid (Span.room .stream) hi
  have proof : streamCopyCellRun.res.obligs s := by
    simp only [Result.obligs,streamCopyCellRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.src,h.dst,
      show 0#64=(0:Word) from rfl,add_zero,srcValid,dstValid,and_self]
  have eq : s.getReg .x11 + 8#64 = s.getReg .x12 ↔ i+1=58 := by
    rw [h.dst,h.stop,Span.atWord,Routing.cell_next]
    change Span.stream.atWord (i+1) = Span.stream.atWord 58 ↔ _
    rw [BitVec.toNat_eq,streamCopyNat (by omega),streamCopyNat (by decide)]
    omega
  have pc : u.pc = if i+1=58 then 0x6838 else 0x6820 := by
    simp only [u,Result.toState,SymState.toState_pc,streamCopyCellRun.res,E.eval,BinOp.eval,CmpOp.eval,
      bne_iff_ne,ne_eq,eq,ite_not]
    split <;> rfl
  have mem (q : Word) : u.getMem q =
      if q=accumAt i then 0 else if q=Span.stream.atWord i then data i else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,streamCopyCellRun.res,memEval,Addr.eval,E.eval,
      show 0#64=(0:Word) from rfl,add_zero,h.src,h.dst,h.pending i le_rfl hi]
  have outSrc (j : ℕ) (hj : j ≤ 58) : accumAt j ≠ Span.stream.atWord i := by
    rw [ne_eq,BitVec.toNat_eq,accumNat (by omega),streamCopyNat (by omega)]; omega
  have outDst (j : ℕ) (hj : j ≤ 58) : Span.stream.atWord j ≠ accumAt i := by
    rw [ne_eq,BitVec.toNat_eq,streamCopyNat hj,accumNat (by omega)]; omega
  have sameSrc (j : ℕ) (hj : j ≤ 58) (ne : j ≠ i) : accumAt j ≠ accumAt i :=
    Routing.cell_ne accumRoom (by omega) (by omega) ne
  have sameDst (j : ℕ) (hj : j ≤ 58) (ne : j ≠ i) : Span.stream.atWord j ≠ Span.stream.atWord i :=
    Routing.cell_ne (Span.room .stream) hj (Nat.le_of_lt hi) ne
  refine ⟨u,symRun_sound streamCopyCellRun streamCopyCell_at s (h.pc.trans (if_neg hi.ne)) proof,
    ⟨pc,?_,?_,h.stop,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
  · change s.getReg .x15 + 8#64 = _
    rw [h.src,accumAt,Routing.cell_next]; rfl
  · change s.getReg .x11 + 8#64 = _
    rw [h.dst,Span.atWord,Routing.cell_next]; rfl
  · intro j hj hn
    rw [mem,if_neg (sameSrc j (by omega) (by omega)),if_neg (outSrc j (by omega))]
    exact h.pending j (by omega) hn
  · intro j hj
    rw [mem,if_neg (outDst j (by omega))]
    by_cases he : j = i
    · subst j; rw [if_pos rfl]
    · rw [if_neg (sameDst j (by omega) he)]; exact h.copied j (by omega)
  · intro j hj
    rw [mem]
    by_cases he : j = i
    · subst j; rw [if_pos rfl]
    · rw [if_neg (sameSrc j (by omega) he),if_neg (outSrc j (by omega))]
      exact h.blank j (by omega)
  · intro q ha hb
    rw [mem,if_neg ha,if_neg hb]

theorem streamCopy_steps {s : MachineState} {data : ℕ → Word} {i n : ℕ}
    (h : StreamCopy s data i) (hn : i+n ≤ 58) :
    ∃ u, Steps signImage s (6*n) (6*n) u ∧ StreamCopy u data (i+n) ∧
      RegsPreserved [.x11,.x13,.x15] s u ∧ StreamCopyFrame s u := by
  induction n generalizing s i with
  | zero => exact ⟨s,Steps.refl s,h,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,hv,vCur,vReg,vMem⟩ := streamCopy_step (by omega : i<58) h
    obtain ⟨u,hu,uCur,uReg,uMem⟩ := ih vCur (by omega)
    rw [show 6*(n+1)=6+6*n by omega,show i+(n+1)=i+1+n by omega]
    refine ⟨u,hv.trans hu,uCur,vReg.trans uReg (fun _ h => h) (fun _ h => h),
      fun q ha ht => (uMem q ha ht).trans (vMem q ?_ ?_)⟩
    · rw [ne_eq,BitVec.toNat_eq,accumNat (by omega)]; omega
    · rw [ne_eq,BitVec.toNat_eq,streamCopyNat (by omega)]; omega

theorem save_stream {s : MachineState} {data : ℕ → Word}
    (pc : s.pc=0x6814) (src : s.getReg .x15=accumBase)
    (words : ∀ j<58, s.getMem (accumAt j) = data j) :
    ∃ u, Steps signImage s 351 351 u ∧ StreamCopy u data 58 ∧
      RegsPreserved [.x11,.x12,.x13,.x15] s u ∧ StreamCopyFrame s u := by
  let t := prepareStreamCopyRun.res.toState s
  have init : StreamCopy t data 0 :=
    ⟨rfl,src,rfl,rfl,fun j _ hj => words j hj,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨u,hu,uCur,uReg,uMem⟩ := streamCopy_steps (n:=58) init (by decide)
  refine ⟨u,(symRun_sound prepareStreamCopyRun prepareStreamCopy_at s pc trivial).trans hu,uCur,
    ?_,uMem⟩
  exact (SymState.regsPreserved (clob:=[.x11,.x12,.x13,.x15]) rfl _ _).trans uReg
    (fun _ h => h) (fun r h => by simp at h ⊢; tauto)

theorem setup_body {s : MachineState} (pc : s.pc=0x6838) :
    ∃ u, Steps signImage s 21 21 u ∧ u.pc=0x6894 ∧ RoundSetup u ∧
      u.getReg .x11=308 ∧ u.getReg .x19=307 ∧ u.getReg .x12=134 ∧ u.getReg .x13=50 ∧
      u.getReg .x28=142 ∧ u.getReg .x29=137 ∧ u.getReg .x30=16776506 ∧
      u.getReg .x31=133 ∧ u.getReg .x9=49 ∧
      u.getReg .x10=s.getReg .x10 ∧ u.getReg .x2=s.getReg .x2 ∧ u.mem=s.mem :=
  ⟨bodySetupRun.res.toState s,symRun_sound bodySetupRun bodySetup_at s pc trivial,
    rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exit_body {s : MachineState} (pc : s.pc=0x688c) (done : s.getReg .x11=0) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc=0x6aac ∧
      RegsPreserved [.x19] s u ∧ u.mem=s.mem := by
  let u := bodyNextRun.res.toState s
  have upc : u.pc=0x6aac := by
    simp only [u,Result.toState,SymState.toState_pc,bodyNextRun.res,E.eval,CmpOp.eval,done]
    rfl
  exact ⟨u,symRun_sound bodyNextRun bodyNext_at s pc trivial,upc,SymState.regsPreserved rfl _ _,rfl⟩

theorem bodyWords_of_limbs {t : MachineState} {xs : ℕ → Word} {body : WireBody}
    (data : AccumWords t xs) (value : limbValue xs 345 = body.toNat) :
    ∀ j < 285, t.getMem (Span.body.atWord j) = wireWord body j := by
  intro j hj
  have width : BitVec.ofNat (64*345) (limbValue xs 345) = body.setWidth (64*345) := by
    apply BitVec.eq_of_toNat_eq
    rw [value,BitVec.toNat_ofNat,BitVec.toNat_setWidth]
  have word := limbValue_word (xs:=xs) (n:=345) (j:=j) (by omega)
  rw [width, wireWord,BitVec.extractLsb'_setWidth_of_le (by omega)] at word
  exact (data j (by omega)).trans word.symm

theorem finish_pack_body {s t : MachineState} {fp : Word} {x : ParsedSig} {xs : ℕ → Word}
    (room : LowerLeaf.Room fp) (deep : 12859576 < fp.toNat)
    (old : s.getReg .x2 = fp) (sp : t.getReg .x2 = adjusted fp) (link : LowerLeaf.Saved s t fp)
    (pc : t.pc = 0x688c) (done : t.getReg .x11 = 0)
    (lo : t.getMem nonceLoAddr = wireWord (noncePart x) 0)
    (hi : t.getMem nonceHiAddr = wireWord (noncePart x) 1)
    (ctr : t.getMem counterAddr = (ctrPart x).setWidth 64)
    (rawStream : ∀ j < 58, t.getMem (Span.stream.atWord j) = wireWord (streamPart x) j)
    (data : AccumWords t xs) (value : limbValue xs 345 = (bodyPart x).toNat) :
    ∃ u, Steps signImage t 6592 6592 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x2 = fp ∧ (∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r) ∧
      SignatureWords u (encode x) ∧ readBuffer u 80 SZ = encode x ∧
      (∀ q, signatureSlot q → tempFrame q → u.getMem q = t.getMem q) := by
  obtain ⟨v,hv,vpc,vReg,vMem⟩ := exit_body pc done
  have newLink : LowerLeaf.Saved s v fp := fun r hr => (congrFun vMem _).trans (link r hr)
  have hLo : headerLow (v.getMem nonceLoAddr) (v.getMem nonceHiAddr) = wireWord (headerPart x) 0 := by
    change headerLow (v.mem nonceLoAddr) (v.mem nonceHiAddr) = _
    rw [vMem]
    exact (congrArg₂ headerLow lo hi).trans (headerLow_part x)
  have hHi : headerHigh (v.getMem nonceLoAddr) (v.getMem nonceHiAddr) (v.getMem counterAddr) =
      wireWord (headerPart x) 1 := by
    change headerHigh (v.mem nonceLoAddr) (v.mem nonceHiAddr) (v.mem counterAddr) = _
    rw [vMem]
    exact (congrArg₂ (fun lo hi => headerHigh lo hi (t.getMem counterAddr)) lo hi).trans
      ((congrArg (headerHigh _ _) ctr).trans (headerHigh_part x))
  obtain ⟨u,hu,ret,stack,reg,sig,read,mem⟩ := assemble_encode_return room deep old
    ((vReg .x2 (by decide)).trans sp) newLink vpc hLo hHi
    (fun j hj => (congrFun vMem _).trans (rawStream j hj))
    (fun j hj => (congrFun vMem _).trans (bodyWords_of_limbs data value j hj))
  exact ⟨u,hv.trans hu,ret,stack,reg,sig,read,fun q hs ht => (mem q hs ht).trans (congrFun vMem _)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def dispatchHeadCode : List (BitVec 32) := [
  0x00058913#32, 0x00098593#32, 0x05266263#32]

shrincs_block dispatchHeadRun := symRun {noAlias := true} dispatchHeadCode 0x6894#64 3

theorem dispatchHead_at : CodeAt signImage 0x6894#64 dispatchHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def dispatchLimbTestCode : List (BitVec 32) := [
  0x00100a93#32, 0x00100993#32, 0x00d96463#32]

shrincs_block dispatchLimbTestRun := symRun {noAlias := true} dispatchLimbTestCode 0x68a0#64 3

theorem dispatchLimbTest_at : CodeAt signImage 0x68a0#64 dispatchLimbTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def dispatchLimbHighCode : List (BitVec 32) := [
  0x00700993#32]

shrincs_block dispatchLimbHighRun := symRun {noAlias := true} dispatchLimbHighCode 0x68ac#64 1

theorem dispatchLimbHigh_at : CodeAt signImage 0x68ac#64 dispatchLimbHighCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def dispatchLimbLoadCode : List (BitVec 32) := [
  0x01298933#32, 0x00391993#32, 0x00591913#32, 0x41390933#32, 0x012509b3#32,
  0x0089bb03#32, 0x00000913#32, 0x0009ba03#32, 0x007b1b13#32, 0x007b5993#32,
  0x07900b13#32, 0x0bc0006f#32]

shrincs_block dispatchLimbLoadRun := symRun {noAlias := true} dispatchLimbLoadCode 0x68b0#64 12

theorem dispatchLimbLoad_at : CodeAt signImage 0x68b0#64 dispatchLimbLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem dispatch_index {s : MachineState} {i : ℕ} (hi : i ≤ 308) (hp : 0 < i)
    (pc : s.pc=0x688c) (idx : s.getReg .x11=BitVec.ofNat 64 i) (cutoff : s.getReg .x12=134) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if i ≤ 134 then 0x68a0 else 0x68e0) ∧
      u.getReg .x18 = BitVec.ofNat 64 i ∧ u.getReg .x11 = BitVec.ofNat 64 (i-1) ∧
      RegsPreserved [.x11,.x18,.x19] s u ∧ u.mem=s.mem := by
  let v := bodyNextRun.res.toState s
  have nz : s.getReg .x11 ≠ 0#64 := by
    rw [idx,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i<2^64 by omega)]
    change i ≠ 0
    omega
  have vpc : v.pc=0x6894 := by
    simp only [v,Result.toState,SymState.toState_pc,bodyNextRun.res,E.eval,CmpOp.eval,
      beq_iff_eq,nz,if_false]
    rfl
  let u := dispatchHeadRun.res.toState v
  have guard : (v.getReg .x12).ult (v.getReg .x11) = true ↔ 134 < i := by
    change (s.getReg .x12).ult (s.getReg .x11) = true ↔ _
    rw [cutoff,idx,BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i<2^64 by omega)]
    rfl
  have upc : u.pc = (if i ≤ 134 then 0x68a0 else 0x68e0) := by
    simp only [u,Result.toState,SymState.toState_pc,dispatchHeadRun.res,E.eval,CmpOp.eval,guard]
    split <;> rename_i h
    · rw [if_neg (by omega)]
      rfl
    · rw [if_pos (by omega)]
      rfl
  have dec : u.getReg .x11 = BitVec.ofNat 64 (i-1) := by
    change s.getReg .x11 + 18446744073709551615#64 = _
    rw [idx,show 18446744073709551615#64 = -(BitVec.ofNat 64 1) from rfl,← sub_eq_add_neg]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)
  have reg : RegsPreserved [.x11,.x18] v u := SymState.regsPreserved rfl _ _
  have prev : RegsPreserved [.x19] s v := SymState.regsPreserved rfl _ _
  have hv : Steps signImage s 2 2 v := symRun_sound bodyNextRun bodyNext_at s pc trivial
  have hu : Steps signImage v 3 3 u := symRun_sound dispatchHeadRun dispatchHead_at v vpc trivial
  have regs : RegsPreserved [.x11,.x18,.x19] s u := by
    intro r hr
    have short₁ : r ∉ [.x19] := fun h => hr (List.mem_cons_of_mem .x11 (List.mem_cons_of_mem .x18 h))
    have short₂ : r ∉ [.x11,.x18] := fun h => hr (List.mem_append_left [Reg.x19] h)
    exact (reg r short₂).trans (prev r short₁)
  exact ⟨u,hv.trans hu,upc,idx,dec,regs,rfl⟩

def fieldAddr (base : Word) (idx : ℕ) : Word := base + BitVec.ofNat 64 (24*idx)

theorem fieldAddr_alu (base : Word) (idx : ℕ) :
    base + ((BitVec.ofNat 64 idx <<< (5:ℕ)) - (BitVec.ofNat 64 idx <<< (3:ℕ))) =
      fieldAddr base idx := by
  rw [fieldAddr,BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 5 = BitVec.ofNat 64 32 from rfl,
    show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl,
    BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,BitVec.ofNat_sub_ofNat]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have h : idx * 8 ≤ idx*32 := by omega
  rw [show 2^64 - idx*8 % 2^64 + idx*32 =
      2^64 + 24*idx + idx*8 / 2^64 * 2^64 by
        have := Nat.mod_add_div (idx*8) (2^64)
        omega, Nat.add_mul_mod_self_right,Nat.add_mod_left]

def limbIndex (i : ℕ) : ℕ := i + if i < 50 then 1 else 7

theorem dispatch_limb {s : MachineState} {i : ℕ} {base : Word}
    (hi : i ≤ 134) (pc : s.pc=0x68a0) (idx : s.getReg .x18=BitVec.ofNat 64 i)
    (ptr : s.getReg .x10=base) (cutoff : s.getReg .x13=50)
    (validLo : accessValid (fieldAddr base (limbIndex i)) 8=true)
    (validHi : accessValid (fieldAddr base (limbIndex i)+8#64) 8=true) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 16 ∧ u.pc=0x6998 ∧
      u.getReg .x21=1 ∧ u.getReg .x22=121 ∧
      u.getReg .x20=s.getMem (fieldAddr base (limbIndex i)) ∧
      u.getReg .x19=(s.getMem (fieldAddr base (limbIndex i)+8#64) <<< (7:ℕ)) >>> (7:ℕ) ∧
      u.getReg .x18=0 ∧ RegsPreserved roundRegs s u ∧ u.mem=s.mem := by
  let v := dispatchLimbTestRun.res.toState s
  have guard : (s.getReg .x18).ult (s.getReg .x13) = true ↔ i<50 := by
    rw [idx,cutoff,BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i<2^64 by omega)]
    rfl
  have vpc : v.pc = if i<50 then 0x68b0 else 0x68ac := by
    simp only [v,Result.toState,SymState.toState_pc,dispatchLimbTestRun.res,E.eval,CmpOp.eval,guard]
    split <;> rfl
  have vr : Steps signImage s 3 3 v := symRun_sound dispatchLimbTestRun dispatchLimbTest_at s pc trivial
  have keepV : RegsPreserved [.x19,.x21] s v := SymState.regsPreserved rfl _ _
  have dispatch : ∃ t k, Steps signImage s k k t ∧ k≤4 ∧ t.pc=0x68b0 ∧
      t.getReg .x19=BitVec.ofNat 64 (if i<50 then 1 else 7) ∧ t.getReg .x21=1 ∧
      RegsPreserved [.x19,.x21] s t ∧ t.mem=s.mem := by
    by_cases h : i<50
    · exact ⟨v,3,vr,by decide,vpc.trans (if_pos h),by rw [if_pos h]; rfl,rfl,keepV,rfl⟩
    · let t := dispatchLimbHighRun.res.toState v
      have tr := symRun_sound dispatchLimbHighRun dispatchLimbHigh_at v (vpc.trans (if_neg h)) trivial
      have rt : RegsPreserved [.x19,.x21] v t := SymState.regsPreserved rfl _ _
      exact ⟨t,4,vr.trans tr,by decide,rfl,by rw [if_neg h]; rfl,rfl,
        keepV.trans rt (fun _ h => h) (fun _ h => h),rfl⟩
  obtain ⟨t,k,run,hk,tpc,offs,one,tr,tMem⟩ := dispatch
  let u := dispatchLimbLoadRun.res.toState t
  have addr :
      t.getReg .x10 + (((t.getReg .x19+t.getReg .x18) <<< (5:ℕ)) -
        ((t.getReg .x19+t.getReg .x18) <<< (3:ℕ))) = fieldAddr base (limbIndex i) := by
    rw [tr .x10 (by decide),ptr,tr .x18 (by decide),idx,offs,← BitVec.ofNat_add,Nat.add_comm]
    exact fieldAddr_alu _ _
  have ob : dispatchLimbLoadRun.res.obligs t := by
    simp only [Result.obligs,dispatchLimbLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (5#64).toNat%64=5 from rfl,show (3#64).toNat%64=3 from rfl,
      show 0#64=(0:Word) from rfl,add_zero,addr,validLo,validHi,and_self]
  have rr : RegsPreserved [.x18,.x19,.x20,.x22] t u := SymState.regsPreserved rfl _ _
  have regs : RegsPreserved roundRegs s u := tr.trans rr
    (fun r h => by simp [roundRegs] at h ⊢; tauto) (fun r h => by simp [roundRegs] at h ⊢; tauto)
  refine ⟨u,k+12,run.trans (symRun_sound dispatchLimbLoadRun dispatchLimbLoad_at t tpc ob),
    by omega,rfl,one,rfl,?_,?_,rfl,regs,tMem⟩
  · change t.getMem (t.getReg .x10 + (((t.getReg .x19+t.getReg .x18) <<< (5:ℕ)) -
      ((t.getReg .x19+t.getReg .x18) <<< (3:ℕ)))) = _
    rw [addr]
    exact congrFun tMem _
  · change (t.getMem (t.getReg .x10 + (((t.getReg .x19+t.getReg .x18) <<< (5:ℕ)) -
      ((t.getReg .x19+t.getReg .x18) <<< (3:ℕ))) + 8#64) <<< (7:ℕ)) >>> (7:ℕ) = _
    rw [addr]
    have hmem : t.getMem (fieldAddr base (limbIndex i)+8#64) = s.getMem _ := congrFun tMem _
    rw [hmem]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


structure PackDigit where
  factor : Word
  shift : ℕ
  a : Word
  b : Word
  c : Word

def PackDigit.apply (op : PackDigit) (v : ℕ) : ℕ :=
  v * op.factor.toNat * 2^op.shift + limbValue (firstThree op.a op.b op.c) 3

def packFold (ops : ℕ → PackDigit) : ℕ → ℕ → ℕ
  | 0, v => v
  | i+1, v => packFold ops i ((ops (i+1)).apply v)

theorem PackDigit.apply_mod (op : PackDigit) (v m : ℕ) :
    op.apply (v%m) % m = op.apply v % m := by
  unfold PackDigit.apply
  simp only [Nat.mul_assoc]
  rw [← Nat.mod_add_mod (v%m * _) m _,Nat.mod_mul_mod,Nat.mod_add_mod]

theorem packFold_mod (ops : ℕ → PackDigit) (n x m : ℕ) :
    packFold ops n (x % m) % m = packFold ops n x % m := by
  induction n generalizing x with
  | zero => simp [packFold]
  | succ n ih =>
    simp only [packFold]
    rw [← ih ((ops (n+1)).apply (x%m)),PackDigit.apply_mod,ih]

structure BodyControls (s : MachineState) (base : Word) : Prop where
  round : RoundSetup s
  table : s.getReg .x10 = base
  low : s.getReg .x12 = 134
  splitLimb : s.getReg .x13 = 50
  mid : s.getReg .x28 = 142
  splitMid : s.getReg .x29 = 137
  desc : s.getReg .x30 = 16776506
  high : s.getReg .x31 = 133
  splitHead : s.getReg .x9 = 49

def bodyLoopRegs : List Reg := .x11 :: roundRegs

theorem BodyControls.keep {s u : MachineState} {base : Word}
    (h : BodyControls s base) (r : RegsPreserved bodyLoopRegs s u) : BodyControls u base :=
  ⟨⟨(r .x15 (by decide)).trans h.round.src,(r .x14 (by decide)).trans h.round.dst,
      (r .x16 (by decide)).trans h.round.stop,(r .x17 (by decide)).trans h.round.width,
      (r .x5 (by decide)).trans h.round.count,(r .x6 (by decide)).trans h.round.base,
      (r .x7 (by decide)).trans h.round.last⟩,
    (r .x10 (by decide)).trans h.table,(r .x12 (by decide)).trans h.low,
    (r .x13 (by decide)).trans h.splitLimb,(r .x28 (by decide)).trans h.mid,
    (r .x29 (by decide)).trans h.splitMid,(r .x30 (by decide)).trans h.desc,
    (r .x31 (by decide)).trans h.high,(r .x9 (by decide)).trans h.splitHead⟩

theorem RoundFrame.refl (s : MachineState) : RoundFrame s s :=
  fun _ _ _ => rfl

theorem RoundFrame.trans {s t u : MachineState} (h : RoundFrame s t) (k : RoundFrame t u) :
    RoundFrame s u :=
  fun q ha ht => (k q ha ht).trans (h q ha ht)

structure BodyAt (s : MachineState) (base : Word) (i : ℕ) : Prop where
  pc : s.pc = 0x688c
  ix : s.getReg .x11 = BitVec.ofNat 64 i
  control : BodyControls s base

def BodyRound (s u : MachineState) (base : Word) (i : ℕ) (xs ys : ℕ → Word) (op : PackDigit) : Prop :=
  BodyAt u base (i-1) ∧ AccumWords u ys ∧ limbValue ys 345 = op.apply (limbValue xs 345)%limbBase^345 ∧
    RegsPreserved bodyLoopRegs s u ∧ RoundFrame s u

/-- Assemble the verified arithmetic round with a selector which reads a digit and decrements
the loop register. The selector is responsible for preservation of the data and control registers. -/
theorem body_round_of_select {s : MachineState} {base : Word} {i : ℕ} {xs : ℕ → Word} {op : PackDigit}
    (ctrl : BodyControls s base) (data : AccumWords s xs) (bound : op.shift ≤ 121)
    (select : ∃ t k, Steps signImage s k k t ∧ k ≤ 32 ∧ t.pc = 0x6998 ∧
      t.getReg .x11=BitVec.ofNat 64 (i-1) ∧ t.getReg .x21=op.factor ∧
      t.getReg .x22=BitVec.ofNat 64 op.shift ∧ t.getReg .x20=op.a ∧
      t.getReg .x19=op.b ∧ t.getReg .x18=op.c ∧ RegsPreserved bodyLoopRegs s t ∧ t.mem=s.mem) :
    ∃ u n k ys, Steps signImage s n k u ∧ n ≤ 12111 ∧ k ≤ 14181 ∧ BodyRound s u base i xs ys op := by
  obtain ⟨t,k,ht,hk,pc,ix,fac,sh,a,b,c,reg,mem⟩ := select
  obtain ⟨u,n,z,ys,hu,hn,hz,upc,udata,num,ur,frame⟩ :=
    pack_round pc (ctrl.keep reg).round bound fac sh a b c
      (fun j hj => (congrFun mem _).trans (data j hj))
  have allRegs : RegsPreserved bodyLoopRegs s u := reg.trans ur
    (fun _ h => h) (fun r h => by simp [bodyLoopRegs] at h ⊢; tauto)
  exact ⟨u,k+n,k+z,ys,ht.trans hu,by omega,by omega,
    ⟨⟨upc,(ur .x11 (by decide)).trans ix,ctrl.keep allRegs⟩,udata,num,allRegs,
      fun q ha hb => (frame q ha hb).trans (congrFun mem q)⟩⟩

/-- Run the concrete body loop down to its terminal branch, given a verified instruction
selector for each live digit. The stable predicate is available for the selector's input memory. -/
theorem body_loop {base : Word} {ops : ℕ → PackDigit} {Stable : MachineState → Prop}
    (round : ∀ {s : MachineState} {i : ℕ} {xs : ℕ → Word},
      0 < i → i ≤ 308 → BodyAt s base i → Stable s → AccumWords s xs →
      ∃ u n k ys, Steps signImage s n k u ∧ n ≤ 12111 ∧ k ≤ 14181 ∧ BodyRound s u base i xs ys (ops i))
    (stable : ∀ {s u : MachineState}, Stable s → RoundFrame s u → Stable u)
    {s : MachineState} {i : ℕ} {xs : ℕ → Word} (hi : i ≤ 308) (atIx : BodyAt s base i)
    (fixed : Stable s) (data : AccumWords s xs) :
    ∃ u n k ys, Steps signImage s n k u ∧ n ≤ 12111*i+2 ∧ k ≤ 14181*i+2 ∧ u.pc=0x6aac ∧
      AccumWords u ys ∧ limbValue ys 345 = packFold ops i (limbValue xs 345)%limbBase^345 ∧
      RegsPreserved bodyLoopRegs s u ∧ RoundFrame s u := by
  induction i generalizing s xs with
  | zero =>
    obtain ⟨u,hu,upc,regs,mem⟩ := exit_body atIx.pc atIx.ix
    refine ⟨u,2,2,xs,hu,by simp,by simp,upc,fun j hj => (congrFun mem _).trans (data j hj),?_,
      ?_,fun q _ _ => congrFun mem q⟩
    · exact (Nat.mod_eq_of_lt (limbValue_lt _ _)).symm
    · intro r hr
      exact regs r (by simp [bodyLoopRegs,roundRegs] at hr ⊢; tauto)
  | succ i ih =>
    obtain ⟨t,n,k,mid,ht,hn,hk,cur,words,exact,reg,frame⟩ :=
      round (Nat.zero_lt_succ _) hi atIx fixed data
    obtain ⟨u,m,z,ys,hu,hm,hz,upc,udata,num,ur,uf⟩ :=
      ih (by omega) cur (stable fixed frame) words
    refine ⟨u,n+m,k+z,ys,ht.trans hu,by omega,by omega,upc,udata,?_,
      reg.trans ur (fun _ h => h) (fun _ h => h), frame.trans uf⟩
    rw [num,exact,packFold_mod,packFold]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def classifyMidCode : List (BitVec 32) := [
  0x052e6263#32]

shrincs_block classifyMidRun := symRun {noAlias := true} classifyMidCode 0x68e0#64 1

theorem classifyMid_at : CodeAt signImage 0x68e0#64 classifyMidCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def midTestCode : List (BitVec 32) := [
  0xf7900993#32, 0x01d96463#32]

shrincs_block midTestRun := symRun {noAlias := true} midTestCode 0x68e4#64 2

theorem midTest_at : CodeAt signImage 0x68e4#64 midTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def midAdjustCode : List (BitVec 32) := [
  0xfaa00993#32]

shrincs_block midAdjustRun := symRun {noAlias := true} midAdjustCode 0x68ec#64 1

theorem midAdjust_at : CodeAt signImage 0x68ec#64 midAdjustCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def midAddrCode : List (BitVec 32) := [0x01298933#32, 0x00291993#32, 0x013f09b3#32]

shrincs_block midAddrRun := symRun {noAlias := true} midAddrCode 0x68f0#64 3

theorem midAddr_at : CodeAt signImage 0x68f0#64 midAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem midShift_at : CodeAt signImage 0x68fc#64 [0x0009db03#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem midFactor_at : CodeAt signImage 0x6900#64 [0x0029da83#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def midLoadCode : List (BitVec 32) := [
  0x00391993#32, 0x00591913#32, 0x41390933#32, 0x01250933#32, 0x00093a03#32,
  0x00893983#32, 0x01093903#32, 0x0780006f#32]

shrincs_block midLoadRun := symRun {noAlias := true} midLoadCode 0x6904#64 8

theorem midLoad_at : CodeAt signImage 0x6904#64 midLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def highTestCode : List (BitVec 32) := [
  0xf7190a13#32, 0x054fe463#32]

shrincs_block highTestRun := symRun {noAlias := true} highTestCode 0x6924#64 2

theorem highTest_at : CodeAt signImage 0x6924#64 highTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def headTestCode : List (BitVec 32) := [
  0xf7300993#32, 0x009a6463#32]

shrincs_block headTestRun := symRun {noAlias := true} headTestCode 0x692c#64 2

theorem headTest_at : CodeAt signImage 0x692c#64 headTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def headAdjustCode : List (BitVec 32) := [
  0xf7900993#32]

shrincs_block headAdjustRun := symRun {noAlias := true} headAdjustCode 0x6934#64 1

theorem headAdjust_at : CodeAt signImage 0x6934#64 headAdjustCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def headLoadCode : List (BitVec 32) := [
  0x01298933#32, 0x00391993#32, 0x00591913#32, 0x41390933#32, 0x01250933#32,
  0x00893a03#32, 0x01093a83#32, 0x00000b13#32, 0x00000913#32, 0x00000993#32,
  0x039a5a13#32, 0x007a9a93#32, 0x014aea33#32, 0x0280006f#32]

shrincs_block headLoadRun := symRun {noAlias := true} headLoadCode 0x6938#64 14

theorem headLoad_at : CodeAt signImage 0x6938#64 headLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def authLoadCode : List (BitVec 32) := [
  0xf7990913#32, 0x00391993#32, 0x00591913#32, 0x41390933#32, 0x01250933#32,
  0x00093a03#32, 0x00893983#32, 0x01093903#32, 0x00000b13#32]

shrincs_block authLoadRun := symRun {noAlias := true} authLoadCode 0x6970#64 9

theorem authLoad_at : CodeAt signImage 0x6970#64 authLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def factor135Code : List (BitVec 32) := [
  0x08700a93#32]

shrincs_block factor135Run := symRun {noAlias := true} factor135Code 0x6994#64 1

theorem factor135_at : CodeAt signImage 0x6994#64 factor135Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem wordUlt_small {i j : ℕ} (hi : i < 2^64) (hj : j < 2^64) :
    (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 j) = true ↔ i < j := by
  rw [BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

theorem word_add_neg {i j : ℕ} (hj : j < 2^64) (h : j ≤ i) :
    BitVec.ofNat 64 i + (-BitVec.ofNat 64 j) = BitVec.ofNat 64 (i-j) := by
  rw [← sub_eq_add_neg,BitVec.ofNat_sub_ofNat_of_le _ _ hj h]

theorem classify_mid {s : MachineState} {i : ℕ}
    (hi : i ≤ 308) (pc : s.pc=0x68e0) (idx : s.getReg .x18=BitVec.ofNat 64 i)
    (mid : s.getReg .x28=142) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc=(if i≤142 then 0x68e4 else 0x6924) ∧
      RegsPreserved [] s u ∧ u.mem=s.mem := by
  let u := classifyMidRun.res.toState s
  have guard : (s.getReg .x28).ult (s.getReg .x18) = true ↔ 142 < i := by
    rw [mid,idx]; exact wordUlt_small (by decide) (by omega)
  have upc : u.pc=(if i≤142 then 0x68e4 else 0x6924) := by
    simp only [u,Result.toState,SymState.toState_pc,classifyMidRun.res,E.eval,CmpOp.eval,guard]
    split <;> rename_i h
    · rw [if_neg (by omega)]; rfl
    · rw [if_pos (by omega)]; rfl
  exact ⟨u,symRun_sound classifyMidRun classifyMid_at s pc trivial,upc,SymState.regsPreserved rfl _ _,rfl⟩

theorem classify_high {s : MachineState} {i : ℕ} (held : 143 ≤ i) (hi : i ≤ 308)
    (pc : s.pc=0x6924) (idx : s.getReg .x18=BitVec.ofNat 64 i) (limit : s.getReg .x31=133) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc=(if i≤276 then 0x692c else 0x6970) ∧
      u.getReg .x20=BitVec.ofNat 64 (i-143) ∧ RegsPreserved [.x20] s u ∧ u.mem=s.mem := by
  let u := highTestRun.res.toState s
  have ix : s.getReg .x18 + 18446744073709551473#64 = BitVec.ofNat 64 (i-143) := by
    rw [idx]; exact word_add_neg (i:=i) (j:=143) (by decide) held
  have guard : (s.getReg .x31).ult (s.getReg .x18 + 18446744073709551473#64) = true ↔ 276 < i := by
    rw [limit,ix]
    change (BitVec.ofNat 64 133).ult _ = true ↔ _
    rw [wordUlt_small (by decide) (by omega)]; omega
  have upc : u.pc=(if i≤276 then 0x692c else 0x6970) := by
    simp only [u,Result.toState,SymState.toState_pc,highTestRun.res,E.eval,BinOp.eval,CmpOp.eval,guard]
    split <;> rename_i h
    · rw [if_neg (by omega)]; rfl
    · rw [if_pos (by omega)]; rfl
  exact ⟨u,symRun_sound highTestRun highTest_at s pc trivial,upc,ix,SymState.regsPreserved rfl _ _,rfl⟩

def midIndex (i : ℕ) : ℕ := if i < 137 then i-135 else i-86

def headIndex (i : ℕ) : ℕ := if i < 192 then i-141 else i-135

def descriptorAddr (i : ℕ) : Word := 16776506#64 + BitVec.ofNat 64 (4*midIndex i)

def readHalf (s : MachineState) (a : Word) : Word :=
  LoadKind.hu.fromWord (s.getMem (alignToDword a)) (byteOffset a)

theorem mid_adjust {s : MachineState} {i : ℕ} (hi : i ≤ 142)
    (pc : s.pc=0x68e4) (idx : s.getReg .x18=BitVec.ofNat 64 i) (cutoff : s.getReg .x29=137) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 3 ∧ u.pc=0x68f0 ∧
      u.getReg .x19 = -(BitVec.ofNat 64 (if i < 137 then 135 else 86)) ∧
      RegsPreserved [.x19] s u ∧ u.mem=s.mem := by
  let v := midTestRun.res.toState s
  have guard : (s.getReg .x18).ult (s.getReg .x29) = true ↔ i < 137 := by
    rw [idx,cutoff]; exact wordUlt_small (by omega) (by decide)
  have vpc : v.pc=(if i < 137 then 0x68f0 else 0x68ec) := by
    simp only [v,Result.toState,SymState.toState_pc,midTestRun.res,E.eval,CmpOp.eval,guard]
    split <;> rfl
  have hv := symRun_sound midTestRun midTest_at s pc trivial
  have vr : RegsPreserved [.x19] s v := SymState.regsPreserved rfl _ _
  by_cases h : i < 137
  · exact ⟨v,2,hv,by decide,vpc.trans (if_pos h),by rw [if_pos h]; rfl,vr,rfl⟩
  · let u := midAdjustRun.res.toState v
    have hu := symRun_sound midAdjustRun midAdjust_at v (vpc.trans (if_neg h)) trivial
    have ur : RegsPreserved [.x19] v u := SymState.regsPreserved rfl _ _
    exact ⟨u,3,hv.trans hu,by decide,rfl,by rw [if_neg h]; rfl,
      vr.trans ur (fun _ h => h) (fun _ h => h),rfl⟩

theorem head_adjust {s : MachineState} {i : ℕ} (hi : i ≤ 276)
    (pc : s.pc=0x692c) (idx : s.getReg .x20=BitVec.ofNat 64 (i-143)) (cutoff : s.getReg .x9=49) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 3 ∧ u.pc=0x6938 ∧
      u.getReg .x19 = -(BitVec.ofNat 64 (if i < 192 then 141 else 135)) ∧
      RegsPreserved [.x19] s u ∧ u.mem=s.mem := by
  let v := headTestRun.res.toState s
  have guard : (s.getReg .x20).ult (s.getReg .x9) = true ↔ i < 192 := by
    rw [idx,cutoff]
    change (_ : Word).ult (BitVec.ofNat 64 49) = true ↔ _
    rw [wordUlt_small (by omega) (by decide)]; omega
  have vpc : v.pc=(if i < 192 then 0x6938 else 0x6934) := by
    simp only [v,Result.toState,SymState.toState_pc,headTestRun.res,E.eval,CmpOp.eval,guard]
    split <;> rfl
  have hv := symRun_sound headTestRun headTest_at s pc trivial
  have vr : RegsPreserved [.x19] s v := SymState.regsPreserved rfl _ _
  by_cases h : i < 192
  · exact ⟨v,2,hv,by decide,vpc.trans (if_pos h),by rw [if_pos h]; rfl,vr,rfl⟩
  · let u := headAdjustRun.res.toState v
    have hu := symRun_sound headAdjustRun headAdjust_at v (vpc.trans (if_neg h)) trivial
    have ur : RegsPreserved [.x19] v u := SymState.regsPreserved rfl _ _
    exact ⟨u,3,hv.trans hu,by decide,rfl,by rw [if_neg h]; rfl,
      vr.trans ur (fun _ h => h) (fun _ h => h),rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem read_half_exact {s : MachineState} {pc : Word} {w : BitVec 32} {rd rs : Reg} {off : BitVec 12}
    (code : CodeAt signImage pc [w]) (decoded : decodeInstruction w = some (.base (.LHU rd rs off)))
    (here : s.pc = pc) (valid : accessValid (s.getReg rs + signExtend12 off) 2 = true) :
    Steps signImage s 1 1
      ((s.setReg rd (readHalf s (s.getReg rs + signExtend12 off))).setPC (s.pc + 4#64)) := by
  have hf : fetch signImage s = some (.base (.LHU rd rs off)) := (CodeAt.fetch code s here).trans decoded
  have he : ordinaryStep s (.base (.LHU rd rs off)) =
      some ((s.setReg rd (readHalf s (s.getReg rs + signExtend12 off))).setPC (s.pc + 4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,valid,if_true,execInstrBr]
    rfl
  exact Steps.step hf he (Steps.refl _)

theorem ofNat_shift2 (i : ℕ) : BitVec.ofNat 64 i <<< (2:ℕ) = BitVec.ofNat 64 (4*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 from rfl,
    BitVec.ofNat_mul_ofNat]
  congr 1
  omega

theorem word_index_add {i j : ℕ} (hj : j < 2^64) (h : j ≤ i) :
    (-BitVec.ofNat 64 j)+BitVec.ofNat 64 i = BitVec.ofNat 64 (i-j) := by
  rw [add_comm]
  exact word_add_neg hj h

structure SelectedDigit (s u : MachineState) (op : PackDigit) : Prop where
  pc : u.pc = 0x6998
  fac : u.getReg .x21 = op.factor
  sh : u.getReg .x22 = BitVec.ofNat 64 op.shift
  lo : u.getReg .x20 = op.a
  mid : u.getReg .x19 = op.b
  hi : u.getReg .x18 = op.c
  regs : RegsPreserved roundRegs s u
  sameMem : u.mem = s.mem

def memoryTriple (s : MachineState) (addr : Word) (factor : Word) (shift : ℕ) : PackDigit :=
  ⟨factor,shift,s.getMem addr,s.getMem (addr+8#64),s.getMem (addr+16#64)⟩

def midDigit (s : MachineState) (base : Word) (i : ℕ) : PackDigit :=
  memoryTriple s (fieldAddr base (midIndex i)) (readHalf s (descriptorAddr i+2#64))
    (readHalf s (descriptorAddr i)).toNat

def headDigit (s : MachineState) (base : Word) (i : ℕ) : PackDigit :=
  let p := fieldAddr base (headIndex i)
  ⟨135,0,(s.getMem (p+16#64) <<< (7:ℕ)) ||| (s.getMem (p+8#64) >>> (57:ℕ)),0,0⟩

def authDigit (s : MachineState) (base : Word) (i : ℕ) : PackDigit :=
  memoryTriple s (fieldAddr base (i-135)) 135 0

theorem mid_load {s : MachineState} {base : Word} {i : ℕ} (lo : 135 ≤ i)
    (pc : s.pc=0x68f0) (ix : s.getReg .x18=BitVec.ofNat 64 i)
    (offset : s.getReg .x19 = -BitVec.ofNat 64 (if i<137 then 135 else 86))
    (desc : s.getReg .x30=16776506) (ptr : s.getReg .x10=base)
    (validShift : accessValid (descriptorAddr i) 2 = true)
    (validFactor : accessValid (descriptorAddr i+2#64) 2 = true)
    (v0 : accessValid (fieldAddr base (midIndex i)) 8 = true)
    (v1 : accessValid (fieldAddr base (midIndex i)+8#64) 8 = true)
    (v2 : accessValid (fieldAddr base (midIndex i)+16#64) 8 = true) :
    ∃ u, Steps signImage s 13 13 u ∧ SelectedDigit s u (midDigit s base i) := by
  have add : s.getReg .x19 + s.getReg .x18 = BitVec.ofNat 64 (midIndex i) := by
    rw [offset,ix,midIndex]
    split <;> exact word_index_add (by decide) (by omega)
  let t := midAddrRun.res.toState s
  have runT : Steps signImage s 3 3 t := symRun_sound midAddrRun midAddr_at s pc trivial
  have pcT : t.pc=0x68fc := rfl
  have indexT : t.getReg .x18 = BitVec.ofNat 64 (midIndex i) := add
  have descT : t.getReg .x19 = descriptorAddr i := by
    change s.getReg .x30 + ((s.getReg .x19 + s.getReg .x18) <<< (2:ℕ)) = _
    rw [desc,add,ofNat_shift2]
    rfl
  let v := (t.setReg .x22 (readHalf t (t.getReg .x19 + signExtend12 0#12))).setPC (t.pc+4#64)
  have runV : Steps signImage t 1 1 v :=
    read_half_exact midShift_at (by rfl) pcT (by rw [show signExtend12 0#12=0 from rfl,add_zero,descT]; exact validShift)
  have pcV : v.pc=0x6900 := rfl
  have descV : v.getReg .x19 = descriptorAddr i := descT
  let w := (v.setReg .x21 (readHalf v (v.getReg .x19 + signExtend12 2#12))).setPC (v.pc+4#64)
  have runW : Steps signImage v 1 1 w :=
    read_half_exact midFactor_at (by rfl) pcV (by rw [show signExtend12 2#12=2#64 from rfl,descV]; exact validFactor)
  have pcW : w.pc=0x6904 := rfl
  have shiftW : w.getReg .x22 = readHalf s (descriptorAddr i) := by
    change readHalf s (t.getReg .x19 + 0) = _
    rw [add_zero,descT]
  have facW : w.getReg .x21 = readHalf s (descriptorAddr i+2#64) := by
    change readHalf s (v.getReg .x19+2#64) = _
    rw [descV]
  let u := midLoadRun.res.toState w
  have addr : w.getReg .x10 + ((w.getReg .x18 <<< (5:ℕ))-(w.getReg .x18 <<< (3:ℕ))) = fieldAddr base (midIndex i) := by
    change s.getReg .x10 + ((t.getReg .x18 <<< (5:ℕ))-(t.getReg .x18 <<< (3:ℕ))) = _
    rw [ptr,indexT]
    exact fieldAddr_alu _ _
  have ob : midLoadRun.res.obligs w := by
    simp only [Result.obligs,midLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (5#64).toNat%64=5 from rfl,show (3#64).toNat%64=3 from rfl,
      show 0#64=(0:Word) from rfl,add_zero,addr,v0,v1,v2,and_self]
  have runU : Steps signImage w 8 8 u := symRun_sound midLoadRun midLoad_at w pcW ob
  have ur : RegsPreserved [.x18,.x19,.x20] w u := SymState.regsPreserved rfl _ _
  have rt : RegsPreserved [.x18,.x19] s t := SymState.regsPreserved rfl _ _
  have rw : RegsPreserved roundRegs t w := by
    intro r hr
    have n1 : r ≠ .x21 := fun h => hr (h ▸ (by decide : Reg.x21 ∈ roundRegs))
    have n2 : r ≠ .x22 := fun h => hr (h ▸ (by decide : Reg.x22 ∈ roundRegs))
    simp only [w,v,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ n1.symm,
      MachineState.getReg_setReg_ne _ _ _ _ n2.symm]
  have regs : RegsPreserved roundRegs s u := by
    have st : RegsPreserved roundRegs s t := rt.mono (by decide)
    have wu : RegsPreserved roundRegs w u := ur.mono (by decide)
    exact (st.trans rw (fun _ h => h) (fun _ h => h)).trans wu (fun _ h => h) (fun _ h => h)
  refine ⟨u,((runT.trans runV).trans runW).trans runU,⟨rfl,facW,?_,?_,?_,?_,regs,rfl⟩⟩
  · rw [midDigit,memoryTriple]
    exact shiftW.trans (by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq])
  · change w.getMem (w.getReg .x10 + ((w.getReg .x18 <<< (5:ℕ))-(w.getReg .x18 <<< (3:ℕ)))) = _
    rw [addr]; rfl
  · change w.getMem (w.getReg .x10 + ((w.getReg .x18 <<< (5:ℕ))-(w.getReg .x18 <<< (3:ℕ)))+8#64) = _
    rw [addr]; rfl
  · change w.getMem (w.getReg .x10 + ((w.getReg .x18 <<< (5:ℕ))-(w.getReg .x18 <<< (3:ℕ)))+16#64) = _
    rw [addr]; rfl

theorem load_auth_digit {s : MachineState} {base : Word} {i : ℕ} (lo : 277 ≤ i)
    (pc : s.pc=0x6970) (ix : s.getReg .x18=BitVec.ofNat 64 i) (ptr : s.getReg .x10=base)
    (v0 : accessValid (fieldAddr base (i-135)) 8=true)
    (v1 : accessValid (fieldAddr base (i-135)+8#64) 8=true)
    (v2 : accessValid (fieldAddr base (i-135)+16#64) 8=true) :
    ∃ u, Steps signImage s 10 10 u ∧ SelectedDigit s u (authDigit s base i) := by
  let w := authLoadRun.res.toState s
  have digit : s.getReg .x18 + 18446744073709551481#64 = BitVec.ofNat 64 (i-135) := by
    rw [ix]; exact word_add_neg (i:=i) (j:=135) (by decide) (by omega)
  have addr : s.getReg .x10 + (((s.getReg .x18 + 18446744073709551481#64) <<< (5:ℕ)) -
      ((s.getReg .x18 + 18446744073709551481#64) <<< (3:ℕ))) = fieldAddr base (i-135) := by
    rw [ptr,digit]
    exact fieldAddr_alu _ _
  have ob : authLoadRun.res.obligs s := by
    simp only [Result.obligs,authLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (5#64).toNat%64=5 from rfl,show (3#64).toNat%64=3 from rfl,
      show 0#64=(0:Word) from rfl,add_zero,addr,v0,v1,v2,and_self]
  have hw : Steps signImage s 9 9 w := symRun_sound authLoadRun authLoad_at s pc ob
  let u := factor135Run.res.toState w
  have hu : Steps signImage w 1 1 u := symRun_sound factor135Run factor135_at w rfl trivial
  have rw : RegsPreserved roundRegs s w := SymState.regsPreserved rfl _ _
  have ru : RegsPreserved roundRegs w u := SymState.regsPreserved rfl _ _
  refine ⟨u,hw.trans hu,⟨rfl,rfl,rfl,?_,?_,?_,rw.trans ru (fun _ h => h) (fun _ h => h),rfl⟩⟩
  · change s.getMem (s.getReg .x10 + (((s.getReg .x18 + 18446744073709551481#64) <<< (5:ℕ)) -
      ((s.getReg .x18 + 18446744073709551481#64) <<< (3:ℕ)))) = _
    rw [addr]; rfl
  · change s.getMem (s.getReg .x10 + (((s.getReg .x18 + 18446744073709551481#64) <<< (5:ℕ)) -
      ((s.getReg .x18 + 18446744073709551481#64) <<< (3:ℕ)))+8#64) = _
    rw [addr]; rfl
  · change s.getMem (s.getReg .x10 + (((s.getReg .x18 + 18446744073709551481#64) <<< (5:ℕ)) -
      ((s.getReg .x18 + 18446744073709551481#64) <<< (3:ℕ)))+16#64) = _
    rw [addr]; rfl

theorem load_head_digit {s : MachineState} {base : Word} {i : ℕ} (lo : 143 ≤ i)
    (pc : s.pc=0x6938) (ix : s.getReg .x18=BitVec.ofNat 64 i)
    (off : s.getReg .x19 = -(BitVec.ofNat 64 (if i < 192 then 141 else 135)))
    (ptr : s.getReg .x10=base)
    (v1 : accessValid (fieldAddr base (headIndex i)+8#64) 8=true)
    (v2 : accessValid (fieldAddr base (headIndex i)+16#64) 8=true) :
    ∃ u, Steps signImage s 15 15 u ∧ SelectedDigit s u (headDigit s base i) := by
  let w := headLoadRun.res.toState s
  have digit : s.getReg .x19 + s.getReg .x18 = BitVec.ofNat 64 (headIndex i) := by
    rw [off,ix,headIndex]
    split <;> exact word_index_add (by decide) (by omega)
  have addr : s.getReg .x10 + (((s.getReg .x19+s.getReg .x18) <<< (5:ℕ)) -
      ((s.getReg .x19+s.getReg .x18) <<< (3:ℕ))) = fieldAddr base (headIndex i) := by
    rw [ptr,digit]
    exact fieldAddr_alu _ _
  have ob : headLoadRun.res.obligs s := by
    simp only [Result.obligs,headLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (5#64).toNat%64=5 from rfl,show (3#64).toNat%64=3 from rfl,
      show 0#64=(0:Word) from rfl,addr,v1,v2,and_self]
  have hw : Steps signImage s 14 14 w := symRun_sound headLoadRun headLoad_at s pc ob
  let u := factor135Run.res.toState w
  have hu : Steps signImage w 1 1 u := symRun_sound factor135Run factor135_at w rfl trivial
  have rw : RegsPreserved roundRegs s w := SymState.regsPreserved rfl _ _
  have ru : RegsPreserved roundRegs w u := SymState.regsPreserved rfl _ _
  refine ⟨u,hw.trans hu,⟨rfl,rfl,rfl,?_,rfl,rfl,rw.trans ru (fun _ h => h) (fun _ h => h),rfl⟩⟩
  simp only [u,w,Result.toState,SymState.toState_getReg,factor135Run.res,RegFile.get,E.eval,headLoadRun.res,
    BinOp.eval,show (5#64).toNat%64=5 from rfl,show (3#64).toNat%64=3 from rfl,
    show (7#64).toNat%64=7 from rfl,show (57#64).toNat%64=57 from rfl,addr,headDigit]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def packingFields : Word := 1887488

theorem fieldAddr_nat {j k : ℕ} (hj : j ≤ 173) (hk : k ≤ 16) :
    (fieldAddr packingFields j + BitVec.ofNat 64 k).toNat = 1887488+24*j+k := by
  simp only [fieldAddr,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((1887488 + 24*j % 2^64) % 2^64 + k % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt (show 24*j < 2^64 by omega),Nat.mod_eq_of_lt (show 1887488+24*j < 2^64 by omega),
    Nat.mod_eq_of_lt (show k < 2^64 by omega),Nat.mod_eq_of_lt (show 1887488+24*j+k < 2^64 by omega)]

theorem field_valid {j k : ℕ} (hj : j ≤ 173) (hk : k ≤ 2) :
    accessValid (fieldAddr packingFields j + BitVec.ofNat 64 (8*k)) 8 = true := by
  apply accessValid_of_nat <;> rw [fieldAddr_nat hj (by omega)]
  · unfold MEMORY_BYTES; omega
  · omega

theorem field_valid₀ {j : ℕ} (hj : j ≤ 173) : accessValid (fieldAddr packingFields j) 8 = true := by
  have h := field_valid hj (show 0 ≤ 2 by decide)
  simpa only [Nat.mul_zero,show BitVec.ofNat 64 0 = (0:Word) from rfl,add_zero] using h

theorem descNat {i k : ℕ} (hi : i ≤ 142) (hk : k ≤ 2) :
    (descriptorAddr i + BitVec.ofNat 64 k).toNat = 16776506 + 4*midIndex i+k := by
  have hm : midIndex i ≤ 56 := by unfold midIndex; split <;> omega
  simp only [descriptorAddr,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((16776506 + 4 * midIndex i % 2^64) % 2^64 + k % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt (show 4*midIndex i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 16776506+4*midIndex i < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show 16776506+4*midIndex i+k < 2^64 by omega)]

theorem desc_valid {i : ℕ} (hi : i ≤ 142) :
    accessValid (descriptorAddr i) 2 = true ∧ accessValid (descriptorAddr i+2#64) 2 = true := by
  constructor
  · have hn : (descriptorAddr i).toNat = 16776506 + 4*midIndex i := by
      simpa only [show BitVec.ofNat 64 0 = (0:Word) from rfl,add_zero,Nat.add_zero] using
        descNat hi (show 0 ≤ 2 by decide)
    apply accessValid_of_nat <;> rw [hn]
    · have hm : midIndex i ≤ 56 := by unfold midIndex; split <;> omega
      unfold MEMORY_BYTES; omega
    · omega
  · apply accessValid_of_nat <;> rw [descNat hi (by decide : 2 ≤ 2)]
    · have hm : midIndex i ≤ 56 := by unfold midIndex; split <;> omega
      unfold MEMORY_BYTES; omega
    · omega

def limbDigit (s : MachineState) (base : Word) (i : ℕ) : PackDigit :=
  let a := fieldAddr base (limbIndex i)
  ⟨1,121,s.getMem a,(s.getMem (a+8#64) <<< (7:ℕ)) >>> (7:ℕ),0⟩

def tableDigit (s : MachineState) (i : ℕ) : PackDigit :=
  if i ≤ 134 then limbDigit s packingFields i
  else if i ≤ 142 then midDigit s packingFields i
  else if i ≤ 276 then headDigit s packingFields i
  else authDigit s packingFields i

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



theorem SelectedDigit.prepend {s t u : MachineState} {op : PackDigit}
    (d : SelectedDigit t u op) (keep : RegsPreserved roundRegs s t) (mem : t.mem=s.mem) :
    SelectedDigit s u op :=
  ⟨d.pc,d.fac,d.sh,d.lo,d.mid,d.hi,keep.trans d.regs (fun _ h => h) (fun _ h => h),d.sameMem.trans mem⟩

theorem SelectedDigit.weaken_controls {s t : MachineState} {op : PackDigit} (cfg : BodyControls s packingFields)
    (h : SelectedDigit s t op) : BodyControls t packingFields :=
  cfg.keep (h.regs.mono (fun _ hr => List.mem_cons_of_mem _ hr))

theorem field_valid8 {i : ℕ} (hi : i ≤ 173) :
    accessValid (fieldAddr packingFields i+8#64) 8 = true := by
  have h := field_valid hi (by decide : 1 ≤ 2)
  rw [show BitVec.ofNat 64 (8*1) = 8#64 from rfl] at h
  exact h

theorem field_valid16 {i : ℕ} (hi : i ≤ 173) :
    accessValid (fieldAddr packingFields i+16#64) 8 = true := by
  have h := field_valid hi (by decide : 2 ≤ 2)
  rw [show BitVec.ofNat 64 (8*2) = 16#64 from rfl] at h
  exact h

theorem select_after_classify {s : MachineState} {i : ℕ} (hi : i ≤ 308)
    (pc : s.pc = if i ≤ 134 then 0x68a0 else 0x68e0) (ix : s.getReg .x18 = BitVec.ofNat 64 i)
    (cfg : BodyControls s packingFields) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 21 ∧ SelectedDigit s u (tableDigit s i) := by
  by_cases low : i ≤ 134
  · have v : limbIndex i ≤ 173 := by unfold limbIndex; split <;> omega
    obtain ⟨u,n,hu,hn,upc,fac,sh,a,b,c,reg,mem⟩ :=
      dispatch_limb low (pc.trans (if_pos low)) ix cfg.table cfg.splitLimb (field_valid₀ v) (field_valid8 v)
    refine ⟨u,n,hu,by omega,?_⟩
    rw [tableDigit,if_pos low]
    exact ⟨upc,fac,sh,a,b,c,reg,mem⟩
  have low' : 135 ≤ i := by omega
  obtain ⟨t,ht,tpc,tReg,tMem⟩ := classify_mid hi (pc.trans (if_neg low)) ix cfg.mid
  have tr : RegsPreserved roundRegs s t := tReg.mono (by decide)
  have tIx : t.getReg .x18=BitVec.ofNat 64 i := (tReg .x18 (by decide)).trans ix
  have tcfg := cfg.keep (tr.mono (fun _ hr => List.mem_cons_of_mem _ hr))
  by_cases mid : i ≤ 142
  · have v : midIndex i ≤ 173 := by unfold midIndex; split <;> omega
    obtain ⟨w,n,hw,hn,wpc,wOff,wReg,wMem⟩ := mid_adjust mid (tpc.trans (if_pos mid)) tIx tcfg.splitMid
    have wr : RegsPreserved roundRegs s w := tr.trans wReg (fun _ h => h) (by decide)
    have wc := cfg.keep (wr.mono (fun _ hr => List.mem_cons_of_mem _ hr))
    have wm : w.mem=s.mem := wMem.trans tMem
    obtain ⟨u,hu,d⟩ := mid_load low' wpc ((wReg .x18 (by decide)).trans tIx) wOff wc.desc wc.table
      (desc_valid mid).1 (desc_valid mid).2 (field_valid₀ v)
      (field_valid8 v) (field_valid16 v)
    refine ⟨u,1+n+13,(ht.trans hw).trans hu,by omega,?_⟩
    rw [tableDigit,if_neg low,if_pos mid]
    have eq : midDigit w packingFields i = midDigit s packingFields i := by
      simp only [midDigit,memoryTriple,readHalf,MachineState.getMem,wm]
    rw [← eq]
    exact d.prepend wr wm
  have highLo : 143 ≤ i := by omega
  obtain ⟨w,hw,wpc,wArg,wReg,wMem⟩ := classify_high highLo hi (tpc.trans (if_neg mid)) tIx tcfg.high
  have wr : RegsPreserved roundRegs s w := tr.trans wReg (fun _ h => h) (by decide)
  have wc := cfg.keep (wr.mono (fun _ hr => List.mem_cons_of_mem _ hr))
  have wm := wMem.trans tMem
  have wi := (wReg .x18 (by decide)).trans tIx
  by_cases head : i ≤ 276
  · have v : headIndex i ≤ 173 := by unfold headIndex; split <;> omega
    obtain ⟨z,n,hz,hn,zpc,zOff,zReg,zMem⟩ := head_adjust head (wpc.trans (if_pos head)) wArg wc.splitHead
    have zr : RegsPreserved roundRegs s z := wr.trans zReg (fun _ h => h) (by decide)
    have zc := cfg.keep (zr.mono (fun _ hr => List.mem_cons_of_mem _ hr))
    have zm := zMem.trans wm
    obtain ⟨u,hu,d⟩ := load_head_digit highLo zpc ((zReg .x18 (by decide)).trans wi) zOff zc.table
      (field_valid8 v) (field_valid16 v)
    refine ⟨u,1+2+n+15,((ht.trans hw).trans hz).trans hu,by omega,?_⟩
    rw [tableDigit,if_neg low,if_neg mid,if_pos head]
    have eq : headDigit z packingFields i = headDigit s packingFields i := by
      simp only [headDigit,MachineState.getMem,zm]
    rw [← eq]
    exact d.prepend zr zm
  · have v : i-135 ≤ 173 := by omega
    obtain ⟨u,hu,d⟩ := load_auth_digit (by omega : 277 ≤ i) (wpc.trans (if_neg head)) wi wc.table
      (field_valid₀ v) (field_valid8 v) (field_valid16 v)
    refine ⟨u,1+2+10,(ht.trans hw).trans hu,by decide,?_⟩
    rw [tableDigit,if_neg low,if_neg mid,if_neg head]
    have eq : authDigit w packingFields i = authDigit s packingFields i := by
      simp only [authDigit,memoryTriple,MachineState.getMem,wm]
    rw [← eq]
    exact d.prepend wr wm

theorem select_body_digit {s : MachineState} {i : ℕ} (hi : i ≤ 308) (live : 0 < i)
    (state : BodyAt s packingFields i) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 26 ∧ u.pc = 0x6998 ∧
      u.getReg .x11 = BitVec.ofNat 64 (i-1) ∧
      u.getReg .x21=(tableDigit s i).factor ∧
      u.getReg .x22=BitVec.ofNat 64 (tableDigit s i).shift ∧
      u.getReg .x20=(tableDigit s i).a ∧ u.getReg .x19=(tableDigit s i).b ∧
      u.getReg .x18=(tableDigit s i).c ∧ RegsPreserved bodyLoopRegs s u ∧ u.mem=s.mem := by
  obtain ⟨t,ht,tpc,tIx,dec,tReg,tMem⟩ := dispatch_index hi live state.pc state.ix state.control.low
  have tr : RegsPreserved bodyLoopRegs s t := tReg.mono (by decide)
  obtain ⟨u,n,hu,hn,d⟩ := select_after_classify hi tpc tIx (state.control.keep tr)
  have eq : tableDigit t i = tableDigit s i := by
    unfold tableDigit
    split_ifs <;> simp only [limbDigit,midDigit,headDigit,authDigit,memoryTriple,readHalf,MachineState.getMem,tMem]
  have D : SelectedDigit t u (tableDigit s i) := eq ▸ d
  exact ⟨u,5+n,ht.trans hu,by omega,D.pc,(D.regs .x11 (by decide)).trans dec,
    D.fac,D.sh,D.lo,D.mid,D.hi,tr.trans D.regs (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h),
    D.sameMem.trans tMem⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem PackDigit.shift_table {s : MachineState} {i : ℕ}
    (h : 135 ≤ i → i ≤ 142 → (readHalf s (descriptorAddr i)).toNat ≤ 121) :
    (tableDigit s i).shift ≤ 121 := by
  unfold tableDigit
  split_ifs with low mid head
  · exact le_rfl
  · exact h (by omega) mid
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem tableDigit_outside {s u : MachineState} {i : ℕ} (hi : i ≤ 308)
    (frame : ∀ q, q.toNat < 12853424 ∨ 12859480 ≤ q.toNat → u.getMem q = s.getMem q) :
    tableDigit u i = tableDigit s i := by
  have hw (j k : ℕ) (hj : j ≤ 173) (hk : k ≤ 16) :
      u.getMem (fieldAddr packingFields j + BitVec.ofNat 64 k) =
        s.getMem (fieldAddr packingFields j + BitVec.ofNat 64 k) := by
    exact frame _ (.inl (by rw [fieldAddr_nat hj hk]; omega))
  have zero (j : ℕ) (hj : j ≤ 173) : u.getMem (fieldAddr packingFields j) = s.getMem (fieldAddr packingFields j) := by
    simpa only [show BitVec.ofNat 64 0 = (0:Word) from rfl,add_zero] using hw j 0 hj (by decide)
  have eight (j : ℕ) (hj : j ≤ 173) :
      u.getMem (fieldAddr packingFields j + 8#64) = s.getMem (fieldAddr packingFields j + 8#64) :=
    hw j 8 hj (by decide)
  have sixteen (j : ℕ) (hj : j ≤ 173) :
      u.getMem (fieldAddr packingFields j + 16#64) = s.getMem (fieldAddr packingFields j + 16#64) :=
    hw j 16 hj (by decide)
  have halves (k : ℕ) (hk : k ≤ 2) (hm : i ≤ 142) :
      readHalf u (descriptorAddr i + BitVec.ofNat 64 k) =
        readHalf s (descriptorAddr i + BitVec.ofNat 64 k) := by
    unfold readHalf
    have addr : (alignToDword (descriptorAddr i + BitVec.ofNat 64 k)).toNat =
        (16776506 + 4*midIndex i+k) - (16776506 + 4*midIndex i+k)%8 := by
      rw [alignToDword_toNat,descNat hm hk]
    rw [frame _ (.inr (by rw [addr]; omega))]
  unfold tableDigit
  split_ifs with low mid head
  · have v : limbIndex i ≤ 173 := by unfold limbIndex; split <;> omega
    simp only [limbDigit,zero _ v,eight _ v]
  · have v : midIndex i ≤ 173 := by unfold midIndex; split <;> omega
    have hs : readHalf u (descriptorAddr i) = readHalf s (descriptorAddr i) := by
      simpa only [show BitVec.ofNat 64 0 = (0:Word) from rfl,add_zero] using halves 0 (by decide) mid
    simp only [midDigit,memoryTriple,hs,halves 2 (by decide) mid,zero _ v,eight _ v,sixteen _ v]
  · have v : headIndex i ≤ 173 := by unfold headIndex; split <;> omega
    simp only [headDigit,eight _ v,sixteen _ v]
  · have v : i-135 ≤ 173 := by omega
    simp only [authDigit,memoryTriple,zero _ v,eight _ v,sixteen _ v]

theorem tableDigit_frame {s u : MachineState} {i : ℕ} (hi : i ≤ 308) (frame : RoundFrame s u) :
    tableDigit u i = tableDigit s i := by
  refine tableDigit_outside hi (fun q h => frame q ?_ ?_) <;> omega

theorem run_pack_body_loop {s : MachineState} {i : ℕ} {xs : ℕ → Word}
    (hi : i ≤ 308) (state : BodyAt s packingFields i) (data : AccumWords s xs)
    (width : ∀ j, 135 ≤ j → j ≤ 142 → (readHalf s (descriptorAddr j)).toNat ≤ 121) :
    ∃ u n k ys, Steps signImage s n k u ∧ n ≤ 12111*i+2 ∧ k ≤ 14181*i+2 ∧ u.pc=0x6aac ∧
      AccumWords u ys ∧ limbValue ys 345 = packFold (tableDigit s) i (limbValue xs 345)%limbBase^345 ∧
      RegsPreserved bodyLoopRegs s u ∧ RoundFrame s u := by
  let stable := fun t : MachineState => ∀ j ≤ 308, tableDigit t j = tableDigit s j
  refine body_loop (Stable:=stable) ?_ ?_ hi state (fun _ _ => rfl) data
  · intro t j cells live hj cur keep vals
    have hsame : tableDigit t j = tableDigit s j := keep j hj
    have bound : (tableDigit t j).shift ≤ 121 := hsame.symm ▸ PackDigit.shift_table (width j)
    have sel := select_body_digit hj live cur
    obtain ⟨v,steps,cycles,out,hv,hs,hc,hr⟩ := body_round_of_select cur.control vals bound
      (by obtain ⟨w,n,hw,hn,rest⟩ := sel; exact ⟨w,n,hw,by omega,rest⟩)
    exact ⟨v,steps,cycles,out,hv,hs,hc,hsame ▸ hr⟩
  · intro t v ht hv j hj
    exact (tableDigit_frame hj hv).trans (ht j hj)

theorem setup_body_loop {s : MachineState} (pc : s.pc=0x6838)
    (base : s.getReg .x10 = packingFields) :
    ∃ u, Steps signImage s 24 24 u ∧ u.pc=0x68e0 ∧ u.getReg .x18=BitVec.ofNat 64 308 ∧
      u.getReg .x11=BitVec.ofNat 64 307 ∧ BodyControls u packingFields ∧
      u.getReg .x2=s.getReg .x2 ∧ u.mem=s.mem := by
  obtain ⟨t,ht,tpc,ct,i,p,lo,sp1,mid,sp2,desc,hi,sp3,ptr,stack,mem⟩ := setup_body pc
  let u := dispatchHeadRun.res.toState t
  have hu : Steps signImage t 3 3 u := symRun_sound dispatchHeadRun dispatchHead_at t tpc trivial
  have reg : RegsPreserved [.x11,.x18] t u := SymState.regsPreserved rfl _ _
  have ctrl : BodyControls t packingFields := ⟨ct,ptr.trans base,lo,sp1,mid,sp2,desc,hi,sp3⟩
  have upc : u.pc=0x68e0 := by
    simp only [u,Result.toState,SymState.toState_pc,dispatchHeadRun.res,E.eval,CmpOp.eval,i,lo]
    rfl
  exact ⟨u,ht.trans hu,upc,i,p,ctrl.keep (reg.mono (by decide)),
    (reg .x2 (by decide)).trans stack,mem⟩

theorem run_pack_body {s : MachineState} {xs : ℕ → Word}
    (pc : s.pc=0x6838) (base : s.getReg .x10 = packingFields) (data : AccumWords s xs)
    (width : ∀ j, 135 ≤ j → j ≤ 142 → (readHalf s (descriptorAddr j)).toNat ≤ 121) :
    ∃ u n k ys, Steps signImage s n k u ∧ n ≤ 3730203 ∧ k ≤ 4367763 ∧ u.pc=0x6aac ∧
      AccumWords u ys ∧ limbValue ys 345 = packFold (tableDigit s) 308 (limbValue xs 345)%limbBase^345 ∧
      u.getReg .x2=s.getReg .x2 ∧ RoundFrame s u := by
  obtain ⟨t,ht,tpc,ix,dec,ctrl,stack,mem⟩ := setup_body_loop pc base
  obtain ⟨v,n,hv,hn,d⟩ := select_after_classify (i:=308) (by decide) tpc ix ctrl
  have cfg := d.weaken_controls ctrl
  have vm : v.mem=s.mem := d.sameMem.trans mem
  have tWidth (j : ℕ) (hlo : 135 ≤ j) (hhi : j ≤ 142) :
      (readHalf t (descriptorAddr j)).toNat ≤ 121 := by
    unfold readHalf
    simp only [MachineState.getMem,mem]
    exact width j hlo hhi
  have bound := PackDigit.shift_table (i:=308) (tWidth 308)
  obtain ⟨w,m,z,ys,hw,hm,hz,wpc,wdata,value,wr,wf⟩ := pack_round d.pc cfg.round bound
    d.fac d.sh d.lo d.mid d.hi (fun j hj => (congrFun vm _).trans (data j hj))
  have state : BodyAt w packingFields 307 :=
    ⟨wpc,(wr .x11 (by decide)).trans ((d.regs .x11 (by decide)).trans dec),
      cfg.keep (wr.mono (fun _ h => List.mem_cons_of_mem _ h))⟩
  have frame : RoundFrame s w := fun q ha hh => (wf q ha hh).trans (congrFun vm q)
  have wWidth (j : ℕ) (hlo : 135 ≤ j) (hhi : j ≤ 142) :
      (readHalf w (descriptorAddr j)).toNat ≤ 121 := by
    have same := tableDigit_frame (i:=j) (by omega : j ≤ 308) frame
    have hh : ¬ j ≤ 134 := by omega
    simp only [tableDigit,if_neg hh,if_pos hhi] at same
    exact (congrArg PackDigit.shift same).le.trans (width j hlo hhi)
  obtain ⟨u,a,b,out,hu,ha,hb,upc,udata,num,ur,uf⟩ := run_pack_body_loop (by decide) state wdata wWidth
  have localEq : ∀ j ≤ 308, tableDigit w j = tableDigit s j := fun j hj => tableDigit_frame hj frame
  have eq : tableDigit t 308 = tableDigit s 308 := tableDigit_frame (by decide)
    (fun q _ _ => congrFun mem q)
  have foldEq (j : ℕ) (hj : j ≤ 308) (v : ℕ) :
      packFold (tableDigit w) j v = packFold (tableDigit s) j v := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih => rw [packFold,packFold,localEq _ hj,ih (by omega)]
  rw [foldEq _ (by decide)] at num
  have hnum : limbValue ys 345 = (tableDigit s 308).apply (limbValue xs 345)%limbBase^345 := by
    rw [← eq]
    exact value
  rw [hnum,packFold_mod] at num
  refine ⟨u,24+n+m+a,24+n+z+b,out,((ht.trans hv).trans hw).trans hu,by omega,by omega,upc,udata,
    num,?_,frame.trans uf⟩
  exact (ur .x2 (by decide)).trans ((wr .x2 (by decide)).trans ((d.regs .x2 (by decide)).trans stack))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


open Radix

abbrev RadixDigit := ℕ × ℕ

def evalDigits : List RadixDigit → ℕ → ℕ
  | [], v => v
  | (r,d)::tail, v => d+r*evalDigits tail v

def digitProduct : List RadixDigit → ℕ
  | [] => 1
  | (r,_)::tail => r * digitProduct tail

theorem digitProduct_append (as bs : List RadixDigit) :
    digitProduct (as ++ bs) = digitProduct as * digitProduct bs := by
  induction as with
  | nil => simp [digitProduct]
  | cons a as ih => rw [List.cons_append,digitProduct,digitProduct,ih,mul_assoc]

theorem evalDigits_append (as bs : List RadixDigit) (v : ℕ) :
    evalDigits (as++bs) v = evalDigits as (evalDigits bs v) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.cons_append,evalDigits,evalDigits,ih]

theorem evalDigits_linear (ds : List RadixDigit) (v : ℕ) :
    evalDigits ds v = evalDigits ds 0 + digitProduct ds * v := by
  induction ds with
  | nil => simp [evalDigits,digitProduct]
  | cons d ds ih =>
    rw [evalDigits,evalDigits,digitProduct,ih]
    ring

def PackDigit.asPair (d : PackDigit) : RadixDigit :=
  (d.factor.toNat * 2^d.shift,limbValue (firstThree d.a d.b d.c) 3)

theorem evalDigit_step (d : PackDigit) (v : ℕ) : evalDigits [d.asPair] v = d.apply v := by
  unfold evalDigits PackDigit.asPair PackDigit.apply
  rw [evalDigits]
  ring

theorem packFold_eq_digits (ops : ℕ → PackDigit) (n v : ℕ) :
    packFold ops n v = evalDigits (List.ofFn (fun i : Fin n => (ops (i.val+1)).asPair)) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [packFold,ih,List.ofFn_succ_last,evalDigits_append,evalDigit_step]
    rfl

structure DigitsFor {α : Type} (r : Radix α) (x : α) (ds : List RadixDigit) : Prop where
  size : digitProduct ds = r.size
  value : evalDigits ds 0 = (r.pack x).val

theorem DigitsFor.prod {α β : Type} {r : Radix α} {s : Radix β} {x : α} {y : β}
    {as bs : List RadixDigit} (h : DigitsFor r x as) (k : DigitsFor s y bs) :
    DigitsFor (r.prod s) (x,y) (as++bs) := by
  constructor
  · rw [digitProduct_append,h.size,k.size]; rfl
  · rw [evalDigits_append,evalDigits_linear as,h.value,h.size,k.value]
    rfl

theorem DigitsFor.single {α : Type} (r : Radix α) (x : α) :
    DigitsFor r x [(r.size,(r.pack x).val)] := by
  constructor <;> simp [digitProduct,evalDigits]

def vectorDigits {r n : ℕ} (x : Fin n → Fin r) : List RadixDigit :=
  List.ofFn (fun i => (r,(x i).val))

theorem DigitsFor.vector {r n : ℕ} (x : Fin n → Fin r) :
    DigitsFor (vec r n) x (vectorDigits x) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := (DigitsFor.single (digit r) (x 0)).prod (ih (fun i => x i.succ))
    unfold vectorDigits
    rw [List.ofFn_succ]
    exact ⟨h.size,h.value⟩

def authDigits (x : Four authRadix) : List RadixDigit :=
  [(authRadix 0,x.1.val),(authRadix 1,x.2.1.val),(authRadix 2,x.2.2.1.val),(authRadix 3,x.2.2.2.val)]

theorem DigitsFor.auth (x : Four authRadix) : DigitsFor (four authRadix) x (authDigits x) :=
  (DigitsFor.single (digit _) x.1).prod ((DigitsFor.single (digit _) x.2.1).prod
    ((DigitsFor.single (digit _) x.2.2.1).prod (DigitsFor.single (digit _) x.2.2.2)))

def bodyDigits (x : ParsedSig) : List RadixDigit :=
  let (edge,cut,other,guardVal,salts,auth,topVal,edgeHi,cutHi,authHi) := (partitionFields x).2.2
  vectorDigits edge ++ vectorDigits cut ++
    [(merkleRadix,other.val)] ++ [(guardRadix,guardVal.val)] ++
    [((four R_nonce).size,((four R_nonce).pack salts).val)] ++ authDigits auth ++
    [(THI*2^TLO,topVal.val)] ++ vectorDigits edgeHi ++ vectorDigits cutHi ++ vectorDigits authHi

theorem DigitsFor.body (x : ParsedSig) :
    DigitsFor bodyRadix (partitionFields x).2.2 (bodyDigits x) := by
  unfold bodyDigits
  generalize (partitionFields x).2.2 = y
  rcases y with ⟨edge,cut,other,guardVal,salts,auth,topVal,edgeHi,cutHi,authHi⟩
  exact (DigitsFor.vector edge).prod ((DigitsFor.vector cut).prod
    ((DigitsFor.single (digit _) other).prod ((DigitsFor.single (digit _) guardVal).prod
      ((DigitsFor.single (four R_nonce) salts).prod ((DigitsFor.auth auth).prod
        ((DigitsFor.single (digit _) topVal).prod ((DigitsFor.vector edgeHi).prod
          ((DigitsFor.vector cutHi).prod (DigitsFor.vector authHi)))))))))

theorem bodyDigits_length (x : ParsedSig) : (bodyDigits x).length = 308 := by
  unfold bodyDigits
  generalize (partitionFields x).2.2 = y
  rcases y with ⟨edge,cut,other,guardVal,salts,auth,topVal,edgeHi,cutHi,authHi⟩
  simp only [vectorDigits,authDigits,List.length_append,List.length_ofFn,List.length_cons,List.length_nil]
  decide

theorem bodyDigits_value (x : ParsedSig) : evalDigits (bodyDigits x) 0 = (bodyPart x).toNat := by
  rw [(DigitsFor.body x).value,bodyPart,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le (bodyRadix.pack _).isLt bodyRadix_bound

theorem bodyFold_value {s : MachineState} {x : ParsedSig}
    (fields : List.ofFn (fun i : Fin 308 => (tableDigit s (i.val+1)).asPair) = bodyDigits x) :
    packFold (tableDigit s) 308 0 = (bodyPart x).toNat := by
  rw [packFold_eq_digits,fields,bodyDigits_value]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


abbrev WideBody := BitVec (64*345)

theorem raw_assembly (h : WireHeader) (ss : WireStream) (body : WideBody) :
    assembly h ss (body.setWidth 18196) = (body ++ (ss ++ h)).setWidth (8*SZ) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 21984 at hi
  simp only [assembly,BitVec.getLsbD_append,BitVec.getLsbD_setWidth,show 8*SZ=21984 from rfl,
    hi,decide_true,Bool.true_and]
  split <;> rename_i small
  · rfl
  · have hbit : i - (3667+121) < 18196 := by omega
    simp only [hbit,decide_true,Bool.true_and]

structure RawBodyReady (s : MachineState) (hdr : WireHeader) (ss : WireStream) (body : WideBody) : Prop where
  iter : SpanState .body s (wireWord body) (wireWord (ss ++ hdr) 59) 0
  base : s.getReg .x10 = tempBase
  prefixWords : ∀ j < 59, s.getMem (tempAt j) = wireWord (ss ++ hdr) j

theorem prepare_raw_body {s : MachineState} {hdr : WireHeader} {ss : WireStream} {body : WideBody}
    (last : SpanState .stream s (wireWord ss) (wireWord hdr 1) 58)
    (first : s.getMem (tempAt 0) = wireWord hdr 0)
    (zero : ∀ j, 60 ≤ j → j ≤ 344 → s.getMem (tempAt j) = 0)
    (src : ∀ j < 285, s.getMem (Span.body.atWord j) = wireWord body j) :
    ∃ u, Steps signImage s 8 8 u ∧ RawBodyReady u hdr ss body ∧ RegsPreserved stageRegs s u ∧ u.mem = s.mem := by
  let u := prepareBodyRun.res.toState s
  obtain ⟨lastIO⟩ := last.io
  have ob : prepareBodyRun.res.obligs s := by
    simp only [Result.obligs,prepareBodyRun.res,Oblig.all]
  have io : SpanIO .body u 0 := ⟨rfl,rfl,rfl,rfl⟩
  have here : s.getMem (tempAt 59) = wireWord (ss ++ hdr) 59 := last.here.trans (stream_carry hdr ss)
  have initial := SpanState.initial io
      (show u.getReg Span.body.carry = wireWord (ss ++ hdr) 59 from here)
      (show u.getMem (tempAt Span.body.offset) = wireWord (ss ++ hdr) 59 from here)
      src (fun j hn hb => zero (59+j) (by omega) (by change j ≤ 285 at hb;omega))
  refine ⟨u,symRun_sound prepareBodyRun prepareBody_at s lastIO.pc ob,⟨initial,rfl,?_⟩,
    SymState.regsPreserved rfl _ _,rfl⟩
  intro j hj
  cases j with
  | zero => exact first.trans (wireWord_append_left ss hdr (by decide)).symm
  | succ j =>
    rw [Nat.add_comm j 1]
    change s.getMem (tempAt (1+j)) = wireWord (ss ++ hdr) (1+j)
    exact (last.done j (by omega)).trans (splice_word (m:=Span.stream) hdr ss rfl j)

theorem finish_raw_assembly {s : MachineState} {h : WireHeader} {ss : WireStream} {body : WideBody}
    (hs : RawBodyReady s h ss body) :
    ∃ u, Steps signImage s 3135 3135 u ∧ u.pc = 0x6bc4 ∧ u.getReg .x10 = tempBase ∧
      TempWords u (assembly h ss (body.setWidth 18196)) ∧ RegsPreserved [.x11,.x12,.x14,.x15,.x16,.x17] s u ∧ SpanMem .body s u := by
  obtain ⟨u,hu,finish,regs,mem⟩ := blend_steps (n:=285) (by decide) hs.iter
  obtain ⟨io⟩ := finish.io
  have ptr : u.getReg .x10 = tempBase := (regs .x10 (by decide)).trans hs.base
  have allWords (j : ℕ) (hj : j ≤ 343) : u.getMem (tempAt j) = wireWord (body ++ (ss ++ h)) j := by
    by_cases hpre : j<59
    · have off : (tempAt j).toNat < 12856720+8*Span.body.offset := by rw [tempNat (by omega)]; change _ < 12856720+8*59; omega
      exact ((mem _ (.inl off)).trans (hs.prefixWords _ hpre)).trans (wireWord_append_left body (ss ++ h) (by omega)).symm
    · let k := j-59
      have kBound : k < Span.body.count := by change k < 285; omega
      have hj' : Span.body.offset+k=j := by change 59+k=j; omega
      rw [← hj']
      exact (finish.done k kBound).trans (splice_word (m:=Span.body) (ss ++ h) body rfl k)
  have words : TempWords u (assembly h ss (body.setWidth 18196)) := by
    refine ⟨?_,?_⟩
    · intro j hj
      rw [allWords j (by omega),raw_assembly]
      simp only [wireWord]
      rw [BitVec.extractLsb'_setWidth_of_le (by change 64*j+64≤21984;omega)]
    · rw [allWords 343 (by decide),raw_assembly,wireWord,BitVec.truncate_eq_setWidth,
        BitVec.setWidth_extractLsb'_of_le (by decide),BitVec.extractLsb'_setWidth_of_le (by decide)]
  exact ⟨u,hu,io.pc,ptr,words,regs,mem⟩

theorem assemble_raw_return {s t : MachineState} {fp : Word} {h : WireHeader} {ss : WireStream} {body : WideBody}
    (room : LowerLeaf.Room fp) (deep : 12859576 < fp.toNat)
    (old : s.getReg .x2 = fp) (sp : t.getReg .x2 = adjusted fp) (link : LowerLeaf.Saved s t fp)
    (pc : t.pc = 0x6aac)
    (lo : headerLow (t.getMem nonceLoAddr) (t.getMem nonceHiAddr) = wireWord h 0)
    (hi : headerHigh (t.getMem nonceLoAddr) (t.getMem nonceHiAddr) (t.getMem counterAddr) = wireWord h 1)
    (rawStream : ∀ j < 58, t.getMem (Span.stream.atWord j) = wireWord ss j)
    (rawBody : ∀ j < 285, t.getMem (Span.body.atWord j) = wireWord body j) :
    ∃ u, Steps signImage t 6590 6590 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x2 = fp ∧ (∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r) ∧
      SignatureWords u (assembly h ss (body.setWidth 18196)) ∧ readBuffer u 80 SZ = assembly h ss (body.setWidth 18196) ∧
      (∀ q, signatureSlot q → tempFrame q → u.getMem q = t.getMem q) := by
  obtain ⟨a,ra,asys,hdr,aReg,aMem⟩ := prepare_header pc lo hi
  obtain ⟨b,rb,bsys,bReg,bMem⟩ := resetTemp_steps (n:=345) asys (by decide)
  have outside (m : Span) {j : ℕ} (hj : j ≤ m.count) : tempFrame (m.atWord j) :=
    .inl (m.source_lt hj)
  have fromA (q : Word) (hq : tempFrame q) : b.getMem q = t.getMem q :=
    (bMem q hq).trans (congrFun aMem q)
  obtain ⟨c,rc,cIter,first,zero,cReg,cMem⟩ := seed_header bsys (hdr.move bReg)
    (fun j hj => (fromA _ (outside .stream (Nat.le_of_lt hj))).trans (rawStream j hj))
  obtain ⟨d,rd,dIter,dReg,dMem⟩ := blend_steps (n:=58) (by decide) cIter
  have subFrame (m : Span) (q : Word) (hq : tempFrame q) :
      q.toNat < 12856720+8*m.offset ∨ 12856720+8*(m.offset+m.count) < q.toNat := by
    have bound := m.temp_limit
    unfold tempFrame at hq
    omega
  have fromC (q : Word) (hq : tempFrame q) : d.getMem q = t.getMem q :=
    (dMem q (subFrame .stream q hq)).trans ((cMem q hq).trans (fromA q hq))
  obtain ⟨e,re,eInit,eReg,eMem⟩ := prepare_raw_body dIter
    (show d.getMem (tempAt 0) = wireWord h 0 from (dMem _ (.inl (by decide))).trans first)
    (fun j hlo hup =>
      (dMem _ (.inr (by rw [tempNat (by omega)]; change 12856720+8*(1+58)<_; omega))).trans (zero j (by omega) hup))
    (fun j hj => (fromC _ (outside .body (Nat.le_of_lt hj))).trans (rawBody j hj))
  obtain ⟨f,rf,fpc,fptr,fData,fReg,fMem⟩ := finish_raw_assembly eInit
  have fromF (q : Word) (hq : tempFrame q) : f.getMem q = t.getMem q :=
    (fMem q (subFrame .body q hq)).trans ((congrFun eMem q).trans (fromC q hq))
  have fLink : LowerLeaf.Saved s f fp := by
    intro r hr
    have bound : BuildFrame.saveOffset r ≤ 104 := by cases r <;> decide
    have save := slot_nat room (d:=BuildFrame.saveOffset r) (by omega)
    exact (fromF _ (.inr (by omega))).trans (link r hr)
  have fSP : f.getReg .x2 = adjusted fp :=
    (fReg .x2 (by decide)).trans ((eReg .x2 (by decide)).trans ((dReg .x2 (by decide)).trans
      ((cReg .x2 (by decide)).trans ((bReg .x2 (by decide)).trans ((aReg .x2 (by decide)).trans sp)))))
  obtain ⟨u,ru,upc,usp,urs,udata,read,umem⟩ := pack_copy_return room old fSP fLink fpc fptr fData
  exact ⟨u,((((((ra.trans rb).trans rc).trans rd).trans re).trans rf).trans ru),upc,usp,urs,udata,read,
    fun q hq hqt => (umem q hq).trans (fromF q hqt)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


structure PackingInputs (s : MachineState) (x : ParsedSig) : Prop where
  nonceLo : s.getMem nonceLoAddr = wireWord (noncePart x) 0
  nonceHi : s.getMem nonceHiAddr = wireWord (noncePart x) 1
  counter : s.getMem counterAddr = (ctrPart x).setWidth 64
  fields : List.ofFn (fun i : Fin 308 => (tableDigit s (i.val+1)).asPair) = bodyDigits x
  width : ∀ j, 135 ≤ j → j ≤ 142 → (readHalf s (descriptorAddr j)).toNat ≤ 121

theorem PackingInputs.move {s u : MachineState} {x : ParsedSig} (h : PackingInputs s x)
    (mem : ∀ q, q.toNat < 12853424 ∨ 12859480 ≤ q.toNat → u.getMem q = s.getMem q) :
    PackingInputs u x := by
  refine ⟨(mem _ (.inl (by decide))).trans h.nonceLo,(mem _ (.inl (by decide))).trans h.nonceHi,
    (mem _ (.inl (by decide))).trans h.counter,?_,?_⟩
  · rw [← h.fields]
    congr 1
    funext i
    rw [tableDigit_outside (by have := i.isLt; omega) mem]
  · intro j hj hk
    have hd : (alignToDword (descriptorAddr j)).toNat ≥ 12859480 := by
      have hh := descNat hk (show 0 ≤ 2 by decide)
      change (descriptorAddr j + 0).toNat = _ at hh
      simp only [add_zero] at hh
      rw [alignToDword_toNat,hh]
      omega
    rw [readHalf,mem _ (.inr hd)]
    exact h.width j hj hk

set_option exponentiation.threshold 30000 in
/-- Assemble the raw signature from the stream staging entry. The final store truncates
the body to exactly 18196 bits, even when a native field exceeds its logical radix. -/
theorem pack_raw_from_stream_start {orig s : MachineState} {fp : Word}
    {h : WireHeader} {ss : WireStream} (room : LowerLeaf.Room fp)
    (deep : 12859584 ≤ fp.toNat) (old : orig.getReg .x2=fp)
    (sp : s.getReg .x2=adjusted fp) (links : LowerLeaf.Saved orig s fp)
    (pc : s.pc=0x6814) (src : s.getReg .x15=accumBase) (base : s.getReg .x10=packingFields)
    (raw : ∀ j < 58, s.getMem (accumAt j) = wireWord ss j)
    (rest : ∀ j, 58 ≤ j → j < 345 → s.getMem (accumAt j) = 0)
    (headerLo : headerLow (s.getMem nonceLoAddr) (s.getMem nonceHiAddr) = wireWord h 0)
    (headerHi : headerHigh (s.getMem nonceLoAddr) (s.getMem nonceHiAddr) (s.getMem counterAddr) = wireWord h 1)
    (width : ∀ j, 135 ≤ j → j ≤ 142 → (readHalf s (descriptorAddr j)).toNat ≤ 121) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 3737144 ∧ k ≤ 4374704 ∧
      u.pc = orig.getReg .x1 &&& ~~~1#64 ∧ u.getReg .x2 = fp ∧
      (∀ r ∈ FtsVerify.preserved, u.getReg r = orig.getReg r) ∧
      readBuffer u 80 SZ = assembly h ss (BitVec.ofNat 18196 (packFold (tableDigit s) 308 0)) ∧
      (∀ q, 16769368 ≤ q.toNat → u.getMem q = s.getMem q) := by
  obtain ⟨t,ht,tStream,tr,tm⟩ := save_stream pc src raw
  have tpc : t.pc=0x6838 := tStream.pc
  have tCells : AccumWords t (fun _ => 0#64) := by
    intro j hj
    by_cases lo : j < 58
    · exact tStream.blank j lo
    · have addr := accumNat (j:=j) (by omega)
      exact (tm _ (.inr (by omega)) (.inl (by omega))).trans (rest j (by omega) hj)
  have tWidth (j : ℕ) (hj : 135 ≤ j) (hk : j ≤ 142) : (readHalf t (descriptorAddr j)).toNat ≤ 121 := by
    have hd : (alignToDword (descriptorAddr j)).toNat ≥ 12859480 := by
      have hh := descNat hk (show 0 ≤ 2 by decide)
      change (descriptorAddr j + 0).toNat = _ at hh
      simp only [add_zero] at hh
      rw [alignToDword_toNat,hh]
      omega
    rw [readHalf,tm _ (.inr (by omega)) (.inr (by omega))]
    exact width j hj hk
  obtain ⟨v,n,k,ys,hv,hn,hk,vpc,vCells,num,vsp,vFrame⟩ :=
    run_pack_body tpc ((tr .x10 (by decide)).trans base) tCells tWidth
  have zero : limbValue (fun _ => 0#64) 345=0 := by
    have aux (n : ℕ) : limbValue (fun _ => 0#64) n=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [limbValue,ih]; simp
    exact aux _
  have fixed (j : ℕ) (hj : j ≤ 308) : tableDigit t j = tableDigit s j :=
    tableDigit_outside hj (fun q hq => tm q (by omega) (by omega))
  have foldEq (j : ℕ) (hj : j ≤ 308) (v : ℕ) :
      packFold (tableDigit t) j v = packFold (tableDigit s) j v := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih => rw [packFold,packFold,fixed _ hj,ih (by omega)]
  rw [zero,foldEq _ (by decide)] at num
  let wide := BitVec.ofNat (64*345) (limbValue ys 345)
  have rawBody : ∀ j < 285, v.getMem (Span.body.atWord j) = wireWord wide j := by
    intro j hj
    exact (vCells j (by omega)).trans (limbValue_word (by omega : j < 345)).symm
  have stream (j : ℕ) (hj : j < 58) : v.getMem (Span.stream.atWord j) = wireWord ss j := by
    have addr := streamCopyNat (i:=j) (by omega)
    exact (vFrame _ (.inr (by omega)) (.inl (by omega))).trans (tStream.copied j hj)
  have vMem (q : Word) (hq : q.toNat < 12853424 ∨ 12859480 ≤ q.toNat) : v.getMem q=s.getMem q :=
    (vFrame q (by omega) (by omega)).trans (tm q (by omega) (by omega))
  have vLinks : LowerLeaf.Saved orig v fp := by
    intro r hr
    have dj : BuildFrame.saveOffset r ≤ 104 := by cases r <;> decide
    have addr := slot_nat room (d:=BuildFrame.saveOffset r) (by omega)
    exact (vMem _ (.inr (by omega))).trans (links r hr)
  have lo : headerLow (v.getMem nonceLoAddr) (v.getMem nonceHiAddr) = wireWord h 0 := by
    rw [vMem nonceLoAddr (.inl (by decide)),vMem nonceHiAddr (.inl (by decide))]
    exact headerLo
  have hi : headerHigh (v.getMem nonceLoAddr) (v.getMem nonceHiAddr) (v.getMem counterAddr) = wireWord h 1 := by
    rw [vMem nonceLoAddr (.inl (by decide)),vMem nonceHiAddr (.inl (by decide)),vMem counterAddr (.inl (by decide))]
    exact headerHi
  obtain ⟨u,hu,ret,usp,preserve,words,read,mem⟩ := assemble_raw_return room (by omega) old
    (vsp.trans ((tr .x2 (by decide)).trans sp)) vLinks vpc lo hi stream rawBody
  have body : wide.setWidth 18196 = BitVec.ofNat 18196 (packFold (tableDigit s) 308 0) := by
    apply BitVec.eq_of_toNat_eq
    have bd : 2^18196 ∣ limbBase^345 := by
      rw [limbBase,← pow_mul]
      exact pow_dvd_pow _ (by decide)
    rw [BitVec.toNat_setWidth,wordVector_toNat,num,Nat.mod_mod_of_dvd _ bd,BitVec.toNat_ofNat]
  rw [body] at read
  refine ⟨u,351+n+6590,351+k+6590,(ht.trans hv).trans hu,by omega,by omega,ret,usp,preserve,read,?_⟩
  intro q hq
  exact (mem q (.inr (by omega)) (.inr (by omega))).trans (vMem q (.inr (by omega)))

theorem pack_from_stream_start {orig s : MachineState} {fp : Word} {x : ParsedSig}
    (room : LowerLeaf.Room fp) (deep : 12859584 ≤ fp.toNat) (old : orig.getReg .x2=fp)
    (sp : s.getReg .x2=adjusted fp) (links : LowerLeaf.Saved orig s fp)
    (pc : s.pc=0x6814) (src : s.getReg .x15=accumBase) (base : s.getReg .x10=packingFields)
    (raw : ∀ j < 58, s.getMem (accumAt j) = wireWord (streamPart x) j)
    (rest : ∀ j, 58 ≤ j → j < 345 → s.getMem (accumAt j) = 0)
    (inputs : PackingInputs s x) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 3737144 ∧ k ≤ 4374704 ∧
      u.pc = orig.getReg .x1 &&& ~~~1#64 ∧ u.getReg .x2 = fp ∧
      (∀ r ∈ FtsVerify.preserved, u.getReg r = orig.getReg r) ∧ readBuffer u 80 SZ = encode x ∧
      (∀ q, 16769368 ≤ q.toNat → u.getMem q = s.getMem q) := by
  have lo : headerLow (s.getMem nonceLoAddr) (s.getMem nonceHiAddr) = wireWord (headerPart x) 0 :=
    (congrArg₂ headerLow inputs.nonceLo inputs.nonceHi).trans (headerLow_part x)
  have hi : headerHigh (s.getMem nonceLoAddr) (s.getMem nonceHiAddr) (s.getMem counterAddr) =
      wireWord (headerPart x) 1 :=
    (congrArg₂ (fun lo hi => headerHigh lo hi (s.getMem counterAddr)) inputs.nonceLo inputs.nonceHi).trans
      ((congrArg (headerHigh _ _) inputs.counter).trans (headerHigh_part x))
  obtain ⟨u,n,k,hu,hn,hk,ret,usp,preserve,read,mem⟩ :=
    pack_raw_from_stream_start room deep old sp links pc src base raw rest lo hi inputs.width
  have body : BitVec.ofNat 18196 (packFold (tableDigit s) 308 0) = bodyPart x := by
    rw [bodyFold_value inputs.fields,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [body,assembly_encode] at read
  exact ⟨u,n,k,hu,hn,hk,ret,usp,preserve,read,mem⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def pathRow (l : ℕ) : Word := BitVec.ofNat 64 (12711808+144*l)
def pathWord (l j : ℕ) : Word := BitVec.ofNat 64 (12711808+144*l+16*j)
def maskRow (l : ℕ) : Word := BitVec.ofNat 64 (16773590+8*l)
def maskWord (l j : ℕ) : Word := BitVec.ofNat 64 (16773590+8*l+j)

def pathCounter (cnt j : ℕ) : Word := BitVec.ofNat 64 (j+1)-BitVec.ofNat 64 cnt

structure PathPackRegs (s : MachineState) (l slot bits : ℕ) : Prop where
  fields : s.getReg .x10 = packingFields
  bitOff : s.getReg .x11 = BitVec.ofNat 64 bits
  slotOff : s.getReg .x12 = BitVec.ofNat 64 slot
  level : s.getReg .x13 = BitVec.ofNat 64 l
  mask32 : s.getReg .x14 = 0xffffffff
  accum : s.getReg .x15 = accumBase
  skipTable : s.getReg .x16 = maskRow l
  nodes : s.getReg .x17 = pathRow l
  wordWidth : s.getReg .x18 = 64
  pairWidth : s.getReg .x19 = 128
  top : s.getReg .x30 = 3
  divisor : s.getReg .x31 = Tapered.HMSG_T
  one : s.getReg .x9 = 1

structure PathLayerEntry (s : MachineState) (l slot bits : ℕ) : Prop where
  pc : s.pc = 0x6588
  regs : PathPackRegs s l slot bits

def pathWorkRegs : List Reg := [.x1,.x5,.x6,.x7,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29]

theorem PathPackRegs.keep {s u : MachineState} {l slot bits : ℕ}
    (h : PathPackRegs s l slot bits) (reg : RegsPreserved pathWorkRegs s u) :
    PathPackRegs u l slot bits :=
  ⟨(reg .x10 (by decide)).trans h.fields,(reg .x11 (by decide)).trans h.bitOff,
    (reg .x12 (by decide)).trans h.slotOff,(reg .x13 (by decide)).trans h.level,
    (reg .x14 (by decide)).trans h.mask32,(reg .x15 (by decide)).trans h.accum,
    (reg .x16 (by decide)).trans h.skipTable,(reg .x17 (by decide)).trans h.nodes,
    (reg .x18 (by decide)).trans h.wordWidth,(reg .x19 (by decide)).trans h.pairWidth,
    (reg .x30 (by decide)).trans h.top,(reg .x31 (by decide)).trans h.divisor,
    (reg .x9 (by decide)).trans h.one⟩

structure PathCursor (s : MachineState) (l count j slot bits : ℕ) : Prop where
  common : PathPackRegs s l slot bits
  index : s.getReg .x20 = BitVec.ofNat 64 j
  remain : s.getReg .x21 = pathCounter count j
  mask : s.getReg .x22 = maskWord l (count+1-j)
  read : s.getReg .x23 = pathWord l j

theorem PathCursor.keep {s u : MachineState} {l count j slot bits : ℕ}
    (h : PathCursor s l count j slot bits) (r : RegsPreserved [.x5,.x24,.x25,.x26] s u) :
    PathCursor u l count j slot bits :=
  ⟨h.common.keep (r.mono (by decide)),(r .x20 (by decide)).trans h.index,
    (r .x21 (by decide)).trans h.remain,(r .x22 (by decide)).trans h.mask,
    (r .x23 (by decide)).trans h.read⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

abbrev RawFields := ℕ → ℕ

def fieldValue (s : MachineState) (i : ℕ) : ℕ :=
  let p := fieldAddr packingFields i
  (s.getMem p).toNat + 2^64 * (s.getMem (p+8#64)).toNat + 2^128 * (s.getMem (p+16#64)).toNat

def FieldAt (s : MachineState) (i n : ℕ) : Prop := fieldValue s i = n

def Fields (s : MachineState) (f : RawFields) : Prop :=
  ∀ i, i ≤ 173 → FieldAt s i (f i)

def HighData (s : MachineState) : Prop :=
  ∀ a : Word, 16773168 ≤ a.toNat → s.getMem a = Caller.signer.loaded.getMem a

def midSize (i : ℕ) : ℕ :=
  if i = 135 then merkleRadix
  else if i = 136 then guardRadix
  else if i = 137 then (four R_nonce).size
  else if i ≤ 141 then authRadix (i-138)
  else THI*2^TLO

def rawPair (f : RawFields) (i : ℕ) : RadixDigit :=
  if i ≤ 134 then (2^121, f (limbIndex i) % 2^121)
  else if i ≤ 142 then (midSize i, f (midIndex i))
  else if i ≤ 276 then (A, f (headIndex i) / 2^121 % 2^64)
  else (A, f (i-135))

def rawDigits (f : RawFields) := List.ofFn (fun i : Fin 308 => rawPair f (i.val+1))

def rawValue (f : RawFields) := evalDigits (rawDigits f) 0

def rawBody (f : RawFields) : WireBody := BitVec.ofNat 18196 (rawValue f)

theorem fieldAddr_eq (i : ℕ) : fieldAddr packingFields i = BitVec.ofNat 64 (1887488+24*i) := by
  rw [BitVec.ofNat_add]; rfl

theorem field_of_node {s : MachineState} {i : ℕ} {n : Node}
    (h : NodeAt s (fieldAddr packingFields i) n) : FieldAt s i n.toNat := by
  obtain ⟨e,b⟩ := h
  unfold FieldAt fieldValue
  rw [← e,registers,BitVec.toNat_ofNat]
  dsimp only
  omega

theorem low_part (a b c : Word) :
    a.toNat + 2^64*((b <<< (7:ℕ)) >>> (7:ℕ)).toNat =
      (a.toNat+2^64*b.toNat+2^128*c.toNat) % 2^121 := by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem high_part (a b c : Word) :
    ((c <<< (7:ℕ)) ||| (b >>> (57:ℕ))).toNat =
      (a.toNat+2^64*b.toNat+2^128*c.toNat) / 2^121 % 2^64 := by
  have h : (b >>> 57).toNat < 2^7 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    omega
  have e : (c <<< 7).toNat = (c.toNat % 2^57) <<< 7 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      show 2^64 = 2^57 * (2^7 : ℕ) by decide,Nat.mul_mod_mul_right]
  rw [BitVec.or_comm,BitVec.toNat_or,e,nat_lor_eq_add_of_shift h,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

theorem three_value (a b c : Word) :
    limbValue (firstThree a b c) 3 = a.toNat + 2^64*b.toNat + 2^128*c.toNat := by
  simp [limbValue,limbBase,firstThree]

theorem triple_value (s : MachineState) (i : ℕ) (f : Word) (sh : ℕ) :
    (memoryTriple s (fieldAddr packingFields i) f sh).asPair =
      (f.toNat * 2^sh,fieldValue s i) := by
  simp only [PackDigit.asPair,memoryTriple,three_value,fieldValue]

theorem limb_value (s : MachineState) (i : ℕ) :
    (limbDigit s packingFields i).asPair = (2^121,fieldValue s (limbIndex i) % 2^121) := by
  simp only [PackDigit.asPair,limbDigit,three_value,fieldValue,
    show (0:Word).toNat = 0 from rfl,Nat.mul_zero,Nat.add_zero]
  exact Prod.ext rfl (low_part _ _ _)

theorem head_value (s : MachineState) (i : ℕ) :
    (headDigit s packingFields i).asPair = (A,fieldValue s (headIndex i) / 2^121 % 2^64) := by
  simp only [PackDigit.asPair,headDigit,three_value,fieldValue,
    show (0:Word).toNat = 0 from rfl,Nat.mul_zero,Nat.add_zero]
  exact Prod.ext rfl (high_part _ _ _)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
theorem desc_word_417 {s : MachineState} (h : HighData s) :
    s.getMem 16776504 = 0x79008700780036#64 := by
  rw [h _ (by decide)]
  exact image_word .signer 417 _ _ (by decide) (by change _ ≤ signData.length;rw [signData_length];decide)
    (by decide +kernel)

theorem desc_word_418 {s : MachineState} (h : HighData s) :
    s.getMem 16776512 = 0x7900870079008f#64 := by
  rw [h _ (by decide)]
  exact image_word .signer 418 _ _ (by decide) (by change _ ≤ signData.length;rw [signData_length];decide)
    (by decide +kernel)

theorem desc_word_442 {s : MachineState} (h : HighData s) :
    s.getMem 16776704 = 0x8700790087#64 := by
  rw [h _ (by decide)]
  exact image_word .signer 442 _ _ (by decide) (by change _ ≤ signData.length;rw [signData_length];decide)
    (by decide +kernel)

theorem desc_word_443 {s : MachineState} (h : HighData s) :
    s.getMem 16776712 = 0x68009c00683390#64 := by
  rw [h _ (by decide)]
  exact image_word .signer 443 _ _ (by decide) (by change _ ≤ signData.length;rw [signData_length];decide)
    (by decide +kernel)

theorem desc_word_444 {s : MachineState} (h : HighData s) :
    s.getMem 16776720 = 0x6800b60068009e#64 := by
  rw [h _ (by decide)]
  exact image_word .signer 444 _ _ (by decide) (by change _ ≤ signData.length;rw [signData_length];decide)
    (by decide +kernel)

theorem desc_word_445 {s : MachineState} (h : HighData s) :
    s.getMem 16776728 = 0x79072f0050009e#64 := by
  rw [h _ (by decide)]
  exact image_word .signer 445 _ _ (by decide) (by change _ ≤ signData.length;rw [signData_length];decide)
    (by decide +kernel)

theorem descriptor_value {s : MachineState} {i : ℕ} (h : HighData s) (lo : 135 ≤ i) (hi : i ≤ 142) :
    (readHalf s (descriptorAddr i+2#64)).toNat * 2^(readHalf s (descriptorAddr i)).toNat =
      midSize i := by
  interval_cases i
  · change (LoadKind.hu.fromWord (s.getMem 16776504) (byteOffset (16776508:Word))).toNat *
      2^(LoadKind.hu.fromWord (s.getMem 16776504) (byteOffset (16776506:Word))).toNat = _
    rw [desc_word_417 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776512) (byteOffset (16776512:Word))).toNat *
      2^(LoadKind.hu.fromWord (s.getMem 16776504) (byteOffset (16776510:Word))).toNat = _
    rw [desc_word_417 h,desc_word_418 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776712) (byteOffset (16776712:Word))).toNat *
      2^(LoadKind.hu.fromWord (s.getMem 16776704) (byteOffset (16776710:Word))).toNat = _
    rw [desc_word_442 h,desc_word_443 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776712) (byteOffset (16776716:Word))).toNat *
      2^(LoadKind.hu.fromWord (s.getMem 16776712) (byteOffset (16776714:Word))).toNat = _
    rw [desc_word_443 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776720) (byteOffset (16776720:Word))).toNat *
      2^(LoadKind.hu.fromWord (s.getMem 16776712) (byteOffset (16776718:Word))).toNat = _
    rw [desc_word_443 h,desc_word_444 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776720) (byteOffset (16776724:Word))).toNat *
      2^(LoadKind.hu.fromWord (s.getMem 16776720) (byteOffset (16776722:Word))).toNat = _
    rw [desc_word_444 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776728) (byteOffset (16776728:Word))).toNat *
      2^(LoadKind.hu.fromWord (s.getMem 16776720) (byteOffset (16776726:Word))).toNat = _
    rw [desc_word_444 h,desc_word_445 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776728) (byteOffset (16776732:Word))).toNat *
      2^(LoadKind.hu.fromWord (s.getMem 16776728) (byteOffset (16776730:Word))).toNat = _
    rw [desc_word_445 h];decide +kernel

theorem tableDigit_raw {s : MachineState} {f : RawFields} (h : Fields s f) (high : HighData s)
    (i : ℕ) (hi : i ≤ 308) : (tableDigit s i).asPair = rawPair f i := by
  have value : ∀ j ≤ 173, fieldValue s j = f j := h
  unfold tableDigit rawPair
  split
  · rw [limb_value,value _ (by unfold limbIndex;split <;> omega)]
  split
  · unfold midDigit
    rw [triple_value,descriptor_value high (by omega) (by omega),
      value _ (by unfold midIndex;split <;> omega)]
  split
  · rw [head_value,value _ (by unfold headIndex;split <;> omega)]
  · unfold authDigit
    rw [triple_value,value _ (by omega)]
    rfl

theorem packFold_raw {s : MachineState} {f : RawFields} (h : Fields s f) (high : HighData s) :
    packFold (tableDigit s) 308 0 = rawValue f := by
  rw [packFold_eq_digits,rawValue,rawDigits]
  exact congrArg (fun xs : Fin 308 → RadixDigit => evalDigits (List.ofFn xs) 0)
    (funext fun i => tableDigit_raw h high (i.val+1) (by omega))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure Represents (f : RawFields) (x : ParsedSig) : Prop where
  other : f 0 = x.2.1.1.val
  guardVal : f 1 = x.2.1.2.1.val
  edge : ∀ i : Fin 49, f (2+i.val) = (x.2.1.2.2 i).val
  nonce : f 51 = ((four R_nonce).pack x.2.2.1).val
  sib0 : f 52 = x.2.2.2.1.1.val
  sib1 : f 53 = x.2.2.2.1.2.1.val
  sib2 : f 54 = x.2.2.2.1.2.2.1.val
  sib3 : f 55 = x.2.2.2.1.2.2.2.val
  top : f 56 = x.2.2.2.2.1.val
  cut : ∀ i : Fin htChains, f (57+i.val) = (x.2.2.2.2.2.1 i).val
  path : ∀ i : Fin authSlots, f (142+i.val) = (x.2.2.2.2.2.2.1 i).val

def rawSlice (f : RawFields) (a n : ℕ) := List.ofFn (fun i : Fin n => rawPair f (a+i.val+1))

theorem rawSlice_add (f : RawFields) (a n m : ℕ) :
    rawSlice f a (n+m) = rawSlice f a n ++ rawSlice f (a+n) m := by
  unfold rawSlice
  rw [List.ofFn_add]
  have eq : (fun i : Fin m => rawPair f (a+(Fin.natAdd n i).val+1)) =
      (fun i : Fin m => rawPair f (a+n+i.val+1)) := by
    funext i
    change rawPair f (a+(n+i.val)+1) = _
    rw [Nat.add_assoc a n i.val]
  rw [eq]
  rfl

theorem chain_head_eq {n : ℕ} (x : Fin n → Fin chainRadix) (i : Fin n) :
    (x i).val / 2^121 % 2^64 = (heads x i).val := by
  change (heads x i).val % 2^64 = _
  exact Nat.mod_eq_of_lt (lt_trans (heads x i).isLt (by decide))

variable {f : RawFields} {x : ParsedSig}

theorem Represents.edge_low (h : Represents f x) :
    rawSlice f 0 49 = vectorDigits (limbs x.2.1.2.2) := by
  apply congrArg List.ofFn
  funext i
  have e : limbIndex (0+i.val+1) = 2+i.val := by unfold limbIndex;split <;> omega
  rw [rawPair,if_pos (by omega),e,h.edge]
  rfl

theorem Represents.cut_low (h : Represents f x) :
    rawSlice f 49 htChains = vectorDigits (limbs x.2.2.2.2.2.1) := by
  apply congrArg List.ofFn
  funext i
  have n : htChains = 85 := rfl
  have e : limbIndex (49+i.val+1) = 57+i.val := by unfold limbIndex;split <;> omega
  rw [rawPair,if_pos (by omega),e,h.cut]
  rfl

theorem Represents.edge_high (h : Represents f x) :
    rawSlice f 142 49 = vectorDigits (heads x.2.1.2.2) := by
  apply congrArg List.ofFn
  funext i
  have e : headIndex (142+i.val+1) = 2+i.val := by unfold headIndex;split <;> omega
  rw [rawPair,if_neg (by omega),if_neg (by omega),if_pos (by omega),e,h.edge,chain_head_eq]

theorem Represents.cut_high (h : Represents f x) :
    rawSlice f 191 htChains = vectorDigits (heads x.2.2.2.2.2.1) := by
  apply congrArg List.ofFn
  funext i
  have n : htChains = 85 := rfl
  have e : headIndex (191+i.val+1) = 57+i.val := by unfold headIndex;split <;> omega
  rw [rawPair,if_neg (by omega),if_neg (by omega),if_pos (by omega),e,h.cut,chain_head_eq]

theorem Represents.path_high (h : Represents f x) :
    rawSlice f 276 authSlots = vectorDigits x.2.2.2.2.2.2.1 := by
  apply congrArg List.ofFn
  funext i
  rw [rawPair,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show 276+i.val+1-135 = 142+i.val by omega,h.path]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {f : RawFields} {x : ParsedSig}

theorem Represents.middle (h : Represents f x) :
    rawSlice f 134 8 =
      [(merkleRadix,x.2.1.1.val),(guardRadix,x.2.1.2.1.val),
        ((four R_nonce).size,((four R_nonce).pack x.2.2.1).val)] ++
      authDigits x.2.2.2.1 ++ [(THI*2^TLO,x.2.2.2.2.1.val)] := by
  change [(merkleRadix,f 0),(guardRadix,f 1),((four R_nonce).size,f 51),
    (authRadix 0,f 52),(authRadix 1,f 53),(authRadix 2,f 54),(authRadix 3,f 55),
    (THI*2^TLO,f 56)] = _
  rw [h.other,h.guardVal,h.nonce,h.sib0,h.sib1,h.sib2,h.sib3,h.top]
  rfl

theorem split_raw (f : RawFields) :
    rawDigits f = rawSlice f 0 49 ++ rawSlice f 49 htChains ++ rawSlice f 134 8 ++
      rawSlice f 142 49 ++ rawSlice f 191 htChains ++ rawSlice f 276 authSlots := by
  have init : rawDigits f = rawSlice f 0 308 := by
    simp only [rawDigits,rawSlice,Nat.zero_add]
  rw [init,rawSlice_add f 0 276 32,rawSlice_add f 0 191 85,
    rawSlice_add f 0 142 49,rawSlice_add f 0 134 8,rawSlice_add f 0 49 85]
  rfl

theorem Represents.raw_eq (h : Represents f x) : rawDigits f = bodyDigits x := by
  rw [split_raw,h.edge_low,h.cut_low,h.middle,h.edge_high,h.cut_high,h.path_high]
  simp only [bodyDigits,partitionFields,List.append_assoc,authDigits,List.cons_append,List.nil_append]

theorem rawValue_codec (h : Represents f x) : rawValue f = (bodyPart x).toNat := by
  rw [rawValue,h.raw_eq,bodyDigits_value]

theorem rawBody_codec (h : Represents f x) : rawBody f = bodyPart x := by
  rw [rawBody,rawValue_codec h,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def rawSalt (a b c d : OpenLayer) :=
  (a.salt + 11*(b.salt+10*(c.salt+10*d.salt))) % 2^64

def rawPayload (f : Signed) (a b c d : OpenLayer) : RawFields := fun i =>
  let o := fourLayers a b c d
  if i = 0 then f.other.toNat
  else if i = 1 then f.proof.privateCut.toNat
  else if i < 51 then (f.proof.edge (i-2)).toNat
  else if i = 51 then rawSalt a b c d
  else if i < 56 then (o (i-52)).sibling.toNat / CT (i-52)
  else if i = 56 then (topStrip (d.path.getLastD 0)).1
  else if i < 142 then ((allCuts o).getD (i-57) 0).toNat
  else ((allPaths o).getD (i-142) 0).toNat / 2^120

section Memory

variable (f : Signed) (a b c d : OpenLayer)

theorem rawPayload_other : rawPayload f a b c d 0 = f.other.toNat := rfl

theorem rawPayload_guard : rawPayload f a b c d 1 = f.proof.privateCut.toNat := rfl

theorem rawPayload_edge {i : ℕ} (hi : i < 49) :
    rawPayload f a b c d (2+i) = (f.proof.edge i).toNat := by
  simp only [rawPayload,if_neg (by omega : ¬ 2+i=0),if_neg (by omega : ¬ 2+i=1),
    if_pos (by omega : 2+i<51),Nat.add_sub_cancel_left]

theorem rawPayload_salt : rawPayload f a b c d 51 = rawSalt a b c d := rfl

theorem rawPayload_sibling {i : ℕ} (hi : i < 4) :
    rawPayload f a b c d (52+i) = (fourLayers a b c d i).sibling.toNat / CT i := by
  interval_cases i <;> rfl

theorem rawPayload_top : rawPayload f a b c d 56 = (topStrip (d.path.getLastD 0)).1 := rfl

theorem rawPayload_cut {i : ℕ} (hi : i < 85) :
    rawPayload f a b c d (57+i) = ((allCuts (fourLayers a b c d)).getD i 0).toNat := by
  simp only [rawPayload,if_neg (by omega : ¬ 57+i=0),if_neg (by omega : ¬ 57+i=1),
    if_neg (by omega : ¬ 57+i<51),if_neg (by omega : ¬ 57+i=51),if_neg (by omega : ¬ 57+i<56),
    if_neg (by omega : ¬ 57+i=56),if_pos (by omega : 57+i<142),Nat.add_sub_cancel_left]

theorem rawPayload_path (i : ℕ) :
    rawPayload f a b c d (142+i) = ((allPaths (fourLayers a b c d)).getD i 0).toNat / 2^120 := by
  simp only [rawPayload,if_neg (by omega : ¬ 142+i=0),if_neg (by omega : ¬ 142+i=1),
    if_neg (by omega : ¬ 142+i<51),if_neg (by omega : ¬ 142+i=51),if_neg (by omega : ¬ 142+i<56),
    if_neg (by omega : ¬ 142+i=56),if_neg (by omega : ¬ 142+i<142),Nat.add_sub_cancel_left]

theorem allCuts_four :
    allCuts (fourLayers a b c d) = a.cuts ++ b.cuts ++ c.cuts ++ d.cuts := by
  simp only [allCuts,show List.range 4 = [0,1,2,3] by decide,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc]
  rfl

theorem allPaths_four :
    allPaths (fourLayers a b c d) = a.path ++ b.path ++ c.path ++ d.path.dropLast := by
  simp only [allPaths,show List.range 4 = [0,1,2,3] by decide,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc]
  rfl

end Memory

theorem fields_iff (s : MachineState) (f : Signed) (a b c d : OpenLayer) :
    Fields s (rawPayload f a b c d) ↔
      FieldAt s 0 f.other.toNat ∧ FieldAt s 1 f.proof.privateCut.toNat ∧
      (∀ i < 49, FieldAt s (2+i) (f.proof.edge i).toNat) ∧
      FieldAt s 51 (rawSalt a b c d) ∧
      (∀ i < 4, FieldAt s (52+i) ((fourLayers a b c d i).sibling.toNat / CT i)) ∧
      FieldAt s 56 (topStrip (d.path.getLastD 0)).1 ∧
      (∀ i < 85, FieldAt s (57+i) ((allCuts (fourLayers a b c d)).getD i 0).toNat) ∧
      (∀ i < 32, FieldAt s (142+i) (((allPaths (fourLayers a b c d)).getD i 0).toNat / 2^120)) := by
  constructor
  · intro h
    refine ⟨h 0 (by decide),h 1 (by decide),?_,h 51 (by decide),?_,h 56 (by decide),?_,?_⟩
    · intro i hi;rw [← rawPayload_edge f a b c d hi];exact h _ (by omega)
    · intro i hi;rw [← rawPayload_sibling f a b c d hi];exact h _ (by omega)
    · intro i hi;rw [← rawPayload_cut f a b c d hi];exact h _ (by omega)
    · intro i _;rw [← rawPayload_path f a b c d i];exact h _ (by omega)
  · rintro ⟨o,g,e,n,bh,t,cuts,paths⟩ i hi
    by_cases eq : i = 0
    · subst i;exact o
    by_cases eq1 : i = 1
    · subst i;exact g
    by_cases lo : i < 51
    · rw [show i = 2+(i-2) by omega,rawPayload_edge _ _ _ _ _ (by omega)]
      exact e _ (by omega)
    by_cases eq2 : i = 51
    · subst i;exact n
    by_cases mid : i < 56
    · rw [show i = 52+(i-52) by omega,rawPayload_sibling _ _ _ _ _ (by omega)]
      exact bh _ (by omega)
    by_cases eq3 : i = 56
    · subst i;exact t
    by_cases cut : i < 142
    · rw [show i = 57+(i-57) by omega,rawPayload_cut _ _ _ _ _ (by omega)]
      exact cuts _ (by omega)
    · rw [show i = 142+(i-142) by omega,rawPayload_path]
      exact paths _ (by omega)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem bounded_getD {xs : List Node} {k : ℕ} (pos : 0 < k)
    (bound : ∀ x ∈ xs, x.toNat < k) (i : ℕ) : (xs.getD i 0).toNat < k := by
  by_cases h : i < xs.length
  · rw [List.getD_eq_getElem _ _ h]
    exact bound _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact pos

theorem cuts_fit {p : Pos} {o : ℕ → OpenLayer} (h : FitsLayers p o) (i : ℕ) :
    ((allCuts o).getD i 0).toNat < chainRadix := by
  refine bounded_getD (by decide) ?_ i
  intro x hx
  obtain ⟨j,hj,k⟩ := List.mem_flatMap.mp hx
  exact (h j (List.mem_range.mp hj)).cuts x k

theorem paths_fit {p : Pos} {o : ℕ → OpenLayer} (h : FitsLayers p o) (i : ℕ) :
    ((allPaths o).getD i 0).toNat / 2^120 < A := by
  have b : ((allPaths o).getD i 0).toNat < merkleRadix := by
    refine bounded_getD (by decide) ?_ i
    intro x hx
    obtain ⟨j,hj,k⟩ := List.mem_flatMap.mp hx
    apply (h j (List.mem_range.mp hj)).nodes
    unfold sentPath at k
    split at k
    · exact List.dropLast_subset _ k
    · exact k
  unfold merkleRadix A at b
  unfold A
  omega

theorem salt_fit {p : Pos} {a b c d : OpenLayer} (h : FitsLayers p (fourLayers a b c d)) :
    rawSalt a b c d = ((four R_nonce).pack (packHT p a b c d).1).val := by
  have ha : a.salt < 11 := (h 0 (by decide)).salt
  have hb : b.salt < 10 := (h 1 (by decide)).salt
  have hc : c.salt < 10 := (h 2 (by decide)).salt
  have hd : d.salt < 12 := (h 3 (by decide)).salt
  change (a.salt + 11*(b.salt+10*(c.salt+10*d.salt))) % 2^64 =
    a.salt % 11 + 11*(b.salt % 10 + 10*(c.salt % 10 + 10*(d.salt % 12)))
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt (by omega)]

theorem rawPayload_represents (hd : Header) {p : Pos} {f : Signed} {a b c d : OpenLayer}
    (ef : f.Encodable) (h : FitsLayers p (fourLayers a b c d)) :
    Represents (rawPayload f a b c d) (hd,packFts f,packHT p a b c d) := by
  constructor
  · exact (Nat.mod_eq_of_lt ef.1).symm
  · exact (Nat.mod_eq_of_lt ef.2.1).symm
  · intro i
    rw [rawPayload_edge _ _ _ _ _ i.isLt]
    exact (Nat.mod_eq_of_lt (ef.2.2 _ i.isLt)).symm
  · exact salt_fit h
  · exact (Nat.mod_eq_of_lt (HT.rem0_fits 0 (by decide) _ (h 0 (by decide)).sibling)).symm
  · exact (Nat.mod_eq_of_lt (HT.rem0_fits 1 (by decide) _ (h 1 (by decide)).sibling)).symm
  · exact (Nat.mod_eq_of_lt (HT.rem0_fits 2 (by decide) _ (h 2 (by decide)).sibling)).symm
  · exact (Nat.mod_eq_of_lt (HT.rem0_fits 3 (by decide) _ (h 3 (by decide)).sibling)).symm
  · have hx : (d.path.getLastD 0).toNat < merkleRadix := by
      rcases List.mem_cons.mp (List.getLastD_mem_cons (l:=d.path) (a:=(0 : Node))) with e|he
      · rw [e];decide
      · exact (h 3 (by decide)).nodes _ he
    exact (Nat.mod_eq_of_lt (HT.top_fits _ hx)).symm
  · intro i
    rw [rawPayload_cut _ _ _ _ _ (show i.val < 85 from i.isLt)]
    have hc := cuts_fit h i.val
    rw [allCuts_four] at hc ⊢
    exact (Nat.mod_eq_of_lt hc).symm
  · intro i
    rw [rawPayload_path]
    have hc := paths_fit h i.val
    rw [allPaths_four] at hc ⊢
    exact (Nat.mod_eq_of_lt hc).symm

def rawSignature (hd : Header) (p : Pos) (f : Signed) (a b c d : OpenLayer) : Sig :=
  let x := (hd,packFts f,packHT p a b c d)
  assembly (headerPart x) (streamPart x) (rawBody (rawPayload f a b c d))

theorem rawSignature_eq (hd : Header) {p : Pos} {f : Signed} {a b c d : OpenLayer}
    (ef : f.Encodable) (h : FitsLayers p (fourLayers a b c d)) :
    rawSignature hd p f a b c d = encode (hd,packFts f,packHT p a b c d) := by
  unfold rawSignature
  rw [rawBody_codec (rawPayload_represents hd ef h)]
  exact assembly_encode _

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem field_of_slot {s : MachineState} {i : ℕ} {n : Node}
    (h : NodeAt s (BitVec.ofNat 64 (1887488+24*i)) n) : FieldAt s i n.toNat :=
  field_of_node (by rw [fieldAddr_eq];exact h)

theorem cut_fields {s : MachineState} {a b c d : OpenLayer}
    (sizes : ∀ l < 3, (fourLayers a b c d l).cuts.length = L l)
    (cuts : ∀ l < 4, ∀ j < L l,
      NodeAt s (LowerLeaf.cutAt l j) ((fourLayers a b c d l).cuts.getD j 0)) :
    ∀ i < 85, FieldAt s (57+i) ((allCuts (fourLayers a b c d)).getD i 0).toNat := by
  have sa : a.cuts.length = 20 := sizes 0 (by decide)
  have sb : b.cuts.length = 22 := sizes 1 (by decide)
  have sc : c.cuts.length = 21 := sizes 2 (by decide)
  have sab : (a.cuts++b.cuts).length = 42 := by rw [List.length_append,sa,sb]
  have sabc : (a.cuts++b.cuts++c.cuts).length = 63 := by rw [List.length_append,sab,sc]
  intro i hi
  apply field_of_slot
  rw [allCuts_four]
  by_cases step3 : i < 63
  · rw [List.getD_append _ _ _ _ (by omega)]
    by_cases step2 : i < 42
    · rw [List.getD_append _ _ _ _ (by omega)]
      by_cases step1 : i < 20
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact cuts 0 (by decide) i step1
      · rw [List.getD_append_right _ _ _ _ (by omega),sa,show 57+i=77+(i-20) by omega]
        exact cuts 1 (by decide) (i-20) (show i-20 < 22 by omega)
    · rw [List.getD_append_right _ _ _ _ (by omega),sab,show 57+i=99+(i-42) by omega]
      exact cuts 2 (by decide) (i-42) (show i-42 < 21 by omega)
  · rw [List.getD_append_right _ _ _ _ (by omega),sabc,show 57+i=120+(i-63) by omega]
    exact cuts 3 (by decide) (i-63) (show i-63 < 22 by omega)

theorem fields_of_openings {s : MachineState} {f : Signed} {a b c d : OpenLayer}
    (other : NodeAt s 1887488 f.other)
    (guardVal : NodeAt s 1887512 f.proof.privateCut)
    (edge : ∀ i < 49, NodeAt s (BitVec.ofNat 64 (1887488+24*(i+2))) (f.proof.edge i))
    (salts : FieldAt s 51 (rawSalt a b c d))
    (siblings : ∀ i < 4, FieldAt s (52+i) ((fourLayers a b c d i).sibling.toNat / CT i))
    (top : FieldAt s 56 (topStrip (d.path.getLastD 0)).1)
    (sizes : ∀ l < 3, (fourLayers a b c d l).cuts.length = L l)
    (cuts : ∀ l < 4, ∀ j < L l,
      NodeAt s (LowerLeaf.cutAt l j) ((fourLayers a b c d l).cuts.getD j 0))
    (paths : ∀ i < 32, FieldAt s (142+i) (((allPaths (fourLayers a b c d)).getD i 0).toNat / 2^120)) :
    Fields s (rawPayload f a b c d) := by
  apply (fields_iff ..).2
  refine ⟨field_of_slot other,field_of_slot guardVal,?_,salts,siblings,top,cut_fields sizes cuts,paths⟩
  intro i hi
  rw [Nat.add_comm 2 i]
  exact field_of_slot (edge i hi)

theorem FieldAt.move {s u : MachineState} {i n : ℕ} (h : FieldAt s i n)
    (hi : i ≤ 173) (mem : ∀ q : Word, 1887488+24*i ≤ q.toNat →
      q.toNat < 1887488+24*(i+1) → u.getMem q = s.getMem q) : FieldAt u i n := by
  have lo : (fieldAddr packingFields i).toNat = 1887488+24*i := by
    simpa only [show BitVec.ofNat 64 0 = (0:Word) from rfl,add_zero,Nat.add_zero] using
      fieldAddr_nat hi (by decide : 0 ≤ 16)
  have mid : (fieldAddr packingFields i+8#64).toNat = 1887488+24*i+8 :=
    fieldAddr_nat hi (by decide : 8 ≤ 16)
  have top : (fieldAddr packingFields i+16#64).toNat = 1887488+24*i+16 :=
    fieldAddr_nat hi (by decide : 16 ≤ 16)
  unfold FieldAt fieldValue
  dsimp only
  rw [mem _ (by omega) (by omega),mem _ (by omega) (by omega),mem _ (by omega) (by omega)]
  exact h

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem descriptor_width {s : MachineState} (h : HighData s)
    (i : ℕ) (lo : 135 ≤ i) (hi : i ≤ 142) :
    (readHalf s (descriptorAddr i)).toNat ≤ 121 := by
  interval_cases i
  · change (LoadKind.hu.fromWord (s.getMem 16776504) (byteOffset (16776506:Word))).toNat ≤ _
    rw [desc_word_417 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776504) (byteOffset (16776510:Word))).toNat ≤ _
    rw [desc_word_417 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776704) (byteOffset (16776710:Word))).toNat ≤ _
    rw [desc_word_442 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776712) (byteOffset (16776714:Word))).toNat ≤ _
    rw [desc_word_443 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776712) (byteOffset (16776718:Word))).toNat ≤ _
    rw [desc_word_443 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776720) (byteOffset (16776722:Word))).toNat ≤ _
    rw [desc_word_444 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776720) (byteOffset (16776726:Word))).toNat ≤ _
    rw [desc_word_444 h];decide +kernel
  · change (LoadKind.hu.fromWord (s.getMem 16776728) (byteOffset (16776730:Word))).toNat ≤ _
    rw [desc_word_445 h];decide +kernel

theorem nonce_words {x : ParsedSig} {a b : Word}
    (e : a.toNat + b.toNat * 2^64 = nonceNum (x.1.1,x.1.2.1)) :
    a = wireWord (noncePart x) 0 ∧ b = wireWord (noncePart x) 1 := by
  have lt := nonce_lt (x.1.1,x.1.2.1)
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [wireWord,BitVec.extractLsb'_toNat,noncePart,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,
      Nat.shiftRight_eq_div_pow,← e] <;> omega

theorem counter_word (ctr : ℕ) (bound : ctr < CR 0) :
    BitVec.ofNat 64 ctr = (BitVec.ofNat 24 (low (2^24) ctr).val).setWidth 64 := by
  have lt : ctr < 2^24 := lt_trans bound (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_setWidth,BitVec.toNat_ofNat,low]
  dsimp only
  rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem raw_stream (hd : Header) (p : Pos) (f : Signed) (a b c d : OpenLayer) :
    streamPart (hd,packFts f,packHT p a b c d) =
      BitVec.ofNat 3667 (streamOf p (allPaths (fourLayers a b c d))) := by
  rw [allPaths_four]
  change BitVec.ofNat 3667 ((streamOf p (a.path ++ b.path ++ c.path ++ d.path.dropLast)) % 2^streamBits) = _
  apply BitVec.eq_of_toNat_eq
  rw [stream_size_pack,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mod]

theorem packSignature_from_stream {orig s : MachineState} {fp : Word}
    {p : Pos} {f : Signed} {a b c d : OpenLayer} {nonce : Nonce} {ctr : ℕ}
    (room : LowerLeaf.Room fp) (deep : 12859584 ≤ fp.toNat) (old : orig.getReg .x2=fp)
    (sp : s.getReg .x2=adjusted fp) (links : LowerLeaf.Saved orig s fp)
    (pc : s.pc=0x6814) (src : s.getReg .x15=accumBase) (base : s.getReg .x10=packingFields)
    (raw : ∀ j < 58, s.getMem (accumAt j) = wireWord
      (BitVec.ofNat 3667 (streamOf p (allPaths (fourLayers a b c d)))) j)
    (rest : ∀ j, 58 ≤ j → j < 345 → s.getMem (accumAt j) = 0)
    (nonceEq : (s.getMem nonceLoAddr).toNat + (s.getMem nonceHiAddr).toNat * 2^64 = nonceNum nonce)
    (count : s.getMem counterAddr = BitVec.ofNat 64 ctr) (bound : ctr < CR 0)
    (fields : Fields s (rawPayload f a b c d)) (high : HighData s) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 3737144 ∧ k ≤ 4374704 ∧
      u.pc = orig.getReg .x1 &&& ~~~1#64 ∧ u.getReg .x2 = fp ∧
      (∀ r ∈ FtsVerify.preserved, u.getReg r = orig.getReg r) ∧
      readBuffer u 80 SZ = rawSignature (nonce.1,nonce.2,low (2^24) ctr) p f a b c d ∧
      (∀ q, 16769368 ≤ q.toNat → u.getMem q = s.getMem q) := by
  let hd : Header := (nonce.1,nonce.2,low (2^24) ctr)
  let x : ParsedSig := (hd,packFts f,packHT p a b c d)
  obtain ⟨lo,hi⟩ := nonce_words (x:=x) nonceEq
  have h0 := headerLow_part x
  have h1 := headerHigh_part x
  have hc : s.getMem counterAddr = (ctrPart x).setWidth 64 := count.trans (counter_word ctr bound)
  rw [← lo,← hi] at h0
  rw [← lo,← hi,← hc] at h1
  rw [← raw_stream hd p f a b c d] at raw
  have complete := pack_raw_from_stream_start room deep old sp links pc src base raw rest
    h0 h1 (descriptor_width high)
  rw [packFold_raw fields high] at complete
  exact complete

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CarryWord Chains
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
open Attempt (sp Pushed packStart outerLink Opened)
variable {s u v : MachineState} {p : Pos} {l j : ℕ} {n : Node}
variable {a b c d : OpenLayer} {f : Signed} {nonce : Nonce} {ctr : ℕ}

/-- Input addresses read by the native packer. The gaps are its writable fields. -/
def Watched (q : Word) : Prop :=
  (128160 ≤ q.toNat ∧ q.toNat < 128176) ∨
  (364464 ≤ q.toNat ∧ q.toNat < 364528) ∨
  (1887488 ≤ q.toNat ∧ q.toNat < 1888712) ∨
  (1888856 ≤ q.toNat ∧ q.toNat < 1890896) ∨
  (12710136 ≤ q.toNat ∧ q.toNat < 12710168) ∨
  (12711792 ≤ q.toNat ∧ q.toNat < 12712416) ∨ 16773168 ≤ q.toNat

structure Source (s : MachineState) (nonce : Nonce) (ctr : ℕ) (p : Pos) (f : Signed)
    (a b c d : OpenLayer) : Prop where
  high : HighData s
  depths : ∀ l < 4, (s.getMem (Digits.shallowBase l)).toNat = HT.shallow p l
  siblings : ∀ l < 4, Init.nodeAt s (LowerSave.siblingSlot l) (fourLayers a b c d l).sibling
  salts : ∀ l < 4, (s.getMem (Attempt.winOffset l)).toNat = (fourLayers a b c d l).salt
  paths : ∀ l < 4, ∀ j < (fourLayers a b c d l).path.length,
    Init.nodeAt s (BitVec.ofNat 64 (12711808+144*l+16*j)) ((fourLayers a b c d l).path.getD j 0)
  lens : ∀ l < 4, (fourLayers a b c d l).path.length = HT.pathLen p l - 1
  ring : Attempt.RingFields s f
  sizes : ∀ l < 4, (fourLayers a b c d l).cuts.length = L l
  cuts : ∀ l < 4, ∀ j < L l, NodeAt s (LowerLeaf.cutAt l j) ((fourLayers a b c d l).cuts.getD j 0)
  nonceEq : (s.getMem nonceLoAddr).toNat + (s.getMem nonceHiAddr).toNat * 2^64 = nonceNum nonce
  count : s.getMem counterAddr = BitVec.ofNat 64 ctr
  bound : ctr < CR 0

theorem Source.keep (h : Source s nonce ctr p f a b c d)
    (eq : ∀ q : Word, Watched q → u.getMem q = s.getMem q) : Source u nonce ctr p f a b c d := by
  refine ⟨fun q hq => (eq _ (by unfold Watched;omega)).trans (h.high q hq),?_,?_,?_,?_,
    h.lens,h.ring.keep (fun q lo hi => eq _ (by unfold Watched;omega)),h.sizes,?_,?_,
    (eq _ (by unfold Watched;decide)).trans h.count,h.bound⟩
  · intro l hl
    rw [eq _ (by unfold Watched;interval_cases l <;> decide),h.depths l hl]
  · intro l hl
    rw [Init.nodeAt,eq _ (by unfold Watched;interval_cases l <;> decide),
      eq _ (by unfold Watched;interval_cases l <;> decide)]
    exact h.siblings l hl
  · intro l hl
    rw [eq _ (by unfold Watched;interval_cases l <;> decide),h.salts l hl]
  · intro l hl j hj
    rw [h.lens l hl] at hj
    have len : HT.pathLen p l ≤ 10 := by
      unfold HT.pathLen HT.shallow
      interval_cases l <;> split <;> decide
    have addr : (BitVec.ofNat 64 (12711808+144*l+16*j)).toNat = 12711808+144*l+16*j :=
      Nat.mod_eq_of_lt (by omega)
    have plus : (BitVec.ofNat 64 (12711808+144*l+16*j)+8#64).toNat = 12711808+144*l+16*j+8 := by
      rw [BitVec.toNat_add,addr,show (8#64).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
    rw [Init.nodeAt,eq _ (by unfold Watched;omega),eq _ (by unfold Watched;omega)]
    exact h.paths l hl j (by rwa [h.lens l hl])
  · intro l hl j hj
    have off : 57 ≤ LowerLeaf.layerOff l + j ∧ LowerLeaf.layerOff l + j < 142 := by
      interval_cases l <;> simp only [LowerLeaf.layerOff,L] at * <;> omega
    have addr : (LowerLeaf.cutAt l j).toNat = 1887488+24*(LowerLeaf.layerOff l+j) :=
      Nat.mod_eq_of_lt (by omega)
    have plus (k : ℕ) (hk : k ≤ 16) :
        (LowerLeaf.cutAt l j + BitVec.ofNat 64 k).toNat = 1887488+24*(LowerLeaf.layerOff l+j)+k := by
      rw [BitVec.toNat_add,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    have mid := plus 8 (by decide)
    have top := plus 16 (by decide)
    rw [NodeAt,eq _ (by unfold Watched;omega),eq _ (by unfold Watched;omega),eq _ (by unfold Watched;omega)]
    exact h.cuts l hl j hj
  · rw [eq _ (by unfold Watched;decide),eq _ (by unfold Watched;decide),h.nonceEq]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CarryWord Chains
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
open Attempt (sp Pushed packStart outerLink Opened)
variable {s u v : MachineState} {p : Pos} {l j : ℕ} {n : Node}
variable {a b c d : OpenLayer} {f : Signed} {nonce : Nonce} {ctr : ℕ}

open Attempt (LayerFields RingFields)
variable {seed : Seed} {t : Top} {dm : Digest} {m : Answer} {r : Salt} {i : Trial}
    {left : ℕ} {ta : Tops} {pa : Pairs}

theorem sibling_node {s : MachineState} {l : ℕ} {n : Node} (h : LowerSave.SiblingAt s l n) :
    Init.nodeAt s (LowerSave.siblingSlot l) n := by
  have e := h.1
  change registers (s.getMem (LowerSave.siblingSlot l)) (s.getMem (LowerSave.siblingSlot l+8#64)) 0 = n at e
  rw [Init.nodeAt,← e,registers,BitVec.toNat_ofNat,show (0:Word).toNat = 0 from rfl,
    Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]

theorem arm_public (hl : l < 3) (q : Word) (h : Attempt.arm l q) : OpenTop.Public sp q := by
  have st : sp.toNat = 16769088 := rfl
  have off := Attempt.corridor_bounds hl
  have salt : OpenTop.saltSlot.toNat = 12712408 := rfl
  unfold OpenTop.Public OpenTop.Stable
  unfold Attempt.arm at h
  have ne : q ≠ OpenTop.saltSlot := by
    intro he
    have eq : q.toNat = 12712408 := (congrArg BitVec.toNat he).trans salt
    rcases h with b|b|b|b
    · omega
    · omega
    · omega
    · rw [b,Attempt.offset_nat hl] at eq;omega
  rcases h with b|b|b|b
  · exact ⟨by omega,by omega,ne,by omega⟩
  · exact ⟨by omega,by omega,ne,by omega⟩
  · exact ⟨by omega,by omega,ne,by omega⟩
  · have e : q.toNat = 12712384+8*l := by rw [b,Attempt.offset_nat hl]
    exact ⟨by omega,by omega,ne,by omega⟩

theorem after_open_stable (ret : OpenTop.Returned (OpenTop.attemptOpenState u) v sp d) :
    Attempt.Stable u v := by
  intro q hq
  have st : sp.toNat = 16769088 := rfl
  unfold Attempt.fixed at hq
  have ne : q ≠ OpenTop.saltSlot := by
    rintro rfl
    rw [show OpenTop.saltSlot.toNat = 12712408 from rfl] at hq
    omega
  exact ret.frame q ⟨by unfold OpenTop.Stable;omega,by omega,ne,by omega⟩

theorem prepare_source
    (entry : AttemptEntry (Init.region seed t) t m r i left ta pa dm s)
    (opened : Opened s u dm.1 f ctr a b c)
    (pc : v.pc = 0x238c)
    (ret : OpenTop.Returned (OpenTop.attemptOpenState u) v sp d)
    (len : d.path.length = HT.pathLen dm.1 3 - 1) (size : d.cuts.length = 22) :
    (packStart v).pc = 0x62e4 ∧ (packStart v).getReg .x2 = sp ∧
      Pushed s v ∧ v.getMem outerLink = 0x1018 ∧
      Source (packStart v) (trialNonce r i) ctr dm.1 f a b c d := by
  have hs := Attempt.state entry
  have data : Init.Data seed t s := hs.core.mem
  have fr := opened.archive.stable.trans (after_open_stable ret)
  have ha := opened.first.keep (u:=v) (by decide)
    (fun q hq => ret.frame _ (arm_public (by decide) q hq))
  have hb := opened.second.keep (u:=v) (by decide)
    (fun q hq => ret.frame _ (arm_public (by decide) q hq))
  have hc := opened.third.keep (u:=v) (by decide)
    (fun q hq => ret.frame _ (arm_public (by decide) q hq))
  have st : sp.toNat = 16769088 := rfl
  have old : Pushed s v := by
    refine opened.archive.pushed.keep ?_
    intro q lo hi
    have ne : q ≠ OpenTop.saltSlot := by
      rintro rfl
      rw [show OpenTop.saltSlot.toNat = 12712408 from rfl] at lo;omega
    exact ret.frame q ⟨by unfold OpenTop.Stable;omega,by omega,ne,by omega⟩
  have ring : RingFields v f := by
    refine opened.archive.fields.keep ?_
    intro q lo hi
    have ne : q ≠ OpenTop.saltSlot := by
      rintro rfl
      rw [show OpenTop.saltSlot.toNat = 12712408 from rfl] at hi;omega
    exact ret.frame q ⟨by unfold OpenTop.Stable;omega,by omega,ne,by omega⟩
  have link := (fr outerLink (by unfold Attempt.fixed;decide)).trans hs.core.frame.2
  have ar := Attempt.call_pack pc
  refine ⟨ar.2.1,ret.sp,old,link,Source.keep (s:=v) ?_ (fun q _ => congrFun ar.2.2.2 q)⟩
  refine ⟨(fr.data data).pre.high,(fr.path hs.path).depths,?_,?_,?_,?_,ring,?_,?_,?_,?_,opened.bound⟩
  · intro l hl
    interval_cases l
    · exact sibling_node ha.sibling
    · exact sibling_node hb.sibling
    · exact sibling_node hc.sibling
    · exact ret.sibling
  · intro l hl
    interval_cases l
    · exact ha.salt
    · exact hb.salt
    · exact hc.salt
    · exact ret.salt
  · intro l hl
    interval_cases l
    · exact ha.nodes
    · exact hb.nodes
    · exact hc.nodes
    · exact ret.path
  · intro l hl
    interval_cases l
    · exact opened.lenA
    · exact opened.lenB
    · exact opened.lenC
    · exact len
  · intro l hl
    interval_cases l
    · exact ha.size
    · exact hb.size
    · exact hc.size
    · exact size
  · intro l hl
    interval_cases l
    · exact ha.cuts
    · exact hb.cuts
    · exact hc.cuts
    · exact ret.cuts
  · rw [fr _ (by unfold Attempt.fixed;decide),fr _ (by unfold Attempt.fixed;decide)]
    exact hs.nonce
  · exact (ret.frame _ (by unfold OpenTop.Public OpenTop.Stable;decide)).trans opened.archive.count

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CarryWord Chains
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
open Attempt (sp Pushed packStart outerLink Opened)
variable {s u v : MachineState} {p : Pos} {l j : ℕ} {n : Node}
variable {a b c d : OpenLayer} {f : Signed} {nonce : Nonce} {ctr : ℕ}

theorem Source.after_entry (h : Source s nonce ctr p f a b c d) (ent : PackEntry s u sp) :
    Source u nonce ctr p f a b c d := by
  apply h.keep
  intro q hq
  have st : sp.toNat = 16769088 := rfl
  unfold Watched at hq
  exact ent.outside _ (by omega) (by omega)

theorem Source.to_fields (h : Source s nonce ctr p f a b c d)
    (salts : FieldAt s 51 (rawSalt a b c d))
    (siblings : ∀ i < 4, FieldAt s (52+i) ((fourLayers a b c d i).sibling.toNat / CT i))
    (top : FieldAt s 56 (topStrip (d.path.getLastD 0)).1)
    (paths : ∀ i < 32, FieldAt s (142+i) (((allPaths (fourLayers a b c d)).getD i 0).toNat / 2^120)) :
    Fields s (rawPayload f a b c d) :=
  fields_of_openings h.ring.other h.ring.privateCut h.ring.edge salts siblings top
    (fun l hl => h.sizes l (by omega)) h.cuts paths

theorem Source.finish_stream {orig : MachineState} (h : Source s nonce ctr p f a b c d)
    (old : orig.getReg .x2 = sp) (st : s.getReg .x2 = adjusted sp)
    (links : LowerLeaf.Saved orig s sp)
    (pc : s.pc=0x6814) (src : s.getReg .x15=accumBase) (base : s.getReg .x10=packingFields)
    (raw : ∀ j < 58, s.getMem (accumAt j) = wireWord
      (BitVec.ofNat 3667 (streamOf p (allPaths (fourLayers a b c d)))) j)
    (rest : ∀ j, 58 ≤ j → j < 345 → s.getMem (accumAt j) = 0)
    (salts : FieldAt s 51 (rawSalt a b c d))
    (siblings : ∀ i < 4, FieldAt s (52+i) ((fourLayers a b c d i).sibling.toNat / CT i))
    (top : FieldAt s 56 (topStrip (d.path.getLastD 0)).1)
    (paths : ∀ i < 32, FieldAt s (142+i) (((allPaths (fourLayers a b c d)).getD i 0).toNat / 2^120)) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 3737144 ∧ k ≤ 4374704 ∧
      u.pc = orig.getReg .x1 &&& ~~~1#64 ∧ u.getReg .x2 = sp ∧
      (∀ r ∈ FtsVerify.preserved, u.getReg r = orig.getReg r) ∧
      readBuffer u 80 SZ = rawSignature (nonce.1,nonce.2,low (2^24) ctr) p f a b c d ∧
      (∀ q, 16769368 ≤ q.toNat → u.getMem q = s.getMem q) :=
  packSignature_from_stream Attempt.room.toRoom (by decide) old st links pc src base raw rest
    h.nonceEq h.count h.bound (h.to_fields salts siblings top paths) h.high

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CarryWord Chains
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
open Attempt (sp Pushed packStart outerLink Opened)
variable {s u v : MachineState} {p : Pos} {l j : ℕ} {n : Node}
variable {a b c d : OpenLayer} {f : Signed} {nonce : Nonce} {ctr : ℕ}

open KeyRoot (Within)

def wireSerializer : Attempt.Serializer where
  write n ctr p f a b c d := rawSignature (n.1,n.2,low (2^24) ctr) p f a b c d
  agrees := fun _ _ _ _ _ _ _ _ ef h => rawSignature_eq _ ef h

structure StreamReady (orig s : MachineState) (nonce : Nonce) (ctr : ℕ) (p : Pos) (f : Signed)
    (a b c d : OpenLayer) : Prop where
  stack : s.getReg .x2 = adjusted sp
  saved : LowerLeaf.Saved orig s sp
  pc : s.pc = 0x6814
  src : s.getReg .x15 = accumBase
  base : s.getReg .x10 = packingFields
  source : Source s nonce ctr p f a b c d
  salts : FieldAt s 51 (rawSalt a b c d)
  siblings : ∀ i < 4, FieldAt s (52+i) ((fourLayers a b c d i).sibling.toNat / CT i)
  top : FieldAt s 56 (topStrip (d.path.getLastD 0)).1
  paths : ∀ i < 32, FieldAt s (142+i) (((allPaths (fourLayers a b c d)).getD i 0).toNat / 2^120)
  raw : ∀ j < 58, s.getMem (accumAt j) = wireWord
    (BitVec.ofNat 3667 (streamOf p (allPaths (fourLayers a b c d)))) j
  rest : ∀ j, 58 ≤ j → j < 345 → s.getMem (accumAt j) = 0
  frame : ∀ q : Word, 16769368 ≤ q.toNat → s.getMem q = orig.getMem q

def StreamGoal :=
  ∀ {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {p : Pos} {f : Signed} {a b c d : OpenLayer},
    orig.pc = 0x62e4 → orig.getReg .x2 = sp → Source orig nonce ctr p f a b c d →
    ∃ s k cycles, Steps signImage orig k cycles s ∧ k ≤ 50000000 ∧ cycles ≤ 50000000 ∧
      StreamReady orig s nonce ctr p f a b c d

theorem pack_goal (h : StreamGoal) {seed : Seed} {t : Top} {m : Answer} :
    Attempt.PackGoal wireSerializer seed t m := by
  intro s u v r i left ta pa dm f ctr a b c d entry opened pc ret len size
  obtain ⟨startPC,startSP,stored,link,source⟩ := prepare_source entry opened pc ret len size
  obtain ⟨call,_,back,mem⟩ := Attempt.call_pack pc
  obtain ⟨w,n,k,steps,hn,hk,ready⟩ := h startPC startSP source
  obtain ⟨z,nn,kk,finish,hnn,hkk,target,stack,_,data,hold⟩ :=
    ready.source.finish_stream startSP ready.stack ready.saved ready.pc ready.src ready.base
      ready.raw ready.rest ready.salts ready.siblings ready.top ready.paths
  have safe (q : Word) (hq : 16769368 ≤ q.toNat) : z.getMem q = v.getMem q :=
    (hold q hq).trans ((ready.frame q hq).trans (congrFun mem q))
  have post : Attempt.PackReturn v z (wireSerializer.write (trialNonce r i) ctr dm.1 f a b c d) :=
    ⟨by rw [target,back];rfl,stack,data,fun q lo _ => safe q lo,safe _ (by decide)⟩
  obtain ⟨exit,done⟩ := Attempt.return_saved entry stored link post
  exact Within.prefix_steps (((call.trans steps).trans finish).trans exit)
    (Within.ret (P:=AttemptResult (Init.region seed t) t m r i left ta pa dm)
      (.inr (wireSerializer.write (trialNonce r i) ctr dm.1 f a b c d)) done)
    (e:=54833465) (by omega) (by omega)

theorem sign_body (h : StreamGoal) {sk : SecretKey} {msg : Message} :
    Body .sign (sk,msg) :=
  Attempt.body_of_pack wireSerializer (fun _ => pack_goal h)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem join_zero (x : Word) : Digits.join 0#64 x = x := by
  change 0#64 ||| x = x
  exact BitVec.zero_or

theorem divide_pair (lo hi d : Word) (hp : 0 < d.toNat) (hs : d.toNat ≤ 2^32) :
    (Digits.part (Digits.part 0#64 hi d).2 lo d).1.toNat + (Digits.part 0#64 hi d).1.toNat * 2^64 =
    (lo.toNat + hi.toNat * 2^64) / d.toNat := by
  obtain ⟨hh,eh⟩ := Digits.part_spec 0#64 hi d hp hs hp
  obtain ⟨hl,el⟩ := Digits.part_spec (Digits.part 0#64 hi d).2 lo d hp hs hh
  rw [show (0#64).toNat = 0 from rfl,Nat.zero_mul,Nat.add_zero] at eh
  rw [← eh,Nat.add_mul,← Nat.add_assoc,← el,Nat.add_assoc,
    Nat.mul_assoc d.toNat _ (2^64),← Nat.mul_add,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hl,Nat.zero_add]
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3800000
def clearPathCode : List (BitVec 32) := [
  0x00000593#32, 0x00000613#32, 0x00000693#32, 0xfff00713#32, 0x02075713#32,
  0x001cd537#32, 0xd0050513#32, 0x7ff50793#32, 0x5407b8a3#32, 0x5607b0a3#32,
  0x5407bca3#32, 0x5607b4a3#32, 0x5607b8a3#32, 0x5607bca3#32, 0x5807b0a3#32,
  0x5807b4a3#32, 0x5807b8a3#32, 0x5807bca3#32, 0x5a07b0a3#32, 0x5a07b4a3#32,
  0x5a07b8a3#32, 0x5a07bca3#32, 0x5c07b0a3#32, 0x5c07b4a3#32, 0x5c07bca3#32,
  0x5c07b8a3#32, 0x5e07b8a3#32, 0x5e07b4a3#32, 0x5e07b0a3#32, 0x6007b4a3#32,
  0x6007b0a3#32, 0x5e07bca3#32, 0x6207b0a3#32, 0x6007bca3#32, 0x6007b8a3#32,
  0x6207bca3#32, 0x6207b8a3#32, 0x6207b4a3#32, 0x6407b8a3#32, 0x6407b4a3#32,
  0x6407b0a3#32, 0x6407bca3#32, 0x6607b0a3#32, 0x6607b4a3#32, 0x6807b0a3#32,
  0x6607bca3#32, 0x6607b8a3#32, 0x6807bca3#32, 0x6807b8a3#32, 0x6807b4a3#32,
  0x6a07b8a3#32, 0x6a07b4a3#32, 0x6a07b0a3#32, 0x6c07b4a3#32, 0x6c07b0a3#32,
  0x6a07bca3#32, 0x6e07b0a3#32, 0x6c07bca3#32, 0x6c07b8a3#32, 0x6e07bca3#32,
  0x6e07b8a3#32, 0x6e07b4a3#32, 0x7007b8a3#32, 0x7007b4a3#32, 0x7007b0a3#32,
  0x7207b4a3#32, 0x7207b0a3#32, 0x7007bca3#32, 0x7407b0a3#32, 0x7207bca3#32,
  0x7207b8a3#32, 0x7407bca3#32, 0x7407b8a3#32, 0x7407b4a3#32, 0x7607b8a3#32,
  0x7607b4a3#32, 0x7607b0a3#32, 0x7807b4a3#32, 0x7807b0a3#32, 0x7607bca3#32,
  0x7a07b0a3#32, 0x7807bca3#32, 0x7807b8a3#32, 0x7a07bca3#32, 0x7a07b8a3#32,
  0x7a07b4a3#32, 0x7c07b8a3#32, 0x7c07b4a3#32, 0x7c07b0a3#32, 0x7e07b4a3#32,
  0x7e07b0a3#32, 0x7c07bca3#32, 0x7f178813#32, 0x00083823#32, 0x00083423#32,
  0x7e07b8a3#32, 0x000017b7#32, 0x0087881b#32, 0x01050833#32, 0x00083823#32,
  0x00083423#32, 0x00083023#32, 0x0207881b#32, 0x01050833#32, 0x00083823#32,
  0x00083423#32, 0x00083023#32, 0x0387879b#32, 0x00f507b3#32, 0x0007b823#32,
  0x0007b423#32, 0x00c20837#32, 0x9c080893#32, 0x0188b283#32, 0x0007b023#32,
  0x0108b783#32, 0x00a00313#32, 0x026282b3#32, 0x0088b883#32, 0x00f287b3#32,
  0x026787b3#32, 0x9c083803#32, 0x011787b3#32, 0x00b00893#32, 0x031787b3#32,
  0x010787b3#32]

shrincs_block clearPathRun := symRun {noAlias := true} clearPathCode 0x633c#64 126

theorem clearPath_at : CodeAt signImage 0x633c#64 clearPathCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def writeNonceCode : List (BitVec 32) := [
  0x4cf53423#32, 0x4c053823#32, 0x4c053c23#32, 0x00fff837#32, 0x1d680813#32,
  0x00c1f8b7#32, 0x78088893#32, 0x00300f13#32, 0x000267b7#32, 0x99078f9b#32,
  0x00100493#32, 0x00c427b7#32, 0x0b078793#32, 0x04000913#32, 0x08000993#32,
  0x0180006f#32]

shrincs_block writeNonceRun := symRun {noAlias := true} writeNonceCode 0x6534#64 16

theorem writeNonce_at : CodeAt signImage 0x6534#64 writeNonceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def sibLoadCode : List (BitVec 32) := [
  0x00469293#32, 0x00059337#32, 0xfb030313#32, 0x005302b3#32, 0x0082b303#32,
  0x00369393#32, 0x00fffe37#32, 0x118e0e13#32, 0x007e0e33#32, 0x000e3e03#32,
  0x0002b283#32]

shrincs_block sibLoadRun := symRun {noAlias := true} sibLoadCode 0x6588#64 11

theorem sibLoad_at : CodeAt signImage 0x6588#64 sibLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def sibSplitCode : List (BitVec 32) := [
  0x02035a13#32, 0x03ca7ab3#32, 0x020a9a93#32, 0x00e37333#32, 0x006ae333#32,
  0x03ca5a33#32, 0x020a1a13#32, 0x03c35ab3#32, 0x015a6a33#32, 0x03c37333#32,
  0x02031313#32, 0x0202da93#32, 0x01536333#32, 0x03c37ab3#32, 0x020a9a93#32,
  0x00e2f2b3#32, 0x005ae2b3#32, 0x03c35333#32, 0x02031313#32, 0x03c2d2b3#32,
  0x00536333#32]

shrincs_block sibSplitRun := symRun {noAlias := true} sibSplitCode 0x65b4#64 21

theorem sibSplit_at : CodeAt signImage 0x65b4#64 sibSplitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def sibPutCode : List (BitVec 32) := [
  0x03468293#32, 0x00329e13#32, 0x00529293#32, 0x41c282b3#32, 0x00550e33#32,
  0x00fff2b7#32, 0x19828293#32, 0x007282b3#32, 0x00c1feb7#32, 0x0f8e8e93#32,
  0x007e83b3#32, 0x0003bb03#32, 0x0002b283#32, 0x006e3023#32, 0x014e3423#32,
  0xfffb4313#32, 0x00628333#32, 0x000e3823#32, 0xf20302e3#32]

shrincs_block sibPutRun := symRun {noAlias := true} sibPutCode 0x6608#64 19

theorem sibPut_at : CodeAt signImage 0x6608#64 sibPutCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

def wipeAddr (x : Addr × E) := x.1.off
def wipeOK (x : Addr × E) :=
  match x with
  | (⟨none,q⟩,.c z) => z == 0 && decide (1890896 ≤ q.toNat ∧ q.toNat < 1891664)
  | _ => false

theorem wipe_all : clearPathRun.res.st.mem.all wipeOK = true := by decide +kernel
theorem wipe_full : ((List.range 96).all fun i =>
    (clearPathRun.res.st.mem.map wipeAddr).contains (BitVec.ofNat 64 (1890896+8*i))) = true := by
  decide +kernel

theorem wipe_values {xs : SymMem} (h : xs.all wipeOK = true) (s : MachineState) (q : Word) :
    memEval s xs q = (if q ∈ xs.map wipeAddr then 0 else s.getMem q) ∧
    (q ∈ xs.map wipeAddr → 1890896 ≤ q.toNat ∧ q.toNat < 1891664) := by
  induction xs with
  | nil => simp [memEval]
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨v,i⟩ := ih h.2
    obtain ⟨⟨base,k⟩,e⟩ := x
    have ok := h.1
    cases base <;> cases e <;> try contradiction
    simp only [wipeOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨rfl,b⟩ := ok
    simp only [List.map_cons,List.mem_cons,wipeAddr,memEval,Addr.eval,E.eval,v]
    by_cases eq : q = k
    · subst q; simp [b]
    · rw [if_neg eq]
      refine ⟨?_,fun b => i (b.resolve_left eq)⟩
      split_ifs <;> first | rfl | tauto

def wipe (s : MachineState) := clearPathRun.res.toState s

def saltWord (s : MachineState) :=
  (((s.getMem 12712408 * 10#64 + s.getMem 12712400) * 10#64 + s.getMem 12712392) * 11#64 +
    s.getMem 12712384)

theorem wipe_run (pc : s.pc = 0x633c) :
    Steps signImage s 126 135 (wipe s) ∧ (wipe s).pc = 0x6534 ∧
    (wipe s).getReg .x15 = saltWord s ∧ (wipe s).getReg .x10 = packingFields ∧
    (wipe s).getReg .x11 = 0 ∧ (wipe s).getReg .x12 = 0 ∧
    (wipe s).getReg .x13 = 0 ∧ (wipe s).getReg .x14 = 0xffffffff ∧
    (wipe s).getReg .x2 = s.getReg .x2 := by
  have ob : clearPathRun.res.obligs s := by
    simp only [Result.obligs,clearPathRun.res,Oblig.all]
  exact ⟨symRun_sound clearPathRun clearPath_at s pc ob,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

theorem wipe_blank (s : MachineState) {i : ℕ} (hi : i < 96) :
    (wipe s).getMem (BitVec.ofNat 64 (1890896+8*i)) = 0 := by
  have h := List.all_eq_true.mp wipe_full i (List.mem_range.mpr hi)
  exact (wipe_values wipe_all s _).1.trans (if_pos (List.contains_iff_mem.mp h))

theorem wipe_fields (s : MachineState) {i : ℕ} (hi : i < 32) :
    FieldAt (wipe s) (142+i) 0 := by
  have w0 := wipe_blank s (show 3*i < 96 by omega)
  have w1 := wipe_blank s (show 3*i+1 < 96 by omega)
  have w2 := wipe_blank s (show 3*i+2 < 96 by omega)
  have base : fieldAddr packingFields (142+i) = BitVec.ofNat 64 (1890896+8*(3*i)) := by
    rw [fieldAddr_eq];congr 1;omega
  have plus (j : ℕ) : fieldAddr packingFields (142+i) + BitVec.ofNat 64 (8*j) =
      BitVec.ofNat 64 (1890896+8*(3*i+j)) := by
    rw [base,← BitVec.ofNat_add];congr 1;omega
  unfold FieldAt fieldValue
  dsimp only
  rw [show fieldAddr packingFields (142+i)+8#64 = _ from plus 1,
    show fieldAddr packingFields (142+i)+16#64 = _ from plus 2,base,w0,w1,w2]
  rfl

theorem wipe_away (s : MachineState) {q : Word}
    (h : q.toNat < 1890896 ∨ 1891664 ≤ q.toNat) : (wipe s).getMem q = s.getMem q :=
  (wipe_values wipe_all s q).1.trans (if_neg (fun e => by
    have := (wipe_values wipe_all s q).2 e;omega))

theorem salt_word (ha : (s.getMem 12712384).toNat = a.salt)
    (hb : (s.getMem 12712392).toNat = b.salt) (hc : (s.getMem 12712400).toNat = c.salt)
    (hd : (s.getMem 12712408).toNat = d.salt) : (saltWord s).toNat = rawSalt a b c d := by
  rw [rawSalt,← ha,← hb,← hc,← hd,← BitVec.toNat_ofNat (w:=64)]
  simp only [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,saltWord]
  ac_rfl

def nonceWritten (s : MachineState) := writeNonceRun.res.toState (wipe s)

theorem nonce_start (pc : s.pc = 0x633c) :
    Steps signImage s 142 151 (nonceWritten s) ∧ PathLayerEntry (nonceWritten s) 0 0 0 ∧
    (nonceWritten s).getReg .x2 = s.getReg .x2 ∧
    (∀ q : Word, (nonceWritten s).getMem q =
      if q = 1888728 then 0 else if q = 1888720 then 0 else if q = 1888712 then saltWord s
      else (wipe s).getMem q) := by
  obtain ⟨h,e,a,b,c,d,f,g,k⟩ := wipe_run pc
  have ob : writeNonceRun.res.obligs (wipe s) := by
    simp only [Result.obligs,writeNonceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,b]
    decide
  refine ⟨h.trans (symRun_sound writeNonceRun writeNonce_at _ e ob),
    ⟨rfl,b,c,d,f,g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,k,?_⟩
  intro q
  simp only [nonceWritten,Result.toState,SymState.toState_getMem,writeNonceRun.res,
    memEval,Addr.eval,E.eval,b,a]
  rfl
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

def sibDigit (l : ℕ) := fieldAddr packingFields (52+l)

theorem sib_load_steps (h : PathLayerEntry s l slot bits) (hl : l < 4) (high : HighData s)
    (sib : Init.nodeAt s (LowerSave.siblingSlot l) n) :
    ∃ u, Steps signImage s 11 11 u ∧ u.mem = s.mem ∧ u.getReg .x2 = s.getReg .x2 ∧
      u.pc = 0x65b4 ∧ PathPackRegs u l slot bits ∧ u.getReg .x28 = BitVec.ofNat 64 (CT l) ∧
      u.getReg .x7 = BitVec.ofNat 64 (8*l) ∧
      (u.getReg .x5).toNat + (u.getReg .x6).toNat * 2^64 = n.toNat := by
  have ob : sibLoadRun.res.obligs s := by
    simp only [Result.obligs,sibLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.regs.level]
    interval_cases l <;> decide
  refine ⟨_,symRun_sound sibLoadRun sibLoad_at _ h.pc ob,rfl,rfl,rfl,h.regs.keep ?_,?_,?_,?_⟩
  · intro r hr; cases r <;> first | exact (hr (by decide)).elim | rfl
  · have ct := Offer.ct_table (s:=s) high hl
    simp only [Result.toState,SymState.toState_getReg,sibLoadRun.res,RegFile.get,E.eval,BinOp.eval,h.regs.level]
    interval_cases l <;> exact ct
  · change s.getReg .x13 <<< 3 = _
    rw [h.regs.level];interval_cases l <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,sibLoadRun.res,RegFile.get,E.eval,BinOp.eval,h.regs.level]
    interval_cases l <;> exact sib

theorem sib_split_steps (pc : s.pc = 0x65b4) (hl : l < 4) (r : PathPackRegs s l slot bits)
    (ct : s.getReg .x28 = BitVec.ofNat 64 (CT l)) (scale : s.getReg .x7 = BitVec.ofNat 64 (8*l))
    (lo : (s.getReg .x5).toNat + (s.getReg .x6).toNat * 2^64 = n.toNat) :
    ∃ u, Steps signImage s 21 42 u ∧ u.mem = s.mem ∧ u.getReg .x2 = s.getReg .x2 ∧
      u.pc = 0x6608 ∧ PathPackRegs u l slot bits ∧ u.getReg .x7 = BitVec.ofNat 64 (8*l) ∧
      (u.getReg .x6).toNat + (u.getReg .x20).toNat * 2^64 = n.toNat / CT l := by
  refine ⟨_,symRun_sound sibSplitRun sibSplit_at s pc (by trivial),rfl,rfl,rfl,r.keep ?_,scale,?_⟩
  · intro q hq;cases q <;> first | exact (hq (by decide)).elim | rfl
  have denom : (s.getReg .x28).toNat = CT l := by rw [ct];interval_cases l <;> rfl
  have pair := divide_pair (s.getReg .x5) (s.getReg .x6) (s.getReg .x28)
    (by rw [denom];interval_cases l <;> decide) (by rw [denom];interval_cases l <;> decide)
  rw [lo,denom] at pair
  simp only [Digits.part,join_zero] at pair
  simp only [Result.toState,SymState.toState_getReg,sibSplitRun.res,RegFile.get,E.eval,BinOp.eval,r.mask32]
  exact pair
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

def sibOut (s : MachineState) := sibPutRun.res.toState s

theorem sib_written (hl : l < 4) (h : PathPackRegs s l slot bits) (q : Word) :
    (sibOut s).getMem q =
      if q = fieldAddr packingFields (52+l) + 16#64 then 0 else
      if q = fieldAddr packingFields (52+l) + 8#64 then s.getReg .x20 else
      if q = fieldAddr packingFields (52+l) then s.getReg .x6 else s.getMem q := by
  simp only [sibOut,Result.toState,SymState.toState_getMem,sibPutRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.level,h.fields]
  interval_cases l <;> rfl

theorem sib_store (hl : l < 4) (h : PathPackRegs s l slot bits)
    (value : (s.getReg .x6).toNat + (s.getReg .x20).toNat * 2^64 = n.toNat / CT l) :
    FieldAt (sibOut s) (52+l) (n.toNat / CT l) ∧
    ∀ q : Word, (q.toNat < 1888736+24*l ∨ 1888760+24*l ≤ q.toNat) →
      (sibOut s).getMem q = s.getMem q := by
  constructor
  · unfold FieldAt fieldValue
    dsimp only
    rw [sib_written hl h,sib_written hl h,sib_written hl h,← value]
    have n16 : fieldAddr packingFields (52+l) ≠ fieldAddr packingFields (52+l) + 16#64 :=
      by interval_cases l <;> decide
    have n8 : fieldAddr packingFields (52+l) ≠ fieldAddr packingFields (52+l) + 8#64 :=
      by interval_cases l <;> decide
    have n24 : fieldAddr packingFields (52+l) + 8#64 ≠ fieldAddr packingFields (52+l) + 16#64 :=
      by interval_cases l <;> decide
    rw [if_neg n16,if_neg n8,if_pos rfl,if_neg n24,if_pos rfl,if_pos rfl]
    rw [show (0:Word).toNat = 0 from rfl,Nat.mul_zero,Nat.add_zero,Nat.mul_comm (2^64)]
  · intro q hq
    rw [sib_written hl h,if_neg _,if_neg _,if_neg _]
    all_goals intro e;subst q;interval_cases l <;> exact absurd hq (by decide)
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

theorem sib_put_steps (pc : s.pc = 0x6608) (hl : l < 4) (r : PathPackRegs s l slot bits)
    (k : s.getReg .x7 = BitVec.ofNat 64 (8*l)) (high : HighData s)
    (depth : (s.getMem (Digits.shallowBase l)).toNat = HT.shallow p l) :
    Steps signImage s 19 19 (sibOut s) ∧ (sibOut s).pc = 0x6654 ∧
      (sibOut s).getReg .x2 = s.getReg .x2 ∧ PathPackRegs (sibOut s) l slot bits ∧
      (sibOut s).getReg .x5 = BitVec.ofNat 64 (ht l) ∧
      (sibOut s).getReg .x22 = BitVec.ofNat 64 (HT.shallow p l) := by
  have ob : sibPutRun.res.obligs s := by
    simp only [Result.obligs,sibPutRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      r.level,r.fields,k]
    interval_cases l <;> decide
  have t : s.getMem (s.getReg .x7+16773528#64) = BitVec.ofNat 64 (ht l) := by
    have eq := AVL.TreeInit.TablesOK.height (s:=s) high hl
    rw [k];interval_cases l <;> exact eq
  have d : s.getMem (s.getReg .x7+12710136#64) = BitVec.ofNat 64 (HT.shallow p l) := by
    rw [k,← depth,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    interval_cases l <;> rfl
  refine ⟨symRun_sound sibPutRun sibPut_at _ pc ob,?_,rfl,r.keep ?_,t,d⟩
  · simp only [sibOut,Result.toState,SymState.toState_pc,sibPutRun.res,E.eval,CmpOp.eval,
      BinOp.eval,t,d]
    unfold HT.shallow
    interval_cases l <;> split <;> rfl
  · intro q hq;cases q <;> first | exact (hq (by decide)).elim | rfl
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

theorem pack_sibling (h : PathLayerEntry s l slot bits) (hl : l < 4) (high : HighData s)
    (sib : Init.nodeAt s (LowerSave.siblingSlot l) n)
    (depth : (s.getMem (Digits.shallowBase l)).toNat = HT.shallow p l) :
    ∃ u, Steps signImage s 51 72 u ∧ u.pc = 0x6654 ∧
      u.getReg .x2 = s.getReg .x2 ∧ PathPackRegs u l slot bits ∧
      u.getReg .x5 = BitVec.ofNat 64 (ht l) ∧ u.getReg .x22 = BitVec.ofNat 64 (HT.shallow p l) ∧
      FieldAt u (52+l) (n.toNat / CT l) ∧
      ∀ q : Word, (q.toNat < 1888736+24*l ∨ 1888760+24*l ≤ q.toNat) → u.getMem q = s.getMem q := by
  obtain ⟨u,a,ma,ra,pa,regs,ct,x7,lo⟩ := sib_load_steps h hl high sib
  obtain ⟨v,b,mb,rb,pb,next,k,value⟩ := sib_split_steps pa hl regs ct x7 lo
  have mem : v.mem = s.mem := mb.trans ma
  have tab : HighData v := fun q hq => (congrFun mem q).trans (high q hq)
  obtain ⟨c,pc,rc,r,t,d⟩ := sib_put_steps pb hl next k tab (p:=p)
    (by unfold MachineState.getMem;rw [mem];exact depth)
  obtain ⟨result,fr⟩ := sib_store hl next value
  exact ⟨_,(a.trans b).trans c,pc,rc.trans (rb.trans ra),r,t,d,result,
    fun q hq => (fr q hq).trans (congrFun mem q)⟩
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}

def packSafe (s u : MachineState) :=
  ∀ q : Word, (q.toNat < 1888712 ∨ 1888856 ≤ q.toNat) →
    (q.toNat < 1890896 ∨ 1891664 ≤ q.toNat) →
    (q.toNat < 12853424 ∨ 12856224 ≤ q.toNat) → u.getMem q = s.getMem q

theorem packSafe.source (fr : packSafe s u) (src : Source s nonce ctr p f a b c d) :
    Source u nonce ctr p f a b c d :=
  src.keep fun q hq => by unfold Watched at hq;exact fr q (by omega) (by omega) (by omega)

theorem packSafe.links (fr : packSafe s u) (h : LowerLeaf.Saved orig s sp) :
    LowerLeaf.Saved orig u sp := by
  intro r hr
  have bd : BuildFrame.saveOffset r ≤ 104 := by cases r <;> decide
  have pos := LowerLeaf.slot_nat Attempt.room.toRoom (d:=BuildFrame.saveOffset r) (by omega)
  have eq : sp.toNat = 16769088 := rfl
  rw [fr _ (by omega) (by omega) (by omega)]
  exact h r hr

structure StreamData (orig s : MachineState) (nonce : Nonce) (ctr : ℕ) (p : Pos) (f : Signed)
    (a b c d : OpenLayer) : Prop where
  stack : s.getReg .x2 = adjusted sp
  saved : LowerLeaf.Saved orig s sp
  source : Source s nonce ctr p f a b c d
  salts : FieldAt s 51 (rawSalt a b c d)
  frame : ∀ q : Word, 16769368 ≤ q.toNat → s.getMem q = orig.getMem q

theorem StreamData.move (h : StreamData orig s nonce ctr p f a b c d)
    (st : u.getReg .x2 = s.getReg .x2) (fr : packSafe s u)
    (salt : ∀ q : Word, 1888712 ≤ q.toNat → q.toNat < 1888736 → u.getMem q = s.getMem q) :
    StreamData orig u nonce ctr p f a b c d :=
  ⟨st.trans h.stack,fr.links h.saved,fr.source h.source,h.salts.move (by decide) salt,
    fun q hq => (fr q (by omega) (by omega) (by omega)).trans (h.frame q hq)⟩

theorem nonce_away (pc : s.pc = 0x633c) {q : Word}
    (h : q.toNat < 1888712 ∨ 1888736 ≤ q.toNat) :
    (nonceWritten s).getMem q = (wipe s).getMem q := by
  rw [(nonce_start pc).2.2.2,if_neg _,if_neg _,if_neg _]
  all_goals intro e;subst q;exact absurd h (by decide)

theorem nonce_value (pc : s.pc = 0x633c) (src : Source s nonce ctr p f a b c d) :
    FieldAt (nonceWritten s) 51 (rawSalt a b c d) := by
  have eq := (nonce_start pc).2.2.2
  have key : (saltWord s).toNat = rawSalt a b c d :=
    salt_word (src.salts 0 (by decide)) (src.salts 1 (by decide))
      (src.salts 2 (by decide)) (src.salts 3 (by decide))
  change ((nonceWritten s).getMem 1888712).toNat +
    2^64*((nonceWritten s).getMem 1888720).toNat +
    2^128*((nonceWritten s).getMem 1888728).toNat = _
  rw [eq,eq,eq,← key]
  simp

theorem path_start (pc : orig.pc = 0x62e4) (old : orig.getReg .x2 = sp)
    (src : Source orig nonce ctr p f a b c d) :
    ∃ s, Steps signImage orig 1211 1220 s ∧ StreamData orig s nonce ctr p f a b c d ∧
      PathLayerEntry s 0 0 0 ∧ (∀ i < 32, FieldAt s (142+i) 0) ∧
      ∀ j < 350, s.getMem (accumAt j) = 0 := by
  obtain ⟨v,h,ent,blank,_⟩ := pack_entry Attempt.room.toRoom (by decide) pc old
  have pos : v.pc = 0x633c := blank.pc
  have sv := src.after_entry ent
  obtain ⟨k,start,stk,_⟩ := nonce_start pos
  have hold (q : Word) (ho : q.toNat < 1888712 ∨ 1888736 ≤ q.toNat)
      (hi : q.toNat < 1890896 ∨ 1891664 ≤ q.toNat) :
      (nonceWritten v).getMem q = v.getMem q := (nonce_away pos ho).trans (wipe_away _ hi)
  have fr : packSafe v (nonceWritten v) := fun q a b _ => hold q (by omega) b
  refine ⟨_,h.trans k,⟨stk.trans ent.stack,fr.links ent.saved,fr.source sv,nonce_value pos sv,?_⟩,
    start,?_,?_⟩
  · intro q hq
    have eq : sp.toNat = 16769088 := rfl
    exact (hold q (by omega) (by omega)).trans (ent.outside _ (by omega) (by omega))
  · intro i hi
    exact (wipe_fields v hi).move (by omega) fun q lo _ => nonce_away pos (by omega)
  · intro j hj
    have a := accumNat (show j ≤ 350 by omega)
    exact (hold _ (by omega) (by omega)).trans (blank.blank _ hj)
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def pathInitCode : List (BitVec 32) := [
  0x00000a13#32, 0x405b0ab3#32, 0x002a8a93#32, 0x41628b33#32, 0x01680b33#32,
  0x00088b93#32, 0x0880006f#32]

shrincs_block pathInitRun := symRun {noAlias := true} pathInitCode 0x6654#64 7

theorem pathInit_at : CodeAt signImage 0x6654#64 pathInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pathNextCode : List (BitVec 32) := [
  0x001a0a13#32, 0x001a8a93#32, 0x010b8b93#32, 0xfffb0b13#32, 0xe89a82e3#32]

shrincs_block pathNextRun := symRun {noAlias := true} pathNextCode 0x66e0#64 5

theorem pathNext_at : CodeAt signImage 0x66e0#64 pathNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pathLoadCode : List (BitVec 32) := [
  0x008bbd03#32, 0x000bbc83#32, 0x01e69463#32]

shrincs_block pathLoadRun := symRun {noAlias := true} pathLoadCode 0x66f4#64 3

theorem pathLoad_at : CodeAt signImage 0x66f4#64 pathLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pathTopCode : List (BitVec 32) := [
  0xf60a88e3#32]

shrincs_block pathTopRun := symRun {noAlias := true} pathTopCode 0x6700#64 1

theorem pathTop_at : CodeAt signImage 0x6700#64 pathTopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def layerNextCode : List (BitVec 32) := [
  0x00168693#32, 0x09088893#32, 0x00880813#32, 0x00400293#32, 0x28568863#32]

shrincs_block layerNextRun := symRun {noAlias := true} layerNextCode 0x6574#64 5

theorem layerNext_at : CodeAt signImage 0x6574#64 layerNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem path_init {s : MachineState} {l slot bits shallow : ℕ}
    (cfg : PathPackRegs s l slot bits) (pc : s.pc=0x6654) (hl : l < 4)
    (sh : shallow ≤ 1) (height : s.getReg .x5 = BitVec.ofNat 64 (ht l))
    (depth : s.getReg .x22 = BitVec.ofNat 64 shallow) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc=0x66f4 ∧ PathCursor u l (ht l-shallow-1) 0 slot bits ∧
      RegsPreserved pathWorkRegs s u ∧ u.mem=s.mem := by
  let u := pathInitRun.res.toState s
  have rr : RegsPreserved pathWorkRegs s u := SymState.regsPreserved rfl _ _
  have bound : 2 ≤ ht l ∧ ht l ≤ 10 := by interval_cases l <;> decide
  have hd : shallow < ht l := by omega
  have cnt : ht l-shallow-1+1 = ht l-shallow := by omega
  have xx : BitVec.ofNat 64 (ht l) - BitVec.ofNat 64 shallow =
      BitVec.ofNat 64 (ht l-shallow) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) hd.le
  have rem : u.getReg .x21 = pathCounter (ht l-shallow-1) 0 := by
    change (s.getReg .x22 - s.getReg .x5) + 2#64 = _
    rw [height,depth,pathCounter,← neg_sub,xx,← cnt,BitVec.ofNat_add]
    change -(BitVec.ofNat 64 (ht l-shallow-1)+1#64) + 2#64 =
      1#64 - BitVec.ofNat 64 (ht l-shallow-1)
    have h : 2#64 = 1#64+1#64 := rfl
    rw [h]
    abel
  have addr : u.getReg .x22 = maskWord l (ht l-shallow-1+1-0) := by
    change s.getReg .x16 + (s.getReg .x5 - s.getReg .x22) = _
    rw [cfg.skipTable,height,depth,xx,maskRow,maskWord,← BitVec.ofNat_add]
    congr 1; omega
  exact ⟨u,symRun_sound pathInitRun pathInit_at s pc trivial,rfl,⟨cfg.keep rr,rfl,rem,addr,cfg.nodes⟩,rr,rfl⟩

theorem path_next {s : MachineState} {l count j slot bits : ℕ}
    (pc : s.pc=0x66e0) (h : PathCursor s l count j slot bits)
    (hc : count ≤ 9) (hj : j < count) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc=(if j+1=count then 0x6574 else 0x66f4) ∧
      PathCursor u l count (j+1) slot bits ∧ RegsPreserved pathWorkRegs s u ∧ u.mem=s.mem := by
  let u := pathNextRun.res.toState s
  have rr : RegsPreserved pathWorkRegs s u := SymState.regsPreserved rfl _ _
  have q : s.getReg .x21 + 1#64 = pathCounter count (j+1) := by
    simp only [h.remain,pathCounter]
    rw [show BitVec.ofNat 64 (j+1+1) = BitVec.ofNat 64 (j+1)+1#64 by rw [BitVec.ofNat_add]]
    abel
  have eq : s.getReg .x21 + 1#64 = s.getReg .x9 ↔ j+1=count := by
    rw [q,h.common.one,pathCounter,BitVec.ofNat_add,show BitVec.ofNat 64 1=1#64 from rfl,
      sub_eq_iff_eq_add,add_comm (1 : Word) (BitVec.ofNat 64 count)]
    change BitVec.ofNat 64 (j+1) + (1 : Word) = BitVec.ofNat 64 count + (1 : Word) ↔ _
    rw [add_left_inj,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show j+1<2^64 by omega),Nat.mod_eq_of_lt (show count<2^64 by omega)]
  have upc : u.pc=(if j+1=count then 0x6574 else 0x66f4) := by
    simp only [u,Result.toState,SymState.toState_pc,pathNextRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,eq]
    split <;> rfl
  have idx : u.getReg .x20=BitVec.ofNat 64 (j+1) := by
    change s.getReg .x20+1#64=_
    rw [h.index,BitVec.ofNat_add]
  have mask : u.getReg .x22=maskWord l (count+1-(j+1)) := by
    change s.getReg .x22 + 18446744073709551615#64 = _
    rw [h.mask,maskWord,show 18446744073709551615#64 = -BitVec.ofNat 64 1 from rfl,← sub_eq_add_neg,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega),maskWord]
    congr 1; omega
  have ptr : u.getReg .x23=pathWord l (j+1) := by
    change s.getReg .x23+16#64=_
    rw [h.read,pathWord,pathWord,show 16#64=BitVec.ofNat 64 16 from rfl,← BitVec.ofNat_add]
    congr 1
  exact ⟨u,symRun_sound pathNextRun pathNext_at s pc trivial,upc,⟨h.common.keep rr,idx,q,mask,ptr⟩,rr,rfl⟩

theorem layer_next {s : MachineState} {l slot bits : ℕ} (pc : s.pc=0x6574)
    (cfg : PathPackRegs s l slot bits) (hl : l < 4) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc=(if l=3 then 0x6814 else 0x6588) ∧
      PathPackRegs u (l+1) slot bits ∧ RegsPreserved [.x5,.x13,.x16,.x17] s u ∧ u.mem=s.mem := by
  let u := layerNextRun.res.toState s
  have eq : s.getReg .x13 + 1#64 = 4#64 ↔ l=3 := by
    rw [cfg.level,show 1#64=BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add,BitVec.toNat_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show l+1<2^64 by omega)]
    change l+1=4 ↔ _
    omega
  have upc : u.pc=(if l=3 then 0x6814 else 0x6588) := by
    simp only [u,Result.toState,SymState.toState_pc,layerNextRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,eq]
    split <;> rfl
  have a : u.getReg .x13 = BitVec.ofNat 64 (l+1) := by
    change s.getReg .x13+1#64=_
    rw [cfg.level,BitVec.ofNat_add]
  have b : u.getReg .x16 = maskRow (l+1) := by
    change s.getReg .x16+8#64=_
    rw [cfg.skipTable,maskRow,maskRow,show 8#64=BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
    congr 1
  have c : u.getReg .x17 = pathRow (l+1) := by
    change s.getReg .x17+144#64=_
    rw [cfg.nodes,pathRow,pathRow,show 144#64=BitVec.ofNat 64 144 from rfl,← BitVec.ofNat_add]
    congr 1
  exact ⟨u,symRun_sound layerNextRun layerNext_at s pc trivial,upc,
    ⟨cfg.fields,cfg.bitOff,cfg.slotOff,a,cfg.mask32,cfg.accum,b,c,cfg.wordWidth,cfg.pairWidth,
      cfg.top,cfg.divisor,cfg.one⟩,SymState.regsPreserved rfl _ _,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def maskTestCode : List (BitVec 32) := [
  0x000a0663#32]

shrincs_block maskTestRun := symRun {noAlias := true} maskTestCode 0x6704#64 1

theorem maskTest_at : CodeAt signImage 0x6704#64 maskTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def maskJumpCode : List (BitVec 32) := [
  0x0080006f#32]

shrincs_block maskJumpRun := symRun {noAlias := true} maskJumpCode 0x670c#64 1

theorem maskJump_at : CodeAt signImage 0x670c#64 maskJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def maskZeroCode : List (BitVec 32) := [
  0x00000c13#32]

shrincs_block maskZeroRun := symRun {noAlias := true} maskZeroCode 0x6710#64 1

theorem maskZero_at : CodeAt signImage 0x6710#64 maskZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem maskLoad_at : CodeAt signImage 0x6708#64 [0x000b4c03#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pathLow (s : MachineState) (l j : ℕ) : Word := s.getMem (pathWord l j)
def pathHigh (s : MachineState) (l j : ℕ) : Word := s.getMem (pathWord l j+8#64)

def pathSkip (s : MachineState) (l count j : ℕ) : ℕ :=
  if j=0 then 0 else (s.getByte (maskWord l (count+1-j))).toNat

theorem path_word_valid {l j k : ℕ} (hl : l<4) (hj : j<9) (hk : k≤1) :
    accessValid (pathWord l j+BitVec.ofNat 64 (8*k)) 8 = true := by
  have h : (pathWord l j+BitVec.ofNat 64 (8*k)).toNat = 12711808+144*l+16*j+8*k := by
    simp only [pathWord,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 12711808+144*l+16*j<2^64 by omega),
      Nat.mod_eq_of_lt (show 8*k<2^64 by omega),Nat.mod_eq_of_lt (show 12711808+144*l+16*j+8*k<2^64 by omega)]
  apply accessValid_of_nat <;> rw [h]
  · unfold MEMORY_BYTES; omega
  · omega

theorem masks_valid {l count j : ℕ} (hl : l<4) (hc : count≤9) :
    accessValid (maskWord l (count+1-j)) 1=true := by
  apply accessValid_of_nat
  · rw [maskWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold MEMORY_BYTES
    omega
  · omega

theorem counter_zero {cnt j : ℕ} (hc : cnt≤9) (hj : j<cnt) :
    pathCounter cnt j = 0#64 ↔ j+1=cnt := by
  rw [pathCounter]
  change BitVec.ofNat 64 (j+1)-BitVec.ofNat 64 cnt = (0:Word) ↔ _
  rw [sub_eq_zero,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j+1<2^64 by omega),Nat.mod_eq_of_lt (show cnt<2^64 by omega)]

theorem path_read {s : MachineState} {l count j slot bits : ℕ}
    (pc : s.pc=0x66f4) (h : PathCursor s l count j slot bits)
    (hl : l<4) (hc : count≤9) (hj : j<count) :
    ∃ u n, Steps signImage s n n u ∧ n≤4 ∧ u.pc=(if l=3 ∧ j+1=count then 0x6670 else 0x6704) ∧
      PathCursor u l count j slot bits ∧ u.getReg .x25=pathLow s l j ∧
      u.getReg .x26=pathHigh s l j ∧ RegsPreserved [.x25,.x26] s u ∧ u.mem=s.mem := by
  let v := pathLoadRun.res.toState s
  have a := path_word_valid hl (show j<9 by omega) (show 0≤1 by decide)
  have b := path_word_valid hl (show j<9 by omega) (show 1≤1 by decide)
  have ob : pathLoadRun.res.obligs s := by
    simp only [Result.obligs,pathLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.read,show 0#64=(0:Word) from rfl,add_zero]
    exact ⟨by simpa only [Nat.mul_zero,show BitVec.ofNat 64 0=(0:Word) from rfl,add_zero] using a,b⟩
  have r : Steps signImage s 3 3 v := symRun_sound pathLoadRun pathLoad_at s pc ob
  have eq : s.getReg .x13 = s.getReg .x30 ↔ l=3 := by
    rw [h.common.level,h.common.top,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show l<2^64 by omega)]
    rfl
  have vp : v.pc=(if l=3 then 0x6700 else 0x6704) := by
    simp only [v,Result.toState,SymState.toState_pc,pathLoadRun.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,eq,ite_not]
    split <;> rfl
  have vr : RegsPreserved [.x25,.x26] s v := SymState.regsPreserved rfl _ _
  have vh : PathCursor v l count j slot bits := h.keep (vr.mono (by decide))
  have vlo : v.getReg .x25=pathLow s l j := by change s.getMem (s.getReg .x23) = _; rw [h.read]; rfl
  have vhi : v.getReg .x26=pathHigh s l j := by change s.getMem (s.getReg .x23+8#64) = _; rw [h.read]; rfl
  by_cases top : l=3
  · let u := pathTopRun.res.toState v
    have hu : Steps signImage v 1 1 u := symRun_sound pathTopRun pathTop_at v (vp.trans (if_pos top)) trivial
    have ur : RegsPreserved [.x25,.x26] v u := SymState.regsPreserved rfl _ _
    have g : v.getReg .x21 = 0#64 ↔ j+1=count := by rw [vh.remain,counter_zero hc hj]
    have upc : u.pc=(if l=3 ∧ j+1=count then 0x6670 else 0x6704) := by
      simp only [u,Result.toState,SymState.toState_pc,pathTopRun.res,E.eval,CmpOp.eval,beq_iff_eq,g,top,true_and]
      split <;> rfl
    exact ⟨u,4,r.trans hu,le_rfl,upc,vh.keep (ur.mono (by decide)),vlo,vhi,
      vr.trans ur (fun _ z => z) (fun _ z => z),rfl⟩
  · exact ⟨v,3,r,by decide,by rw [vp,if_neg top,if_neg (fun e => top e.1)],vh,vlo,vhi,vr,rfl⟩

theorem path_mask {s : MachineState} {l count j slot bits : ℕ}
    (pc : s.pc=0x6704) (h : PathCursor s l count j slot bits)
    (hl : l<4) (hc : count≤9) (hj : j<count) :
    ∃ u n, Steps signImage s n n u ∧ n≤3 ∧ u.pc=0x6714 ∧ PathCursor u l count j slot bits ∧
      u.getReg .x24=BitVec.ofNat 64 (pathSkip s l count j) ∧ RegsPreserved [.x24] s u ∧ u.mem=s.mem := by
  let v := maskTestRun.res.toState s
  have eq : s.getReg .x20=0#64 ↔ j=0 := by
    rw [h.index,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j<2^64 by omega)]; rfl
  have vp : v.pc=(if j=0 then 0x6710 else 0x6708) := by
    simp only [v,Result.toState,SymState.toState_pc,maskTestRun.res,E.eval,CmpOp.eval,beq_iff_eq,eq]
    split <;> rfl
  have rv : Steps signImage s 1 1 v := symRun_sound maskTestRun maskTest_at s pc trivial
  by_cases zero : j=0
  · let u := maskZeroRun.res.toState v
    have ru : Steps signImage v 1 1 u := symRun_sound maskZeroRun maskZero_at v (vp.trans (if_pos zero)) trivial
    have rvKeep : RegsPreserved [] s v := SymState.regsPreserved rfl _ _
    have ruKeep : RegsPreserved [.x24] v u := SymState.regsPreserved rfl _ _
    have regs : RegsPreserved [.x24] s u := rvKeep.trans ruKeep (by decide) (fun _ h => h)
    exact ⟨u,2,rv.trans ru,by decide,rfl,h.keep (regs.mono (by decide)),by rw [pathSkip,if_pos zero]; rfl,regs,rfl⟩
  · let w := (v.setReg .x24 ((v.getByte (v.getReg .x22 + signExtend12 0#12)).zeroExtend 64)).setPC (v.pc+4#64)
    have fetch : fetch signImage v = some (.base (.LBU .x24 .x22 0#12)) :=
      (CodeAt.fetch maskLoad_at v (vp.trans (if_neg zero))).trans rfl
    have hw : Steps signImage v 1 1 w := Steps.of_lbu fetch (by
      change accessValid (s.getReg .x22 + 0) 1 = true
      rw [add_zero,h.mask]
      exact masks_valid hl hc)
    have wp : w.pc=0x670c := by change v.pc+4#64=_; rw [vp,if_neg zero]; rfl
    let u := maskJumpRun.res.toState w
    have hu : Steps signImage w 1 1 u := symRun_sound maskJumpRun maskJump_at w wp trivial
    have regs : RegsPreserved [.x24] s u := by
      intro r hr
      have hn : Reg.x24≠r := fun e => hr (List.mem_singleton.mpr e.symm)
      have ju : RegsPreserved [] w u := SymState.regsPreserved rfl _ _
      have jv : RegsPreserved [] s v := SymState.regsPreserved rfl _ _
      exact (ju r (by simp)).trans ((MachineState.getReg_setReg_ne _ _ _ _ hn).trans (jv r (by simp)))
    have skip : u.getReg .x24=BitVec.ofNat 64 (pathSkip s l count j) := by
      change (s.getByte (s.getReg .x22+0)).zeroExtend 64 = _
      rw [add_zero,h.mask,pathSkip,if_neg zero]
      exact (BitVec.ofNat_toNat 64 _).symm
    exact ⟨u,3,(rv.trans hw).trans hu,le_rfl,rfl,h.keep (regs.mono (by decide)),skip,regs,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def stripTopHiCode : List (BitVec 32) := [
  0x013cd293#32, 0x02dd1313#32, 0x0062e2b3#32, 0x013d5313#32, 0x033d5393#32,
  0x03f3fe33#32, 0x020e1e13#32, 0x00e37333#32, 0x006e6333#32, 0x03f3d3b3#32,
  0x02039393#32, 0x03f35e33#32, 0x01c3e3b3#32, 0x03f37333#32]

shrincs_block stripTopHiRun := symRun {noAlias := true} stripTopHiCode 0x6670#64 14

theorem stripTopHi_at : CodeAt signImage 0x6670#64 stripTopHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def stripTopLoCode : List (BitVec 32) := [
  0x02031313#32, 0x0202de13#32, 0x01c36333#32, 0x03f37e33#32, 0x020e1e13#32,
  0x00e2f2b3#32, 0x005e62b3#32, 0x03f35333#32, 0x02031313#32, 0x03f2d2b3#32,
  0x005362b3#32]

shrincs_block stripTopLoRun := symRun {noAlias := true} stripTopLoCode 0x66a8#64 11

theorem stripTopLo_at : CodeAt signImage 0x66a8#64 stripTopLoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def stripTopStoreCode : List (BitVec 32) := [
  0x54553023#32, 0x54753423#32, 0x54053823#32]

shrincs_block stripTopStoreRun := symRun {noAlias := true} stripTopStoreCode 0x66d4#64 3

theorem stripTopStore_at : CodeAt signImage 0x66d4#64 stripTopStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


def topShiftLow (lo hi : Word) : Word := lo >>> (19:ℕ) ||| hi <<< (45:ℕ)

def topShiftHigh (hi : Word) : Word := hi >>> (19:ℕ)

def topQuotHigh (hi : Word) : Word :=
  (Digits.part 0#64 (topShiftHigh hi) (BitVec.ofNat 64 Tapered.HMSG_T)).1

def topQuotLow (lo hi : Word) : Word :=
  let d := BitVec.ofNat 64 Tapered.HMSG_T
  (Digits.part (Digits.part 0#64 (topShiftHigh hi) d).2 (topShiftLow lo hi) d).1

theorem top_shift_comm (hi : Word) :
    topShiftHigh hi >>> (32:ℕ) = hi >>> (51:ℕ) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [topShiftHigh,BitVec.getLsbD_ushiftRight]
  rw [← Nat.add_assoc]

theorem top_shift_num (lo hi : Word) :
    (topShiftLow lo hi).toNat + (topShiftHigh hi).toNat * 2^64 =
      (lo.toNat + hi.toNat * 2^64) / 2^19 := by
  let w := ((hi ++ lo) >>> (19:ℕ))
  have a : w.extractLsb' 0 64 = topShiftLow lo hi := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [w,BitVec.getLsbD_extractLsb',Nat.zero_add,hi',decide_true,Bool.true_and,
      BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append,topShiftLow,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft]
    by_cases h : i < 45
    · rw [if_pos (by omega : 19+i < 64)]
      simp [show ¬ 45 ≤ i by omega]
    · rw [if_neg (by omega : ¬ 19+i < 64),BitVec.getLsbD_of_ge lo (19+i) (by omega)]
      simp [show 45 ≤ i by omega,show 19+i-64=i-45 by omega]
  have b : w.extractLsb' 64 64 = topShiftHigh hi := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [w,BitVec.getLsbD_extractLsb',hi',decide_true,Bool.true_and,
      BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append,topShiftHigh]
    rw [if_neg (by omega : ¬ 19+(64+i) < 64),show 19+(64+i)-64=19+i by omega]
  have join : (w.extractLsb' 64 64 ++ w.extractLsb' 0 64) = w :=
    BitVec.extractLsb'_append_extractLsb'
  have joinNat := congrArg (fun x : BitVec 128 => x.toNat) join
  rw [a,b,appendNat,topShiftHigh] at joinNat
  rw [topShiftHigh,Nat.mul_comm]
  rw [joinNat]
  simp only [w,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,appendNat,Nat.mul_comm (2^64)]

theorem topQuot_num (lo hi : Word) :
    (topQuotLow lo hi).toNat + (topQuotHigh hi).toNat * 2^64 =
      (lo.toNat + hi.toNat * 2^64) / 2^19 / Tapered.HMSG_T := by
  unfold topQuotLow topQuotHigh
  rw [divide_pair _ _ _ (by decide) (by decide),top_shift_num]
  rfl

theorem strip_top_hi {s : MachineState} {lo hi : Word}
    (pc : s.pc=0x6670) (rlo : s.getReg .x25=lo) (rhi : s.getReg .x26=hi)
    (mask : s.getReg .x14=0xffffffff) (div : s.getReg .x31=Tapered.HMSG_T) :
    ∃ u, Steps signImage s 14 26 u ∧ u.pc=0x66a8 ∧
      u.getReg .x5=topShiftLow lo hi ∧ u.getReg .x7=topQuotHigh hi ∧
      u.getReg .x6=(Digits.part 0#64 (topShiftHigh hi) (BitVec.ofNat 64 Tapered.HMSG_T)).2 ∧
      RegsPreserved [.x5,.x6,.x7,.x28] s u ∧ u.mem=s.mem := by
  let u := stripTopHiRun.res.toState s
  have hs : hi >>> (51:ℕ) = (topShiftHigh hi) >>> (32:ℕ) := (top_shift_comm hi).symm
  have q : u.getReg .x7=topQuotHigh hi := by
    simp only [u,Result.toState,SymState.toState_getReg,stripTopHiRun.res,RegFile.get,E.eval,BinOp.eval,
      show (19#64).toNat%64=19 from rfl,show (51#64).toNat%64=51 from rfl,
      show (32#64).toNat%64=32 from rfl,rhi,div,mask,hs,topQuotHigh,Digits.part,Digits.join]
    rw [top_shift_comm]
    simp only [BitVec.zero_shiftLeft,BitVec.zero_or,topShiftHigh,show (↑Tapered.HMSG_T : Word) =
      BitVec.ofNat 64 Tapered.HMSG_T from rfl]
  have r : u.getReg .x6=(Digits.part 0#64 (topShiftHigh hi) (BitVec.ofNat 64 Tapered.HMSG_T)).2 := by
    simp only [u,Result.toState,SymState.toState_getReg,stripTopHiRun.res,RegFile.get,E.eval,BinOp.eval,
      show (19#64).toNat%64=19 from rfl,show (51#64).toNat%64=51 from rfl,
      show (32#64).toNat%64=32 from rfl,rhi,div,mask,hs,Digits.part,Digits.join]
    rw [top_shift_comm]
    simp only [BitVec.zero_shiftLeft,BitVec.zero_or,topShiftHigh,show (↑Tapered.HMSG_T : Word) =
      BitVec.ofNat 64 Tapered.HMSG_T from rfl]
  exact ⟨u,symRun_sound stripTopHiRun stripTopHi_at s pc trivial,rfl,congrArg₂ topShiftLow rlo rhi,q,r,
    SymState.regsPreserved rfl _ _,rfl⟩

theorem strip_top_lo {s : MachineState} {lo hi : Word}
    (pc : s.pc=0x66a8) (rlo : s.getReg .x5=topShiftLow lo hi)
    (rem : s.getReg .x6=(Digits.part 0#64 (topShiftHigh hi) (BitVec.ofNat 64 Tapered.HMSG_T)).2)
    (mask : s.getReg .x14=0xffffffff) (div : s.getReg .x31=Tapered.HMSG_T) :
    ∃ u, Steps signImage s 11 20 u ∧ u.pc=0x66d4 ∧ u.getReg .x5=topQuotLow lo hi ∧
      RegsPreserved [.x5,.x6,.x28] s u ∧ u.mem=s.mem := by
  let u := stripTopLoRun.res.toState s
  have q : u.getReg .x5=topQuotLow lo hi := by
    simp only [u,Result.toState,SymState.toState_getReg,stripTopLoRun.res,RegFile.get,E.eval,BinOp.eval,
      show (32#64).toNat%64=32 from rfl,rlo,div,mask,rem,topQuotLow,Digits.part,Digits.join]
    rfl
  exact ⟨u,symRun_sound stripTopLoRun stripTopLo_at s pc trivial,rfl,q,SymState.regsPreserved rfl _ _,rfl⟩

theorem strip_top {s : MachineState} {l count j slot bits : ℕ} {lo hi : Word}
    (pc : s.pc=0x6670) (cfg : PathCursor s l count j slot bits)
    (rlo : s.getReg .x25=lo) (rhi : s.getReg .x26=hi) :
    ∃ u, Steps signImage s 28 49 u ∧ u.pc=0x66e0 ∧ PathCursor u l count j slot bits ∧
      (∀ q, u.getMem q =
        if q=fieldAddr packingFields 56+16#64 then 0
        else if q=fieldAddr packingFields 56+8#64 then topQuotHigh hi
        else if q=fieldAddr packingFields 56 then topQuotLow lo hi else s.getMem q) ∧
      RegsPreserved pathWorkRegs s u := by
  obtain ⟨t,ht,tpc,tlo,tq,tr,treg,tmem⟩ := strip_top_hi pc rlo rhi cfg.common.mask32 cfg.common.divisor
  obtain ⟨v,hv,vpc,q,vreg,vmem⟩ := strip_top_lo tpc tlo tr
    ((treg .x14 (by decide)).trans cfg.common.mask32) ((treg .x31 (by decide)).trans cfg.common.divisor)
  have reg : RegsPreserved [.x5,.x6,.x7,.x28] s v := treg.trans vreg (fun _ h=>h) (by decide)
  have vv : v.getReg .x7=topQuotHigh hi := (vreg .x7 (by decide)).trans tq
  have ptr : v.getReg .x10=packingFields := (reg .x10 (by decide)).trans cfg.common.fields
  let u := stripTopStoreRun.res.toState v
  have ur : RegsPreserved [] v u := SymState.regsPreserved rfl _ _
  have ob : stripTopStoreRun.res.obligs v := by
    simp only [Result.obligs,stripTopStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    decide
  have mem (a : Word) : u.getMem a =
        if a=fieldAddr packingFields 56+16#64 then 0
        else if a=fieldAddr packingFields 56+8#64 then topQuotHigh hi
        else if a=fieldAddr packingFields 56 then topQuotLow lo hi else s.getMem a := by
    have h0 : fieldAddr packingFields 56 = packingFields + 1344#64 := rfl
    have h1 : fieldAddr packingFields 56 + 8#64 = packingFields + 1352#64 := by
      rw [h0,add_assoc]; rfl
    have h2 : fieldAddr packingFields 56 + 16#64 = packingFields + 1360#64 := by
      rw [h0,add_assoc]; rfl
    simp only [u,Result.toState,SymState.toState_getMem,stripTopStoreRun.res,memEval,Addr.eval,E.eval,ptr,q,vv,
      h0]
    simp only [MachineState.getMem,vmem,tmem]
    rfl
  have ru : RegsPreserved [.x5,.x6,.x7,.x28] s u := reg.trans ur (fun _ h=>h) (by decide)
  have rr : RegsPreserved pathWorkRegs s u := ru.mono (by decide)
  have cur : PathCursor u l count j slot bits :=
    ⟨cfg.common.keep rr,(ru .x20 (by decide)).trans cfg.index,
      (ru .x21 (by decide)).trans cfg.remain,(ru .x22 (by decide)).trans cfg.mask,
      (ru .x23 (by decide)).trans cfg.read⟩
  exact ⟨u,(ht.trans hv).trans (symRun_sound stripTopStoreRun stripTopStore_at v vpc ob),rfl,cur,mem,rr⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def savePathHighCode : List (BitVec 32) := [
  0x08e60293#32, 0x00329313#32, 0x00529293#32, 0x406282b3#32, 0x005502b3#32,
  0x038d5313#32, 0x0062b023#32, 0x0002b423#32, 0x0002b823#32, 0x008d1d13#32,
  0x008d5393#32, 0xfc0c0313#32, 0x0183d2b3#32, 0x00034663#32]

shrincs_block savePathHighRun := symRun {noAlias := true} savePathHighCode 0x6714#64 14

theorem savePathHigh_at : CodeAt signImage 0x6714#64 savePathHighCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pathLowBitsCode : List (BitVec 32) := [
  0x018cde33#32, 0xfffc4c93#32, 0x00139393#32, 0x019393b3#32, 0x007e60b3#32]

shrincs_block pathLowBitsRun := symRun {noAlias := true} pathLowBitsCode 0x6754#64 5

theorem pathLowBits_at : CodeAt signImage 0x6754#64 pathLowBitsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pathFirstStoreCode : List (BitVec 32) := [
  0x43f35313#32, 0x0035d393#32, 0xff83fc93#32, 0x01978cb3#32, 0x000cb383#32,
  0x00537d33#32, 0x03f5fd93#32, 0x00b092b3#32, 0x0053e2b3#32, 0x005cb023#32,
  0x020d8263#32]

shrincs_block pathFirstStoreRun := symRun {noAlias := true} pathFirstStoreCode 0x6768#64 11

theorem pathFirstStore_at : CodeAt signImage 0x6768#64 pathFirstStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def mid56 (hi : Word) : Word := (hi <<< (8:ℕ)) >>> (8:ℕ)

def payloadLo (lo hi : Word) (skip : ℕ) : Word :=
  (lo >>> skip) ||| ((mid56 hi <<< (1:ℕ)) <<< (63-skip))

def payloadHi (hi : Word) (skip : ℕ) : Word := mid56 hi >>> skip

theorem word_nat_small {n : ℕ} (h : n < 2^64) :
    (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem word_minus64_nat {n : ℕ} (hn : n < 64) :
    (BitVec.ofNat 64 n + 18446744073709551552#64).toNat = 2^64-64+n := by
  rw [BitVec.toNat_add,word_nat_small (by omega)]
  change (n+18446744073709551552)%2^64=_
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem word_minus64_neg {n : ℕ} (hn : n < 64) :
    (BitVec.ofNat 64 n + 18446744073709551552#64).slt 0#64 = true := by

  rw [BitVec.slt_iff_toInt_lt,BitVec.toInt_eq_toNat_cond,word_minus64_nat hn,
    if_neg (by omega : ¬ 2 * (2^64 - 64 + n) < 2^64)]
  rw [show (0#64).toInt = 0 from rfl]
  omega

theorem mask_complement_shift {n : ℕ} (hn : n < 64) :
    ((BitVec.ofNat 64 n) ^^^ 0xffffffffffffffff#64).toNat%64 = 63-n := by
  rw [show (0xffffffffffffffff#64 : Word) = ~~~(0#64) from rfl,← BitVec.not_xor_right,BitVec.xor_zero,
    BitVec.toNat_not,word_nat_small (by omega)]
  omega

structure PathHighSaved (s u : MachineState) (l count j slot bits skip : ℕ) (lo hi : Word) : Prop where
  pc : u.pc=0x6754
  ctrl : PathCursor u l count j slot bits
  rlo : u.getReg .x25=lo
  rshift : u.getReg .x24=BitVec.ofNat 64 skip
  rtemp : u.getReg .x7=mid56 hi
  rhi : u.getReg .x5=payloadHi hi skip
  rsign : u.getReg .x6=BitVec.ofNat 64 skip + 18446744073709551552#64
  mem : ∀ q, u.getMem q =
    if q=fieldAddr packingFields (142+slot)+16#64 then 0
    else if q=fieldAddr packingFields (142+slot)+8#64 then 0
    else if q=fieldAddr packingFields (142+slot) then hi >>> (56:ℕ)
    else s.getMem q

theorem save_path_high {s : MachineState} {l count j slot bits skip : ℕ} {lo hi : Word}
    (pc : s.pc=0x6714) (h : PathCursor s l count j slot bits) (hs : slot < 32) (ht : skip < 64)
    (off : s.getReg .x24=BitVec.ofNat 64 skip) (lw : s.getReg .x25=lo) (uw : s.getReg .x26=hi) :
    ∃ u, Steps signImage s 14 14 u ∧ PathHighSaved s u l count j slot bits skip lo hi ∧
      RegsPreserved [.x5,.x6,.x7,.x26] s u := by
  let u := savePathHighRun.res.toState s
  have rr : RegsPreserved [.x5,.x6,.x7,.x26] s u := SymState.regsPreserved rfl _ _
  have ix : s.getReg .x12+142#64=BitVec.ofNat 64 (142+slot) := by
    rw [h.common.slotOff,show 142#64=BitVec.ofNat 64 142 from rfl,← BitVec.ofNat_add,Nat.add_comm]
  have addr : s.getReg .x10 + (((s.getReg .x12+142#64) <<< (5:ℕ)) -
      ((s.getReg .x12+142#64) <<< (3:ℕ))) = fieldAddr packingFields (142+slot) := by
    rw [h.common.fields,ix]; exact fieldAddr_alu _ _
  have a := field_valid₀ (show 142+slot ≤ 173 by omega)
  have b := field_valid (show 142+slot ≤ 173 by omega) (show 1 ≤ 2 by decide)
  have c := field_valid (show 142+slot ≤ 173 by omega) (show 2 ≤ 2 by decide)
  have ob : savePathHighRun.res.obligs s := by
    simp only [Result.obligs,savePathHighRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (5#64).toNat%64=5 from rfl,show (3#64).toNat%64=3 from rfl,
      show 0#64=(0:Word) from rfl,add_zero,addr,a,b,c,and_self]
  have g : (s.getReg .x24+18446744073709551552#64).slt 0#64 = true := by
    rw [off]; exact word_minus64_neg ht
  have up : u.pc=0x6754 := by
    simp only [u,Result.toState,SymState.toState_pc,savePathHighRun.res,E.eval,BinOp.eval,CmpOp.eval,g]
    rfl
  have m (q : Word) : u.getMem q =
      if q=fieldAddr packingFields (142+slot)+16#64 then 0
      else if q=fieldAddr packingFields (142+slot)+8#64 then 0
      else if q=fieldAddr packingFields (142+slot) then hi >>> (56:ℕ)
      else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,savePathHighRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      show (5#64).toNat%64=5 from rfl,show (3#64).toNat%64=3 from rfl,
      show (56#64).toNat%64=56 from rfl,show 0#64=(0:Word) from rfl,add_zero,addr,uw]
  have i : u.getReg .x5=payloadHi hi skip := by
    change ((s.getReg .x26 <<< (8:ℕ)) >>> (8:ℕ)) >>> ((s.getReg .x24).toNat%64) = _
    rw [uw,off,word_nat_small (by omega),Nat.mod_eq_of_lt ht]
    rfl
  exact ⟨u,symRun_sound savePathHighRun savePathHigh_at s pc ob,
    ⟨up,⟨h.common.keep (rr.mono (by decide)),h.index,h.remain,h.mask,h.read⟩,lw,off,congrArg mid56 uw,i,
      congrArg (fun w => w+18446744073709551552#64) off,m⟩,rr⟩

theorem path_low_bits {s : MachineState} {lo hi : Word} {skip : ℕ}
    (pc : s.pc=0x6754) (hs : skip < 64)
    (rw₀ : s.getReg .x25=lo) (rw₁ : s.getReg .x7=mid56 hi)
    (off : s.getReg .x24=BitVec.ofNat 64 skip) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc=0x6768 ∧ u.getReg .x1=payloadLo lo hi skip ∧
      RegsPreserved [.x1,.x7,.x25,.x28] s u ∧ u.mem=s.mem := by
  let u := pathLowBitsRun.res.toState s
  have word : u.getReg .x1=payloadLo lo hi skip := by
    change (s.getReg .x25 >>> ((s.getReg .x24).toNat%64)) |||
      ((s.getReg .x7 <<< (1:ℕ)) <<< (((s.getReg .x24) ^^^ 0xffffffffffffffff#64).toNat%64)) = _
    rw [rw₀,rw₁,off,mask_complement_shift hs,word_nat_small (by omega),Nat.mod_eq_of_lt hs]
    rfl
  exact ⟨u,symRun_sound pathLowBitsRun pathLowBits_at s pc trivial,rfl,word,
    SymState.regsPreserved rfl _ _,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def writeAlignedCode : List (BitVec 32) := [
  0x008cb283#32, 0x01a2e2b3#32, 0x005cb423#32, 0x0440006f#32]

shrincs_block writeAlignedRun := symRun {noAlias := true} writeAlignedCode 0x67b4#64 4

theorem writeAligned_at : CodeAt signImage 0x67b4#64 writeAlignedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def writeSplitEnterCode : List (BitVec 32) := [
  0x41b90333#32, 0x41b002bb#32, 0x0050d0b3#32, 0x41b00e33#32, 0x001d1393#32,
  0x000e4e63#32]

shrincs_block writeSplitEnterRun := symRun {noAlias := true} writeSplitEnterCode 0x6794#64 6

theorem writeSplitEnter_at : CodeAt signImage 0x6794#64 writeSplitEnterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def writeSplitMiddleCode : List (BitVec 32) := [
  0xfff34e13#32, 0x01c39e33#32, 0x01c0ee33#32, 0x008cbe83#32, 0x01ceee33#32,
  0x01ccb423#32, 0x00034663#32]

shrincs_block writeSplitMiddleRun := symRun {noAlias := true} writeSplitMiddleCode 0x67c4#64 7

theorem writeSplitMiddle_at : CodeAt signImage 0x67c4#64 writeSplitMiddleCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def writeSplitTailShiftCode : List (BitVec 32) := [
  0x005d52b3#32, 0x0140006f#32]

shrincs_block writeSplitTailShiftRun := symRun {noAlias := true} writeSplitTailShiftCode 0x67e0#64 2

theorem writeSplitTailShift_at : CodeAt signImage 0x67e0#64 writeSplitTailShiftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def writeSplitLastCode : List (BitVec 32) := [
  0x010cb303#32, 0x005362b3#32, 0x005cb823#32]

shrincs_block writeSplitLastRun := symRun {noAlias := true} writeSplitLastCode 0x67f8#64 3

theorem writeSplitLast_at : CodeAt signImage 0x67f8#64 writeSplitLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pathAdvanceSlotCode : List (BitVec 32) := [
  0x00160613#32, 0x418585b3#32, 0x07858593#32, 0xed1ff06f#32]

shrincs_block pathAdvanceSlotRun := symRun {noAlias := true} pathAdvanceSlotCode 0x6804#64 4

theorem pathAdvanceSlot_at : CodeAt signImage 0x6804#64 pathAdvanceSlotCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem aligned_stream_ptr (bits : ℕ) (hb : bits < 2^64) :
    alignToDword (BitVec.ofNat 64 bits >>> (3:ℕ)) = BitVec.ofNat 64 (8*(bits/64)) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat,BitVec.toNat_ushiftRight,word_nat_small hb,Nat.shiftRight_eq_div_pow,
    word_nat_small (by omega)]
  omega

theorem stream_sign_mask {skip : ℕ} (hs : skip < 64) :
    (BitVec.ofNat 64 skip + 18446744073709551552#64).sshiftRight 63 = 0xffffffffffffffff#64 := by
  have m : (BitVec.ofNat 64 skip + 18446744073709551552#64).msb = true := by
    rw [BitVec.msb_eq_decide,decide_eq_true_eq,word_minus64_nat hs]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight_of_msb_true m,word_minus64_nat hs,Nat.shiftRight_eq_div_pow]
  change 2^64 - 1 - (2^64 - 1 - (2^64 - 64 + skip))/2^63 = 2^64-1
  omega

theorem wordMask63 (b : ℕ) : BitVec.ofNat 64 b &&& 63#64 = BitVec.ofNat 64 (b%64) := by
  rw [← BitVec.ofNat_and (y:=63),show (63:ℕ)=2^6-1 by decide,Nat.and_two_pow_sub_one_eq_mod]

structure WriteFirstResult (s u : MachineState) (bits : ℕ) (lo hi : Word) : Prop where
  pc : u.pc=(if bits%64=0 then 0x67b4 else 0x6794)
  ptr : u.getReg .x25=accumAt (bits/64)
  rem : u.getReg .x27=BitVec.ofNat 64 (bits%64)
  payloadLo : u.getReg .x1=lo
  payloadHi : u.getReg .x26=hi
  mem : ∀ q, u.getMem q =
    if q=accumAt (bits/64) then s.getMem q ||| (lo <<< (bits%64))
    else s.getMem q
  regs : RegsPreserved [.x5,.x6,.x7,.x25,.x26,.x27] s u

theorem write_stream_first {s : MachineState} {l slot bits skip : ℕ} {lo hi : Word}
    (pc : s.pc=0x6768) (cfg : PathPackRegs s l slot bits) (hs : skip < 64) (hb : bits < 3668)
    (rlo : s.getReg .x1=lo) (rhi : s.getReg .x5=hi)
    (sig : s.getReg .x6=BitVec.ofNat 64 skip + 18446744073709551552#64) :
    ∃ u, Steps signImage s 11 11 u ∧ WriteFirstResult s u bits lo hi := by
  let u := pathFirstStoreRun.res.toState s
  have ea : s.getReg .x15 + ((s.getReg .x11 >>> (3:ℕ)) &&& 0xfffffffffffffff8#64) =
      accumAt (bits/64) := by
    rw [cfg.accum,cfg.bitOff]
    change accumBase + alignToDword (BitVec.ofNat 64 bits >>> (3:ℕ)) = _
    rw [aligned_stream_ptr bits (by omega)]; rfl
  have er : s.getReg .x11 &&& 63#64 = BitVec.ofNat 64 (bits%64) := by rw [cfg.bitOff,wordMask63]
  have shift : (s.getReg .x11).toNat%64 = bits%64 := by rw [cfg.bitOff,word_nat_small (by omega)]
  have valid : accessValid (accumAt (bits/64)) 8 = true := Routing.cell_valid accumRoom (by omega)
  have ob : pathFirstStoreRun.res.obligs s := by
    simp only [Result.obligs,pathFirstStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (3#64).toNat%64=3 from rfl,show 0#64=(0:Word) from rfl,add_zero,ea,valid]
  have guard : s.getReg .x11 &&& 63#64 = 0#64 ↔ bits%64=0 := by
    rw [er,BitVec.toNat_eq,word_nat_small (by omega)]
    rfl
  have upc : u.pc=(if bits%64=0 then 0x67b4 else 0x6794) := by
    simp only [u,Result.toState,SymState.toState_pc,pathFirstStoreRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,guard]
    split <;> rfl
  have hi' : u.getReg .x26=hi := by
    change (s.getReg .x6).sshiftRight 63 &&& s.getReg .x5=_
    rw [sig,stream_sign_mask hs,rhi,show 0xffffffffffffffff#64 = ~~~0#64 from rfl]
    exact BitVec.allOnes_and
  have m (q : Word) : u.getMem q =
      if q=accumAt (bits/64) then s.getMem q ||| (lo <<< (bits%64)) else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,pathFirstStoreRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      show (3#64).toNat%64=3 from rfl,show 0#64=(0:Word) from rfl,add_zero,ea,shift,rlo]
    split <;> rename_i h <;> simp [h]
  exact ⟨u,symRun_sound pathFirstStoreRun pathFirstStore_at s pc ob,
    ⟨upc,ea,er,rlo,hi',m,SymState.regsPreserved rfl _ _⟩⟩

def negSmall32 (b : ℕ) : Word := (-(BitVec.ofNat 32 b)).signExtend 64

theorem negSmall32_shift {b : ℕ} (lo : 0 < b) (hi : b < 64) :
    (negSmall32 b).toNat % 64 = 64-b := by
  let x := -(BitVec.ofNat 32 b)
  have xnat : x.toNat = 2^32-b := by
    unfold x
    rw [BitVec.toNat_neg_of_pos (by
      change 0 < (BitVec.ofNat 32 b).toNat
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; exact lo),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have msb : x.msb = true := by rw [BitVec.msb_eq_decide,decide_eq_true_eq,xnat]; omega
  change (x.signExtend 64).toNat%64=_
  rw [BitVec.toNat_signExtend,BitVec.toNat_setWidth,msb,if_pos rfl,xnat,Nat.mod_eq_of_lt (show 2^32-b < 2^64 by omega)]
  omega

theorem word_neg_slt {b : ℕ} (lo : 0 < b) (hi : b < 64) :
    (-BitVec.ofNat 64 b).slt 0#64 = true := by
  have e : -BitVec.ofNat 64 b = BitVec.ofNat 64 (64-b) + 18446744073709551552#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [word_minus64_nat (by omega),BitVec.toNat_neg_of_pos (by
      change 0 < (BitVec.ofNat 64 b).toNat
      rw [word_nat_small (by omega)]; exact lo),word_nat_small (by omega)]
    omega
  rw [e]; exact word_minus64_neg (by omega)

theorem word_unsigned_nonneg {b : ℕ} (hi : b < 2^63) :
    (BitVec.ofNat 64 b).slt 0#64 = false := by
  rw [Bool.eq_false_iff]
  intro h
  change (BitVec.ofNat 64 b).slt 0#64 at h
  rw [BitVec.slt_iff_toInt_lt,BitVec.toInt_eq_toNat_cond,word_nat_small (by omega),
    if_pos (by omega : 2*b<2^64),show (0#64).toInt=0 from rfl] at h
  omega

structure SplitWrite (s : MachineState) (i b : ℕ) (lo hi : Word) : Prop where
  ptr : s.getReg .x25 = accumAt i
  x1 : s.getReg .x1 = lo >>> (64-b)
  x5 : s.getReg .x5 = negSmall32 b
  x6 : s.getReg .x6 = BitVec.ofNat 64 (64-b)
  x7 : s.getReg .x7 = hi <<< (1:ℕ)
  hi : s.getReg .x26 = hi

theorem split_write_enter {s : MachineState} {i b : ℕ} {lo hi : Word}
    (pc : s.pc=0x6794) (pos : 0 < b) (bound : b < 64)
    (ptr : s.getReg .x25=accumAt i) (rem : s.getReg .x27=BitVec.ofNat 64 b)
    (w : s.getReg .x18=64) (lw : s.getReg .x1=lo) (hw : s.getReg .x26=hi) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc=0x67c4 ∧ SplitWrite u i b lo hi ∧
      RegsPreserved [.x1,.x5,.x6,.x7,.x28] s u ∧ u.mem=s.mem := by
  let u := writeSplitEnterRun.res.toState s
  have x5 : u.getReg .x5=negSmall32 b := by
    change (wordResult .sub 0#32 ((s.getReg .x27).truncate 32)).signExtend 64=_
    rw [rem,BitVec.truncate_eq_setWidth,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    rfl
  have x6 : u.getReg .x6=BitVec.ofNat 64 (64-b) := by
    change s.getReg .x18-s.getReg .x27=_
    rw [w,rem]
    exact BitVec.ofNat_sub_ofNat_of_le 64 b (by omega) (by omega)
  have x1 : u.getReg .x1=lo >>> (64-b) := by
    change s.getReg .x1 >>> ((u.getReg .x5).toNat%64)=_
    rw [lw,x5,negSmall32_shift pos bound]
  have g : (0#64-s.getReg .x27).slt 0#64 = true := by rw [rem,BitVec.zero_sub,word_neg_slt pos bound]
  have upc : u.pc=0x67c4 := by
    simp only [u,Result.toState,SymState.toState_pc,writeSplitEnterRun.res,E.eval,BinOp.eval,CmpOp.eval,g]
    rfl
  exact ⟨u,symRun_sound writeSplitEnterRun writeSplitEnter_at s pc trivial,upc,
    ⟨ptr,x1,x5,x6,congrArg (fun w : Word => w<<<(1:ℕ)) hw,hw⟩,SymState.regsPreserved rfl _ _,rfl⟩

theorem write_aligned {s : MachineState} {i : ℕ} {hi : Word}
    (pc : s.pc=0x67b4) (ptr : s.getReg .x25=accumAt i) (hw : s.getReg .x26=hi)
    (bound : i+1<345) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc=0x6804 ∧ RegsPreserved [.x5] s u ∧
      (∀ q, u.getMem q = if q=accumAt (i+1) then s.getMem q ||| hi else s.getMem q) := by
  let u := writeAlignedRun.res.toState s
  have addr : s.getReg .x25+8#64=accumAt (i+1) := by
    rw [ptr,accumAt,Routing.cell_next]; rfl
  have valid : accessValid (accumAt (i+1)) 8=true := Routing.cell_valid accumRoom (by omega)
  have ob : writeAlignedRun.res.obligs s := by
    simp only [Result.obligs,writeAlignedRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,valid]
  refine ⟨u,symRun_sound writeAlignedRun writeAligned_at s pc ob,rfl,SymState.regsPreserved rfl _ _,?_⟩
  intro q
  simp only [u,Result.toState,SymState.toState_getMem,writeAlignedRun.res,memEval,Addr.eval,E.eval,BinOp.eval,addr,hw]
  split <;> rename_i h <;> simp [h]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem path_mid_write {s : MachineState} {i b : ℕ} {lo hi : Word}
    (pc : s.pc=0x67c4) (h : SplitWrite s i b lo hi) (pos : 0 < b) (small : b < 64)
    (bound : i+2 < 345) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc=0x67e0 ∧ SplitWrite u i b lo hi ∧
      RegsPreserved [.x28,.x29] s u ∧
      (∀ q, u.getMem q =
        if q=accumAt (i+1) then s.getMem q ||| ((hi <<< b) ||| (lo >>> (64-b))) else s.getMem q) := by
  let u := writeSplitMiddleRun.res.toState s
  have a : s.getReg .x25+8#64=accumAt (i+1) := by rw [h.ptr,accumAt,Routing.cell_next]; rfl
  have v : accessValid (accumAt (i+1)) 8=true := Routing.cell_valid accumRoom (by omega)
  have ob : writeSplitMiddleRun.res.obligs s := by
    simp only [Result.obligs,writeSplitMiddleRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,v]
  have test : (s.getReg .x6).slt 0#64=false := by rw [h.x6]; exact word_unsigned_nonneg (by omega)
  have up : u.pc=0x67e0 := by
    simp only [u,Result.toState,SymState.toState_pc,writeSplitMiddleRun.res,E.eval,CmpOp.eval,test]
    rfl
  have x : (((s.getReg .x6) ^^^ 0xffffffffffffffff#64).toNat%64) = b-1 := by
    rw [h.x6,mask_complement_shift (by omega)]
    omega
  have sh : (s.getReg .x7 <<< (((s.getReg .x6) ^^^ 0xffffffffffffffff#64).toNat%64)) = hi <<< b := by
    rw [x,h.x7,← BitVec.shiftLeft_add,show 1+(b-1)=b by omega]
  refine ⟨u,symRun_sound writeSplitMiddleRun writeSplitMiddle_at s pc ob,up,⟨h.ptr,h.x1,h.x5,h.x6,h.x7,h.hi⟩,
    SymState.regsPreserved rfl _ _,?_⟩
  intro q
  simp only [u,Result.toState,SymState.toState_getMem,writeSplitMiddleRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    a,sh,h.x1]
  split <;> rename_i same
  · subst q; rw [BitVec.or_comm (lo >>> (64-b)) (hi <<< b)]
  · rfl

theorem path_last_write {s : MachineState} {i b : ℕ} {lo hi : Word}
    (pc : s.pc=0x67e0) (h : SplitWrite s i b lo hi) (pos : 0 < b) (small : b < 64)
    (bound : i+2 < 345) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc=0x6804 ∧ RegsPreserved [.x5,.x6] s u ∧
      (∀ q, u.getMem q =
        if q=accumAt (i+2) then s.getMem q ||| (hi >>> (64-b)) else s.getMem q) := by
  let t := writeSplitTailShiftRun.res.toState s
  have ht : Steps signImage s 2 2 t := symRun_sound writeSplitTailShiftRun writeSplitTailShift_at s pc trivial
  have a : t.getReg .x25+16#64=accumAt (i+2) := by
    change s.getReg .x25+16#64=_
    rw [h.ptr,accumAt,accumAt,Routing.cell,Routing.cell,add_assoc,
      show 16#64=BitVec.ofNat 64 16 from rfl,← BitVec.ofNat_add]
    rfl
  have val : t.getReg .x5=hi >>> (64-b) := by
    change s.getReg .x26 >>> ((s.getReg .x5).toNat%64)=_
    rw [h.hi,h.x5,negSmall32_shift pos small]
  let u := writeSplitLastRun.res.toState t
  have v : accessValid (accumAt (i+2)) 8=true := Routing.cell_valid accumRoom (by omega)
  have ob : writeSplitLastRun.res.obligs t := by
    simp only [Result.obligs,writeSplitLastRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,v]
  have tr : RegsPreserved [.x5,.x6] s t := SymState.regsPreserved rfl _ _
  have ur : RegsPreserved [.x5,.x6] t u := SymState.regsPreserved rfl _ _
  refine ⟨u,ht.trans (symRun_sound writeSplitLastRun writeSplitLast_at t rfl ob),rfl,
    tr.trans ur (fun _ h => h) (fun _ h => h),?_⟩
  intro q
  simp only [u,Result.toState,SymState.toState_getMem,writeSplitLastRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    a,val]
  split <;> rename_i hq <;> simp [hq,t,MachineState.getMem] <;> rfl

theorem advance_path_slot {s : MachineState} {l count j slot bits skip : ℕ}
    (pc : s.pc=0x6804) (h : PathCursor s l count j slot bits)
    (off : s.getReg .x24=BitVec.ofNat 64 skip) (sml : skip<64) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc=0x66e0 ∧ PathCursor u l count j (slot+1) (bits+120-skip) ∧
      RegsPreserved [.x11,.x12] s u ∧ u.mem=s.mem := by
  let u := pathAdvanceSlotRun.res.toState s
  have b : u.getReg .x11=BitVec.ofNat 64 (bits+120-skip) := by
    change s.getReg .x11-s.getReg .x24+120#64=_
    rw [h.common.bitOff,off]
    have e : BitVec.ofNat 64 bits-BitVec.ofNat 64 skip+120#64 =
        (BitVec.ofNat 64 bits+120#64)-BitVec.ofNat 64 skip := by abel
    rw [e,show 120#64=BitVec.ofNat 64 120 from rfl,← BitVec.ofNat_add]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  have z : u.getReg .x12=BitVec.ofNat 64 (slot+1) := by
    change s.getReg .x12+1#64=_
    rw [h.common.slotOff,BitVec.ofNat_add]
  exact ⟨u,symRun_sound pathAdvanceSlotRun pathAdvanceSlot_at s pc trivial,rfl,
    ⟨⟨h.common.fields,b,z,h.common.level,h.common.mask32,h.common.accum,h.common.skipTable,
      h.common.nodes,h.common.wordWidth,h.common.pairWidth,h.common.top,h.common.divisor,h.common.one⟩,
      h.index,h.remain,h.mask,h.read⟩,
    SymState.regsPreserved rfl _ _,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def streamWriteRegs : List Reg := [.x1,.x5,.x6,.x7,.x25,.x26,.x27,.x28,.x29]

def streamWriteMem (s : MachineState) (bits : ℕ) (lo hi : Word) (q : Word) : Word :=
  let i := bits/64
  let b := bits%64
  if q=accumAt i then s.getMem q ||| (lo <<< b)
  else if q=accumAt (i+1) then
    s.getMem q ||| ((hi <<< b) ||| (if b=0 then 0#64 else lo >>> (64-b)))
  else if q=accumAt (i+2) then
    s.getMem q ||| (if b=0 then 0#64 else hi >>> (64-b))
  else s.getMem q

theorem write_stream_words {s : MachineState} {l slot bits skip : ℕ} {lo hi : Word}
    (pc : s.pc=0x6768) (cfg : PathPackRegs s l slot bits) (hs : skip < 64) (hb : bits < 3668)
    (rlo : s.getReg .x1=lo) (rhi : s.getReg .x5=hi)
    (sig : s.getReg .x6=BitVec.ofNat 64 skip + 18446744073709551552#64) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 29 ∧ u.pc=0x6804 ∧
      (∀ q, u.getMem q = streamWriteMem s bits lo hi q) ∧ RegsPreserved streamWriteRegs s u := by
  obtain ⟨v,hv,f⟩ := write_stream_first pc cfg hs hb rlo rhi sig
  have k : bits/64+2 < 345 := by omega
  have vr : RegsPreserved streamWriteRegs s v := f.regs.mono (by decide)
  by_cases b : bits%64=0
  · obtain ⟨u,hu,up,rr,mem⟩ := write_aligned (f.pc.trans (if_pos b)) f.ptr f.payloadHi (by omega)
    have ur : RegsPreserved streamWriteRegs v u := rr.mono (by decide)
    refine ⟨u,15,hv.trans hu,by decide,up,?_,vr.trans ur (fun _ h => h) (fun _ h => h)⟩
    intro q
    have h01 : accumAt (bits/64) ≠ accumAt (bits/64+1) :=
      Routing.cell_ne accumRoom (by omega) (by omega) (by omega)
    rw [mem,f.mem,streamWriteMem]
    by_cases e : q=accumAt (bits/64)
    · subst q; simp [h01,b]
    · by_cases d : q=accumAt (bits/64+1) <;> simp [d,e,b,h01.symm]
  · obtain ⟨w,hw,wpc,split,wr,wm⟩ := split_write_enter (f.pc.trans (if_neg b)) (by omega : 0 < bits%64)
      (Nat.mod_lt _ (by decide)) f.ptr f.rem ((f.regs .x18 (by decide)).trans cfg.wordWidth) f.payloadLo f.payloadHi
    obtain ⟨t,ht,tpc,split',tr,tm⟩ := path_mid_write wpc split (by omega) (Nat.mod_lt _ (by decide)) k
    obtain ⟨u,hu,up,ur,um⟩ := path_last_write tpc split' (by omega) (Nat.mod_lt _ (by decide)) k
    have allRegs : RegsPreserved streamWriteRegs s u := by
      have rw : RegsPreserved streamWriteRegs s w := vr.trans wr (fun _ h=>h) (by decide)
      have rt : RegsPreserved streamWriteRegs s t := rw.trans tr (fun _ h=>h) (by decide)
      exact rt.trans ur (fun _ h=>h) (by decide)
    refine ⟨u,29,((hv.trans hw).trans ht).trans hu,le_rfl,up,?_,allRegs⟩
    intro q
    have h01 : accumAt (bits/64) ≠ accumAt (bits/64+1) :=
      Routing.cell_ne accumRoom (by omega) (by omega) (by omega)
    have h02 : accumAt (bits/64) ≠ accumAt (bits/64+2) :=
      Routing.cell_ne accumRoom (by omega) (by omega) (by omega)
    have h12 : accumAt (bits/64+1) ≠ accumAt (bits/64+2) :=
      Routing.cell_ne accumRoom (by omega) (by omega) (by omega)
    rw [um,tm,streamWriteMem]
    have fk (a : Word) : w.getMem a = if a=accumAt (bits/64)
        then s.getMem a ||| (lo <<< (bits%64)) else s.getMem a :=
      (congrFun wm a).trans (f.mem a)
    rw [fk]
    by_cases e : q=accumAt (bits/64)
    · subst q; simp [h01,h02]
    · by_cases d : q=accumAt (bits/64+1)
      · subst q; simp [e,h12,b]
      · simp [e,d,b]

theorem PathCursor.keep_stream {s u : MachineState} {l count j slot bits : ℕ}
    (h : PathCursor s l count j slot bits) (r : RegsPreserved streamWriteRegs s u) :
    PathCursor u l count j slot bits :=
  ⟨h.common.keep (r.mono (by decide)),(r .x20 (by decide)).trans h.index,
    (r .x21 (by decide)).trans h.remain,(r .x22 (by decide)).trans h.mask,
    (r .x23 (by decide)).trans h.read⟩

def highPathMem (s : MachineState) (slot : ℕ) (hi : Word) (q : Word) : Word :=
    if q=fieldAddr packingFields (142+slot)+16#64 then 0
    else if q=fieldAddr packingFields (142+slot)+8#64 then 0
    else if q=fieldAddr packingFields (142+slot) then hi >>> (56:ℕ) else s.getMem q

def pathPatchMem (s : MachineState) (slot bits skip : ℕ) (lo hi : Word) (q : Word) : Word :=
  let i := bits/64
  let b := bits%64
  if q=accumAt i then s.getMem q ||| (payloadLo lo hi skip <<< b)
  else if q=accumAt (i+1) then
    s.getMem q ||| ((payloadHi hi skip <<< b) ||| (if b=0 then 0#64 else payloadLo lo hi skip >>> (64-b)))
  else if q=accumAt (i+2) then
    s.getMem q ||| (if b=0 then 0#64 else payloadHi hi skip >>> (64-b))
  else highPathMem s slot hi q

theorem pack_path_item {s : MachineState} {l count j slot bits skip : ℕ} {lo hi : Word}
    (pc : s.pc=0x6714) (h : PathCursor s l count j slot bits)
    (sl : slot < 32) (hb : bits < 3668) (hs : skip < 64)
    (off : s.getReg .x24=BitVec.ofNat 64 skip) (rw₀ : s.getReg .x25=lo) (rw₁ : s.getReg .x26=hi) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 52 ∧ u.pc=0x66e0 ∧
      PathCursor u l count j (slot+1) (bits+120-skip) ∧
      (∀ q, u.getMem q = pathPatchMem s slot bits skip lo hi q) ∧
      RegsPreserved (.x11::.x12::pathWorkRegs) s u := by
  obtain ⟨t,ht,hsave,tr⟩ := save_path_high pc h sl hs off rw₀ rw₁
  obtain ⟨v,hv,vpc,vlo,vr,vm⟩ := path_low_bits hsave.pc hs hsave.rlo hsave.rtemp hsave.rshift
  have vcur := hsave.ctrl.keep_stream (vr.mono (by decide))
  obtain ⟨w,k,hw,hk,wpc,wm,wr⟩ :=
    write_stream_words vpc vcur.common hs hb vlo ((vr .x5 (by decide)).trans hsave.rhi)
      ((vr .x6 (by decide)).trans hsave.rsign)
  have wcur := vcur.keep_stream wr
  obtain ⟨u,hu,up,cur,ur,um⟩ := advance_path_slot wpc wcur
    (((wr .x24 (by decide)).trans (vr .x24 (by decide))).trans hsave.rshift) hs
  have regs : RegsPreserved (.x11::.x12::pathWorkRegs) s u := by
    have rt : RegsPreserved (.x11::.x12::pathWorkRegs) s t := tr.mono (by decide)
    have rv : RegsPreserved (.x11::.x12::pathWorkRegs) s v := rt.trans vr (fun _ h=>h) (by decide)
    have rw : RegsPreserved (.x11::.x12::pathWorkRegs) s w := rv.trans wr (fun _ h=>h) (by decide)
    exact rw.trans ur (fun _ h=>h) (by decide)
  have m (q : Word) : v.getMem q=highPathMem s slot hi q := (congrFun vm q).trans (hsave.mem q)
  have keep (q : Word) (hq : 12853424 ≤ q.toNat) : v.getMem q = s.getMem q := by
    have ex (n : ℕ) (hn : n≤16) : q ≠ fieldAddr packingFields (142+slot)+BitVec.ofNat 64 n := by
      rw [ne_eq,BitVec.toNat_eq,fieldAddr_nat (by omega) hn]; omega
    have e : q ≠ fieldAddr packingFields (142+slot) := by simpa only [show BitVec.ofNat 64 0=(0:Word) from rfl,add_zero] using ex 0 (by decide)
    simp only [m,highPathMem,if_neg (ex 16 (by decide)),if_neg (ex 8 (by decide)),if_neg e]
  refine ⟨u,14+5+k+4,((ht.trans hv).trans hw).trans hu,by omega,up,cur,?_ ,regs⟩
  intro q
  rw [show u.getMem q=w.getMem q from congrFun um q,wm,streamWriteMem,pathPatchMem]
  by_cases he : q=accumAt (bits/64)
  · rw [if_pos he,if_pos he,keep q (by rw [he,accumNat (by omega)];omega)]
  rw [if_neg he,if_neg he]
  by_cases hf : q=accumAt (bits/64+1)
  · rw [if_pos hf,if_pos hf,keep q (by rw [hf,accumNat (by omega)];omega)]
  rw [if_neg hf,if_neg hf]
  by_cases hg : q=accumAt (bits/64+2)
  · rw [if_pos hg,if_pos hg,keep q (by rw [hg,accumNat (by omega)];omega)]
  rw [if_neg hg,if_neg hg,m]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def isTopStrip (l count j : ℕ) : Prop := l=3 ∧ j+1=count
instance (l count j : ℕ) : Decidable (isTopStrip l count j) := by unfold isTopStrip; infer_instance

def topStripMem (s : MachineState) (lo hi : Word) (q : Word) : Word :=
    if q=fieldAddr packingFields 56+16#64 then 0
    else if q=fieldAddr packingFields 56+8#64 then topQuotHigh hi
    else if q=fieldAddr packingFields 56 then topQuotLow lo hi else s.getMem q

def nextPathSlot (l count j slot : ℕ) : ℕ := if isTopStrip l count j then slot else slot+1

def nextPathBits (l count j bits skip : ℕ) : ℕ := if isTopStrip l count j then bits else bits+120-skip

def nextPathMem (s : MachineState) (l count j slot bits : ℕ) (q : Word) : Word :=
  if isTopStrip l count j then topStripMem s (pathLow s l j) (pathHigh s l j) q
  else pathPatchMem s slot bits (pathSkip s l count j) (pathLow s l j) (pathHigh s l j) q

theorem native_path_step {s : MachineState} {l count j slot bits : ℕ}
    (pc : s.pc = 0x66f4) (cur : PathCursor s l count j slot bits)
    (hl : l < 4) (hc : count ≤ 9) (hj : j < count)
    (room : ¬isTopStrip l count j → slot < 32 ∧ bits < 3668 ∧ pathSkip s l count j < 64) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 64 ∧ k ≤ 64 ∧
      u.pc=(if j+1=count then 0x6574 else 0x66f4) ∧
      PathCursor u l count (j+1) (nextPathSlot l count j slot) (nextPathBits l count j bits (pathSkip s l count j)) ∧
      (∀ q, u.getMem q=nextPathMem s l count j slot bits q) ∧
      RegsPreserved (.x11::.x12::pathWorkRegs) s u := by
  obtain ⟨v,n,rv,hn,vpc,vCur,vlo,vhi,vReg,vMem⟩ := path_read pc cur hl hc hj
  by_cases top : isTopStrip l count j
  · obtain ⟨w,rw',wpc,wCur,wMem,wReg⟩ := strip_top (vpc.trans (if_pos top)) vCur vlo vhi
    obtain ⟨u,ru,up,uCur,uReg,uMem⟩ := path_next wpc wCur hc hj
    have mem (q : Word) : u.getMem q=nextPathMem s l count j slot bits q := by
      rw [show u.getMem q=w.getMem q from congrFun uMem q,wMem,nextPathMem,if_pos top,topStripMem]
      rw [show v.getMem q=s.getMem q from congrFun vMem q]
    have reg : RegsPreserved (.x11::.x12::pathWorkRegs) s u := by
      have v' : RegsPreserved (.x11::.x12::pathWorkRegs) s v := vReg.mono (by decide)
      have w' := v'.trans wReg (fun _ h=>h) (by decide)
      exact w'.trans uReg (fun _ h=>h) (by decide)
    exact ⟨u,n+28+5,n+49+5,(rv.trans rw').trans ru,by omega,by omega,up,
      by simpa only [nextPathSlot,nextPathBits,if_pos top] using uCur,mem,reg⟩
  · obtain ⟨sl,bs,ss⟩ := room top
    obtain ⟨w,k,rw',hk,wpc,wCur,wSkip,wReg,wMem⟩ := path_mask (vpc.trans (if_neg top)) vCur hl hc hj
    have eq : pathSkip v l count j = pathSkip s l count j := by
      unfold pathSkip
      split <;> try rfl

      unfold MachineState.getByte MachineState.getMem
      rw [vMem]
    rw [eq] at wSkip
    obtain ⟨t,z,rt,hz,tpc,tCur,tMem,tReg⟩ := pack_path_item wpc wCur sl bs ss wSkip
      ((wReg .x25 (by decide)).trans vlo) ((wReg .x26 (by decide)).trans vhi)
    obtain ⟨u,ru,up,uCur,uReg,uMem⟩ := path_next tpc tCur hc hj
    have mem (q : Word) : u.getMem q=nextPathMem s l count j slot bits q := by
      rw [show u.getMem q=t.getMem q from congrFun uMem q,tMem,nextPathMem,if_neg top]
      simp only [pathPatchMem,highPathMem,show w.getMem q=s.getMem q from (congrFun wMem q).trans (congrFun vMem q)]
    have reg : RegsPreserved (.x11::.x12::pathWorkRegs) s u := by
      have v' : RegsPreserved (.x11::.x12::pathWorkRegs) s v := vReg.mono (by decide)
      have w' : RegsPreserved (.x11::.x12::pathWorkRegs) s w := v'.trans wReg (fun _ h=>h) (by decide)
      have t' := w'.trans tReg (fun _ h=>h) (fun _ h=>h)
      exact t'.trans uReg (fun _ h=>h) (by decide)
    exact ⟨u,n+k+z+5,n+k+z+5,((rv.trans rw').trans rt).trans ru,by omega,by omega,up,
      by simpa only [nextPathSlot,nextPathBits,if_neg top] using uCur,mem,reg⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def streamPatch (xs : ℕ → Word) (b : ℕ) (lo hi : Word) (j : ℕ) :=
  let i := b/64
  let r := b%64
  if j = i then xs j ||| (lo <<< r)
  else if j = i+1 then xs j ||| ((hi <<< r) ||| (if r=0 then 0 else lo >>> (64-r)))
  else if j = i+2 then xs j ||| (if r=0 then 0 else hi >>> (64-r))
  else xs j

theorem streamPatch_shift (xs : ℕ → Word) (b : ℕ) (lo hi : Word) (j : ℕ) :
    streamPatch xs b lo hi j = xs j ||| shiftLimb b (firstThree lo hi 0) j := by
  by_cases lt : j < b/64
  · simp only [streamPatch,shiftLimb,if_pos lt,BitVec.or_zero]
    split_ifs <;> first | rfl | omega
  rw [shiftLimb,if_neg lt]
  by_cases eq : j = b/64
  · subst j
    simp [streamPatch,shiftUpper,firstThree]
  by_cases one : j = b/64+1
  · subst j
    simp only [streamPatch,shiftUpper,show ¬ b/64+1 ≤ b/64 by omega,false_or,
      show b/64+1-b/64=1 by omega,firstThree]
    simp [BitVec.or_comm]
  by_cases two : j = b/64+2
  · subst j
    simp only [streamPatch,shiftUpper,show ¬ b/64+2 ≤ b/64 by omega,false_or,
      show b/64+2-b/64=2 by omega,firstThree]
    simp
  have h : ∀ k > 1, firstThree lo hi 0 k = 0 := by
    intro k hk
    simp [firstThree,show k ≠ 0 by omega,show k ≠ 1 by omega]
  simp only [streamPatch,if_neg eq,if_neg one,if_neg two,shiftUpper,h _ (by omega : j-b/64>1),
    h _ (by omega : j-b/64-1>1)]
  simp

theorem pair_limbValue (lo hi : Word) (n : ℕ) :
    limbValue (firstThree lo hi 0) (n+2) = lo.toNat + 2^64*hi.toNat := by
  induction n with
  | zero => simp [limbValue,limbBase,firstThree]
  | succ n ih =>
    have z : firstThree lo hi 0 (n+2)=0 := by simp [firstThree]
    rw [limbValue,ih,z]
    simp

theorem limbValue_or (xs ys : ℕ → Word) (n : ℕ) :
    limbValue (fun j => xs j ||| ys j) n =
      (limbValue xs n ||| limbValue ys n) % limbBase^n := by
  let x := BitVec.ofNat (64*n) (limbValue xs n)
  let y := BitVec.ofNat (64*n) (limbValue ys n)
  have h (j : ℕ) (hj : j < n) : xs j ||| ys j = wireWord (x ||| y) j := by
    rw [wireWord,BitVec.extractLsb'_or]
    exact congrArg₂ (· ||| ·) (limbValue_word hj).symm (limbValue_word hj).symm
  rw [limbValue_agree n h,limbValue_wireWord,BitVec.toNat_or]
  exact congrArg (fun z : ℕ => z%limbBase^n)
    (congrArg₂ (· ||| ·) (wordVector_toNat xs n) (wordVector_toNat ys n))

theorem streamPatch_value (xs : ℕ → Word) (b : ℕ) (lo hi : Word)
    (small : limbValue xs 345 < 2^b) (room : b/64+2 < 345) :
    limbValue (streamPatch xs b lo hi) 345 =
      (limbValue xs 345 + (lo.toNat + 2^64*hi.toNat)*2^b)%limbBase^345 := by
  have fit : (lo.toNat + 2^64*hi.toNat)*2^b < limbBase^345 := by
    have a : lo.toNat + 2^64*hi.toNat < 2^128 := by omega
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos b)) ?_
    rw [limbBase,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have changeWords : streamPatch xs b lo hi = fun j => xs j ||| shiftLimb b (firstThree lo hi 0) j :=
    funext (streamPatch_shift xs b lo hi)
  rw [changeWords,limbValue_or,shiftLimb_nat,pair_limbValue lo hi 343,Nat.mod_eq_of_lt fit,
    ← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift small,Nat.shiftLeft_eq]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem mid56_value (hi : Word) : (mid56 hi).toNat = hi.toNat % 2^56 := by
  rw [mid56,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem payload_low_part (lo x : Word) {skip : ℕ} (hs : skip < 64) :
    ((lo >>> skip) ||| ((x <<< (1:ℕ)) <<< (63-skip))).toNat =
      lo.toNat / 2^skip + x.toNat % 2^skip * 2^(64-skip) := by
  have bits : 2^64 = 2^(64-skip) * (2^skip : ℕ) := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have low : (lo >>> skip).toNat < 2^(64-skip) := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← bits]
    exact lo.isLt
  have high : (x <<< (64-skip)).toNat = (x.toNat % 2^skip) <<< (64-skip) := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq,bits,Nat.mul_comm (2^(64-skip)),
      Nat.mul_mod_mul_right]
  rw [← BitVec.shiftLeft_add,show 1+(63-skip)=64-skip by omega,BitVec.toNat_or,high,
    nat_lor_eq_add_of_shift low,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem payload_value (lo hi : Word) {skip : ℕ} (hs : skip < 64) :
    (payloadLo lo hi skip).toNat + 2^64*(payloadHi hi skip).toNat =
      (lo.toNat + (hi.toNat % 2^56)*2^64)/2^skip ∧
    (lo.toNat + (hi.toNat % 2^56)*2^64)/2^skip < 2^(120-skip) := by
  constructor
  · rw [payloadLo,payloadHi,payload_low_part lo _ hs,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      mid56_value]
    have bits : 2^64 = 2^(64-skip) * (2^skip : ℕ) := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [bits,← Nat.mul_assoc (hi.toNat % _),Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    rw [Nat.add_assoc,Nat.mul_comm (2^(64-skip)) (2^skip),Nat.mul_right_comm
      (2^skip) (2^(64-skip)),← Nat.add_mul,Nat.mod_add_div]
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel (show skip≤120 by omega)]
    omega

theorem payload_node (lo hi : Word) {skip : ℕ} (hs : skip < 64) :
    (payloadLo lo hi skip).toNat + 2^64*(payloadHi hi skip).toNat =
      (lo.toNat + hi.toNat*2^64)%2^120/2^skip ∧
    (lo.toNat + hi.toNat*2^64)%2^120/2^skip < 2^(120-skip) := by
  rw [show (lo.toNat + hi.toNat*2^64)%2^120 = lo.toNat+(hi.toNat%2^56)*2^64 by omega]
  exact payload_value lo hi hs

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open HT
variable {p : Pos} {xs : List Node} {n cut : ℕ} {ws : ℕ → Word} {lo hi : Word}

def prefixBits (p : Pos) (xs : List Node) (n : ℕ) :=
  ((List.range n).map fun i =>
    (xs.getD i 0).toNat % 2^120 / 2^((slotBits p).getD i 0) * 2^(streamOff p i)).sum

theorem prefixBits_succ (p : Pos) (xs : List Node) (n : ℕ) :
    prefixBits p xs (n+1) = prefixBits p xs n +
      (xs.getD n 0).toNat % 2^120 / 2^((slotBits p).getD n 0) * 2^(streamOff p n) :=
  List.sum_range_succ _ _

theorem streamOff_next (h : n < (slotBits p).length) :
    streamOff p (n+1) = streamOff p n + (120 - (slotBits p).getD n 0) := by
  rw [streamOff,List.take_succ_eq_append_getElem h,List.map_append,List.sum_append,
    List.getD_eq_getElem _ _ h]
  rfl

theorem streamOff_bound (p : Pos) (n : ℕ) : streamOff p n ≤ 3667 := by
  obtain ⟨hlen,h⟩ := slot_bounds p
  rw [streamOff,List.take_of_length_le hlen,← List.take_append_drop n (slotBits p),
    List.map_append,List.sum_append] at h
  exact (Nat.le_add_right _ _).trans h

theorem prefixBits_lt (xs : List Node) (h : n ≤ (slotBits p).length) :
    prefixBits p xs n < 2^(streamOff p n) := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    have h₁ := ih (by omega)
    have h₂ : (xs.getD n 0).toNat % 2^120 / 2^((slotBits p).getD n 0) <
        2^(120-(slotBits p).getD n 0) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [prefixBits_succ,streamOff_next h,Nat.pow_add,Nat.mul_comm (2^(streamOff p n))]
    have h₃ := Nat.mul_le_mul_right (2^(streamOff p n)) h₂
    rw [Nat.succ_mul] at h₃
    omega

theorem prefixBits_patch (value : limbValue ws 345 = prefixBits p xs n)
    (hn : n < (slotBits p).length) (hs : cut < 64) (mask : cut = (slotBits p).getD n 0)
    (node : lo.toNat + hi.toNat*2^64 = (xs.getD n 0).toNat) :
    limbValue (streamPatch ws (streamOff p n) (payloadLo lo hi cut) (payloadHi hi cut)) 345 =
      prefixBits p xs (n+1) := by
  have small : limbValue ws 345 < 2^(streamOff p n) := value ▸ prefixBits_lt xs hn.le
  have room : streamOff p n/64+2 < 345 := by have := streamOff_bound p n; omega
  rw [streamPatch_value _ _ _ _ small room,(payload_node lo hi hs).1,value,node,mask,
    ← prefixBits_succ,Nat.mod_eq_of_lt]
  refine (prefixBits_lt xs hn).trans_le ?_
  rw [limbBase,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((streamOff_bound p _).trans (by decide))

theorem prefixBits_full (h : xs.length = (slotBits p).length) :
    prefixBits p xs (slotBits p).length = streamOf p xs := by
  change _ = prefixBits p xs authSlots
  suffices ∀ j, (slotBits p).length ≤ j → prefixBits p xs (slotBits p).length = prefixBits p xs j from
    this authSlots (slot_bounds p).1
  intro j hj
  induction hj with
  | refl => rfl
  | @step n hn ih =>
    rw [prefixBits_succ,List.getD_eq_default _ _ (h.le.trans hn),
      show (0 : Node).toNat = 0 by rfl,Nat.zero_mod,Nat.zero_div,Nat.zero_mul,Nat.add_zero,ih]

theorem prefixBits_words {s : MachineState} (words : AccumWords s ws)
    (value : limbValue ws 345 = prefixBits p xs (slotBits p).length)
    (h : xs.length = (slotBits p).length) :
    (∀ j < 58, s.getMem (accumAt j) = wireWord (BitVec.ofNat 3667 (streamOf p xs)) j) ∧
    (∀ j, 58 ≤ j → j < 345 → s.getMem (accumAt j) = 0) := by
  rw [prefixBits_full h] at value
  have size : streamOf p xs < 2^3667 := (stream_bounds p xs h.le).trans_le
    (Nat.pow_le_pow_right (by decide) (streamOff_bound p authSlots))
  constructor
  · intro j hj
    have hj₁ : j < 345 := by omega
    rw [words j hj₁,← limbValue_word (xs := ws) hj₁]
    apply BitVec.eq_of_toNat_eq
    rw [wireWord,wireWord,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
      wordVector_toNat,value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]
  · intro j hj hj₁
    rw [words j hj₁,← limbValue_word (xs := ws) hj₁]
    apply BitVec.eq_of_toNat_eq
    have upper : streamOf p xs < 2^(64*j) :=
      size.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [wireWord,BitVec.extractLsb'_toNat,wordVector_toNat,value,Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt upper]
    rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open HT
variable {p : Pos} {o : ℕ → OpenLayer} {l j : ℕ} {ws : ℕ → Word} {lo hi : Word}

theorem slotCount_bound (p : Pos) {l : ℕ} (hl : l < 4) : slotCount p l ≤ 9 := by
  have h : ht l ≤ 10 := by interval_cases l <;> decide
  unfold slotCount pathLen
  omega

theorem slot_index_lt (hl : l < 4) (hj : j < slotCount p l) : startSlot p l + j < 32 :=
  (slot_at p hl hj).1.trans_le (slot_bounds p).1

theorem skip_lt_64 (p : Pos) (hl : l < 4) (j : ℕ) : HT.skip p l j < 64 := by
  unfold HT.skip
  split
  · decide
  have small : (mb.getD l []).all (fun k => decide (k < 64)) = true := by
    interval_cases l <;> decide
  by_cases h : pathLen p l - j - 2 < (mb.getD l []).length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp small _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

theorem streamOff_slot (hl : l < 4) (hj : j < slotCount p l) :
    streamOff p (startSlot p l + j + 1) = streamOff p (startSlot p l + j) + 120 - HT.skip p l j := by
  rw [streamOff_next (slot_at p hl hj).1,(slot_at p hl hj).2]
  have := skip_lt_64 p hl j
  omega

theorem streamOff_slot_bound (hl : l < 4) (hj : j < slotCount p l) :
    streamOff p (startSlot p l + j) + (120 - HT.skip p l j) ≤ 3667 := by
  rw [← (slot_at p hl hj).2,← streamOff_next (slot_at p hl hj).1]
  exact streamOff_bound _ _

theorem raw_sent_length (lens : ∀ l < 4, (o l).path.length = pathLen p l - 1)
    (hl : l < 4) : (sentPath o l).length = slotCount p l := by
  unfold sentPath slotCount
  split <;> simp only [List.length_dropLast,lens l hl,Nat.sub_zero]

theorem raw_prefix_length (lens : ∀ l < 4, (o l).path.length = pathLen p l - 1)
    {n : ℕ} (hn : n ≤ 4) :
    ((List.range n).flatMap (sentPath o)).length = startSlot p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih (by omega),startSlot]
    simp [raw_sent_length lens hn]

theorem raw_paths_length (lens : ∀ l < 4, (o l).path.length = pathLen p l - 1) :
    (allPaths o).length = (slotBits p).length :=
  (raw_prefix_length lens (Nat.le_refl 4)).trans (slots_len p).symm

theorem raw_path_at (lens : ∀ l < 4, (o l).path.length = pathLen p l - 1)
    (hl : l < 4) (hj : j < slotCount p l) :
    (allPaths o).getD (startSlot p l + j) 0 = (o l).path.getD j 0 := by
  have get (n : ℕ) (hn : n ≤ 4) (hnl : l < n) :
      ((List.range n).flatMap (sentPath o)).getD (startSlot p l + j) 0 =
        (sentPath o l).getD j 0 ∧ startSlot p l + j < startSlot p n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hlen := raw_prefix_length lens (show n ≤ 4 by omega)
      rw [List.range_succ,List.flatMap_append,startSlot]
      by_cases he : l = n
      · subst n
        rw [List.getD_append_right _ _ _ _ (by omega),hlen,Nat.add_sub_cancel_left]
        simp [hj]
      · obtain ⟨ha,hb⟩ := ih (by omega) (by omega)
        rw [List.getD_append _ _ _ _ (by omega)]
        exact ⟨ha,by omega⟩
  refine (get 4 le_rfl hl).1.trans ?_
  rw [← raw_sent_length lens hl] at hj
  unfold sentPath at hj ⊢
  by_cases he : l = 3
  · rw [if_pos he] at hj ⊢
    have hx := hj
    rw [List.length_dropLast] at hx
    rw [List.getD_eq_getElem _ _ hj,List.getElem_dropLast,List.getD_eq_getElem _ _ (by omega)]
  · rw [if_neg he]

theorem prefixBits_slot (lens : ∀ l < 4, (o l).path.length = pathLen p l - 1)
    (hl : l < 4) (hj : j < slotCount p l)
    (value : limbValue ws 345 = prefixBits p (allPaths o) (startSlot p l + j))
    (node : lo.toNat + hi.toNat*2^64 = ((o l).path.getD j 0).toNat) :
    limbValue (streamPatch ws (streamOff p (startSlot p l + j))
      (payloadLo lo hi (HT.skip p l j)) (payloadHi hi (HT.skip p l j))) 345 =
        prefixBits p (allPaths o) (startSlot p l + j + 1) :=
  prefixBits_patch value (slot_at p hl hj).1 (skip_lt_64 p hl j) (slot_at p hl hj).2.symm
    (by rw [raw_path_at lens hl hj,node])

theorem prefixBits_finish {s : MachineState}
    (lens : ∀ l < 4, (o l).path.length = pathLen p l - 1) (words : AccumWords s ws)
    (value : limbValue ws 345 = prefixBits p (allPaths o) (startSlot p 4)) :
    (∀ j < 58, s.getMem (accumAt j) = wireWord (BitVec.ofNat 3667 (streamOf p (allPaths o))) j) ∧
    (∀ j, 58 ≤ j → j < 345 → s.getMem (accumAt j) = 0) := by
  rw [← slots_len] at value
  exact prefixBits_words words value (raw_paths_length lens)

theorem prefixBits_init (p : Pos) (o : ℕ → OpenLayer) :
    limbValue (fun _ => 0) 345 = prefixBits p (allPaths o) (startSlot p 0) := by
  have allzero (n : ℕ) : limbValue (fun _ => 0) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [limbValue,ih]; simp
  exact allzero 345

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem path_patch_words {s u : MachineState} {xs : ℕ → Word} {slot bits skip : ℕ} {lo hi : Word}
    (slotBound : slot < 32) (bitsBound : bits < 3668) (data : AccumWords s xs)
    (mem : ∀ q, u.getMem q = pathPatchMem s slot bits skip lo hi q) :
    AccumWords u (streamPatch xs bits (payloadLo lo hi skip) (payloadHi hi skip)) := by
  intro j hj
  have ai : bits/64+2 < 345 := by omega
  have off (n : ℕ) (hn : n ≤ 16) : accumAt j ≠ fieldAddr packingFields (142+slot)+BitVec.ofNat 64 n := by
    rw [ne_eq,BitVec.toNat_eq,accumNat (by omega),fieldAddr_nat (by omega) hn]
    omega
  have e0 : accumAt j ≠ fieldAddr packingFields (142+slot) := by
    simpa only [show BitVec.ofNat 64 0=(0:Word) from rfl,add_zero] using off 0 (by decide)
  have neq (k : ℕ) (hk : k<345) (h : j≠k) : accumAt j ≠ accumAt k :=
    Routing.cell_ne accumRoom (by omega) (by omega) h
  rw [mem,pathPatchMem,streamPatch]
  by_cases e : j=bits/64
  · subst j; rw [if_pos rfl,if_pos rfl,data _ (by omega)]
  · rw [if_neg (neq _ (by omega) e),if_neg e]
    by_cases f : j=bits/64+1
    · subst j; rw [if_pos rfl,if_pos rfl,data _ (by omega)]; rfl
    · rw [if_neg (neq _ (by omega) f),if_neg f]
      by_cases g : j=bits/64+2
      · subst j; rw [if_pos rfl,if_pos rfl,data _ (by omega)]; rfl
      · rw [if_neg (neq _ (by omega) g),if_neg g,highPathMem,if_neg (off 16 (by decide)),
          if_neg (off 8 (by decide)),if_neg e0,data _ hj]

theorem path_patch_frame {s u : MachineState} {slot bits skip : ℕ} {lo hi : Word}
    (slotBound : slot < 32) (bitsBound : bits < 3668)
    (mem : ∀ q, u.getMem q = pathPatchMem s slot bits skip lo hi q) (q : Word)
    (outsideFields : q.toNat < 1890896+24*slot ∨ 1890920+24*slot ≤ q.toNat)
    (outsideAccum : q.toNat < 12853424 ∨ 12856224 ≤ q.toNat) :
    u.getMem q = s.getMem q := by
  have a (j : ℕ) (hj : j < 345) : q ≠ accumAt j := by
    rw [ne_eq,BitVec.toNat_eq,accumNat (by omega)]
    omega
  have f (n : ℕ) (hn : n ≤ 16) : q ≠ fieldAddr packingFields (142+slot)+BitVec.ofNat 64 n := by
    rw [ne_eq,BitVec.toNat_eq,fieldAddr_nat (by omega) hn]
    omega
  have e0 : q ≠ fieldAddr packingFields (142+slot) := by
    simpa only [show BitVec.ofNat 64 0=(0:Word) from rfl,add_zero] using f 0 (by decide)
  rw [mem,pathPatchMem,if_neg (a _ (by omega)),if_neg (a _ (by omega)),if_neg (a _ (by omega)),
    highPathMem,if_neg (f 16 (by decide)),if_neg (f 8 (by decide)),if_neg e0]

theorem path_patch_field {s u : MachineState} {slot bits skip : ℕ} {lo hi : Word}
    (slotBound : slot < 32) (bitsBound : bits < 3668)
    (mem : ∀ q, u.getMem q = pathPatchMem s slot bits skip lo hi q) :
    FieldAt u (142+slot) ((lo.toNat+hi.toNat*2^64)/2^120) := by
  let p := fieldAddr packingFields (142+slot)
  have h0 : p.toNat = 1890896+24*slot := by
    have e := fieldAddr_nat (j:=142+slot) (by omega) (show 0≤16 by decide)
    change (p+0).toNat=_ at e
    rw [add_zero,Nat.add_zero] at e
    omega
  have h1 : (p+8#64).toNat = 1890904+24*slot := by
    have e := fieldAddr_nat (j:=142+slot) (by omega) (show 8≤16 by decide)
    change (p+8#64).toNat=_ at e
    omega
  have h2 : (p+16#64).toNat = 1890912+24*slot := by
    have e := fieldAddr_nat (j:=142+slot) (by omega) (show 16≤16 by decide)
    change (p+16#64).toNat=_ at e
    omega
  have keep (q : Word) (hq : q.toNat < 12853424) :
      u.getMem q = highPathMem s slot hi q := by
    have a (j : ℕ) (hj : j<345) : q ≠ accumAt j := by
      rw [ne_eq,BitVec.toNat_eq,accumNat (by omega)]; omega
    rw [mem,pathPatchMem,if_neg (a _ (by omega)),if_neg (a _ (by omega)),if_neg (a _ (by omega))]
  have a0 : u.getMem p = hi >>> (56:ℕ) := by
    rw [keep _ (by omega),highPathMem]
    change (if p=p+16#64 then 0 else if p=p+8#64 then 0 else if p=p then hi >>> (56:ℕ) else s.getMem p)=_
    rw [if_neg (by rw [BitVec.toNat_eq,h0,h2]; omega),
      if_neg (by rw [BitVec.toNat_eq,h0,h1]; omega),if_pos rfl]
  have a1 : u.getMem (p+8#64) = 0 := by
    rw [keep _ (by omega),highPathMem]
    change (if p+8#64=p+16#64 then 0 else if p+8#64=p+8#64 then 0 else _) = _
    rw [if_neg (by rw [BitVec.toNat_eq,h1,h2]; omega),if_pos rfl]
  have a2 : u.getMem (p+16#64) = 0 := by
    rw [keep _ (by omega),highPathMem]
    change (if p+16#64=p+16#64 then 0 else _) = _
    rw [if_pos rfl]
  unfold FieldAt fieldValue
  change (u.getMem p).toNat + 2^64*(u.getMem (p+8#64)).toNat + 2^128*(u.getMem (p+16#64)).toNat = _
  simp only [a0,a1,a2,show (0:Word).toNat=0 from rfl,Nat.mul_zero,Nat.add_zero]
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,show (120:ℕ)=64+56 by decide,pow_add,← Nat.div_div_eq_div_mul,
    Nat.mul_comm hi.toNat (2^64),Nat.add_mul_div_left _ _ (by decide : 0 < 2^64),Nat.div_eq_of_lt lo.isLt,Nat.zero_add]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}

open PathVerify

theorem mask_loaded (high : HighData s) (hl : l < 4) :
    s.getMem (cell 16773592 l) = skipWord l := by
  rw [high _ (by interval_cases l <;> decide)]
  apply image_word .signer (53+l) _ _ (by interval_cases l <;> decide)
    (by change _ ≤ signData.length;rw [signData_length];omega)
  interval_cases l <;> decide +kernel

theorem path_skip_eq (high : HighData s) (hl : l < 4) (hj : j < HT.slotCount p l) :
    pathSkip s l (HT.pathLen p l-1) j = HT.skip p l j := by
  rw [pathSkip,HT.skip]
  split
  · rfl
  · have := pathLen_bounds p hl
    have hi : HT.pathLen p l-j-2 < 8 := by omega
    unfold HT.slotCount at hj
    have addr : maskWord l (HT.pathLen p l-1+1-j) =
        BitVec.ofNat 64 (16773592+(8*l+(HT.pathLen p l-j-2))) := by
      unfold maskWord
      congr 1;omega
    rw [addr]
    generalize HT.pathLen p l-j-2 = i at *
    have b := getByte_aligned_eq s 16773592 (by decide) l i hi
      (by rw [show (16773592 : Word).toNat=16773592 by rfl];omega)
    change s.getByte (BitVec.ofNat 64 (16773592+(8*l+i))) =
      extractByte (s.getMem (cell 16773592 l)) i at b
    rw [b,mask_loaded high hl]
    interval_cases l <;> interval_cases i <;> decide

theorem path_skip_small (high : HighData s) (hl : l < 4) (hj : j < HT.slotCount p l) :
    pathSkip s l (HT.pathLen p l-1) j ≤ 19 := by
  rw [path_skip_eq high hl hj]
  exact skip_bound p hl hj
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}
open HT PathVerify
set_option exponentiation.threshold 30000
variable {r i : ℕ}

/-- Only the processed slots contain high bytes. The unfilled suffix is zero. -/
structure Progress (orig s : MachineState) (nonce : Nonce) (ctr : ℕ) (p : Pos) (f : Signed)
    (a b c d : OpenLayer) (r i : ℕ) : Prop where
  data : StreamData orig s nonce ctr p f a b c d
  sib : ∀ l < r, FieldAt s (52+l) ((fourLayers a b c d l).sibling.toNat / CT l)
  high : ∀ j < 32, FieldAt s (142+j)
    (if j < i then ((allPaths (fourLayers a b c d)).getD j 0).toNat / 2^120 else 0)
  words : ∃ ws, AccumWords s ws ∧ limbValue ws 345 = prefixBits p (allPaths (fourLayers a b c d)) i

theorem Progress.move (h : Progress orig s nonce ctr p f a b c d r i)
    (st : u.getReg .x2 = s.getReg .x2) (mem : u.mem = s.mem) :
    Progress orig u nonce ctr p f a b c d r i := by
  obtain ⟨ws,hw,val⟩ := h.words
  refine ⟨h.data.move st (fun q _ _ _ => congrFun mem q) (fun q _ _ => congrFun mem q),
    ?_,?_,ws,fun j hj => (congrFun mem _).trans (hw j hj),val⟩
  · intro l hl
    unfold FieldAt fieldValue MachineState.getMem
    rw [mem];exact h.sib l hl
  · intro j hj
    exact (h.high j hj).move (by omega) fun q _ _ => congrFun mem q

theorem Progress.sibling (h : Progress orig s nonce ctr p f a b c d l i)
    (hl : l < 4) (st : u.getReg .x2 = s.getReg .x2)
    (val : FieldAt u (52+l) ((fourLayers a b c d l).sibling.toNat / CT l))
    (mem : ∀ q : Word, (q.toNat < 1888736+24*l ∨ 1888760+24*l ≤ q.toNat) → u.getMem q = s.getMem q) :
    Progress orig u nonce ctr p f a b c d (l+1) i := by
  obtain ⟨ws,hw,v⟩ := h.words
  refine ⟨h.data.move st (fun q hq _ _ => mem q (by omega)) (fun q _ _ => mem q (by omega)),
    ?_,?_,ws,?_,v⟩
  · intro j hj
    by_cases e : j = l
    · subst j;exact val
    exact (h.sib j (by omega)).move (by omega) fun q _ _ => mem q (by omega)
  · intro j hj
    exact (h.high j hj).move (by omega) fun q _ _ => mem q (by omega)
  · intro j hj
    have := accumNat (show j ≤ 350 by omega)
    exact (mem _ (by omega)).trans (hw j hj)

theorem Progress.top (h : Progress orig s nonce ctr p f a b c d 4 i)
    (st : u.getReg .x2 = s.getReg .x2)
    (mem : ∀ q : Word, (q.toNat < 1888832 ∨ 1888856 ≤ q.toNat) → u.getMem q = s.getMem q) :
    Progress orig u nonce ctr p f a b c d 4 i := by
  obtain ⟨ws,hw,v⟩ := h.words
  refine ⟨h.data.move st (fun q hq _ _ => mem q (by omega)) (fun q _ _ => mem q (by omega)),
    ?_,?_,ws,?_,v⟩
  · intro j hj
    exact (h.sib j hj).move (by omega) fun q _ _ => mem q (by omega)
  · intro j hj
    exact (h.high j hj).move (by omega) fun q _ _ => mem q (by omega)
  · intro j hj
    have := accumNat (show j ≤ 350 by omega)
    exact (mem _ (by omega)).trans (hw j hj)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}
open HT PathVerify
set_option exponentiation.threshold 30000
variable {r i : ℕ}

theorem top_value (src : Source s nonce ctr p f a b c d) (last : j+1 = pathLen p 3-1)
    (mem : ∀ q, u.getMem q =
        if q=fieldAddr packingFields 56+16#64 then 0
        else if q=fieldAddr packingFields 56+8#64 then topQuotHigh (pathHigh s 3 j)
        else if q=fieldAddr packingFields 56 then topQuotLow (pathLow s 3 j) (pathHigh s 3 j)
        else s.getMem q) :
    FieldAt u 56 (topStrip (d.path.getLastD 0)).1 ∧
      ∀ q : Word, (q.toNat < 1888832 ∨ 1888856 ≤ q.toNat) → u.getMem q = s.getMem q := by
  have len : d.path.length = j+1 := (src.lens 3 (by decide)).trans last.symm
  have e : d.path.getLastD 0 = d.path.getD j 0 := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,len,Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD]
  have val : (pathLow s 3 j).toNat + (pathHigh s 3 j).toNat * 2^64 = (d.path.getD j 0).toNat :=
    src.paths 3 (by decide) j (by rw [src.lens 3 (by decide)];omega)
  constructor
  · change (u.getMem (fieldAddr packingFields 56)).toNat +
      2^64*(u.getMem (fieldAddr packingFields 56+8#64)).toNat +
      2^128*(u.getMem (fieldAddr packingFields 56+16#64)).toNat = _
    rw [mem,mem,mem,e]
    simp only [if_true,if_neg (by decide : fieldAddr packingFields 56 ≠ fieldAddr packingFields 56+16#64),
      if_neg (by decide : fieldAddr packingFields 56 ≠ fieldAddr packingFields 56+8#64),
      if_neg (by decide : fieldAddr packingFields 56+8#64 ≠ fieldAddr packingFields 56+16#64),
      show (0:Word).toNat = 0 from rfl,Nat.mul_zero,Nat.add_zero]
    rw [Nat.mul_comm,topQuot_num,val]
    rfl
  · intro q hq
    rw [mem,if_neg _,if_neg _,if_neg _]
    all_goals intro eq;subst q;exact absurd hq (by decide)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}
open HT PathVerify
set_option exponentiation.threshold 30000
variable {r i : ℕ}

theorem Progress.start (h : StreamData orig s nonce ctr p f a b c d)
    (fill : ∀ k < 32, FieldAt s (142+k) 0) (zero : ∀ j < 350, s.getMem (accumAt j) = 0) :
    Progress orig s nonce ctr p f a b c d 0 (startSlot p 0) := by
  exact ⟨h,fun _ hj => (Nat.not_lt_zero _ hj).elim,fun k hk => by simpa [startSlot] using fill k hk,
    fun _ => 0#64,fun j hj => zero j (by omega),prefixBits_init p _⟩

theorem Progress.ready (h : Progress orig s nonce ctr p f a b c d 4 (startSlot p 4))
    (pc : s.pc = 0x6814) (cfg : PathPackRegs s 4 (startSlot p 4) bits)
    (top : FieldAt s 56 (topStrip (d.path.getLastD 0)).1) :
    StreamReady orig s nonce ctr p f a b c d := by
  obtain ⟨ws,hw,v⟩ := h.words
  obtain ⟨raw,rest⟩ := prefixBits_finish h.data.source.lens hw v
  refine ⟨h.data.stack,h.data.saved,pc,cfg.accum,cfg.fields,h.data.source,h.data.salts,
    h.sib,top,?_,raw,rest,h.data.frame⟩
  intro j hj
  have hh := h.high j hj
  split at hh
  · exact hh
  · have len : (allPaths (fourLayers a b c d)).length ≤ j :=
      (raw_prefix_length h.data.source.lens (Nat.le_refl 4)).le.trans (Nat.le_of_not_gt ‹_›)
    rw [List.getD_eq_default _ _ len]
    exact hh

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}
open HT PathVerify
set_option exponentiation.threshold 30000
variable {r i : ℕ}

theorem Progress.changeSlot (h : Progress orig s nonce ctr p f a b c d (l+1) i)
    (hl : l < 4) (hi : i < 32) (st : u.getReg .x2 = s.getReg .x2)
    (fr : ∀ q : Word, (q.toNat < 1890896+24*i ∨ 1890920+24*i ≤ q.toNat) →
      (q.toNat < 12853424 ∨ 12856224 ≤ q.toNat) → u.getMem q = s.getMem q)
    (field : FieldAt u (142+i) (((allPaths (fourLayers a b c d)).getD i 0).toNat / 2^120))
    (value : ∃ ws, AccumWords u ws ∧ limbValue ws 345 = prefixBits p (allPaths (fourLayers a b c d)) (i+1)) :
    Progress orig u nonce ctr p f a b c d (l+1) (i+1) := by
  refine ⟨h.data.move st (fun q _ hq hr => fr q (by omega) hr)
    (fun q _ _ => fr q (by omega) (by omega)),?_,?_,value⟩
  · intro k hk
    exact (h.sib k hk).move (by omega) fun q _ _ => fr q (by omega) (by omega)
  · intro k hk
    by_cases e : k=i
    · subst k;rw [if_pos (by omega : i < i+1)];exact field
    have eq : k < i+1 ↔ k < i := by omega
    rw [if_congr eq rfl rfl]
    exact (h.high k hk).move (by omega) fun q _ _ => fr q (by omega) (by omega)

theorem ordinary_slot (hj : j < pathLen p l-1) (ord : ¬(l=3 ∧ j+1=pathLen p l-1)) :
    j < slotCount p l := by
  unfold slotCount
  split <;> omega

theorem layer_complete (last : j+1=pathLen p l-1) (hj : j < slotCount p l) :
    l ≠ 3 ∧ startSlot p l+j+1 = startSlot p (l+1) := by
  have ne : l ≠ 3 := by
    intro he
    rw [slotCount,if_pos he,← last,Nat.add_sub_cancel] at hj
    exact (lt_irrefl _ hj)
  exact ⟨ne,by rw [Nat.add_assoc,last,startSlot,slotCount,if_neg ne,Nat.sub_zero]⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}
open HT PathVerify
set_option exponentiation.threshold 30000
variable {r i : ℕ}

theorem Progress.record (h : Progress orig s nonce ctr p f a b c d (l+1) (startSlot p l+j))
    (hl : l < 4) (hj : j < slotCount p l)
    (st : u.getReg .x2 = s.getReg .x2)
    (mem : ∀ q, u.getMem q = pathPatchMem s (startSlot p l+j) (streamOff p (startSlot p l+j))
      (HT.skip p l j) (pathLow s l j) (pathHigh s l j) q) :
    Progress orig u nonce ctr p f a b c d (l+1) (startSlot p l+j+1) := by
  have src := h.data.source
  have node : (pathLow s l j).toNat + (pathHigh s l j).toNat * 2^64 =
      ((fourLayers a b c d l).path.getD j 0).toNat :=
    src.paths l hl j (by rw [src.lens l hl];exact hj.trans_le (Nat.sub_le _ _))
  have sl := slot_index_lt hl hj
  have hb : streamOff p (startSlot p l+j) < 3668 := Nat.lt_succ_of_le (streamOff_bound _ _)
  apply h.changeSlot hl sl st (path_patch_frame sl hb mem)
  · rw [raw_path_at src.lens hl hj,← node]
    exact path_patch_field sl hb mem
  · obtain ⟨ws,hw,v⟩ := h.words
    exact ⟨_,path_patch_words sl hb hw mem,prefixBits_slot src.lens hl hj v node⟩

def rowPost (orig s : MachineState) (nonce : Nonce) (ctr : ℕ) (p : Pos) (f : Signed)
    (a b c d : OpenLayer) (l : ℕ) : Prop :=
  s.pc = 0x6574 ∧ PathPackRegs s l (startSlot p (l+1)) (streamOff p (startSlot p (l+1))) ∧
    Progress orig s nonce ctr p f a b c d (l+1) (startSlot p (l+1)) ∧
    (l = 3 → FieldAt s 56 (topStrip (d.path.getLastD 0)).1)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}
open HT PathVerify
set_option exponentiation.threshold 30000
variable {r i : ℕ}

theorem pack_row {s : MachineState} {j : ℕ} (hl : l < 4) (hj : j < pathLen p l-1)
    (pc : s.pc = 0x66f4)
    (cur : PathCursor s l (pathLen p l-1) j (startSlot p l+j) (streamOff p (startSlot p l+j)))
    (h : Progress orig s nonce ctr p f a b c d (l+1) (startSlot p l+j)) :
    ∃ u k z, Steps signImage s k z u ∧ k ≤ 64*(pathLen p l-1-j) ∧ z ≤ 64*(pathLen p l-1-j) ∧
      rowPost orig u nonce ctr p f a b c d l := by
  have hc : pathLen p l-1 ≤ 9 := by have := pathLen_bounds p hl;omega
  have high := h.data.source.high
  obtain ⟨u,k,z,step,hk,hz,up,cu,mem,reg⟩ := native_path_step pc cur hl hc hj (by
    intro ord
    have sl := ordinary_slot hj ord
    exact ⟨slot_index_lt hl sl,Nat.lt_succ_of_le (streamOff_bound _ _),
      (path_skip_small high hl sl).trans_lt (by decide)⟩)
  have st := reg .x2 (by decide)
  by_cases ht : isTopStrip l (pathLen p l-1) j
  · obtain ⟨rfl,last⟩ := ht
    have isT : isTopStrip 3 (pathLen p 3-1) j := ⟨rfl,last⟩
    simp only [nextPathSlot,nextPathBits,nextPathMem,if_pos isT] at cu mem
    obtain ⟨val,fr⟩ := top_value (u:=u) h.data.source last mem
    have e : startSlot p 3+j = startSlot p (3+1) := by
      change _ = startSlot p 3+slotCount p 3
      rw [slotCount,if_pos rfl,←last,Nat.add_sub_cancel]
    have hu := h.top st fr
    rw [e] at hu cu
    exact ⟨u,k,z,step,by omega,by omega,up.trans (if_pos last),cu.common,hu,fun _ => val⟩
  · have sl := ordinary_slot hj ht
    simp only [nextPathSlot,nextPathBits,nextPathMem,if_neg ht,path_skip_eq high hl sl] at cu mem
    rw [← streamOff_slot hl sl] at cu
    have hu := h.record hl sl st mem
    by_cases last : j+1=pathLen p l-1
    · obtain ⟨ne,e⟩ := layer_complete last sl
      rw [e] at hu cu
      exact ⟨u,k,z,step,by omega,by omega,up.trans (if_pos last),cu.common,hu,fun eq => (ne eq).elim⟩
    · obtain ⟨v,m,t,rest,hm,ht',post⟩ := pack_row (j:=j+1) hl (by omega) (up.trans (if_neg last)) cu hu
      exact ⟨_,_,_,step.trans rest,by omega,by omega,post⟩
termination_by pathLen p l - 1 - j
decreasing_by omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w : MachineState} {p : Pos} {l j slot bits : ℕ} {n : Node}
variable {a b c d : OpenLayer}

open Attempt (sp)
variable {orig : MachineState} {nonce : Nonce} {ctr : ℕ} {f : Signed}
open HT PathVerify
set_option exponentiation.threshold 30000
variable {r i : ℕ}

theorem pack_layers {s : MachineState} {l : ℕ} (hl : l < 4)
    (entry : PathLayerEntry s l (startSlot p l) (streamOff p (startSlot p l)))
    (h : Progress orig s nonce ctr p f a b c d l (startSlot p l)) :
    ∃ u k z, Steps signImage s k z u ∧ k ≤ 700*(4-l) ∧ z ≤ 700*(4-l) ∧
      StreamReady orig u nonce ctr p f a b c d := by
  have src := h.data.source
  obtain ⟨v,hv,pc,st,regs,height,sh,val,mem⟩ :=
    pack_sibling entry hl src.high (src.siblings l hl) (src.depths l hl)
  have data := h.sibling hl st val mem
  have short : shallow p l ≤ 1 := by unfold shallow;split <;> decide
  obtain ⟨w,hw,wpc,cur,wr,wm⟩ := path_init regs pc hl short height sh
  have hd := data.move (wr .x2 (by decide)) wm
  have len := pathLen_bounds p hl
  obtain ⟨x,k,z,hx,hk,hz,doneP,doneR,doneH,top⟩ := pack_row (j:=0) hl (by omega) wpc cur hd
  obtain ⟨y,hy,ypc,yr,ys,ym⟩ := layer_next doneP doneR hl
  have good := doneH.move (ys .x2 (by decide)) ym
  have steps := ((hv.trans hw).trans hx).trans hy
  by_cases endL : l = 3
  · subst l
    have t := (top rfl).move (u:=y) (by decide) (fun q _ _ => congrFun ym q)
    exact ⟨_,_,_,steps,by omega,by omega,good.ready (ypc.trans (if_pos rfl)) yr t⟩
  · obtain ⟨u,m,n,hu,hm,hn,ready⟩ := pack_layers (l:=l+1) (s:=y) (by omega)
      ⟨ypc.trans (if_neg endL),yr⟩ good
    exact ⟨_,_,_,steps.trans hu,by omega,by omega,ready⟩
termination_by 4-l
decreasing_by omega

theorem pack_stream : StreamGoal := by
  intro orig nonce ctr p f a b c d pc st src
  obtain ⟨s,hs,init,ent,zero,blank⟩ := path_start pc st src
  obtain ⟨u,k,z,hu,hk,hz,ready⟩ :=
    pack_layers (l:=0) (by decide) ent (Progress.start init zero blank)
  exact ⟨_,_,_,hs.trans hu,by omega,by omega,ready⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Pack


namespace ShrincsGolfCandidate.Match.Tapered.Native

open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open Contest

/-- All inputs, including malformed signatures and signing failures. -/
theorem machine_bodies : Bodies := by
  intro p i
  cases p with
  | keygen => exact KeyRoot.Search.BatchPlan.LazyRun.keygen_body i
  | sign =>
    obtain ⟨sk,msg⟩ := i
    exact Signer.Pack.sign_body Signer.Pack.pack_stream
  | verify => exact VerifyInput.verify_body i

theorem machine_refines (p : Program) (i : Input candidate.sizes p) (h : Hash) :
    Refines p i h :=
  refinement p i (machine_bodies p i) h

theorem machine_terminates (p : Program) (i : Input candidate.sizes p) (h : Hash) :
    (evalWithAnswerFn h (candidate.run p i)).cycles < CYCLE_LIMIT :=
  (machine_refines p i h).2.2.2.1

theorem machine_completeness : candidate.Completeness :=
  complete_of_bodies machine_bodies

theorem machine_budgets : candidate.CompressionBudgets :=
  budgets_of_bodies machine_bodies

theorem certificate_of_security (h : S2795.Transfer.IdealSecure idealProgram) :
    Certificate candidate 549600 :=
  certificate_of_bodies machine_bodies h

end ShrincsGolfCandidate.Match.Tapered.Native
