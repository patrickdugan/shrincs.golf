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
