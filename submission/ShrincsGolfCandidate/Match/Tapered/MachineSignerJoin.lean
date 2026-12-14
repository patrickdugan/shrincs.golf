import ShrincsGolfCandidate.Match.Tapered.MachineSignerSearch

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves grpCoefs)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 17 instructions, 17 ordinary cycles. -/
def stackPushCode : List (BitVec 32) := [
  0xf7010113#32, 0x08113423#32, 0x08813023#32, 0x06913c23#32, 0x07213823#32,
  0x07313423#32, 0x07413023#32, 0x05513c23#32, 0x05613823#32, 0x05713423#32,
  0x05813023#32, 0x03913c23#32, 0x03a13823#32, 0x03b13423#32, 0x09010413#32,
  0x00050493#32, 0x00000993#32]

shrincs_block stackPushRun := symRun {noAlias := true} stackPushCode 0x23d8#64 17

theorem stackPush_at : CodeAt signImage 0x23d8#64 stackPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def stackPopCode : List (BitVec 32) := [
  0x08813083#32, 0x08013403#32, 0x07813483#32, 0x07013903#32, 0x06813983#32,
  0x06013a03#32, 0x05813a83#32, 0x05013b03#32, 0x04813b83#32, 0x04013c03#32,
  0x03813c83#32, 0x03013d03#32, 0x02813d83#32, 0x09010113#32, 0x00008067#32]

shrincs_block stackPopRun := symRun {noAlias := true} stackPopCode 0x25d4#64 15

theorem stackPop_at : CodeAt signImage 0x25d4#64 stackPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def touched : List Reg := [.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

def Saved (s u : MachineState) (fp : Word) : Prop :=
  ∀ rr ∈ touched, u.getMem (back fp (BuildFrame.saveOffset rr)) = s.getReg rr

def push (s : MachineState) := stackPushRun.res.toState s
def pop (s : MachineState) := stackPopRun.res.toState s

theorem push_getMem {s : MachineState} {fp q : Word} (sp : s.getReg .x2 = fp) :
    (push s).getMem q =
      if q = back fp 104 then s.getReg .x27 else if q = back fp 96 then s.getReg .x26 else
      if q = back fp 88 then s.getReg .x25 else if q = back fp 80 then s.getReg .x24 else
      if q = back fp 72 then s.getReg .x23 else if q = back fp 64 then s.getReg .x22 else
      if q = back fp 56 then s.getReg .x21 else if q = back fp 48 then s.getReg .x20 else
      if q = back fp 40 then s.getReg .x19 else if q = back fp 32 then s.getReg .x18 else
      if q = back fp 24 then s.getReg .x9 else if q = back fp 16 then s.getReg .x8 else
      if q = back fp 8 then s.getReg .x1 else s.getMem q := by
  simp only [push,Result.toState,SymState.toState_getMem,stackPushRun.res,memEval,Addr.eval,E.eval,sp]
  rfl

theorem stack_push {s : MachineState} {fp : Word} (room : LowerLeaf.Room fp)
    (sp : s.getReg .x2 = fp) (pc : s.pc = 0x23d8) :
    Steps signImage s 17 17 (push s) ∧ (push s).pc = 0x241c ∧ (push s).getReg .x2 = adjusted fp ∧
      (push s).getReg .x8 = fp ∧ (push s).getReg .x9 = s.getReg .x10 ∧ (push s).getReg .x19 = 0 ∧
      Saved s (push s) fp ∧ RegsPreserved [.x2,.x8,.x9,.x19] s (push s) ∧
      (∀ q : Word, q.toNat < fp.toNat-104 ∨ fp.toNat ≤ q.toNat → (push s).getMem q = s.getMem q) := by
  have access (d : ℕ) (h0 : 8 ≤ d) (hb : d ≤ 104) (ha : d%8=0) :
      accessValid (fp+BitVec.ofNat 64 (2^64-d)) 8 = true := slot_access room h0 (by omega) ha
  have ob : stackPushRun.res.obligs s := by
    simp only [Result.obligs,stackPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
    exact ⟨access 104 (by decide) (by decide) (by decide),
      access 96 (by decide) (by decide) (by decide),
      access 88 (by decide) (by decide) (by decide),
      access 80 (by decide) (by decide) (by decide),
      access 72 (by decide) (by decide) (by decide),
      access 64 (by decide) (by decide) (by decide),
      access 56 (by decide) (by decide) (by decide),
      access 48 (by decide) (by decide) (by decide),
      access 40 (by decide) (by decide) (by decide),
      access 32 (by decide) (by decide) (by decide),
      access 24 (by decide) (by decide) (by decide),
      access 16 (by decide) (by decide) (by decide),
      access 8 (by decide) (by decide) (by decide)⟩
  have saved : Saved s (push s) fp := by
    intro rr hr
    have ne (d e : ℕ) (hd : d ≤ 104) (he : e ≤ 104) (hn : d ≠ e) : back fp d ≠ back fp e := by
      rw [ne_eq,BitVec.toNat_eq,slot_nat room (by omega),slot_nat room (by omega)]
      have := room.chainLow
      omega
    rw [push_getMem sp]
    simp only [touched,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [BuildFrame.saveOffset]
    all_goals repeat' first | rw [if_pos rfl] | rw [if_neg (ne _ _ (by decide) (by decide) (by decide))]
    all_goals simp only [if_true]
  have hfp : (push s).getReg .x8 = fp := by
    simp only [push,Result.toState,SymState.toState_getReg,stackPushRun.res,RegFile.get,E.eval,BinOp.eval,sp,add_assoc]
  refine ⟨symRun_sound stackPushRun stackPush_at _ pc ob,rfl,?_,hfp,rfl,rfl,saved,SymState.regsPreserved rfl _ _,?_⟩
  · change s.getReg .x2+18446744073709551472#64 = _
    rw [sp]
    rfl
  · intro q hq
    have ne (d : ℕ) (hd : 8 ≤ d ∧ d ≤ 104) : q ≠ back fp d := by
      rw [ne_eq,BitVec.toNat_eq,slot_nat room (by omega)]
      have := room.chainLow
      omega
    rw [push_getMem sp]
    repeat' rw [if_neg (ne _ (by decide))]

theorem stack_pop {s u : MachineState} {fp : Word} (r : LowerLeaf.Room fp)
    (start : u.pc = 0x25d4) (sp : u.getReg .x2 = adjusted fp) (s0 : s.getReg .x2 = fp) (h : Saved s u fp) :
    Steps signImage u 15 15 (pop u) ∧ (pop u).pc = s.getReg .x1 &&& ~~~1#64 ∧
      (pop u).getReg .x2 = fp ∧ (∀ rr ∈ FtsVerify.preserved, (pop u).getReg rr = s.getReg rr) ∧
      (pop u).mem = u.mem := by
  have sp' : u.getReg .x2 = fp+18446744073709551472#64 := sp
  have a40 : fp+18446744073709551472#64+40#64 = back fp 104 :=
    slot_add (d:=144) (k:=40) (by decide) (by decide)
  have a48 : fp+18446744073709551472#64+48#64 = back fp 96 :=
    slot_add (d:=144) (k:=48) (by decide) (by decide)
  have a56 : fp+18446744073709551472#64+56#64 = back fp 88 :=
    slot_add (d:=144) (k:=56) (by decide) (by decide)
  have a64 : fp+18446744073709551472#64+64#64 = back fp 80 :=
    slot_add (d:=144) (k:=64) (by decide) (by decide)
  have a72 : fp+18446744073709551472#64+72#64 = back fp 72 :=
    slot_add (d:=144) (k:=72) (by decide) (by decide)
  have a80 : fp+18446744073709551472#64+80#64 = back fp 64 :=
    slot_add (d:=144) (k:=80) (by decide) (by decide)
  have a88 : fp+18446744073709551472#64+88#64 = back fp 56 :=
    slot_add (d:=144) (k:=88) (by decide) (by decide)
  have a96 : fp+18446744073709551472#64+96#64 = back fp 48 :=
    slot_add (d:=144) (k:=96) (by decide) (by decide)
  have a104 : fp+18446744073709551472#64+104#64 = back fp 40 :=
    slot_add (d:=144) (k:=104) (by decide) (by decide)
  have a112 : fp+18446744073709551472#64+112#64 = back fp 32 :=
    slot_add (d:=144) (k:=112) (by decide) (by decide)
  have a120 : fp+18446744073709551472#64+120#64 = back fp 24 :=
    slot_add (d:=144) (k:=120) (by decide) (by decide)
  have a128 : fp+18446744073709551472#64+128#64 = back fp 16 :=
    slot_add (d:=144) (k:=128) (by decide) (by decide)
  have a136 : fp+18446744073709551472#64+136#64 = back fp 8 :=
    slot_add (d:=144) (k:=136) (by decide) (by decide)
  have ob : stackPopRun.res.obligs u := by
    simp only [Result.obligs,stackPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp', a40,a48,a56,a64,a72,a80,a88,a96,a104,a112,a120,a128,a136]
    exact ⟨slot_access r (d:=104) (by decide) (by decide) (by decide),
      slot_access r (d:=96) (by decide) (by decide) (by decide),
      slot_access r (d:=88) (by decide) (by decide) (by decide),
      slot_access r (d:=80) (by decide) (by decide) (by decide),
      slot_access r (d:=72) (by decide) (by decide) (by decide),
      slot_access r (d:=64) (by decide) (by decide) (by decide),
      slot_access r (d:=56) (by decide) (by decide) (by decide),
      slot_access r (d:=48) (by decide) (by decide) (by decide),
      slot_access r (d:=40) (by decide) (by decide) (by decide),
      slot_access r (d:=32) (by decide) (by decide) (by decide),
      slot_access r (d:=24) (by decide) (by decide) (by decide),
      slot_access r (d:=16) (by decide) (by decide) (by decide),
      slot_access r (d:=8) (by decide) (by decide) (by decide)⟩
  have ho : (pop u).getReg .x2 = fp := by
    simp only [pop,Result.toState,SymState.toState_getReg,stackPopRun.res,RegFile.get,E.eval,BinOp.eval,sp',add_assoc]
    rw [show 18446744073709551472#64+144#64 = 0#64 from rfl]
    exact add_zero _
  have saved (z : Reg) (hz : z ∈ touched) : (pop u).getReg z = s.getReg z := by
    have eg := h z hz
    simp only [touched,List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [pop,Result.toState,SymState.toState_getReg,stackPopRun.res,RegFile.get,E.eval,BinOp.eval,
      sp',a40,a48,a56,a64,a72,a80,a88,a96,a104,a112,a120,a128,a136] <;> exact eg
  refine ⟨symRun_sound stackPopRun stackPop_at u start ob,?_,ho,?_,rfl⟩
  · change ((pop u).getReg .x1 &&& ~~~1#64) = _
    rw [saved _ (by decide)]
  · intro rr hr
    by_cases eq : rr = .x2
    · subst rr
      exact ho.trans s0.symm
    · exact saved rr (by cases rr <;> simp_all [FtsVerify.preserved,touched])

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves)
open LowerLeaf (slot_nat slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure BumpInput (s : MachineState) (l g : ℕ) (fp : Word) : Prop where
  pc : s.pc = 0x24a8
  room : LowerLeaf.Room fp
  frame : s.getReg .x8 = fp
  layerBound : l < 3
  groupBound : g < nGrps l
  first : s.getReg .x19 = BitVec.ofNat 64 (12*g)
  dst : s.getReg .x20 = rowSlot (12*g)
  rest : s.getReg .x22 = BitVec.ofNat 64 (N l-12*g)
  total : s.getMem (back fp 120) = BitVec.ofNat 64 (N l)

structure Bumped (s u : MachineState) (l g : ℕ) : Prop where
  pc : u.pc = if g+1 = nGrps l then 0x25d4 else 0x24bc
  first : u.getReg .x19 = BitVec.ofNat 64 (12*(g+1))
  dst : u.getReg .x20 = rowSlot (12*(g+1))
  rest : g+1 < nGrps l → u.getReg .x22 = BitVec.ofNat 64 (N l-12*(g+1))
  total : u.getReg .x23 = BitVec.ofNat 64 (N l)
  regs : RegsPreserved [.x19,.x20,.x22,.x23] s u
  mem : u.mem = s.mem

theorem bump {s : MachineState} {l g : ℕ} {fp : Word} (h : BumpInput s l g fp) :
    ∃ u, Steps signImage s 5 5 u ∧ Bumped s u l g := by
  let u := groupNextRun.res.toState s
  have ob : groupNextRun.res.obligs s := by
    simp only [Result.obligs,groupNextRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact slot_access h.room (d:=120) (by decide) (by decide) (by decide)
  have hu : Steps signImage s 5 5 u := symRun_sound groupNextRun groupNext_at s h.pc ob
  have hl := h.layerBound
  have hg := h.groupBound
  have st : s.getReg .x19+12#64 = BitVec.ofNat 64 (12*(g+1)) := by
    rw [h.first]
    change BitVec.ofNat 64 (12*g)+BitVec.ofNat 64 12 = _
    rw [bv_ofNat_add,show 12*g+12 = 12*(g+1) by omega]
  have dst : s.getReg .x20+192#64 = rowSlot (12*(g+1)) := by
    rw [h.dst]
    change BitVec.ofNat 64 (339552+16*(12*g))+BitVec.ofNat 64 192 = _
    rw [bv_ofNat_add,show 339552+16*(12*g)+192 = 339552+16*(12*(g+1)) by omega]
    rfl
  have fin : N l ≤ 12*(g+1) ↔ g+1 = nGrps l := by
    have := LowerArithmetic.layer_leaves hl
    omega
  have bounds := Universal.leaf_limit (by omega : l<4)
  have cmp : (BitVec.ofNat 64 (12*(g+1))).toNat < (BitVec.ofNat 64 (N l)).toNat ↔ ¬g+1 = nGrps l := by
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := LowerArithmetic.layer_leaves hl;omega),
      Nat.mod_eq_of_lt (by omega),← fin]
    omega
  have tot : s.getMem (fp+18446744073709551496#64) = BitVec.ofNat 64 (N l) := h.total
  refine ⟨u,hu,?_,st,dst,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [u,Result.toState,SymState.toState_pc,groupNextRun.res,E.eval,BinOp.eval,CmpOp.eval,h.frame,tot,st,
      BitVec.ult,cmp]
    by_cases h : g+1=nGrps l <;> simp [h]
  · intro next
    have small := (Universal.group_math (by omega : l<4) next).1
    change s.getReg .x22+18446744073709551604#64 = _
    rw [h.rest,show 18446744073709551604#64 = BitVec.ofNat 64 (2^64-12) by rfl,bv_ofNat_add,
      show N l-12*g+(2^64-12) = (N l-12*(g+1))+2^64 by omega,BitVec.ofNat_add,
      show BitVec.ofNat 64 (2^64) = (0:Word) by rfl,add_zero]
  · change s.getMem (s.getReg .x8+18446744073709551496#64) = _
    rw [h.frame,tot]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves grpCoefs P_F)
open Universal (CoeffInput CoeffReturn coeff_exact)
open LowerSave (storedAt savedCoeffSlot)
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure Sources (s : MachineState) (seed : Seed) (p : Pos) (l : ℕ) : Prop where
  low : s.getMem 339536 = seed.extractLsb' 0 64
  high : s.getMem 339544 = seed.extractLsb' 64 64
  tree : (s.getMem (Universal.treeSlot l)).toNat = HT.tree p l
  count : s.getMem (Universal.totalSlot l) = BitVec.ofNat 64 (N l)

def CoeffOutside (fp q : Word) : Prop :=
  (q.toNat < 362048 ∨ 362656 ≤ q.toNat) ∧
  (q.toNat < fp.toNat-704 ∨ fp.toNat-144 ≤ q.toNat)

def GroupRegs : List Reg := [.x2,.x8,.x9,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure CoeffReady (s u : MachineState) (l g : ℕ) (fp : Word) (co : List ℕ) : Prop where
  pc : u.pc = 0x2564
  exactLength : co.length = grpCoefs l g
  count : u.getMem 362048 = BitVec.ofNat 64 co.length
  data : LeafHorner.CoeffAt u co
  regs : ∀ r ∈ GroupRegs, u.getReg r = s.getReg r
  chunk : u.getReg .x18 = BitVec.ofNat 64 (grpLeaves l g)
  frame : ∀ q : Word, CoeffOutside fp q → u.getMem q = s.getMem q


theorem group_not_end {l g : ℕ} (hl : l < 3) (hg : g < nGrps l) :
    BitVec.ofNat 64 (N l) ≠ BitVec.ofNat 64 (12*g) := by
  have a := (Universal.group_math (by omega : l < 4) hg).1
  have b := Universal.leaf_limit (by omega : l < 4)
  rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem coefficient_gate {s : MachineState} {l g : ℕ}
    (hl : l < 3) (hg : g < nGrps l) (pc : s.pc = 0x2560)
    (num : s.getReg .x23 = BitVec.ofNat 64 (N l)) (base : s.getReg .x19 = BitVec.ofNat 64 (12*g)) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = 0x2564 ∧ RegsPreserved [] s u ∧ u.mem = s.mem := by
  have ne := group_not_end hl hg
  refine ⟨_,symRun_sound lowerRowsGateRun lowerRowsGate_at s pc (by trivial),?_,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,lowerRowsGateRun.res,E.eval,CmpOp.eval,beq_iff_eq,num,base,if_neg ne]
  rfl

theorem get_fresh {s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word}
    (h : GroupInput s p l g fp) (src : Sources s seed p l)
    (room : Universal.CoeffRoom (adjusted fp)) (skip : g ≠ sibIndex p l/12) :
    Within signImage s (coeffsM seed p l g) 124017 (fun u co => CoeffReady s u l g fp co) := by
  obtain ⟨v,n,hv,hn,pv,sz,gr,rv,mv⟩ := dispatch_group h
  let w := lowerCalleeRun.res.toState v
  have cpc := pv.trans (if_neg skip)
  have hw : Steps signImage v 3 3 w := symRun_sound lowerCalleeRun lowerCallee_at v cpc (by trivial)
  have rw' : RegsPreserved [.x1,.x10] v w := SymState.regsPreserved rfl _ _
  have hm : w.mem = s.mem := mv
  have eq (q : Word) : w.getMem q = s.getMem q := congrFun hm q
  have h0 : Universal.CoeffInput w seed p l g (adjusted fp) :=
    ⟨rfl,(rw' _ (by decide)).trans ((rv _ (by decide)).trans h.stack),room,
      (rv _ (by decide)).trans h.layer,gr,by have := h.layerBound;omega,h.groupBound,
      (eq _).trans src.count,by rw [eq];exact src.tree,(eq _).trans src.low,(eq _).trans src.high⟩
  have adj : (adjusted fp).toNat = fp.toNat-144 := LowerLeaf.slot_nat h.room (by decide)
  have c := Within.prefix_steps (hv.trans hw) (coeff_exact h0) (e:=16) (by omega) (by omega)
  refine c.suffix_steps (e:=1) ?_
  rintro t co ⟨ct,cl⟩
  have link : w.getReg .x1 = 0x2560 := rfl
  have pc : t.pc = 0x2560 := by rw [ct.pc,link];rfl
  have regs (r : Reg) (hr : r ∈ GroupRegs) : t.getReg r = s.getReg r :=
    (ct.regs r (by cases r <;> simp_all [FtsVerify.preserved,GroupRegs])).trans
      ((rw' r (by cases r <;> simp_all [GroupRegs])).trans (rv r (by cases r <;> simp_all [GroupRegs])))
  have num := (regs .x23 (by decide)).trans h.total
  have base := (regs .x19 (by decide)).trans h.first
  obtain ⟨u,hu,upc,ur,um⟩ := coefficient_gate h.layerBound h.groupBound pc num base
  have er (q : Reg) : u.getReg q = t.getReg q := ur q (by simp)
  refine ⟨u,1,1,hu,le_rfl,le_rfl,upc,cl,(congrFun um _).trans ct.count,ct.value.keep um,
    fun q hq => (er q).trans (regs q hq),?_,?_⟩
  · exact (er _).trans ((ct.regs _ (by decide)).trans ((rw' _ (by decide)).trans sz))
  · intro q hq
    exact (congrFun um q).trans ((ct.frame q hq.1 (by rw [adj];unfold CoeffOutside at hq;omega)).trans (eq q))

theorem cache_gate {s : MachineState} {l g : ℕ}
    (hl : l < 3) (hg : g < nGrps l) (pc : s.pc = 0x254c)
    (num : s.getReg .x23 = BitVec.ofNat 64 (N l)) (base : s.getReg .x19 = BitVec.ofNat 64 (12*g)) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x2564 ∧ RegsPreserved [] s u ∧ u.mem = s.mem := by
  have ht : Steps signImage s 1 1 (cacheGateRun.res.toState s) :=
    symRun_sound cacheGateRun cacheGate_at s pc (by trivial)
  have hp : (cacheGateRun.res.toState s).pc = 0x2550 := by
    simp only [Result.toState,SymState.toState_pc,cacheGateRun.res,E.eval,CmpOp.eval,beq_iff_eq,num,base,
      if_neg (group_not_end hl hg)]
    rfl
  have hu := symRun_sound cacheJumpRun cacheJump_at _ hp (by trivial)
  have a : RegsPreserved [] s (cacheGateRun.res.toState s) := SymState.regsPreserved rfl _ _
  have b : RegsPreserved [] (cacheGateRun.res.toState s) (cacheJumpRun.res.toState (cacheGateRun.res.toState s)) := SymState.regsPreserved rfl _ _
  exact ⟨_,ht.trans hu,rfl,a.trans b (by decide) (by decide),rfl⟩

theorem get_saved {s : MachineState} {p : Pos} {l g : ℕ} {fp : Word} {co : List ℕ}
    (h : GroupInput s p l g fp) (choose : g = sibIndex p l/12)
    (ptr : s.getMem (back fp 144) = savedCoeffSlot l 0)
    (stored : storedAt s l co co.length) (len : co.length = grpCoefs l g)
    (bounded : ∀ j < co.length, co.getD j 0 < P_F) :
    Within signImage s (pure co) 257 (fun u out => CoeffReady s u l g fp out) := by
  obtain ⟨v,n,hv,hn,vpc,sz,_,vr,vm⟩ := dispatch_group h
  have fit := Universal.group_math (by have := h.layerBound;omega : l<4) h.groupBound
  have lim : co.length ≤ 25 := len.trans_le fit.2.2.2.2.2.2.2
  have fresh : CacheInput v l g fp :=
    ⟨vpc.trans (if_pos choose),h.layerBound,h.groupBound,h.room,(vr _ (by decide)).trans h.frame,
      (vr _ (by decide)).trans h.first,(vr _ (by decide)).trans h.total,sz,(congrFun vm _).trans ptr⟩
  obtain ⟨t,c,hc,hcmax,ct,tm,tr⟩ := cache_prepare fresh len
  have store' : storedAt t l co co.length := by
    intro j hj
    have n := hj.trans_le lim
    have a := LowerSave.stored_zero h.layerBound n
    have b : (savedCoeffSlot l j+8#64).toNat = LowerSave.frameLow l+24*j+8 := LowerSave.stored_limb h.layerBound n (by decide : 1<3)
    have c : (savedCoeffSlot l j+16#64).toNat = LowerSave.frameLow l+24*j+16 := LowerSave.stored_limb h.layerBound n (by decide : 2<3)
    have old := stored j hj
    have keep (q : Word) (hq : 362656 ≤ q.toNat) : t.getMem q = s.getMem q :=
      (tm q (by rw [ne_eq,BitVec.toNat_eq];change ¬_ = 362048;omega)).trans (congrFun vm q)
    exact ⟨(keep _ (by unfold LowerSave.frameLow at a;omega)).trans old.low,
      (keep _ (by unfold LowerSave.frameLow at b;omega)).trans old.mid,
      by rw [keep _ (by unfold LowerSave.frameLow at c;omega)];exact old.high⟩
  obtain ⟨w,hw,cw⟩ := cache_records (n:=co.length) h.layerBound lim store' ct (by simp)
  have reg (r : Reg) (hr : r ∈ GroupRegs) : w.getReg r = s.getReg r :=
    (cw.regs r (by cases r <;> simp_all [GroupRegs])).trans
      ((tr r (by cases r <;> simp_all [GroupRegs])).trans (vr r (by cases r <;> simp_all [GroupRegs])))
  obtain ⟨u,hu,pc,ur,um⟩ := cache_gate h.layerBound h.groupBound (cw.pc.trans (if_pos rfl))
    ((reg _ (by decide)).trans h.total) ((reg _ (by decide)).trans h.first)
  have data : LeafHorner.CoeffAt u co := ⟨⟨by rw [len];exact fit.2.2.2.2.2.2.1,lim⟩,bounded,
    fun j hj => by
      have x := cw.copied j hj
      exact ⟨(congrFun um _).trans x.low,(congrFun um _).trans x.mid,
        (congrArg BitVec.toNat (congrFun um _)).trans x.high⟩⟩
  have chunk : u.getReg .x18 = BitVec.ofNat 64 (grpLeaves l g) :=
    (ur _ (by simp)).trans ((cw.regs _ (by decide)).trans ((tr _ (by decide)).trans sz))
  have post : CoeffReady s u l g fp co :=
    ⟨pc,len,(congrFun um _).trans cw.count,data,fun r hr => (ur r (by simp)).trans (reg r hr),chunk,?_⟩
  · exact (Within.prefix_steps (((hv.trans hc).trans hw).trans hu) (Within.ret co post) (e:=257)
      (by omega) (by omega)).weaken (by decide) (fun _ _ z => z)
  · intro q hq
    have neq : q ≠ 362048 := by rw [ne_eq,BitVec.toNat_eq];change ¬_ = 362048;obtain ⟨a,_⟩ := hq;omega
    exact (congrFun um q).trans ((cw.frame q (by obtain ⟨a,_⟩ := hq;omega)).trans ((tm q neq).trans (congrFun vm q)))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves)
open LowerLeaf (slot_nat cut_layout)
open LowerSave (siblingSlot)
open KeyRoot (Within)
open S2795.Scheme (seqM)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure RowLoop (o s : MachineState) (p : Pos) (l i j : ℕ) (fp : Word)
    (co ds : List ℕ) (saved : Contest.Saved) (xs : List Leaf) : Prop where
  room : 1890368 ≤ (adjusted fp).toNat-1056
  jBound : j ≤ N l
  before : i ≤ j
  pc : s.pc = if i = j then 0x24a8 else 0x25a8
  input : i < j → RowInput s p l i fp
  stop : s.getReg .x27 = rowSlot j
  coeff : LeafHorner.CoeffAt s co
  count : s.getMem 362048 = BitVec.ofNat 64 co.length
  tables : Meta .signer s p l
  digits : LowerLeaf.Digits s l ds
  sibling : (⟨s.getMem (siblingSlot l),s.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds saved.leaf.node
  n : xs.length = i
  values : ∀ k < i, RowValue s k (xs.getD k default).node
  stable : ∀ r ∈ LoopRegs, s.getReg r = o.getReg r
  frame : ∀ q : Word, (q.toNat < 339552 ∨ 339552+16*i ≤ q.toNat) →
    (q.toNat < fp.toNat-1200 ∨ fp.toNat-144 ≤ q.toNat) →
    (q.toNat < 1887488+24*LowerLeaf.layerOff l ∨ 1887488+24*(LowerLeaf.layerOff l+L l) ≤ q.toNat) → s.getMem q = o.getMem q
  cuts : HT.leaf p l < i → ∀ c < L l, NodeAt s (LowerLeaf.cutAt l c) ((xs.getD (HT.leaf p l) default).chains.getD c default).cut

theorem row_loop_step {o s : MachineState} {p : Pos} {l i j : ℕ} {fp : Word}
    {co ds : List ℕ} {saved : Contest.Saved} {xs : List Leaf}
    (h : RowLoop o s p l i j fp co ds saved xs) (hi : i < j) :
    Within signImage s (rowProgram p l i co ds saved) 400017
      (fun u x => RowLoop o u p l (i+1) j fp co ds saved (xs++[x])) := by
  let a := h.input hi
  have ha := (execute_row a (h.pc.trans (if_neg hi.ne)) hi h.jBound h.stop h.sibling h.coeff h.count h.tables h.digits h.room)
  refine ha.weaken le_rfl ?_
  intro u x out
  have hl : l < 3 := a.layerBound
  have hl' : l < 4 := by omega
  have far : 1890368 ≤ fp.toNat-1200 := by
    have aa := h.room
    rw [adjusted,slot_nat a.room (by decide)] at aa
    omega
  have high := a.room.high
  have ub := Universal.leaf_limit hl'
  have ib : i < 992 := by have := h.jBound;omega
  have limit : 1887488+24*(LowerLeaf.layerOff l+L l) ≤ 1890368 := by interval_cases l <;> decide
  have ext (q : Word) (qrow : q.toNat < 339552 ∨ 339552+16*(i+1) ≤ q.toNat)
      (qstk : q.toNat < fp.toNat-1200 ∨ fp.toNat-144 ≤ q.toNat)
      (qc : q.toNat < 1887488+24*LowerLeaf.layerOff l ∨ 1887488+24*(LowerLeaf.layerOff l+L l) ≤ q.toNat) :
      u.getMem q = s.getMem q := out.memory q (by omega) qstk (Or.inr qc)
  have low (q : Word) (hq : 355424 ≤ q.toNat ∧ q.toNat < 1887488) : u.getMem q = s.getMem q :=
    ext q (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have highMem (q : Word) (hq : 16773304 ≤ q.toNat) : u.getMem q = s.getMem q :=
    ext q (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  have tab : Meta .signer u p l := by
    constructor
    · rw [highMem _ (by rw [LowerLeaf.count_addr hl'];omega)]
      exact h.tables.len
    · rw [highMem _ (by rw [LowerLeaf.width_addr hl'];omega)]
      exact h.tables.width
    · rw [low _ (by rw [LowerLeaf.tree_addr hl'];omega)]
      exact h.tables.tree
  have coAt : LeafHorner.CoeffAt u co := by
    refine ⟨h.coeff.length,h.coeff.bounded,?_⟩
    intro c hc
    have bound := hc.trans_le h.coeff.length.2
    have val := h.coeff.data c hc
    exact ⟨(low _ (by rw [LeafHorner.coeff_addr bound];omega)).trans val.low,
      (low _ (by rw [LeafHorner.coeff_mid bound];omega)).trans val.mid,
      by rw [low _ (by rw [LeafHorner.coeff_high bound];omega)];exact val.high⟩
  have dsAt : LowerLeaf.Digits u l ds := by
    refine ⟨h.digits.size,h.digits.bound,?_,?_⟩
    · intro c hc
      have a := (LowerLeaf.length_limit hl').2
      exact (low _ (by rw [LowerLeaf.digitsAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).trans (h.digits.data c hc)
    · rw [highMem _ (by rw [LowerLeaf.cut_offset_addr hl'];omega)]
      exact h.digits.offset
  have idx (k : ℕ) (hk : k < i) (q : Word)
      (hq : 339552+16*k ≤ q.toNat ∧ q.toNat ≤ 339552+16*k+8) : u.getMem q = s.getMem q :=
    out.memory q (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (Or.inl (by omega)))
  refine ⟨h.room,h.jBound,by omega,out.pc,?_,(out.regs _ (by decide)).trans h.stop,coAt,
    (low _ (by decide)).trans h.count,tab,dsAt,?_,by simp [h.n],?_,
    fun rr hr => (out.regs rr hr).trans (h.stable rr hr),fun q q1 q2 q3 => (ext q q1 q2 q3).trans (h.frame q (by omega) q2 q3),?_⟩
  · intro next
    have ptr : u.getMem (back fp 112) = s.getMem (back fp 112) :=
      ext _ (Or.inr (by rw [slot_nat a.room (by decide)];omega))
        (Or.inr (by rw [slot_nat a.room (by decide)];omega)) (Or.inr (by rw [slot_nat a.room (by decide)];omega))
    have pnat : (LowerSave.leafIndexSlot l).toNat = 362016+8*l := by interval_cases l <;> decide
    exact ⟨hl,next.trans_le h.jBound,a.room,a.calleeRoom,(out.regs _ (by decide)).trans a.stack,
      (out.regs _ (by decide)).trans a.frame,(out.regs _ (by decide)).trans a.layer,out.index,
      (out.regs _ (by decide)).trans a.target,out.dst,(out.regs _ (by decide)).trans a.testSibling,
      (out.regs _ (by decide)).trans a.sibling,(out.regs _ (by decide)).trans a.testLayer,ptr.trans a.targetPtr,
      (low _ (by rw [pnat];omega)).trans a.targetMem⟩
  · have a0 : (siblingSlot l).toNat = 364464+16*l := by interval_cases l <;> decide
    have a1 : (siblingSlot l+8#64).toNat = 364464+16*l+8 := by interval_cases l <;> decide
    rw [low _ (by omega),low _ (by omega)]
    exact h.sibling
  · intro k hk
    by_cases eq : k=i
    · subst k
      rw [← h.n,LeafBuild.snoc_last]
      simpa only [h.n] using out.value
    · have lt : k < i := by omega
      have kb : k ≤ 992 := by omega
      rw [RowValue,idx k lt _ (by rw [row_nat kb];omega),idx k lt _ (by rw [row_mid kb];omega),
        LeafBuild.append_prev _ _ _ _ (by rw [h.n];exact lt)]
      exact h.values _ lt
  · intro hi' c hc
    by_cases eq : HT.leaf p l = i
    · rw [eq,← h.n,LeafBuild.snoc_last]
      have keep : pickedKeep p l i = true := by simp [pickedKeep,eq]
      exact out.cuts keep c hc
    · have lt : HT.leaf p l < i := by omega
      have no : pickedKeep p l i = false := by simp [pickedKeep,Ne.symm eq]
      have ⟨a,b,d⟩ := cut_layout hl hc
      have keep (q : Word) (hq : 1887488 ≤ q.toNat ∧ q.toNat < 1890368) : u.getMem q = s.getMem q :=
        out.memory q (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl no)
      rw [NodeAt,keep _ (by omega),keep _ (by omega),keep _ (by omega),
        LeafBuild.append_prev _ _ _ _ (by rw [h.n];exact lt)]
      exact h.cuts lt c hc

theorem row_loop {o s : MachineState} {p : Pos} {l g j n : ℕ} {fp : Word}
    {co ds : List ℕ} {saved : Contest.Saved} {xs : List Leaf}
    (h : RowLoop o s p l (12*g+j) (12*g+grpLeaves l g) fp co ds saved xs)
    (bound : j+n ≤ grpLeaves l g) :
    Within signImage s (seqM (fun k => residueRow p l g k co ds saved) n j) (400017*n)
      (fun u ys => ys.length = n ∧
        RowLoop o u p l (12*g+(j+n)) (12*g+grpLeaves l g) fp co ds saved (xs++ys)) := by
  refine seqRows (R:=fun k ys u => RowLoop o u p l (12*g+k) (12*g+grpLeaves l g) fp co ds saved ys) h bound ?_
  intro u k ys hk state
  have run := row_loop_step state (by omega)
  have ideal : residueRow p l g k co ds saved = rowProgram p l (12*g+k) co ds saved := by
    unfold residueRow rowProgram pickedKeep
    by_cases e : 12*g+k = HT.leaf p l <;> simp [e]
  rw [ideal,show 12*g+(k+1) = 12*g+k+1 by omega]
  exact run

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves grpCoefs)
open LowerSave (leafIndexSlot siblingSlot savedCoeffSlot)
open LowerLeaf (slot_nat slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 35 instructions, 41 ordinary cycles. -/
def lowerSetCode : List (BitVec 32) := [
  0x00351513#32, 0x000585b7#32, 0x62058593#32, 0x00a585b3#32, 0xf8b43823#32,
  0x0005ba83#32, 0x00fff5b7#32, 0x17858593#32, 0x00a58533#32, 0x00053b83#32,
  0xaaaab537#32, 0xaab5051b#32, 0x02051593#32, 0x00b50533#32, 0xf8a43023#32,
  0x02aab533#32, 0x00355513#32, 0xf6a43c23#32, 0x00449c93#32, 0x00059537#32,
  0xfb050513#32, 0x01950cb3#32, 0x25800513#32, 0x02a48533#32, 0x000595b7#32,
  0x8a058593#32, 0x00a58533#32, 0xf6a43823#32, 0x00053a37#32, 0xe60a0a13#32,
  0x00200d13#32, 0x00100c13#32, 0x000b8b13#32, 0xf9743423#32, 0x0180006f#32]

shrincs_block lowerSetRun := symRun {noAlias := true} lowerSetCode 0x241c#64 35

theorem lowerSet_at : CodeAt signImage 0x241c#64 lowerSetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure OpenInput (s : MachineState) (p : Pos) (l : ℕ) (fp : Word) : Prop where
  pc : s.pc = 0x23d8
  stack : s.getReg .x2 = fp
  room : LowerLeaf.Room fp
  calleeRoom : LowerLeaf.Room (adjusted fp)
  layerBound : l < 3
  arg : s.getReg .x10 = BitVec.ofNat 64 l
  index : s.getMem (leafIndexSlot l) = BitVec.ofNat 64 (HT.leaf p l)
  count : s.getMem (Universal.totalSlot l) = BitVec.ofNat 64 (N l)

structure Opened (s u : MachineState) (p : Pos) (l : ℕ) (fp : Word) : Prop where
  group : GroupInput u p l 0 fp
  base : u.getReg .x20 = rowSlot 0
  target : u.getReg .x21 = BitVec.ofNat 64 (HT.leaf p l)
  test : u.getReg .x24 = 1
  sibling : u.getReg .x25 = siblingSlot l
  targetPtr : u.getMem (back fp 112) = leafIndexSlot l
  storedPtr : u.getMem (back fp 144) = savedCoeffSlot l 0
  lenSlot : u.getMem (back fp 120) = BitVec.ofNat 64 (N l)
  save : Saved s u fp
  frame : ∀ q : Word, q.toNat < fp.toNat-144 ∨ fp.toNat ≤ q.toNat → u.getMem q = s.getMem q

def initialized (s : MachineState) := lowerSetRun.res.toState (push s)

theorem open_groups {s : MachineState} {p : Pos} {l : ℕ} {fp : Word}
    (h : OpenInput s p l fp) :
    ∃ u, Steps signImage s 52 58 u ∧ Opened s u p l fp := by
  obtain ⟨sh,pc,stk,frame,layer,zero,sv,rg,mv⟩ := stack_push h.room h.stack h.pc
  let t := push s
  let u := initialized s
  have hl := h.layerBound
  have low := h.room.chainLow
  have high := h.room.high
  have a : t.getReg .x10 = BitVec.ofNat 64 l := (rg _ (by decide)).trans h.arg
  have lay : t.getReg .x9 = BitVec.ofNat 64 l := layer.trans h.arg
  have fr : t.getReg .x8 = fp := frame
  have shft : BitVec.ofNat 64 l <<< ((3#64).toNat%64) = BitVec.ofNat 64 (8*l) := LowerLeaf.digit_index l
  have ip : (leafIndexSlot l).toNat = 362016+8*l := by interval_cases l <;> decide
  have ip' : BitVec.ofNat 64 (8*l)+362016#64 = leafIndexSlot l := by interval_cases l <;> decide
  have np : (Universal.totalSlot l).toNat = 16773496+8*l := by interval_cases l <;> decide
  have np' : BitVec.ofNat 64 (8*l)+16773496#64 = Universal.totalSlot l := by interval_cases l <;> decide
  have i : t.getMem (leafIndexSlot l) = BitVec.ofNat 64 (HT.leaf p l) := (mv _ (Or.inl (by omega))).trans h.index
  have n : t.getMem (Universal.totalSlot l) = BitVec.ofNat 64 (N l) := (mv _ (Or.inr (by omega))).trans h.count
  have ob : lowerSetRun.res.obligs t := by
    simp only [Result.obligs,lowerSetRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,fr,a,shft,ip',np',
      show (0#64) = (0:Word) from rfl,add_zero]
    have no (q : Word) (hq : q.toNat < fp.toNat-112 ∨ fp.toNat-112 < q.toNat) :
        q ≠ fp+18446744073709551504#64 := by
      change q ≠ back fp 112
      rw [ne_eq,BitVec.toNat_eq,slot_nat h.room (by decide)]
      omega
    exact ⟨slot_access h.room (d:=120) (by decide) (by decide) (by decide),
      slot_access h.room (d:=144) (by decide) (by decide) (by decide),
      slot_access h.room (d:=136) (by decide) (by decide) (by decide),
      slot_access h.room (d:=128) (by decide) (by decide) (by decide),
      no _ (Or.inr (by omega)),by interval_cases l <;> decide,
      no _ (Or.inl (by omega)),by interval_cases l <;> decide,
      slot_access h.room (d:=112) (by decide) (by decide) (by decide)⟩
  have hu : Steps signImage t 35 41 u := symRun_sound lowerSetRun lowerSet_at t pc ob
  have k : rv64_mulhu (BitVec.ofNat 64 (HT.leaf p l)) 12297829382473034411#64 >>> ((3#64).toNat%64) =
      BitVec.ofNat 64 (sibIndex p l/12) := by
    change rv64_mulhu (BitVec.ofNat 64 (HT.leaf p l)) 12297829382473034411#64 >>> (3:ℕ) = _
    rw [LowerArithmetic.native_group_index (LowerLeaf.leaf_bound hl),sibIndex,LowerArithmetic.same_sibling_group]
  have ptr : BitVec.ofNat 64 l *600#64+362656#64 = savedCoeffSlot l 0 := by interval_cases l <;> decide
  have mem (q : Word) : u.getMem q =
      if q = back fp 120 then BitVec.ofNat 64 (N l) else
      if q = back fp 144 then savedCoeffSlot l 0 else
      if q = back fp 136 then BitVec.ofNat 64 (sibIndex p l/12) else
      if q = back fp 128 then 12297829382473034411#64 else
      if q = back fp 112 then leafIndexSlot l else t.getMem q := by
    dsimp only [u,initialized]
    rw [Result.toState,SymState.toState_getMem]
    simp only [lowerSetRun.res,memEval,Addr.eval,E.eval,BinOp.eval,show push s = t from rfl,fr,a,lay,shft,ip',np',i,n,
      k,ptr,back]
    rfl
  have memOutside (q : Word) (hq : q.toNat < fp.toNat-144 ∨ fp.toNat-104 ≤ q.toNat) :
      u.getMem q = t.getMem q := by
    have ne (d : ℕ) (hd : 112 ≤ d ∧ d ≤ 144) : q ≠ back fp d := by
      rw [ne_eq,BitVec.toNat_eq,slot_nat h.room (by omega)]
      omega
    rw [mem]
    repeat' rw [if_neg (ne _ (by decide))]
  have neq (d e : ℕ) (hd : d ≤ 144) (he : e ≤ 144) (hn : d ≠ e) : back fp d ≠ back fp e := by
    rw [ne_eq,BitVec.toNat_eq,slot_nat h.room (by omega),slot_nat h.room (by omega)]
    omega
  have gp : 0<nGrps l := by interval_cases l <;> decide
  have g : GroupInput u p l 0 fp := by
    refine ⟨rfl,hl,gp,h.room,stk,frame,lay,zero,rfl,?_,?_,?_,?_⟩
    · simp only [u,initialized,Result.toState,SymState.toState_getReg,lowerSetRun.res,RegFile.get,E.eval,BinOp.eval,show push s = t from rfl,a,shft,np',n]
      rfl
    · simp only [u,initialized,Result.toState,SymState.toState_getReg,lowerSetRun.res,RegFile.get,E.eval,BinOp.eval,show push s = t from rfl,a,shft,np',n]
    · rw [mem]
      repeat' first | rw [if_pos rfl] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))]
    · rw [mem]
      repeat' first | rw [if_pos rfl] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))]
  refine ⟨u,sh.trans hu,g,rfl,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [u,initialized,Result.toState,SymState.toState_getReg,lowerSetRun.res,RegFile.get,E.eval,BinOp.eval,show push s = t from rfl,a,shft,ip',i]
  · simp only [u,initialized,Result.toState,SymState.toState_getReg,lowerSetRun.res,RegFile.get,E.eval,BinOp.eval,show push s = t from rfl,lay]
    interval_cases l <;> decide
  · rw [mem]
    repeat' first | rw [if_pos rfl] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))]
  · rw [mem]
    repeat' first | rw [if_pos rfl] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))]
  · rw [mem,if_pos rfl]
  · intro rr hr
    have b : BuildFrame.saveOffset rr ≤ 104 := by cases rr <;> decide
    exact (memOutside _ (Or.inr (by rw [slot_nat h.room (by omega)];omega))).trans (sv rr hr)
  · intro q hq
    exact (memOutside q (by omega)).trans (mv q (by omega))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves grpCoefs P_F)
open LowerSave (storedAt savedCoeffSlot siblingSlot leafIndexSlot)
open KeyRoot (Within)
open S2795.Scheme (seqM)
open LowerLeaf (slot_nat cut_layout)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def GroupOutside (l i : ℕ) (fp q : Word) :=
  (q.toNat < 339552 ∨ 339552+16*i ≤ q.toNat) ∧
  (q.toNat < fp.toNat-1200 ∨ fp.toNat-144 ≤ q.toNat) ∧
  (q.toNat < 1887488+24*LowerLeaf.layerOff l ∨ 1887488+24*(LowerLeaf.layerOff l+L l) ≤ q.toNat) ∧
  (q.toNat < 362048 ∨ 362656 ≤ q.toNat)

structure GroupEnv (o s : MachineState) (seed : Seed) (p : Pos) (l g : ℕ) (fp : Word)
    (ds : List ℕ) (saved : Contest.Saved) (xs : List Leaf) : Prop where
  layerBound : l < 3
  groupBound : g ≤ nGrps l
  pc : s.pc = if g = nGrps l then 0x25d4 else 0x24bc
  active : g < nGrps l → GroupInput s p l g fp
  room : LowerLeaf.Room fp
  adjustedRoom : LowerLeaf.Room (adjusted fp)
  digitRoom : 1890368 ≤ (adjusted fp).toNat-1056
  stack : s.getReg .x2 = adjusted fp
  fpreg : s.getReg .x8 = fp
  base : s.getReg .x20 = rowSlot (12*g)
  target : s.getReg .x21 = BitVec.ofNat 64 (HT.leaf p l)
  test : s.getReg .x24 = 1
  siblingPtr : s.getReg .x25 = siblingSlot l
  digitPtr : s.getMem (back fp 112) = leafIndexSlot l
  storedPtr : s.getMem (back fp 144) = savedCoeffSlot l 0
  count : s.getMem (back fp 120) = BitVec.ofNat 64 (N l)
  targetMem : s.getMem (leafIndexSlot l) = BitVec.ofNat 64 (HT.leaf p l)
  digits : LowerLeaf.Digits s l ds
  stored : storedAt s l saved.co saved.co.length
  sibling : (⟨s.getMem (siblingSlot l),s.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds saved.leaf.node
  coeffLen : saved.co.length = grpCoefs l (sibIndex p l/12)
  coeffBound : ∀ j < saved.co.length, saved.co.getD j 0 < P_F
  sources : Sources s seed p l
  tables : Meta .signer s p l
  number : xs.length = min (12*g) (N l)
  values : ∀ i < xs.length, RowValue s i (xs.getD i default).node
  frame : ∀ q : Word, GroupOutside l xs.length fp q → s.getMem q = o.getMem q
  cuts : HT.leaf p l < xs.length → ∀ c < L l,
    NodeAt s (LowerLeaf.cutAt l c) ((xs.getD (HT.leaf p l) default).chains.getD c default).cut

theorem coefficient_group {o s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word} {ds : List ℕ}
    {saved : Contest.Saved} {xs : List Leaf} (h : GroupEnv o s seed p l g fp ds saved xs)
    (hg : g < nGrps l) :
    let fee := if sibIndex p l/12 = g then 257 else 124017
    Within signImage s (residueCoefficients seed p l g saved) fee (fun u co => CoeffReady s u l g fp co) := by
  unfold residueCoefficients
  by_cases e : sibIndex p l/12 = g
  · rw [if_pos e,if_pos e]
    exact get_saved (h.active hg) e.symm h.storedPtr h.stored (by simpa only [e] using h.coeffLen) h.coeffBound
  · rw [if_neg e,if_neg e]
    exact get_fresh (h.active hg) h.sources h.adjustedRoom.toCoeffRoom (Ne.symm e)

theorem group_to_rows {o s u : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word} {co ds : List ℕ}
    {saved : Contest.Saved} {xs : List Leaf} (h : GroupEnv o s seed p l g fp ds saved xs)
    (hg : g < nGrps l) (c : CoeffReady s u l g fp co) :
    ∃ v, Steps signImage u 7 7 v ∧ RowLoop v v p l (12*g) (12*g+grpLeaves l g) fp co ds saved xs ∧
      RegsPreserved [.x10,.x18,.x23,.x27] u v ∧ v.mem = u.mem := by
  let a := h.active hg
  have hl := h.layerBound
  have hc := LowerArithmetic.group_nonempty hl hg
  have jt : 12*g+grpLeaves l g ≤ N l := by rw [LowerArithmetic.group_interval hl hg];exact Nat.min_le_right _ _
  have bound := Universal.leaf_limit (by omega : l<4)
  have num : xs.length = 12*g := by rw [h.number,min_eq_left (by omega)]
  obtain ⟨v,hv,vpc,idx,dst,stop,rr,rm⟩ := init_rows hl hg c.pc c.chunk
    ((c.regs _ (by decide)).trans a.first) ((c.regs _ (by decide)).trans h.base)
  have ext (q : Word) (hq : CoeffOutside fp q) : v.getMem q = s.getMem q :=
    (congrFun rm q).trans (c.frame q hq)
  have rg (r : Reg) (hr : r ∈ GroupRegs) (hn : r ∉ [.x10,.x18,.x23,.x27]) :
      v.getReg r = s.getReg r := (rr r hn).trans (c.regs r hr)
  have far := h.room.chainLow
  have high := h.room.high
  have mem (q : Word) (hq : q.toNat < 362048 ∨ 362656 ≤ q.toNat)
      (hs : q.toNat < fp.toNat-704 ∨ fp.toNat-144 ≤ q.toNat) : v.getMem q = s.getMem q := ext q ⟨hq,hs⟩
  have tab : Meta .signer v p l := by
    constructor
    · rw [mem _ (Or.inr (by rw [LowerLeaf.count_addr (by omega)];omega))
        (Or.inr (by rw [LowerLeaf.count_addr (by omega)];omega))]
      exact h.tables.len
    · rw [mem _ (Or.inr (by rw [LowerLeaf.width_addr (by omega)];omega))
        (Or.inr (by rw [LowerLeaf.width_addr (by omega)];omega))]
      exact h.tables.width
    · rw [mem _ (Or.inr (by rw [LowerLeaf.tree_addr (by omega)];omega))
        (Or.inl (by rw [LowerLeaf.tree_addr (by omega)];omega))]
      exact h.tables.tree
  have digits : LowerLeaf.Digits v l ds := by
    refine ⟨h.digits.size,h.digits.bound,?_,?_⟩
    · intro j hj
      have a := (LowerLeaf.length_limit (by omega : l<4)).2
      have far := h.digitRoom
      rw [adjusted,slot_nat h.room (by decide)] at far
      have addr : (LowerLeaf.digitsAt j).toNat = 1887312+8*j := by
        rw [LowerLeaf.digitsAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact (mem _ (Or.inr (by omega)) (Or.inl (by omega))).trans (h.digits.data j hj)
    · exact (mem _ (Or.inr (by rw [LowerLeaf.cut_offset_addr (by omega)];omega))
        (Or.inr (by rw [LowerLeaf.cut_offset_addr (by omega)];omega))).trans h.digits.offset
  have sibling : (⟨v.getMem (siblingSlot l),v.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds saved.leaf.node := by
    have d0 : (siblingSlot l).toNat = 364464+16*l := by interval_cases l <;> decide
    have d1 : (siblingSlot l+8#64).toNat = 364472+16*l := by interval_cases l <;> decide
    rw [mem _ (Or.inr (by omega)) (Or.inl (by omega)),mem _ (Or.inr (by omega)) (Or.inl (by omega))]
    exact h.sibling
  refine ⟨v,hv,⟨h.digitRoom,jt,by omega,?_,?_,stop,c.data.keep rm,(congrFun rm _).trans c.count,
    tab,digits,sibling,num,?_,fun _ _ => rfl,fun _ _ _ _ => rfl,?_⟩,rr,rm⟩
  · rw [if_neg (by omega)]
    exact vpc
  · intro ini
    have laddr : (leafIndexSlot l).toNat = 362016+8*l := by interval_cases l <;> decide
    exact ⟨hl,ini.trans_le jt,h.room,h.adjustedRoom,
      (rg _ (by decide) (by decide)).trans h.stack,(rg _ (by decide) (by decide)).trans h.fpreg,
      (rg _ (by decide) (by decide)).trans a.layer,idx,(rg _ (by decide) (by decide)).trans h.target,dst,
      (rg _ (by decide) (by decide)).trans h.test,(rg _ (by decide) (by decide)).trans h.siblingPtr,
      (rg _ (by decide) (by decide)).trans a.layerTest,
      (mem _ (Or.inr (by rw [slot_nat h.room (by decide)];omega))
        (Or.inr (by rw [slot_nat h.room (by decide)];omega))).trans h.digitPtr,
      (mem _ (Or.inl (by omega)) (Or.inl (by omega))).trans h.targetMem⟩
  · intro k hk
    have kb : k ≤ 992 := by omega
    rw [RowValue,mem _ (Or.inl (by rw [row_nat kb];omega)) (Or.inl (by rw [row_nat kb];omega)),
      mem _ (Or.inl (by rw [row_mid kb];omega)) (Or.inl (by rw [row_mid kb];omega))]
    exact h.values k (by omega)
  · intro ih c hc
    have ⟨a,b,d⟩ := cut_layout hl hc
    have dr := h.digitRoom
    rw [adjusted,slot_nat h.room (by decide)] at dr
    have lim : 1887488+24*(LowerLeaf.layerOff l+L l) ≤ 1890368 := by interval_cases l <;> decide
    rw [NodeAt,mem _ (Or.inr (by omega)) (Or.inl (by omega)),
      mem _ (Or.inr (by omega)) (Or.inl (by omega)),mem _ (Or.inr (by omega)) (Or.inl (by omega))]
    exact h.cuts (by omega) c hc

def groupCost (p : Pos) (l g : ℕ) :=
  (if sibIndex p l/12 = g then 257 else 124017) + (7+400017*grpLeaves l g+5)

theorem one_group {o s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word} {ds : List ℕ}
    {saved : Contest.Saved} {xs : List Leaf} (h : GroupEnv o s seed p l g fp ds saved xs)
    (hg : g < nGrps l) :
    Within signImage s (residueGroup seed p l g ds saved) (groupCost p l g)
      (fun u out => out.length = grpLeaves l g ∧ GroupEnv o u seed p l (g+1) fp ds saved (xs++out)) := by
  let j := 12*g+grpLeaves l g
  let A := h.active hg
  have hl := h.layerBound
  have hl' : l < 4 := by omega
  have bound : N l ≤ 992 := Universal.leaf_limit hl'
  have jt : j ≤ N l := by dsimp only [j];rw [LowerArithmetic.group_interval hl hg];exact Nat.min_le_right _ _
  have orig := (Universal.group_math hl' hg).1
  have final : j = min (12*(g+1)) (N l) := LowerArithmetic.group_interval hl hg
  have lowfp := h.room.chainLow
  have highfp := h.room.high
  have far : 1890368 ≤ fp.toNat-1200 := by
    have e := h.digitRoom
    rw [adjusted,slot_nat h.room (by decide)] at e
    omega
  have limit : 1887488+24*(LowerLeaf.layerOff l+L l) ≤ 1890368 := by interval_cases l <;> decide
  unfold residueGroup groupCost
  refine (coefficient_group h hg).bind (e:=7+400017*grpLeaves l g+5) ?_
  intro u co c
  obtain ⟨v,hv,rv,pr,pm⟩ := group_to_rows h hg c
  have rows := row_loop (j:=0) (n:=grpLeaves l g) (by simpa only [Nat.add_zero] using rv) (by simp)
  have loop : Within signImage u
      (seqM (fun k => residueRow p l g k co ds saved) (grpLeaves l g) 0)
      (7+400017*grpLeaves l g)
      (fun w out => out.length = grpLeaves l g ∧ RowLoop v w p l j j fp co ds saved (xs++out)) := by
    simpa only [Nat.zero_add] using Within.prefix_steps hv rows (e:=7) le_rfl le_rfl
  refine loop.suffix_steps (e:=5) ?_
  rintro w out ⟨olen,r⟩
  have same (rr : Reg) (hr : rr ∈ LoopRegs) (hc : rr ∈ GroupRegs)
      (he : rr ∉ [.x10,.x18,.x23,.x27]) : w.getReg rr = s.getReg rr :=
    (r.stable rr hr).trans ((pr rr he).trans (c.regs rr hc))
  have preserve (q : Word) (hq : GroupOutside l j fp q) : w.getMem q = s.getMem q := by
    exact (r.frame q hq.1 hq.2.1 hq.2.2.1).trans
      ((congrFun pm q).trans (c.frame q ⟨hq.2.2.2,by have := hq.2.1;omega⟩))
  have pp : w.getMem (back fp 120) = BitVec.ofNat 64 (N l) :=
    (preserve _ ⟨Or.inr (by rw [slot_nat h.room (by decide)];omega),Or.inr (by rw [slot_nat h.room (by decide)];omega),
      Or.inr (by rw [slot_nat h.room (by decide)];omega),Or.inr (by rw [slot_nat h.room (by decide)];omega)⟩).trans h.count
  have wb : BumpInput w l g fp :=
    ⟨r.pc.trans (if_pos rfl),h.room,(same _ (by decide) (by decide) (by decide)).trans h.fpreg,
      hl,hg,(same _ (by decide) (by decide) (by decide)).trans A.first,
      (same _ (by decide) (by decide) (by decide)).trans h.base,
      (same _ (by decide) (by decide) (by decide)).trans A.rest,pp⟩
  obtain ⟨t,ht,b⟩ := bump wb
  have d (q : Reg) (hq : q ∉ [.x19,.x20,.x22,.x23]) (h0 : q ∈ LoopRegs)
      (h1 : q ∈ GroupRegs) (h2 : q ∉ [.x10,.x18,.x23,.x27]) :
      t.getReg q = s.getReg q := (b.regs q hq).trans (same q h0 h1 h2)
  have outMem (q : Word) (hq : GroupOutside l j fp q) : t.getMem q = s.getMem q :=
    (congrFun b.mem q).trans (preserve q hq)
  have safe (q : Word) (hq : q.toNat < 339552 ∨ 355424 ≤ q.toNat)
      (hz : q.toNat < fp.toNat-1200 ∨ fp.toNat-144 ≤ q.toNat)
      (hx : q.toNat < 1887488+24*LowerLeaf.layerOff l ∨ 1887488+24*(LowerLeaf.layerOff l+L l) ≤ q.toNat)
      (hy : q.toNat < 362048 ∨ 362656 ≤ q.toNat) : t.getMem q = s.getMem q :=
    outMem q ⟨by omega,hz,hx,hy⟩
  have fixed (e : ℕ) (he : e ≤ 144) : t.getMem (back fp e) = s.getMem (back fp e) :=
    safe _ (Or.inr (by rw [slot_nat h.room (by omega)];omega))
      (Or.inr (by rw [slot_nat h.room (by omega)];omega))
      (Or.inr (by rw [slot_nat h.room (by omega)];omega))
      (Or.inr (by rw [slot_nat h.room (by omega)];omega))
  have countaddr : (Universal.totalSlot l).toNat = 16773496+8*l := by interval_cases l <;> decide
  have indexaddr : (leafIndexSlot l).toNat = 362016+8*l := by interval_cases l <;> decide
  have sameLow (q : Word) (hq : 355424 ≤ q.toNat ∧ q.toNat < 1887488)
      (hc : q.toNat < 362048 ∨ 362656 ≤ q.toNat) : t.getMem q = s.getMem q :=
    safe q (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hc
  have sameHigh (q : Word) (hq : 16773304 ≤ q.toNat) : t.getMem q = s.getMem q :=
    safe q (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  have stored' : storedAt t l saved.co saved.co.length := by
    intro k hk
    have lim := (Universal.group_math hl' (LowerSave.sibling_index_bound (p:=p) hl).2).2.2.2.2.2.2.2
    have kn : k < 25 := by rw [← h.coeffLen] at lim;omega
    have a := LowerSave.stored_zero hl kn
    have b : (savedCoeffSlot l k+8#64).toNat = LowerSave.frameLow l+24*k+8 := LowerSave.stored_limb hl kn (by decide : 1<3)
    have e : (savedCoeffSlot l k+16#64).toNat = LowerSave.frameLow l+24*k+16 := LowerSave.stored_limb hl kn (by decide : 2<3)
    have y := h.stored k hk
    unfold LowerSave.frameLow at a b e
    exact ⟨(sameLow _ (by omega) (Or.inr (by omega))).trans y.low,
      (sameLow _ (by omega) (Or.inr (by omega))).trans y.mid,
      by rw [sameLow _ (by omega) (Or.inr (by omega))];exact y.high⟩
  have vmem (q : Word) : t.getMem q = w.getMem q := congrFun b.mem q
  have vals : ∀ k < (xs++out).length, RowValue t k ((xs++out).getD k default).node := by
    intro k hk
    rw [RowValue,vmem,vmem]
    exact r.values k (by rw [r.n] at hk;exact hk)
  refine ⟨t,5,5,ht,le_rfl,le_rfl,olen,hl,by omega,b.pc,?_,h.room,h.adjustedRoom,h.digitRoom,
    (d _ (by decide) (by decide) (by decide) (by decide)).trans h.stack,
    (d _ (by decide) (by decide) (by decide) (by decide)).trans h.fpreg,b.dst,
    (d _ (by decide) (by decide) (by decide) (by decide)).trans h.target,
    (d _ (by decide) (by decide) (by decide) (by decide)).trans h.test,
    (d _ (by decide) (by decide) (by decide) (by decide)).trans h.siblingPtr,
    (fixed _ (by decide)).trans h.digitPtr,(fixed _ (by decide)).trans h.storedPtr,
    (fixed _ (by decide)).trans h.count,(sameLow _ (by omega) (Or.inl (by omega))).trans h.targetMem,
    ?_,stored',?_,h.coeffLen,h.coeffBound,?_,?_,r.n.trans final,vals,?_,?_⟩
  · intro next
    exact ⟨b.pc.trans (if_neg next.ne),hl,next,h.room,
      (d _ (by decide) (by decide) (by decide) (by decide)).trans h.stack,
      (d _ (by decide) (by decide) (by decide) (by decide)).trans h.fpreg,
      (d _ (by decide) (by decide) (by decide) (by decide)).trans A.layer,b.first,
      (d _ (by decide) (by decide) (by decide) (by decide)).trans A.layerTest,
      b.rest next,b.total,(fixed _ (by decide)).trans A.magic,(fixed _ (by decide)).trans A.targetGroup⟩
  · exact ⟨r.digits.size,r.digits.bound,fun k hk => (vmem _).trans (r.digits.data k hk),
      (vmem _).trans r.digits.offset⟩
  · have y := r.sibling
    simpa only [vmem] using y
  · have lo (q : Word) (hq : q.toNat < 339552) : t.getMem q = s.getMem q :=
      safe q (Or.inl hq) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    refine ⟨(lo _ (by decide)).trans h.sources.low,(lo _ (by decide)).trans h.sources.high,?_ ,
      (sameHigh _ (by omega)).trans h.sources.count⟩
    have ad : (Universal.treeSlot l).toNat = 364528+8*l := by interval_cases l <;> decide
    rw [sameLow _ (by rw [ad];omega) (Or.inr (by rw [ad];omega))]
    exact h.sources.tree
  · constructor <;> rw [vmem]
    · exact r.tables.len
    · exact r.tables.width
    · exact r.tables.tree
  · intro q hq
    have oldlen : xs.length ≤ j := by rw [h.number];omega
    rw [r.n] at hq
    exact (outMem q hq).trans (h.frame q ⟨by have := hq.1;omega,hq.2⟩)
  · intro hc k hk
    rw [NodeAt,vmem,vmem,vmem]
    exact r.cuts (by rwa [r.n] at hc) k hk

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves grpCoefs P_F)
open LowerSave (storedAt savedCoeffSlot siblingSlot leafIndexSlot)
open KeyRoot (Within)
open LowerLeaf (slot_nat cut_layout)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure Input (s : MachineState) (seed : Seed) (p : Pos) (l : ℕ) (fp : Word) (ds : List ℕ)
    (saved : Contest.Saved) : Prop where
  entry : OpenInput s p l fp
  room : 1890368 ≤ (adjusted fp).toNat-1056
  digits : LowerLeaf.Digits s l ds
  stored : storedAt s l saved.co saved.co.length
  sibling : (⟨s.getMem (siblingSlot l),s.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds saved.leaf.node
  coeffLen : saved.co.length = grpCoefs l (sibIndex p l/12)
  coeffBound : ∀ k < saved.co.length, saved.co.getD k 0 < P_F
  tables : Meta .signer s p l
  sources : Sources s seed p l

structure Returned (s u : MachineState) (p : Pos) (l : ℕ) (fp : Word) (xs : List Leaf) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  stack : u.getReg .x2 = fp
  regs : ∀ q ∈ FtsVerify.preserved, u.getReg q = s.getReg q
  length : xs.length = N l
  values : ∀ k < N l, RowValue u k (xs.getD k default).node
  cuts : ∀ k < L l, NodeAt u (LowerLeaf.cutAt l k)
    ((xs.getD (HT.leaf p l) default).chains.getD k default).cut
  frame : ∀ q : Word, (q.toNat < 339552 ∨ 339552+16*(N l) ≤ q.toNat) →
    (q.toNat < fp.toNat-1200 ∨ fp.toNat ≤ q.toNat) →
    (q.toNat < 1887488+24*LowerLeaf.layerOff l ∨ 1887488+24*(LowerLeaf.layerOff l+L l) ≤ q.toNat) →
    (q.toNat < 362048 ∨ 362656 ≤ q.toNat) → u.getMem q = s.getMem q

def makeCost (p : Pos) (l : ℕ) :=
  58+(((List.range' 0 (nGrps l)).map (groupCost p l)).sum)+15

theorem init_env {s u : MachineState} {seed : Seed} {p : Pos} {l : ℕ} {fp : Word} {ds : List ℕ}
    {saved : Contest.Saved} (h : Input s seed p l fp ds saved) (o : Opened s u p l fp) :
    GroupEnv u u seed p l 0 fp ds saved [] := by
  have hl := h.entry.layerBound
  have hl' : l < 4 := by omega
  have nt : 0 < nGrps l := o.group.groupBound
  have low : 1890368 ≤ fp.toNat-1200 := by
    have e := h.room
    rw [adjusted,slot_nat h.entry.room (by decide)] at e
    omega
  have high := h.entry.room.high
  have dsAt : LowerLeaf.Digits u l ds := by
    refine ⟨h.digits.size,h.digits.bound,?_,?_⟩
    · intro c hc
      have len := (LowerLeaf.length_limit hl').2
      exact (o.frame _ (Or.inl (by rw [LowerLeaf.digitsAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).trans
        (h.digits.data c hc)
    · exact (o.frame _ (Or.inr (by rw [LowerLeaf.cut_offset_addr hl'];omega))).trans h.digits.offset
  have tab : Meta .signer u p l := by
    constructor
    · rw [o.frame _ (Or.inr (by rw [LowerLeaf.count_addr hl'];omega))];exact h.tables.len
    · rw [o.frame _ (Or.inr (by rw [LowerLeaf.width_addr hl'];omega))];exact h.tables.width
    · rw [o.frame _ (Or.inl (by rw [LowerLeaf.tree_addr hl'];omega))];exact h.tables.tree
  have store : storedAt u l saved.co saved.co.length := by
    intro j hj
    have lim := (Universal.group_math hl' (LowerSave.sibling_index_bound (p:=p) hl).2).2.2.2.2.2.2.2
    have hj' : j < 25 := by rw [← h.coeffLen] at lim;omega
    have a := LowerSave.stored_zero hl hj'
    have b : (savedCoeffSlot l j+8#64).toNat = LowerSave.frameLow l+24*j+8 := LowerSave.stored_limb hl hj' (by decide : 1<3)
    have c : (savedCoeffSlot l j+16#64).toNat = LowerSave.frameLow l+24*j+16 := LowerSave.stored_limb hl hj' (by decide : 2<3)
    unfold LowerSave.frameLow at a b c
    have y := h.stored j hj
    exact ⟨(o.frame _ (Or.inl (by omega))).trans y.low,(o.frame _ (Or.inl (by omega))).trans y.mid,
      by rw [o.frame _ (Or.inl (by omega))];exact y.high⟩
  have sib : (⟨u.getMem (siblingSlot l),u.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds saved.leaf.node := by
    have a : (siblingSlot l).toNat = 364464+16*l := by interval_cases l <;> decide
    have b : (siblingSlot l+8#64).toNat = 364472+16*l := by interval_cases l <;> decide
    rw [o.frame _ (Or.inl (by omega)),o.frame _ (Or.inl (by omega))]
    exact h.sibling
  have src : Sources u seed p l := by
    have a : (Universal.totalSlot l).toNat = 16773496+8*l := by interval_cases l <;> decide
    refine ⟨(o.frame _ (Or.inl (by change 339536 < _;omega))).trans h.sources.low,
      (o.frame _ (Or.inl (by change 339544 < _;omega))).trans h.sources.high,?_ ,
      (o.frame _ (Or.inr (by omega))).trans h.sources.count⟩
    rw [o.frame _ (Or.inl (by change (BitVec.ofNat 64 (8*l)+trBase .signer).toNat < _;rw [LowerLeaf.tree_addr hl'];omega))]
    exact h.sources.tree
  have idx : (leafIndexSlot l).toNat = 362016+8*l := by interval_cases l <;> decide
  exact ⟨hl,nt.le,o.group.pc.trans (if_neg (by omega)).symm,fun _ => o.group,h.entry.room,h.entry.calleeRoom,
    h.room,o.group.stack,o.group.frame,o.base,o.target,o.test,o.sibling,o.targetPtr,o.storedPtr,o.lenSlot,
    (o.frame _ (Or.inl (by omega))).trans h.entry.index,dsAt,store,sib,h.coeffLen,h.coeffBound,
    src,tab,by simp,fun i z => (Nat.not_lt_zero i z).elim,fun _ _ => rfl,fun z _ _ => (Nat.not_lt_zero _ z).elim⟩

theorem make_leaves {s : MachineState} {seed : Seed} {p : Pos} {l : ℕ} {fp : Word} {ds : List ℕ} {saved : Contest.Saved}
    (h : Input s seed p l fp ds saved) :
    Within signImage s (remainingM seed p l ds saved) (makeCost p l) (fun u xs => Returned s u p l fp xs) := by
  have hl := h.entry.layerBound
  have bound := Universal.leaf_limit (by omega : l<4)
  obtain ⟨v,hv,o⟩ := open_groups h.entry
  have env := init_env h o
  have loop := run_remaining (R:=fun g xs u => GroupEnv v u seed p l g fp ds saved xs)
    (cost:=groupCost p l) hl env (fun _ _ _ hg z => one_group z hg)
  have run := Within.prefix_steps hv loop (e:=58) (by decide) le_rfl
  refine run.suffix_steps (e:=15) ?_
  rintro w xs ⟨len,z⟩
  have lo := h.entry.room.chainLow
  have cutmax : 1887488+24*(LowerLeaf.layerOff l+L l) ≤ 1890368 := by interval_cases l <;> decide
  have far : 1890368 ≤ fp.toNat-1200 := by
    have d := h.room
    rwa [adjusted,slot_nat h.entry.room (by decide),Nat.sub_sub] at d
  have saved : Saved s w fp := by
    intro rr hr
    have addr : (back fp (BuildFrame.saveOffset rr)).toNat = fp.toNat-BuildFrame.saveOffset rr :=
      slot_nat h.entry.room (by cases rr <;> decide)
    have bd : BuildFrame.saveOffset rr ≤ 104 := by cases rr <;> decide
    exact (z.frame _ ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩).trans (o.save rr hr)
  let u := pop w
  obtain ⟨hu,upc,sp,ur,um⟩ := stack_pop h.entry.room (z.pc.trans (if_pos rfl)) z.stack h.entry.stack saved
  have m (q : Word) : u.getMem q = w.getMem q := congrFun um q
  refine ⟨u,15,15,hu,le_rfl,le_rfl,upc,sp,ur,len,?_,?_,?_⟩
  · intro k hk
    rw [RowValue,m,m]
    exact z.values k (by omega)
  · intro k hk
    have pos : HT.leaf p l < N l := Nat.mod_lt _ (by interval_cases l <;> decide)
    rw [NodeAt,m,m,m]
    exact z.cuts (by omega) k hk
  · intro q q1 q2 q3 q4
    exact (m q).trans ((z.frame q ⟨by omega,by omega,q3,q4⟩).trans (o.frame q (by omega)))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf
open Contest Levels
open S2769 (nGrps grpLeaves)
set_option autoImplicit false

def groupFee (g k : ℕ) := if k = g then 257 else 124017

theorem group_fee_outside {start n k : ℕ} (h : k < start ∨ start+n ≤ k) :
    ((List.range' start n).map (fun g => groupFee g k)).sum = 124017*n := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.sum_cons,groupFee,if_neg (by omega),ih (by omega)]
    omega

theorem group_fee_inside {start n k : ℕ} (lo : start ≤ k) (hi : k < start+n) :
    ((List.range' start n).map (fun g => groupFee g k)).sum = 124017*(n-1)+257 := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.sum_cons]
    by_cases e : k = start
    · rw [groupFee,if_pos e,group_fee_outside (Or.inl (by omega))]
      omega
    · rw [groupFee,if_neg e,ih (by omega) (by omega)]
      omega

theorem group_cost_sum (p : Pos) (l start n : ℕ) :
    ((List.range' start n).map (groupCost p l)).sum =
      ((List.range' start n).map (fun g => groupFee g (sibIndex p l/12))).sum
      +400017*((List.range' start n).map (grpLeaves l)).sum+12*n := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ,List.map_cons,List.sum_cons,ih,groupCost,groupFee]
    omega

theorem make_cost_exact (p : Pos) {l : ℕ} (hl : l < 3) :
    makeCost p l = 73+400017*N l+12*nGrps l+124017*(nGrps l-1)+257 := by
  have g := (LowerSave.sibling_index_bound (p:=p) hl).2
  rw [makeCost,group_cost_sum,group_fee_inside (Nat.zero_le _) (by omega),← List.range_eq_range',
    LowerArithmetic.total_leaves hl]
  omega

theorem remaining_calls (p : Pos) {l : ℕ} (hl : l < 3) :
    makeCost p l = ([210018264, 406987584, 210018264] : List ℕ).getD l 0 := by
  rw [make_cost_exact p hl]
  interval_cases l <;> decide

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}

theorem clean_lookup {ids : List ℕ} (pc : s.pc = 0x4408) (row : s.getReg .x23 = rowAddr t 0)
    (id : s.getReg .x18 = addr g) (values : s.getReg .x30 = 3288464) (hg : g < 160000)
    (hv : SignerInsert.Value s g x) (h : BucketRow s t start (2^b)) (hb : b ≤ 10)
    (eq : k = start+x.toNat % 2^b) (chain : Chain s k ids) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = 0x4444 ∧ u.getReg .x22 = addr (headId ids) ∧
      u.getReg .x25 = addr (valueAt g) ∧ RegsPreserved [.x10,.x11,.x12,.x22,.x25] s u ∧
      u.mem = s.mem := by
  have room := h.limit
  have hk : k < 160000 := by have := Nat.mod_lt x.toNat (Nat.two_pow_pos b);omega
  have loc : s.getReg .x30 + ((s.getReg .x18 <<< 5) - (s.getReg .x18 <<< 3)) = addr (valueAt g) := by
    rw [id,values];exact low_addr hg
  have off : rowAddr t 0 + 96#64 = rowAddr t 12 := row_offset t 12
  have sz : rowAddr t 0 + 104#64 = rowAddr t 13 := row_offset t 13
  have ho : jCSlotRun.res.obligs s := by
    simp only [Result.obligs,jCSlotRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,row,off,sz]
    refine ⟨row_valid h.high (by decide),?_,row_valid h.high (by decide)⟩
    rw [show (0#64) = (0:Word) by rfl,add_zero]
    change accessValid (s.getReg .x30 + ((s.getReg .x18 <<< 5) - (s.getReg .x18 <<< 3))) 8 = true
    rw [loc,← PathRead.stored_at hg]
    exact (PathRead.node_read hg hv).room
  let v := jCSlotRun.res.toState s
  have step := symRun_sound jCSlotRun jCSlot_at s pc ho
  have ptr : v.getReg .x10 = key k := by
    simp only [v,Result.toState,SymState.toState_getReg,jCSlotRun.res,RegFile.get,E.eval,BinOp.eval]
    rw [add_comm _ 1891692#64]
    change 1891692#64 + ((((s.getMem (s.getReg .x23 + 104#64) + 18446744073709551615#64) &&&
      s.getMem (s.getReg .x30 + ((s.getReg .x18 <<< 5) - (s.getReg .x18 <<< 3)))) +
      s.getMem (s.getReg .x23 + 96#64)) <<< 2) = _
    rw [loc,row,off,sz,h.size,h.base]
    change 1891692#64 + (SignerFill.slotWord (word (2^b)) (word start) (s.getMem (addr (valueAt g))) <<< 2) = _
    rw [← bucket_index (Nat.two_pow_pos b) room,index_value hv hb room,← eq]
    change 1891692#64 + (addr k <<< 2) = _
    rw [shift4addr hk];exact Walk.plus keysBase _
  have hf : fetch signImage v = some (.base (.LWU .x22 .x10 0)) :=
    CodeAt.fetch_at jCHead_at 0 0x00056b03#32 rfl v rfl
  have read := readUnsigned hf ptr chain.head (SignerFill.keyBounds hk).1.valid
    (KeyRoot.Search.head_bounded chain.links)
  have r : RegsPreserved [.x10,.x11,.x12,.x22,.x25] s v := SymState.regsPreserved rfl _ _
  have rr := setReg_regsPreserved (clob:=[.x22]) (rd:=.x22) (by decide) v (addr (headId ids))
  exact ⟨_,step.trans read,rfl,rfl,loc,r.trans rr (by decide) (by decide),rfl⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 5 instructions, 5 ordinary cycles. -/
def jCCheckCode : List (BitVec 32) := [
  0x058a3503#32, 0x000a3583#32, 0x00323f37#32, 0xd90f0f13#32, 0x00b50863#32]

shrincs_block jCCheckRun := symRun {noAlias := true} jCCheckCode 0x474c#64 5

theorem jCCheck_at : CodeAt signImage 0x474c#64 jCCheckCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jCAdvanceCode : List (BitVec 32) := [
  0x0589b503#32, 0x001d0d13#32, 0xc8ad64e3#32]

shrincs_block jCAdvanceRun := symRun {noAlias := true} jCAdvanceCode 0x4760#64 3

theorem jCAdvance_at : CodeAt signImage 0x4760#64 jCAdvanceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def jCExitCode : List (BitVec 32) := [
  0x00100513#32, 0x24a49e63#32]

shrincs_block jCExitRun := symRun {noAlias := true} jCExitCode 0x476c#64 2

theorem jCExit_at : CodeAt signImage 0x476c#64 jCExitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}

theorem clean_check (pc : s.pc = 0x474c) (row : s.getReg .x20 = rowAddr t 0) (ht : t < 1024)
    (cnt : s.getMem (rowAddr t 11) = word count) (cap : s.getMem (rowAddr t 0) = word n)
    (hc : count ≤ n) (hn : n ≤ 7859) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if count = n then 0x476c else 0x4760) ∧
      u.getReg .x30 = 3288464 ∧ RegsPreserved [.x10,.x11,.x30] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 88#64 = rowAddr t 11 := row_offset t 11
  have ho : jCCheckRun.res.obligs s := by
    simp only [Result.obligs,jCCheckRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,off]
    rw [show 0#64 = (0 : Word) from rfl,add_zero]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  have load : s.getMem (s.getReg .x20 + 88#64) = word count := by rw [row,off,cnt]
  have eq : word count = word n ↔ count = n := by
    rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  refine ⟨_,symRun_sound jCCheckRun jCCheck_at s pc ho,?_,rfl,
    SymState.regsPreserved (st:=jCCheckRun.res.st) rfl _ _,rfl⟩
  change (if s.getMem (s.getReg .x20 + 88#64) == s.getMem (s.getReg .x20)
    then 0x476c#64 else 0x4760#64) = _
  rw [load,row,cap]
  simp only [beq_iff_eq,eq];split <;> rfl

theorem clean_advance (pc : s.pc = 0x4760) (left : s.getReg .x19 = rowAddr a 0)
    (ha : a < 1024) (cc : s.getMem (rowAddr a 11) = word count) (hc : count ≤ 7859)
    (reg : s.getReg .x26 = word j) (hj : j < count) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = (if j+1 < count then 0x43f0 else 0x476c) ∧
      u.getReg .x26 = word (j+1) ∧ RegsPreserved [.x10,.x26] s u ∧ u.mem = s.mem := by
  have off : rowAddr a 0 + 88#64 = rowAddr a 11 := row_offset a 11
  have ho : jCAdvanceRun.res.obligs s := by
    simp only [Result.obligs,jCAdvanceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,left,off]
    exact row_valid ha (by decide)
  have load : s.getMem (s.getReg .x19 + 88#64) = word count := by rw [left,off,cc]
  have idx : s.getReg .x26 + 1#64 = word (j+1) := by rw [reg];exact add_word j 1
  have lt : (word (j+1)).ult (word count) = true ↔ j+1 < count := by
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  refine ⟨_,symRun_sound jCAdvanceRun jCAdvance_at s pc ho,?_,idx,
    SymState.regsPreserved (st:=jCAdvanceRun.res.st) rfl _ _,rfl⟩
  change (if (s.getReg .x26 + 1#64).ult (s.getMem (s.getReg .x19 + 88#64))
    then 0x43f0#64 else 0x476c#64) = _
  rw [idx,load]
  simp only [lt];split <;> rfl

theorem clean_exit (pc : s.pc = 0x476c) (reg : s.getReg .x9 = word t) (ht : t < 1024) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = (if t = 1 then 0x4774 else 0x49cc) ∧
      RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  refine ⟨_,symRun_sound jCExitRun jCExit_at s pc (by trivial),?_,
    SymState.regsPreserved (st:=jCExitRun.res.st) rfl _ _,rfl⟩
  have eq : word t = 1#64 ↔ t = 1 := by
    rw [BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  change (if s.getReg .x9 != 1#64 then 0x49cc#64 else 0x4774#64) = _
  rw [reg]
  simp only [bne_iff_ne,ne_eq,eq]
  split <;> simp_all only [if_true,not_not] <;> rfl

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}
variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)
open Unwind (pairInput)

variable {other : Pass}

variable {final : Entries} {vst : Visit} {visits : List Visit}

open SignerFill.Model (Chain group group_range)
open KeyRoot.Search (headId)
open S2769 (agree)
variable {start pairCode key : ℕ} {peers : List VT} {cur : Node}

def Pass.activeLedger (pass : Pass) (L R : List Node) :=
  match pass with
  | .first true => R
  | _ => L

def Pass.peerLedger (pass : Pass) (L R : List Node) :=
  match pass with
  | .first true => L
  | _ => R

def Pass.keyOf (pass : Pass) (x y : Node) : Key :=
  match pass with
  | .first true => (y,x)
  | _ => (x,y)

def Pass.test (pass : Pass) (b : ℕ) (x : Node) (y : VT) :=
  match pass with
  | .first true => agree b y.val x
  | _ => agree b x y.val

def Pass.matching (pass : Pass) (b : ℕ) (x : Node) (ys : List VT) :=
  (ys.filter (pass.test b x)).map (fun y => pass.keyOf x y.val)

theorem Pass.test_iff (pass : Pass) (b : ℕ) (x : Node) (y : VT) :
    pass.test b x y = true ↔ y.val.toNat % 2^b = x.toNat % 2^b := by
  cases pass with
  | clean => simp only [test,agree,beq_iff_eq];exact eq_comm
  | first flip =>
    cases flip
    · simp only [test,agree,beq_iff_eq];exact eq_comm
    · simp only [test,agree,beq_iff_eq]

/-- A slot of the peer array identifies a stored child. -/
def PeerRead (pass : Pass) (s : MachineState) (base start : ℕ)
    (L R : List Node) (peers : List VT) :=
  ∀ i, (hi : i < peers.length) → ∃ g, s.getWord32 (ptr32 pass.array (start+i)) =
    BitVec.ofNat 32 g ∧ g < base ∧ Child s (pass.peerLedger L R) g peers[i].val

def MatchAt (pass : Pass) (s : MachineState) (base z : ℕ)
    (L R : List Node) (k : ℕ) (p : Key) :=
  ∃ x y, pass.current x y = z ∧ x < base ∧ y < base ∧ Child s L x p.1 ∧ Child s R y p.2 ∧
    s.getWord32 (ptr32 pass.array k) = BitVec.ofNat 32 (pass.peer x y)

theorem matchAt (active : Child s (pass.activeLedger L R) z cur) (hz : z < base)
    (peer : Child s (pass.peerLedger L R) g node) (hg : g < base)
    (read : s.getWord32 (ptr32 pass.array k) = BitVec.ofNat 32 g) :
    MatchAt pass s base z L R k (pass.keyOf cur node) := by
  cases pass with
  | clean => exact ⟨z,g,rfl,hz,hg,active,peer,read⟩
  | first flip =>
    cases flip
    · exact ⟨z,g,rfl,hz,hg,active,peer,read⟩
    · exact ⟨g,z,rfl,hg,hz,peer,active,read⟩

theorem PeerRead.groupMatch (h : PeerRead pass s base start L R peers)
    (active : Child s (pass.activeLedger L R) z cur) (hz : z < base) (b : ℕ) :
    List.Forall₂ (MatchAt pass s base z L R)
      (group b (cur.toNat % 2^b) start peers) (pass.matching b cur peers) := by
  unfold Pass.matching
  induction peers generalizing start with
  | nil => exact .nil
  | cons v vs ih =>
    obtain ⟨g,read,hg,item⟩ := h 0 (by simp)
    have tail : PeerRead pass s base (start+1) L R vs := by
      intro i hi
      have next := h (i+1) (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm 1] using next
    simp only [group,List.filter_cons,Pass.test_iff]
    split
    · exact .cons (matchAt active hz item hg read) (ih tail)
    · exact ih tail

theorem smallHead {ids : List ℕ} (bounds : ∀ i ∈ ids, i < m) (limit : m ≤ 86000) :
    headId ids < 86000 := by
  cases ids with
  | nil => exact Nat.zero_lt_succ _
  | cons i ids => exact lt_of_lt_of_le (bounds i (by simp)) limit

theorem routeOfLinks {ids : List ℕ} {keys : List Key}
    (links : Search.Links s SignerFill.nextBase ids)
    (pairing : List.Forall₂ (MatchAt pass s base z L R) ids keys)
    (bounds : ∀ i ∈ ids, i < m) (limit : m ≤ 86000) (used : j ≤ cap) :
    ∃ visits, Route pass s base m z cap L R j (headId ids) visits ∧
      visits.map Visit.key = keys.take (cap-j) := by
  induction pairing generalizing j with
  | nil => exact ⟨[],.inr rfl,by simp⟩
  | @cons i key is ks head tail ih =>
    by_cases full : j = cap
    · exact ⟨[],.inl full,by simp [full]⟩
    have yes : j < cap := by omega
    obtain ⟨x,y,active,left,right,cx,cy,target⟩ := head
    have range : ∀ i ∈ is, i < m := fun i h => bounds i (List.mem_cons_of_mem _ h)
    obtain ⟨visits,go,eq⟩ := ih links.2.2.2 range yes
    have hi := bounds i (by simp)
    let v : Visit := ⟨key,x,y,headId is⟩
    have here : VisitAt pass s base m z i L R v :=
      ⟨links.1.ne',hi,by omega,smallHead range limit,active,left,right,cx,cy,target,links.2.2.1⟩
    refine ⟨v::visits,⟨yes,here,go⟩,?_⟩
    rw [List.map_cons,eq,show cap-j = cap-(j+1)+1 by omega,List.take_succ_cons]

theorem routeOfChain
    (chain : Chain s key (group b (cur.toNat % 2^b) start peers))
    (read : PeerRead pass s base start L R peers)
    (active : Child s (pass.activeLedger L R) z cur) (hz : z < base)
    (separate : start+peers.length ≤ m) (limit : m ≤ 86000) (used : j ≤ cap) :
    headId (group b (cur.toNat % 2^b) start peers) < 86000 ∧
    ∃ visits, Route pass s base m z cap L R j
        (headId (group b (cur.toNat % 2^b) start peers)) visits ∧
      visits.map Visit.key = (pass.matching b cur peers).take (cap-j) := by
  have range : ∀ i ∈ group b (cur.toNat % 2^b) start peers, i < m :=
    fun i hi => lt_of_lt_of_le (group_range hi).2 separate
  exact ⟨smallHead range limit,routeOfLinks chain.links (read.groupMatch active hz b) range limit used⟩

/-- The caller supplies the child list and its physical bucket. No trace
of predicted memory states or insertions is required. -/
theorem runChainBucket (xs : List Node) (space : SignerInsert.Space sp)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (row : Static s pos l (.join b cap lt rt) a)
    (old : PairLedger s a.t (joinBase a b cap lt rt) L R es)
    (bound : R.length ≤ 15718) (seats : m+cap ≤ 86000)
    (room : es.length+((pass.matching b cur peers).take (cap-j)).length ≤ 2*cap)
    (used : s.getMem (rowAddr a.t pass.counter) = word j)
    (beginAt : BucketStart pass s sp a.t m z j
      (headId (group b (cur.toNat % 2^b) start peers)))
    (le : j ≤ cap) (openClean : pass = .clean → j < cap)
    (chain : Chain s key (group b (cur.toNat % 2^b) start peers))
    (read : PeerRead pass s (joinBase a b cap lt rt) start L R peers)
    (active : Child s (pass.activeLedger L R) z cur) (hz : z < joinBase a b cap lt rt)
    (separate : start+peers.length ≤ m) :
    let keys := (pass.matching b cur peers).take (cap-j)
    Within signImage s (S2769.addM (context pos l xs) a.k a.i keys es)
      (3+pass.rate*keys.length) (fun f final =>
        ∃ visits, visits.map Visit.key = keys ∧
          Route pass s (joinBase a b cap lt rt) m z cap L R j
            (headId (group b (cur.toNat % 2^b) start peers)) visits ∧
          BucketResult pass s sp m z j pos l a b cap lt rt L R es visits f final) := by
  obtain ⟨small,visits,route,eq⟩ := routeOfChain chain read active hz separate (by omega) le
  have len : visits.length = ((pass.matching b cur peers).take (cap-j)).length :=
    (List.length_map (f:=Visit.key) (as:=visits)).symm.trans (congrArg List.length eq)
  have run := runBucket xs space site ne row old bound seats (by rw [len];exact room)
    used beginAt small active.bound openClean route
  rw [eq,len] at run
  exact run.weaken le_rfl (fun _ _ h => ⟨visits,eq,route,h⟩)


end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}
variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)
open Unwind (pairInput)

variable {other : Pass}

variable {final : Entries} {vst : Visit} {visits : List Visit}


theorem PairLedger.resolve (h : PairLedger s ix base L R es) (hit : es.lookup p = some node) :
    Child s (es.map Prod.snd) (pairSlot base es p) node := by
  obtain ⟨_,hi,eq⟩ := present_key hit
  rw [←eq]
  exact Child.ofBook h.stored h.book hi

theorem resultEntries.prior (es : Entries) (p : Key) (node : Node) :
    es <+: resultEntries es p node := by
  unfold resultEntries
  split
  · exact List.prefix_rfl
  · exact ⟨_,rfl⟩

theorem resultEntries.slot (base : ℕ) (es : Entries) (p : Key) (node : Node) :
    pairSlot base (resultEntries es p node) p = pairSlot base es p := by
  unfold pairSlot resultEntries
  split
  · rfl
  · rw [tag_position]

theorem pairPrior (prior : es <+: final) (found : es.lookup p = some node) :
    final.lookup p = some node ∧ pairSlot base final p = pairSlot base es p := by
  obtain ⟨tail,rfl⟩ := prior
  exact ⟨by rw [List.lookup_append,found];rfl,
    by simp only [pairSlot,List.map_append,List.idxOf_append,if_pos (present_key found).1]⟩

theorem pairSlot_ne {q : Key} {left right : Node} (hit : es.lookup p = some left)
    (next : es.lookup q = some right) (ne : p ≠ q) : pairSlot base es p ≠ pairSlot base es q := by
  have hp := List.idxOf_lt_length_of_mem (present_key hit).1
  have hq := List.idxOf_lt_length_of_mem (present_key next).1
  intro same
  unfold pairSlot at same
  have eq := Nat.add_left_cancel same
  have val := List.getElem_idxOf hp
  simp only [eq] at val
  exact ne (val.symm.trans (List.getElem_idxOf hq))

theorem Journal.prior (h : Journal pass sp ix base m z cap L R s j es visits f final) :
    es <+: final := by
  induction h with
  | nil => exact List.prefix_rfl
  | step _ _ _ ih => exact (resultEntries.prior _ _ _).trans ih

theorem Journal.growth (h : Journal pass sp ix base m z cap L R s j es visits f final) :
    final.length ≤ es.length+visits.length := by
  induction h with
  | nil => simp
  | @step s u f j es final tail node vis _ _ _ ih =>
    have := resultEntries.len (es:=es) (p:=vis.key) (node:=node)
    rw [List.length_cons];omega

theorem Journal.preserved (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (hi : i < 86000) (off : other.array ≠ pass.array ∨ i < m+j ∨ m+j+visits.length ≤ i) :
    f.getWord32 (ptr32 other.array i) = s.getWord32 (ptr32 other.array i) := by
  induction h with
  | nil => rfl
  | step valid out _ ih =>
    rw [List.length_cons] at off
    exact (ih (by omega)).trans ((out.passage valid).elsewhere hi (by omega))

theorem Journal.arrays (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (hi : i < visits.length) :
    f.getWord32 (ptr32 pass.array (m+(j+i))) =
      BitVec.ofNat 32 (pairSlot base final visits[i].key) := by
  induction h generalizing i with
  | nil => simp at hi
  | @step s u f j es final tail node vis valid out rest ih =>
    cases i with
    | zero =>
      have eq := (pairPrior (base:=base) rest.prior out.found).2
      rw [List.getElem_cons_zero,Nat.add_zero,eq,resultEntries.slot,
        rest.preserved valid (.inr (.inl (by omega)))]
      exact (out.passage valid).current
    | succ i =>
      rw [List.getElem_cons_succ,show j+(i+1) = j+1+i by omega]
      exact ih (by simpa using hi)

theorem Journal.found (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (mem : vst ∈ visits) : ∃ v, final.lookup vst.key = some v := by
  induction h with
  | nil => simp at mem
  | step valid out rest ih =>
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact ⟨_,(pairPrior (base:=0) rest.prior out.found).1⟩
    · exact ih inTail

theorem Journal.untouched (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (hit : es.lookup p = some node) (off : p ∉ visits.map Visit.key)
    (bound : base+final.length ≤ 160000) :
    f.getMem (addr (childrenAt (pairSlot base final p))) =
      s.getMem (addr (childrenAt (pairSlot base es p))) := by
  induction h with
  | nil => rfl
  | @step s u f j es final tail value vis valid out rest ih =>
    rw [List.map_cons,List.mem_cons,not_or] at off
    have prior := pairPrior (base:=base) (resultEntries.prior es vis.key value) hit
    have ne := pairSlot_ne (base:=base) prior.1 out.found off.1
    have lt := List.idxOf_lt_length_of_mem (present_key prior.1).1
    rw [List.length_map] at lt
    have lim := rest.prior.length_le
    have keep := (out.passage valid).children (i:=pairSlot base (resultEntries es vis.key value) p)
      (by unfold pairSlot;omega) (by rw [← resultEntries.slot base es vis.key value];exact ne)
    rw [ih prior.1 off.2 bound,keep,prior.2]

theorem Journal.links (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (nodup : (visits.map Visit.key).Nodup) (mem : vst ∈ visits)
    (bound : base+final.length ≤ 160000) :
    f.getMem (addr (childrenAt (pairSlot base final vst.key))) = Unwind.children vst.x vst.y := by
  induction h with
  | nil => simp at mem
  | step valid out rest ih =>
    rw [List.map_cons,List.nodup_cons] at nodup
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [rest.untouched out.found nodup.1 bound,resultEntries.slot]
      exact out.link valid
    · exact ih nodup.2 tail bound

theorem Journal.stack (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (space : SignerInsert.Space sp) (q : Word) (high : sp+192 ≤ q.toNat) :
    f.getMem q = s.getMem q := by
  induction h with
  | nil => rfl
  | step valid out _ ih => exact ih.trans ((out.passage valid).stack space q high)

theorem Journal.next (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (hi : i < 86000) : f.getWord32 (ptr32 nextBase i) = s.getWord32 (ptr32 nextBase i) := by
  induction h with
  | nil => rfl
  | step valid out _ ih => exact ih.trans ((out.passage valid).next hi)

theorem Journal.head (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (hi : i < 160000) : SignerFill.entry f i = SignerFill.entry s i := by
  induction h with
  | nil => rfl
  | step valid out _ ih => exact ih.trans ((out.passage valid).head hi)

theorem Journal.tail (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (hi : i < 160000) : SignerFill.lastId f i = SignerFill.lastId s i := by
  induction h with
  | nil => rfl
  | step valid out _ ih => exact ih.trans ((out.passage valid).tail hi)

theorem Journal.child (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (low : i < base) (old : Child s vs i node) : Child f vs i node := by
  induction h with
  | nil => exact old
  | step valid out _ ih => exact ih ((out.passage valid).child low old)

theorem Journal.row (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (hi : i < 1024) (hk : k < 14) (away : i ≠ ix ∨ (k ≠ 7 ∧ k ≠ pass.counter)) :
    f.getMem (rowAddr i k) = s.getMem (rowAddr i k) := by
  induction h with
  | nil => rfl
  | step valid out _ ih => exact ih.trans ((out.passage valid).row hi hk away)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 2 instructions, 2 ordinary cycles. -/
def jFTopCode : List (BitVec 32) := [
  0x058a3503#32, 0x06050463#32]

shrincs_block jFTopRun := symRun {noAlias := true} jFTopCode 0x49cc#64 2

theorem jFTop_at : CodeAt signImage 0x49cc#64 jFTopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def jFSetupCode : List (BitVec 32) := [
  0x00000593#32, 0x002a9693#32, 0x00bcb637#32, 0x13060613#32, 0x00d606b3#32,
  0x008cc737#32, 0x59070713#32, 0x0100006f#32]

shrincs_block jFSetupRun := symRun {noAlias := true} jFSetupCode 0x49d4#64 8

theorem jFSetup_at : CodeAt signImage 0x49d4#64 jFSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jFDecCode : List (BitVec 32) := [
  0xfff50513#32, 0x00468693#32, 0x04050063#32]

shrincs_block jFDecRun := symRun {noAlias := true} jFDecCode 0x49f4#64 3

theorem jFDec_at : CodeAt signImage 0x49f4#64 jFDecCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jFAddrCode : List (BitVec 32) := [
  0x00f70833#32]

shrincs_block jFAddrRun := symRun {noAlias := true} jFAddrCode 0x4a04#64 1

theorem jFAddr_at : CodeAt signImage 0x4a04#64 jFAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jFTestCode : List (BitVec 32) := [
  0xfe0814e3#32]

shrincs_block jFTestRun := symRun {noAlias := true} jFTestCode 0x4a0c#64 1

theorem jFTest_at : CodeAt signImage 0x4a0c#64 jFTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def jFCopyCode : List (BitVec 32) := [
  0x01558833#32, 0x00158593#32, 0x00281813#32, 0x01060833#32]

shrincs_block jFCopyRun := symRun {noAlias := true} jFCopyCode 0x4a10#64 4

theorem jFCopy_at : CodeAt signImage 0x4a10#64 jFCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jFJumpCode : List (BitVec 32) := [
  0xfd1ff06f#32]

shrincs_block jFJumpRun := symRun {noAlias := true} jFJumpCode 0x4a24#64 1

theorem jFJump_at : CodeAt signImage 0x4a24#64 jFJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jFEmptyCode : List (BitVec 32) := [
  0x00000593#32]

shrincs_block jFEmptyRun := symRun {noAlias := true} jFEmptyCode 0x4a38#64 1

theorem jFEmpty_at : CodeAt signImage 0x4a38#64 jFEmptyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jFEndCode : List (BitVec 32) := [
  0x00000993#32, 0x04ba3c23#32, 0xd35ff06f#32]

shrincs_block jFEndRun := symRun {noAlias := true} jFEndCode 0x4a3c#64 3

theorem jFEnd_at : CodeAt signImage 0x4a3c#64 jFEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def jFIdCode : List (BitVec 32) := [
  0x0006e783#32]

theorem jFId_at : CodeAt signImage 0x4a00#64 jFIdCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jFFlagCode : List (BitVec 32) := [
  0x00084803#32]

theorem jFFlag_at : CodeAt signImage 0x4a08#64 jFFlagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jFWriteCode : List (BitVec 32) := [
  0x00f82023#32]

theorem jFWrite_at : CodeAt signImage 0x4a20#64 jFWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)

structure CompactRegs (s : MachineState) (m j n c : ℕ) : Prop where
  remaining : s.getReg .x10 = word n
  kept : s.getReg .x11 = word c
  list : s.getReg .x12 = word cleanBase
  source : s.getReg .x13 = ptr32 cleanBase j
  flags : s.getReg .x14 = word 9225616
  base : s.getReg .x21 = word m

theorem compact_count (pc : s.pc = 0x49cc) (row : s.getReg .x20 = rowAddr t 0)
    (ht : t < 1024) (cc : s.getMem (rowAddr t 11) = word n) (hn : n ≤ 7859) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = (if n = 0 then 0x4a38 else 0x49d4) ∧
      u.getReg .x10 = word n ∧ RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 88#64 = rowAddr t 11 := row_offset t 11
  have ho : jFTopRun.res.obligs s := by
    simp only [Result.obligs,jFTopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,off]
    exact row_valid ht (by decide)
  have load : s.getMem (s.getReg .x20 + 88#64) = word n := by rw [row,off,cc]
  refine ⟨_,symRun_sound jFTopRun jFTop_at s pc ho,?_,load,
    SymState.regsPreserved (st:=jFTopRun.res.st) rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,jFTopRun.res,E.eval,BinOp.eval,CmpOp.eval,
    load,beq_iff_eq,word_eq_zero (show n < 65536 by omega)]
  split <;> rfl

theorem compact_setup (pc : s.pc = 0x49d4) (mid : s.getReg .x21 = word m)
    (cnt : s.getReg .x10 = word n) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = 0x4a00 ∧ CompactRegs u m m n 0 ∧
      RegsPreserved [.x11,.x12,.x13,.x14] s u ∧ u.mem = s.mem := by
  refine ⟨_,symRun_sound jFSetupRun jFSetup_at s pc (by trivial),rfl,
    ⟨cnt,rfl,rfl,?_,rfl,mid⟩,SymState.regsPreserved (st:=jFSetupRun.res.st) rfl _ _,rfl⟩
  change (s.getReg .x21 <<< 2) + word cleanBase = _
  rw [mid,ptr_word]

theorem compact_dec (pc : s.pc = 0x49f4) (rs : CompactRegs s m j (n+1) c) (hn : n < 7859) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = (if n = 0 then 0x4a3c else 0x4a00) ∧
      CompactRegs u m (j+1) n c ∧ RegsPreserved [.x10,.x13] s u ∧ u.mem = s.mem := by
  have cnt : s.getReg .x10 + 18446744073709551615#64 = word n := by rw [rs.remaining,word_back]
  refine ⟨_,symRun_sound jFDecRun jFDec_at s pc (by trivial),?_,
    ⟨cnt,rs.kept,rs.list,?_,rs.flags,rs.base⟩,SymState.regsPreserved (st:=jFDecRun.res.st) rfl _ _,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,jFDecRun.res,E.eval,BinOp.eval,CmpOp.eval,
      cnt,beq_iff_eq,word_eq_zero (show n < 65536 by omega)]
    split <;> rfl
  · change s.getReg .x13 + 4#64 = _
    rw [rs.source,ptr_succ]

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)

theorem compact_load (pc : s.pc = 0x4a00) (rs : CompactRegs s m j n c) (hj : j < 86000)
    (hg : g < 160000) (read : s.getWord32 (ptr32 cleanBase j) = BitVec.ofNat 32 g) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = (if keepId s g then 0x4a10 else 0x49f4) ∧
      u.getReg .x15 = word g ∧ CompactRegs u m j n c ∧
      RegsPreserved [.x15,.x16] s u ∧ u.mem = s.mem := by
  have hf : fetch signImage s = some (.base (.LWU .x15 .x13 0)) :=
    CodeAt.fetch_at jFId_at 0 0x0006e783#32 rfl s pc
  have lw := readUnsigned hf rs.source read (ptr32_valid cleanRoom hj) hg
  rw [pc] at lw
  let v := (s.setReg .x15 (addr g)).setPC 0x4a04
  let w := jFAddrRun.res.toState v
  have step := symRun_sound jFAddrRun jFAddr_at v rfl (by trivial)
  have ptr : w.getReg .x16 + signExtend12 0 = flagAddr g := by
    change s.getReg .x14 + word g + (0:Word) = _
    rw [add_zero,rs.flags];rfl
  have f : fetch signImage w = some (.base (.LBU .x16 .x16 0)) :=
    CodeAt.fetch_at jFFlag_at 0 0x00084803#32 rfl w rfl
  have flag := Steps.of_lbu f (by rw [ptr];exact valid_flag hg)
  rw [ptr] at flag
  let y := (w.setReg .x16 ((s.getByte (flagAddr g)).zeroExtend 64)).setPC 0x4a0c
  have branch := symRun_sound jFTestRun jFTest_at y rfl (by trivial)
  let u := jFTestRun.res.toState y
  have r : RegsPreserved [.x15,.x16] s u := by
    intro r hr
    cases r <;> first | rfl | simp at hr
  refine ⟨u,((lw.trans step).trans flag).trans branch,?_,rfl,
    ⟨rs.remaining,rs.kept,rs.list,rs.source,rs.flags,rs.base⟩,r,rfl⟩
  change (if (s.getByte (flagAddr g)).zeroExtend 64 != 0#64 then 0x49f4#64 else 0x4a10#64) = _
  simp only [bne_iff_ne,ne_eq,zero_extend_test,keepId]
  split_ifs <;> rfl

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)

def copyClean (s : MachineState) (m c g : ℕ) :=
  s.setWord32 (ptr32 cleanBase (m+c)) (BitVec.ofNat 32 g)

theorem compact_copy (pc : s.pc = 0x4a10) (rs : CompactRegs s m j n c)
    (id : s.getReg .x15 = word g) (bound : m+c < 86000) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = 0x49f4 ∧ CompactRegs u m j n (c+1) ∧
      RegsPreserved [.x11,.x16] s u ∧ u.mem = (copyClean s m c g).mem := by
  let v := jFCopyRun.res.toState s
  have sv := symRun_sound jFCopyRun jFCopy_at s pc (by trivial)
  have ptr : v.getReg .x16 + signExtend12 0 = ptr32 cleanBase (m+c) := by
    change s.getReg .x12 + ((s.getReg .x11 + s.getReg .x21) <<< 2) + (0:Word) = _
    rw [add_zero,rs.kept,rs.base,rs.list,add_comm (word c),add_word m c,
      add_comm (word cleanBase),ptr_word]
  have f : fetch signImage v = some (.base (.SW .x16 .x15 0)) :=
    CodeAt.fetch_at jFWrite_at 0 0x00f82023#32 rfl v rfl
  have sw := sw_step f ptr (show v.getReg .x15 = word g from id) (ptr32_valid cleanRoom bound)
  rw [trunc_word] at sw
  let w := (copyClean v m c g).setPC 0x4a24
  have jw := symRun_sound jFJumpRun jFJump_at w rfl (by trivial)
  have a : RegsPreserved [.x11,.x16] s v := SymState.regsPreserved rfl _ _
  have b : RegsPreserved [.x11,.x16] w (jFJumpRun.res.toState w) := SymState.regsPreserved rfl _ _
  refine ⟨_,(sv.trans sw).trans jw,rfl,⟨rs.remaining,?_,rs.list,rs.source,rs.flags,rs.base⟩,
    fun r h => (b r h).trans (a r h),rfl⟩
  change s.getReg .x11 + 1#64 = _
  rw [rs.kept];exact add_word c 1

theorem compact_empty (pc : s.pc = 0x4a38) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = 0x4a3c ∧ u.getReg .x11 = word 0 ∧
      RegsPreserved [.x11] s u ∧ u.mem = s.mem :=
  ⟨_,symRun_sound jFEmptyRun jFEmpty_at s pc (by trivial),rfl,rfl,
    SymState.regsPreserved (st:=jFEmptyRun.res.st) rfl _ _,rfl⟩

theorem compact_exit (pc : s.pc = 0x4a3c) (row : s.getReg .x20 = rowAddr t 0)
    (ht : t < 1024) (cnt : s.getReg .x11 = word c) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x4778 ∧ u.getReg .x19 = 0 ∧
      RegsPreserved [.x19] s u ∧ u.mem = (s.setMem (rowAddr t 11) (word c)).mem := by
  have off : s.getReg .x20 + 88#64 = rowAddr t 11 := by rw [row];exact row_offset t 11
  have ho : jFEndRun.res.obligs s := by
    simp only [Result.obligs,jFEndRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid ht (by decide)
  refine ⟨_,symRun_sound jFEndRun jFEnd_at s pc ho,rfl,rfl,
    SymState.regsPreserved (st:=jFEndRun.res.st) rfl _ _,?_⟩
  funext q
  change (jFEndRun.res.toState s).getMem q = (s.setMem (rowAddr t 11) (word c)).getMem q
  simp only [Result.toState,SymState.toState_getMem,jFEndRun.res,memEval,Addr.eval,E.eval,off,cnt]
  by_cases hq : q = rowAddr t 11
  · rw [hq,if_pos rfl,MachineState.getMem_setMem_eq]
  · rw [if_neg hq,MachineState.getMem_setMem_ne hq]

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)

def keptCount (s : MachineState) (g c : ℕ) := if keepId s g then c+1 else c
def copied (s : MachineState) (m c g : ℕ) := if keepId s g then copyClean s m c g else s

theorem compact_choose (pc : s.pc = 0x4a00) (rs : CompactRegs s m j n c)
    (hj : j < 86000) (space : m+c ≤ j)
    (hg : g < 160000) (read : s.getWord32 (ptr32 cleanBase j) = BitVec.ofNat 32 g) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 10 ∧ u.pc = 0x49f4 ∧
      CompactRegs u m j n (keptCount s g c) ∧ RegsPreserved [.x11,.x15,.x16] s u ∧
      u.mem = (copied s m c g).mem := by
  obtain ⟨v,sv,pv,id,rv,pres,mem⟩ := compact_load pc rs hj hg read
  unfold copied keptCount
  by_cases h : keepId s g
  · rw [if_pos h] at pv ⊢
    rw [if_pos h]
    obtain ⟨u,vu,pu,ru,r,mv⟩ := compact_copy pv rv id (by omega)
    refine ⟨u,10,sv.trans vu,by decide,pu,ru,pres.trans r (by decide) (by decide),?_⟩
    simp only [mv,copyClean,MachineState.setWord32,MachineState.setMem,MachineState.getMem,mem]
  · rw [if_neg h] at pv ⊢
    rw [if_neg h]
    exact ⟨v,4,sv,by decide,pv,rv,fun r hr => pres r (by simp only [List.mem_cons] at *; tauto),mem⟩

def compactTemps : List Reg := [.x10,.x11,.x13,.x15,.x16]

theorem compact_step (pc : s.pc = 0x4a00) (rs : CompactRegs s m j (n+1) c)
    (hn : n < 7859) (hj : j < 86000) (space : m+c ≤ j)
    (hg : g < 160000) (read : s.getWord32 (ptr32 cleanBase j) = BitVec.ofNat 32 g) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 13 ∧ u.pc = (if n = 0 then 0x4a3c else 0x4a00) ∧
      CompactRegs u m (j+1) n (keptCount s g c) ∧ RegsPreserved compactTemps s u ∧
      u.mem = (copied s m c g).mem := by
  obtain ⟨v,d,sv,hd,pv,rv,pres,mem⟩ := compact_choose pc rs hj space hg read
  obtain ⟨u,vu,pu,ru,r,mv⟩ := compact_dec pv rv hn
  exact ⟨u,d+3,sv.trans vu,by omega,pu,ru,pres.trans r (by decide) (by decide),mv.trans mem⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)

theorem segment_mem (h : KeyRoot.Search.Batch.Segment s cleanBase j ids) (m : u.mem = s.mem) :
    KeyRoot.Search.Batch.Segment u cleanBase j ids := by
  intro k hk
  rw [MachineState.getWord32,mem_same m]
  exact h _ hk

theorem copied_tail (h : KeyRoot.Search.Batch.Segment s cleanBase j (g::ids)) (hc : m+c ≤ j) (lim : j+ids.length < 86000) :
    KeyRoot.Search.Batch.Segment (copied s m c g) cleanBase (j+1) ids := by
  intro k hk
  have e := h (k+1) (by simp [hk])
  rw [List.getElem_cons_succ,show j+(k+1) = j+1+k by omega] at e
  unfold copied
  split
  · rw [copyClean,word_away cleanRoom (by omega) (by omega) (by omega)]
    exact e
  · exact e

theorem copied_keep (h : KeyRoot.Search.Batch.Segment s cleanBase m before) (g : ℕ) (lim : m+before.length < 86000) :
    KeyRoot.Search.Batch.Segment (copied s m before.length g) cleanBase m (before ++ (if usable s g then [g] else [])) := by
  by_cases e : keepId s g
  · rw [copied,if_pos e,if_pos (show usable s g = true from decide_eq_true e)]
    exact h.extend cleanRoom lim
  · rw [copied,if_neg e,if_neg (show ¬ usable s g = true from fun h => e (of_decide_eq_true h)),
      List.append_nil]
    exact h

theorem copied_frame (s : MachineState) (g t : ℕ) (lim : m+c < 86000) :
    ArrayFrame s (copied s m c g) t m ∧ Stable s (copied s m c g) 12366128 12710128 := by
  unfold copied
  split
  · have st := write32_range (s:=s) cleanRoom lim (BitVec.ofNat 32 g)
    refine ⟨⟨fun q hq _ _ => st q (by unfold cleanBase;omega),
      fun j hj => st.read32 firstRoom (by omega) (by decide),?_⟩,st⟩
    intro j hj
    exact word_away cleanRoom lim (by omega) (by omega) _
  · exact ⟨.refl ..,fun _ _ => rfl⟩

theorem copied_filter (h : Stable s u 12366128 12710128) (small : ∀ g ∈ ids, g < 160000) :
    ids.filter (usable u) = ids.filter (usable s) := by
  apply List.filter_congr
  intro g hg
  simp only [usable,keepId,byte_unchanged (s:=s) (u:=u) (small _ hg)
    (fun q _ hi => h q (.inl (by omega)))]

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)

theorem compact_kept (s : MachineState) (before : List ℕ) (g : ℕ) :
    keptCount s g before.length = (before ++ if usable s g then [g] else []).length := by
  by_cases e : keepId s g <;> simp [keptCount,usable,e]

theorem compact_loop (t : ℕ) (pc : s.pc = (if ids.length = 0 then 0x4a3c else 0x4a00))
    (rs : CompactRegs s m j ids.length before.length)
    (hn : ids.length ≤ 7859) (hj : j+ids.length ≤ 86000) (space : m+before.length ≤ j)
    (small : ∀ g ∈ ids, g < 160000) (read : KeyRoot.Search.Batch.Segment s cleanBase j ids)
    (out : KeyRoot.Search.Batch.Segment s cleanBase m before) :
    let kept := before ++ ids.filter (usable s)
    ∃ u d, Steps signImage s d d u ∧ d ≤ 13*ids.length ∧ u.pc = 0x4a3c ∧
      u.getReg .x11 = word kept.length ∧ RegsPreserved compactTemps s u ∧
      ArrayFrame s u t m ∧ Stable s u 12366128 12710128 ∧
      KeyRoot.Search.Batch.Segment u cleanBase m kept := by
  induction ids generalizing s j before with
  | nil =>
    simp only [List.filter_nil,List.append_nil,List.length_nil,if_true] at pc ⊢
    exact ⟨s,0,Steps.refl _,Nat.zero_le _,pc,rs.kept,fun _ _ => rfl,.refl ..,fun _ _ => rfl,out⟩
  | cons g ids ih =>
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at pc rs hn hj ⊢
    have first := read 0 (by simp)
    rw [List.getElem_cons_zero,Nat.add_zero] at first
    obtain ⟨v,d,sv,hd,pv,rv,pres,mem⟩ :=
      compact_step pc rs (by omega) (by omega) space (small _ (by simp)) first
    let more := before ++ if usable s g then [g] else []
    have lim : m+before.length < 86000 := by omega
    obtain ⟨frame,st⟩ := copied_frame s g t lim
    have read' := segment_mem (copied_tail read space (by omega)) mem
    have out' := segment_mem (copied_keep out g lim) mem
    have space' : m+more.length ≤ j+1 := by
      dsimp [more]
      split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
    have small' : ∀ i ∈ ids, i < 160000 := fun i hi => small _ (List.mem_cons_of_mem _ hi)
    rw [compact_kept] at rv
    obtain ⟨u,e,vu,he,pu,cnt,keep,fu,su,seg⟩ :=
      ih pv rv (by omega) (by omega) space' small' read' out'
    have stab := st.trans (stable_mem mem)
    have eq : before ++ (g::ids).filter (usable s) = more ++ ids.filter (usable v) := by
      rw [copied_filter stab small',List.filter_cons]
      unfold more
      split <;> simp
    rw [eq]
    exact ⟨u,d+e,sv.trans vu,by omega,pu,cnt,pres.trans keep (by decide) (by decide),
      (frame.trans (.ofMem mem)).trans fu,stab.trans su,seg⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)

def filterTemps : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15,.x16]

theorem compact_scan (pc : s.pc = 0x49cc) (row : s.getReg .x20 = rowAddr t 0)
    (ht : t < 1024) (cc : s.getMem (rowAddr t 11) = word ids.length)
    (mid : s.getReg .x21 = word m) (hn : ids.length ≤ 7859) (lim : m+ids.length ≤ 86000)
    (small : ∀ g ∈ ids, g < 160000) (read : KeyRoot.Search.Batch.Segment s cleanBase m ids) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 10+13*ids.length ∧ u.pc = 0x4a3c ∧
      u.getReg .x11 = word (ids.filter (usable s)).length ∧ RegsPreserved filterTemps s u ∧
      ArrayFrame s u t m ∧ Stable s u 12366128 12710128 ∧
      KeyRoot.Search.Batch.Segment u cleanBase m (ids.filter (usable s)) := by
  obtain ⟨v,sv,pv,cnt,r1,mv⟩ := compact_count pc row ht cc hn
  by_cases e : ids.length = 0
  · rw [if_pos e] at pv
    obtain ⟨u,vu,pu,zero,r2,mu⟩ := compact_empty pv
    rw [List.eq_nil_of_length_eq_zero e]
    exact ⟨u,3,sv.trans vu,by decide,pu,zero,r1.trans r2 (by decide) (by decide),
      .ofMem (mu.trans mv),stable_mem (mu.trans mv),fun _ h => by simp at h⟩
  rw [if_neg e] at pv
  obtain ⟨w,vw,pw,rs,r2,mw⟩ := compact_setup pv ((r1 _ (by decide)).trans mid) cnt
  have mem := mw.trans mv
  have pre : w.pc = (if ids.length = 0 then 0x4a3c else 0x4a00) := by rw [if_neg e,pw]
  obtain ⟨u,d,wu,hd,pu,kept,r3,frame,st,seg⟩ :=
    compact_loop (before:=[]) t pre rs hn lim le_rfl small (segment_mem read mem) (fun _ h => by simp at h)
  have eq := copied_filter (stable_mem mem) small
  rw [List.nil_append,eq] at kept seg
  have r := r1.trans r2 (c:=filterTemps) (by decide) (by decide)
  exact ⟨u,2+8+d,(sv.trans vw).trans wu,by omega,pu,kept,r.trans r3 (by decide) (by decide),
    (ArrayFrame.ofMem mem).trans frame,(stable_mem mem).trans st,seg⟩

structure Compacted (s u : MachineState) (t m : ℕ) (ids : List ℕ) : Prop where
  pc : u.pc = 0x477c
  ret : u.getReg .x10 = 0
  regs : RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x19] s u
  frame : ArrayFrame s u t m
  fc : u.getMem (rowAddr t 10) = s.getMem (rowAddr t 10)
  count : u.getMem (rowAddr t 11) = word (ids.filter (usable s)).length
  first : ∀ i, i < 86000 → u.getWord32 (ptr32 firstBase i) = s.getWord32 (ptr32 firstBase i)
  clean : KeyRoot.Search.Batch.Segment u cleanBase m (ids.filter (usable s))

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)

theorem compact_join (pc : s.pc = 0x49cc) (row : s.getReg .x20 = rowAddr t 0)
    (ht : t < 1024) (cc : s.getMem (rowAddr t 11) = word ids.length)
    (mid : s.getReg .x21 = word m) (hn : ids.length ≤ 7859) (lim : m+ids.length ≤ 86000)
    (small : ∀ g ∈ ids, g < 160000) (read : KeyRoot.Search.Batch.Segment s cleanBase m ids) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 14+13*ids.length ∧ Compacted s u t m ids := by
  obtain ⟨v,d,sv,hd,pv,kept,r1,f,st,seg⟩ := compact_scan pc row ht cc mid hn lim small read
  obtain ⟨w,vw,pw,zero,r2,mw⟩ := compact_exit pv ((r1 _ (by decide)).trans row) ht kept
  let u := bTipOutRun.res.toState w
  have wu := symRun_sound bTipOutRun bTipOut_at w pw (by trivial)
  have r3 : RegsPreserved [.x10] w u := SymState.regsPreserved rfl _ _
  have r := r2.trans r3 (c:=[.x10,.x19]) (by decide) (by decide)
  have mem : u.mem = (v.setMem (rowAddr t 11) (word (ids.filter (usable s)).length)).mem := mw
  have store := row_store (s:=v) ht (by decide : 11 < 14) (word (ids.filter (usable s)).length)
  have final : Stable v u 2531704 2646408 := store.trans (stable_mem mem)
  refine ⟨u,d+3+1,(sv.trans vw).trans wu,by omega,⟨rfl,zero,r1.trans r (by decide) (by decide),
    f.trans ((ArrayFrame.row v _ ht (by omega) (.inr rfl)).trans (.ofMem mem)),?_,?_,?_,?_⟩⟩
  · rw [mem_same mem,MachineState.getMem_setMem_ne
      (row_distinct ht ht (by decide) (by decide) (.inr (by decide)))]
    exact st _ (.inl (by rw [row_nat ht (by decide : 10 < 14)];omega))
  · rw [mem_same mem,MachineState.getMem_setMem_eq]
  · intro i hi
    rw [final.read32 firstRoom hi (by decide),st.read32 firstRoom hi (by decide)]
  · exact seg.stable cleanRoom (by have := List.length_filter_le (usable s) ids;omega) final (by decide)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)
abbrev VTKey := VT × VT
variable {L R : List Node} {es : Entries} {F : List Key} {C : List VTKey} {z : VTKey} {pkey : Key}

def pairInputKey (z : VTKey) : Key := (z.1.val,z.2.val)
def resultNode (es : Entries) (pkey : Key) := (es.lookup pkey).getD 0
def resultTree (es : Entries) (z : VTKey) :=
  VT.up (resultNode es (pairInputKey z)) z.1 z.2
def lonePairs (es : Entries) (C : List VTKey) :=
  C.filter fun z => (es.map Prod.snd).count (resultNode es (pairInputKey z)) == 1
def pairIds (base : ℕ) (es : Entries) (C : List VTKey) :=
  C.map fun z => pairSlot base es (pairInputKey z)
def joinedLists (es : Entries) (F : List Key) (C : List VTKey) : Lists :=
  (F.map (resultNode es),lone (es.map Prod.snd) (C.map (resultTree es)))

theorem joined_clean (es : Entries) (F : List Key) (C : List VTKey) :
    (joinedLists es F C).2 = (lonePairs es C).map (resultTree es) := by
  simp only [joinedLists,lone,List.filter_map]
  rfl

def Found (es : Entries) (pkey : Key) := ∃ v, es.lookup pkey = some v

theorem Found.hit (h : Found es pkey) : es.lookup pkey = some (resultNode es pkey) := by
  obtain ⟨v,hv⟩ := h
  rw [resultNode,hv];rfl

theorem Found.range (h : Found es pkey) (base : ℕ) :
    base ≤ pairSlot base es pkey ∧ pairSlot base es pkey < base+(es.map Prod.snd).length := by
  obtain ⟨_,lt,_⟩ := present_key h.hit
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩

theorem Found.val (h : Found es pkey) (ledger : PairLedger s t base L R es) :
    Child s (es.map Prod.snd) (pairSlot base es pkey) (resultNode es pkey) :=
  ledger.resolve h.hit

theorem Found.keep (h : Found es pkey) (flags : Flags s base (es.map Prod.snd)) :
    usable s (pairSlot base es pkey) = ((es.map Prod.snd).count (resultNode es pkey) == 1) := by
  obtain ⟨_,lt,e⟩ := present_key h.hit
  have flag : flagAddr (pairSlot base es pkey) = addr (Unwind.dupAt (pairSlot base es pkey)) :=
    add_word 9225616 _
  simp only [usable,keepId,flag]
  simp only [pairSlot,flags.dup _ lt,e,SignerFill.Model.badge]
  split
  · simp_all
  · rename_i bad
    simp [bad]

theorem pairIds_filter (flags : Flags s base (es.map Prod.snd))
    (hit : ∀ p ∈ C, Found es (pairInputKey p)) :
    (pairIds base es C).filter (usable s) = pairIds base es (lonePairs es C) := by
  rw [pairIds,List.filter_map,pairIds,lonePairs]
  congr 1
  exact List.filter_congr (fun z hz => (hit z hz).keep flags)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)
variable {L R : List Node} {es : Entries} {F : List Key} {C : List VTKey} {z : VTKey} {pkey : Key}

structure RawLists (s : MachineState) (t base cap : ℕ) (L R : List Node) (es : Entries)
    (F : List Key) (C : List VTKey) : Prop where
  high : t < 1024
  limit : cap ≤ 7859
  range : base+2*cap ≤ 160000
  ledger : PairLedger s t base L R es
  baseWord : s.getMem (rowAddr t 5) = word base
  fc : s.getMem (rowAddr t 10) = word F.length
  cc : s.getMem (rowAddr t 11) = word C.length
  fs : F.length ≤ cap
  cs : C.length ≤ cap
  knownF : ∀ p ∈ F, Found es p
  knownC : ∀ z ∈ C, Found es (pairInputKey z)
  fst : KeyRoot.Search.Batch.Segment s firstBase (base/2) (F.map (pairSlot base es))
  snd : KeyRoot.Search.Batch.Segment s cleanBase (base/2) (pairIds base es C)
  paths : ∀ z ∈ lonePairs es C, Record s t (pairSlot base es (pairInputKey z)) (resultTree es z)

theorem RawLists.bounds (h : RawLists s t base n L R es F C) :
    base/2+F.length ≤ 86000 ∧ base/2+C.length ≤ 86000 ∧ C.length ≤ 7859 := by
  have := h.fs
  have := h.cs
  have := h.range
  have := h.limit
  omega

theorem RawLists.small (h : RawLists s t base n L R es F C) :
    ∀ g ∈ pairIds base es C, g < 160000 := by
  intro g hg
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
  exact ((h.knownC z hz).val h.ledger).bound

theorem RawLists.finish (h : RawLists s t base n L R es F C)
    (out : Compacted s u t (base/2) (pairIds base es C)) :
    RowResult u t base n (es.map Prod.snd) (joinedLists es F C) := by
  have ids := out.clean
  have count := out.count
  rw [pairIds_filter h.ledger.book.toFlags h.knownC] at ids count
  rw [pairIds,List.length_map] at count
  have lb := h.bounds
  have cap := h.range
  have lo : u.getMem (rowAddr t 5) = word base := by
    have b := h.baseWord
    rw [row_at] at b ⊢
    exact (out.frame.field (j:=5) h.high h.high (by decide) (.inr (by decide))
      (.inr (by decide))).trans b
  have cs : (lonePairs es C).length ≤ C.length := List.length_filter_le _ _
  refine ⟨h.high,h.limit,by omega,lo,?_,?_,?_,?_,?_,?_⟩
  · rw [out.fc,h.fc];simp only [joinedLists,List.length_map]
  · rw [joined_clean,List.length_map,count]
  · simpa only [joinedLists,List.length_map] using h.fs
  · rw [joined_clean,List.length_map];exact cs.trans h.cs
  · simp only [joinedLists,List.length_map,List.getElem_map]
    intro i hi
    have hit := h.knownF _ (List.getElem_mem hi)
    obtain ⟨a,b⟩ := hit.range base
    have r := h.fst i (by simpa)
    rw [List.getElem_map] at r
    exact ⟨_,(out.first _ (by omega)).trans r,a,by simpa using b,out.frame.child h.high (hit.val h.ledger)⟩
  · simp only [joined_clean,List.length_map,List.getElem_map]
    intro i hi
    have mem := List.getElem_mem hi
    have hit := h.knownC _ (List.mem_filter.mp mem).1
    obtain ⟨a,b⟩ := hit.range base
    have r := ids i (by simpa [pairIds])
    simp only [pairIds,List.getElem_map] at r
    exact ⟨_,r,a,by simpa using b,out.frame.child h.high (hit.val h.ledger),
      out.frame.archive h.high _ _ _ (h.paths _ mem)⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}
variable {m c : ℕ} {ids before after : List ℕ}
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)
variable {L R : List Node} {es : Entries} {F : List Key} {C : List VTKey} {z : VTKey} {pkey : Key}

theorem finish_join (pc : s.pc = 0x476c) (id : s.getReg .x9 = word t)
    (row : s.getReg .x20 = rowAddr t 0) (mid : s.getReg .x21 = word (base/2))
    (ne : t ≠ 1) (h : RawLists s t base n L R es F C) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 16+13*C.length ∧ u.pc = 0x477c ∧
      u.getReg .x10 = 0 ∧ RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x19] s u ∧
      ArrayFrame s u t (base/2) ∧
      RowResult u t base n (es.map Prod.snd) (joinedLists es F C) := by
  obtain ⟨v,sv,pv,r,mv⟩ := clean_exit pc id h.high
  rw [if_neg ne] at pv
  have len : (pairIds base es C).length = C.length := by simp [pairIds]
  have read := segment_mem h.snd mv
  have lim := h.bounds
  have cc := (mem_same mv _).trans h.cc
  obtain ⟨u,d,vu,hd,out⟩ := compact_join pv ((r _ (by decide)).trans row) h.high
    (by rw [len];exact cc) ((r _ (by decide)).trans mid)
    (by omega) (by omega) h.small read
  have eq : (pairIds base es C).filter (usable v) = (pairIds base es C).filter (usable s) :=
    copied_filter (stable_mem mv) h.small
  have done : Compacted s u t (base/2) (pairIds base es C) := by
    refine ⟨out.pc,out.ret,r.trans out.regs (by decide) (by decide),
      (ArrayFrame.ofMem mv).trans out.frame,out.fc.trans (mem_same mv _),?_,?_,?_⟩
    · rw [out.count,eq]
    · intro i hi
      rw [out.first _ hi,MachineState.getWord32,mem_same mv];rfl
    · rw [← eq];exact out.clean
  exact ⟨u,2+d,sv.trans vu,by omega,done.pc,done.ret,done.regs,done.frame,h.finish done⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
