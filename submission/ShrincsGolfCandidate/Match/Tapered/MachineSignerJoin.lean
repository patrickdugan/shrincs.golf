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
    simp only [push,Result.toState,SymState.toState_getReg,stackPushRun.res,RegFile.get,E.eval,sp]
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
      sp',a40,a48,a56,a64,a72,a80,a88,a96,a104,a112,a120,a128,a136]; exact eg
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
    Within signImage s (rowProgram p l i co ds saved) (rowCycles l)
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
    Within signImage s (seqM (fun k => residueRow p l g k co ds saved) n j) (rowCycles l*n)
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
    simp only [Result.obligs,lowerSetRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,fr,a,shft,ip',np']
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
  (if sibIndex p l/12 = g then 257 else 124017) + (7+rowCycles l*grpLeaves l g+5)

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
  refine (coefficient_group h hg).bind (e:=7+rowCycles l*grpLeaves l g+5) ?_
  intro u co c
  obtain ⟨v,hv,rv,pr,pm⟩ := group_to_rows h hg c
  have rows := row_loop (j:=0) (n:=grpLeaves l g) (by simpa only [Nat.add_zero] using rv) (by simp)
  have loop : Within signImage u
      (seqM (fun k => residueRow p l g k co ds saved) (grpLeaves l g) 0)
      (7+rowCycles l*grpLeaves l g)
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
      +rowCycles l*((List.range' start n).map (grpLeaves l)).sum+12*n := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ,List.map_cons,List.sum_cons,ih,groupCost,groupFee,Nat.mul_add]
    omega

theorem make_cost_exact (p : Pos) {l : ℕ} (hl : l < 3) :
    makeCost p l = 73+rowCycles l*N l+12*nGrps l+124017*(nGrps l-1)+257 := by
  have g := (LowerSave.sibling_index_bound (p:=p) hl).2
  rw [makeCost,group_cost_sum,group_fee_inside (Nat.zero_le _) (by omega),← List.range_eq_range',
    LowerArithmetic.total_leaves hl]
  omega

theorem remaining_calls (p : Pos) {l : ℕ} (hl : l < 3) :
    makeCost p l = ([147747800, 223262240, 131515352] : List ℕ).getD l 0 := by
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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}

theorem PeerRead.mem (h : PeerRead pass s base start L R peers) (e : u.mem = s.mem) :
    PeerRead pass u base start L R peers := by
  intro i hi
  obtain ⟨g,rd,bnd,valid⟩ := h i hi
  refine ⟨g,?_,bnd,valid.congr e⟩
  rw [MachineState.getWord32,mem_same e];exact rd

structure CleanRegs (s : MachineState) (sp ix m left right j : ℕ) : Prop where
  pc : s.pc = 0x43f0
  rsp : s.getReg .x2 = cell (addr sp) 24
  tree : s.getReg .x9 = addr ix
  lrow : s.getReg .x19 = rowAddr left 0
  row : s.getReg .x20 = rowAddr ix 0
  mid : s.getReg .x21 = word m
  rrow : s.getReg .x23 = rowAddr right 0
  current : s.getReg .x26 = word j
  clean : s.getReg .x27 = word cleanBase
  vals : s.getReg .x30 = 3288464

def cleanTemps : List Reg := [.x10,.x11,.x12,.x18,.x22,.x25]

theorem clean_launch (regs : CleanRegs s sp ix m left right j)
    (hl : left < 1024) (offset : s.getMem (rowAddr left 5) = word lo) (lim : lo ≤ 160000)
    (hj : lo/2+j < 86000) (read : s.getWord32 (ptr32 cleanBase (lo/2+j)) = BitVec.ofNat 32 g)
    (active : Child s L g cur.val) (h : BucketRow s right start (2^b)) (hb : b ≤ 10)
    (buckets : Buckets s start rbase b peers) (count : ℕ) :
    ∃ u, Steps signImage s 21 21 u ∧
      BucketStart .clean u sp ix m g count (headId (group b (cur.val.toNat % 2^b) rbase peers)) ∧
      RegsPreserved cleanTemps s u ∧ u.mem = s.mem := by
  obtain ⟨v,sv,pv,id,r1,mv⟩ := clean_read regs.pc regs.lrow hl offset lim regs.current
    regs.clean hj read active.bound
  have key := (buckets_same buckets mv) _ (Nat.mod_lt cur.val.toNat (Nat.two_pow_pos b))
  obtain ⟨u,vu,pu,ptr,_,r2,mu⟩ := clean_lookup pv ((r1 _ (by decide)).trans regs.rrow) id
    ((r1 _ (by decide)).trans regs.vals) active.bound (active.congr mv).value
    (h.move (stable_mem mv)) hb rfl key
  have r := r1.trans r2 (c:=cleanTemps) (by decide) (by decide)
  exact ⟨u,sv.trans vu,⟨pu,(r _ (by decide)).trans regs.rsp,(r _ (by decide)).trans regs.tree,
    (r _ (by decide)).trans regs.row,(r _ (by decide)).trans regs.mid,ptr,
    ⟨(r2 _ (by decide)).trans id,(r _ (by decide)).trans regs.clean⟩⟩,r,mu.trans mv⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}

def cleanKeys (b count cap : ℕ) (cur : VT) (peers : List VT) : List Key :=
  (Pass.clean.matching b cur.val peers).take (cap-count)

structure CleanTurn (s u : MachineState) (sp ix m g count rbase : ℕ) (pos : Pos) (l : ℕ)
    (arg : KeyRoot.Search.Init.Args) (b cap : ℕ) (lt rt : Tr) (L R : List Node)
    (cur : VT) (peers : List VT) (es final : Entries) : Prop where
  pc : u.pc = 0x474c
  regs : RegsPreserved (cleanTemps ++ Pass.clean.allTemps) s u
  cc : u.getMem (rowAddr ix 11) = word (count+(cleanKeys b count cap cur peers).length)
  row : Static u pos l (.join b cap lt rt) arg
  ledger : PairLedger u ix (joinBase arg b cap lt rt) L R final
  trace : ∃ w visits, w.mem = s.mem ∧ visits.map Visit.key = cleanKeys b count cap cur peers ∧
    Route .clean s (joinBase arg b cap lt rt) m g cap L R count
      (headId (group b (cur.val.toNat % 2^b) rbase peers)) visits ∧
    Journal .clean sp ix (joinBase arg b cap lt rt) m g cap L R w count es visits u final

theorem clean_invoke (input : List Node) (regs : CleanRegs s sp arg.t m left right j)
    (hl : left < 1024) (offset : s.getMem (rowAddr left 5) = word lo) (lim : lo ≤ 160000)
    (hj : lo/2+j < 86000) (read : s.getWord32 (ptr32 cleanBase (lo/2+j)) = BitVec.ofNat 32 g)
    (active : Child s L g cur.val) (h : BucketRow s right start (2^b)) (hb : b ≤ 10)
    (buckets : Buckets s start rbase b peers)
    (space : SignerInsert.Space sp) (site : SignerFill.Model.Site l (.join b cap lt rt) arg) (ne : arg.t ≠ 1)
    (row : Static s pos l (.join b cap lt rt) arg)
    (old : PairLedger s arg.t (joinBase arg b cap lt rt) L R es)
    (bound : R.length ≤ 15718) (seats : m+cap ≤ 86000)
    (room : es.length ≤ cap+count)
    (used : s.getMem (rowAddr arg.t 11) = word count)
    (ltc : count < cap)
    (peer : PeerRead .clean s (joinBase arg b cap lt rt) rbase L R peers)
    (hz : g < joinBase arg b cap lt rt) (separate : rbase+peers.length ≤ m) :
    let keys := cleanKeys b count cap cur peers
    Within signImage s (S2769.addM (context pos l input) arg.k arg.i keys es)
      (24+2834*keys.length) (fun f final => CleanTurn s f sp arg.t m g count rbase pos l arg b cap lt rt
        L R cur peers es final) := by
  obtain ⟨u,su,atStart,ru,mu⟩ := clean_launch regs hl offset lim hj read active h hb buckets count
  have chain := buckets_same buckets mu _ (Nat.mod_lt cur.val.toNat (Nat.two_pow_pos b))
  have stat := row.move site.high (Same.ofMem (z:=⟨fun _ => True,fun _ => True,fun _ => True,
    fun _ => True,True⟩) mu)
  have slots : es.length + (cleanKeys b count cap cur peers).length ≤ 2*cap := by
    rw [cleanKeys,List.length_take];omega
  have run := runChainBucket input space site ne stat (old.congr mu) bound seats slots
    ((mem_same mu _).trans used) atStart ltc.le (fun _ => ltc) chain (peer.mem mu)
    (active.congr mu) hz separate
  apply (Within.prefix_steps su run le_rfl le_rfl).weaken
  · simp only [Pass.rate,Pass.fee,cleanKeys];omega
  · rintro f final ⟨visits,keys,route,res⟩
    obtain ⟨w,mw,trace⟩ := res.trace
    have len : visits.length = (cleanKeys b count cap cur peers).length := by
      rw [← List.length_map (f:=Visit.key),keys];rfl
    refine ⟨res.pc,ru.trans res.regs (by decide) (by decide),?_,res.row,res.data,
      w,visits,mw.trans mu,keys,route.congr mu.symm,trace⟩
    rw [← len];exact res.count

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}

theorem Route.visited (path : Route pass s base m g cap L R j (headId ids) visits)
    (links : KeyRoot.Search.Links s nextBase ids) (mem : vst ∈ visits) :
    ∃ i ∈ ids, VisitAt pass s base m g i L R vst := by
  induction visits generalizing ids j with
  | nil => cases mem
  | cons v vs ih =>
    obtain ⟨_,atV,rest⟩ := path
    cases ids with
    | nil => exact (atV.nonzero rfl).elim
    | cons i ids =>
      rw [KeyRoot.Search.Links] at links
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨i,List.mem_cons_self ..,atV⟩
      have addrEq : BitVec.ofNat 32 v.next = BitVec.ofNat 32 (headId ids) :=
        atV.link.symm.trans links.2.2.1
      have a := atV.next
      have b := KeyRoot.Search.head_bounded links.2.2.2
      have eq : v.next = headId ids := by
        rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at addrEq;omega
      rw [eq] at rest
      obtain ⟨k,member,kAt⟩ := ih rest links.2.2.2 tail
      exact ⟨k,List.mem_cons_of_mem _ member,kAt⟩

theorem Child.determined (x : Child s vs g node) (z : Child s vs g y) : node = y := by
  apply index_same x.mem z.mem
  exact Nat.add_right_cancel (x.owner.symm.trans z.owner)

theorem word32_unique (hi : g < 160000) (h : id < 160000)
    (eq : BitVec.ofNat 32 g = BitVec.ofNat 32 id) : g = id := by
  rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq;omega

def UniqueVals (xs : List VT) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.val = y.val → x = y

structure CleanRefs (s : MachineState) (ix base offset : ℕ) (vs : List Node) (xs : List VT) : Prop where
  unique : UniqueVals xs
  read : ∀ i, (hi : i < xs.length) → ∃ g,
    s.getWord32 (ptr32 cleanBase (offset+i)) = BitVec.ofNat 32 g ∧ g < base ∧
    Child s vs g xs[i].val ∧ Record s ix g xs[i]

theorem CleanRefs.peer (refs : CleanRefs s ix base rbase R peers) :
    PeerRead .clean s base rbase L R peers := by
  intro i hi
  obtain ⟨g,rd,lo,valid,_⟩ := refs.read i hi
  exact ⟨g,rd,lo,valid⟩

theorem CleanRefs.lookup (refs : CleanRefs s ix base rbase R peers) (mem : zv ∈ peers)
    (key : vst.key = (cur.val,zv.val))
    (path : Route .clean s base m g cap L R j (headId (group b (cur.val.toNat % 2^b) rbase peers)) visits)
    (buckets : Buckets s start rbase b peers) (hit : vst ∈ visits) :
    vst.x = g ∧ Record s ix vst.y zv := by
  have chain := buckets _ (Nat.mod_lt cur.val.toNat (Nat.two_pow_pos b))
  obtain ⟨i,member,valid⟩ := path.visited chain.links hit
  obtain ⟨lo,hi⟩ := group_range member
  obtain ⟨id,read,_,dat,record⟩ := refs.read (i-rbase) (by omega)
  rw [Nat.add_sub_of_le lo] at read
  have eq : id = vst.y := word32_unique dat.bound valid.cy.bound (read.symm.trans valid.target)
  subst id
  have same : peers[i-rbase] = zv := by
    refine refs.unique _ (List.getElem_mem _) _ mem ?_
    exact (dat.determined valid.cy).trans (congrArg Prod.snd key)
  rw [same] at record
  exact ⟨valid.active,record⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}

theorem Journal.level (h : Journal pass sp ix base m g cap L R s j es visits f final) :
    f.getMem 1891664 = s.getMem 1891664 := by
  induction h with
  | nil => rfl
  | step valid out _ ih => exact ih.trans ((out.passage valid).globals _ (by decide))

theorem Journal.protect (h : Journal pass sp ix base m g cap L R s j es visits f final)
    (hi : id < 160000) (away : id < base ∨ base+final.length ≤ id)
    (v : SignerInsert.Value s id node) : SignerInsert.Value f id node ∧
      f.getMem (addr (childrenAt id)) = s.getMem (addr (childrenAt id)) := by
  induction h with
  | nil => exact ⟨v,rfl⟩
  | step valid out rest ih =>
    have run := out.passage valid
    have guard := run.slot
    have le := rest.prior.length_le
    obtain ⟨val,links⟩ := ih away (run.value hi (by omega) v)
    exact ⟨val,links.trans (run.children hi (by omega))⟩

theorem Journal.foreign (h : Journal pass sp arg.t (KeyRoot.Search.Init.base tree arg) m g cap L R
    s j es visits f final) (site : SignerFill.Model.Site l tree arg) (ne : arg.t ≠ 1)
    (level : s.getMem 1891664 = addr l) (fit : final.length ≤ 2*tree.cap)
    (diff : arg.t ≠ t) (old : Current s t id cur) :
    Current f t id cur ∧ f.getMem (addr (childrenAt id)) = s.getMem (addr (childrenAt id)) ∧
      f.getMem (SignerFill.field t 5) = s.getMem (SignerFill.field t 5) := by
  have bound := old.bounds
  obtain ⟨l',tr,a,there,rfl,na,lev,off,lo,up,lt,kind⟩ := old.origin
  have eq : l = l' := by
    have := site.layer
    have := there.layer
    rw [level,BitVec.toNat_eq,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at lev
    omega
  subst l'
  have sep := Alloc.apart site.atTree ne there.atTree na diff
  obtain ⟨val,links⟩ := h.protect bound.2.2 (by omega) old.value
  have b := h.row (k:=5) there.high (by decide) (.inl diff.symm)
  have c := h.row (k:=7) there.high (by decide) (.inl diff.symm)
  rw [row_at] at b c
  exact ⟨⟨val,l,tr,a,there,rfl,na,h.level.trans level,b.trans off,lo,up,by rw [show f.getMem (SignerFill.field a.t 7) = s.getMem (SignerFill.field a.t 7) from c];exact lt,kind⟩,links,b⟩

theorem Journal.descendant (h : Journal pass sp arg.t (KeyRoot.Search.Init.base tree arg) m g cap L R
    s j es visits f final) (site : SignerFill.Model.Site l tree arg) (ne : arg.t ≠ 1)
    (level : s.getMem 1891664 = addr l) (fit : final.length ≤ 2*tree.cap)
    (below : arg.t < t) (old : Record s t id cur) : Record f t id cur := by
  induction old with
  | low r off =>
    obtain ⟨row,_,b⟩ := h.foreign site ne level fit below.ne r
    exact .low row (by rw [b];exact off)
  | up r links _ _ il ir =>
    obtain ⟨row,c,_⟩ := h.foreign site ne level fit below.ne r
    exact .up row (c.trans links) (il (by omega)) (ir (by omega))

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}

theorem CleanRefs.congr (h : CleanRefs s ix base start vs xs) (e : u.mem = s.mem) :
    CleanRefs u ix base start vs xs := by
  have a : Archive s u := SignerFill.Model.Archive.low (fun q _ => mem_same e q)
  refine ⟨h.unique,?_⟩
  intro i hi
  obtain ⟨g,rd,lo,c,r⟩ := h.read _ hi
  refine ⟨g,?_,lo,c.congr e,a _ _ _ r⟩
  rw [MachineState.getWord32,mem_same e];exact rd

theorem RowResult.refs {z : Lists} (h : RowResult s ix lo n vs z)
    (bound : lo+vs.length ≤ base) (uniq : UniqueVals z.2) :
    CleanRefs s ix base (lo/2) vs z.2 := by
  refine ⟨uniq,?_⟩
  intro i hi
  obtain ⟨g,rd,_,below,c,r⟩ := h.clean _ hi
  exact ⟨g,rd,by omega,c,r⟩

theorem Journal.refs (h : Journal pass sp arg.t (KeyRoot.Search.Init.base tree arg) m g cap L R
    s j es visits f final) (site : SignerFill.Model.Site l tree arg) (ne : arg.t ≠ 1)
    (level : s.getMem 1891664 = addr l) (fit : final.length ≤ 2*tree.cap)
    (below : arg.t < t) (old : CleanRefs s t (KeyRoot.Search.Init.base tree arg) start vs xs)
    (seats : m ≤ 86000) (before : start+xs.length ≤ m) :
    CleanRefs f t (KeyRoot.Search.Init.base tree arg) start vs xs := by
  refine ⟨old.unique,?_⟩
  intro i hi
  obtain ⟨id,rd,lo,c,r⟩ := old.read _ hi
  exact ⟨id,(h.preserved (other:=.clean) (i:=start+i) (by omega) (.inr (by omega))).trans rd,
    lo,h.child lo c,h.descendant site ne level fit below r⟩

theorem Journal.buckets (h : Journal pass sp ix base m g cap L R s j es visits f final)
    (h₀ : Buckets s start rbase b peers) (bound : start+2^b ≤ 160000)
    (hi : rbase+peers.length ≤ 86000) :
    Buckets f start rbase b peers := by
  apply h₀.move
  · intro k a b;exact h.head (by omega)
  · intro k a b;exact h.tail (by omega)
  · intro k a b
    exact congrArg BitVec.toNat (h.next (i:=k) (by omega))

theorem Journal.bucketRow (h : Journal pass sp ix base m g cap L R s j es visits f final)
    (old : BucketRow s t start n) (diff : t ≠ ix) :
    BucketRow f t start n :=
  ⟨old.high,old.pos,old.limit,(h.row old.high (by decide) (.inl diff)).trans old.base,
    (h.row old.high (by decide) (.inl diff)).trans old.size⟩

theorem Journal.firstList (h : Journal .clean sp ix base m g cap L R s j es visits f final)
    (old : KeyRoot.Search.Batch.Segment s firstBase m (F.map (pairSlot base es)))
    (found : ∀ p ∈ F, Found es p) (bound : m+F.length ≤ 86000) :
    KeyRoot.Search.Batch.Segment f firstBase m (F.map (pairSlot base final)) := by
  intro i hi
  rw [List.length_map] at hi
  have rd := old i (by simpa)
  rw [List.getElem_map] at rd ⊢
  have eq := pairPrior (base:=base) h.prior (found _ (List.getElem_mem hi)).hit
  rw [eq.2]
  exact (h.preserved (other:=.first false) (i:=m+i) (by omega) (.inl (by decide))).trans rd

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}

def WrittenPair (s : MachineState) (ix base : ℕ) (es : Entries) (z : VTKey) :=
  ∃ x y, s.getMem (addr (childrenAt (pairSlot base es (pairInputKey z)))) = Unwind.children x y ∧
    Record s (2*ix) x z.1 ∧ Record s (2*ix+1) y z.2

theorem WrittenPair.mem (p : WrittenPair s ix base es z) (e : u.mem = s.mem) :
    WrittenPair u ix base es z := by
  obtain ⟨x,y,w,l,r⟩ := p
  have a : Archive s u := SignerFill.Model.Archive.low (fun q _ => mem_same e q)
  exact ⟨x,y,(mem_same e _).trans w,a _ _ _ l,a _ _ _ r⟩

theorem Journal.written (h : Journal .clean sp arg.t (joinBase arg b cap lt rt) m g cap L R
    s j es visits f final) (site : SignerFill.Model.Site l (.join b cap lt rt) arg) (ne : arg.t ≠ 1)
    (level : s.getMem 1891664 = addr l) (fit : final.length ≤ 2*cap)
    (hit : Found es (pairInputKey z)) (off : pairInputKey z ∉ visits.map Visit.key)
    (p : WrittenPair s arg.t (joinBase arg b cap lt rt) es z) :
    WrittenPair f arg.t (joinBase arg b cap lt rt) final z := by
  obtain ⟨x,y,w,leftRef,rightRef⟩ := p
  have := site.positive
  have room : joinBase arg b cap lt rt + 2*cap ≤ 158838 := (site.room ne).last
  exact ⟨x,y,(h.untouched hit.hit off (by omega)).trans w,
    h.descendant site ne level fit (by omega) leftRef,h.descendant site ne level fit (by omega) rightRef⟩

theorem Journal.new_pair (h : Journal .clean sp arg.t (joinBase arg b cap lt rt) m g cap L R
    s j es visits f final) (site : SignerFill.Model.Site l (.join b cap lt rt) arg) (ne : arg.t ≠ 1)
    (level : s.getMem 1891664 = addr l) (fit : final.length ≤ 2*cap)
    (route : Route .clean s (joinBase arg b cap lt rt) m g cap L R j
      (headId (group b (cur.val.toNat % 2^b) rbase peers)) visits)
    (buckets : Buckets s start rbase b peers) (active : Record s (2*arg.t) g cur)
    (peer : CleanRefs s (2*arg.t+1) (joinBase arg b cap lt rt) rbase R peers)
    (nd : (visits.map Visit.key).Nodup) (mem : zv ∈ peers)
    (hit : pairInputKey (cur,zv) ∈ visits.map Visit.key) :
    WrittenPair f arg.t (joinBase arg b cap lt rt) final (cur,zv) := by
  obtain ⟨v,hv,key⟩ := List.mem_map.mp hit
  obtain ⟨eq,ref⟩ := peer.lookup mem key route buckets hv
  have room : joinBase arg b cap lt rt + 2*cap ≤ 158838 := (site.room ne).last
  have written := h.links nd hv (by omega)
  have := site.positive
  rw [key,eq] at written
  exact ⟨g,v.y,written,h.descendant site ne level fit (by omega) active,
    h.descendant site ne level fit (by omega) ref⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}

theorem result_segment (h : Journal pass sp ix base m g cap L R s ps.length es visits f final)
    (read : KeyRoot.Search.Batch.Segment s pass.array m (ps.map (pairSlot base es)))
    (seen : ∀ p ∈ ps, Found es p) (limit : m+ps.length ≤ 86000)
    (keys : visits.map Visit.key = qs) :
    KeyRoot.Search.Batch.Segment f pass.array m ((ps++qs).map (pairSlot base final)) := by
  subst qs
  intro i hi
  simp only [List.length_map,List.length_append] at hi
  rw [List.getElem_map]
  by_cases lt : i < ps.length
  · rw [List.getElem_append_left lt,(pairPrior (base:=base) h.prior
      (seen _ (List.getElem_mem lt)).hit).2]
    have r := read i (by simpa)
    rw [List.getElem_map] at r
    exact (h.preserved (other:=pass) (i:=m+i) (by omega) (.inr (by omega))).trans r
  · rw [List.getElem_append_right (by omega),List.getElem_map]
    have r := h.arrays (i:=i-ps.length) (by omega)
    rw [Nat.add_sub_of_le (by omega : ps.length ≤ i)] at r
    exact r

theorem Journal.appendClean (h : Journal .clean sp ix base m g cap L R s C.length es visits f final)
    (read : KeyRoot.Search.Batch.Segment s cleanBase m (pairIds base es C))
    (seen : ∀ p ∈ C, Found es (pairInputKey p)) (limit : m+C.length ≤ 86000)
    (keys : visits.map Visit.key = D.map pairInputKey) :
    KeyRoot.Search.Batch.Segment f cleanBase m (pairIds base final (C++D)) := by
  have w : Journal .clean sp ix base m g cap L R s (C.map pairInputKey).length es visits f final := by
    rw [List.length_map];exact h
  have prior : ∀ p ∈ C.map pairInputKey, Found es p := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact seen _ hz
  have input : KeyRoot.Search.Batch.Segment s Pass.clean.array m
      ((C.map pairInputKey).map (pairSlot base es)) := by
    rw [List.map_map];exact read
  have out := result_segment w input prior (by simpa) keys
  rw [← List.map_append,List.map_map] at out
  exact out

theorem Journal.seen (h : Journal pass sp ix base m g cap L R s j es visits f final)
    (prior : ∀ p ∈ C, Found es (pairInputKey p)) (keys : visits.map Visit.key = D.map pairInputKey) :
    ∀ p ∈ C++D, Found final (pairInputKey p) := by
  intro p hp
  rcases List.mem_append.mp hp with old|new
  · exact ⟨_,(pairPrior (base:=base) h.prior (prior _ old).hit).1⟩
  · have mem : pairInputKey p ∈ visits.map Visit.key := by rw [keys];exact List.mem_map_of_mem new
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact h.found hv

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}

def slice (b j cap : ℕ) (cur : VT) (peers : List VT) :=
  (pairs b [cur] peers).take (cap-j)

theorem slice_keys (b j cap : ℕ) (cur : VT) (peers : List VT) :
    (slice b j cap cur peers).map pairInputKey = cleanKeys b j cap cur peers := by
  simp only [slice,pairs,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_take,List.map_map,cleanKeys,Pass.matching]
  rfl

theorem slice_member (h : z ∈ slice b j cap cur peers) : z.1 = cur ∧ z.2 ∈ peers := by
  have e := List.mem_of_mem_take h
  simp only [pairs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map] at e
  obtain ⟨v,mem,rfl⟩ := e
  exact ⟨rfl,(List.mem_filter.mp mem).1⟩

theorem Journal.written_append (h : Journal .clean sp arg.t (joinBase arg b cap lt rt) m g cap L R
    s j es visits f final) (site : SignerFill.Model.Site l (.join b cap lt rt) arg) (ne : arg.t ≠ 1)
    (level : s.getMem 1891664 = addr l) (fit : final.length ≤ 2*cap)
    (route : Route .clean s (joinBase arg b cap lt rt) m g cap L R j
      (headId (group b (cur.val.toNat % 2^b) rbase peers)) visits)
    (buckets : Buckets s start rbase b peers) (active : Record s (2*arg.t) g cur)
    (peer : CleanRefs s (2*arg.t+1) (joinBase arg b cap lt rt) rbase R peers)
    (nd : ((C ++ slice b j cap cur peers).map pairInputKey).Nodup)
    (keys : visits.map Visit.key = cleanKeys b j cap cur peers)
    (prior : ∀ p ∈ C, Found es (pairInputKey p))
    (paths : ∀ p ∈ C, WrittenPair s arg.t (joinBase arg b cap lt rt) es p) :
    ∀ p ∈ C ++ slice b j cap cur peers, WrittenPair f arg.t (joinBase arg b cap lt rt) final p := by
  rw [List.map_append,slice_keys,← keys,List.nodup_append] at nd
  intro p hp
  rcases List.mem_append.mp hp with old|new
  · have off : pairInputKey p ∉ visits.map Visit.key :=
      fun contra => nd.2.2 _ (List.mem_map_of_mem old) _ contra rfl
    exact h.written site ne level fit (prior _ old) off (paths p old)
  · obtain ⟨fst,snd⟩ := slice_member new
    have hit : pairInputKey p ∈ visits.map Visit.key := by
      rw [keys,← slice_keys]
      exact List.mem_map_of_mem new
    have e : p = (cur,p.2) := Prod.ext fst rfl
    rw [e] at hit ⊢
    exact h.new_pair site ne level fit route buckets active peer nd.2.1 snd hit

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
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
open KeyRoot.Search (headId)
open KeyRoot.Search.Batch (Segment)
open KeyRoot.Search.Batch (write32_range word_away)

open SignerFill.Model (Site Static)
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)

structure CleanPlan where
  sp : ℕ
  pos : Pos
  l : ℕ
  arg : KeyRoot.Search.Init.Args
  b : ℕ
  cap : ℕ
  lt : Tr
  rt : Tr
  L : List Node
  R : List Node
  src : List VT
  peers : List VT
  lo : ℕ
  start : ℕ
  rbase : ℕ
  F : List Key

namespace CleanPlan
variable (q : CleanPlan)
abbrev ix := q.arg.t
abbrev tree := Tr.join q.b q.cap q.lt q.rt
abbrev base := joinBase q.arg q.b q.cap q.lt q.rt
abbrev m := q.base/2
abbrev left := 2*q.ix
abbrev right := 2*q.ix+1
abbrev ledger (s : MachineState) (es : Entries) := PairLedger s q.ix q.base q.L q.R es
abbrev full := (pairs q.b q.src q.peers).take q.cap
abbrev add (input : List Node) (keys : List Key) (es : Entries) :=
  S2769.addM (context q.pos q.l input) q.arg.k q.arg.i keys es
abbrev regs (s : MachineState) (j : ℕ) := CleanRegs s q.sp q.ix q.m q.left q.right j

structure Safe : Prop where
  space : SignerInsert.Space q.sp
  site : SignerFill.Model.Site q.l q.tree q.arg
  ne : q.ix ≠ 1
  bits : q.b ≤ 10
  length : q.src.length ≤ 7859
  leftStart : q.lo ≤ 160000
  leftEnd : q.lo/2+q.src.length ≤ q.m
  rightEnd : q.rbase+q.peers.length ≤ q.m
  rlen : q.R.length ≤ 15718
  first : q.F.length ≤ q.cap
  unique : (q.full.map pairInputKey).Nodup

theorem Safe.room (h : q.Safe) : q.base+2*q.cap ≤ 158838 := (h.site.room h.ne).last
theorem Safe.seats (h : q.Safe) : q.m+q.cap ≤ 86000 := by have := h.room;unfold m;omega
theorem Safe.limit (h : q.Safe) : q.cap ≤ 7859 := (h.site.room h.ne).limit
theorem Safe.high (h : q.Safe) : q.ix < 1024 := h.site.high

structure Ready (s : MachineState) (C : List VTKey) (es : Entries) : Prop where
  static : Static s q.pos q.l q.tree q.arg
  data : q.ledger s es
  fit : es.length ≤ q.cap+C.length
  cs : C.length ≤ q.cap
  leftHi : q.left < 1024
  offset : s.getMem (rowAddr q.left 5) = word q.lo
  leftCount : s.getMem (rowAddr q.left 11) = word q.src.length
  source : CleanRefs s q.left q.base (q.lo/2) q.L q.src
  peers : CleanRefs s q.right q.base q.rbase q.R q.peers
  row : BucketRow s q.right q.start (2^q.b)
  buckets : Buckets s q.start q.rbase q.b q.peers
  fc : s.getMem (rowAddr q.ix 10) = word q.F.length
  cc : s.getMem (rowAddr q.ix 11) = word C.length
  knownF : ∀ p ∈ q.F, Found es p
  knownC : ∀ z ∈ C, Found es (pairInputKey z)
  fst : KeyRoot.Search.Batch.Segment s firstBase q.m (q.F.map (pairSlot q.base es))
  snd : KeyRoot.Search.Batch.Segment s cleanBase q.m (pairIds q.base es C)
  paths : ∀ z ∈ C, WrittenPair s q.ix q.base es z

end CleanPlan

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

theorem CleanPlan.Ready.mem (h : q.Ready s C es) (safe : q.Safe)
    (eq : u.mem = s.mem) : q.Ready u C es := by
  have row := h.static.move safe.high (Same.ofMem (z:=⟨fun _ => True,fun _ => True,fun _ => True,
    fun _ => True,True⟩) eq)
  refine ⟨row,h.data.congr eq,h.fit,h.cs,h.leftHi,(mem_same eq _).trans h.offset,
    (mem_same eq _).trans h.leftCount,h.source.congr eq,h.peers.congr eq,
    h.row.move (stable_mem eq),buckets_same h.buckets eq,(mem_same eq _).trans h.fc,
    (mem_same eq _).trans h.cc,h.knownF,h.knownC,?_,segment_mem h.snd eq,
    fun z hz => (h.paths _ hz).mem eq⟩
  intro i hi
  rw [MachineState.getWord32,mem_same eq]
  exact h.fst i hi

theorem CleanPlan.Ready.advance (safe : q.Safe) (h : q.Ready s C es)
    (active : Record s q.left g cur)
    (turn : CleanTurn s u q.sp q.ix q.m g C.length q.rbase q.pos q.l q.arg q.b q.cap
      q.lt q.rt q.L q.R cur q.peers es final)
    (nd : ((C ++ slice q.b C.length q.cap cur q.peers).map pairInputKey).Nodup) :
    q.Ready u (C ++ slice q.b C.length q.cap cur q.peers) final := by
  obtain ⟨w,vis,mem,keys,route,tr⟩ := turn.trace
  have old := h.mem safe mem
  have ak : Archive s w := SignerFill.Model.Archive.low (fun q _ => mem_same mem q)
  have eq := keys.trans (slice_keys ..).symm
  have len := congrArg List.length eq
  simp only [List.length_map] at len
  have room := safe.seats
  have left := safe.leftEnd
  have right := safe.rightEnd
  have level := old.static.coord.globals.1
  have cs := h.cs
  have more : C.length+(slice q.b C.length q.cap cur q.peers).length ≤ q.cap := by
    unfold slice
    rw [List.length_take];omega
  have fit : final.length ≤ q.cap+(C ++ slice q.b C.length q.cap cur q.peers).length := by
    have := tr.growth
    have := h.fit
    rw [List.length_append]
    omega
  have last : final.length ≤ 2*q.cap := by rw [List.length_append] at fit;omega
  have index := safe.site.positive
  have low : q.ix < q.left := by unfold CleanPlan.left CleanPlan.ix;omega
  have high : q.ix < q.right := by unfold CleanPlan.right CleanPlan.ix;omega
  refine ⟨turn.row,turn.ledger,fit,by rw [List.length_append];exact more,old.leftHi,
    (tr.row old.leftHi (by decide) (.inl low.ne')).trans old.offset,
    (tr.row old.leftHi (by decide) (.inl low.ne')).trans old.leftCount,
    tr.refs safe.site safe.ne level last low old.source (by omega) left,
    tr.refs safe.site safe.ne level last high old.peers (by omega) right,
    tr.bucketRow old.row high.ne',tr.buckets old.buckets old.row.limit (by omega),
    (tr.row safe.high (by decide) (.inr (by decide))).trans old.fc,?_,?_,tr.seen old.knownC eq,
    tr.firstList old.fst old.knownF (by have := safe.first;omega),
    tr.appendClean old.snd old.knownC (by omega) eq,
    tr.written_append safe.site safe.ne level last (route.congr mem) old.buckets
      (ak _ _ _ active) old.peers nd keys old.knownC old.paths⟩
  · rw [turn.cc,List.length_append,← slice_keys,List.length_map]
  · intro k hk
    exact ⟨_,(pairPrior (base:=q.base) tr.prior (h.knownF k hk).hit).1⟩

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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}


def discStartCode : List (BitVec 32) := [
  0x05063503#32, 0x050bb583#32, 0x40a00633#32, 0x4ec59e63#32]
shrincs_block discStartRun := symRun {noAlias := true} discStartCode 0x42e0#64 4
theorem discStart_at : CodeAt signImage 0x42e0#64 discStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discSetupCode : List (BitVec 32) := [
  0x00000993#32, 0xfff00613#32, 0x02065b13#32, 0x00b77c37#32,
  0x170c0c13#32, 0x00286db7#32, 0x180d8d93#32, 0x0100006f#32]
shrincs_block discSetupRun := symRun {noAlias := true} discSetupCode 0x47e8#64 8
theorem discSetup_at : CodeAt signImage 0x47e8#64 discSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discAdvanceCode : List (BitVec 32) := [
  0x00198993#32, 0x00a58633#32, 0xaec9f0e3#32]
shrincs_block discAdvanceRun := symRun {noAlias := true} discAdvanceCode 0x4808#64 3
theorem discAdvance_at : CodeAt signImage 0x4808#64 discAdvanceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discChooseCode : List (BitVec 32) := [
  0x0019fc93#32, 0x011ce633#32, 0x00461693#32, 0x00761713#32,
  0x40d706b3#32, 0x00d806b3#32, 0x0506b783#32, 0x0019d713#32,
  0xfcf77ae3#32]
shrincs_block discChooseRun := symRun {noAlias := true} discChooseCode 0x4814#64 9
theorem discChoose_at : CodeAt signImage 0x4814#64 discChooseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discActiveCode : List (BitVec 32) := [
  0x000b8913#32, 0x0286b503#32, 0x00155513#32, 0x00e50533#32,
  0x016575b3#32, 0x00259593#32, 0x00bc0733#32]
shrincs_block discActiveRun := symRun {noAlias := true} discActiveCode 0x4838#64 7
theorem discActive_at : CodeAt signImage 0x4838#64 discActiveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discReadCode : List (BitVec 32) := [
  0x00076703#32]
theorem discRead_at : CodeAt signImage 0x4854#64 discReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem discRead_fetch (s : MachineState) (h : s.pc = 0x4854) :
    fetch signImage s = some (.base (.LWU .x14 .x14 0)) := by
  rw [CodeAt.fetch_at discRead_at 0 0x00076703#32 rfl s h];rfl

def discSlotCode : List (BitVec 32) := [
  0x00371793#32, 0x00571713#32, 0x40f70733#32, 0x003237b7#32,
  0xd9078793#32, 0x00e78733#32, 0x0686b783#32, 0x00073703#32,
  0x0606b683#32, 0x016787b3#32, 0x00e7f733#32, 0x00d706b3#32,
  0x0166f6b3#32, 0x00269693#32, 0x00dd0733#32]
shrincs_block discSlotRun := symRun {noAlias := true} discSlotCode 0x4858#64 15
theorem discSlot_at : CodeAt signImage 0x4858#64 discSlotCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discHeadCode : List (BitVec 32) := [
  0x00072783#32]
theorem discHead_at : CodeAt signImage 0x4894#64 discHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem discHead_fetch (s : MachineState) (h : s.pc = 0x4894) :
    fetch signImage s = some (.base (.LW .x15 .x14 0)) := by
  rw [CodeAt.fetch_at discHead_at 0 0x00072783#32 rfl s h];rfl

def discTestCode : List (BitVec 32) := [
  0x00a638b7#32, 0x99888893#32, 0x00078a63#32]
shrincs_block discTestRun := symRun {noAlias := true} discTestCode 0x4898#64 3
theorem discTest_at : CodeAt signImage 0x4898#64 discTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discTailCode : List (BitVec 32) := [
  0x00d88733#32]
shrincs_block discTailRun := symRun {noAlias := true} discTailCode 0x48a4#64 1
theorem discTail_at : CodeAt signImage 0x48a4#64 discTailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discTailReadCode : List (BitVec 32) := [
  0x00076703#32]
theorem discTailRead_at : CodeAt signImage 0x48a8#64 discTailReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem discTailRead_fetch (s : MachineState) (h : s.pc = 0x48a8) :
    fetch signImage s = some (.base (.LWU .x14 .x14 0)) := by
  rw [CodeAt.fetch_at discTailRead_at 0 0x00076703#32 rfl s h];rfl

def discNextCode : List (BitVec 32) := [
  0x00271713#32, 0x00ed8733#32]
shrincs_block discNextRun := symRun {noAlias := true} discNextCode 0x48ac#64 2
theorem discNext_at : CodeAt signImage 0x48ac#64 discNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discAgainCode : List (BitVec 32) := [
  0x00251793#32, 0x00fc07b3#32]
shrincs_block discAgainRun := symRun {noAlias := true} discAgainCode 0x48b4#64 2
theorem discAgain_at : CodeAt signImage 0x48b4#64 discAgainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discReloadCode : List (BitVec 32) := [
  0x0007eb83#32]
theorem discReload_at : CodeAt signImage 0x48bc#64 discReloadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem discReload_fetch (s : MachineState) (h : s.pc = 0x48bc) :
    fetch signImage s = some (.base (.LWU .x23 .x15 0)) := by
  rw [CodeAt.fetch_at discReload_at 0 0x0007eb83#32 rfl s h];rfl

def discOtherCode : List (BitVec 32) := [
  0x00164613#32, 0x003b9793#32, 0x005b9813#32, 0x40f807b3#32,
  0x00323837#32, 0xd9080813#32, 0x00f807b3#32, 0x00461813#32,
  0x00761613#32, 0x41060633#32, 0x0026a837#32, 0x17880813#32,
  0x00c80633#32, 0x06863803#32, 0x0007b783#32]
shrincs_block discOtherRun := symRun {noAlias := true} discOtherCode 0x48c0#64 15
theorem discOther_at : CodeAt signImage 0x48c0#64 discOtherCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discPutCode : List (BitVec 32) := [
  0x00a72023#32]
theorem discPut_at : CodeAt signImage 0x48fc#64 discPutCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem discPut_fetch (s : MachineState) (h : s.pc = 0x48fc) :
    fetch signImage s = some (.base (.SW .x14 .x10 0)) := by
  rw [CodeAt.fetch_at discPut_at 0 0x00a72023#32 rfl s h];rfl

def discIndexCode : List (BitVec 32) := [
  0x06063603#32, 0xfff80813#32, 0x00f87733#32, 0x00d886b3#32,
  0x00c70633#32, 0x00261613#32, 0x00cd0633#32]
shrincs_block discIndexRun := symRun {noAlias := true} discIndexCode 0x4900#64 7
theorem discIndex_at : CodeAt signImage 0x4900#64 discIndexCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discMatchCode : List (BitVec 32) := [
  0x00066d03#32]
theorem discMatch_at : CodeAt signImage 0x491c#64 discMatchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem discMatch_fetch (s : MachineState) (h : s.pc = 0x491c) :
    fetch signImage s = some (.base (.LWU .x26 .x12 0)) := by
  rw [CodeAt.fetch_at discMatch_at 0 0x00066d03#32 rfl s h];rfl

def discUsedCode : List (BitVec 32) := [
  0x050a3603#32]
shrincs_block discUsedRun := symRun {noAlias := true} discUsedCode 0x4920#64 1
theorem discUsed_at : CodeAt signImage 0x4920#64 discUsedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discWriteTailCode : List (BitVec 32) := [
  0x00a6a023#32]
theorem discWriteTail_at : CodeAt signImage 0x4924#64 discWriteTailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem discWriteTail_fetch (s : MachineState) (h : s.pc = 0x4924) :
    fetch signImage s = some (.base (.SW .x13 .x10 0)) := by
  rw [CodeAt.fetch_at discWriteTail_at 0 0x00a6a023#32 rfl s h];rfl

def discClearPtrCode : List (BitVec 32) := [
  0x00bd85b3#32]
shrincs_block discClearPtrRun := symRun {noAlias := true} discClearPtrCode 0x4928#64 1
theorem discClearPtr_at : CodeAt signImage 0x4928#64 discClearPtrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discClearLinkCode : List (BitVec 32) := [
  0x0005a023#32]
theorem discClearLink_at : CodeAt signImage 0x492c#64 discClearLinkCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem discClearLink_fetch (s : MachineState) (h : s.pc = 0x492c) :
    fetch signImage s = some (.base (.SW .x11 .x0 0)) := by
  rw [CodeAt.fetch_at discClearLink_at 0 0x0005a023#32 rfl s h];rfl

def discResumeCode : List (BitVec 32) := [
  0x000a3503#32, 0x00090b93#32, 0x001ced37#32, 0xd6cd0d13#32,
  0x0026a837#32, 0x17880813#32, 0xf2843883#32, 0x9aa600e3#32]
shrincs_block discResumeRun := symRun {noAlias := true} discResumeCode 0x4934#64 8
theorem discResume_at : CodeAt signImage 0x4934#64 discResumeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def discResetCode : List (BitVec 32) := [
  0xf3043503#32, 0x05053503#32, 0x050bb583#32, 0xea9ff06f#32]
shrincs_block discResetRun := symRun {noAlias := true} discResetCode 0x4954#64 4
theorem discReset_at : CodeAt signImage 0x4954#64 discResetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem disc_row (t : ℕ) :
    2531704#64 + ((word t <<< 7) - (word t <<< 4)) = rowAddr t 0 := by
  rw [row_at]
  simp only [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_shiftLeft,addr,
    word,BitVec.toNat_ofNat,Nat.shiftLeft_eq,treeAt]
  omega

theorem disc_bit (d : ℕ) : word d &&& 1#64 = word (d%2) := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,show (1#64).toNat = 2^1-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem disc_source (high : ix < 1024) (d : ℕ) :
    word d &&& 1#64 ||| word (2*ix) = word (2*ix+d%2) := by
  rw [disc_bit,BitVec.toNat_eq,BitVec.toNat_or,word,word,word,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : d%2 < 2^64),
    Nat.mod_eq_of_lt (by omega : 2*ix < 2^64),Nat.or_comm]
  have he := Nat.shiftLeft_add_eq_or_of_lt (by omega : d%2 < 2^1) ix
  rw [Nat.shiftLeft_eq,show 2^1 = (2:ℕ) by rfl,Nat.mul_comm ix] at he
  rw [← he];omega

theorem disc_half (hd : d < 160000) : word d >>> 1 = word (d/2) := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,word,word,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

/-- Shared registers from bucket clearing through the discovery join. -/
structure DiscFrame (s : MachineState) (sp ix m : ℕ) : Prop where
  rsp : s.getReg .x2 = cell (addr sp) 24
  fp : s.getReg .x8 = cell (cell (addr sp) 24) 28
  tree : s.getReg .x9 = word ix
  row : s.getReg .x20 = rowAddr ix 0
  mid : s.getReg .x21 = word m

structure DiscCore (s : MachineState) (sp ix m : ℕ) : Prop extends DiscFrame s sp ix m where
  right : s.getReg .x23 = rowAddr (2*ix+1) 0
  keys : s.getReg .x26 = 1891692
  table : s.getReg .x16 = 2531704
  left : s.getReg .x17 = word (2*ix)

structure DiscLoop (s : MachineState) (sp ix m nl nr d : ℕ) : Prop extends DiscCore s sp ix m where
  nleft : s.getReg .x10 = word nl
  nright : s.getReg .x11 = word nr
  index : s.getReg .x19 = word d
  mask : s.getReg .x22 = 4294967295
  ids : s.getReg .x24 = word firstBase
  next : s.getReg .x27 = word nextBase

structure DiscCounts (s : MachineState) (ix nl nr : ℕ) : Prop where
  high : 2*ix+1 < 1024
  lbound : nl ≤ 7859
  rbound : nr ≤ 7859
  lcount : s.getMem (rowAddr (2*ix) 10) = word nl
  rcount : s.getMem (rowAddr (2*ix+1) 10) = word nr

theorem DiscCounts.move (r : DiscCounts s ix nl nr) (h : u.mem = s.mem) :
    DiscCounts u ix nl nr :=
  ⟨r.high,r.lbound,r.rbound,(show u.getMem _ = s.getMem _ by rw [MachineState.getMem,h];rfl).trans r.lcount,
    (show u.getMem _ = s.getMem _ by rw [MachineState.getMem,h];rfl).trans r.rcount⟩

/-- The loop increments its counter even on an absent child element. -/
theorem disc_advance (pc : s.pc = 0x4808) (a : DiscLoop s sp ix m nl nr d)
    (counts : DiscCounts s ix nl nr) (hd : d < nl+nr) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = (if d+1 < nl+nr then 0x4814 else 0x42f0) ∧
      DiscLoop u sp ix m nl nr (d+1) ∧ RegsPreserved [.x12,.x19] s u ∧ u.mem = s.mem := by
  have inc : s.getReg .x19 + 1#64 = word (d+1) := by rw [a.index];exact add_word _ _
  refine ⟨_,symRun_sound discAdvanceRun discAdvance_at s pc (by trivial),?_,
    ⟨⟨⟨a.rsp,a.fp,a.tree,a.row,a.mid⟩,a.right,a.keys,a.table,a.left⟩,a.nleft,a.nright,
      inc,a.mask,a.ids,a.next⟩,
    SymState.regsPreserved (st:=discAdvanceRun.res.st) rfl _ _,rfl⟩
  change (if !(s.getReg .x19 + 1#64).ult (s.getReg .x11 + s.getReg .x10)
    then 0x42f0#64 else 0x4814#64) = _
  rw [inc,a.nright,a.nleft,add_word]
  have iff : (word (d+1)).ult (word (nr+nl)) = true ↔ d+1 < nl+nr := by
    have := counts.rbound
    have := counts.lbound
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  simp only [Bool.not_eq_eq_eq_not,Bool.not_true,← Bool.not_eq_true,iff]
  by_cases low : d+1 < nl+nr <;> simp only [low,not_true_eq_false,not_false_eq_true,if_pos,if_neg] <;> rfl

theorem disc_begin (pc : s.pc = 0x42e0) (a : DiscCore s sp ix m)
    (left : s.getReg .x12 = rowAddr (2*ix) 0) (counts : DiscCounts s ix nl nr) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 12 ∧
      (if nl+nr = 0 then u.pc = 0x42f0 ∧ DiscCore u sp ix m
       else u.pc = 0x4814 ∧ DiscLoop u sp ix m nl nr 0) ∧
      RegsPreserved [.x10,.x11,.x12,.x19,.x22,.x24,.x27] s u ∧ u.mem = s.mem := by
  have ol : rowAddr (2*ix) 0 + 80#64 = rowAddr (2*ix) 10 := row_offset _ 10
  have orr : rowAddr (2*ix+1) 0 + 80#64 = rowAddr (2*ix+1) 10 := row_offset _ 10
  have ho : discStartRun.res.obligs s := by
    simp only [Result.obligs,discStartRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      left,a.right,ol,orr]
    exact ⟨row_valid counts.high (by decide),row_valid (by have := counts.high;omega) (by decide)⟩
  let v := discStartRun.res.toState s
  have step := symRun_sound discStartRun discStart_at s pc ho
  have l : v.getReg .x10 = word nl := by
    change s.getMem (s.getReg .x12 + 80#64) = _
    rw [left,ol,counts.lcount]
  have r : v.getReg .x11 = word nr := by
    change s.getMem (s.getReg .x23 + 80#64) = _
    rw [a.right,orr,counts.rcount]
  have branch : v.pc = if nl+nr = 0 then 0x42f0 else 0x47e8 := by
    change (if v.getReg .x11 != 0#64 - v.getReg .x10 then 0x47e8#64 else 0x42f0#64) = _
    have iff : word nr = 0#64 - word nl ↔ nl+nr = 0 := by
      have := counts.lbound
      have := counts.rbound
      rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_sub,
        BitVec.toNat_zero,BitVec.toNat_ofNat];omega
    simp only [l,r,bne_iff_ne,ne_eq,iff,ite_not];rfl
  have rg : RegsPreserved [.x10,.x11,.x12,.x19,.x22,.x24,.x27] s v := SymState.regsPreserved rfl _ _
  by_cases e : nl+nr = 0
  · rw [if_pos e] at branch
    exact ⟨v,4,step,by decide,by rw [if_pos e];exact ⟨branch,
      ⟨⟨a.rsp,a.fp,a.tree,a.row,a.mid⟩,a.right,a.keys,a.table,a.left⟩⟩,rg,rfl⟩
  rw [if_neg e] at branch
  let u := discSetupRun.res.toState v
  have hs := symRun_sound discSetupRun discSetup_at v branch (by trivial)
  have rg' : RegsPreserved [.x19,.x12,.x22,.x24,.x27] v u := SymState.regsPreserved rfl _ _
  refine ⟨u,12,step.trans hs,by decide,?_,rg.trans rg' (by decide) (by decide),rfl⟩
  rw [if_neg e]
  exact ⟨rfl,⟨⟨⟨a.rsp,a.fp,a.tree,a.row,a.mid⟩,a.right,a.keys,a.table,a.left⟩,l,r,rfl,rfl,rfl,rfl⟩⟩
def discSize (nl nr d : ℕ) := if d%2 = 0 then nl else nr

structure DiscPick (s : MachineState) (sp ix m nl nr d : ℕ) : Prop extends DiscLoop s sp ix m nl nr d where
  source : s.getReg .x12 = word (2*ix+d%2)
  srcRow : s.getReg .x13 = rowAddr (2*ix+d%2) 0
  localId : s.getReg .x14 = word (d/2)
  bit : s.getReg .x25 = word (d%2)

theorem DiscCounts.active (a : DiscCounts s ix nl nr) (d : ℕ) :
    discSize nl nr d ≤ 7859 ∧
    s.getMem (rowAddr (2*ix+d%2) 10) = word (discSize nl nr d) := by
  unfold discSize
  split
  · next h => rw [h];exact ⟨a.lbound,a.lcount⟩
  · next h => rw [show d%2 = 1 by omega];exact ⟨a.rbound,a.rcount⟩

/-- The even iterations discover a left child, the odd ones a right child. -/
theorem disc_choose (pc : s.pc = 0x4814) (a : DiscLoop s sp ix m nl nr d)
    (counts : DiscCounts s ix nl nr) (hd : d < nl+nr) :
    ∃ u, Steps signImage s 9 9 u ∧
      u.pc = (if d/2 < discSize nl nr d then 0x4838 else 0x4808) ∧
      DiscPick u sp ix m nl nr d ∧
      RegsPreserved [.x12,.x13,.x14,.x15,.x25] s u ∧ u.mem = s.mem := by
  have high := counts.high
  have small : d < 160000 := by have := counts.lbound;have := counts.rbound;omega
  let idx := (s.getReg .x19 &&& 1#64) ||| s.getReg .x17
  let row := s.getReg .x16 + ((idx <<< 7) - (idx <<< 4))
  have src : idx = word (2*ix+d%2) := by
    unfold idx;rw [a.index,a.left,disc_source (by omega)]
  have ptr : row = rowAddr (2*ix+d%2) 0 := by unfold row;rw [src,a.table];exact disc_row _
  have off : row + 80#64 = rowAddr (2*ix+d%2) 10 := by rw [ptr];exact row_offset _ 10
  have ho : discChooseRun.res.obligs s := by
    simp only [Result.obligs,discChooseRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (row + 80#64) 8 = true
    rw [off];exact row_valid (by omega) (by decide)
  have bit : s.getReg .x19 &&& 1#64 = word (d%2) := by rw [a.index,disc_bit]
  have div : s.getReg .x19 >>> 1 = word (d/2) := by rw [a.index,disc_half small]
  refine ⟨_,symRun_sound discChooseRun discChoose_at s pc ho,?_,
    ⟨⟨⟨⟨a.rsp,a.fp,a.tree,a.row,a.mid⟩,a.right,a.keys,a.table,a.left⟩,
      a.nleft,a.nright,a.index,a.mask,a.ids,a.next⟩,src,ptr,div,bit⟩,
      SymState.regsPreserved (st:=discChooseRun.res.st) rfl _ _,rfl⟩
  change (if !(s.getReg .x19 >>> 1).ult (s.getMem (row + 80#64))
    then 0x4808#64 else 0x4838#64) = _
  obtain ⟨bound,read⟩ := counts.active d
  rw [off,read,div]
  have iff : (word (d/2)).ult (word (discSize nl nr d)) = true ↔ d/2 < discSize nl nr d := by
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  simp only [Bool.not_eq_eq_eq_not,Bool.not_true,← Bool.not_eq_true,iff]
  by_cases low : d/2 < discSize nl nr d <;>
    simp only [low,not_true_eq_false,not_false_eq_true,if_pos,if_neg] <;> rfl
/-- Registers retained during a complete discovery bucket. -/
structure DiscSaved (s : MachineState) (sp ix m d : ℕ) : Prop extends DiscFrame s sp ix m where
  right : s.getReg .x18 = rowAddr (2*ix+1) 0
  index : s.getReg .x19 = word d
  mask : s.getReg .x22 = 4294967295
  ids : s.getReg .x24 = word firstBase
  next : s.getReg .x27 = word nextBase

theorem DiscSaved.move {flip : Bool} (a : DiscSaved s sp ix m d)
    (p : RegsPreserved (Pass.first flip).allTemps s u) : DiscSaved u sp ix m d :=
  ⟨⟨(p _ (by cases flip <;> decide)).trans a.rsp,(p _ (by cases flip <;> decide)).trans a.fp,(p _ (by cases flip <;> decide)).trans a.tree,
      (p _ (by cases flip <;> decide)).trans a.row,(p _ (by cases flip <;> decide)).trans a.mid⟩,
    (p _ (by cases flip <;> decide)).trans a.right,(p _ (by cases flip <;> decide)).trans a.index,
    (p _ (by cases flip <;> decide)).trans a.mask,(p _ (by cases flip <;> decide)).trans a.ids,(p _ (by cases flip <;> decide)).trans a.next⟩
/-- A full parent jumps immediately to the next clear. Otherwise the two
child counts are reloaded before taking the shared increment. -/
theorem disc_resume (pc : s.pc = 0x4934) (a : DiscSaved s sp ix m d)
    (used : s.getReg .x12 = word j) (size : s.getMem (rowAddr ix 0) = word cap)
    (le : j ≤ cap) (limit : cap ≤ 7859) (counts : DiscCounts s ix nl nr)
    (stack : room (cell (addr sp) 24) 28)
    (left : s.getMem (cell (cell (addr sp) 24) 1) = word (2*ix))
    (ptr : s.getMem (cell (cell (addr sp) 24) 2) = rowAddr (2*ix) 0) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 12 ∧
      (if j = cap then u.pc = 0x42f0 ∧ DiscCore u sp ix m
       else u.pc = 0x4808 ∧ DiscLoop u sp ix m nl nr d) ∧
      RegsPreserved [.x10,.x11,.x16,.x17,.x23,.x26] s u ∧ u.mem = s.mem := by
  have hi := counts.high
  have ho : discResumeRun.res.obligs s := by
    simp only [Result.obligs,discResumeRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      a.fp,slot1,a.row,show 0#64 = (0:Word) from rfl,add_zero]
    exact ⟨cell_valid stack (by decide),row_valid (by omega) (by decide)⟩
  let v := discResumeRun.res.toState s
  have step := symRun_sound discResumeRun discResume_at s pc ho
  have p : v.pc = if j = cap then 0x42f0 else 0x4954 := by
    change (if s.getReg .x12 == s.getMem (s.getReg .x20) then 0x42f0#64 else 0x4954#64) = _
    have iff : word j = word cap ↔ j = cap := by
      rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
    simp only [beq_iff_eq,used,a.row,size,iff];rfl
  have saved : v.getReg .x17 = word (2*ix) := by
    change s.getMem (s.getReg .x8 + 18446744073709551400#64) = _
    rw [a.fp,slot1,left]
  have core : DiscCore v sp ix m := ⟨⟨a.rsp,a.fp,a.tree,a.row,a.mid⟩,a.right,rfl,rfl,saved⟩
  have rg : RegsPreserved [.x10,.x11,.x16,.x17,.x23,.x26] s v := SymState.regsPreserved rfl _ _
  by_cases e : j = cap
  · rw [if_pos e] at p
    exact ⟨v,8,step,by decide,by rw [if_pos e];exact ⟨p,core⟩,rg,rfl⟩
  rw [if_neg e] at p
  have ol : rowAddr (2*ix) 0 + 80#64 = rowAddr (2*ix) 10 := row_offset _ 10
  have orr : rowAddr (2*ix+1) 0 + 80#64 = rowAddr (2*ix+1) 10 := row_offset _ 10
  have read : v.getMem (cell (cell (addr sp) 24) 2) = rowAddr (2*ix) 0 := ptr
  have ho' : discResetRun.res.obligs v := by
    simp only [Result.obligs,discResetRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      core.fp,core.right,slot2,read,ol,orr]
    exact ⟨row_valid hi (by decide),row_valid (by omega) (by decide),cell_valid stack (by decide)⟩
  let u := discResetRun.res.toState v
  have l : u.getReg .x10 = word nl := by
    change v.getMem (v.getMem (v.getReg .x8 + 18446744073709551408#64) + 80#64) = _
    rw [core.fp,slot2,read,ol];exact counts.lcount
  have r : u.getReg .x11 = word nr := by
    change v.getMem (v.getReg .x23 + 80#64) = _
    rw [core.right,orr];exact counts.rcount
  have rg' : RegsPreserved [.x10,.x11] v u := SymState.regsPreserved rfl _ _
  refine ⟨u,12,step.trans (symRun_sound discResetRun discReset_at v p ho'),by decide,?_,
    rg.trans rg' (by decide) (by decide),rfl⟩
  rw [if_neg e]
  exact ⟨rfl,⟨⟨⟨a.rsp,a.fp,a.tree,a.row,a.mid⟩,a.right,rfl,rfl,saved⟩,l,r,
    a.index,a.mask,a.ids,a.next⟩⟩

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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

/-- Load the physical ID at offset d/2 in the selected discovery array. -/
theorem disc_load (pc : s.pc = 0x4838) (a : DiscPick s sp ix m nl nr d)
    (ht : 2*ix+d%2 < 1024)
    (first : s.getMem (rowAddr (2*ix+d%2) 5) = word lo) (low : lo < 160000)
    (index : i = lo/2+d/2) (small : i < 86000)
    (read : s.getWord32 (ptr32 firstBase i) = BitVec.ofNat 32 g) (hg : g < 160000) :
    ∃ v, Steps signImage s 8 8 v ∧ v.pc = 0x4858 ∧
      v.getReg .x10 = word i ∧ v.getReg .x11 = addr (4*i) ∧ v.getReg .x14 = addr g ∧
      v.getReg .x18 = rowAddr (2*ix+1) 0 ∧
      RegsPreserved [.x10,.x11,.x14,.x18] s v ∧ v.mem = s.mem := by
  have off : rowAddr (2*ix+d%2) 0 + 40#64 = rowAddr (2*ix+d%2) 5 := row_offset _ 5
  have ho : discActiveRun.res.obligs s := by
    simp only [Result.obligs,discActiveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.srcRow,off]
    exact row_valid ht (by decide)
  let u := discActiveRun.res.toState s
  have su := symRun_sound discActiveRun discActive_at s pc ho
  have id : u.getReg .x10 = word i := by
    change (s.getMem (s.getReg .x13 + 40#64) >>> 1) + s.getReg .x14 = _
    rw [a.srcRow,off,first,disc_half low,a.localId,add_word,index]
  have sh : u.getReg .x11 = addr (4*i) := by
    change ((u.getReg .x10 &&& s.getReg .x22) <<< 2) = _
    rw [id,a.mask,mask_id (by omega)];exact shift4addr (by omega)
  have ptr : u.getReg .x14 = ptr32 firstBase i := by
    change s.getReg .x24 + u.getReg .x11 = _
    rw [a.ids,sh];exact add_word _ _
  have step := readUnsigned (discRead_fetch u rfl) ptr read (ptr32_valid firstRoom small) hg
  let v := (u.setReg .x14 (addr g)).setPC (u.pc+4#64)
  have r : RegsPreserved [.x10,.x11,.x14,.x18] s u := SymState.regsPreserved rfl _ _
  have t : RegsPreserved [.x14] u v :=
    setReg_regsPreserved (clob:=[.x14]) (rd:=.x14) (by decide) u (addr g)
  exact ⟨v,su.trans step,rfl,id,sh,rfl,a.right,r.trans t (by decide) (by decide),rfl⟩

theorem disc_slot (pc : s.pc = 0x4858) (src : s.getReg .x13 = rowAddr t 0)
    (id : s.getReg .x14 = addr g) (mask : s.getReg .x22 = 4294967295)
    (keys : s.getReg .x26 = 1891692) (hg : g < 160000) (val : SignerInsert.Value s g node)
    (row : BucketRow s t start (2^b)) (hb : b ≤ 10) (eq : k = start+node.toNat%2^b) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = 0x4894 ∧
      u.getReg .x13 = addr (4*k) ∧ u.getReg .x14 = key k ∧
      RegsPreserved [.x13,.x14,.x15] s u ∧ u.mem = s.mem := by
  have hk : k < 160000 := by
    have := row.limit;have := Nat.mod_lt node.toNat (Nat.two_pow_pos b);omega
  have off : rowAddr t 0 + 96#64 = rowAddr t 12 := row_offset _ 12
  have sz : rowAddr t 0 + 104#64 = rowAddr t 13 := row_offset _ 13
  let atVal := ((s.getReg .x14 <<< 5)-(s.getReg .x14 <<< 3)) + 3288464#64
  have ptr : atVal = addr (valueAt g) := by unfold atVal;rw [id,add_comm,SignerInsert.childAddr]
  have ho : discSlotRun.res.obligs s := by
    simp only [Result.obligs,discSlotRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      src,off,sz]
    refine ⟨row_valid row.high (by decide),?_,row_valid row.high (by decide)⟩
    change accessValid atVal 8 = true
    rw [ptr];exact (Unwind.valueValid hg).1.valid
  let u := discSlotRun.res.toState s
  have idx : u.getReg .x13 = addr (4*k) := by
    change (((((s.getMem (s.getReg .x13 + 104#64) + s.getReg .x22) &&&
      s.getMem atVal) + s.getMem (s.getReg .x13 + 96#64)) &&& s.getReg .x22) <<< 2) = _
    rw [src,sz,off,row.base,row.size,mask,ptr]
    change (bucketIndex (2^b) start (s.getMem (addr (valueAt g))) <<< 2) = _
    rw [index_value val hb row.limit,← eq];exact shift4addr hk
  have rg : RegsPreserved [.x13,.x14,.x15] s u := SymState.regsPreserved rfl _ _
  refine ⟨u,symRun_sound discSlotRun discSlot_at s pc ho,rfl,idx,?_,rg,rfl⟩
  change s.getReg .x26 + u.getReg .x13 = _
  rw [keys,idx];exact Walk.plus keysBase _
theorem disc_dest (pc : s.pc = 0x4894) (off : s.getReg .x13 = addr (4*k))
    (keyAt : s.getReg .x14 = key k)
    (next : s.getReg .x27 = 2646400) (hk : k < 160000)
    (ht : BoundedTail s k) (he : (entry s k).toNat < 160000) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 8 ∧ u.pc = 0x48b4 ∧ u.getReg .x14 = dest s k ∧ u.getReg .x17 = 10889624 ∧
      RegsPreserved [.x14,.x15,.x17] s u ∧ u.mem = s.mem := by
  have hf : fetch signImage s = some (.base (.LW .x15 .x14 0)) :=
    discHead_fetch s pc
  have read : s.getWord32 (key k) = BitVec.ofNat 32 (entry s k).toNat :=
    by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl
  have sw := readSigned hf keyAt read (SignerFill.keyBounds hk).1.valid he
  let v := (s.setReg .x15 (addr (entry s k).toNat)).setPC (s.pc+4#64)
  have pv : v.pc = 0x4898 := by change s.pc + 4#64 = _;rw [pc];rfl
  have bs := symRun_sound discTestRun discTest_at v pv (by trivial)
  let w := discTestRun.res.toState v
  have branch : w.pc = if entry s k = 0 then 0x48b4 else 0x48a4 := by
    change (if addr (entry s k).toNat == 0#64 then 0x48b4#64 else 0x48a4#64) = _
    have eq : (entry s k).toNat = 0 ↔ entry s k = 0 := by rw [BitVec.toNat_eq];rfl
    simp only [beq_iff_eq,idNonzero he,eq];split <;> rfl
  have av : RegsPreserved [.x14,.x15,.x17] s v :=
    setReg_regsPreserved (clob:=[.x14,.x15,.x17]) (rd:=.x15) (by decide) s (addr (entry s k).toNat)
  have aw : RegsPreserved [.x14,.x15,.x17] v w := SymState.regsPreserved rfl _ _
  have a := av.trans aw (c:=[.x14,.x15,.x17]) (by decide) (by decide)
  by_cases e : entry s k = 0
  · rw [if_pos e] at branch
    exact ⟨w,4,sw.trans bs,by decide,branch,by rw [dest,if_pos e];exact keyAt,rfl,a,rfl⟩
  rw [if_neg e] at branch
  have tgt := symRun_sound discTailRun discTail_at w branch (by trivial)
  let z := discTailRun.res.toState w
  have ptr : z.getReg .x14 = tail k := by
    change 10889624#64 + s.getReg .x13 = _
    rw [off];exact Walk.plus SignerFill.hitsBase (4*k)
  have f : fetch signImage z = some (.base (.LWU .x14 .x14 0)) :=
    discTailRead_fetch z rfl
  have read' : z.getWord32 (tail k) = BitVec.ofNat 32 (lastId s k) :=
    by rw [lastId,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl
  have lw := readUnsigned f ptr read' (SignerFill.tailBounds hk).1.valid (ht e)
  let y := (z.setReg .x14 (addr (lastId s k))).setPC (z.pc+4#64)
  have l := symRun_sound discNextRun discNext_at y rfl (by trivial)
  have b : RegsPreserved [.x14,.x15,.x17] w z := SymState.regsPreserved rfl _ _
  have c : RegsPreserved [.x14,.x15,.x17] z y :=
    setReg_regsPreserved (clob:=[.x14,.x15,.x17]) (rd:=.x14) (by decide) z (addr (lastId s k))
  have d : RegsPreserved [.x14,.x15,.x17] y (discNextRun.res.toState y) := SymState.regsPreserved rfl _ _
  refine ⟨_,8,(((sw.trans bs).trans tgt).trans lw).trans l,by decide,rfl,?_,rfl,?_,rfl⟩
  · change s.getReg .x27 + (addr (lastId s k) <<< 2) = _
    rw [next,shift4addr (ht e),dest,if_neg e]
    exact Walk.plus SignerFill.nextBase _
  · exact (a.trans b (c:=[.x14,.x15,.x17]) (by decide) (by decide)).trans
      (c.trans d (c:=[.x14,.x15,.x17]) (by decide) (by decide)) (by decide) (by decide)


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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

/-- XOR on the low bit moves between the two child rows. -/
theorem disc_xor (hi : ix < 1024) (d : ℕ) :
    word (2*ix+d%2) ^^^ 1#64 = word (2*ix+(1-d%2)) := by
  rw [BitVec.toNat_eq,BitVec.toNat_xor,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2*ix+d%2 < 2^64),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 1 < 2^64)]
  have div : ((2*ix+d%2) ^^^ 1)/2 = ix := by
    rw [Nat.xor_div_two,show (1:ℕ)/2 = 0 by rfl,Nat.xor_zero];omega
  have one := Nat.xor_mod_two_eq_one (a:=2*ix+d%2) (b:=1)
  omega

theorem disc_reload (pc : s.pc = 0x48b4) (index : s.getReg .x10 = word i)
    (base : s.getReg .x24 = word firstBase) (small : i < 86000)
    (read : s.getWord32 (ptr32 firstBase i) = BitVec.ofNat 32 g) (hg : g < 160000) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x48c0 ∧ u.getReg .x23 = addr g ∧
      RegsPreserved [.x15,.x23] s u ∧ u.mem = s.mem := by
  let v := discAgainRun.res.toState s
  have vs := symRun_sound discAgainRun discAgain_at s pc (by trivial)
  have ptr : v.getReg .x15 = ptr32 firstBase i := by
    change s.getReg .x24 + (s.getReg .x10 <<< 2) = _
    rw [base,index,add_comm,ptr_word]
  have step := readUnsigned (discReload_fetch v rfl) ptr read (ptr32_valid firstRoom small) hg
  let u := (v.setReg .x23 (addr g)).setPC (v.pc+4#64)
  have rg : RegsPreserved [.x15] s v := SymState.regsPreserved rfl _ _
  have ru : RegsPreserved [.x23] v u :=
    setReg_regsPreserved (clob:=[.x23]) (rd:=.x23) (by decide) v (addr g)
  exact ⟨u,vs.trans step,rfl,rfl,rg.trans ru (by decide) (by decide),rfl⟩

theorem disc_other (pc : s.pc = 0x48c0) (src : s.getReg .x12 = word (2*ix+d%2))
    (id : s.getReg .x23 = addr g) (hg : g < 160000)
    (row : BucketRow s (2*ix+(1-d%2)) start (2^b)) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = 0x48fc ∧
      u.getReg .x12 = rowAddr (2*ix+(1-d%2)) 0 ∧ u.getReg .x16 = word (2^b) ∧
      u.getReg .x15 = s.getMem (addr (valueAt g)) ∧
      RegsPreserved [.x12,.x15,.x16] s u ∧ u.mem = s.mem := by
  let op := s.getReg .x12 ^^^ 1#64
  let target := ((op <<< 7) - (op <<< 4)) + 2531704#64
  let atVal := ((s.getReg .x23 <<< 5) - (s.getReg .x23 <<< 3)) + 3288464#64
  have ptr : atVal = addr (valueAt g) := by unfold atVal;rw [id,add_comm,SignerInsert.childAddr]
  have eq : target = rowAddr (2*ix+(1-d%2)) 0 := by
    unfold target op
    rw [src,disc_xor (by have := row.high;omega),add_comm,disc_row]
  let cell13 := ((op <<< 7) - (op <<< 4)) + 2531808#64
  have size : cell13 = rowAddr (2*ix+(1-d%2)) 13 := by
    rw [← row_offset _ 13,← eq];unfold target cell13;rw [add_assoc];rfl
  have ho : discOtherRun.res.obligs s := by
    simp only [Result.obligs,discOtherRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid atVal 8 = true ∧ accessValid cell13 8 = true
    rw [ptr,size];exact ⟨(Unwind.valueValid hg).1.valid,row_valid row.high (by decide)⟩
  refine ⟨_,symRun_sound discOtherRun discOther_at s pc ho,rfl,eq,?_,?_,
    SymState.regsPreserved (st:=discOtherRun.res.st) rfl _ _,rfl⟩
  · change s.getMem cell13 = _
    rw [size,row.size]
  · change s.getMem atVal = _
    rw [ptr]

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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

theorem disc_link_entry (i : ℕ) (hk : k < 160000) (ht : BoundedTail s k)
    (ho : q < 160000) (sep : q ≠ k) :
    entry (SignerFill.link s k i) q = entry s q := by
  have a := SignerFill.keyBounds ho
  have hq : (key q).toNat % 4 = 0 := by rw [key,a.1.nat];exact a.1.mod
  have p : (dest s k).toNat % 4 = 0 ∧ key q ≠ dest s k := by
    unfold dest
    split
    · have h := SignerFill.keyBounds hk
      rw [ne_eq,BitVec.toNat_eq,key,key,h.1.nat,a.1.nat]
      exact ⟨h.1.mod,by omega⟩
    · next e =>
      have h := SignerFill.linkBounds (ht e)
      rw [ne_eq,BitVec.toNat_eq,key,linkAt,h.1.nat,a.1.nat]
      exact ⟨h.1.mod,by omega⟩
  exact Search.store32_other _ _ _ _ p.1 hq p.2

theorem disc_link_row (i : ℕ) (hk : k < 160000) (ht : BoundedTail s k)
    (high : ix < 1024) (hj : j < 14) :
    (SignerFill.link s k i).getMem (rowAddr ix j) = s.getMem (rowAddr ix j) := by
  rw [row_at];exact SignerFill.linkField high hj hk ht

theorem disc_match (pc : s.pc = 0x48fc)
    (index : s.getReg .x10 = addr i) (src : s.getReg .x14 = dest s k)
    (offset : s.getReg .x13 = addr (4*k)) (keys : s.getReg .x26 = 1891692)
    (tails : s.getReg .x17 = 10889624)
    (target : s.getReg .x12 = rowAddr t 0) (slots : s.getReg .x16 = word (2^b))
    (value : s.getReg .x15 = s.getMem (addr (valueAt g))) (val : SignerInsert.Value s g node)
    (row : BucketRow s t start (2^b)) (hb : b ≤ 10) (eq : q = start+node.toNat%2^b)
    (hk : k < 160000) (ht : BoundedTail s k) (sep : q ≠ k)
    (hd : entry s q = BitVec.ofNat 32 z) (hz : z < 160000) :
    ∃ u, Steps signImage s 9 9 u ∧ u.pc = 0x4920 ∧
      u.getReg .x13 = tail k ∧ u.getReg .x26 = addr z ∧
      RegsPreserved [.x12,.x13,.x14,.x16,.x26] s u ∧ u.mem = (SignerFill.link s k i).mem := by
  have hq : q < 160000 := by
    have := row.limit;have := Nat.mod_lt node.toNat (Nat.two_pow_pos b);omega
  have dst : s.getReg .x14 + signExtend12 0#12 = dest s k := (BitVec.add_zero _).trans src
  have sw := sw_step (discPut_fetch s pc) dst index (SignerFill.destValid hk ht).1
  rw [pc,show (addr i).truncate 32 = BitVec.ofNat 32 i from trunc_word i] at sw
  let v := (SignerFill.link s k i).setPC 0x4900
  have sv : Steps signImage s 1 1 v := sw
  have off : v.getReg .x12 + 96#64 = rowAddr t 12 := by
    change s.getReg .x12 + 96#64 = _
    rw [target];exact row_offset _ 12
  have ho : discIndexRun.res.obligs v := by
    simp only [Result.obligs,discIndexRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid row.high (by decide)
  have read : v.getMem (rowAddr t 12) = word start :=
    (disc_link_row i hk ht row.high (by decide)).trans row.base
  let w := discIndexRun.res.toState v
  have vw := symRun_sound discIndexRun discIndex_at v rfl ho
  have ptr : w.getReg .x12 = key q := by
    change s.getReg .x26 + (((((s.getReg .x16 + 18446744073709551615#64) &&&
      s.getReg .x15) + v.getMem (v.getReg .x12+96#64)) <<< 2)) = _
    rw [off,read,slots,keys,value]
    change 1891692#64 + (SignerFill.slotWord (word (2^b)) (word start)
      (s.getMem (addr (valueAt g))) <<< 2) = _
    rw [← bucket_index row.pos row.limit,index_value val hb row.limit,← eq]
    change 1891692#64 + (addr q <<< 2) = _
    rw [shift4addr hq];exact Walk.plus keysBase _
  have th : w.getReg .x13 = tail k := by
    change s.getReg .x17 + s.getReg .x13 = _
    rw [tails,offset];exact Walk.plus SignerFill.hitsBase _
  have wd : w.getWord32 (key q) = BitVec.ofNat 32 z := (disc_link_entry i hk ht hq sep).trans hd
  have lw := readUnsigned (discMatch_fetch w rfl) ptr wd (SignerFill.keyBounds hq).1.valid hz
  let u := (w.setReg .x26 (addr z)).setPC (w.pc+4#64)
  have r : RegsPreserved [.x12,.x13,.x14,.x16] s w :=
    SymState.regsPreserved (st:=discIndexRun.res.st) rfl v _
  have r' : RegsPreserved [.x26] w u :=
    setReg_regsPreserved (clob:=[.x26]) (rd:=.x26) (by decide) w (addr z)
  exact ⟨u,(sv.trans vw).trans lw,rfl,th,rfl,r.trans r' (by decide) (by decide),rfl⟩
/-- Store the new tail and terminate the new link only after reading the
opposite head and the number of occupied parent slots. -/
theorem disc_close (pc : s.pc = 0x4920)
    (index : s.getReg .x10 = addr i) (ptr : s.getReg .x13 = tail k)
    (offset : s.getReg .x11 = addr (4*i)) (next : s.getReg .x27 = 2646400)
    (parent : s.getReg .x20 = rowAddr ix 0) (used : s.getMem (rowAddr ix 10) = word j)
    (hk : k < 160000) (hi : i < 86000) (high : ix < 1024) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x4930 ∧ u.getReg .x12 = word j ∧
      RegsPreserved [.x11,.x12] s u ∧ u.mem = (SignerFill.clearLink (SignerFill.setTail s k i) i).mem := by
  have off : s.getReg .x20 + 80#64 = rowAddr ix 10 := by rw [parent];exact row_offset _ 10
  have ho : discUsedRun.res.obligs s := by
    simp only [Result.obligs,discUsedRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid high (by decide)
  let v := discUsedRun.res.toState s
  have sv := symRun_sound discUsedRun discUsed_at s pc ho
  have cnt : v.getReg .x12 = word j := by
    change s.getMem (s.getReg .x20+80#64) = _
    rw [off,used]
  have dst : v.getReg .x13 + signExtend12 0#12 = tail k := (BitVec.add_zero _).trans ptr
  have sw := sw_step (discWriteTail_fetch v rfl) dst index (SignerFill.tailBounds hk).1.valid
  rw [show (addr i).truncate 32 = BitVec.ofNat 32 i from trunc_word i] at sw
  let w := (SignerFill.setTail v k i).setPC 0x4928
  have vw : Steps signImage v 1 1 w := sw
  let z := discClearPtrRun.res.toState w
  have wz := symRun_sound discClearPtrRun discClearPtr_at w rfl (by trivial)
  have atLink : z.getReg .x11 = linkAt i := by
    change s.getReg .x27 + s.getReg .x11 = _
    rw [next,offset];exact Walk.plus SignerFill.nextBase _
  have sw' := sw_zero (discClearLink_fetch z rfl) atLink (SignerFill.linkBounds (by omega)).1.valid
  let u := (SignerFill.clearLink z i).setPC 0x4930
  have rg : RegsPreserved [.x12] s w := SymState.regsPreserved (st:=discUsedRun.res.st) rfl s 0x4928
  have rt : RegsPreserved [.x11] w u := SymState.regsPreserved (st:=discClearPtrRun.res.st) rfl w 0x4930
  exact ⟨u,((sv.trans vw).trans wz).trans sw',rfl,cnt,rg.trans rt (by decide) (by decide),rfl⟩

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

def discTemps : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x23,.x26]

theorem disc_saved (a : DiscPick s sp ix m nl nr d) (r : RegsPreserved discTemps s u)
    (right : u.getReg .x18 = rowAddr (2*ix+1) 0) : DiscSaved u sp ix m d :=
  ⟨⟨(r _ (by decide)).trans a.rsp,(r _ (by decide)).trans a.fp,
    (r _ (by decide)).trans a.tree,(r _ (by decide)).trans a.row,(r _ (by decide)).trans a.mid⟩,
    right,(r _ (by decide)).trans a.index,(r _ (by decide)).trans a.mask,
    (r _ (by decide)).trans a.ids,(r _ (by decide)).trans a.next⟩

theorem disc_start_bucket (pc : s.pc = 0x4930) (a : DiscSaved s sp ix m d)
    (id : s.getReg .x23 = addr g) (bit : s.getReg .x25 = word (d%2))
    (used : s.getReg .x12 = word j) (hd : s.getReg .x26 = addr z) :
    BucketStart (.first (decide (d%2 = 1))) s sp ix m g j z := by
  refine ⟨pc,a.rsp,a.tree,a.row,a.mid,hd,?_⟩
  have cmp : s.getReg .x25 = if decide (d%2 = 1) then 1 else 0 := by
    by_cases yes : d%2 = 1
    · rw [bit,yes];rfl
    · rw [bit,show d%2 = 0 by omega];rfl
  exact ⟨id,a.ids,cmp,a.next,used⟩

theorem disc_same_row (a : BucketRow s t start n) (m : u.mem = s.mem) : BucketRow u t start n :=
  ⟨a.high,a.pos,a.limit,(congrFun m _).trans a.base,(congrFun m _).trans a.size⟩

/-- The discovery caller from the selected child to the start of its
opposite bucket. The writes are exactly one enqueue to the source bucket. -/
theorem disc_enqueue (pc : s.pc = 0x4838) (a : DiscPick s sp ix m nl nr d)
    (first : s.getMem (rowAddr (2*ix+d%2) 5) = word lo) (low : lo < 160000)
    (index : i = lo/2+d/2) (small : i < 86000)
    (read : s.getWord32 (ptr32 firstBase i) = BitVec.ofNat 32 g) (hg : g < 160000)
    (val : SignerInsert.Value s g node) (hb : b ≤ 10)
    (src : BucketRow s (2*ix+d%2) start (2^b)) (peer : BucketRow s (2*ix+(1-d%2)) r (2^b))
    (eq : k = start+node.toNat%2^b) (opp : q = r+node.toNat%2^b) (sep : q ≠ k)
    (ht : BoundedTail s k) (he : (entry s k).toNat < 160000)
    (head : entry s q = BitVec.ofNat 32 z) (hz : z < 160000)
    (used : s.getMem (rowAddr ix 10) = word j) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 62 ∧
      BucketStart (.first (decide (d%2 = 1))) u sp ix m g j z ∧ DiscSaved u sp ix m d ∧
      RegsPreserved discTemps s u ∧ u.mem = (enqueue s k i).mem := by
  have hi : ix < 1024 := by have := src.high;omega
  have hk : k < 160000 := by
    have := src.limit;have := Nat.mod_lt node.toNat (Nat.two_pow_pos b);omega
  have tail (v : MachineState) (m : v.mem = s.mem) : BoundedTail v k := by
    simp only [BoundedTail,entry,lastId,MachineState.getWord32,MachineState.getMem,m]
    exact ht
  have value (v : MachineState) (m : v.mem = s.mem) : SignerInsert.Value v g node :=
    val.move hg (fun _ _ _ _ => congrFun m _)
  obtain ⟨v,sv,pv,idx,sh,gid,right,r1,m1⟩ := disc_load pc a src.high first low index small read hg
  obtain ⟨w,vw,pw,off,keyAt,r2,m2⟩ := disc_slot pv ((r1 _ (by decide)).trans a.srcRow)
    gid ((r1 _ (by decide)).trans a.mask) ((r1 _ (by decide)).trans a.keys) hg
    (value _ m1) (disc_same_row src m1) hb eq
  have head' : (entry w k).toNat < 160000 := by
    simp only [entry,MachineState.getWord32,MachineState.getMem,m2,m1];exact he
  have r12 := r1.trans r2 (c:=discTemps) (by decide) (by decide)
  obtain ⟨x,c,wx,hc,px,dst,tails,r3,m3⟩ := disc_dest pw off keyAt
    ((r12 _ (by decide)).trans a.next) hk (tail _ (m2.trans m1)) head'
  have r23 := r2.trans r3 (c:=[.x13,.x14,.x15,.x17]) (by decide) (by decide)
  have r13 := r12.trans r3 (c:=discTemps) (by decide) (by decide)
  have read' : x.getWord32 (ptr32 firstBase i) = BitVec.ofNat 32 g := by
    simp only [MachineState.getWord32,MachineState.getMem,m3,m2,m1];exact read
  obtain ⟨y,xy,py,child,r4,m4⟩ := disc_reload px ((r23 _ (by decide)).trans idx)
    ((r13 _ (by decide)).trans a.ids) small read' hg
  have r14 := r1.trans (r23.trans r4 (c:=[.x13,.x14,.x15,.x17,.x23]) (by decide) (by decide))
    (c:=[.x10,.x11,.x13,.x14,.x15,.x17,.x18,.x23]) (by decide) (by decide)
  have my := m4.trans (m3.trans (m2.trans m1))
  obtain ⟨o,yo,po,target,slots,vreg,r5,m5⟩ := disc_other py ((r14 _ (by decide)).trans a.source)
    child hg (disc_same_row peer my)
  have mo := m5.trans my
  have r45 := r4.trans r5 (c:=[.x12,.x15,.x16,.x23]) (by decide) (by decide)
  have r35 := r3.trans r45 (c:=[.x12,.x14,.x15,.x16,.x17,.x23]) (by decide) (by decide)
  have r25 := r2.trans r35 (c:=[.x12,.x13,.x14,.x15,.x16,.x17,.x23]) (by decide) (by decide)
  have r15 := r1.trans r25 (c:=[.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x23]) (by decide) (by decide)
  have dst' : o.getReg .x14 = dest o k := by
    rw [r45 _ (by decide),dst]
    simp only [dest,entry,lastId,MachineState.getWord32,MachineState.getMem,m5,m4,m3]
  have head'' : entry o q = BitVec.ofNat 32 z := by
    simp only [entry,MachineState.getWord32,MachineState.getMem,mo];exact head
  obtain ⟨p,op,pp,hits,opposite,r6,m6⟩ := disc_match po ((r25 _ (by decide)).trans idx)
    dst' ((r35 _ (by decide)).trans off) ((r15 _ (by decide)).trans a.keys)
    ((r45 _ (by decide)).trans tails) target slots (vreg.trans (congrFun m5 _).symm)
    (value _ mo) (disc_same_row peer mo) hb opp hk (tail _ mo) sep head'' hz
  have used' : p.getMem (rowAddr ix 10) = word j :=
    (congrFun m6 _).trans ((disc_link_row i hk (tail _ mo) hi (by decide)).trans
      ((congrFun mo _).trans used))
  have r26 := r25.trans r6 (c:=[.x12,.x13,.x14,.x15,.x16,.x17,.x23,.x26]) (by decide) (by decide)
  have r16 := r1.trans r26 (c:=discTemps) (by decide) (by decide)
  obtain ⟨u,pu,pu',cnt,r7,m7⟩ := disc_close pp ((r26 _ (by decide)).trans idx)
    hits ((r26 _ (by decide)).trans sh) ((r16 _ (by decide)).trans a.next)
    ((r16 _ (by decide)).trans a.row) used' hk small hi
  have rg := r16.trans r7 (c:=discTemps) (by decide) (by decide)
  have saved := disc_saved a rg ((r7 _ (by decide)).trans ((r26 _ (by decide)).trans right))
  have id : u.getReg .x23 = addr g :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans child))
  have init := disc_start_bucket pu' saved id ((rg _ (by decide)).trans a.bit) cnt
    ((r7 _ (by decide)).trans opposite)
  refine ⟨u,_,((((((sv.trans vw).trans wx).trans xy).trans yo).trans op).trans pu),
    by omega,init,saved,rg,?_⟩
  rw [m7]
  simp only [enqueue,SignerFill.clearLink,SignerFill.setTail,MachineState.setWord32,MachineState.setMem,
    m6,SignerFill.link,dest,entry,lastId,MachineState.getWord32,MachineState.getMem,mo]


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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

theorem CleanPlan.Ready.record (h : q.Ready s C es) (safe : q.Safe) (mem : z ∈ C) :
    Record s q.ix (pairSlot q.base es (pairInputKey z)) (resultTree es z) := by
  obtain ⟨x,y,pair,cx,cy⟩ := h.paths z mem
  have hit := h.knownC z mem
  have child := hit.val h.data
  obtain ⟨low,high⟩ := hit.range q.base
  rw [List.length_map] at high
  have size : es.length ≤ 2*q.cap := by have := h.fit;have := h.cs;omega
  have room := safe.room
  have ready : Current s q.ix (pairSlot q.base es (pairInputKey z)) (resultTree es z) := by
    refine ⟨child.value,q.l,q.tree,q.arg,safe.site,rfl,safe.ne,h.static.coord.globals.1,
      h.static.base,low,?_,?_,by trivial⟩
    · change _ < q.base + 2*q.cap
      omega
    · change _ < q.base + (s.getMem (SignerFill.field q.ix 7)).toNat
      rw [h.data.count,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact high
  exact .up ready pair cx cy

theorem CleanPlan.Ready.raw (h : q.Ready s C es) (safe : q.Safe) :
    RawLists s q.ix q.base q.cap q.L q.R es q.F C := by
  have span := safe.room
  refine ⟨safe.high,safe.limit,by omega,h.data,?_,h.fc,h.cc,safe.first,h.cs,h.knownF,h.knownC,
    h.fst,h.snd,fun z mem => h.record safe (List.mem_filter.mp mem).1⟩
  rw [row_at];exact h.static.base

theorem CleanPlan.Ready.finish (h : q.Ready s C es) (safe : q.Safe)
    (pc : s.pc = 0x476c) (id : s.getReg .x9 = word q.ix)
    (row : s.getReg .x20 = rowAddr q.ix 0) (mid : s.getReg .x21 = word q.m) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 16+13*C.length ∧ u.pc = 0x477c ∧
      u.getReg .x10 = 0 ∧ RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x19] s u ∧
      ArrayFrame s u q.ix q.m ∧
      RowResult u q.ix q.base q.cap (es.map Prod.snd) (joinedLists es q.F C) :=
  finish_join pc id row mid safe.ne (h.raw safe)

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

/-- Queue writes never affect tree rows, dictionaries, values or output lists. -/
theorem BucketFrame.discRow (h : BucketFrame s u start n base endId) (hi : ix < 1024)
    (hj : j < 14) : u.getMem (rowAddr ix j) = s.getMem (rowAddr ix j) :=
  h.mem _ (by rw [row_nat hi hj];omega)

theorem BucketFrame.discField (h : BucketFrame s u start n base endId) (hi : ix < 1024)
    (hj : j < 14) : u.getMem (SignerFill.field ix j) = s.getMem (SignerFill.field ix j) := by
  have eq := h.discRow hi hj;rw [row_at] at eq;exact eq

theorem BucketFrame.discStatic {tree : Tr} (h : BucketFrame s u start n base endId)
    (hi : a.t < 1024) (row : Static s pos l tree a) : Static u pos l tree a := by
  have c := row.coord
  have := c.layer
  exact ⟨(h.discField hi (by decide)).trans row.cap,(h.discField hi (by decide)).trans row.mask,
    ⟨c.layer,c.tree,c.positive,c.size,c.width,
      ⟨(h.mem _ (.inl (by decide))).trans c.globals.1,
       (h.mem _ (.inl (by rw [addr,BitVec.toNat_ofNat];omega))).trans c.globals.2⟩,
      (h.discField hi (by decide)).trans c.height,(h.discField hi (by decide)).trans c.index⟩,
    (h.discField hi (by decide)).trans row.flag,(h.discField hi (by decide)).trans row.base,
    (h.discField hi (by decide)).trans row.bid,(h.discField hi (by decide)).trans row.slots⟩

theorem BucketFrame.discValues (h : BucketFrame s u start n base endId) (hi : i < 160000)
    (old : SignerInsert.Value s i node) : SignerInsert.Value u i node :=
  old.move hi (fun _ a _ _ => h.mem _ (by rw [a.nat];omega))

theorem BucketFrame.discMark (h : BucketFrame s u start n base endId) (hi : i < 160000) :
    MarkedAt s u i := .isolated hi (fun _ _ _ => h.mem _ (by omega))

theorem BucketFrame.discChild (h : BucketFrame s u start n base endId)
    (old : Child s vs i node) : Child u vs i node :=
  ⟨old.bound,h.discValues old.bound old.value,old.mem,(h.discMark old.bound).owner.trans old.owner⟩

theorem BucketFrame.discLedger (h : BucketFrame s u start n bl endId)
    (hi : ix < 1024) (old : PairLedger s ix base L R es) : PairLedger u ix base L R es := by
  obtain ⟨_,_,rep⟩ := old.book.tree
  obtain ⟨pt,known,mem⟩ := old.pairs
  have lim := rep.layout.2.2.2.2
  exact ⟨(h.discField hi (by decide)).trans old.count,
    fun _ le => h.discValues (by omega) (old.stored _ le),
    old.book.move (fun _ le => h.discMark (by omega))
      (fun _ prev => prev.stable (fun _ _ _ => h.mem _ (by omega))),
    pt,known,mem.stable (fun _ _ _ => h.mem _ (by omega))⟩

theorem BucketFrame.discArray (h : BucketFrame s u start n base endId)
    (pass : Pass) (hi : i < 86000) :
    u.getWord32 (ptr32 pass.array i) = s.getWord32 (ptr32 pass.array i) := by
  have st : Stable s u 1891688 11529624 := fun q x => h.mem _ (by omega)
  exact st.read32 pass.room hi (.inr (by have := pass.far;omega))

theorem BucketFrame.discStack (h : BucketFrame s u start n base endId)
    (space : SignerInsert.Space sp) (q : Word) (hi : sp+192 ≤ q.toNat) :
    u.getMem q = s.getMem q := h.mem _ (by have := space.below.extra;omega)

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp t n b start k i j g lo m cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

/-- The full list contains every value represented in the child dictionary.
The discovery array indexes its first list. -/
structure DiscInput where
  lo : ℕ
  start : ℕ
  ledger : List Node
  first : List Node

def DiscInput.mid (c : DiscInput) := c.lo / 2
def DiscInput.stop (c : DiscInput) := c.mid + c.first.length

/-- First-list bucket tags inspect only the value component. -/
def DiscInput.items (c : DiscInput) (n : ℕ) := (c.first.take n).map (fun x => VT.low x 0)

theorem DiscInput.length (c : DiscInput) (n : ℕ) :
    (c.items n).length = min n c.first.length := by simp [items]

structure DiscPlan where
  sp : ℕ
  pos : Pos
  l : ℕ
  a : Search.Init.Args
  b : ℕ
  cap : ℕ
  lt : Tr
  rt : Tr
  m : ℕ
  left : DiscInput
  right : DiscInput

abbrev DiscPlan.base (c : DiscPlan) := joinBase c.a c.b c.cap c.lt c.rt
abbrev DiscPlan.tree (c : DiscPlan) := Tr.join c.b c.cap c.lt c.rt
abbrev DiscPlan.ix (c : DiscPlan) := c.a.t
abbrev DiscPlan.nl (c : DiscPlan) := c.left.first.length
abbrev DiscPlan.nr (c : DiscPlan) := c.right.first.length
abbrev DiscPlan.caller (c : DiscPlan) := cell (addr c.sp) 24
abbrev DiscPlan.ledger (c : DiscPlan) (s : MachineState) (es : Entries) :=
  PairLedger s c.ix c.base c.left.ledger c.right.ledger es
abbrev DiscPlan.full (c : DiscPlan) := dl c.b c.cap c.left.first c.right.first
abbrev DiscPlan.add (c : DiscPlan) (xs : List Node) (keys : List Key) (es : Entries) :=
  addM (context c.pos c.l xs) c.a.k c.a.i keys es

def DiscPlan.side (c : DiscPlan) (flip : Bool) := if flip then c.right else c.left

def DiscPlan.before (c : DiscPlan) (d : ℕ) :=
  (disc (agree c.b) c.left.first c.right.first d).take c.cap

def DiscPlan.fresh (c : DiscPlan) (d : ℕ) :=
  (newp (agree c.b) c.left.first c.right.first d).take (c.cap-(c.before d).length)

def discFlip (d : ℕ) := decide (d%2 = 1)

structure DiscInput.Safe (side : DiscInput) (m : ℕ) : Prop where
  low : side.lo < 160000
  pos : 0 < side.mid
  bound : side.stop ≤ m
  length : side.first.length ≤ 7859

/-- Fixed bounds and separation for a discovery join. -/
structure DiscPlan.Safe (c : DiscPlan) : Prop where
  space : SignerInsert.Space c.sp
  stack : room c.caller 28
  site : SignerFill.Model.Site c.l c.tree c.a
  ne : c.ix ≠ 1
  width : c.b ≤ 10
  cap : c.cap ≤ 7859
  pos : 0 < c.cap
  seats : c.m+c.cap ≤ 86000
  bound : c.right.ledger.length ≤ 15718
  left : c.left.Safe c.m
  right : c.right.Safe c.m
  separate : c.left.stop ≤ c.right.mid ∨ c.right.stop ≤ c.left.mid
  split : c.left.start + 2^c.b ≤ c.right.start ∨ c.right.start + 2^c.b ≤ c.left.start

variable {c : DiscPlan} {keys : List Key} {flip : Bool}

theorem DiscPlan.Safe.high (h : c.Safe) : c.ix < 1024 := h.site.high
theorem DiscPlan.Safe.positive (h : c.Safe) : 1 ≤ c.ix := h.site.positive

theorem DiscPlan.Safe.caller (h : c.Safe) : c.caller.toNat = c.sp+192 := by
  rw [DiscPlan.caller,cell_nat h.space.stack le_rfl,h.space.nat]

theorem DiscPlan.next (c : DiscPlan) (d : ℕ) :
    c.before (d+1) = c.before d ++ c.fresh d := by
  unfold before fresh
  rw [disc,List.take_append]
  unfold before
  rw [List.length_take,show ∀ a b : ℕ, a-min a b = a-b from fun _ _ => by omega]

theorem DiscPlan.sub (c : DiscPlan) (hd : d ≤ c.nl+c.nr) : c.before d <+: c.full :=
  (disc_prefix _ _ _ hd).take _

theorem DiscPlan.small (c : DiscPlan) (d : ℕ) : (c.before d).length ≤ c.cap := by
  rw [before,List.length_take];omega

theorem DiscPlan.complete (c : DiscPlan) : c.before (c.nl+c.nr) = c.full := rfl

theorem DiscPlan.full_bound (c : DiscPlan) : c.full.length ≤ c.cap := c.small _

theorem DiscPlan.short (c : DiscPlan) (d : ℕ) :
    (c.before d).length + (c.fresh d).length ≤ c.cap := by
  have h := c.small (d+1)
  rw [c.next,List.length_append] at h
  exact h

theorem DiscPlan.covered (c : DiscPlan) (d : ℕ) (he : (c.before d).length = c.cap) :
    c.fresh d = [] := by
  have := c.short d
  exact List.length_eq_zero_iff.mp (by omega)

theorem DiscPlan.missing (c : DiscPlan) (d : ℕ) (he : ¬d/2 < discSize c.nl c.nr d) :
    c.fresh d = [] := by
  unfold discSize at he
  unfold fresh
  rw [newp]
  split
  · next e => rw [if_pos e] at he;rw [List.getElem?_eq_none (by exact Nat.le_of_not_lt he)];simp
  · next e => rw [if_neg e] at he;rw [List.getElem?_eq_none (by exact Nat.le_of_not_lt he)];simp

theorem disc_append_add (c : S2769.Ctx) (k i : ℕ) (A B : List Key) (es : Entries) :
    addM c k i (A ++ B) es = addM c k i A es >>= addM c k i B := by
  induction A generalizing es with
  | nil => rw [List.nil_append,addM,pure_bind]
  | cons p ps ih =>
    rw [List.cons_append,addM,addM]
    split
    · exact ih _
    · rw [bind_assoc];simp only [ih]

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
/-- No new AVL.lookup key is added twice. The original ledger can be the
lazy prefix of this same batch. -/
theorem Journal.keyRange (h : Journal pass sp ix base m z cap L R s j es visits f final)
    (nodup : (es.map Prod.fst).Nodup)
    (prev : es.map Prod.fst ⊆ keys) (batch : visits.map Visit.key ⊆ keys) :
    (final.map Prod.fst).Nodup ∧ final.map Prod.fst ⊆ keys := by
  induction h with
  | nil => exact ⟨nodup,prev⟩
  | @step s u f j es final tail node vis _ _ _ ih =>
    rw [List.map_cons,List.cons_subset] at batch
    unfold resultEntries at ih
    split at ih
    · exact ih nodup prev batch.2
    · next miss =>
      have absent := absent_key (Option.not_isSome_iff_eq_none.mp miss)
      simp only [List.map_append,List.map_cons,List.map_nil] at ih
      exact ih (List.nodup_append.mpr ⟨nodup,by simp,by
        intro p hp q hq eq;rw [List.mem_singleton] at hq;exact absent ((eq.trans hq) ▸ hp)⟩)
        (by intro p hp;rcases List.mem_append.mp hp with prevHit|hit
            · exact prev prevHit
            · rw [List.mem_singleton] at hit;exact hit.symm ▸ batch.1) batch.2

structure DiscKeys (c : DiscPlan) (es : Entries) : Prop where
  unique : (es.map Prod.fst).Nodup
  sub : es.map Prod.fst ⊆ c.full

theorem DiscKeys.size (h : DiscKeys c es) : es.length ≤ c.full.length := by
  simpa only [List.length_map] using h.unique.length_le_of_subset h.sub

theorem DiscKeys.advance (h : DiscKeys c es)
    (trace : Journal pass sp ix base m z cap L R s j es visits f final)
    (eq : visits.map Visit.key = c.fresh d) (hd : d < c.nl+c.nr) :
    DiscKeys c final := by
  have sub := (c.sub (d:=d+1) hd).subset
  rw [c.next] at sub
  have inc : visits.map Visit.key ⊆ c.full := by
    rw [eq]
    exact List.Subset.trans (List.subset_append_right ..) sub
  exact ⟨(trace.keyRange h.unique h.sub inc).1,(trace.keyRange h.unique h.sub inc).2⟩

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
abbrev DiscInput.push (e : DiscInput) (b : ℕ) (s f : MachineState) :=
  BucketFrame s f e.start (2^b) e.mid e.stop

/-- Every nonempty discovery iteration consists of one selected child
queue update, then the opposite bucket's ordered insertions. Empty steps
may change registers only. -/
inductive DiscTrace (c : DiscPlan) (s : MachineState) (old : Entries) :
    MachineState → Entries → List Key → Prop where
  | nil : DiscTrace c s old s old []
  | same {u f : MachineState} {es : Entries} {keys : List Key} (prior : DiscTrace c s old u es keys) (eq : f.mem = u.mem) :
      DiscTrace c s old f es keys
  | tick {u v f : MachineState} {es final : Entries} {keys : List Key} {flip : Bool} {z : ℕ} {visits : List Visit}
      (prior : DiscTrace c s old u es keys)
      (push : (c.side flip).push c.b u v)
      (journal : Journal (.first flip) c.sp c.ix c.base c.m z c.cap c.left.ledger c.right.ledger
        v keys.length es visits f final) :
      DiscTrace c s old f final (keys ++ visits.map Visit.key)

theorem DiscTrace.prior (h : DiscTrace c s old f final keys) : old <+: final := by
  induction h with
  | nil => exact List.prefix_rfl
  | same _ _ ih => exact ih
  | tick _ _ journal ih => exact ih.trans journal.prior

theorem DiscTrace.row (h : DiscTrace c s old f final keys) (hi : i < 1024) (hk : k < 14)
    (away : i ≠ c.ix ∨ k ≠ 7 ∧ k ≠ 10) :
    f.getMem (rowAddr i k) = s.getMem (rowAddr i k) := by
  induction h with
  | nil => rfl
  | same _ eq ih => exact (congrFun eq _).trans ih
  | tick _ push journal ih => exact (journal.row hi hk away).trans ((push.discRow hi hk).trans ih)

theorem DiscTrace.stack (h : DiscTrace c s old f final keys) (space : SignerInsert.Space c.sp)
    (q : Word) (high : c.sp+192 ≤ q.toNat) : f.getMem q = s.getMem q := by
  induction h with
  | nil => rfl
  | same _ eq ih => exact (congrFun eq _).trans ih
  | tick _ push journal ih =>
    exact (journal.stack space q high).trans ((push.discStack space q high).trans ih)

theorem DiscTrace.child (h : DiscTrace c s old f final keys) (low : i < c.base)
    (active : Child s vs i node) : Child f vs i node := by
  induction h with
  | nil => exact active
  | same _ eq ih => exact ih.congr eq
  | tick _ push journal ih => exact journal.child low (push.discChild ih)

theorem DiscTrace.lists (h : DiscTrace c s old f final keys)
    (hi : i < 86000) (off : pass.array ≠ firstBase ∨ i < c.m ∨ c.m+keys.length ≤ i) :
    f.getWord32 (ptr32 pass.array i) = s.getWord32 (ptr32 pass.array i) := by
  induction h with
  | nil => rfl
  | same _ eq ih => simp only [MachineState.getWord32,MachineState.getMem,eq];exact ih off
  | @tick u v f es final keys flip z visits _ push journal ih =>
    rw [List.length_append,List.length_map] at off
    have untouched : pass.array ≠ (Pass.first flip).array ∨ i < c.m+keys.length ∨
        c.m+keys.length+visits.length ≤ i := by
      change pass.array ≠ firstBase ∨ _
      omega
    exact (journal.preserved hi untouched).trans ((push.discArray pass hi).trans (ih (by omega)))

theorem DiscTrace.arrays (h : DiscTrace c s old f final keys) (room : c.m+keys.length ≤ 86000)
    (hi : i < keys.length) :
    ∃ v, final.lookup keys[i] = some v ∧ f.getWord32 (ptr32 firstBase (c.m+i)) =
      BitVec.ofNat 32 (pairSlot c.base final keys[i]) := by
  induction h generalizing i with
  | nil => simp at hi
  | same _ eq ih =>
    obtain ⟨v,hit,arr⟩ := ih room hi
    exact ⟨v,hit,by simp only [MachineState.getWord32,MachineState.getMem,eq];exact arr⟩
  | @tick u v f es final keys flip z visits _ push journal ih =>
    rw [List.length_append,List.length_map] at room
    by_cases left : i < keys.length
    · rw [List.getElem_append_left left]
      obtain ⟨x,hit,arr⟩ := ih (by omega) left
      have next := pairPrior (base:=c.base) journal.prior hit
      refine ⟨x,next.1,?_⟩
      rw [next.2]
      have small : c.m+i < 86000 := by omega
      exact (journal.preserved (other:=.first flip) small (.inr (.inl (by omega)))).trans
        ((push.discArray (.first flip) small).trans arr)
    · have le := Nat.le_of_not_lt left
      have lt : i-keys.length < visits.length := by
        have len := hi;rw [List.length_append,List.length_map] at len;omega
      rw [List.getElem_append_right le,List.getElem_map]
      obtain ⟨x,hit⟩ := journal.found (List.getElem_mem lt)
      refine ⟨x,hit,?_⟩
      have arr := journal.arrays lt
      rw [Nat.add_sub_of_le le] at arr
      exact arr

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

inductive CleanTrace (q : CleanPlan) : MachineState → MachineState → Prop where
  | mem {s u : MachineState} (e : u.mem = s.mem) : CleanTrace q s u
  | chain {s u : MachineState} {g j : ℕ} {es final : Entries} {visits : List Visit}
      (h : Journal .clean q.sp q.ix q.base q.m g q.cap q.L q.R s j es visits u final)
      (fit : final.length ≤ 2*q.cap) : CleanTrace q s u
  | trans {s u v : MachineState} (a : CleanTrace q s u) (b : CleanTrace q u v) : CleanTrace q s v

theorem CleanTrace.stack (h : CleanTrace q s u) (safe : q.Safe)
    (p : Word) (lo : q.sp+192 ≤ p.toNat) : u.getMem p = s.getMem p := by
  induction h with
  | mem e => exact mem_same e _
  | chain h _ => exact h.stack safe.space p lo
  | trans _ _ a b => exact b.trans a

def batchClobbers : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x22,.x24,.x25,.x26,.x28,.x29,.x30]

structure CleanStop (q : CleanPlan) (s : MachineState) : Prop where
  pc : s.pc = 0x476c
  id : s.getReg .x9 = word q.ix
  row : s.getReg .x20 = rowAddr q.ix 0
  mid : s.getReg .x21 = word q.m

def CleanAt (q : CleanPlan) (s : MachineState) (j cnt : ℕ) :=
  if j < q.src.length ∧ cnt < q.cap then q.regs s j else CleanStop q s

theorem CleanStop.of_regs (pc : u.pc = 0x476c) (r : q.regs s j)
    (saved : RegsPreserved batchClobbers s u) : CleanStop q u :=
  ⟨pc,(saved _ (by decide)).trans r.tree,(saved _ (by decide)).trans r.row,
    (saved _ (by decide)).trans r.mid⟩

theorem CleanPlan.Ready.check (h : q.Ready s C es) (safe : q.Safe) (pc : s.pc = 0x474c)
    (row : s.getReg .x20 = rowAddr q.ix 0) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if C.length = q.cap then 0x476c else 0x4760) ∧
      u.getReg .x30 = 3288464 ∧ RegsPreserved [.x10,.x11,.x30] s u ∧ u.mem = s.mem := by
  have cap : s.getMem (rowAddr q.ix 0) = word q.cap := by rw [row_at];exact h.static.cap
  exact clean_check pc row safe.high h.cc cap h.cs safe.limit

theorem CleanPlan.Ready.resume (h : q.Ready u C es) (safe : q.Safe) (pc : u.pc = 0x474c)
    (r : q.regs s j) (hj : j < q.src.length)
    (saved : RegsPreserved (cleanTemps ++ Pass.clean.allTemps) s u) :
    ∃ v d, Steps signImage u d d v ∧ d ≤ 8 ∧ CleanAt q v (j+1) C.length ∧
      RegsPreserved batchClobbers s v ∧ v.mem = u.mem := by
  obtain ⟨w,uw,pw,vals,rw',mw⟩ := h.check safe pc ((saved _ (by decide)).trans r.row)
  have sw := saved.trans rw' (c:=batchClobbers) (by decide) (by decide)
  by_cases done : C.length = q.cap
  · rw [if_pos done] at pw
    exact ⟨w,5,uw,by decide,by rw [CleanAt,if_neg (by omega)];exact CleanStop.of_regs pw r sw,sw,mw⟩
  rw [if_neg done] at pw
  have idx : w.getReg .x26 = word j := by
    rw [rw' _ (by decide),saved _ (by decide),r.current]
  obtain ⟨v,wv,pv,next,rv,mv⟩ := clean_advance pw ((sw _ (by decide)).trans r.lrow)
    h.leftHi ((mem_same mw _).trans h.leftCount) safe.length idx hj
  have keep := sw.trans rv (c:=batchClobbers) (by decide) (by decide)
  refine ⟨v,8,uw.trans wv,by decide,?_,keep,mv.trans mw⟩
  unfold CleanAt
  by_cases e : j+1 < q.src.length
  · have := h.cs
    rw [if_pos e] at pv
    rw [if_pos (by omega)]
    exact ⟨pv,(keep _ (by decide)).trans r.rsp,(keep _ (by decide)).trans r.tree,
      (keep _ (by decide)).trans r.lrow,(keep _ (by decide)).trans r.row,
      (keep _ (by decide)).trans r.mid,(keep _ (by decide)).trans r.rrow,next,
      (keep _ (by decide)).trans r.clean,(rv _ (by decide)).trans vals⟩
  · rw [if_neg e] at pv
    rw [if_neg (by omega)]
    exact CleanStop.of_regs pv r keep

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

theorem CleanPlan.Ready.one (h : q.Ready s C es) (safe : q.Safe)
    (hj : j < q.src.length) (hc : C.length < q.cap)
    (r : q.regs s j) (input : List Node)
    (nd : ((C ++ slice q.b C.length q.cap q.src[j] q.peers).map pairInputKey).Nodup) :
    let fresh := slice q.b C.length q.cap q.src[j] q.peers
    Within signImage s (q.add input (fresh.map pairInputKey) es) (32+2834*fresh.length)
      (fun v final => q.Ready v (C++fresh) final ∧ CleanAt q v (j+1) (C++fresh).length ∧
        CleanTrace q s v ∧ RegsPreserved batchClobbers s v) := by
  obtain ⟨g,read,low,child,active⟩ := h.source.read _ hj
  have limit := safe.leftEnd
  have high := safe.seats
  have invoke := clean_invoke (cur:=q.src[j]) input r h.leftHi h.offset safe.leftStart
    (by omega) read child h.row safe.bits h.buckets safe.space safe.site safe.ne h.static h.data
    safe.rlen high h.fit h.cc hc h.peers.peer low safe.rightEnd
  dsimp only
  rw [slice_keys]
  have fees := congrArg List.length (slice_keys q.b C.length q.cap q.src[j] q.peers)
  rw [List.length_map] at fees
  rw [fees,show 32+2834*(cleanKeys q.b C.length q.cap q.src[j] q.peers).length =
    24+2834*(cleanKeys q.b C.length q.cap q.src[j] q.peers).length+8 by omega]
  apply Within.suffix_steps invoke
  intro u final turn
  have ready := h.advance safe active turn nd
  obtain ⟨v,d,uv,hd,atV,reg,mv⟩ := ready.resume safe turn.pc r hj turn.regs
  obtain ⟨w,vis,mem,_,_,tr⟩ := turn.trace
  have fit : final.length ≤ 2*q.cap := by have := ready.fit;have := ready.cs;omega
  exact ⟨v,d,d,uv,hd,hd,ready.mem safe mv,atV,
    (CleanTrace.mem mem).trans ((CleanTrace.chain tr fit).trans (.mem mv)),reg⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

def CleanPlan.todo (q : CleanPlan) (j n : ℕ) :=
  (pairs q.b (q.src.drop j) q.peers).take (q.cap-n)

theorem CleanPlan.next (q : CleanPlan) (count : ℕ) (hj : j < q.src.length) :
    let fresh := slice q.b count q.cap q.src[j] q.peers
    q.todo j count = fresh ++ q.todo (j+1) (count+fresh.length) := by
  simp only [todo,slice,List.drop_eq_getElem_cons hj,pairs,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rw [List.take_append,List.length_take]
  congr 2
  omega

theorem CleanPlan.closed (q : CleanPlan) (done : ¬ (j < q.src.length ∧ count < q.cap)) :
    q.todo j count = [] := by
  unfold todo
  by_cases short : j < q.src.length
  · rw [Nat.sub_eq_zero_of_le (by omega : q.cap ≤ count),List.take_zero]
  rw [List.drop_eq_nil_of_le (by omega : q.src.length ≤ j)]
  simp [pairs]

def CleanPlan.done (q : CleanPlan) (s u : MachineState) (final : Entries) :=
  q.Ready u q.full final ∧ CleanStop q u ∧ CleanTrace q s u ∧ RegsPreserved batchClobbers s u

theorem CleanPlan.loop (safe : q.Safe) (input : List Node) (h : q.Ready s C es)
    (r : CleanAt q s j C.length) (eq : q.full = C ++ q.todo j C.length)
    (fuel : ℕ) (left : j+fuel = q.src.length) :
    Within signImage s (q.add input ((q.todo j C.length).map pairInputKey) es)
      (32*fuel + 2834*(q.todo j C.length).length) (q.done s) := by
  induction fuel generalizing s j C es with
  | zero =>
    have no : ¬ (j < q.src.length ∧ C.length < q.cap) := by omega
    rw [CleanAt,if_neg no] at r
    rw [q.closed no,List.append_nil] at eq
    rw [q.closed no,List.map_nil,CleanPlan.add,S2769.addM]
    exact (Within.ret es (P:=q.done s) ⟨by rw [eq];exact h,r,.mem rfl,fun _ _ => rfl⟩).weaken
      (Nat.zero_le _) (fun _ _ h => h)
  | succ n ih =>
    by_cases go : j < q.src.length ∧ C.length < q.cap
    · rw [CleanAt,if_pos go] at r
      let fresh := slice q.b C.length q.cap q.src[j] q.peers
      have next : q.todo j C.length = fresh ++ q.todo (j+1) (C++fresh).length := by
        rw [q.next _ go.1,List.length_append]
      have eq' := eq
      rw [next,← List.append_assoc] at eq'
      have nd := safe.unique
      rw [eq',List.map_append,List.nodup_append] at nd
      have turn := h.one safe go.1 go.2 r input nd.1
      rw [next,List.map_append,CleanPlan.add,disc_append_add]
      let cost := 32*n+2834*(q.todo (j+1) (C++fresh).length).length
      have combine : Within signImage s
          (q.add input (fresh.map pairInputKey) es >>=
            q.add input ((q.todo (j+1) (C++fresh).length).map pairInputKey))
          (32+2834*fresh.length+cost) (q.done s) := by
        apply Within.bind turn
        rintro v temp ⟨ready,atV,trail,regs⟩
        apply (ih ready atV eq' (by omega)).weaken le_rfl
        rintro u final ⟨out,stop,path,keep⟩
        exact ⟨out,stop,trail.trans path,regs.trans keep (by decide) (by decide)⟩
      apply combine.weaken
      · unfold cost;simp only [List.length_append];omega
      · exact fun _ _ h => h
    · rw [CleanAt,if_neg go] at r
      rw [q.closed go,List.append_nil] at eq
      rw [q.closed go,List.map_nil,CleanPlan.add,S2769.addM]
      exact (Within.ret es (P:=q.done s) ⟨by rw [eq];exact h,r,.mem rfl,fun _ _ => rfl⟩).weaken
        (Nat.zero_le _) (fun _ _ h => h)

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

structure CleanEntry (q : CleanPlan) (s : MachineState) : Prop where
  pc : s.pc = 0x43dc
  rsp : s.getReg .x2 = cell (addr q.sp) 24
  tree : s.getReg .x9 = addr q.ix
  lrow : s.getReg .x19 = rowAddr q.left 0
  row : s.getReg .x20 = rowAddr q.ix 0
  mid : s.getReg .x21 = word q.m
  rrow : s.getReg .x23 = rowAddr q.right 0
  vals : s.getReg .x30 = 3288464

def cleanChanges : List Reg := .x27 :: batchClobbers

theorem CleanEntry.run (e : CleanEntry q s) (h : q.Ready s [] es) (safe : q.Safe) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 5 ∧ CleanAt q u 0 0 ∧
      RegsPreserved [.x10,.x26,.x27] s u ∧ u.mem = s.mem := by
  obtain ⟨v,sv,pv,r1,mv⟩ := clean_begin e.pc e.lrow h.leftHi h.leftCount safe.length
  have pos : 1 ≤ q.cap := (safe.site.room safe.ne).positive
  by_cases empty : q.src.length = 0
  · rw [if_pos empty] at pv
    refine ⟨v,2,sv,by decide,?_,fun r hr => r1 _ (by simp only [List.mem_cons] at *;tauto),mv⟩
    rw [CleanAt,if_neg (by omega)]
    exact ⟨pv,(r1 _ (by decide)).trans e.tree,(r1 _ (by decide)).trans e.row,(r1 _ (by decide)).trans e.mid⟩
  rw [if_neg empty] at pv
  obtain ⟨u,vu,pu,idx,ptr,r2,mu⟩ := clean_boot pv
  have r := r1.trans r2 (c:=[.x10,.x26,.x27]) (by decide) (by decide)
  refine ⟨u,5,sv.trans vu,by decide,?_,r,mu.trans mv⟩
  rw [CleanAt,if_pos (by omega)]
  exact ⟨pu,(r _ (by decide)).trans e.rsp,(r _ (by decide)).trans e.tree,(r _ (by decide)).trans e.lrow,
    (r _ (by decide)).trans e.row,(r _ (by decide)).trans e.mid,(r _ (by decide)).trans e.rrow,idx,ptr,
    (r _ (by decide)).trans e.vals⟩

theorem CleanEntry.scan (e : CleanEntry q s) (h : q.Ready s [] es) (safe : q.Safe)
    (input : List Node) :
    Within signImage s (q.add input (q.full.map pairInputKey) es)
      (5+(32*q.src.length + 2834*q.full.length))
      (fun u final => q.Ready u q.full final ∧ CleanStop q u ∧ CleanTrace q s u ∧
        RegsPreserved cleanChanges s u) := by
  obtain ⟨v,d,sv,hd,atV,pres,mv⟩ := e.run h safe
  have init : q.full = [] ++ q.todo 0 0 := by simp [CleanPlan.full,CleanPlan.todo]
  have run := CleanPlan.loop safe input (h.mem safe mv) atV init q.src.length (Nat.zero_add _)
  have cut : q.todo 0 0 = q.full := by simp [CleanPlan.full,CleanPlan.todo]
  simp only [List.length_nil,cut] at run
  apply Within.prefix_steps sv _ hd hd
  apply run.weaken le_rfl
  rintro u final ⟨ready,stop,trace,r⟩
  exact ⟨ready,stop,(CleanTrace.mem mv).trans trace,pres.trans r (by decide) (by decide)⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

structure CleanFinished (q : CleanPlan) (s u : MachineState) (final : Entries) : Prop where
  pc : u.pc = 0x477c
  ret : u.getReg .x10 = 0
  sp : u.getReg .x2 = s.getReg .x2
  rows : RowResult u q.ix q.base q.cap (final.map Prod.snd) (joinedLists final q.F q.full)
  fit : final.length ≤ 2*q.cap
  known : ∀ z ∈ q.full, Found final (pairInputKey z)
  effects : ∃ v, CleanTrace q s v ∧ q.Ready v q.full final ∧ ArrayFrame v u q.ix q.m

def CleanPlan.cost (q : CleanPlan) := 21+32*q.src.length+2847*q.cap

theorem CleanEntry.finish (e : CleanEntry q s) (h : q.Ready s [] es) (safe : q.Safe)
    (input : List Node) :
    Within signImage s (q.add input (q.full.map pairInputKey) es) q.cost (CleanFinished q s) := by
  have run := e.scan h safe input
  have len : q.full.length ≤ q.cap := by unfold CleanPlan.full;rw [List.length_take];omega
  have cap := run.suffix_steps (e:=16+13*q.full.length) (Q:=CleanFinished q s)
  apply Within.weaken (d:=(5+(32*q.src.length+2834*q.full.length))+(16+13*q.full.length))
      (P:=CleanFinished q s)
  · apply cap
    rintro v final ⟨ready,stop,trace,keep⟩
    obtain ⟨u,d,vu,hd,pu,ret,ru,frame,rows⟩ :=
      ready.finish safe stop.pc stop.id stop.row stop.mid
    exact ⟨u,d,d,vu,hd,hd,pu,ret,(ru _ (by decide)).trans (keep _ (by decide)),rows,
      by have := ready.fit;omega,ready.knownC,v,trace,ready,frame⟩
  · unfold CleanPlan.cost;omega
  · exact fun _ _ h => h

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
variable {e : DiscInput}

structure DiscInput.Data (e : DiscInput) (s : MachineState) (t b base : ℕ) : Prop where
  row : BucketRow s t e.start (2^b)
  lo : s.getMem (rowAddr t 5) = word e.lo
  fc : s.getMem (rowAddr t 10) = word e.first.length
  read : ∀ i, (hi : i < e.first.length) → ∃ g,
    s.getWord32 (ptr32 firstBase (e.mid+i)) = BitVec.ofNat 32 g ∧
    g < base ∧ Child s e.ledger g e.first[i]

structure DiscInputs (c : DiscPlan) (s : MachineState) : Prop where
  left : c.left.Data s (2*c.ix) c.b c.base
  right : c.right.Data s (2*c.ix+1) c.b c.base
  saved : s.getMem (cell c.caller 1) = word (2*c.ix)
  ptr : s.getMem (cell c.caller 2) = rowAddr (2*c.ix) 0

theorem DiscInput.Data.later (h : e.Data s t c.b c.base) (safe : c.Safe)
    (small : e.Safe c.m) (off : t ≠ c.ix) (trace : DiscTrace c s old f final keys) :
    e.Data f t c.b c.base := by
  have rw' (j : ℕ) (hj : j < 14) := trace.row h.row.high hj (.inl off)
  refine ⟨⟨h.row.high,h.row.pos,h.row.limit,(rw' 12 (by decide)).trans h.row.base,
    (rw' 13 (by decide)).trans h.row.size⟩,(rw' 5 (by decide)).trans h.lo,
    (rw' 10 (by decide)).trans h.fc,?_⟩
  intro i hi
  have lim := small.bound;unfold DiscInput.stop at lim
  obtain ⟨g,r,lt,child⟩ := h.read i hi
  exact ⟨g,(trace.lists (pass:=.first false) (by have := safe.seats;omega)
    (.inr (.inl (by omega)))).trans r,lt,trace.child lt child⟩

theorem DiscInputs.later (h : DiscInputs c s) (safe : c.Safe) (trace : DiscTrace c s old f final keys) :
    DiscInputs c f := by
  have pos := safe.positive
  have stack (i : ℕ) (hi : i < 28) := trace.stack safe.space (cell c.caller i)
    (by rw [cell_nat safe.stack hi.le,safe.caller];omega)
  exact ⟨h.left.later safe safe.left (by omega) trace,h.right.later safe safe.right (by omega) trace,
    (stack 1 (by decide)).trans h.saved,(stack 2 (by decide)).trans h.ptr⟩

theorem DiscInputs.counts (h : DiscInputs c s) (safe : c.Safe) :
    DiscCounts s c.ix c.nl c.nr :=
  ⟨h.right.row.high,safe.left.length,safe.right.length,h.left.fc,h.right.fc⟩

theorem DiscInput.Data.push (h : e.Data s t b base) (small : e.stop ≤ 86000)
    (change : BucketFrame s u start n bl endId) : e.Data u t b base := by
  have rw' (j : ℕ) (hj : j < 14) := change.discRow h.row.high hj
  refine ⟨⟨h.row.high,h.row.pos,h.row.limit,(rw' 12 (by decide)).trans h.row.base,
    (rw' 13 (by decide)).trans h.row.size⟩,(rw' 5 (by decide)).trans h.lo,
    (rw' 10 (by decide)).trans h.fc,?_⟩
  intro i hi
  unfold DiscInput.stop at small
  obtain ⟨g,r,lt,child⟩ := h.read i hi
  exact ⟨g,(change.discArray (.first false) (by omega)).trans r,lt,change.discChild child⟩

theorem DiscInput.Data.peer (h : e.Data s t b base) (pass : Pass)
    (array : pass.array = firstBase) (ledger : pass.peerLedger L R = e.ledger) (d : ℕ) :
    PeerRead pass s base e.mid L R (e.items d) := by
  intro i hi
  rw [DiscInput.length] at hi
  obtain ⟨g,r,lt,child⟩ := h.read i (by omega)
  refine ⟨g,by rw [array];exact r,lt,?_⟩
  simp only [ledger,DiscInput.items,List.getElem_map,List.getElem_take];exact child

structure DiscStore (c : DiscPlan) (s : MachineState) (es : Entries) (j : ℕ) : Prop where
  static : Static s c.pos c.l c.tree c.a
  ledger : c.ledger s es
  used : s.getMem (rowAddr c.ix 10) = word j
  keys : DiscKeys c es

theorem DiscStore.push (h : DiscStore c s es j) (safe : c.Safe)
    (change : BucketFrame s u start n bl endId) : DiscStore c u es j :=
  ⟨change.discStatic safe.high h.static,change.discLedger safe.high h.ledger,
   (change.discRow safe.high (by decide)).trans h.used,h.keys⟩

theorem DiscStore.same (h : DiscStore c s es j) (safe : c.Safe) (eq : u.mem = s.mem) :
    DiscStore c u es j := h.push safe (BucketFrame.ofMem (start:=0) (n:=0) (base:=0) (endId:=0) eq)

theorem DiscStore.capacity (h : DiscStore c s es j) : s.getMem (rowAddr c.ix 0) = word c.cap := by
  rw [row_at];exact h.static.cap

theorem DiscStore.room (h : DiscStore c s es (c.before d).length) :
    es.length+(c.fresh d).length ≤ 2*c.cap := by
  have := h.keys.size;have := c.full_bound;have := c.short d;omega
/-- The two queues contain exactly the child prefixes visited so far. -/
structure DiscQueues (c : DiscPlan) (s : MachineState) (d : ℕ) : Prop where
  left : Buckets s c.left.start c.left.mid c.b (c.left.items ((d+1)/2))
  right : Buckets s c.right.start c.right.mid c.b (c.right.items (d/2))

theorem DiscQueues.init
    (left : ∀ pairCode, pairCode < 2^c.b → entry s (c.left.start+pairCode) = 0)
    (right : ∀ pairCode, pairCode < 2^c.b → entry s (c.right.start+pairCode) = 0) :
    DiscQueues c s 0 := ⟨Buckets.empty left,Buckets.empty right⟩

theorem DiscQueues.same (h : DiscQueues c s d) (eq : u.mem = s.mem) : DiscQueues c u d :=
  ⟨buckets_same h.left eq,buckets_same h.right eq⟩

theorem Journal.discBuckets (journal : Journal pass sp ix base m z cap L R s j es visits f final)
    (old : Buckets s start lo b xt) (keys : start + 2^b ≤ 160000)
    (small : lo + xt.length ≤ 86000) : Buckets f start lo b xt :=
  old.move (fun _ _ _ => journal.head (by omega)) (fun _ _ _ => journal.tail (by omega))
    (fun _ _ _ => congrArg BitVec.toNat (journal.next (by omega)))

theorem DiscInput.Safe.fit {e : DiscInput} (safe : e.Safe m) (n : ℕ) :
    e.mid + (e.items n).length ≤ m := by
  have b := safe.bound;unfold DiscInput.stop at b
  rw [DiscInput.length];omega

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
abbrev discPass (d : ℕ) := Pass.first (discFlip d)
abbrev DiscPlan.source (c : DiscPlan) (d : ℕ) := c.side (discFlip d)
abbrev DiscPlan.peer (c : DiscPlan) (d : ℕ) := c.side (!discFlip d)
abbrev DiscPlan.peers (c : DiscPlan) (d : ℕ) := (c.peer d).items ((d+1)/2)

theorem DiscPlan.active (c : DiscPlan) (d : ℕ) :
    (discPass d).activeLedger c.left.ledger c.right.ledger = (c.source d).ledger := by
  unfold source side discPass
  cases discFlip d <;> rfl

theorem DiscPlan.opposite (c : DiscPlan) (d : ℕ) :
    (discPass d).peerLedger c.left.ledger c.right.ledger = (c.peer d).ledger := by
  unfold peer side discPass
  cases discFlip d <;> rfl

theorem DiscPlan.sized (c : DiscPlan) (d : ℕ) :
    (c.source d).first.length = discSize c.nl c.nr d := by
  unfold source side discFlip discSize
  by_cases h : d%2 = 0
  · rw [h];rfl
  · rw [show d%2 = 1 by omega];rfl

structure DiscTurn (c : DiscPlan) (s : MachineState) (d : ℕ) : Prop where
  main : (c.source d).Data s (2*c.ix+d%2) c.b c.base
  other : (c.peer d).Data s (2*c.ix+(1-d%2)) c.b c.base
  small : (c.source d).Safe c.m
  fit : (c.peer d).Safe c.m
  buckets : Buckets s (c.source d).start (c.source d).mid c.b ((c.source d).items (d/2))
  rest : Buckets s (c.peer d).start (c.peer d).mid c.b (c.peers d)
  separate : (c.source d).stop ≤ (c.peer d).mid ∨ (c.peer d).stop ≤ (c.source d).mid
  split : (c.source d).start + 2^c.b ≤ (c.peer d).start ∨
    (c.peer d).start + 2^c.b ≤ (c.source d).start

theorem DiscTurn.ofQueues (ok : c.Safe) (h : DiscInputs c s) (queues : DiscQueues c s d) :
    DiscTurn c s d := by
  have l := queues.left
  have r := queues.right
  by_cases e : d%2 = 0
  · have left : c.source d = c.left := by unfold DiscPlan.source discFlip;rw [e];rfl
    have right : c.peer d = c.right := by unfold DiscPlan.peer discFlip;rw [e];rfl
    have half : (d+1)/2 = d/2 := by omega
    rw [half] at l
    constructor <;> simp only [DiscPlan.peers,left,right,e,half] <;>
      first | exact h.left | exact h.right | exact ok.left | exact ok.right | exact l | exact r |
        exact ok.separate | exact ok.split
  · have one : d%2 = 1 := by omega
    have left : c.peer d = c.left := by unfold DiscPlan.peer discFlip;rw [one];rfl
    have right : c.source d = c.right := by unfold DiscPlan.source discFlip;rw [one];rfl
    constructor <;> simp only [DiscPlan.peers,left,right,one] <;>
      first | exact h.left | exact h.right | exact ok.left | exact ok.right | exact l | exact r |
        exact ok.separate.symm | exact ok.split.symm

theorem DiscQueues.next
    (src : Buckets s (c.source d).start (c.source d).mid c.b ((c.source d).items (d/2+1)))
    (other : Buckets s (c.peer d).start (c.peer d).mid c.b (c.peers d)) : DiscQueues c s (d+1) := by
  unfold DiscPlan.peers at other
  by_cases h : d%2 = 0
  · have left : c.source d = c.left := by unfold DiscPlan.source discFlip;rw [h];rfl
    have right : c.peer d = c.right := by unfold DiscPlan.peer discFlip;rw [h];rfl
    rw [left] at src;rw [right] at other
    refine ⟨?_,other⟩
    rw [show (d+1+1)/2 = d/2+1 by omega];exact src
  · have one : d%2 = 1 := by omega
    have left : c.peer d = c.left := by unfold DiscPlan.peer discFlip;rw [one];rfl
    have right : c.source d = c.right := by unfold DiscPlan.source discFlip;rw [one];rfl
    rw [right] at src;rw [left] at other
    refine ⟨?_,?_⟩
    · rw [show (d+1+1)/2 = (d+1)/2 by omega];exact other
    · rw [show (d+1)/2 = d/2+1 by omega];exact src

theorem DiscTurn.skip (turn : DiscTurn c s d) (missing : ¬ d/2 < discSize c.nl c.nr d) :
    DiscQueues c s (d+1) := by
  rw [← c.sized] at missing
  have eq : (c.source d).items (d/2+1) = (c.source d).items (d/2) := by
    unfold DiscInput.items
    rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
  exact DiscQueues.next (by rw [eq];exact turn.buckets) turn.rest
theorem DiscPlan.matched (cur : (c.source d).first[d/2]? = some node) :
    (discPass d).matching c.b node (c.peers d) =
      newp (agree c.b) c.left.first c.right.first d := by
  by_cases e : d%2 = 0
  · have side : c.source d = c.left := by unfold DiscPlan.source discFlip;rw [e];rfl
    have peer : c.peer d = c.right := by unfold DiscPlan.peer discFlip;rw [e];rfl
    have flip : discPass d = .first false := by unfold discPass discFlip;rw [e];rfl
    rw [side] at cur
    rw [DiscPlan.peers,peer,show (d+1)/2 = d/2 by omega,flip,newp,if_pos e,cur]
    rw [Pass.matching,DiscInput.items,List.filter_map,List.map_map,Option.toList_some,List.flatMap_singleton]
    rfl
  · have one : d%2 = 1 := by omega
    have side : c.source d = c.right := by unfold DiscPlan.source discFlip;rw [one];rfl
    have peer : c.peer d = c.left := by unfold DiscPlan.peer discFlip;rw [one];rfl
    have flip : discPass d = .first true := by unfold discPass discFlip;rw [one];rfl
    rw [side] at cur
    rw [DiscPlan.peers,peer,show (d+1)/2 = d/2+1 by omega,flip,newp,if_neg e,cur]
    rw [Pass.matching,DiscInput.items,List.filter_map,List.map_map,Option.toList_some,List.flatMap_singleton]
    rfl

theorem DiscQueues.after (h : DiscQueues c s d) (safe : c.Safe) (input : DiscInputs c s)
    (journal : Journal pass sp ix base m z cap L R s j es visits f final) :
    DiscQueues c f d :=
  ⟨journal.discBuckets h.left input.left.row.limit
      ((safe.left.fit _).trans (by have := safe.seats;omega)),
    journal.discBuckets h.right input.right.row.limit
      ((safe.right.fit _).trans (by have := safe.seats;omega))⟩

theorem DiscInputs.push (h : DiscInputs c s) (ok : c.Safe)
    (fr : BucketFrame s u start n base endId) : DiscInputs c u := by
  have seats := ok.seats
  have stack (i : ℕ) (hi : i < 28) := fr.discStack ok.space (cell c.caller i)
    (by rw [cell_nat ok.stack hi.le,ok.caller];omega)
  exact ⟨h.left.push (ok.left.bound.trans (by omega)) fr,
    h.right.push (ok.right.bound.trans (by omega)) fr,
    (stack 1 (by decide)).trans h.saved,(stack 2 (by decide)).trans h.ptr⟩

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
abbrev DiscPlan.pairCode (c : DiscPlan) (x : Node) := x.toNat % 2^c.b
abbrev DiscPlan.leftKey (c : DiscPlan) (d : ℕ) (x : Node) := (c.source d).start + c.pairCode x
abbrev DiscPlan.rightKey (c : DiscPlan) (d : ℕ) (x : Node) := (c.peer d).start + c.pairCode x
abbrev DiscPlan.groupIds (c : DiscPlan) (d : ℕ) (x : Node) :=
  group c.b (c.pairCode x) (c.peer d).mid (c.peers d)

theorem DiscPlan.tag_lt (c : DiscPlan) (x : Node) : c.pairCode x < 2^c.b := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem DiscTurn.pushed (turn : DiscTurn c s d) (ok : c.Safe)
    (active : d/2 < (c.source d).first.length)
    (hit : (c.source d).first[d/2] = node)
    (mem : u.mem = (enqueue s (c.leftKey d node) ((c.source d).mid+d/2)).mem) :
    (c.source d).push c.b s u ∧ DiscQueues c u (d+1) ∧
    Chain u (c.rightKey d node) (c.groupIds d node) := by
  have hitTag := c.tag_lt node
  have room := turn.main.row.limit
  have other := turn.other.row.limit
  have len : ((c.source d).items (d/2)).length = d/2 :=
    ((c.source d).length _).trans (Nat.min_eq_left active.le)
  have bound := turn.small.bound
  have seats := ok.seats
  have low := turn.small.pos
  have lt : (c.source d).mid+d/2 < (c.source d).stop := Nat.add_lt_add_left active _
  have top : (c.source d).mid + ((c.source d).items (d/2)).length < 160000 := by omega
  have sep : (c.source d).mid + ((c.source d).items (d/2)).length < (c.peer d).mid ∨
      (c.peer d).mid + (c.peers d).length ≤ (c.source d).mid := by
    have split := turn.separate
    have small : (c.peer d).mid + (c.peers d).length ≤ (c.peer d).stop := by
      unfold DiscPlan.peers DiscInput.stop
      rw [DiscInput.length];omega
    omega
  have a := turn.buckets.push (x:=.low node 0) low top room
  have b := turn.buckets.apart (x:=.low node 0) turn.rest top room other turn.split sep
  rw [len] at a b
  have append : (c.source d).items (d/2+1) = (c.source d).items (d/2) ++ [VT.low node 0] := by
    unfold DiscInput.items
    rw [List.take_succ_eq_append_getElem active,List.map_append,List.map_singleton,hit]
  have left : Buckets u (c.source d).start (c.source d).mid c.b ((c.source d).items (d/2+1)) :=
    by rw [append];exact buckets_same a mem
  have rest : Buckets u (c.peer d).start (c.peer d).mid c.b (c.peers d) := buckets_same b mem
  have push : (c.source d).push c.b s
      (enqueue s (c.leftKey d node) ((c.source d).mid+d/2)) := by
    unfold DiscPlan.leftKey
    refine BucketFrame.push (turn.buckets _ hitTag) ⟨by omega,by omega⟩
      ⟨by omega,lt⟩ ?_ (by omega) (by omega)
    intro i hi
    have := group_range hi
    omega
  exact ⟨push.trans (.ofMem mem),DiscQueues.next left rest,rest _ hitTag⟩

structure DiscQueued (c : DiscPlan) (s u : MachineState) (d j g : ℕ) (cur : Node) : Prop where
  push : (c.source d).push c.b s u
  queues : DiscQueues c u (d+1)
  chain : Chain u (c.rightKey d cur) (c.groupIds d cur)
  start : BucketStart (discPass d) u c.sp c.ix c.m g j (headId (c.groupIds d cur))
  saved : DiscSaved u c.sp c.ix c.m d
  keyAt : (c.source d).first[d/2]? = some cur
  read : PeerRead (discPass d) u c.base (c.peer d).mid c.left.ledger c.right.ledger (c.peers d)
  child : Child u ((discPass d).activeLedger c.left.ledger c.right.ledger) g cur
  lt : g < c.base

theorem DiscTurn.queue (turn : DiscTurn c s d) (ok : c.Safe)
    (pc : s.pc = 0x4838) (pick : DiscPick s c.sp c.ix c.m c.nl c.nr d)
    (present : d/2 < discSize c.nl c.nr d) (used : s.getMem (rowAddr c.ix 10) = word j) :
    ∃ u n g cur, Steps signImage s n n u ∧ n ≤ 62 ∧ DiscQueued c s u d j g cur := by
  rw [← c.sized] at present
  let cur := (c.source d).first[d/2]
  have seats := ok.seats
  have bound := turn.small.bound
  have fit := turn.fit.bound
  have small : (c.source d).lo/2 + d/2 < 86000 := by
    unfold DiscInput.stop DiscInput.mid at bound;omega
  have sep : c.rightKey d cur ≠ c.leftKey d cur := by
    have := turn.split;have := c.tag_lt cur
    unfold DiscPlan.rightKey DiscPlan.leftKey;omega
  obtain ⟨g,read,low,child⟩ := turn.main.read _ present
  have own := turn.buckets _ (c.tag_lt cur)
  have opposite := turn.rest _ (c.tag_lt cur)
  obtain ⟨u,n,su,hn,start,saved,_,mem⟩ := disc_enqueue pc pick turn.main.lo turn.small.low
    rfl small read child.bound child.value ok.width turn.main.row turn.other.row rfl rfl sep
    own.tail_bound own.bound opposite.head (head_bounded opposite.links) used
  obtain ⟨push,qs,chain⟩ := turn.pushed ok present rfl mem
  have other := turn.other.push (by omega) push
  refine ⟨u,n,g,cur,su,hn,push,qs,chain,start,saved,List.getElem?_eq_getElem present,
    other.peer _ rfl (c.opposite d) _,?_,low⟩
  rw [c.active]
  exact push.discChild child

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
variable {o : MachineState} {xs : List Node}
/-- State at 0x4934 after a call of the opposite-bucket loop, including
the complete trace from the first discovery step. -/
structure DiscCompleted (c : DiscPlan) (o : MachineState) (old : Entries) (d : ℕ)
    (f : MachineState) (final : Entries) : Prop where
  trace : DiscTrace c o old f final (c.before (d+1))
  store : DiscStore c f final (c.before (d+1)).length
  queues : DiscQueues c f (d+1)
  pc : f.pc = 0x4934
  saved : DiscSaved f c.sp c.ix c.m d
  count : f.getReg .x12 = word (c.before (d+1)).length

theorem DiscQueued.finish (h : DiscQueued c s u d (c.before d).length g node)
    (ok : c.Safe) (input : DiscInputs c s) (hd : d < c.nl+c.nr)
    (before : DiscTrace c o old s es (c.before d))
    (store : DiscStore c s es (c.before d).length)
    (eq : visits.map Visit.key = c.fresh d)
    (out : BucketResult (discPass d) u c.sp c.m g (c.before d).length c.pos c.l c.a
      c.b c.cap c.lt c.rt c.left.ledger c.right.ledger es visits f final) :
    DiscCompleted c o old d f final := by
  obtain ⟨v,mv,trace⟩ := out.trace
  have push := h.push.trans (BucketFrame.ofMem mv)
  have len := congrArg List.length eq
  rw [List.length_map] at len
  have full : (c.before (d+1)).length = (c.before d).length + visits.length := by
    rw [c.next,List.length_append,len]
  refine ⟨?_,?_,?_,out.pc,h.saved.move out.regs,?_⟩
  · rw [c.next,← eq]
    exact .tick (flip:=discFlip d) before push trace
  · rw [full]
    exact ⟨out.row,out.data,out.count,store.keys.advance trace eq hd⟩
  · exact (h.queues.same mv).after ok (input.push ok push) trace
  · rw [full];exact out.counter (discFlip d) rfl

/-- Calls the actual inner loop for this side, on the corresponding
prefix of the peer list. -/
theorem DiscQueued.run (h : DiscQueued c s u d (c.before d).length g node)
    (xs : List Node) (ok : c.Safe) (input : DiscInputs c s) (hd : d < c.nl+c.nr)
    (before : DiscTrace c o old s es (c.before d))
    (store : DiscStore c s es (c.before d).length) :
    Within signImage u (c.add xs (c.fresh d) es)
      (3 + 2835*(c.fresh d).length) (DiscCompleted c o old d) := by
  have now := store.push ok h.push
  have eq : ((discPass d).matching c.b node (c.peers d)).take
      (c.cap-(c.before d).length) = c.fresh d := by
    rw [DiscPlan.matched h.keyAt];rfl
  have sep : (c.peer d).mid + (c.peers d).length ≤ c.m := by
    unfold DiscPlan.peers DiscPlan.peer DiscPlan.side
    split
    · exact ok.right.fit _
    · exact ok.left.fit _
  have loop := runChainBucket xs ok.space ok.site ok.ne now.static now.ledger ok.bound ok.seats
    (pass:=discPass d) (j:=(c.before d).length) (peers:=c.peers d) (cur:=node)
    (by rw [eq];exact store.room) now.used h.start (c.small _) (by intro e;cases e)
    h.chain h.read h.child h.lt sep
  dsimp only at loop
  rw [eq] at loop
  refine loop.weaken le_rfl ?_
  rintro f final ⟨visits,keys,_,out⟩
  exact h.finish ok input hd before store keys out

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
variable {o : MachineState} {xs : List Node}
inductive DiscControl (c : DiscPlan) (s : MachineState) (d : ℕ) : Prop where
  | done (pc : s.pc = 0x42f0) (regs : DiscCore s c.sp c.ix c.m)
      (stop : d = c.nl+c.nr ∨ (c.before d).length = c.cap)
  | more (pc : s.pc = 0x4814) (regs : DiscLoop s c.sp c.ix c.m c.nl c.nr d)
      (queues : DiscQueues c s d) (lt : d < c.nl+c.nr)

structure DiscState (c : DiscPlan) (o : MachineState) (old : Entries) (d : ℕ)
    (s : MachineState) (es : Entries) : Prop where
  trace : DiscTrace c o old s es (c.before d)
  store : DiscStore c s es (c.before d).length
  control : DiscControl c s d

theorem disc_rejoin (ok : c.Safe) (initial : DiscInputs c o) (hd : d < c.nl+c.nr)
    (before : DiscTrace c o old s es (c.before (d+1)))
    (store : DiscStore c s es (c.before (d+1)).length)
    (pc : s.pc = 0x4808) (loop : DiscLoop s c.sp c.ix c.m c.nl c.nr d)
    (queues : DiscQueues c s (d+1)) :
    ∃ u, Steps signImage s 3 3 u ∧ DiscState c o old (d+1) u es := by
  have read := initial.later ok before
  obtain ⟨u,su,pu,regs,_,mem⟩ := disc_advance pc loop (read.counts ok) hd
  refine ⟨u,su,before.same mem,store.same ok mem,?_⟩
  split at pu
  · next lt => exact .more pu regs (queues.same mem) lt
  · exact .done pu regs.toDiscCore (.inl (by omega))

theorem DiscCompleted.resume (h : DiscCompleted c o old d s es) (ok : c.Safe)
    (initial : DiscInputs c o) (hd : d < c.nl+c.nr) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 15 ∧ DiscState c o old (d+1) u es := by
  have input := initial.later ok h.trace
  obtain ⟨v,n,sv,hn,branch,_,mem⟩ := disc_resume h.pc h.saved h.count h.store.capacity
    (c.small _) ok.cap (input.counts ok) ok.stack input.saved input.ptr
  have trace := h.trace.same mem
  have store := h.store.same ok mem
  split at branch
  · next stop =>
    exact ⟨v,n,sv,by omega,trace,store,.done branch.1 branch.2 (.inr stop)⟩
  · obtain ⟨u,vu,state⟩ := disc_rejoin ok initial hd trace store branch.1 branch.2 (h.queues.same mem)
    exact ⟨u,_,sv.trans vu,by omega,state⟩

def DiscPlan.tickCost (c : DiscPlan) (d : ℕ) := 89 + 2835*(c.fresh d).length

theorem disc_active_step (xs : List Node) (ok : c.Safe) (initial : DiscInputs c o)
    (hd : d < c.nl+c.nr) (before : DiscTrace c o old s es (c.before d))
    (store : DiscStore c s es (c.before d).length)
    (turn : DiscTurn c s d) (pc : s.pc = 0x4838)
    (pick : DiscPick s c.sp c.ix c.m c.nl c.nr d)
    (present : d/2 < discSize c.nl c.nr d) :
    Within signImage s (c.add xs (c.fresh d) es)
      (62 + (3 + 2835*(c.fresh d).length + 15)) (DiscState c o old (d+1)) := by
  obtain ⟨u,n,g,cur,su,le,queued⟩ := turn.queue ok pc pick present store.used
  have run := queued.run xs ok (initial.later ok before) hd before store
  refine Within.prefix_steps su (run.suffix_steps ?_) le le
  intro v final done
  obtain ⟨f,m,vf,hm,next⟩ := done.resume ok initial hd
  exact ⟨f,m,m,vf,hm,hm,next⟩

theorem DiscState.advance (state : DiscState c o old d s es) (xs : List Node)
    (ok : c.Safe) (initial : DiscInputs c o) (hd : d < c.nl+c.nr) :
    Within signImage s (c.add xs (c.fresh d) es) (c.tickCost d) (DiscState c o old (d+1)) := by
  have trace := state.trace
  have store := state.store
  cases state.control with
  | done pc regs stop =>
    have full := stop.resolve_left (by omega)
    have nil := c.covered d full
    have eq : c.before (d+1) = c.before d := by rw [c.next,nil,List.append_nil]
    have done : DiscState c o old (d+1) s es :=
      ⟨by rw [eq];exact trace,by rw [eq];exact store,.done pc regs (.inr (by rw [eq,full]))⟩
    rw [nil,DiscPlan.add,addM]
    exact (Within.ret es (P:=DiscState c o old (d+1)) done).weaken (Nat.zero_le _) (fun _ _ h => h)
  | more pc regs queues _ =>
    obtain ⟨u,su,pu,pick,_,mem⟩ := disc_choose pc regs ((initial.later ok trace).counts ok) hd
    have next := trace.same mem
    have data := store.same ok mem
    have turn := DiscTurn.ofQueues ok (initial.later ok next) (queues.same mem)
    split at pu
    · next present =>
      have run := disc_active_step xs ok initial hd next data turn pu pick present
      exact (Within.prefix_steps su run le_rfl le_rfl).weaken
        (by unfold DiscPlan.tickCost;omega) (fun _ _ h => h)
    · next missing =>
      have nil := c.missing d missing
      have eq : c.before d = c.before (d+1) := by rw [c.next,nil,List.append_nil]
      obtain ⟨f,uf,done⟩ := disc_rejoin ok initial hd (by rw [← eq];exact next)
        (by rw [← eq];exact data) pu pick.toDiscLoop (turn.skip missing)
      rw [nil,DiscPlan.add,addM]
      have ret : Within signImage f (pure es) 0 (DiscState c o old (d+1)) := .ret es done
      exact (Within.prefix_steps (su.trans uf) ret le_rfl le_rfl).weaken
        (by unfold DiscPlan.tickCost;omega) (fun _ _ h => h)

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
variable {o : MachineState} {xs : List Node}
/-- Input at 0x42e0 after clearing both ranges. The two key facts on the
initial ledger come from Replay.Ordered.unique and Replay.Ordered.first. -/
structure DiscStart (c : DiscPlan) (s : MachineState) (es : Entries) : Prop where
  pc : s.pc = 0x42e0
  core : DiscCore s c.sp c.ix c.m
  left : s.getReg .x12 = rowAddr (2*c.ix) 0
  input : DiscInputs c s
  row : Static s c.pos c.l c.tree c.a
  data : c.ledger s es
  zero : s.getMem (rowAddr c.ix 10) = word 0
  clearL : ∀ pairCode, pairCode < 2^c.b → entry s (c.left.start+pairCode) = 0
  clearR : ∀ pairCode, pairCode < 2^c.b → entry s (c.right.start+pairCode) = 0
  unique : (es.map Prod.fst).Nodup
  lazy : es.map Prod.fst <+: c.full

theorem DiscStart.initial (h : DiscStart c s es) (ok : c.Safe) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 12 ∧ DiscState c s es 0 u es := by
  obtain ⟨u,n,su,hn,branch,_,mem⟩ := disc_begin h.pc h.core h.left (h.input.counts ok)
  have store : DiscStore c s es 0 := ⟨h.row,h.data,h.zero,h.unique,h.lazy.subset⟩
  have qs : DiscQueues c s 0 := .init h.clearL h.clearR
  have nil : c.before 0 = [] := by rw [DiscPlan.before,disc,List.take_nil]
  refine ⟨u,n,su,hn,?_,?_,?_⟩
  · rw [nil];exact DiscTrace.nil.same mem
  · rw [nil];exact store.same ok mem
  · split at branch
    · next zero => exact .done branch.1 branch.2 (.inl zero.symm)
    · exact .more branch.1 branch.2 (qs.same mem) (by omega)

theorem DiscStart.through (h : DiscStart c s es) (ok : c.Safe) (xs : List Node)
    (hd : d ≤ c.nl+c.nr) :
    Within signImage s (c.add xs (c.before d) es)
      (12 + 89*d + 2835*(c.before d).length) (DiscState c s es d) := by
  induction d with
  | zero =>
    obtain ⟨u,n,su,hn,start⟩ := h.initial ok
    have ret : Within signImage u (pure es) 0 (DiscState c s es 0) := .ret es start
    rw [DiscPlan.add,DiscPlan.before,disc,List.take_nil,addM]
    exact (Within.prefix_steps su ret hn hn).weaken (by omega) (fun _ _ v => v)
  | succ d ih =>
    have prior := ih (by omega)
    have run := prior.bind (f:=c.add xs (c.fresh d))
      (Q:=DiscState c s es (d+1)) (e:=c.tickCost d) (fun _ _ st => st.advance xs ok h.input hd)
    have eq : c.add xs (c.before (d+1)) es =
        (c.add xs (c.before d) es >>= c.add xs (c.fresh d)) := by
      rw [c.next];exact disc_append_add _ _ _ _ _ _
    rw [eq]
    exact run.weaken (by rw [c.next,List.length_append,DiscPlan.tickCost];omega) (fun _ _ v => v)

/-- The post-discovery boundary before rebuilding the right clean queue. -/
structure DiscFinal (c : DiscPlan) (s : MachineState) (es : Entries)
    (f : MachineState) (final : Entries) : Prop where
  pc : f.pc = 0x42f0
  core : DiscCore f c.sp c.ix c.m
  input : DiscInputs c f
  row : Static f c.pos c.l c.tree c.a
  count : f.getMem (rowAddr c.ix 10) = word c.full.length
  data : c.ledger f final
  prior : es <+: final
  keys : DiscKeys c final
  size : final.length ≤ c.cap
  trace : DiscTrace c s es f final c.full

theorem DiscState.finish (state : DiscState c s es (c.nl+c.nr) f final) (initial : DiscInputs c s)
    (ok : c.Safe) : DiscFinal c s es f final := by
  have h := state.store
  have trace := state.trace
  rw [c.complete] at h trace
  cases state.control with
  | done pc core _ =>
    exact ⟨pc,core,initial.later ok trace,h.static,h.used,h.ledger,trace.prior,h.keys,
      h.keys.size.trans c.full_bound,trace⟩
  | more _ _ _ lt => exact (Nat.lt_irrefl _ lt).elim

/-- Full first-discovery phase, including the two empty-child exits, skipped
iterations, full parents and all machine insert calls on the discovery pairs. -/
theorem runDiscovery (xs : List Node) (ok : c.Safe) (start : DiscStart c s es) :
    Within signImage s (addM (context c.pos c.l xs) c.a.k c.a.i
      (dl c.b c.cap c.left.first c.right.first) es)
      (12 + 89*(c.nl+c.nr) + 2835*c.full.length) (DiscFinal c s es) := by
  have run := start.through ok xs (d:=c.nl+c.nr) le_rfl
  rw [c.complete] at run
  exact run.weaken le_rfl (fun _ _ h => h.finish start.input ok)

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
set_option maxHeartbeats 1000000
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

open Unwind (valueAt)
open KeyRoot.Search (headId ptr32 room32 ptr32_nat ptr32_valid sw_step trunc_word sw_zero)
open SignerFill (entry key keysBase tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Chain group group_range Buckets BoundedTail)
variable {s u v w f : MachineState} {sp ix t n b start k i j g lo m nl nr cap d r h z q : ℕ}
  {node : Node}

open SignerFill.Model (MarkedAt Static)
open S2769 (dl agree addM)
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open KeyRoot.Search (head_bounded)
variable {base endId bl br al ar l : ℕ} {L R X Y vs : List Node} {xt yt : List VT}
  {pass : Pass} {lt rt : Tr} {es final old : Entries} {p : Key} {visits : List Visit}
  {pos : Pos} {a : Search.Init.Args}

variable {c : DiscPlan} {keys : List Key} {flip : Bool}
variable {o : MachineState} {xs : List Node}
open Unwind (childrenAt)
variable {out : Lists} {cur : VT}
theorem DiscFinal.knownF (h : DiscFinal c s es f final) (safe : c.Safe) :
    ∀ p ∈ c.full, Found final p := by
  intro p mem
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  obtain ⟨x,hx,_⟩ := h.trace.arrays (by have := safe.seats;have := c.full_bound;omega) hi
  exact ⟨x,hx⟩

theorem DiscFinal.fst (h : DiscFinal c s es f final) (safe : c.Safe) :
    KeyRoot.Search.Batch.Segment f firstBase c.m (c.full.map (pairSlot c.base final)) := by
  intro i hi
  rw [List.getElem_map]
  rw [List.length_map] at hi
  obtain ⟨_,_,arr⟩ := h.trace.arrays (by have := safe.seats;have := c.full_bound;omega) hi
  exact arr

/-- Rebuilding a queue leaves the discovery list, its count and the
dictionaries intact for the clean scan. -/
theorem DiscFinal.afterPush (h : DiscFinal c s es f final) (safe : c.Safe)
    (frame : BucketFrame f u start n base endId) :
    Static u c.pos c.l c.tree c.a ∧ c.ledger u final ∧
    u.getMem (rowAddr c.ix 10) = word c.full.length ∧
    KeyRoot.Search.Batch.Segment u firstBase c.m (c.full.map (pairSlot c.base final)) := by
  refine ⟨frame.discStatic safe.high h.row,frame.discLedger safe.high h.data,
    (frame.discRow safe.high (by decide)).trans h.count,?_⟩
  intro i hi
  have small : c.m+i < 86000 := by
    rw [List.length_map] at hi;have := safe.seats;have := c.full_bound;omega
  exact (frame.discArray (.first false) small).trans (h.fst safe _ hi)

theorem BucketFrame.archive (frame : BucketFrame s u start n base endId) :
    Archive s u := by
  refine SignerFill.Model.Archive.ofRows (frame.mem _ (.inl (by decide)))
    (fun _ hi => frame.discField hi (by decide)) (fun _ hi => frame.discField hi (by decide))
    (fun _ _ hi old => frame.discValues hi old) ?_
  intro i hi
  obtain ⟨_,_,kids,low,top,eq⟩ := Unwind.valueValid hi
  exact frame.mem _ (by rw [kids.nat];omega)

theorem BucketFrame.rowResult (frame : BucketFrame s u start n base endId)
    (h : RowResult s t lo cap vs out) : RowResult u t lo cap vs out := by
  have lim := h.range
  refine ⟨h.high,h.limit,lim,(frame.discRow h.high (by decide)).trans h.base,
    (frame.discRow h.high (by decide)).trans h.fc,
    (frame.discRow h.high (by decide)).trans h.cc,h.fs,h.cs,?_,?_⟩
  · intro i hi
    obtain ⟨g,r,low,up,child⟩ := h.first i hi
    have small : lo/2+i < 86000 := by have := h.limit;have := h.fs;omega
    exact ⟨g,(frame.discArray (.first false) small).trans r,low,up,frame.discChild child⟩
  · intro i hi
    obtain ⟨g,r,low,up,child,recg⟩ := h.clean i hi
    have small : lo/2+i < 86000 := by have := h.limit;have := h.cs;omega
    exact ⟨g,(frame.discArray .clean small).trans r,low,up,frame.discChild child,
      frame.archive _ _ _ recg⟩

theorem BucketFrame.refs (frame : BucketFrame s u start n base endId)
    (h : CleanRefs s t lo k vs xt) (small : k+xt.length ≤ 86000) : CleanRefs u t lo k vs xt := by
  refine ⟨h.unique,?_⟩
  intro i hi
  obtain ⟨g,r,low,child,recg⟩ := h.read i hi
  exact ⟨g,(frame.discArray .clean (by omega)).trans r,low,frame.discChild child,
    frame.archive _ _ _ recg⟩
theorem DiscTrace.level (h : DiscTrace c s old f final keys) :
    f.getMem 1891664 = s.getMem 1891664 := by
  induction h with
  | nil => rfl
  | same _ eq ih => exact (congrFun eq _).trans ih
  | tick _ push journal ih =>
    exact journal.level.trans ((push.mem _ (.inl (by decide))).trans ih)

/-- Records rooted below the active parent survive queue writes and
parent insertions at every iteration. -/
theorem DiscTrace.descendant (h : DiscTrace c s old f final keys) (ok : c.Safe)
    (level : s.getMem 1891664 = addr c.l) (fit : final.length ≤ 2*c.cap)
    (below : c.ix < t) (record : Record s t i cur) : Record f t i cur := by
  induction h with
  | nil => exact record
  | same _ eq ih =>
    have a : Archive _ _ := SignerFill.Model.Archive.low (fun q _ => congrFun eq q)
    exact a _ _ _ (ih fit)
  | tick prior push journal ih =>
    have old := ih (journal.prior.length_le.trans fit)
    have lvl := (push.mem 1891664 (.inl (by decide))).trans (prior.level.trans level)
    exact journal.descendant ok.site ok.ne lvl fit below (push.archive _ _ _ old)

theorem DiscTrace.refs (h : DiscTrace c s old f final keys) (ok : c.Safe)
    (level : s.getMem 1891664 = addr c.l) (fit : final.length ≤ 2*c.cap)
    (below : c.ix < t) (a : CleanRefs s t c.base start vs xt)
    (small : start+xt.length ≤ 86000) : CleanRefs f t c.base start vs xt := by
  refine ⟨a.unique,?_⟩
  intro i hi
  obtain ⟨g,r,low,child,recg⟩ := a.read i hi
  exact ⟨g,(h.lists (pass:=.clean) (i:=start+i) (by omega) (.inl (by decide))).trans r,low,
    h.child low child,h.descendant ok level fit below recg⟩

theorem DiscTrace.rowResult (h : DiscTrace c s old f final keys) (ok : c.Safe)
    (level : s.getMem 1891664 = addr c.l) (fit : final.length ≤ 2*c.cap)
    (below : c.ix < t) (a : RowResult s t lo cap vs out)
    (before : lo+vs.length ≤ c.base) (left : lo/2+out.1.length ≤ c.m) :
    RowResult f t lo cap vs out := by
  have high := a.high
  have lim := a.range
  have row (j : ℕ) (hj : j < 14) := h.row high hj (.inl below.ne')
  refine ⟨high,a.limit,lim,(row 5 (by decide)).trans a.base,
    (row 10 (by decide)).trans a.fc,(row 11 (by decide)).trans a.cc,a.fs,a.cs,?_,?_⟩
  · intro i hi
    obtain ⟨g,r,low,up,child⟩ := a.first i hi
    have small : lo/2+i < 86000 := by have := ok.seats;omega
    exact ⟨g,(h.lists (pass:=.first false) small (.inr (.inl (by omega)))).trans r,
      low,up,h.child (by omega) child⟩
  · intro i hi
    obtain ⟨g,r,low,up,child,recg⟩ := a.clean i hi
    have small : lo/2+i < 86000 := by have := a.limit;have := a.cs;omega
    exact ⟨g,(h.lists (pass:=.clean) small (.inl (by decide))).trans r,low,up,
      h.child (by omega) child,h.descendant ok level fit below recg⟩

theorem DiscFinal.rowResult (h : DiscFinal c s es f final) (ok : c.Safe)
    (below : c.ix < t) (a : RowResult s t lo cap vs out)
    (before : lo+vs.length ≤ c.base) (left : lo/2+out.1.length ≤ c.m) :
    RowResult f t lo cap vs out :=
  h.trace.rowResult ok (h.trace.level.symm.trans h.row.coord.globals.1)
    (by have := h.size;omega) below a before left

theorem RowResult.discData {target : DiscInput} (h : RowResult s t target.lo cap target.ledger out)
    (row : BucketRow s t target.start (2^b)) (eq : out.1 = target.first)
    (limit : target.lo+target.ledger.length ≤ base) : target.Data s t b base := by
  refine ⟨row,h.base,by rw [← eq];exact h.fc,?_⟩
  rw [← eq]
  intro i hi
  obtain ⟨g,r,_,up,child⟩ := h.first i hi
  exact ⟨g,r,by omega,child⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

def DiscPlan.clean (c : DiscPlan) (xs ys : List VT) : CleanPlan :=
  ⟨c.sp,c.pos,c.l,c.a,c.b,c.cap,c.lt,c.rt,c.left.ledger,c.right.ledger,xs,ys,
    c.left.lo,c.right.start,c.right.mid,c.full⟩

structure DiscChildren (c : DiscPlan) (s : MachineState) (lc rc : ℕ) (xs ys : List VT) : Prop where
  left : RowResult s (2*c.ix) c.left.lo lc c.left.ledger (c.left.first,xs)
  right : RowResult s (2*c.ix+1) c.right.lo rc c.right.ledger (c.right.first,ys)
  lbase : c.left.lo + c.left.ledger.length ≤ c.base
  rbase : c.right.lo + c.right.ledger.length ≤ c.base
  lbound : c.left.mid + xs.length ≤ c.m
  rbound : c.right.mid + ys.length ≤ c.m
  luniq : UniqueVals xs
  runiq : UniqueVals ys
  zero : s.getMem (rowAddr c.ix 11) = word 0

theorem DiscChildren.later (kids : DiscChildren dp s lc rc xs ys) (ok : dp.Safe)
    (dis : DiscFinal dp s es f final) : DiscChildren dp f lc rc xs ys := by
  have := ok.positive
  exact ⟨dis.rowResult ok (by omega) kids.left kids.lbase ok.left.bound,
    dis.rowResult ok (by omega) kids.right kids.rbase ok.right.bound,
    kids.lbase,kids.rbase,kids.lbound,kids.rbound,kids.luniq,kids.runiq,
    (dis.trace.row ok.high (by decide) (.inr (by decide))).trans kids.zero⟩

theorem DiscChildren.safe (kids : DiscChildren dp s lc rc xs ys) (ok : dp.Safe)
    (mid : dp.m = dp.base/2) (uniq : ((dp.clean xs ys).full.map pairInputKey).Nodup) :
    (dp.clean xs ys).Safe := by
  exact ⟨ok.space,ok.site,ok.ne,ok.width,kids.left.cs.trans kids.left.limit,ok.left.low.le,
    kids.lbound.trans mid.le,kids.rbound.trans mid.le,ok.bound,dp.full_bound,uniq⟩

theorem BucketFrame.bucketRow (frame : BucketFrame s u start n base endId)
    (h : BucketRow s t i j) : BucketRow u t i j :=
  ⟨h.high,h.pos,h.limit,(frame.discRow h.high (by decide)).trans h.base,
    (frame.discRow h.high (by decide)).trans h.size⟩

theorem DiscFinal.prepare (dis : DiscFinal dp s es f final)
    (ok : dp.Safe) (mid : dp.m = dp.base/2) (kids : DiscChildren dp s lc rc xs ys) :
    ∃ u d, Steps signImage f d d u ∧ d ≤ 26+4*2^dp.b+29*ys.length ∧
      CleanEntry (dp.clean xs ys) u ∧ (dp.clean xs ys).Ready u [] final ∧
      BucketFrame f u dp.right.start (2^dp.b) dp.right.mid (dp.right.mid+ys.length) := by
  have high : 2531696 ≤ (cell dp.caller 2).toNat := by
    rw [cell_nat ok.stack (by decide),ok.caller];have := ok.space.below.extra;omega
  have rows := kids.later ok dis
  obtain ⟨u,d,fu,hd,pc,ptr,vals,reg,buckets,frame⟩ :=
    build_clean dis.pc dis.core.fp ok.stack high dis.core.right dis.core.keys
      dis.input.right.row ok.width rows.right ok.right.pos
  have left := frame.rowResult rows.left
  have right := frame.rowResult rows.right
  obtain ⟨st,data,fc,first⟩ := dis.afterPush ok frame
  rw [mid] at first
  have mreg := dis.core.mid
  rw [mid] at mreg
  refine ⟨u,d,fu,hd,⟨pc,(reg _ (by decide)).trans dis.core.rsp,
    (reg _ (by decide)).trans dis.core.tree,ptr.trans dis.input.ptr,
    (reg _ (by decide)).trans dis.core.row,(reg _ (by decide)).trans mreg,
    (reg _ (by decide)).trans dis.core.right,vals⟩,?_,frame⟩
  exact ⟨st,data,dis.size,Nat.zero_le _,left.high,left.base,left.cc,
    left.refs rows.lbase rows.luniq,right.refs rows.rbase rows.runiq,
    frame.bucketRow dis.input.right.row,buckets,fc,
    (frame.discRow ok.high (by decide)).trans rows.zero,dis.knownF ok,
    by simp,first,fun _ h => (Nat.not_lt_zero _ h).elim,by simp⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

def DistinctVals (xs : List VT) := (xs.map VT.val).Nodup

theorem DistinctVals.unique (h : DistinctVals xs) : UniqueVals xs := by
  induction xs with
  | nil => simp [UniqueVals]
  | cons x xs ih =>
    rw [DistinctVals,List.map_cons,List.nodup_cons] at h
    intro a ha b hb e
    rcases List.mem_cons.mp ha with rfl | ma
    · rcases List.mem_cons.mp hb with rfl | mb
      · rfl
      · exact (h.1 (List.mem_map.mpr ⟨_,mb,e.symm⟩)).elim
    rcases List.mem_cons.mp hb with rfl | mb
    · exact (h.1 (List.mem_map.mpr ⟨_,ma,e⟩)).elim
    exact ih h.2 _ ma _ mb e

theorem distinct_pairs (hx : DistinctVals xs) (hy : DistinctVals ys) :
    ((pairs b xs ys).map pairInputKey).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [DistinctVals,List.map_cons,List.nodup_cons] at hx
    rw [pairs,List.flatMap_cons,List.map_append,List.nodup_append]
    refine ⟨?_,ih hx.2,?_⟩
    · rw [List.map_map,List.Nodup,List.pairwise_map]
      rw [DistinctVals,List.Nodup,List.pairwise_map] at hy
      exact (hy.filter _).imp fun ne eq => ne (congrArg Prod.snd eq)
    intro a ha a' ha' eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨x',mx,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨y',_,rfl⟩ := List.mem_map.mp hp
    exact hx.1 (List.mem_map.mpr ⟨x',mx,congrArg Prod.fst eq.symm⟩)

theorem distinct_take (hx : DistinctVals xs) (hy : DistinctVals ys) :
    (((pairs b xs ys).take cap).map pairInputKey).Nodup := by
  rw [List.map_take]
  exact (distinct_pairs hx hy).sublist (List.take_sublist ..)

theorem distinct_joined (known : ∀ z ∈ C, Found es (pairInputKey z))
    (uniq : (C.map pairInputKey).Nodup) : DistinctVals (joinedLists es F C).2 := by
  rw [DistinctVals,joined_clean,List.map_map,List.Nodup,List.pairwise_map,lonePairs,
    List.pairwise_filter]
  rw [List.Nodup,List.pairwise_map] at uniq
  apply uniq.imp_of_mem
  intro z z' hz hz' ne once _ eq
  have a := (known _ hz).hit
  have a' := (known _ hz').hit
  obtain ⟨hi,ixv⟩ := (present_key a).2
  obtain ⟨hj,jxv⟩ := (present_key a').2
  change resultNode es (pairInputKey z) = resultNode es (pairInputKey z') at eq
  have single := eq_of_beq once
  have e := (SignerFill.Model.uniqueIndex hi ixv single).trans
    (SignerFill.Model.uniqueIndex hj (jxv.trans eq.symm) single).symm
  exact pairSlot_ne (base:=0) a a' ne (congrArg (0+·) e)

theorem distinct_tip (len : vs.length = n) : DistinctVals (tipResult n vs).2 := by
  rw [DistinctVals,tipResult]
  simp only [lone,List.filter_map,List.map_map,List.Nodup,List.pairwise_map,List.pairwise_filter]
  apply List.nodup_range.imp_of_mem
  intro i j hi hj ne once _ eq
  have l : i < vs.length := len.symm ▸ List.mem_range.mp hi
  have r : j < vs.length := len.symm ▸ List.mem_range.mp hj
  change vs.getD i 0 = vs.getD j 0 at eq
  change (vs.count (vs.getD i 0) == 1) = true at once
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem l,
    List.getElem?_eq_getElem r,Option.getD_some] at eq once
  have single := eq_of_beq once
  exact ne ((SignerFill.Model.uniqueIndex l rfl single).trans
    (SignerFill.Model.uniqueIndex r eq.symm single).symm)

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

structure JoinTrace (d : DiscPlan) (xs ys : List VT) (s : MachineState) (es : Entries)
    (u : MachineState) (final : Entries) : Prop where
  steps : ∃ f prior v, DiscFinal d s es f prior ∧
    BucketFrame f v d.right.start (2^d.b) d.right.mid (d.right.mid+ys.length) ∧
    CleanEntry (d.clean xs ys) v ∧ CleanFinished (d.clean xs ys) v u final

def DiscPlan.scanCost (d : DiscPlan) (xs ys : List VT) :=
  (12+89*(d.nl+d.nr)+2835*d.full.length) +
  ((26+4*2^d.b+29*ys.length)+(d.clean xs ys).cost)

theorem runBothLists (ok : dp.Safe) (mid : dp.m = dp.base/2) (start : DiscStart dp s es)
    (kids : DiscChildren dp s lc rc xs ys) (hx : DistinctVals xs) (hy : DistinctVals ys)
    (input : List Node) :
    Within signImage s (dp.add input (dp.full ++ (dp.clean xs ys).full.map pairInputKey) es)
      (dp.scanCost xs ys) (JoinTrace dp xs ys s es) := by
  rw [DiscPlan.add,disc_append_add]
  apply Within.bind (runDiscovery input ok start)
  intro f prior dis
  obtain ⟨v,d,fv,hd,entry,ready,frame⟩ := dis.prepare ok mid kids
  have safe := kids.safe ok mid (distinct_take hx hy)
  have run := entry.finish ready safe input
  exact Within.prefix_steps fv
    (run.weaken le_rfl fun _ _ finish => ⟨f,prior,v,dis,frame,entry,finish⟩) hd hd

theorem JoinTrace.results (trace : JoinTrace dp xs ys s es u final)
    (hx : DistinctVals xs) (hy : DistinctVals ys) :
    u.pc = 0x477c ∧ u.getReg .x10 = 0 ∧ u.getReg .x2 = dp.caller ∧
    RowResult u dp.ix dp.base dp.cap (final.map Prod.snd)
      (joinedLists final dp.full (dp.clean xs ys).full) ∧
    final.length ≤ 2*dp.cap ∧
    DistinctVals (joinedLists final dp.full (dp.clean xs ys).full).2 := by
  obtain ⟨_,_,_,_,_,entry,finish⟩ := trace.steps
  exact ⟨finish.pc,finish.ret,finish.sp.trans entry.rsp,finish.rows,finish.fit,
    distinct_joined finish.known (distinct_take hx hy)⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

theorem DiscChildren.push (kids : DiscChildren dp s lc rc xs ys) (ok : dp.Safe)
    (fr : BucketFrame s u start n base endId) : DiscChildren dp u lc rc xs ys :=
  ⟨fr.rowResult kids.left,fr.rowResult kids.right,kids.lbase,kids.rbase,
    kids.lbound,kids.rbound,kids.luniq,kids.runiq,(fr.discRow ok.high (by decide)).trans kids.zero⟩

structure ResetInput (d : DiscPlan) (s : MachineState) (es : Entries) : Prop where
  pc : s.pc = 0x4288
  frame : DiscFrame s d.sp d.ix d.m
  right : s.getReg .x23 = rowAddr (2*d.ix+1) 0
  keys : s.getReg .x26 = 1891692
  input : DiscInputs d s
  static : Static s d.pos d.l d.tree d.a
  data : d.ledger s es
  fc : s.getMem (rowAddr d.ix 10) = word 0
  unique : (es.map Prod.fst).Nodup
  lazy : es.map Prod.fst <+: d.full

def DiscPlan.clearCost (d : DiscPlan) := (6+4*2^d.b)+(8+4*2^d.b)

theorem ResetInput.clear (h : ResetInput dp s es) (ok : dp.Safe) :
    ∃ v u, Steps signImage s dp.clearCost dp.clearCost u ∧
      ResetRange s v dp.left.start (2^dp.b) ∧ ResetRange v u dp.right.start (2^dp.b) ∧
      DiscStart dp u es := by
  obtain ⟨v,sv,pv,left,r1,l⟩ :=
    erase_left h.pc h.frame.fp ok.stack h.input.ptr h.input.left.row h.keys
  obtain ⟨u,vu,pu,table,lid,r2,r⟩ :=
    erase_right pv ((r1 _ (by decide)).trans h.frame.fp) ok.stack
      ((r1 _ (by decide)).trans h.right) (h.input.right.row.move l.stable)
      ((r1 _ (by decide)).trans h.keys)
  have regs := r1.trans r2 (c:=[.x10,.x11,.x12,.x16,.x17]) (by decide) (by decide)
  have lf := l.frame (base:=0) (endId:=0)
  have rf := r.frame (base:=0) (endId:=0)
  have iv := h.input.push ok lf
  have df : DiscFrame u dp.sp dp.ix dp.m := ⟨(regs _ (by decide)).trans h.frame.rsp,
    (regs _ (by decide)).trans h.frame.fp,(regs _ (by decide)).trans h.frame.tree,
    (regs _ (by decide)).trans h.frame.row,(regs _ (by decide)).trans h.frame.mid⟩
  refine ⟨v,u,sv.trans vu,l,r,pu,⟨df,(regs _ (by decide)).trans h.right,
    (regs _ (by decide)).trans h.keys,table,lid.trans iv.saved⟩,
    (r2 _ (by decide)).trans left,iv.push ok rf,
    rf.discStatic ok.high (lf.discStatic ok.high h.static),
    rf.discLedger ok.high (lf.discLedger ok.high h.data),
    (rf.discRow ok.high (by decide)).trans ((lf.discRow ok.high (by decide)).trans h.fc),
    ?_,?_,h.unique,h.lazy⟩
  · intro j hj
    have hi : dp.left.start+j < 160000 := by have := h.input.left.row.limit;omega
    rw [r.read _ hi,if_neg (by have := ok.split;omega),l.read _ hi,if_pos (by omega)]
  · intro j hj
    have hi : dp.right.start+j < 160000 := by have := h.input.right.row.limit;omega
    rw [r.read _ hi,if_pos (by omega)]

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {out : Lists}
theorem PairMemory.discField (h : PairMemory s u) (hi : ix < 1024)
    (hj : j < 14) : u.getMem (SignerFill.field ix j) = s.getMem (SignerFill.field ix j) := by
  have eq := h.row hi hj;rw [row_at] at eq;exact eq

theorem PairMemory.archive (frame : PairMemory s u) : Archive s u := by
  refine SignerFill.Model.Archive.ofRows (frame.before _ (by decide))
    (fun _ hi => frame.discField hi (by decide)) (fun _ hi => frame.discField hi (by decide))
    (fun _ _ hi old => frame.value hi old) ?_
  intro i hi
  obtain ⟨_,_,kids,low,top,eq⟩ := Unwind.valueValid hi
  exact frame.off _ (by rw [OffPairs,kids.nat];omega) (by rw [kids.nat];omega)

theorem PairMemory.discChild (h : PairMemory s u)
    (old : Child s vs i node) : Child u vs i node :=
  ⟨old.bound,h.value old.bound old.value,old.mem,(h.mark old.bound).owner.trans old.owner⟩

theorem PairMemory.discArray (h : PairMemory s u) (pass : Pass) (hi : i < 86000) :
    u.getWord32 (ptr32 pass.array i) = s.getWord32 (ptr32 pass.array i) := by
  have := pass.far
  rw [MachineState.getWord32,h.off _ (.inr (by
    rw [alignToDword_toNat,ptr32_nat pass.room hi.le];omega))
    (by rw [alignToDword_toNat,ptr32_nat pass.room hi.le];omega)];rfl

theorem PairMemory.rowResult (frame : PairMemory s u)
    (h : RowResult s t lo cap vs out) : RowResult u t lo cap vs out := by
  have lim := h.range
  refine ⟨h.high,h.limit,lim,(frame.row h.high (by decide)).trans h.base,
    (frame.row h.high (by decide)).trans h.fc,
    (frame.row h.high (by decide)).trans h.cc,h.fs,h.cs,?_,?_⟩
  · intro i hi
    obtain ⟨g,r,low,up,child⟩ := h.first i hi
    have small : lo/2+i < 86000 := by have := h.limit;have := h.fs;omega
    exact ⟨g,(frame.discArray (.first false) small).trans r,low,up,frame.discChild child⟩
  · intro i hi
    obtain ⟨g,r,low,up,child,recg⟩ := h.clean i hi
    have small : lo/2+i < 86000 := by have := h.limit;have := h.cs;omega
    exact ⟨g,(frame.discArray .clean small).trans r,low,up,frame.discChild child,
      frame.archive _ _ _ recg⟩

theorem PairMemory.bucketRow (h : PairMemory s u)
    (old : BucketRow s t i j) : BucketRow u t i j :=
  ⟨old.high,old.pos,old.limit,(h.row old.high (by decide)).trans old.base,
    (h.row old.high (by decide)).trans old.size⟩

theorem DiscChildren.rebuild (kids : DiscChildren dp s lc rc xs ys) (ok : dp.Safe)
    (fr : PairMemory s u) : DiscChildren dp u lc rc xs ys :=
  ⟨fr.rowResult kids.left,fr.rowResult kids.right,kids.lbase,kids.rbase,
    kids.lbound,kids.rbound,kids.luniq,kids.runiq,(fr.row ok.high (by decide)).trans kids.zero⟩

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}


def kidNonrootCode : List (BitVec 32) := [
  0x001ced37#32, 0xd6cd0d13#32, 0x0ea48863#32]
shrincs_block kidNonrootRun := symRun {noAlias := true} kidNonrootCode 0x41f8#64 3
theorem kidNonroot_at : CodeAt signImage 0x41f8#64 kidNonrootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
/-- Registers and stack established for both recursive child calls. -/
structure JoinWait (o s : MachineState) (sp ix m : ℕ) : Prop where
  spAt : s.getReg .x2 = batchBase sp
  fp : s.getReg .x8 = cell (batchBase sp) 28
  tree : s.getReg .x9 = word ix
  row : s.getReg .x20 = rowAddr ix 0
  midpoint : s.getReg .x21 = word m
  table : s.getReg .x23 = 2531704
  lhs : s.getReg .x18 = word (2*ix)
  rhs : s.getReg .x19 = word (2*ix+1)
  saved : Saved o s (batchBase sp)
  outer : ∀ q : Word, sp+416 ≤ q.toNat → s.getMem q = o.getMem q

/-- The caller uses the callee-saved registers and the untouched stack
above the child call's incoming stack pointer. -/
structure ChildReturn (s u : MachineState) (caller : ℕ) : Prop extends Returned s u where
  stack : ∀ q : Word, caller+192 ≤ q.toNat → u.getMem q = s.getMem q

/-- Non-root boundary at the beginning of the lazy ledger rebuild. -/
structure AtHistory (o s : MachineState) (sp ix m : ℕ) : Prop where
  pc : s.pc = 0x4204
  spAt : s.getReg .x2 = batchBase sp
  fp : s.getReg .x8 = cell (batchBase sp) 28
  tree : s.getReg .x9 = word ix
  row : s.getReg .x20 = rowAddr ix 0
  midpoint : s.getReg .x21 = word m
  lhs : s.getReg .x18 = word (2*ix)
  right : s.getReg .x23 = rowAddr (2*ix+1) 0
  keys : s.getReg .x26 = 1891692
  left : s.getMem (cell (batchBase sp) 2) = rowAddr (2*ix) 0
  saved : Saved o s (batchBase sp)
  outer : ∀ q : Word, sp+416 ≤ q.toNat → s.getMem q = o.getMem q

theorem JoinWait.returned (h : JoinWait o s sp ix m) (space : BatchRoom sp)
    (r : ChildReturn s u sp) : JoinWait o u sp ix m := by
  refine ⟨r.sp.trans h.spAt,(r.saved _ (by decide)).trans h.fp,
    (r.saved _ (by decide)).trans h.tree,(r.saved _ (by decide)).trans h.row,
    (r.saved _ (by decide)).trans h.midpoint,(r.saved _ (by decide)).trans h.table,
    (r.saved _ (by decide)).trans h.lhs,(r.saved _ (by decide)).trans h.rhs,
    h.saved.move (batch_room space) ?_,fun q hq => (r.stack q (by omega)).trans (h.outer q hq)⟩
  intro q hq
  rw [batch_nat space] at hq
  exact r.stack q (by omega)

theorem JoinWait.right (h : JoinWait o s sp ix m) (space : BatchRoom sp) (pc : s.pc = 0x3fe8) :
    ∃ u, Steps signImage s 3 3 u ∧ Call u (2*ix+1) 0x3ff4 ∧ JoinWait o u sp ix m ∧
      u.mem = s.mem := by
  obtain ⟨u,su,call,r,mem⟩ := right_steps pc h.rhs
  exact ⟨u,su,call,⟨(r _ (by decide)).trans h.spAt,(r _ (by decide)).trans h.fp,
    (r _ (by decide)).trans h.tree,(r _ (by decide)).trans h.row,
    (r _ (by decide)).trans h.midpoint,(r _ (by decide)).trans h.table,
    (r _ (by decide)).trans h.lhs,(r _ (by decide)).trans h.rhs,
    h.saved.move (batch_room space) (fun q _ => congrFun mem q),
    fun q hq => (congrFun mem q).trans (h.outer q hq)⟩,mem⟩

theorem batch_address (sp : ℕ) : batchBase sp = addr (sp+192) := bv_ofNat_add _ _

theorem batch_area (space : BatchRoom sp) : Unwind.Room (sp+192) := by
  have lo := space.insert.below.extra
  have mod := space.insert.below.aligned
  have hi := space.high
  exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩

theorem join_left (call : Call s a.t link) (space : BatchRoom sp)
    (stk : s.getReg .x2 = cell (batchBase sp) 28)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (row : Static s pos l (.join b cap lt rt) a) :
    ∃ u, Steps signImage s 31 31 u ∧ Call u (2*a.t) 0x3fe8 ∧
      JoinWait s u sp a.t (Search.Init.base (.join b cap lt rt) a/2) ∧
      Stable s u (sp+312) (sp+416) := by
  have low := space.insert.below.extra
  have bound := (site.room ne).last
  obtain ⟨v,sv,pc,rsp,fp,id,tree,table,middle,save,mem,_⟩ := enter_steps
    call.pc call.tree site.high stk (batch_room space) (by rw [batch_nat space];omega)
  have flag : s.getMem (rowAddr a.t 4) = 0#64 := by rw [row_at];exact row.flag
  rw [if_pos flag] at pc
  have midAt : v.getReg .x21 = word (Search.Init.base (.join b cap lt rt) a/2) := by
    have base : s.getMem (rowAddr a.t 5) = word (Search.Init.base (.join b cap lt rt) a) := by
      rw [row_at];exact row.base
    rw [middle,mid,base,BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  obtain ⟨u,vu,step,lhs,rhs,eq,r⟩ := left_steps pc id
  rw [batch_nat space] at mem
  have keep : Stable s u (sp+312) (sp+416) := fun q hq => (congrFun eq q).trans (mem q hq)
  exact ⟨u,sv.trans vu,step,⟨(r _ (by decide)).trans rsp,(r _ (by decide)).trans fp,
    (r _ (by decide)).trans id,(r _ (by decide)).trans tree,(r _ (by decide)).trans midAt,
    (r _ (by decide)).trans table,lhs,rhs,save.move (batch_room space) (fun q _ => congrFun eq q),
    fun q hq => keep q (.inr hq)⟩,keep⟩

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

theorem join_row_left (hi : 2*ix < 1024) :
    2531704#64 + ((word ix <<< 8)-(word ix <<< 5)) = rowAddr (2*ix) 0 := by
  rw [← address_math hi]
  congr 1
  simp only [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
  omega

theorem join_not_root (hi : ix < 1024) (ne : ix ≠ 1) : word ix ≠ 1#64 := by
  rw [ne_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

theorem JoinWait.dispatch (h : JoinWait o s sp ix m) (space : BatchRoom sp)
    (pc : s.pc = 0x3ff4) (high : 2*ix+1 < 1024) (ne : ix ≠ 1) :
    ∃ f, Steps signImage s 14 14 f ∧ AtHistory o f sp ix m ∧
      Stable s f (sp+208) (sp+216) := by
  have stack := batch_room space
  have ho : bJoinRowRun.res.obligs s := by
    simp only [Result.obligs,bJoinRowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp,slot2]
    exact cell_valid stack (by decide)
  let v := bJoinRowRun.res.toState s
  have sv := symRun_sound bJoinRowRun bJoinRow_at s pc ho
  have diff := join_not_root (by omega : ix < 1024) ne
  have pv : v.pc = 0x41f8 := by
    change (if s.getReg .x9 != 1#64 then 0x41f8#64 else 0x4020#64) = _
    simp only [bne_iff_ne,h.tree,if_pos diff];rfl
  have eq (q : Word) : v.getMem q =
      if q = cell (batchBase sp) 2 then rowAddr (2*ix) 0 else s.getMem q := by
    rw [show v = bJoinRowRun.res.toState s from rfl,Result.toState_getMem]
    simp only [bJoinRowRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,h.table,h.tree,slot2]
    have ptr := join_row_left (by omega : 2*ix < 1024)
    split <;> first | exact ptr | rfl
  have right : v.getReg .x23 = rowAddr (2*ix+1) 0 := by
    change s.getReg .x23 + ((s.getReg .x19 <<< 7) - (s.getReg .x19 <<< 4)) = _
    rw [h.table,h.rhs];exact address_math high
  have keep : Stable s v (sp+208) (sp+216) := by
    intro q away
    rw [eq,if_neg]
    intro e
    rw [e,cell_nat stack (by decide),batch_nat space] at away
    omega
  let f := kidNonrootRun.res.toState v
  have vf := symRun_sound kidNonrootRun kidNonroot_at v pv (by trivial)
  have endpc : f.pc = 0x4204 := by
    change (if s.getReg .x9 == 1#64 then 0x42f0#64 else 0x4204#64) = _
    simp only [beq_iff_eq,h.tree,if_neg diff];rfl
  have save : Saved o v (batchBase sp) := by
    apply h.saved.move stack
    intro q hq
    rw [batch_nat space] at hq
    exact keep q (.inr (by omega))
  have above (q : Word) (hq : sp+416 ≤ q.toNat) :
      f.getMem q = o.getMem q := (keep q (.inr (by omega))).trans (h.outer q hq)
  exact ⟨f,sv.trans vf,⟨endpc,h.spAt,h.fp,h.tree,h.row,h.midpoint,h.lhs,right,rfl,
    (eq _).trans (if_pos rfl),save,above⟩,keep⟩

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
/-- The child allocates its own 224-byte batch activation before using
the same 192-byte insertion frame convention. -/
theorem BatchRoom.child (space : BatchRoom sp) (deep : 12859520+304+224 ≤ sp) :
    BatchRoom (sp-224) := by
  have hi := space.high
  have aligned := space.insert.below.aligned
  have stack : room (addr (sp-224)) 24 := by
    unfold room MEMORY_BYTES
    rw [addr,BitVec.toNat_ofNat]
    constructor <;> omega
  exact ⟨⟨⟨⟨by omega,by omega,by omega⟩,by omega⟩,stack⟩,by omega⟩

theorem BatchRoom.childStack (space : BatchRoom sp) :
    batchBase sp = cell (batchBase (sp-224)) 28 := by
  have lo := space.insert.below.extra
  rw [batch_address,batch_address,cell,addr,addr,bv_ofNat_add]
  congr 1
  omega

theorem TipPost.childReturn (h : TipPost s (sp-224) pos l xs a cap f z)
    (space : BatchRoom sp) : ChildReturn s f sp := by
  obtain ⟨u,v,early,loop,rest⟩ := h.effects
  have lo := space.insert.below.extra
  refine ⟨h.returned,?_⟩
  intro q hq
  exact (rest.below h.rows.high q (.inr (by omega)) (.inr (by omega))).trans
    ((loop.stack q (by omega)).trans (early q (.inr (by omega))))

/-- Once a join body returns to the common epilogue, all of the caller's
saved registers are restored, including the link and stack pointer. -/
theorem AtHistory.pop (h : AtHistory o s sp ix m) (space : BatchRoom sp)
    (pc : u.pc = 0x477c) (rsp : u.getReg .x2 = s.getReg .x2)
    (hold : ∀ q : Word, sp+312 ≤ q.toNat → u.getMem q = s.getMem q)
    (stk : o.getReg .x2 = cell (batchBase sp) 28) (ret : Link (o.getReg .x1)) :
    ∃ f, Steps signImage u 15 15 f ∧ Returned o f ∧ f.getReg .x10 = u.getReg .x10 ∧
      f.mem = u.mem ∧ ∀ q : Word, sp+416 ≤ q.toNat → f.getMem q = o.getMem q := by
  have saved := h.saved.move (v:=u) (batch_room space)
    (fun q hq => hold q (by rw [batch_nat space] at hq;omega))
  obtain ⟨st,back,reg,mem⟩ := pop_steps pc (rsp.trans h.spAt) (batch_room space) saved ret stk
  exact ⟨_,st,back,reg,mem,fun q hq =>
    (congrFun mem q).trans ((hold q (by omega)).trans (h.outer q hq))⟩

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
/-- Recursive calls on a non-root join. The left result is carried through
the right call. The continuation sees both at the same machine state. -/
structure JoinChildren (o : MachineState) (sp : ℕ) (c : S2769.Ctx)
    (a : Search.Init.Args) (b cap : ℕ) (lt rt : Tr) (left right : St) (dl dr : ℕ) where
  carry : MachineState → Lists → Prop
  ready : MachineState → Lists → Lists → Prop
  leftRun : ∀ u, Call u (2*a.t) 0x3fe8 →
    JoinWait o u sp a.t (Search.Init.base (.join b cap lt rt) a/2) →
    Stable o u (sp+312) (sp+416) →
    Within signImage u (batchM c lt (a.k-1) (2*a.i) left) dl
      (fun v L => ChildReturn u v sp ∧ carry v L)
  rightRun : ∀ v L u, carry v L → Call u (2*a.t+1) 0x3ff4 →
    JoinWait o u sp a.t (Search.Init.base (.join b cap lt rt) a/2) → u.mem = v.mem →
    Within signImage u (batchM c rt (a.k-1) (2*a.i+1) right) dr
      (fun w R => ChildReturn u w sp ∧ ready w L R)

def afterChildren (c : S2769.Ctx) (k i b cap : ℕ) (es : Entries) (L R : Lists) :
    OracleComp HashSpec Lists := do
  let F := S2769.dl b cap L.1 R.1
  let C := (pairs b L.2 R.2).take cap
  let entries ← S2769.addM c k i (F ++ C.map fun p => (p.1.val,p.2.val)) es
  let g := fun p : Node × Node => (entries.lookup p).getD 0
  pure (F.map g,S2769.lone (entries.map Prod.snd)
    (C.map fun p => .up (g (p.1.val,p.2.val)) p.1 p.2))

variable {es : Entries} {ws zs : List VT} {ps : List (VT × VT)}
theorem batch_join_children {post : MachineState → Lists → Prop}
    (call : Call s a.t link) (space : BatchRoom sp)
    (stk : s.getReg .x2 = cell (batchBase sp) 28)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (row : Static s pos l (.join b cap lt rt) a) (high : 2*a.t+1 < 1024)
    (children : JoinChildren s sp c a b cap lt rt left right dl dr)
    (combine : ∀ w L R u, children.ready w L R →
      AtHistory s u sp a.t (Search.Init.base (.join b cap lt rt) a/2) →
      Stable w u (sp+208) (sp+216) →
      Within signImage u (afterChildren c a.k a.i b cap es L R) cost post) :
    Within signImage s (batchM c (.join b cap lt rt) a.k a.i (.join es left right ws zs ps))
      (31+dl+(3+dr+(14+cost))) post := by
  obtain ⟨u,su,callL,atL,push⟩ := join_left call space stk site ne row
  have lrun := Within.prefix_steps su (children.leftRun u callL atL push) le_rfl le_rfl
  rw [batchM]
  refine lrun.bind ?_
  rintro v L ⟨back,carry⟩
  obtain ⟨x,vx,callR,atR,mem⟩ := (atL.returned space back).right space (back.pc.trans callL.link)
  have rrun := Within.prefix_steps vx (children.rightRun v L x carry callR atR mem) le_rfl le_rfl
  refine rrun.bind ?_
  rintro w R ⟨ret,ready⟩
  obtain ⟨y,wy,here,publish⟩ := (atR.returned space ret).dispatch space (ret.pc.trans callR.link) high ne
  exact Within.prefix_steps wy (combine w L R y ready here publish) le_rfl le_rfl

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

structure JoinPrepared (d : DiscPlan) (o s : MachineState) (es : Entries)
    (lc rc : ℕ) (xs ys : List VT) : Prop where
  kids : DiscChildren d s lc rc xs ys
  lrow : BucketRow s (2*d.ix) d.left.start (2^d.b)
  rrow : BucketRow s (2*d.ix+1) d.right.start (2^d.b)
  static : Static s d.pos d.l d.tree d.a
  zero : s.getMem (rowAddr d.ix 10) = word 0
  lazy : LazyLedger o s d.ix d.base es
  lhs : ChildPrefix o s (2*d.ix) d.left.ledger
  rhs : ChildPrefix o s (2*d.ix+1) d.right.ledger
  book : Book s (2*d.ix+1) d.right.lo d.right.ledger
  unique : (es.map Prod.fst).Nodup
  initial : es.map Prod.fst <+: d.full
  distinctL : DistinctVals xs
  distinctR : DistinctVals ys

theorem AtHistory.rebuild (atH : AtHistory o s dp.sp dp.ix dp.m)
    (ok : dp.Safe) (space : BatchRoom dp.sp)
    (prior : Data o dp.pos dp.l dp.tree dp.a (.join es st₁ st₂ ws zs ps'))
    (state : JoinPrepared dp o s es lc rc xs ys) :
    ∃ f d, Steps signImage s d d f ∧ d ≤ 10+1146*es.length ∧
      HistoryOutput s f (dp.sp+192) dp.left.ledger dp.right.ledger es ∧
      ResetInput dp f es ∧ DiscChildren dp f lc rc xs ys := by
  have fp := atH.fp
  have rsp := atH.spAt
  have stack := batch_room space
  rw [batch_address] at fp rsp stack
  have area := batch_area space
  obtain ⟨f,d,sf,hd,done,stat,ledger⟩ :=
    rebuildLedger atH.pc fp rsp stack area atH.row ok.site ok.ne state.static prior
      state.lazy state.lhs state.rhs state.book
  have rows := state.kids.rebuild ok done.data
  have saved := (done.saved stack area).trans atH.lhs
  rw [← batch_address] at saved
  have ptr := (done.above stack area (cell dp.caller 2)
    (by rw [cell_nat ok.stack (by decide),ok.caller])).trans atH.left
  have frame : DiscFrame f dp.sp dp.ix dp.m :=
    ⟨(done.regs _ (by decide)).trans atH.spAt,(done.regs _ (by decide)).trans atH.fp,
     (done.regs _ (by decide)).trans atH.tree,(done.regs _ (by decide)).trans atH.row,
     (done.regs _ (by decide)).trans atH.midpoint⟩
  exact ⟨f,d,sf,hd,done,⟨done.pc,frame,(done.regs _ (by decide)).trans atH.right,
    (done.regs _ (by decide)).trans atH.keys,
    ⟨rows.left.discData (done.data.bucketRow state.lrow) rfl rows.lbase,
     rows.right.discData (done.data.bucketRow state.rrow) rfl rows.rbase,saved,ptr⟩,
    stat,ledger,(done.data.row ok.high (by decide)).trans state.zero,
    state.unique,state.initial⟩,rows⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap left right rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

structure JoinEffects (d : DiscPlan) (xs ys : List VT) (s : MachineState) (es : Entries)
    (u : MachineState) (final : Entries) : Prop where
  steps : ∃ f v w, HistoryOutput s f (d.sp+192) d.left.ledger d.right.ledger es ∧
    ResetRange f v d.left.start (2^d.b) ∧ ResetRange v w d.right.start (2^d.b) ∧
    JoinTrace d xs ys w es u final

theorem JoinEffects.stack (h : JoinEffects dp xs ys s es u final) (ok : dp.Safe)
    (safe : (dp.clean xs ys).Safe) (space : BatchRoom dp.sp)
    (p : Word) (hi : dp.sp+312 ≤ p.toNat) : u.getMem p = s.getMem p := by
  obtain ⟨f,v,w,hist,r₁,r₂,tr⟩ := h.steps
  obtain ⟨y,prior,z,dis,fr,_,done⟩ := tr.steps
  obtain ⟨o,cl,_,arr⟩ := done.effects
  have stk := batch_room space
  rw [batch_address] at stk
  have := ok.space.below.extra
  have sm : dp.sp+192 ≤ p.toNat := by omega
  rw [arr.below ok.high p (.inr (by omega)) (.inr (by omega)),cl.stack safe p sm,
    fr.discStack ok.space p sm,dis.trace.stack ok.space p sm,r₂.stable p (.inr (by omega)),
    r₁.stable p (.inr (by omega)),hist.above stk (batch_area space) p (by omega)]

def DiscPlan.work (d : DiscPlan) (xs ys : List VT) (es : Entries) :=
  (10+1146*es.length) + (d.clearCost + d.scanCost xs ys)

theorem AtHistory.loops (atH : AtHistory o s dp.sp dp.ix dp.m)
    (ok : dp.Safe) (space : BatchRoom dp.sp) (mid : dp.m = dp.base/2)
    (prior : Data o dp.pos dp.l dp.tree dp.a (.join es st₁ st₂ ws zs ps'))
    (state : JoinPrepared dp o s es lc rc xs ys) (input : List Node) :
    Within signImage s (dp.add input (dp.full ++ (dp.clean xs ys).full.map pairInputKey) es)
      (dp.work xs ys es) (JoinEffects dp xs ys s es) := by
  obtain ⟨f,d,sf,hd,hist,reset,kids⟩ := atH.rebuild ok space prior state
  obtain ⟨v,w,fw,l,r,first⟩ := reset.clear ok
  have rows := (kids.push ok (l.frame (base:=0) (endId:=0))).push ok (r.frame (base:=0) (endId:=0))
  have run := runBothLists ok mid first rows state.distinctL state.distinctR input
  exact Within.prefix_steps sf (Within.prefix_steps fw
    (run.weaken le_rfl fun _ _ tr => ⟨f,v,w,hist,l,r,tr⟩) le_rfl le_rfl) hd hd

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
open KeyRoot.Search.Init (left right)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

def SeparateRow (a b : ℕ) := ∀ j, Below b j → ¬ Below a j

def ConstantField (i : ℕ) := i < 6 ∨ 12 ≤ i

/-- The caller keeps the rows of the other subtree and all prior list slots. -/
structure BatchFrame (s u : MachineState) (ix lo hi : ℕ) : Prop where
  globals : ∀ p : Word, p.toNat < 1891688 → u.getMem p = s.getMem p
  pins : ∀ p : Word, SignerFill.Model.SearchPin p → u.getMem p = s.getMem p
  row : ∀ {t j}, t < 1024 → j < 14 → (¬ Below ix t ∨ ConstantField j) →
    u.getMem (rowAddr t j) = s.getMem (rowAddr t j)
  value : ∀ {i x}, i < 160000 → (i < lo ∨ hi ≤ i) →
    SignerInsert.Value s i x → SignerInsert.Value u i x
  links : ∀ {i}, i < 160000 → (i < lo ∨ hi ≤ i) →
    u.getMem (addr (childrenAt i)) = s.getMem (addr (childrenAt i))
  mark : ∀ {i}, i < 160000 → (i < lo ∨ hi ≤ i) → MarkedAt s u i
  rep : ∀ {t b n tr}, ¬ Below ix t → (b+n ≤ lo ∨ hi ≤ b) →
    Rep s (.seen t b) n tr → Rep u (.seen t b) n tr
  record : ∀ {t i x}, SeparateRow ix t → Record s t i x → Record u t i x
  arrays : ∀ (p : Pass) {i}, i < 86000 → i < lo/2 →
    u.getWord32 (ptr32 p.array i) = s.getWord32 (ptr32 p.array i)

abbrev BatchScope (s u : MachineState) (tree : Tr) (a : KeyRoot.Search.Init.Args) :=
  BatchFrame s u a.t a.tid (a.tid+values tree)

theorem BatchFrame.trans (h : BatchFrame s u ix lo stop) (g : BatchFrame u v ix lo stop) :
    BatchFrame s v ix lo stop :=
  ⟨fun p hp => (g.globals p hp).trans (h.globals p hp),
    fun p hp => (g.pins p hp).trans (h.pins p hp),
    fun a b c => (g.row a b c).trans (h.row a b c),
    fun a b v => g.value a b (h.value a b v),
    fun a b => (g.links a b).trans (h.links a b),
    fun a b => (h.mark a b).trans (g.mark a b),
    fun a b r => g.rep a b (h.rep a b r),
    fun a r => g.record a (h.record a r),
    fun p _ hi lt => (g.arrays p hi lt).trans (h.arrays p hi lt)⟩

theorem BatchFrame.expand (h : BatchFrame s u ix lo stop)
    (incl : ∀ j, Below ix j → Below t j) (lower : base ≤ lo) (upper : stop ≤ endId) :
    BatchFrame s u t base endId :=
  ⟨h.globals,h.pins,fun a b c => h.row a b (c.imp_left (fun n r => n (incl _ r))),
    fun a b => h.value a (by omega),fun a b => h.links a (by omega),
    fun a b => h.mark a (by omega),fun n b => h.rep (fun r => n (incl _ r)) (by omega),
    fun n => h.record (fun j r e => n j r (incl _ e)),
    fun p _ hi lt => h.arrays p hi (by omega)⟩

theorem BatchFrame.leftScope (h : BatchScope s u lt (KeyRoot.Search.Init.left arg b)) :
    BatchScope s u (.join b cap lt rt) arg :=
  h.expand (fun _ r => Below.parent r (.inl rfl)) le_rfl
    (by simp only [KeyRoot.Search.Init.left,values];omega)

theorem BatchFrame.rightScope (h : BatchScope s u rt (KeyRoot.Search.Init.right arg b lt)) :
    BatchScope s u (.join b cap lt rt) arg :=
  h.expand (fun _ r => Below.parent r (.inr rfl))
    (by simp only [KeyRoot.Search.Init.right];omega) (by simp only [KeyRoot.Search.Init.right,values];omega)

theorem BatchFrame.field (h : BatchFrame s u ix lo stop) (ht : t < 1024) (hj : j < 14)
    (off : ¬ Below ix t ∨ ConstantField j) :
    u.getMem (SignerFill.field t j) = s.getMem (SignerFill.field t j) := by
  have e := h.row ht hj off
  rw [row_at] at e
  exact e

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

theorem PairMemory.frame (h : PairMemory s u) : BatchFrame s u ix lo stop := by
  refine ⟨fun _ low => h.before _ (by omega),fun p pin => h.off p
    (by unfold OffPairs SignerFill.Model.SearchPin at *;omega)
    (by unfold SignerFill.Model.SearchPin at pin;omega),fun a b _ => h.row a b,fun a _ => h.value a,
    ?_, fun a _ => h.mark a,fun _ _ => h.other,fun _ => h.archive _ _ _,fun p _ hi _ => h.discArray p hi⟩
  intro i hi _
  obtain ⟨_,_,kids,low,top,eq⟩ := Unwind.valueValid hi
  exact h.off _ (by rw [OffPairs,kids.nat];omega) (by rw [kids.nat];omega)

theorem PairMemory.low (h : ∀ p : Word, p.toNat < 12859520 → u.getMem p = s.getMem p) :
    PairMemory s u :=
  ⟨fun p _ hi => h p hi,fun rep => rep.stable (fun _ _ x => h _ (by omega))⟩

theorem BatchFrame.low (h : ∀ p : Word, p.toNat < 12859520 → u.getMem p = s.getMem p) :
    BatchFrame s u ix lo stop := (PairMemory.low h).frame

theorem BucketFrame.batch (h : BucketFrame s u start n base endId) : BatchFrame s u ix lo stop := by
  refine ⟨fun _ low => h.mem _ (.inl low),
    fun p pin => h.mem _ (by unfold SignerFill.Model.SearchPin at pin;omega),
    fun a b _ => h.discRow a b,fun a _ => h.discValues a,
    ?_,fun a _ => h.discMark a,fun _ _ r => r.stable (fun _ low high => h.mem _ (by omega)),
    fun _ => h.archive _ _ _,fun p _ hi _ => h.discArray p hi⟩
  intro i hi _
  obtain ⟨_,_,kids,low,top,eq⟩ := Unwind.valueValid hi
  exact h.mem _ (by rw [kids.nat];omega)

theorem ArrayFrame.batch (h : ArrayFrame s u ix (lo/2)) (ht : ix < 1024) :
    BatchFrame s u ix lo stop := by
  refine ⟨fun _ low => h.below ht _ (.inl (by omega)) (.inl (by omega)),?_,?_,
    fun a _ => h.value ht a,?_,fun a _ => .isolated a
      (fun _ l r => h.below ht _ (.inr (by omega)) (.inl (by omega))),
    fun _ _ r => r.stable (fun _ l r => h.below ht _ (.inr (by omega)) (.inl (by omega))),
    fun _ => h.archive ht _ _ _,?_⟩
  · intro p pin
    unfold SignerFill.Model.SearchPin at pin
    apply h.outside p (by omega)
    all_goals rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide)];omega
  · intro t j hi hj off
    have a : t ≠ ix ∨ j ≠ 10 := off.imp (fun e eq => e (eq.symm ▸ Below.self _))
      (by unfold ConstantField;omega)
    have b : t ≠ ix ∨ j ≠ 11 := off.imp (fun e eq => e (eq.symm ▸ Below.self _))
      (by unfold ConstantField;omega)
    rw [row_at];exact h.field ht hi hj a b
  · intro i hi _
    obtain ⟨_,_,kids,low,top,eq⟩ := Unwind.valueValid hi
    exact h.below ht _ (.inr (by rw [kids.nat];omega)) (.inl (by rw [kids.nat];omega))
  · intro p i _ bound
    cases p with
    | first _ => exact h.first i bound
    | clean => exact h.clean i bound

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

theorem Journal.linkKeep (h : Journal pass sp ix base m g cap L R s j es visits f final)
    (hi : i < 160000) (off : i < base ∨ base+final.length ≤ i) :
    f.getMem (addr (childrenAt i)) = s.getMem (addr (childrenAt i)) := by
  induction h with
  | nil => rfl
  | step valid out rest ih =>
    have p := out.passage valid
    have := p.slot
    have := rest.prior.length_le
    exact (ih off).trans (p.children hi (by omega))

theorem Journal.markKeep (h : Journal pass sp ix base m g cap L R s j es visits f final)
    (hi : i < 160000) (off : i < base ∨ base+final.length ≤ i) : MarkedAt s f i := by
  induction h with
  | nil => exact .isolated hi (fun _ _ _ => rfl)
  | step valid out rest ih =>
    have := rest.prior.length_le
    exact ((out.passage valid).mark hi (by omega)).trans (ih off)

theorem Journal.repKeep {tr : AVL.Tree}
    (h : Journal pass sp ix base m g cap L R s j es visits f final)
    (diff : t ≠ ix) (sep : lo+n ≤ base ∨ base+final.length ≤ lo)
    (r : Rep s (.seen t lo) n tr) : Rep f (.seen t lo) n tr := by
  induction h with
  | nil => exact r
  | step valid out rest ih =>
    have := rest.prior.length_le
    exact ih sep ((out.passage valid).rep ⟨diff,by omega⟩ r)

theorem Journal.recordKeep (h : Journal pass sp arg.t (KeyRoot.Search.Init.base tree arg) m g cap L R
    s j es visits f final) (site : SignerFill.Model.Site l tree arg) (ne : arg.t ≠ 1)
    (level : s.getMem 1891664 = addr l) (fit : final.length ≤ 2*tree.cap)
    (sep : SeparateRow arg.t t) (old : Record s t id cur) : Record f t id cur := by
  induction old with
  | @low t _ _ _ r off =>
    have diff : arg.t ≠ t := fun e => sep t (Below.self _) (e ▸ Below.self _)
    obtain ⟨row,_,b⟩ := h.foreign site ne level fit diff r
    exact .low row (by rw [b];exact off)
  | @up t _ _ _ _ _ _ r links _ _ il ir =>
    have diff : arg.t ≠ t := fun e => sep t (Below.self _) (e ▸ Below.self _)
    obtain ⟨row,c,_⟩ := h.foreign site ne level fit diff r
    exact .up row (c.trans links) (il fun _ a => sep _ (a.parent (.inl rfl)))
      (ir fun _ a => sep _ (a.parent (.inr rfl)))

theorem Journal.batch (h : Journal pass sp arg.t (KeyRoot.Search.Init.base tree arg) m g cap L R
    s j es visits f final) (site : SignerFill.Model.Site l tree arg) (ne : arg.t ≠ 1)
    (level : s.getMem 1891664 = addr l) (fit : final.length ≤ 2*tree.cap)
    (mid : m = KeyRoot.Search.Init.base tree arg/2) :
    BatchFrame s f arg.t (KeyRoot.Search.Init.base tree arg)
      (KeyRoot.Search.Init.base tree arg+2*tree.cap) := by
  refine ⟨?_,?_,?_,fun hi off v => (h.protect hi (by omega) v).1,
    fun hi off => h.linkKeep hi (by omega),fun hi off => h.markKeep hi (by omega),
    fun diff sep => h.repKeep (fun e => diff (e.symm ▸ Below.self _)) (by omega),
    fun sep => h.recordKeep site ne level fit sep,fun p _ hi bound =>
      h.preserved (other:=p) hi (.inr (.inl (by omega)))⟩
  · intro q low
    clear mid fit level
    induction h with
    | nil => rfl
    | step valid out _ ih => exact ih.trans ((out.passage valid).globals q low)
  · intro q pin
    clear mid fit level
    induction h with
    | nil => rfl
    | step valid out _ ih =>
      have run := out.passage valid
      obtain ⟨u,w,mu,frame,_,write⟩ := run.between
      have fields := pass.field
      have high := write.hi
      have hg := run.slot.2.trans_le run.bound
      have away := pin.away frame.hi hg
      unfold SignerFill.Model.SearchPin at pin
      refine ih.trans ((write.off q ?_ (by omega)).trans
        ((frame.sparse q away (by unfold OffPairs;omega)).trans (congrFun mu _)))
      rw [ne_eq,BitVec.toNat_eq,row_nat write.hi (by omega)];omega
  · intro t k hi hk off
    apply h.row hi hk
    rcases off with diff|fixed
    · exact .inl (fun e => diff (e.symm ▸ Below.self _))
    · right;unfold ConstantField at fixed;cases pass <;> simp only [Pass.counter] <;> omega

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

theorem DiscTrace.batch (h : DiscTrace dp s es f final ps) (ok : dp.Safe) (mid : dp.m = dp.base/2)
    (level : s.getMem 1891664 = addr dp.l) (fit : final.length ≤ 2*dp.cap) :
    BatchFrame s f dp.ix dp.base (dp.base+2*dp.cap) := by
  induction h with
  | nil => exact .low (fun _ _ => rfl)
  | same _ eq ih => exact (ih fit).trans (.low (fun _ _ => mem_same eq _))
  | tick prev fr j ih =>
    have frame := (ih (j.prior.length_le.trans fit)).trans fr.batch
    have lvl := (frame.globals _ (by decide : (1891664 : Word).toNat < 1891688)).trans level
    exact frame.trans (j.batch ok.site ok.ne lvl fit mid)

theorem CleanTrace.level (h : CleanTrace q s u) : u.getMem 1891664 = s.getMem 1891664 := by
  induction h with
  | mem e => exact mem_same e _
  | chain j _ => exact j.level
  | trans _ _ a b => exact b.trans a

theorem CleanTrace.batch (h : CleanTrace q s u) (ok : q.Safe)
    (level : s.getMem 1891664 = addr q.l) :
    BatchFrame s u q.ix q.base (q.base+2*q.cap) := by
  induction h with
  | mem e => exact .low (fun _ _ => mem_same e _)
  | chain j fit => exact j.batch ok.site ok.ne level fit rfl
  | trans a _ ih ik => exact (ih level).trans (ik (a.level.trans level))

theorem JoinEffects.batch (h : JoinEffects dp xs ys s es u final) (ok : dp.Safe)
    (safe : (dp.clean xs ys).Safe) (mid : dp.m = dp.base/2) :
    BatchFrame s u dp.ix dp.base (dp.base+2*dp.cap) := by
  obtain ⟨f,v,w,hist,r₁,r₂,tr⟩ := h.steps
  obtain ⟨y,prior,z,dis,fr,_,done⟩ := tr.steps
  obtain ⟨o,cl,_,arr⟩ := done.effects
  have disc := dis.trace.batch ok mid (dis.trace.level.symm.trans dis.row.coord.globals.1)
    (by have := dis.size;omega)
  have clean := cl.batch safe ((fr.mem _ (.inl (by decide))).trans dis.row.coord.globals.1)
  exact hist.data.frame.trans ((r₁.frame (base:=0) (endId:=0)).batch.trans
    ((r₂.frame (base:=0) (endId:=0)).batch.trans (disc.trans
      (fr.batch.trans (clean.trans (arr.batch ok.high))))))

theorem BatchFrame.toScope (h : BatchFrame s u arg.t (KeyRoot.Search.Init.base tree arg)
    (KeyRoot.Search.Init.base tree arg+2*tree.cap)) (ne : arg.t ≠ 1) :
    BatchScope s u tree arg := by
  have large : 2*tree.cap ≤ values tree := by cases tree <;> simp [values,Tr.cap]
  apply h.expand (fun _ r => r)
  all_goals rw [KeyRoot.Search.Init.base,if_neg ne,KeyRoot.Search.Init.before];omega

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

/-- Data from a finished lazy run. The physical and semantic components
are both needed, since memory contents alone do not enforce pair order. -/
structure BatchSource (s : MachineState) (pos : Pos) (l : ℕ) (tree : Tr)
    (a : Search.Init.Args) (st : St) : Prop where
  physical : Physical s pos l tree a st
  well : Well tree false st

theorem BatchSource.data (h : BatchSource s pos l tree a st) : Data s pos l tree a st :=
  h.physical.data

theorem BatchSource.copy (h : BatchSource s pos l tree a st) (site : SignerFill.Model.Site l tree a)
    (same : Same s u (SignerFill.Model.zone tree a)) : BatchSource u pos l tree a st :=
  ⟨h.physical.copy site h.well same,h.well⟩

theorem BatchSource.leftSource
    (h : BatchSource s pos l (.join b cap lt rt) a (.join es left right ws zs ps)) :
    BatchSource s pos l lt (Search.Init.left a b) left := by
  obtain ⟨phy,well⟩ := h
  rw [Physical] at phy
  rw [Well] at well
  exact ⟨phy.2.2.1,well.2.2.2.2.1⟩

theorem BatchSource.rightSource
    (h : BatchSource s pos l (.join b cap lt rt) a (.join es left right ws zs ps)) :
    BatchSource s pos l rt (Search.Init.right a b lt) right := by
  obtain ⟨phy,well⟩ := h
  rw [Physical] at phy
  rw [Well] at well
  exact ⟨phy.2.2.2,well.2.2.2.2.2⟩

theorem batch_source_from_fill {root : ℕ} {x : AVL.Tree} {z : Bool × Half}
    (h : FilledAt s pos l b root lt rt a es x f z) (miss : z.2.q = []) :
    BatchSource f pos l lt (Search.Init.left a b) z.2.l ∧
    BatchSource f pos l rt (Search.Init.right a b lt) z.2.r := by
  have no : z.1 = false := Bool.eq_false_iff.mpr (fun e => h.status.mp e miss)
  have phy := h.state (.inr (.inl no))
  rw [SignerFill.Model.poppedHalf,if_neg (by rw [no];decide : ¬z.1 = true),
    SignerFill.Model.waiting,Physical] at phy
  exact ⟨⟨phy.2.2.1,h.cursor.stop.left⟩,⟨phy.2.2.2,h.cursor.stop.right⟩⟩

theorem top_batch_source {z : Bool × Half} (fill : TopBatch.Filled s f z) (miss : z.2.q = []) :
    BatchSource f origin 3 (subTree 0) (Search.Init.left (Alloc.start 3) 19) z.2.l ∧
    BatchSource f origin 3 (subTree 1) (Search.Init.right (Alloc.start 3) 19 (subTree 0)) z.2.r := by
  obtain ⟨_,_,effect⟩ := fill.data
  exact batch_source_from_fill effect miss

/-- Preserve any semantic invariant of the same ideal computation during
machine execution, including its actual answer choices. -/
theorem within_invariant {α : Type} {p : OracleComp HashSpec α}
    {post : MachineState → α → Prop} {inv : α → Prop}
    (run : Within signImage s p cost post) (proof : PathInv inv p) :
    Within signImage s p cost (fun u x => post u x ∧ inv x) := by
  refine SimRun.conseq (SimRun.inv run proof) le_rfl ?_
  rintro u x c ⟨⟨hp,bound⟩,hx⟩ _
  exact ⟨⟨hp,hx⟩,bound⟩

theorem within_completed {post : MachineState → Lists → Prop} {k : ℕ}
    (run : Within signImage s (batchM c tree k i st) cost post) (well : Well tree live st) :
    Within signImage s (batchM c tree k i st) cost
      (fun u out => post u out ∧ Completed tree st out) :=
  within_invariant run (Search.Replay.complete _ _ _ _ _ well)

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

/-- The first es.length positions hit existing entries. This includes
both the used-position bound and AVL.lookup equality for every such position. -/
structure BatchReplay (b cap : ℕ) (lt rt : Tr) (left right : St)
    (es : Entries) (L R : Lists) : Prop where
  lhs : Completed lt left L
  rhs : Completed rt right R
  unique : (es.map Prod.fst).Nodup
  lazy : es.map Prod.fst <+: S2769.dl b cap L.1 R.1

theorem BatchReplay.used (h : BatchReplay b cap lt rt left right es L R) :
    es.length ≤ (S2769.dl b cap L.1 R.1).length := by
  simpa only [List.length_map] using h.lazy.length_le

theorem BatchReplay.early (h : BatchReplay b cap lt rt left right es L R) (hi : i < es.length) :
    let F := S2769.dl b cap L.1 R.1
    ∃ good : i < F.length, F[i] = es[i].1 ∧ es.lookup F[i] = some es[i].2 := by
  have good := lt_of_lt_of_le hi h.used
  have atKey : (S2769.dl b cap L.1 R.1)[i] = es[i].1 := by
    obtain ⟨tail,eq⟩ := h.lazy
    simp only [← eq,List.getElem_append_left (by simpa using hi : i < (es.map Prod.fst).length),
      List.getElem_map]
  refine ⟨good,atKey,?_⟩
  rw [atKey]
  exact Search.Replay.lookup_of_unique h.unique (List.getElem_mem hi)

theorem BatchSource.replay
    (h : BatchSource s pos l (.join b cap lt rt) a (.join es left right ws zs ps))
    (lhs : Completed lt left L) (rhs : Completed rt right R) :
    BatchReplay b cap lt rt left right es L R := by
  have keys := Search.Replay.replay_order h.well lhs rhs
  exact ⟨lhs,rhs,keys.1,keys.2⟩

/-- Attach each child's semantic prefix to its actual result at no
additional cycle cost. -/
def JoinChildren.withPrefixes
    (children : JoinChildren s sp c a b cap lt rt left right dl dr)
    (h : BatchSource s pos l (.join b cap lt rt) a (.join es left right ws zs ps)) :
    JoinChildren s sp c a b cap lt rt left right dl dr where
  carry v L := children.carry v L ∧ Completed lt left L
  ready w L R := children.ready w L R ∧ BatchReplay b cap lt rt left right es L R
  leftRun u call ctrl mem := by
    have run := within_completed (children.leftRun u call ctrl mem) h.leftSource.well
    exact run.weaken le_rfl (fun _ _ post => ⟨post.1.1,post.1.2,post.2⟩)
  rightRun v L u prior call ctrl mem := by
    have run := within_completed (children.rightRun v L u prior.1 call ctrl mem) h.rightSource.well
    exact run.weaken le_rfl (fun _ _ post => ⟨post.1.1,post.1.2,h.replay prior.2 post.2⟩)

/-- Recursive composition with the lazy-prefix side conditions discharged
from the fill invariant and the ideal programs of the two child calls. -/
theorem batch_join_replay {post : MachineState → Lists → Prop}
    (call : Call s a.t link) (space : BatchRoom sp)
    (stk : s.getReg .x2 = cell (batchBase sp) 28)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (source : BatchSource s pos l (.join b cap lt rt) a (.join es left right ws zs ps))
    (high : 2*a.t+1 < 1024)
    (children : JoinChildren s sp c a b cap lt rt left right dl dr)
    (combine : ∀ w L R u, children.ready w L R →
      BatchReplay b cap lt rt left right es L R →
      AtHistory s u sp a.t (Search.Init.base (.join b cap lt rt) a/2) →
      Stable w u (sp+208) (sp+216) →
      Within signImage u (afterChildren c a.k a.i b cap es L R) cost post) :
    Within signImage s (batchM c (.join b cap lt rt) a.k a.i (.join es left right ws zs ps))
      (31+dl+(3+dr+(14+cost))) post :=
  batch_join_children call space stk site ne source.data.toStatic high (children.withPrefixes source)
    (fun w L R u done => combine w L R u done.1 done.2)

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

/-- The fallback writes the two old-child cursors in the gap before the
AVL arrays. All live subtree data survive, including the top buckets. -/
theorem after_batching_same {z : Bool × Half} (fill : TopBatch.Filled s f z)
    (area : Area) (free : ¬ area.row 0) : Same f (TopBatch.batching f) area := by
  have keep (q : Word) (away : q.toNat < 3286400 ∨ 3286416 ≤ q.toNat) :
      (TopBatch.batching f).getMem q = f.getMem q := by
    apply TopBatch.batch_mem fill.control q
    · rintro rfl;exact (by decide : ¬ ((3286400:Word).toNat < 3286400 ∨ 3286416 ≤ (3286400:Word).toNat)) away
    · rintro rfl;exact (by decide : ¬ ((3286408:Word).toNat < 3286400 ∨ 3286416 ≤ (3286408:Word).toNat)) away
  have fieldEq (i j : ℕ) (hi : i < 1024) (hj : j < 14) :
      (TopBatch.batching f).getMem (SignerFill.field i j) = f.getMem (SignerFill.field i j) := by
    have a := keep (rowAddr i j) (by rw [row_nat hi hj];omega)
    rw [row_at] at a;exact a
  have vals (i : ℕ) (x : Node) (hi : i < 160000) (old : SignerInsert.Value f i x) :
      SignerInsert.Value (TopBatch.batching f) i x :=
    old.move hi (fun _ a _ _ => keep _ (by rw [a.nat];omega))
  have archive : Archive f (TopBatch.batching f) := by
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
    rw [SignerFill.nextId,show Search.ptr32 SignerFill.nextBase j = addr (SignerFill.nextBase+4*j) from rfl,
      MachineState.getWord32,keep _ (by rw [ok.1.floor];omega)]
    rfl
  · intro _ d pairCode hd ht
    have ok := SignerFill.bucketBounds hd ht
    rw [half,MachineState.getHalfword,keep _ (by rw [ok.1.floor];omega)]
    rfl

theorem batch_top_site : SignerFill.Model.Site 3 (.join 19 1 (subTree 0) (subTree 1))
    (Alloc.start 3) := by
  refine ⟨by decide,?_⟩
  rw [Search.root_shape];exact .here _ _

theorem batched_sources {z : Bool × Half} (fill : TopBatch.Filled s f z) (miss : z.2.q = []) :
    BatchSource (TopBatch.batching f) origin 3 (subTree 0) (Search.Init.left (Alloc.start 3) 19) z.2.l ∧
    BatchSource (TopBatch.batching f) origin 3 (subTree 1)
      (Search.Init.right (Alloc.start 3) 19 (subTree 0)) z.2.r := by
  obtain ⟨lhs,rhs⟩ := top_batch_source fill miss
  exact ⟨lhs.copy batch_top_site.first (after_batching_same fill _
      (by change ¬ Below 2 0;intro h;have := h.le;omega)),
    rhs.copy batch_top_site.second (after_batching_same fill _
      (by change ¬ Below 3 0;intro h;have := h.le;omega))⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}
structure JoinedPost (d : DiscPlan) (xs ys : List VT) (o s : MachineState) (es : Entries)
    (f : MachineState) (out : Lists) : Prop where
  returned : Returned o f
  status : f.getReg .x10 = 0
  outer : ∀ p : Word, d.sp+416 ≤ p.toNat → f.getMem p = o.getMem p
  distinct : DistinctVals out.2
  ledger : ∃ u final, JoinEffects d xs ys s es u final ∧ f.mem = u.mem ∧
    es <+: final ∧ final.length ≤ 2*d.cap ∧ RowResult f d.ix d.base d.cap (final.map Prod.snd) out

theorem AtHistory.runBoth (atH : AtHistory o s dp.sp dp.ix dp.m)
    (ok : dp.Safe) (space : BatchRoom dp.sp) (mid : dp.m = dp.base/2)
    (prior : Data o dp.pos dp.l dp.tree dp.a (.join es st₁ st₂ ws zs ps'))
    (state : JoinPrepared dp o s es lc rc xs ys) (input : List Node)
    (stk : o.getReg .x2 = cell (batchBase dp.sp) 28) (ret : Link (o.getReg .x1)) :
    Within signImage s (afterChildren (context dp.pos dp.l input) dp.a.k dp.a.i dp.b dp.cap es
        (dp.left.first,xs) (dp.right.first,ys))
      (dp.work xs ys es + 15) (JoinedPost dp xs ys o s es) := by
  have both := atH.loops ok space mid prior state input
  have safe := state.kids.safe ok mid (distinct_take state.distinctL state.distinctR)
  let out := fun final => joinedLists final dp.full (dp.clean xs ys).full
  have run : Within signImage s
      (out <$> dp.add input (dp.full ++ (dp.clean xs ys).full.map pairInputKey) es)
      (dp.work xs ys es + 15) (JoinedPost dp xs ys o s es) := by
    apply Within.map (Q:=JoinedPost dp xs ys o s es)
      (P:=fun f final => JoinedPost dp xs ys o s es f (out final)) _ out (fun _ _ h => h)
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
      frame.rowResult rows⟩
  rw [map_eq_bind_pure_comp] at run
  exact run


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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

open KeyRoot.Search.Replay (seen Well Completed)
open SignerFill.Model (Physical)
variable {o' : MachineState} {link : Word}

structure RowLedger (s : MachineState) (t lo : ℕ) (vs : List Node) : Prop where
  stored : Stored s lo vs
  book : Book s t lo vs

theorem RowLedger.arrays (h : RowLedger s ix lo vs) (a : ArrayFrame s u ix m)
    (ht : ix < 1024) : RowLedger u ix lo vs := by
  obtain ⟨_,_,rep⟩ := h.book.tree
  have bound := rep.layout.2.2.2.2
  exact ⟨fun _ hi => a.value ht (by omega) (h.stored _ hi),h.book.move
    (fun _ hi => .isolated (by omega)
      (fun _ l r => a.below ht _ (.inr (by omega)) (.inl (by omega))))
    (fun _ r => r.stable (fun _ l r => a.below ht _ (.inr (by omega)) (.inl (by omega))))⟩

theorem RowLedger.move (h : RowLedger s t base vs) (frame : BatchFrame s u ix lo stop)
    (diff : ¬ Below ix t) (sep : base+vs.length ≤ lo ∨ stop ≤ base) : RowLedger u t base vs := by
  obtain ⟨_,_,rep⟩ := h.book.tree
  have bound := rep.layout.2.2.2.2
  exact ⟨fun _ hi => frame.value (by omega) (by omega) (h.stored _ hi),
    h.book.move (fun _ hi => frame.mark (by omega) (by omega))
      (fun _ r => frame.rep diff sep r)⟩

structure BatchRow (u : MachineState) (tree : Tr) (a : KeyRoot.Search.Init.Args) (st : St)
    (out : Lists) : Prop where
  distinct : DistinctVals out.2
  values : ∃ vs, seen st <+: vs ∧ vs.length ≤ 2*tree.cap ∧
    RowLedger u a.t (KeyRoot.Search.Init.base tree a) vs ∧
    RowResult u a.t (KeyRoot.Search.Init.base tree a) tree.cap vs out

structure BatchDone (s : MachineState) (sp : ℕ) (tree : Tr) (a : KeyRoot.Search.Init.Args)
    (st : St) (f : MachineState) (out : Lists) : Prop where
  returned : Returned s f
  status : f.getReg .x10 = 0
  outer : ∀ p : Word, sp+416 ≤ p.toNat → f.getMem p = s.getMem p
  frame : BatchScope s f tree a
  rows : BatchRow f tree a st out

theorem JoinedPost.done (h : JoinedPost dp xs ys o s es f out)
    (ok : dp.Safe) (safe : (dp.clean xs ys).Safe) (mid : dp.m = dp.base/2)
    (earlier : BatchScope o s dp.tree dp.a) :
    BatchDone o dp.sp dp.tree dp.a (.join es st₁ st₂ ws zs ps') f out := by
  obtain ⟨u,final,effects,mem,pre,size,rows⟩ := h.ledger
  have frame := (effects.batch ok safe mid).toScope ok.ne
  refine ⟨h.returned,h.status,h.outer,earlier.trans (frame.trans (.low (fun _ _ =>
    mem_same mem _))),h.distinct,final.map Prod.snd,pre.map _,by rw [List.length_map];exact size,
    ?_,rows⟩
  obtain ⟨_,_,_,_,_,_,tr⟩ := effects.steps
  obtain ⟨_,_,_,_,_,_,endState⟩ := tr.steps
  obtain ⟨v,_,ready,a⟩ := endState.effects
  have bank : RowLedger v dp.ix dp.base (final.map Prod.snd) := ⟨ready.data.stored,ready.data.book⟩
  exact bank.arrays (a.trans (.ofMem mem)) ok.high

theorem BatchDone.child (h : BatchDone s (sp-224) tree arg st f out)
    (space : BatchRoom sp) : ChildReturn s f sp := by
  have := space.insert.below.extra
  exact ⟨h.returned,fun p hp => h.outer p (by omega)⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

open KeyRoot.Search.Replay (seen Well Completed)
open SignerFill.Model (Physical)
variable {o' : MachineState} {link : Word}

theorem TipProgress.batch (h : TipProgress s sp pos l input arg n vs u)
    (ne : arg.t ≠ 1) : BatchScope s u (.tip n) arg := by
  have val {i : ℕ} (off : i < arg.tid ∨ arg.tid+values (.tip n) ≤ i) :
      (SignerFill.Model.zone (.tip n) arg).complement.val i := by
    simp only [SignerFill.Model.zone,Area.complement];omega
  have pos : 1 ≤ arg.t := by
    obtain ⟨tr,_,rep⟩ := (h.data.book ne).tree
    have := rep.layout.2.1
    omega
  have pins := h.writes.pins (by change ¬ Below arg.t 0;intro h;have := h.le;omega)
  refine ⟨fun p low => pins p (.inl low),pins,?_,fun a b => h.writes.values _ _ a (val b),?_,
    fun a b => h.writes.marks _ a (val b),?_,fun _ => h.writes.archive _ _ _,?_⟩
  · intro t j hi hj off
    rw [row_at]
    exact h.writes.row _ _ hi hj (off.imp_right (by
      unfold ConstantField SignerFill.Model.Plain;omega))
  · intro i hi off
    apply h.links _ hi
    simp only [tipBase,KeyRoot.Search.Init.base,if_neg ne,KeyRoot.Search.Init.before,values,Tr.cap] at *
    omega
  · intro t b k tr diff sep r
    exact h.writes.rep _ _ _ _ diff (fun _ _ _ => val (by omega)) r
  · intro p i hi _
    have := p.far
    rw [MachineState.getWord32,h.lists _ (by
      rw [alignToDword_toNat,ptr32_nat p.room hi.le];omega)
      (by rw [alignToDword_toNat,ptr32_nat p.room hi.le];omega)];rfl

theorem TipPost.done (h : TipPost s sp pos l input arg n f out)
    (space : BatchRoom sp) (ne : arg.t ≠ 1) (initial : vs <+: out.1) :
    BatchDone s sp (.tip n) arg (.tip vs) f out := by
  obtain ⟨u,v,push,run,arr⟩ := h.effects
  have high := space.insert.below.extra
  have frame : BatchScope s u (.tip n) arg := .low (fun q hq => push q (.inl (by omega)))
  have last : BatchScope v f (.tip n) arg := by
    have a := arr.batch (stop:=arg.tid+values (.tip n)) h.rows.high
    apply a.expand (fun _ x => x) _ le_rfl
    rw [tipBase,KeyRoot.Search.Init.base,if_neg ne,KeyRoot.Search.Init.before];omega
  have bank : RowLedger v arg.t (tipBase arg n) out.1 := ⟨run.data.stored ne,run.data.book ne⟩
  have eq : out.2 = (tipResult n out.1).2 := congrArg Prod.snd h.formula
  refine ⟨h.returned,h.status,?_,frame.trans ((run.batch ne).trans last),
    by rw [eq];exact distinct_tip h.length,
    out.1,initial,by rw [h.length,Tr.cap];omega,bank.arrays arr h.rows.high,h.rows⟩
  intro p hp
  exact (arr.below h.rows.high p (.inr (by omega)) (.inr (by omega))).trans
    ((run.stack p (by omega)).trans (push p (.inr hp)))

theorem runTipRow (call : Call s arg.t link) (ret : Link link) (space : BatchRoom sp)
    (stk : s.getReg .x2 = cell (batchBase sp) 28)
    (site : SignerFill.Model.Site l (.tip n) arg) (ne : arg.t ≠ 1) (range : TipRange l arg)
    (buf : Buffer s l input) (row : Data s pos l (.tip n) arg (.tip vs)) (yes : vs.length ≤ n)
    (fc : s.getMem (rowAddr arg.t 10) = 0) (cc : s.getMem (rowAddr arg.t 11) = 0) :
    Within signImage s (batchM (context pos l input) (.tip n) arg.k arg.i (.tip vs))
      (tipCost n vs.length) (BatchDone s sp (.tip n) arg (.tip vs)) := by
  have run := batch_tip call ret space stk site ne range buf row yes fc cc
  have inv := within_completed run (show Well (.tip n) false (.tip vs) from yes)
  exact inv.weaken le_rfl (fun _ _ post => post.1.done space ne post.2.pre)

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

variable {vs rs : List Node}
open SignerFill.Model (valuesCap)

/-- Recover the actual locations of both child rows from the parent's
allocation, including the direct first-list addresses. -/
def childPlan (sp : ℕ) (pos : Pos) (l : ℕ) (a : Search.Init.Args)
    (b cap : ℕ) (lt rt : Tr) (vs rs : List Node) (L R : Lists) : DiscPlan :=
  ⟨sp,pos,l,a,b,cap,lt,rt,joinBase a b cap lt rt/2,
    ⟨Search.Init.base lt (Search.Init.left a b),(Search.Init.left a b).bid,vs,L.1⟩,
    ⟨Search.Init.base rt (Search.Init.right a b lt),(Search.Init.right a b lt).bid,rs,R.1⟩⟩

theorem child_width (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1) :
    b ≤ 10 := by
  have w := SignerFill.Geometry.width site.layer site.atTree
  rw [if_neg (fun z => ne z.1)] at w
  exact w

/-- The children occupy consecutive subtrees before the parent's two
capacity-sized blocks. Their own ledgers are at the end of each subtree. -/
theorem child_order (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1) :
    Search.Init.base lt (Search.Init.left a b) + 2*lt.cap = a.tid+values lt ∧
    a.tid+values lt ≤ Search.Init.base rt (Search.Init.right a b lt) ∧
    Search.Init.base rt (Search.Init.right a b lt) + 2*rt.cap = joinBase a b cap lt rt := by
  have lne : (Search.Init.left a b).t ≠ 1 := site.childIndices.1
  have rne : (Search.Init.right a b lt).t ≠ 1 := site.childIndices.2
  have := valuesCap lt
  have := valuesCap rt
  simp only [joinBase,Search.Init.base,if_neg lne,if_neg rne,if_neg ne,Search.Init.before]
  simp only [values,show (Tr.join b cap lt rt).cap = cap from rfl,Search.Init.left,Search.Init.right]
  all_goals omega

theorem childPlan_safe (space : BatchRoom sp)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (lhs : RowResult s (2*a.t) (Search.Init.base lt (Search.Init.left a b)) lt.cap vs L)
    (rhs : RowResult s (2*a.t+1) (Search.Init.base rt (Search.Init.right a b lt)) rt.cap rs R)
    (rlen : rs.length ≤ 2*rt.cap) :
    (childPlan sp pos l a b cap lt rt vs rs L R).Safe := by
  have g := SignerFill.Geometry.children site.layer site.atTree
  have w := child_width site ne
  have split := g.apart
  rw [fan,min_eq_left w] at split
  have p : Alloc.Room a.t (joinBase a b cap lt rt) cap := site.room ne
  have lim := p.last
  have order := child_order site ne
  have ll := g.left.last
  have rl := g.right.last
  have startL := g.left.first
  have startR := g.right.first
  have lc := lhs.fs
  have rc := rhs.fs
  have le := rhs.limit
  refine ⟨space.insert,batch_room space,site,ne,w,p.limit,p.positive,?_,?_,
    ⟨?_,?_,?_,lc.trans lhs.limit⟩,⟨?_,?_,?_,rc.trans rhs.limit⟩,.inl ?_,.inl split⟩
  all_goals
    simp only [childPlan,DiscInput.mid,DiscInput.stop]
    omega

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

variable {vs rs : List Node}
open SignerFill.Model (valuesCap)

/-- The bucket metadata comes from the two constant row fields.
No facts about existing hash chains or the prior queues are needed. -/
theorem child_buckets
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (lf : Static s pos l lt (Search.Init.left a b))
    (rf : Static s pos l rt (Search.Init.right a b lt)) :
    BucketRow s (2*a.t) (Search.Init.left a b).bid (2^b) ∧
    BucketRow s (2*a.t+1) (Search.Init.right a b lt).bid (2^b) := by
  have g := SignerFill.Geometry.children site.layer site.atTree
  have w := child_width site ne
  have a := g.apart
  have u := g.upper
  have n := g.positive
  rw [← show fan b = 2^b by rw [fan,min_eq_left w]]
  exact ⟨⟨g.left.tree,n,by omega,by rw [row_at];exact lf.bid,by rw [row_at];exact lf.slots⟩,
    ⟨g.right.tree,n,by omega,by rw [row_at];exact rf.bid,by rw [row_at];exact rf.slots⟩⟩

theorem childPlan_children
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (lhs : RowResult s (2*a.t) (Search.Init.base lt (Search.Init.left a b)) lt.cap vs L)
    (rhs : RowResult s (2*a.t+1) (Search.Init.base rt (Search.Init.right a b lt)) rt.cap rs R)
    (llen : vs.length ≤ 2*lt.cap) (rlen : rs.length ≤ 2*rt.cap)
    (lx : DistinctVals L.2) (rx : DistinctVals R.2)
    (cc : s.getMem (rowAddr a.t 11) = word 0) :
    DiscChildren (childPlan sp pos l a b cap lt rt vs rs L R) s lt.cap rt.cap L.2 R.2 := by
  have ord := child_order site ne
  have lc := lhs.cs
  have rc := rhs.cs
  refine ⟨lhs,rhs,?_,?_,?_,?_,lx.unique,rx.unique,cc⟩
  all_goals
    simp only [DiscPlan.base,childPlan,DiscInput.mid]
    omega

/-- Specialization of the discovery-loop hypotheses to the physical
child outputs and the saved parent metadata at the history checkpoint. -/
theorem childPlan_prepare
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (lf : Static s pos l lt (Search.Init.left a b))
    (rf : Static s pos l rt (Search.Init.right a b lt))
    (lhs : RowResult s (2*a.t) (Search.Init.base lt (Search.Init.left a b)) lt.cap vs L)
    (rhs : RowResult s (2*a.t+1) (Search.Init.base rt (Search.Init.right a b lt)) rt.cap rs R)
    (llen : vs.length ≤ 2*lt.cap) (rlen : rs.length ≤ 2*rt.cap)
    (lx : DistinctVals L.2) (rx : DistinctVals R.2)
    (row : Static s pos l (.join b cap lt rt) a)
    (fc : s.getMem (rowAddr a.t 10) = word 0) (cc : s.getMem (rowAddr a.t 11) = word 0)
    (prior : LazyLedger o s a.t (joinBase a b cap lt rt) es)
    (leftChild : ChildPrefix o s (2*a.t) vs) (rightChild : ChildPrefix o s (2*a.t+1) rs)
    (book : Book s (2*a.t+1) (Search.Init.base rt (Search.Init.right a b lt)) rs)
    (unique : (es.map Prod.fst).Nodup) (early : es.map Prod.fst <+: S2769.dl b cap L.1 R.1) :
    JoinPrepared (childPlan sp pos l a b cap lt rt vs rs L R) o s es lt.cap rt.cap L.2 R.2 := by
  obtain ⟨x,y⟩ := child_buckets site ne lf rf
  exact ⟨childPlan_children site ne lhs rhs llen rlen lx rx cc,x,y,row,fc,prior,
    leftChild,rightChild,book,unique,early,lx,rx⟩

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

variable {vs rs : List Node}
open SignerFill.Model (valuesCap)

/-- Worst cost of rebuilding the old ledger and producing both lists,
from 0x4204 through the return. Each old key consumes a position of
the same bounded first-list traversal. -/
def joinLimit (b cap : ℕ) (lt rt : Tr) :=
  ((10+1146*cap) + ((6+4*2^b)+(8+4*2^b)) +
   ((12+89*(lt.cap+rt.cap)+2835*cap) +
    ((26+4*2^b+29*rt.cap)+(21+32*lt.cap+2847*cap)))) + 15

def batchBound : Tr → ℕ
  | .tip n => tipCost n 0
  | .join b n x y => 31+batchBound x+(3+batchBound y+(14+joinLimit b n x y))

theorem batchBound_tip (n used : ℕ) : tipCost n used ≤ batchBound (.tip n) := by
  rw [batchBound,tipCost,tipCost];omega

theorem DiscPlan.work_le {d : DiscPlan} {lc rc : ℕ}
    (prep : JoinPrepared d o s es lc rc ws zs) :
    d.work ws zs es + 15 ≤
      ((10+1146*d.cap) + ((6+4*2^d.b)+(8+4*2^d.b)) +
       ((12+89*(lc+rc)+2835*d.cap) +
        ((26+4*2^d.b+29*rc)+(21+32*lc+2847*d.cap)))) + 15 := by
  have early := prep.initial.length_le
  rw [List.length_map] at early
  have full := d.full_bound
  have left : d.nl ≤ lc := prep.kids.left.fs
  have right : d.nr ≤ rc := prep.kids.right.fs
  have leftClean : ws.length ≤ lc := prep.kids.left.cs
  have rightClean : zs.length ≤ rc := prep.kids.right.cs
  simp only [DiscPlan.work,DiscPlan.clearCost,DiscPlan.scanCost,CleanPlan.cost,DiscPlan.clean]
  omega

theorem childPlan_cost
    (prep : JoinPrepared (childPlan sp pos l a b cap lt rt vs rs L R) o s es lt.cap rt.cap L.2 R.2) :
    (childPlan sp pos l a b cap lt rt vs rs L R).work L.2 R.2 es + 15 ≤ joinLimit b cap lt rt :=
  DiscPlan.work_le prep

theorem batchBound_top :
    batchBound (subTree 0) = 193196952 ∧
    batchBound (subTree 1) = 153184802 ∧
    batchBound (subTree 0) + batchBound (subTree 1) = 346381754 := by decide +kernel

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

open KeyRoot.Search.Replay (seen Well Completed)
open SignerFill.Model (Physical)
variable {o' : MachineState} {link : Word}

open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model (seenBound)
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
variable {zL zR : Lists}

theorem BatchFrame.static {a : KeyRoot.Search.Init.Args} (same : BatchFrame s u ix lo stop) (hi : a.t < 1024)
    (row : Static s pos l tree a) : Static u pos l tree a := by
  have each (j : ℕ) (hj : j < 14) (plain : ConstantField j) :=
    same.field (j:=j) hi hj (Or.inr plain)
  have c := row.coord
  have := c.layer
  refine ⟨(each 0 (by decide) (by unfold ConstantField;decide)).trans row.cap,
    (each 1 (by decide) (by unfold ConstantField;decide)).trans row.mask,
    ⟨c.layer,c.tree,c.positive,c.size,c.width,
      ⟨(same.globals _ (by decide)).trans c.globals.1,
       (same.globals _ (by rw [addr,BitVec.toNat_ofNat];omega)).trans c.globals.2⟩,
      (each 2 (by decide) (by unfold ConstantField;decide)).trans c.height,
      (each 3 (by decide) (by unfold ConstantField;decide)).trans c.index⟩,
    (each 4 (by decide) (by unfold ConstantField;decide)).trans row.flag,
    (each 5 (by decide) (by unfold ConstantField;decide)).trans row.base,
    (each 12 (by decide) (by unfold ConstantField;decide)).trans row.bid,
    (each 13 (by decide) (by unfold ConstantField;decide)).trans row.slots⟩

theorem BatchFrame.examined (h : BatchFrame s u ix lo stop)
    (sep : SeparateRow ix t) (old : Examined s t base st) : Examined u t base st := by
  cases st with
  | tip => exact fun i hi => h.record sep (old i hi)
  | join =>
    intro j hj
    obtain ⟨x,y,r,a,b⟩ := old j hj
    exact ⟨x,y,h.record sep r,a,b⟩

theorem BatchFrame.data (h : BatchFrame s u ix lo stop) (site : SignerFill.Model.Site l tree arg)
    (ne : arg.t ≠ 1) (sep : SeparateRow ix arg.t) (bound : stop ≤ arg.tid)
    (old : Data s pos l tree arg st) : Data u pos l tree arg st := by
  have diff := sep _ (Below.self _)
  have count := h.field (j:=7) site.high (by decide) (.inl diff)
  have cap := h.field (j:=0) site.high (by decide) (.inl diff)
  have up : stop ≤ kBase tree arg := by
    rw [KeyRoot.Search.Init.base,if_neg ne,KeyRoot.Search.Init.before];omega
  have bank : RowLedger s arg.t (kBase tree arg) (seen st) := ⟨old.stored ne,old.book ne⟩
  have now := bank.move h diff (.inr up)
  refine ⟨h.static site.high old.toStatic,fun _ => ⟨by rw [count,(old.header ne).count],by rw [cap,(old.header ne).cap]⟩,
    ?_,fun _ => now.stored,fun _ => h.examined sep (old.examined ne),fun _ => now.book⟩
  intro _
  obtain ⟨old,t,c,r⟩ := old.history ne
  exact ⟨count.trans old,t,c,h.rep diff (.inr up) r⟩

theorem BatchFrame.buffer (h : BatchFrame s u ix lo stop) (hl : l < 4)
    (old : Buffer s l input) (outside : ∀ p : Word, 16773336 ≤ p.toNat → u.getMem p = s.getMem p) :
    Buffer u l input := by
  refine ⟨old.length,?_,(outside _ (by rw [(SignerInsert.depthPtr hl).2.nat];unfold SignerInsert.depthSlot;omega)).trans old.depth⟩
  intro j hj
  have lt := (SignerInsert.depthFacts hl).2.2
  have := old.length
  rw [SignerInsert.nodeAt,h.globals _ (by rw [addr,BitVec.toNat_ofNat];unfold SignerInsert.leafSlot;omega),
    h.globals _ (by rw [addr,BitVec.toNat_ofNat];unfold SignerInsert.leafSlot;omega)]
  exact old.leaves j hj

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

open KeyRoot.Search.Replay (seen Well Completed)
open SignerFill.Model (Physical)
variable {o' : MachineState} {link : Word}

open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model (seenBound)
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
variable {zL zR : Lists}

structure BeforeRow (s : MachineState) (pos : Pos) (l : ℕ) (tree : Tr)
    (a : KeyRoot.Search.Init.Args) (st : St) : Prop where
  data : Data s pos l tree a st
  first : s.getMem (rowAddr a.t 10) = 0
  clean : s.getMem (rowAddr a.t 11) = 0

def BeforeTree (s : MachineState) (pos : Pos) (l : ℕ) : Tr → KeyRoot.Search.Init.Args → St → Prop
  | .tip n, a, .tip vs => BeforeRow s pos l (.tip n) a (.tip vs)
  | .join b n lt rt, a, .join es x y xs ys zs =>
    BeforeRow s pos l (.join b n lt rt) a (.join es x y xs ys zs) ∧
    BeforeTree s pos l lt (kLeft a b) x ∧ BeforeTree s pos l rt (kRight a b lt) y
  | _, _, _ => False

theorem BeforeTree.here (h : BeforeTree s pos l tree arg st) : BeforeRow s pos l tree arg st := by
  cases tree <;> cases st
  · exact h
  · cases h
  · cases h
  · exact h.1

theorem BeforeTree.initial (h : Physical s pos l tree arg st)
    (site : SignerFill.Model.Site l tree arg)
    (zero : ∀ {tr a}, SignerFill.Model.Site l tr a →
      s.getMem (rowAddr a.t 10) = 0 ∧ s.getMem (rowAddr a.t 11) = 0) :
    BeforeTree s pos l tree arg st := by
  have row : BeforeRow s pos l tree arg st := ⟨h.data,(zero site).1,(zero site).2⟩
  induction tree generalizing arg st with
  | tip n => cases st with
    | tip => exact row
    | join => cases h
  | join b n lt rt il ir =>
    cases st with
    | tip => cases h
    | join =>
      rw [Physical] at h
      exact ⟨row,il h.2.2.1 site.first ⟨h.2.2.1.data,(zero site.first).1,(zero site.first).2⟩,
        ir h.2.2.2 site.second ⟨h.2.2.2.data,(zero site.second).1,(zero site.second).2⟩⟩

theorem BeforeRow.keep (row : BeforeRow s pos l tree arg st)
    (frame : BatchFrame s u ix lo stop) (site : SignerFill.Model.Site l tree arg)
    (ne : arg.t ≠ 1) (sep : SeparateRow ix arg.t) (bound : stop ≤ arg.tid) :
    BeforeRow u pos l tree arg st :=
  ⟨frame.data site ne sep bound row.data,
    (frame.row site.high (by decide) (.inl (sep _ (Below.self _)))).trans row.first,
    (frame.row site.high (by decide) (.inl (sep _ (Below.self _)))).trans row.clean⟩

theorem BeforeTree.keep (h : BeforeTree s pos l tree arg st) (frame : BatchFrame s u ix lo stop)
    (site : SignerFill.Model.Site l tree arg) (ne : arg.t ≠ 1)
    (sep : SeparateRow ix arg.t) (bound : stop ≤ arg.tid) :
    BeforeTree u pos l tree arg st := by
  induction tree generalizing arg st with
  | tip n => cases st with
    | tip => exact h.here.keep frame site ne sep bound
    | join => cases h
  | join b n lt rt il ir =>
    cases st with
    | tip => cases h
    | join =>
      rw [BeforeTree] at h ⊢
      exact ⟨h.1.keep frame site ne sep bound,
        il h.2.1 site.first site.childIndices.1 (fun _ x => sep _ (x.parent (.inl rfl))) bound,
        ir h.2.2 site.second site.childIndices.2 (fun _ x => sep _ (x.parent (.inr rfl)))
          (bound.trans (Nat.le_add_right _ _))⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

open KeyRoot.Search.Replay (seen Well Completed)
open SignerFill.Model (Physical)
variable {o' : MachineState} {link : Word}

open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model (seenBound)
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
variable {zL zR : Lists}

theorem BatchFrame.child (h : BatchFrame s u ix lo stop)
    (x : Child s vs i node) (off : i < lo ∨ stop ≤ i) : Child u vs i node :=
  ⟨x.bound,h.value x.bound off x.value,x.mem,(h.mark x.bound off).owner.trans x.owner⟩

theorem BatchFrame.rows (h : BatchFrame s u ix lo stop) (old : RowResult s t base n vs out)
    (sep : SeparateRow ix t) (lim : base+2*n ≤ lo) (size : vs.length ≤ 2*n) :
    RowResult u t base n vs out := by
  have same (j : ℕ) (hj : j < 14) := h.row old.high hj (.inl (sep _ (Below.self _)))
  have range := old.range
  have small := old.limit
  refine ⟨old.high,old.limit,old.range,(same 5 (by decide)).trans old.base,
    (same 10 (by decide)).trans old.fc,(same 11 (by decide)).trans old.cc,old.fs,old.cs,?_,?_⟩
  · intro j hj
    have := old.fs
    obtain ⟨g,r,low,up,x⟩ := old.first j hj
    exact ⟨g,(h.arrays (.first false) (by omega) (by omega)).trans r,low,up,h.child x (by omega)⟩
  · intro j hj
    have := old.cs
    obtain ⟨g,r,low,up,x,y⟩ := old.clean j hj
    exact ⟨g,(h.arrays .clean (by omega) (by omega)).trans r,low,up,h.child x (by omega),
      h.record sep y⟩

theorem BatchRow.keep (old : BatchRow s tree arg st out) (h : BatchFrame s u ix lo stop)
    (sep : SeparateRow ix arg.t) (lim : kBase tree arg+2*tree.cap ≤ lo) :
    BatchRow u tree arg st out := by
  obtain ⟨vs,pre,size,bank,rows⟩ := old.values
  exact ⟨old.distinct,vs,pre,size,bank.move h (sep _ (Below.self _)) (.inl (by omega)),
    h.rows rows sep lim size⟩

theorem BatchRow.move (old : BatchRow s tree arg st out) (h : PairMemory s u) :
    BatchRow u tree arg st out := by
  obtain ⟨vs,pre,size,bank,rows⟩ := old.values
  obtain ⟨_,_,rep⟩ := bank.book.tree
  have bound := rep.layout.2.2.2.2
  exact ⟨old.distinct,vs,pre,size,
    ⟨fun _ hi => h.value (by omega) (bank.stored _ hi),h.book bank.book⟩,h.rowResult rows⟩

theorem LazyLedger.keep (old : LazyLedger o s t base es) (h : BatchFrame s u ix lo stop)
    (diff : t < ix) (bound : stop ≤ base) : LazyLedger o u t base es := by
  have bank : RowLedger s t base (es.map Prod.snd) := ⟨old.stored,old.book⟩
  obtain ⟨_,_,rep⟩ := bank.book.tree
  have high := rep.layout.2.2.1
  have len := rep.layout.2.2.2.2
  rw [List.length_map] at len
  have sep : ¬ Below ix t := fun z => diff.not_ge z.le
  have now := bank.move h sep (.inr bound)
  exact ⟨(h.field high (by decide) (.inl sep)).trans old.count,now.stored,now.book,
    fun i hi => (h.links (by omega) (.inr (by omega))).trans (old.links i hi)⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

open KeyRoot.Search.Replay (seen Well Completed)
open SignerFill.Model (Physical)
variable {o' : MachineState} {link : Word}

open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model (seenBound)
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
variable {zL zR : Lists}

def BatchAlgorithm (tree : Tr) := ∀ {s : MachineState} {sp l : ℕ} {link : Word} {pos : Pos}
    {input : List Node} {arg : KeyRoot.Search.Init.Args} {st : St},
    Call s arg.t link → Link link → BatchRoom sp → 12859520+304+224*arg.k ≤ sp →
    s.getReg .x2 = cell (batchBase sp) 28 → SignerFill.Model.Site l tree arg → arg.t ≠ 1 →
    SignerFill.Model.Ranges l → Buffer s l input → BeforeTree s pos l tree arg st →
    Well tree false st → Within signImage s (batchM (context pos l input) tree arg.k arg.i st)
      (batchBound tree) (BatchDone s sp tree arg st)

structure LeftDone (s u : MachineState) (a : KeyRoot.Search.Init.Args) (b : ℕ) (lt : Tr)
    (x : St) (out : Lists) : Prop where
  frame : BatchScope s u lt (kLeft a b)
  row : BatchRow u lt (kLeft a b) x out
  complete : Completed lt x out
  high : ∀ p : Word, 16773336 ≤ p.toNat → u.getMem p = s.getMem p

structure BothDone (s u : MachineState) (a : KeyRoot.Search.Init.Args) (b : ℕ) (lt rt : Tr)
    (x y : St) (L R : Lists) : Prop where
  effects : ∃ v, BatchScope s v lt (kLeft a b) ∧ BatchScope v u rt (kRight a b lt)
  leftRow : BatchRow u lt (kLeft a b) x L
  rightRow : BatchRow u rt (kRight a b lt) y R
  first : Completed lt x L
  second : Completed rt y R

def batchCalls (il : BatchAlgorithm lt) (ir : BatchAlgorithm rt)
    (space : BatchRoom sp) (deep : 12859520+304+224*arg.k ≤ sp)
    (site : SignerFill.Model.Site l (.join b cap lt rt) arg) (ne : arg.t ≠ 1)
    (ranges : SignerFill.Model.Ranges l) (buf : Buffer s l input)
    (src : BeforeTree s pos l (.join b cap lt rt) arg (.join es st₁ st₂ ws zs ps'))
    (well : Well (.join b cap lt rt) false (.join es st₁ st₂ ws zs ps')) :
    JoinChildren s sp (context pos l input) arg b cap lt rt st₁ st₂ (batchBound lt) (batchBound rt) where
  carry v L := LeftDone s v arg b lt st₁ L
  ready w L R := BothDone s w arg b lt rt st₁ st₂ L R
  leftRun u call ctrl push := by
    have hk := src.here.data.coord.positive
    have low := space.insert.below.extra
    have high := space.high
    have sub := space.child (by omega)
    have step : 12859520+304+224*(arg.k-1) ≤ sp-224 := by omega
    have early : BatchScope s u lt (kLeft arg b) := .low (fun _ h => push _ (.inl (by omega)))
    have other : BatchFrame s u (2*arg.t+1) 0 0 := .low (fun _ h => push _ (.inl (by omega)))
    have buffer := buf.stable site.layer push (by omega) high
    rw [BeforeTree] at src
    rw [Well] at well
    have start := src.2.1.keep other site.first site.childIndices.1
      (fun _ h => Below.disjoint site.positive h) (Nat.zero_le _)
    have run := il call (.inr (.inl rfl)) sub step (ctrl.spAt.trans space.childStack)
      site.first site.childIndices.1 ranges buffer start well.2.2.2.2.1
    apply (within_completed run well.2.2.2.2.1).weaken le_rfl
    rintro v L ⟨done,complete⟩
    exact ⟨done.child space,early.trans done.frame,done.rows,complete,fun p hp =>
      (done.outer p (by omega)).trans (push p (.inr (by omega)))⟩
  rightRun v L u carry call ctrl mem := by
    have hk := src.here.data.coord.positive
    have sub := space.child (by omega)
    have step : 12859520+304+224*(arg.k-1) ≤ sp-224 := by omega
    have f := carry.frame.trans (BatchFrame.low (u:=u) (fun _ _ => mem_same mem _))
    have buffer := f.buffer site.layer buf (fun p h => (mem_same mem _).trans (carry.high p h))
    rw [BeforeTree] at src
    rw [Well] at well
    have start := src.2.2.keep f site.second site.childIndices.2
      (fun _ h r => Below.disjoint site.positive r h) le_rfl
    have run := ir call (.inr (.inr rfl)) sub step (ctrl.spAt.trans space.childStack)
      site.second site.childIndices.2 ranges buffer start well.2.2.2.2.2
    apply (within_completed run well.2.2.2.2.2).weaken le_rfl
    rintro w R ⟨done,complete⟩
    have frame : BatchScope v w rt (kRight arg b lt) :=
      (BatchFrame.low (fun _ _ => mem_same mem _)).trans done.frame
    have rows := carry.row.keep frame (fun _ h => Below.disjoint site.positive h)
      (child_order site ne).1.le
    exact ⟨done.child space,⟨v,carry.frame,frame⟩,rows,done.rows,carry.complete,complete⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

open KeyRoot.Search.Replay (seen Well Completed)
open SignerFill.Model (Physical)
variable {o' : MachineState} {link : Word}

open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model (seenBound)
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
variable {zL zR : Lists}

theorem BothDone.dispatched (h : BothDone s w arg b lt rt st₁ st₂ zL zR)
    (space : BatchRoom sp) (m : Stable w u (sp+208) (sp+216)) :
    BothDone s u arg b lt rt st₁ st₂ zL zR := by
  have low := space.insert.below.extra
  have fr : PairMemory w u := .low (fun _ hi => m _ (.inl (by omega)))
  obtain ⟨v,l,r⟩ := h.effects
  exact ⟨⟨v,l,r.trans fr.frame⟩,h.leftRow.move fr,h.rightRow.move fr,h.first,h.second⟩

theorem BothDone.prepare (h : BothDone s u arg b lt rt st₁ st₂ zL zR)
    (space : BatchRoom sp) (site : SignerFill.Model.Site l (.join b cap lt rt) arg) (ne : arg.t ≠ 1)
    (src : BeforeTree s pos l (.join b cap lt rt) arg (.join es st₁ st₂ ws zs ps'))
    (well : Well (.join b cap lt rt) false (.join es st₁ st₂ ws zs ps')) :
    BatchScope s u (.join b cap lt rt) arg ∧ ∃ vs rs,
      (childPlan sp pos l arg b cap lt rt vs rs zL zR).Safe ∧
      JoinPrepared (childPlan sp pos l arg b cap lt rt vs rs zL zR) s u es lt.cap rt.cap zL.2 zR.2 := by
  obtain ⟨v,lft,rgt⟩ := h.effects
  have fr : BatchScope s u (.join b cap lt rt) arg := lft.leftScope.trans rgt.rightScope
  obtain ⟨vs,lpre,lenL,bankL,rowsL⟩ := h.leftRow.values
  obtain ⟨rs,rpre,lenR,bankR,rowsR⟩ := h.rightRow.values
  have positive := site.positive
  have leftLt : arg.t < (kLeft arg b).t := by change arg.t < 2*arg.t;omega
  have rightLt : arg.t < (kRight arg b lt).t := by change arg.t < 2*arg.t+1;omega
  have leftEnd : (kLeft arg b).tid + values lt ≤ joinBase arg b cap lt rt := by
    simp only [joinBase,KeyRoot.Search.Init.left,KeyRoot.Search.Init.base,if_neg ne,
      KeyRoot.Search.Init.before,values,Tr.cap];omega
  have rightEnd : (kRight arg b lt).tid + values rt ≤ joinBase arg b cap lt rt := by
    simp only [joinBase,KeyRoot.Search.Init.right,KeyRoot.Search.Init.base,if_neg ne,
      KeyRoot.Search.Init.before,values,Tr.cap];omega
  have outer (j : ℕ) (hj : j < 14) : u.getMem (rowAddr arg.t j) = s.getMem (rowAddr arg.t j) :=
    (rgt.row site.high hj (.inl fun e => rightLt.not_ge e.le)).trans
      (lft.row site.high hj (.inl fun e => leftLt.not_ge e.le))
  have row := src.here
  have bank := ((LazyLedger.initial row.data ne).keep lft leftLt leftEnd).keep rgt rightLt rightEnd
  have keys := KeyRoot.Search.Replay.replay_order well h.first h.second
  rw [BeforeTree] at src
  have lhs := childPrefix_of_book src.2.1.here.data site.childIndices.1 lpre bankL.stored bankL.book
  have rhs := childPrefix_of_book src.2.2.here.data site.childIndices.2 rpre bankR.stored bankR.book
  exact ⟨fr,vs,rs,childPlan_safe space site ne rowsL rowsR lenR,
    childPlan_prepare site ne (fr.static site.first.high src.2.1.here.data.toStatic)
      (fr.static site.second.high src.2.2.here.data.toStatic) rowsL rowsR lenL lenR
      h.leftRow.distinct h.rightRow.distinct (fr.static site.high row.data.toStatic)
      ((outer 10 (by decide)).trans row.first) ((outer 11 (by decide)).trans row.clean)
      bank lhs rhs bankR.book keys.1 keys.2⟩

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

open SignerFill.Model (Site Static)
variable {w f : MachineState} {sp ix l cap rbase : ℕ} {pos : Pos}
  {arg : KeyRoot.Search.Init.Args} {lt rt : Tr} {cur : VT} {peers : List VT}
  {pass : Pass} {visits : List Visit} {final : Entries}
variable {vst : Visit} {node y : Node} {vs : List Node} {id : ℕ} {zv : VT}
open SignerFill.Model (Current Archive)
open KeyRoot.Search.Init (Args)
variable {tree : Tr} {limit : ℕ}
variable {D : List VTKey} {ps qs : List Key}
variable {q : CleanPlan} {input : List Node}

variable {dp : DiscPlan} {lc rc : ℕ}

variable {o w₀ : MachineState} {st₁ st₂ : St} {ws zs : List VT} {ps' : List VTKey}

open SignerFill.Model (MarkedAt Stored)
open Memory (Rep)
variable {sz hi' t₀ beginId mid' : ℕ} {out : Lists} {st : St}

open KeyRoot.Search.Replay (seen Well Completed)
open SignerFill.Model (Physical)
variable {o' : MachineState} {link : Word}

open KeyRoot.Search.Queue.World (SubtreeAt)
open SignerFill.Model (seenBound)
local notation "kLeft" => KeyRoot.Search.Init.left
local notation "kRight" => KeyRoot.Search.Init.right
local notation "kBase" => KeyRoot.Search.Init.base
variable {zL zR : Lists}

theorem BothDone.finish (h : BothDone s u arg b lt rt st₁ st₂ zL zR)
    (space : BatchRoom sp) (site : SignerFill.Model.Site l (.join b cap lt rt) arg) (ne : arg.t ≠ 1)
    (src : BeforeTree s pos l (.join b cap lt rt) arg (.join es st₁ st₂ ws zs ps'))
    (well : Well (.join b cap lt rt) false (.join es st₁ st₂ ws zs ps'))
    (atH : AtHistory s u sp arg.t (joinBase arg b cap lt rt/2))
    (stk : s.getReg .x2 = cell (batchBase sp) 28) (ret : Link (s.getReg .x1)) (input : List Node) :
    Within signImage u (afterChildren (context pos l input) arg.k arg.i b cap es zL zR)
      (joinLimit b cap lt rt) (BatchDone s sp (.join b cap lt rt) arg (.join es st₁ st₂ ws zs ps')) := by
  obtain ⟨frame,vs,rs,ok,prep⟩ := h.prepare space site ne src well
  have safe := prep.kids.safe ok rfl (distinct_take prep.distinctL prep.distinctR)
  have run := AtHistory.runBoth (dp:=childPlan sp pos l arg b cap lt rt vs rs zL zR)
    atH ok space rfl src.here.data prep input stk ret
  exact run.weaken (childPlan_cost prep) (fun _ _ post => post.done ok safe rfl frame)

theorem recursiveBatch (tree : Tr) : BatchAlgorithm tree := by
  induction tree with
  | tip n =>
    intro s sp l link pos input a st call ret space _ stk site ne ranges buf src well
    cases st with
    | join => cases well
    | tip vs =>
      have row := src.here
      have run := runTipRow call ret space stk site ne (ranges _ _ site.atTree)
        buf row.data well row.first row.clean
      exact run.weaken (batchBound_tip _ _) (fun _ _ h => h)
  | join b cap lt rt il ir =>
    intro s sp l link pos input a st call ret space deep stk site ne ranges buf src well
    cases st with
    | tip => cases well
    | join es x y xs ys zs =>
      let calls := batchCalls il ir space deep site ne ranges buf src well
      rw [batchBound]
      apply batch_join_children call space stk site ne src.here.data.toStatic site.second.high calls
      intro w L R u prior atH saved
      have both : BothDone s w a b lt rt x y L R := prior
      exact (both.dispatched space saved).finish space site ne src well atH stk
        (by rw [call.link];exact ret) input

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

variable {vs rs : List Node}
open SignerFill.Model (valuesCap)

/-- Only allocated rows have initialized counters. A fill may update
the dynamic fields 6 through 9, leaving both list counts untouched. -/
def EmptyCounts (s : MachineState) (t : ℕ) : Prop :=
  s.getMem (rowAddr t 10) = 0 ∧ s.getMem (rowAddr t 11) = 0

theorem EmptyCounts.move {area : Area} (h : EmptyCounts s ix) (hi : ix < 1024)
    (keep : Same s u area) : EmptyCounts u ix := by
  have first := keep.row ix 10 hi (by decide) (.inr (by unfold SignerFill.Model.Plain;decide))
  have clean := keep.row ix 11 hi (by decide) (.inr (by unfold SignerFill.Model.Plain;decide))
  rw [EmptyCounts,row_at,row_at] at h ⊢
  exact ⟨first.trans h.1,clean.trans h.2⟩

theorem allocated_zeros (initial : AtFill s u l) (site : SignerFill.Model.Site l tree a) :
    EmptyCounts u a.t := by
  have row := fresh_row site.layer initial.forest site.atTree
  exact ⟨row.row.1 10 (by decide),row.row.1 11 (by decide)⟩

theorem filled_zeros {arg : Search.Init.Args} {root : Tr}
    (initial : AtFill s u l) (writes : Writes u f root arg)
    (site : SignerFill.Model.Site l tree a) : EmptyCounts f a.t :=
  (allocated_zeros initial site).move site.high writes

theorem batched_zeros {z : Bool × Half} (fill : TopBatch.Filled s f z)
    (site : SignerFill.Model.Site 3 tree a) :
    (TopBatch.batching f).getMem (rowAddr a.t 10) = 0 ∧
    (TopBatch.batching f).getMem (rowAddr a.t 11) = 0 := by
  obtain ⟨_,initial,post⟩ := fill.data
  have h := filled_zeros initial post.writes site
  have keep (j : ℕ) (hj : j < 14) :
      (TopBatch.batching f).getMem (rowAddr a.t j) = f.getMem (rowAddr a.t j) := by
    have hi := site.high
    have low : (rowAddr a.t j).toNat < 3286400 := by rw [row_nat hi hj]; omega
    apply TopBatch.batch_mem fill.control
    · intro eq;rw [eq] at low;exact (by decide : ¬ (3286400:Word).toNat < 3286400) low
    · intro eq;rw [eq] at low;exact (by decide : ¬ (3286408:Word).toNat < 3286400) low
  exact ⟨(keep 10 (by decide)).trans h.1,(keep 11 (by decide)).trans h.2⟩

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

variable {vs rs : List Node}
open SignerFill.Model (valuesCap)

/-- The input leaves and depth table are outside the search workspace.
This remains true on every layer, independently of the contents of the
old queue or any intervening offers. -/
theorem batch_buffer {l : ℕ} (hl : l < 4) (entry : Entry s l)
    (leaves : SignerInsert.Leaves s xs) (length : xs.length = N l)
    (outer : Outer s u l) : Buffer u l xs := by
  have n : N l ≤ 992 := by interval_cases l <;> decide
  refine ⟨length,leaves_keep leaves (by omega) (fun p _ hi => outer p (.inl (by omega))),
    (outer _ (.inr ?_)).trans (entry.tables.readDepth hl)⟩
  rw [(SignerInsert.depthPtr hl).2.nat]
  unfold SignerInsert.depthSlot stackAt
  split <;> omega

theorem batched_buffer {sk : SecretKey} {msg : Message} {leaves : List Leaf}
    (h : TopBatch.SearchState sk msg leaves s) (fallback : TopBatch.Fallback s u) :
    Buffer u 3 (leaves.map Leaf.node) :=
  batch_buffer (by decide) h.entry h.leaves (by rw [List.length_map,h.length];rfl) fallback.outer

theorem allocated_ranges (hl : l < 4) (initial : AtFill s u l) : Ranges l :=
  fun _ _ sub => (fresh_row hl initial.forest sub).leaves

theorem batched_ranges {z : Bool × Half} (fill : TopBatch.Filled s f z) : Ranges 3 := by
  obtain ⟨_,initial,_⟩ := fill.data
  exact allocated_ranges (by decide) initial

/-- At the first recursive call the machine has reserved a parent batch
frame of 224 bytes. The child's insert and batch frames total 416 bytes. -/
theorem batched_stack :
    BatchRoom 16768608 ∧ rootStack = cell (batchBase 16768608) 28 ∧
    BatchRoom 16768224 ∧ (addr 16768640) = cell (batchBase 16768224) 28 := by
  exact ⟨⟨⟨⟨⟨by decide,by decide,by decide⟩,by decide⟩,by unfold room;decide⟩,by decide⟩,by decide,
    ⟨⟨⟨⟨by decide,by decide,by decide⟩,by decide⟩,by unfold room;decide⟩,by decide⟩,by decide⟩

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
set_option maxHeartbeats 1000000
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

open SignerFill.Model (Static Area)
variable {o s u v f : MachineState} {sp ix m l b cap i j : ℕ} {a : Search.Init.Args}
  {lt rt : Tr} {link : Word} {pos : Pos} {xs : List Node}

variable {dl dr cost : ℕ} {left right : St} {c : S2769.Ctx} {z : Lists}
open KeyRoot.Search (subTree)
open KeyRoot.Search.Replay (Well Completed Cursor Ordered)
open S2769 (dl addM agree)
open SignerFill.Model (FilledAt)
variable {tree : Tr} {st : St} {es : Entries} {ws zs : List VT}
  {ps : List (VT × VT)} {L R : Lists} {live : Bool}

variable {vs rs : List Node}
open SignerFill.Model (valuesCap)


open TopBatch (Fallback Filled batching)
variable {entry : MachineState} {leaves : List Leaf} {sk : SecretKey} {msg : Message}
  {result : Bool × Half}

abbrev firstArg := Search.Init.left (Alloc.start 3) 19
abbrev secondArg := Search.Init.right (Alloc.start 3) 19 (subTree 0)

theorem BatchDone.back (done : BatchDone s 16768608 tree a st f z) :
    Back s f := by
  refine ⟨done.returned,?_,done.frame.globals _ (by decide),
    done.frame.row (by decide) (by decide) (.inr (.inl (by decide)))⟩
  intro p hp
  rcases hp with h|h
  · exact done.frame.globals p (by omega)
  · exact done.outer p h

theorem first_end :
    Search.Init.base (subTree 0) firstArg + 2*(subTree 0).cap ≤ secondArg.tid := by
  have ne : firstArg.t ≠ 1 := by decide
  have before (tr : Tr) (arg : Search.Init.Args) (h : arg.t ≠ 1) :
      Search.Init.base tr arg + 2*tr.cap = arg.tid + values tr := by
    have := valuesCap tr
    rw [Search.Init.base,if_neg h,Search.Init.before];omega
  rw [before _ firstArg ne]
  exact le_rfl

theorem first_away : SeparateRow 2 3 := fun _ b a => Below.disjoint (t:=1) le_rfl a b
theorem second_away : SeparateRow 3 2 := fun _ b => Below.disjoint (t:=1) le_rfl b

theorem enter_top_row (fill : Filled s f result)
    (mem : Stable (batching f) u 16769144 16769248)
    (site : SignerFill.Model.Site 3 tree a)
    (prior : BatchSource (batching f) origin 3 tree a st) :
    BeforeTree u origin 3 tree a st := by
  apply BeforeTree.initial (prior.copy site (.stable mem (by decide))).physical site
  intro tr arg atRow
  exact EmptyCounts.move (batched_zeros fill atRow) atRow.high
    (Same.stable (z:=allArea) mem (by decide))

theorem BatchRow.readSide (rows : BatchRow u tree a st z)
    (lvl : u.getMem 1891664 = 3) :
    Side u a.t (Search.Init.base tree a/2) z.2 := by
  obtain ⟨_,_,_,_,r⟩ := rows.values
  exact r.side lvl

/-- Invoke the two subtree algorithms. The second child starts in the
state left by the first child, with its own unmodified input rows.
At the second return both clean arrays are read in the same memory. -/
theorem top_children (algo : ∀ tr, BatchAlgorithm tr)
    (start : TopBatch.SearchState sk msg leaves s) (fill : Filled s f result)
    (miss : result.2.q = []) (fallback : Fallback s (batching f)) :
    Nonempty (Children (batching f) leaves result.2
      (batchBound (subTree 0)) (batchBound (subTree 1))) := by
  obtain ⟨lhs,rhs⟩ := batched_sources fill miss
  have leftSite : SignerFill.Model.Site 3 (subTree 0) firstArg := batch_top_site.first
  have rightSite : SignerFill.Model.Site 3 (subTree 1) secondArg := batch_top_site.second
  have ranges := batched_ranges fill
  have initial := batched_buffer start fallback
  have space := batched_stack.1
  have stack := batched_stack.2.1
  refine ⟨⟨fun v L => ∃ e, Stable (batching f) e 16769144 16769248 ∧
    BatchDone e 16768608 (subTree 0) firstArg result.2.l v L,?_,?_⟩⟩
  · intro u call wait mem
    have src := enter_top_row fill mem leftSite lhs
    have buf := initial.stable (by decide) mem (by decide) (by decide)
    have run := algo (subTree 0) (arg:=firstArg) call (.inr (.inl rfl)) space (by decide)
      (wait.sp.trans stack) leftSite (by decide) ranges buf src lhs.well
    exact run.weaken le_rfl (fun _ _ post => ⟨post.back,u,mem,post⟩)
  · rintro v L u ⟨e,mem,done⟩ call wait swapped
    have edge : PairMemory v u := PairMemory.low (fun _ _ => mem_same swapped _)
    have both : BatchScope e u (subTree 0) firstArg := done.frame.trans edge.frame
    have src := (enter_top_row fill mem rightSite rhs).keep both rightSite (by decide)
      first_away le_rfl
    have buf := both.buffer (by decide)
      (initial.stable (by decide) mem (by decide) (by decide))
      (fun p hp => (mem_same swapped p).trans (done.outer p (by omega)))
    have run := algo (subTree 1) (arg:=secondArg) call (.inr (.inr rfl)) space (by decide)
      (wait.sp.trans stack) rightSite (by decide) ranges buf src rhs.well
    apply run.weaken le_rfl
    intro w R final
    have left := (done.rows.move edge).keep final.frame second_away first_end
    have lvl := final.back.level.trans wait.level
    exact ⟨final.back,_,_,left.readSide lvl,final.rows.readSide lvl⟩

theorem top_from_algorithm (algo : ∀ tr, BatchAlgorithm tr) (sk : SecretKey) (msg : Message) :
    Signer.TopSpec (Signer.Init.TopData sk msg) sk msg 577196786 := by
  have total : TopBatch.topCost
      (31+batchBound (subTree 0)+(3+batchBound (subTree 1)+3538987)) = 577196786 := by
    rw [TopBatch.topCost,TopBatch.firstCost.1,TopBatch.firstCost.2.1,
      batchBound_top.1,batchBound_top.2.1]
  rw [← total]
  exact top_from_children (fun start fill miss fallback => top_children algo start fill miss fallback)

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

theorem native_batch_top (sk : SecretKey) (msg : Message) :
    Signer.TopSpec (Signer.Init.TopData sk msg) sk msg 577196786 :=
  top_from_algorithm recursiveBatch sk msg

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def rowPtr (l n : ℕ) := BitVec.ofNat 64 (Init.tableBase l + 16*((V l+1)*n))
abbrev location := Init.loc

theorem row_address (l n i : ℕ) :
    rowPtr l n + (BitVec.ofNat 64 i <<< 4) = location l n i := by
  have he : BitVec.ofNat 64 i <<< 4 = BitVec.ofNat 64 (16*i) := by
    rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.shiftLeft_eq,show 2^4=16 by rfl,Nat.mul_comm 16 i,Nat.mod_mul_mod]
  rw [rowPtr,location,Init.loc,Init.iw,he,bv_ofNat_add,Nat.mul_add 16 _ i,Nat.add_assoc]

theorem loadable {l n i : ℕ} (hl : l < 4) (hn : n < L l) (hi : i ≤ V l) :
    accessValid (location l n i) 8 = true ∧ accessValid (location l n i + 8#64) 8 = true ∧
    11529648 ≤ (location l n i).toNat ∧ 11529648 ≤ (location l n i + 8#64).toNat := by
  have lim := Init.loc_bounds hl hn hi
  have align : (location l n i).toNat % 8 = 0 := by
    rw [location,Init.loc,Init.iw,BitVec.toNat_ofNat]
    unfold Init.tableBase;split_ifs <;> omega
  change 11529648 ≤ (location l n i).toNat ∧ (location l n i).toNat + 16 ≤ 12022128 at lim
  have last : (location l n i+8#64).toNat = (location l n i).toNat+8 := by
    rw [BitVec.toNat_add,show (8#64).toNat = 8 from rfl];omega
  exact ⟨accessValid_of_nat _ _ (by unfold MEMORY_BYTES;omega) align,
    accessValid_of_nat _ _ (by unfold MEMORY_BYTES;omega) (by omega),lim.1,by omega⟩

def PrefixRow (s : MachineState) (l n : ℕ) : Prop := ∀ i ≤ V l,
  s.getMem (location l n i) = lo64 (pref l n (i+1)) ∧
  s.getMem (location l n i + 8#64) = hi64 (pref l n (i+1))
theorem PrefixRow.keep {s u : MachineState} {l n : ℕ} (h : PrefixRow s l n)
    (hl : l < 4) (hn : n < L l)
    (hm : ∀ a : Word, 11529648 ≤ a.toNat → u.getMem a = s.getMem a) :
    PrefixRow u l n := by
  intro i hi
  obtain ⟨_,_,h₀,h₁⟩ := loadable hl hn hi
  rw [hm _ h₀,hm _ h₁]
  exact h i hi


end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 6 instructions, 6 ordinary cycles. -/
def midHiCode : List (BitVec 32) := [
  0x009909b3#32, 0x0019d993#32, 0x00499a13#32, 0x01450a33#32, 0x008a3a83#32,
  0x00ca8863#32]

shrincs_block midHiRun := symRun {noAlias := true} midHiCode 0x1000#64 6

theorem midHi_at : CodeAt signImage 0x5668#64 midHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def cmpHiCode : List (BitVec 32) := [
  0x00caba33#32, 0xfc0a0ee3#32]

shrincs_block cmpHiRun := symRun {noAlias := true} cmpHiCode 0x1000#64 2

theorem cmpHi_at : CodeAt signImage 0x5680#64 cmpHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def midLoCode : List (BitVec 32) := [
  0x000a3a03#32, 0x00ba3a33#32, 0xfc0a06e3#32]

shrincs_block midLoRun := symRun {noAlias := true} midLoCode 0x1000#64 3

theorem midLo_at : CodeAt signImage 0x568c#64 midLoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def setRightCode : List (BitVec 32) := [
  0x00098913#32, 0xf734f2e3#32]

shrincs_block setRightRun := symRun {noAlias := true} setRightCode 0x1000#64 2

theorem setRight_at : CodeAt signImage 0x5660#64 setRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def setLeftCode : List (BitVec 32) := [
  0x00198493#32, 0xfd24e6e3#32]

shrincs_block setLeftRun := symRun {noAlias := true} setLeftCode 0x1000#64 2

theorem setLeft_at : CodeAt signImage 0x5698#64 setLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def mid (a b : ℕ) := (a+b)/2
def probeRegs : List Reg := [.x19,.x20,.x21]

structure Search (s : MachineState) (l n target a b : ℕ) : Prop where
  pc : s.pc = 0x5668
  tab : PrefixRow s l n
  ptr : s.getReg .x10 = rowPtr l n
  left : s.getReg .x9 = BitVec.ofNat 64 a
  right : s.getReg .x18 = BitVec.ofNat 64 b
  lo : s.getReg .x11 = lo64 target
  hi : s.getReg .x12 = hi64 target

structure Midpoint (s u : MachineState) (l n target m : ℕ) : Prop where
  pc : u.pc = if hi64 (pref l n (m+1)) = hi64 target then 0x568c else 0x5680
  index : u.getReg .x19 = BitVec.ofNat 64 m
  ptr : u.getReg .x20 = location l n m
  high : u.getReg .x21 = hi64 (pref l n (m+1))
  regs : RegsPreserved probeRegs s u
  mem : u.mem = s.mem

theorem smallV {l : ℕ} (hl : l < 4) : V l ≤ 512 := by interval_cases l <;> decide

theorem mid_eq {a b : ℕ} (ha : a < b) (hb : b ≤ 512) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 a) >>> 1 = BitVec.ofNat 64 (mid a b) := by
  rw [bv_ofNat_add,BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,mid]
  omega

theorem read_middle {s : MachineState} {l n target a b : ℕ}
    (h : Search s l n target a b) (hl : l < 4) (hn : n < L l)
    (ha : a < b) (hb : b ≤ V l) :
    ∃ u, Steps signImage s 6 6 u ∧ Midpoint s u l n target (mid a b) := by
  have hm : mid a b ≤ V l := by unfold mid;omega
  have he := mid_eq ha (hb.trans (smallV hl))
  have hv : midHiRun.res.obligs s := by
    simp only [Result.obligs,midHiRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.right,h.left,h.ptr,show (1#64).toNat % 64 = 1 by rfl,
      show (4#64).toNat % 64 = 4 by rfl,he,row_address]
    exact (loadable hl hn hm).2.1
  have hh := symRun_reloc midHiRun rfl midHi_at s h.pc hv
  refine ⟨_,hh,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,midHiRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.right,h.left,h.ptr,h.hi,
    show (1#64).toNat % 64 = 1 by rfl,show (4#64).toNat % 64 = 4 by rfl,
    he,row_address,(h.tab _ hm).2,beq_iff_eq]
  split <;> rfl

def cmpNext (v target : ℕ) : Word := if v < target then 0x5698 else 0x5660

theorem high_step {s : MachineState} {v t : ℕ} (hp : s.pc = 0x5680)
    (hv : v < 2^128) (ht : t < 2^128) (he : hi64 v ≠ hi64 t)
    (h₁ : s.getReg .x21 = hi64 v) (h₂ : s.getReg .x12 = hi64 t) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 3 ∧ u.pc = cmpNext v t ∧
      RegsPreserved [.x20] s u ∧ u.mem = s.mem := by
  have hh := symRun_reloc cmpHiRun rfl cmpHi_at s hp (by trivial)
  obtain ⟨u,hu,pu,ru,mu⟩ : ∃ u, Steps signImage s 2 2 u ∧
      u.pc = (if v < t then 0x5688 else 0x5660) ∧ RegsPreserved [.x20] s u ∧ u.mem = s.mem := by
    refine ⟨_,hh,?_,SymState.regsPreserved rfl s _,rfl⟩
    simp only [SymState.toState_pc,cmpHiRun.res,E.eval,BinOp.eval,CmpOp.eval,h₁,h₂]
    have hb := compare_high hv ht he
    unfold borrow at hb
    rw [hb,takeWord]
    split <;> rfl
  unfold cmpNext
  split
  · rename_i he'
    rw [if_pos he'] at pu
    have hf : fetch signImage u = some (.base (.JAL .x0 16)) := by unfold fetch;rw [pu];rfl
    have hj : Steps signImage u 1 1 (execInstrBr u (.JAL .x0 16)) :=
      Steps.step hf rfl (.refl _)
    refine ⟨_,_,hu.trans hj,by decide,?_,ru,mu⟩
    change u.pc + _ = _
    rw [pu];rfl
  · rename_i he'
    exact ⟨_,_,hu,by decide,by rwa [if_neg he'] at pu,ru,mu⟩

theorem low_step {s : MachineState} {v t : ℕ} {addr : Word} (hp : s.pc = 0x568c)
    (hv : v < 2^128) (ht : t < 2^128) (he : hi64 v = hi64 t)
    (h₁ : s.getReg .x20 = addr) (h₂ : s.getReg .x11 = lo64 t)
    (hm : s.getMem addr = lo64 v) (ha : accessValid addr 8 = true) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 3 ∧ u.pc = cmpNext v t ∧
      RegsPreserved [.x20] s u ∧ u.mem = s.mem := by
  have ho : midLoRun.res.obligs s := by
    simp only [Result.obligs,midLoRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h₁]
    rw [show 0#64 = (0 : Word) by rfl,add_zero];exact ha
  have hh := symRun_reloc midLoRun rfl midLo_at s hp ho
  refine ⟨_,_,hh,by decide,?_,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_pc,midLoRun.res,E.eval,BinOp.eval,CmpOp.eval,h₁,h₂,hm]
  have hb := compare_low hv ht he
  unfold borrow at hb
  rw [hb,takeWord,cmpNext]
  split <;> rfl


structure Probed (s u : MachineState) (l n target m : ℕ) : Prop where
  pc : u.pc = cmpNext (pref l n (m+1)) target
  index : u.getReg .x19 = BitVec.ofNat 64 m
  regs : RegsPreserved probeRegs s u
  mem : u.mem = s.mem

theorem probe {s : MachineState} {l n target a b : ℕ}
    (h : Search s l n target a b) (hl : l < 4) (hn : n < L l)
    (ha : a < b) (hb : b ≤ V l) (ht : target < 2^128) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 9 ∧ Probed s u l n target (mid a b) := by
  have hm : mid a b ≤ V l := by unfold mid;omega
  have hv := fits hl hn hm
  obtain ⟨v,hv',cv⟩ := read_middle h hl hn ha hb
  have hp := cv.pc
  obtain ⟨u,k,hu,hk,pu,ru,mu⟩ : ∃ u k, Steps signImage v k k u ∧ k ≤ 3 ∧
      u.pc = cmpNext (pref l n (mid a b+1)) target ∧ RegsPreserved [.x20] v u ∧ u.mem = v.mem := by
    split at hp
    · rename_i he
      exact low_step hp hv ht he cv.ptr ((cv.regs _ (by decide)).trans h.lo)
        ((congrFun cv.mem _).trans (h.tab _ hm).1) (loadable hl hn hm).1
    · rename_i he
      exact high_step hp hv ht he cv.high ((cv.regs _ (by decide)).trans h.hi)
  refine ⟨_,_,hv'.trans hu,by omega,pu,(ru _ (by decide)).trans cv.index,?_,mu.trans cv.mem⟩
  apply cv.regs.trans ru (fun _ => id)
  simp [probeRegs]

def searchRegs : List Reg := [.x9,.x18,.x19,.x20,.x21]

structure BoundsStep (s u : MachineState) (a b : ℕ) : Prop where
  pc : u.pc = if a < b then 0x5668 else 0x55c8
  left : u.getReg .x9 = BitVec.ofNat 64 a
  right : u.getReg .x18 = BitVec.ofNat 64 b
  regs : RegsPreserved searchRegs s u
  mem : u.mem = s.mem

theorem set_right {s : MachineState} {a m : ℕ} (hp : s.pc = 0x5660)
    (ha : a ≤ m) (hm : m ≤ 512) (h₁ : s.getReg .x9 = BitVec.ofNat 64 a)
    (h₂ : s.getReg .x19 = BitVec.ofNat 64 m) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 3 ∧ BoundsStep s u a m := by
  have hh := symRun_reloc setRightRun rfl setRight_at s hp (by trivial)
  refine ⟨_,_,hh,by decide,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,setRightRun.res,
    E.eval,RegFile.get,CmpOp.eval,h₁,h₂,Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,
    bv_ofNat_toNat_of_lt (by omega : a < 2^64),bv_ofNat_toNat_of_lt (by omega : m < 2^64)]
  split_ifs <;> rfl

theorem set_left {s : MachineState} {b m : ℕ} (hp : s.pc = 0x5698)
    (hm : m < b) (hb : b ≤ 512) (h₁ : s.getReg .x18 = BitVec.ofNat 64 b)
    (h₂ : s.getReg .x19 = BitVec.ofNat 64 m) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 3 ∧ BoundsStep s u (m+1) b := by
  have hh := symRun_reloc setLeftRun rfl setLeft_at s hp (by trivial)
  obtain ⟨u,hu,pu,lu,ru,gu,mu⟩ : ∃ u, Steps signImage s 2 2 u ∧
      u.pc = (if m+1 < b then 0x5668 else 0x56a0) ∧
      u.getReg .x9 = BitVec.ofNat 64 (m+1) ∧ u.getReg .x18 = BitVec.ofNat 64 b ∧
      RegsPreserved searchRegs s u ∧ u.mem = s.mem := by
    refine ⟨_,hh,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
    all_goals simp only [SymState.toState_pc,SymState.toState_getReg,setLeftRun.res,
      E.eval,RegFile.get,BinOp.eval,CmpOp.eval,h₁,h₂,
      bv_ofNat_add,BitVec.ult_iff_toNat_lt,
      bv_ofNat_toNat_of_lt (by omega : m+1 < 2^64),bv_ofNat_toNat_of_lt (by omega : b < 2^64)]
    split <;> rfl
  split at pu
  · rename_i he
    exact ⟨_,_,hu,by decide,by rw [if_pos he];exact pu,lu,ru,gu,mu⟩
  · rename_i he
    have hf : fetch signImage u = some (.base (.JAL .x0 0x1fff28)) := by
      unfold fetch;rw [pu];rfl
    have hj : Steps signImage u 1 1 (execInstrBr u (.JAL .x0 0x1fff28)) :=
      Steps.step hf rfl (.refl _)
    have hs : Steps signImage u 1 1 (u.setPC 0x55c8) := by
      simp only [execInstrBr,pu] at hj
      exact hj
    refine ⟨_,_,hu.trans hs,by decide,?_,lu,ru,gu,mu⟩
    rw [if_neg he];rfl

theorem narrow {s : MachineState} {l n target a b d : ℕ}
    (h : Search s l n target a b) (hl : l < 4) (hn : n < L l)
    (ha : a < b) (hb : b ≤ V l) (ht : target < 2^128)
    (hB : Bracket l n target a b) (hd : b+1 ≤ a + 2*d) :
    ∃ u k i j, Steps signImage s k k u ∧ k ≤ 12 ∧ a ≤ i ∧ j ≤ b ∧
      j+1 ≤ i+d ∧ Bracket l n target i j ∧ BoundsStep s u i j := by
  obtain ⟨v,k,hv,hk,cv⟩ := probe h hl hn ha hb ht
  have h₁ : a ≤ mid a b := by unfold mid;omega
  have h₂ : mid a b < b := by unfold mid;omega
  have h₃ := hb.trans (smallV hl)
  have pg : RegsPreserved searchRegs s v := cv.regs.mono (by simp [probeRegs,searchRegs])
  have hp := cv.pc
  unfold cmpNext at hp
  split at hp
  · rename_i hlt
    obtain ⟨u,j,hu,hj,cu⟩ := set_left hp h₂ h₃ ((cv.regs _ (by decide)).trans h.right) cv.index
    exact ⟨u,_,mid a b+1,b,hv.trans hu,by omega,by omega,le_rfl,by unfold mid;omega,
      ⟨h₂,hlt,hB.right_ge⟩,cu.pc,cu.left,cu.right,
      pg.trans cu.regs (fun _ => id) (fun _ => id),cu.mem.trans cv.mem⟩
  · rename_i hge
    obtain ⟨u,j,hu,hj,cu⟩ := set_right hp h₁ (by omega) ((cv.regs _ (by decide)).trans h.left) cv.index
    exact ⟨u,_,a,mid a b,hv.trans hu,by omega,le_rfl,by omega,by unfold mid;omega,
      ⟨h₁,hB.left_lt,le_of_not_gt hge⟩,cu.pc,cu.left,cu.right,
      pg.trans cu.regs (fun _ => id) (fun _ => id),cu.mem.trans cv.mem⟩

structure Found (s u : MachineState) (l n target a b i : ℕ) : Prop where
  pc : u.pc = 0x55c8
  index : u.getReg .x9 = BitVec.ofNat 64 i
  lower : a ≤ i
  upper : i ≤ b
  bracket : Bracket l n target i i
  regs : RegsPreserved searchRegs s u
  mem : u.mem = s.mem

theorem binary_steps {l n target : ℕ} (hl : l < 4) (hn : n < L l) (ht : target < 2^128)
    (fuel : ℕ) {s : MachineState} {a b : ℕ}
    (h : Search s l n target a b) (ha : a < b) (hb : b ≤ V l)
    (hB : Bracket l n target a b) (hd : b+1 ≤ a + 2^fuel) :
    ∃ u k i, Steps signImage s k k u ∧ k ≤ 12*fuel ∧ Found s u l n target a b i := by
  induction fuel generalizing s a b with
  | zero => simp only [pow_zero] at hd;omega
  | succ d ih =>
    rw [pow_succ,Nat.mul_comm _ 2] at hd
    obtain ⟨v,k,i,j,hv,hk,hi,hj,hij,hbr,cv⟩ := narrow h hl hn ha hb ht hB hd
    have hp := cv.pc
    split at hp
    · rename_i hlt
      have h' : Search v l n target i j := by
        refine ⟨hp,?_,(cv.regs _ (by decide)).trans h.ptr,cv.left,cv.right,
          (cv.regs _ (by decide)).trans h.lo,(cv.regs _ (by decide)).trans h.hi⟩
        exact h.tab.keep hl hn (fun x _ => congrFun cv.mem x)
      obtain ⟨u,r,x,hu,hr,cu⟩ := ih h' hlt (by omega) hbr hij
      exact ⟨u,_,x,hv.trans hu,by omega,cu.pc,cu.index,hi.trans cu.lower,cu.upper.trans hj,
        cu.bracket,cv.regs.trans cu.regs (fun _ => id) (fun _ => id),cu.mem.trans cv.mem⟩
    · rename_i hge
      have he : i = j := le_antisymm hbr.le (le_of_not_gt hge)
      subst j
      exact ⟨v,k,i,hv,by omega,hp,cv.left,hi,hj,hbr,cv.regs,cv.mem⟩



end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 13 instructions, 13 ordinary cycles. -/
def makeNeedCode : List (BitVec 32) := [
  0x00489493#32, 0x009504b3#32, 0x0004b903#32, 0x0084b483#32, 0x00b939b3#32,
  0x40c484b3#32, 0x41348633#32, 0x41d884b3#32, 0x0098b9b3#32, 0xfff98993#32,
  0x0099f4b3#32, 0x40b905b3#32, 0xf714fae3#32]

shrincs_block makeNeedRun := symRun {noAlias := true} makeNeedCode 0x1000#64 13

theorem makeNeed_at : CodeAt signImage 0x5624#64 makeNeedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def startRightCode : List (BitVec 32) := [
  0x00088913#32]

shrincs_block startRightRun := symRun {noAlias := true} startRightCode 0x1000#64 1

theorem startRight_at : CodeAt signImage 0x5658#64 startRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem clamp_sub {a b : ℕ} (ha : a ≤ 512) (hb : b ≤ 65) :
    let x := BitVec.ofNat 64 a
    let y := x - BitVec.ofNat 64 b
    (borrow x y + 18446744073709551615#64) &&& y = BitVec.ofNat 64 (a-b) := by
  simp only [borrow,BitVec.ult_iff_toNat_lt,BitVec.toNat_sub,BitVec.toNat_ofNat]
  split
  · rw [show (1 : Word) + 18446744073709551615#64 = 0#64 from rfl,BitVec.zero_and,
      show a-b=0 by omega]
  · rw [show (0 : Word) + 18446744073709551615#64 = BitVec.allOnes 64 from rfl,
      BitVec.allOnes_and,BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

theorem smallW {l : ℕ} (hl : l < 4) : w l - 1 ≤ 65 := by interval_cases l <;> decide

structure ReadRank (s : MachineState) (l n t r : ℕ) : Prop where
  pc : s.pc = 0x5624
  tab : PrefixRow s l n
  ptr : s.getReg .x10 = rowPtr l n
  cap : s.getReg .x29 = BitVec.ofNat 64 (w l - 1)
  sum : s.getReg .x17 = BitVec.ofNat 64 t
  lo : s.getReg .x11 = lo64 r
  hi : s.getReg .x12 = hi64 r

def needRegs : List Reg := [.x9,.x11,.x12,.x18,.x19,.x20,.x21]

structure NeedReady (s v : MachineState) (l n t r : ℕ) : Prop where
  pc : v.pc = if t - (w l - 1) < t then 0x5658 else 0x55c8
  left : v.getReg .x9 = BitVec.ofNat 64 (t - (w l - 1))
  lo : v.getReg .x11 = lo64 (need l n t r)
  hi : v.getReg .x12 = hi64 (need l n t r)
  regs : RegsPreserved needRegs s v
  mem : v.mem = s.mem

theorem need_steps {s : MachineState} {l n t r : ℕ} (h : ReadRank s l n t r)
    (hl : l < 4) (hn : n < L l) (ht : t ≤ V l) (hr : r < coef (w l) (n+1) t) :
    ∃ v, Steps signImage s 13 13 v ∧ NeedReady s v l n t r := by
  have ha := loadable hl hn ht
  have ho : makeNeedRun.res.obligs s := by
    simp only [Result.obligs,makeNeedRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h.sum,h.ptr,show (4#64).toNat % 64 = 4 by rfl,row_address,
      show 0#64 = (0 : Word) by rfl,add_zero,ha.1,ha.2.1,and_self]
  have hh := symRun_reloc makeNeedRun rfl makeNeed_at s h.pc ho
  rw [window hl hn ht] at hr
  have hn' : need l n t r < 2^128 := (Nat.sub_le _ _).trans_lt (fits hl hn ht)
  obtain ⟨lo,hi⟩ := diff128 (show r + need l n t r = pref l n (t+1) by unfold need;omega) hn'
  have ht' := ht.trans (smallV hl)
  have hd := clamp_sub ht' (smallW hl)
  simp only [borrow] at hd hi
  refine ⟨_,hh,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,makeNeedRun.res,E.eval,
    RegFile.get,BinOp.eval,CmpOp.eval,h.ptr,h.sum,h.lo,h.hi,h.cap,
    show (4#64).toNat % 64 = 4 by rfl,row_address,(h.tab t ht).1,(h.tab t ht).2,lo,hi,hd]
  simp only [Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,
    bv_ofNat_toNat_of_lt (by omega : t - (w l - 1) < 2^64),
    bv_ofNat_toNat_of_lt (by omega : t < 2^64)]
  split_ifs <;> rfl

theorem run_right {s : MachineState} (hp : s.pc = 0x5658) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x5668 ∧ u.getReg .x18 = s.getReg .x17 ∧
      RegsPreserved [.x18] s u ∧ u.mem = s.mem := by
  have hh := symRun_reloc startRightRun rfl startRight_at s hp (by trivial)
  obtain ⟨v,hv,pv,rv,gv,mv⟩ : ∃ v, Steps signImage s 1 1 v ∧ v.pc = 0x565c ∧
      v.getReg .x18 = s.getReg .x17 ∧ RegsPreserved [.x18] s v ∧ v.mem = s.mem :=
    ⟨_,hh,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩
  have hf : fetch signImage v = some (.base (.JAL .x0 12)) := by unfold fetch;rw [pv];rfl
  have hj : Steps signImage v 1 1 (execInstrBr v (.JAL .x0 12)) :=
    Steps.step hf rfl (.refl _)
  have hs : Steps signImage v 1 1 (v.setPC 0x5668) := by
    simp only [execInstrBr,pv] at hj; exact hj
  exact ⟨_,hv.trans hs,rfl,rv,gv,mv⟩

structure Selected (s u : MachineState) (l n t r i : ℕ) : Prop where
  pc : u.pc = 0x55c8
  index : u.getReg .x9 = BitVec.ofNat 64 i
  lo : u.getReg .x11 = lo64 (need l n t r)
  hi : u.getReg .x12 = hi64 (need l n t r)
  lower : t - (w l - 1) ≤ i
  upper : i ≤ t
  bracket : Bracket l n (need l n t r) i i
  regs : RegsPreserved needRegs s u
  mem : u.mem = s.mem

/-- Up to 66 choices give at most seven binary search iterations.
The initial equality branch skips the loop entirely. -/
theorem find_digit {s : MachineState} {l n t r : ℕ} (h : ReadRank s l n t r)
    (hl : l < 4) (hn : n < L l) (ht : t ≤ V l) (hr : r < coef (w l) (n+1) t) :
    ∃ u k i, Steps signImage s k k u ∧ k ≤ 99 ∧ Selected s u l n t r i := by
  obtain ⟨v,hv,cv⟩ := need_steps h hl hn ht hr
  have hB := initial_bracket hl hn ht hr
  have hp := cv.pc
  split at hp
  · rename_i he
    obtain ⟨u,hu,pu,ru,gu,mu⟩ := run_right hp
    have hg : RegsPreserved needRegs s u := cv.regs.trans gu (fun _ => id) (by simp [needRegs])
    have hm := mu.trans cv.mem
    have h' : Search u l n (need l n t r) (t-(w l - 1)) t :=
      ⟨pu,h.tab.keep hl hn (fun x _ => congrFun hm x),(hg _ (by decide)).trans h.ptr,
        (gu _ (by decide)).trans cv.left,ru.trans ((cv.regs _ (by decide)).trans h.sum),
        (gu _ (by decide)).trans cv.lo,(gu _ (by decide)).trans cv.hi⟩
    have ht' : need l n t r < 2^128 := (Nat.sub_le _ _).trans_lt (fits hl hn ht)
    obtain ⟨y,k,i,hy,hk,cy⟩ := binary_steps hl hn ht' 7 h' he ht hB (by have := smallW hl;omega)
    refine ⟨_,_,i,(hv.trans hu).trans hy,by omega,cy.pc,cy.index,
      (cy.regs _ (by decide)).trans h'.lo,(cy.regs _ (by decide)).trans h'.hi,cy.lower,
      cy.upper,cy.bracket,hg.trans cy.regs (fun _ => id) ?_,cy.mem.trans hm⟩
    simp [needRegs,searchRegs]
  · rename_i he
    have he' : t - (w l - 1) = t := by omega
    rw [he'] at hB
    exact ⟨v,13,t,hv,by decide,hp,by rw [cv.left,he'],cv.lo,cv.hi,he'.le,le_rfl,
      hB,cv.regs,cv.mem⟩



end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 12 instructions, 12 ordinary cycles. -/
def storeDigitCode : List (BitVec 32) := [
  0x00449913#32, 0x01250933#32, 0x00093983#32, 0x00893903#32, 0x409888b3#32,
  0x00b9ba33#32, 0x40c90633#32, 0x41460633#32, 0x40b985b3#32, 0x003e1913#32,
  0x01238933#32, 0x01193023#32]

shrincs_block storeDigitRun := symRun {noAlias := true} storeDigitCode 0x1000#64 12

theorem storeDigit_at : CodeAt signImage 0x55c8#64 storeDigitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def bumpDigitCode : List (BitVec 32) := [
  0x01d8c8b3#32, 0x0018b893#32, 0x01130333#32, 0x001e0e13#32, 0x010e38b3#32,
  0x411008b3#32, 0x01e8f8b3#32, 0x00489893#32, 0x01150533#32, 0x00048893#32,
  0x09fe0263#32]

shrincs_block bumpDigitRun := symRun {noAlias := true} bumpDigitCode 0x1000#64 11

theorem bumpDigit_at : CodeAt signImage 0x55f8#64 bumpDigitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def digsBase : Word := 1887312
def digs (j : ℕ) := cell digsBase j

theorem digs_room : room digsBase 22 := by unfold room; decide

theorem digs_address (j : ℕ) : digsBase + (BitVec.ofNat 64 j <<< 3) = digs j := by
  unfold digs cell
  congr 1
  rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,show 2^3=8 by rfl,Nat.mul_comm 8 j,Nat.mod_mul_mod]

theorem digs_nat {j : ℕ} (hj : j ≤ 22) : (digs j).toNat = 1887312 + 8*j :=
  cell_nat digs_room hj

theorem smallL {l : ℕ} (hl : l < 4) : 20 ≤ L l ∧ L l ≤ 22 := by interval_cases l <;> decide

structure Counters (s : MachineState) (l j f : ℕ) : Prop where
  full : s.getReg .x6 = BitVec.ofNat 64 f
  base : s.getReg .x7 = digsBase
  index : s.getReg .x28 = BitVec.ofNat 64 j
  len : s.getReg .x16 = BitVec.ofNat 64 (L l)
  cap : s.getReg .x29 = BitVec.ofNat 64 (w l - 1)
  stride : s.getReg .x30 = ~~~(BitVec.ofNat 64 (V l))
  stop : s.getReg .x31 = BitVec.ofNat 64 (L l)

theorem Counters.keep {s u : MachineState} {l j f : ℕ} (h : Counters s l j f)
    (hg : RegsPreserved (.x17 :: needRegs) s u) : Counters u l j f :=
  ⟨(hg _ (by decide)).trans h.full,(hg _ (by decide)).trans h.base,
    (hg _ (by decide)).trans h.index,(hg _ (by decide)).trans h.len,
    (hg _ (by decide)).trans h.cap,(hg _ (by decide)).trans h.stride,
    (hg _ (by decide)).trans h.stop⟩

structure Stored (s u : MachineState) (j i d q : ℕ) : Prop where
  pc : u.pc = 0x55f8
  next : u.getReg .x9 = BitVec.ofNat 64 i
  lo : u.getReg .x11 = lo64 q
  hi : u.getReg .x12 = hi64 q
  digit : u.getReg .x17 = BitVec.ofNat 64 d
  regs : RegsPreserved (.x17 :: needRegs) s u
  mem : ∀ a, u.getMem a = if a = digs j then BitVec.ofNat 64 d else s.getMem a

theorem store_digit {s v : MachineState} {l n t r i j f : ℕ} (h : ReadRank s l n t r)
    (hc : Counters s l j f) (hv : Selected s v l n t r i)
    (hl : l < 4) (hn : n < L l) (ht : t ≤ V l) (hj : j < L l) :
    ∃ u, Steps signImage v 12 12 u ∧ Stored s u j i (t-i) (pref l n (i+1) - need l n t r) := by
  have hi := hv.upper.trans ht
  have ha := loadable hl hn hi
  have hj' := hj.trans_le (smallL hl).2
  have hp := (hv.regs _ (by decide : Reg.x10 ∉ needRegs)).trans h.ptr
  have hb := (hv.regs _ (by decide : Reg.x7 ∉ needRegs)).trans hc.base
  have hx := (hv.regs _ (by decide : Reg.x28 ∉ needRegs)).trans hc.index
  have hs := (hv.regs _ (by decide : Reg.x17 ∉ needRegs)).trans h.sum
  have ho : storeDigitRun.res.obligs v := by
    simp only [Result.obligs,storeDigitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,hv.index,hp,hb,hx,show (4#64).toNat % 64 = 4 by rfl,row_address,
      show (3#64).toNat % 64 = 3 by rfl,digs_address,show 0#64 = (0 : Word) by rfl,add_zero]
    repeat' first | constructor | exact ha.1 | exact ha.2.1 | exact cell_valid digs_room hj'
  have hh := symRun_reloc storeDigitRun rfl storeDigit_at v hv.pc ho
  have memEq (a : Word) : v.getMem a = s.getMem a := congrFun hv.mem a
  have hv₀ := (memEq _).trans (h.tab _ hi).1
  have hv₁ := (memEq _).trans (h.tab _ hi).2
  have hq : pref l n (i+1) - need l n t r < 2^128 := (Nat.sub_le _ _).trans_lt (fits hl hn hi)
  obtain ⟨lo,high⟩ := diff128 (Nat.add_sub_of_le hv.bracket.right_ge) hq
  unfold borrow at high
  have he := bv_ofNat_sub hv.upper ((ht.trans (smallV hl)).trans_lt (by decide))
  refine ⟨_,hh,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [SymState.toState_getReg,storeDigitRun.res,RegFile.get,E.eval,hv.index]
  · simp only [SymState.toState_getReg,storeDigitRun.res,RegFile.get,E.eval,BinOp.eval,
      hv.index,hp,hv.lo,show (4#64).toNat % 64 = 4 by rfl,row_address,hv₀,lo]
  · simp only [SymState.toState_getReg,storeDigitRun.res,RegFile.get,E.eval,BinOp.eval,
      hv.index,hp,hv.lo,hv.hi,show (4#64).toNat % 64 = 4 by rfl,row_address,hv₀,hv₁,high]
  · simp only [SymState.toState_getReg,storeDigitRun.res,RegFile.get,E.eval,BinOp.eval,
      hv.index,hs,he]
  · exact hv.regs.trans (SymState.regsPreserved (clob := .x17 :: needRegs) rfl v _)
      (fun r hr => List.mem_cons_of_mem _ hr) (fun _ => id)
  · intro a
    simp only [SymState.toState_getMem,storeDigitRun.res,memEval,Addr.eval,E.eval,
      BinOp.eval,hv.index,hb,hx,hs,he,show (3#64).toNat % 64 = 3 by rfl,digs_address,
      show 0#64 = (0 : Word) by rfl,add_zero]
    rw [memEq]

theorem prev_row (l n : ℕ) :
    rowPtr l (n+1) + ((~~~(BitVec.ofNat 64 (V l))) <<< 4) = rowPtr l n := by
  have e : (~~~(BitVec.ofNat 64 (V l))) <<< 4 =
      -BitVec.ofNat 64 (16*(V l + 1)) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.not_eq_neg_add,
      show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 by rfl,
      show 1#64 = BitVec.ofNat 64 1 by rfl,← neg_add',neg_mul,
      bv_ofNat_add,BitVec.ofNat_mul_ofNat,Nat.mul_comm]
  rw [e,← sub_eq_add_neg,sub_eq_iff_eq_add,rowPtr,rowPtr,bv_ofNat_add]
  congr 1
  ring

theorem row_update {l j n : ℕ} (hl : l < 4) (hj : j + (n+1) = L l) :
    let k := BitVec.ofNat 64 (j+1)
    let x := (0 : Word) - (if k.ult (BitVec.ofNat 64 (L l)) then 1 else 0)
    rowPtr l n + ((x &&& ~~~(BitVec.ofNat 64 (V l))) <<< 4) = rowPtr l (n-1) := by
  have := smallL hl
  simp only [BitVec.ult_iff_toNat_lt,bv_ofNat_toNat_of_lt (by omega : j+1 < 2^64),
    bv_ofNat_toNat_of_lt (by omega : L l < 2^64)]
  cases n with
  | zero =>
    rw [if_neg (by omega),sub_self,show (0 : Word) = 0#64 by rfl,BitVec.zero_and,
      show 0#64 <<< 4 = (0 : Word) by rfl,add_zero]
  | succ n =>
    rw [if_pos (by omega),show (0 : Word)-1 = BitVec.allOnes 64 by rfl,BitVec.allOnes_and]
    exact prev_row l n

def hit (l d : ℕ) := if d = w l - 1 then 1 else 0

theorem full_count {l d : ℕ} (hl : l < 4) (hd : d < w l) (f : ℕ) :
    BitVec.ofNat 64 f + (if (BitVec.ofNat 64 d ^^^ BitVec.ofNat 64 (w l-1)).ult 1#64
       then 1 else 0) = BitVec.ofNat 64 (f + hit l d) := by
  have hh (x : Word) : x.ult 1#64 = true ↔ x = 0#64 := by
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_eq,show (1#64).toNat = 1 by rfl,
      show (0#64).toNat = 0 by rfl];omega
  have := smallW hl
  simp only [hh,BitVec.xor_eq_zero_iff,BitVec.toNat_eq (x := BitVec.ofNat 64 d),
    bv_ofNat_toNat_of_lt (by omega : d < 2^64),bv_ofNat_toNat_of_lt (by omega : w l - 1 < 2^64),
    hit,BitVec.ofNat_add]
  split <;> rfl

def digitRegs : List Reg := .x6 :: .x28 :: .x10 :: .x17 :: needRegs

structure Position (s : MachineState) (l n t r : ℕ) : Prop where
  pc : s.pc = if n = 0 then 0x56a4 else 0x5624
  ptr : s.getReg .x10 = rowPtr l (n-1)
  sum : s.getReg .x17 = BitVec.ofNat 64 t
  lo : s.getReg .x11 = lo64 r
  hi : s.getReg .x12 = hi64 r
  last : n = 0 → s.getReg .x9 = BitVec.ofNat 64 t

structure NextDigit (s u : MachineState) (l j n i d q f : ℕ) : Prop where
  pos : Position u l n i q
  cnt : Counters u l (j+1) (f+hit l d)
  regs : RegsPreserved digitRegs s u
  mem : ∀ a, u.getMem a = if a = digs j then BitVec.ofNat 64 d else s.getMem a

def incRegs : List Reg := [.x6,.x28,.x17,.x10]

theorem bump_digit {s v : MachineState} {l n t r j i d q f : ℕ} (h : ReadRank s l n t r)
    (hc : Counters s l j f) (hv : Stored s v j i d q) (hl : l < 4)
    (hj : j+(n+1) = L l) (hd : d < w l) :
    ∃ u, Steps signImage v 11 11 u ∧ NextDigit s u l j n i d q f := by
  have hh := symRun_reloc bumpDigitRun rfl bumpDigit_at v hv.pc (by trivial)
  have cv := hc.keep hv.regs
  have ptr := (hv.regs _ (by decide : Reg.x10 ∉ .x17 :: needRegs)).trans h.ptr
  have hL := smallL hl
  obtain ⟨u,hu,pu,su,fu,ju,tu,gu,mu⟩ : ∃ u, Steps signImage v 11 11 u ∧
      u.pc = (if n = 0 then 0x56a4 else 0x5624) ∧
      u.getReg .x17 = BitVec.ofNat 64 i ∧ u.getReg .x6 = BitVec.ofNat 64 (f+hit l d) ∧
      u.getReg .x28 = BitVec.ofNat 64 (j+1) ∧ u.getReg .x10 = rowPtr l (n-1) ∧
      RegsPreserved incRegs v u ∧ u.mem = v.mem := by
    refine ⟨_,hh,?_,?_,?_,?_,?_,SymState.regsPreserved rfl v _,rfl⟩
    all_goals simp only [SymState.toState_pc,SymState.toState_getReg,bumpDigitRun.res,
      RegFile.get,E.eval,BinOp.eval,CmpOp.eval,cv.index,cv.full,cv.len,cv.stop,cv.cap,
      cv.stride,hv.digit,hv.next,ptr,bv_ofNat_add,beq_iff_eq,
      show (4#64).toNat % 64 = 4 by rfl]
    · simp only [BitVec.toNat_eq (x := BitVec.ofNat 64 (j+1)),bv_ofNat_toNat_of_lt (by omega : j+1 < 2^64),
        bv_ofNat_toNat_of_lt (by omega : L l < 2^64),show j+1 = L l ↔ n = 0 by omega]
      split <;> rfl
    · exact full_count hl hd f
    · exact row_update hl hj
  refine ⟨u,hu,⟨pu,tu,su,(gu _ (by decide)).trans hv.lo,(gu _ (by decide)).trans hv.hi,
      fun _ => (gu _ (by decide)).trans hv.next⟩,
    ⟨fu,(gu _ (by decide)).trans cv.base,ju,(gu _ (by decide)).trans cv.len,
      (gu _ (by decide)).trans cv.cap,(gu _ (by decide)).trans cv.stride,
      (gu _ (by decide)).trans cv.stop⟩,hv.regs.trans gu ?_ ?_,fun a => (congrFun mu a).trans (hv.mem a)⟩
  · intro r hr;exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · simp [incRegs,digitRegs]

def HasRows (s : MachineState) (l : ℕ) : Prop := ∀ n < L l, PrefixRow s l n

theorem HasRows.after {s u : MachineState} {l j n i d q f : ℕ}
    (h : HasRows s l) (hl : l < 4) (hj : j < L l) (hu : NextDigit s u l j n i d q f) :
    HasRows u l := by
  intro k hk
  apply (h k hk).keep hl hk
  intro a ha
  rw [hu.mem,if_neg]
  intro he
  rw [he,digs_nat (hj.trans_le (smallL hl).2).le] at ha
  have := smallL hl
  omega

structure Emitted (s u : MachineState) (l j f n t : ℕ) (ds : List ℕ) : Prop where
  pc : u.pc = 0x56a4
  zero : u.getReg .x9 = 0
  full : u.getReg .x6 = BitVec.ofNat 64 (f + ds.count (w l - 1))
  len : ds.length = n
  sum : ds.sum = t
  digits : ∀ d ∈ ds, d < w l
  data : ∀ k < n, u.getMem (digs (j+k)) = BitVec.ofNat 64 (ds.getD k 0)
  regs : RegsPreserved digitRegs s u
  mem : ∀ a, (∀ k < n, a ≠ digs (j+k)) → u.getMem a = s.getMem a

theorem Emitted.cons {s u v : MachineState} {l j f n t i d q : ℕ} {ds : List ℕ}
    (hv : Emitted u v l (j+1) (f + hit l d) n i ds) (hl : l < 4)
    (hj : j+(n+1) = L l) (hd : d < w l) (ht : d+i=t) (hu : NextDigit s u l j n i d q f) :
    Emitted s v l j f (n+1) t (d::ds) := by
  have := smallL hl
  refine ⟨hv.pc,hv.zero,?_,by rw [List.length_cons,hv.len],by rw [List.sum_cons,hv.sum,ht],
    ?_,?_,hu.regs.trans hv.regs (fun _ => id) (fun _ => id),?_⟩
  · rw [hv.full,List.count_cons]
    simp only [hit,beq_iff_eq]
    congr 1;omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hd
    · exact hv.digits x h
  · intro k hk
    cases k with
    | zero =>
      have hne (k : ℕ) (hk : k < n) : digs j ≠ digs (j+1+k) :=
        cell_ne digs_room (by omega) (by omega) (by omega)
      rw [Nat.add_zero,hv.mem _ hne,hu.mem,if_pos rfl,List.getD_cons_zero]
    | succ k =>
      rw [show j+(k+1) = j+1+k by omega,List.getD_cons_succ]
      exact hv.data k (by omega)
  · intro a ha
    have he (k : ℕ) (hk : k < n) : a ≠ digs (j+1+k) := by
      rw [show j+1+k = j+(k+1) by omega];exact ha _ (by omega)
    rw [hv.mem _ he,hu.mem,if_neg (show a ≠ digs j from ha 0 (by omega))]

theorem digit_loop {l : ℕ} (hl : l < 4) (n : ℕ) {s : MachineState} {j f t r : ℕ}
    (h : Position s l n t r) (hc : Counters s l j f) (hs : HasRows s l) (hj : j+n=L l)
    (ht : t ≤ V l) (hr : r < coef (w l) n t) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 122*n ∧
      Emitted s u l j f n t (HT.unrank (w l) n t r) := by
  induction n generalizing s j f t r with
  | zero =>
    obtain ⟨rfl,rfl⟩ := done_spec hl ht hr
    rw [HT.unrank]
    exact ⟨s,0,.refl _,le_rfl,by simpa using h.pc,h.last rfl,
      by simpa using hc.full,rfl,rfl,by simp,by simp,.refl _ _,fun _ _ => rfl⟩
  | succ n ih =>
    have hn : n < L l := by omega
    have hh : ReadRank s l n t r :=
      ⟨by simpa using h.pc,hs _ hn,h.ptr,hc.cap,h.sum,h.lo,h.hi⟩
    obtain ⟨v,k,i,hv,hk,cv⟩ := find_digit hh hl hn ht hr
    obtain ⟨he,hq,hd⟩ := digit_spec hl hn ht hr cv.lower cv.upper cv.bracket
    obtain ⟨a,ha,ca⟩ := store_digit hh hc cv hl hn ht (by omega)
    obtain ⟨b,hb,cb⟩ := bump_digit hh hc ca hl hj hd
    obtain ⟨u,m,hu,hm,cu⟩ := ih cb.pos cb.cnt (hs.after hl (by omega) cb) (by omega)
      (cv.upper.trans ht) hq
    rw [he]
    exact ⟨_,_,((hv.trans ha).trans hb).trans hu,by omega,
      cu.cons hl hj hd (Nat.sub_add_cancel cv.upper) cb⟩

theorem word_loop {s : MachineState} {l r : ℕ} (hl : l < 4) (hr : r < NX l)
    (h : Position s l (L l) (V l) r) (hc : Counters s l 0 0) (hs : HasRows s l) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 2684 ∧
      Emitted s u l 0 0 (L l) (V l) (wordDigits l r) := by
  obtain ⟨u,k,hu,hk,cu⟩ := digit_loop hl (L l) h hc hs (Nat.zero_add _) le_rfl (origin_rank hl hr)
  exact ⟨_,_,hu,by have := smallL hl;omega,cu⟩

theorem Emitted.valid {s u : MachineState} {l : ℕ} {ds : List ℕ}
    (h : Emitted s u l 0 0 (L l) (V l) ds) :
    HT.validDigits l ds = (decide (ds.count (w l - 1) ≤ 2) && foldedOK l ds) := by
  have ha : ds.all (fun d => decide (d < w l)) = true :=
    List.all_eq_true.mpr (fun d hd => decide_eq_true (h.digits d hd))
  simp only [HT.validDigits,h.len,h.sum,beq_self_eq_true,ha,Bool.true_and,foldedOK]

theorem Emitted.keep {s u : MachineState} {l : ℕ} {ds : List ℕ}
    (h : Emitted s u l 0 0 (L l) (V l) ds) (hl : l < 4)
    (a : Word) (ha : a.toNat < 1887312 ∨ 1887488 ≤ a.toNat) :
    u.getMem a = s.getMem a := by
  apply h.mem
  intro k hk he
  have := smallL hl
  rw [he,digs_nat (by omega)] at ha
  omega

theorem Emitted.get {s u : MachineState} {l : ℕ} {ds : List ℕ}
    (h : Emitted s u l 0 0 (L l) (V l) ds) (hl : l < 4) {k : ℕ} (hk : k < L l) :
    (u.getMem (digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l := by
  have hd : ds.getD k 0 < w l := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [h.len];exact hk)]
    exact h.digits _ (List.getElem_mem _)
  have hg := h.data k hk
  rw [Nat.zero_add] at hg
  exact ⟨by rw [hg,bv_ofNat_toNat_of_lt (by have := smallW hl;omega)],hd⟩


end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {base : Word}
def outsideStack (base a : Word) := a.toNat < base.toNat ∨ base.toNat + 64 ≤ a.toNat
structure RankSaved (s u : MachineState) (base : Word) : Prop where
  r1 : u.getMem (base+56#64) = s.getReg .x1
  r8 : u.getMem (base+48#64) = s.getReg .x8
  r9 : u.getMem (base+40#64) = s.getReg .x9
  r18 : u.getMem (base+32#64) = s.getReg .x18
  r19 : u.getMem (base+24#64) = s.getReg .x19
  r20 : u.getMem (base+16#64) = s.getReg .x20
  r21 : u.getMem (base+8#64) = s.getReg .x21

structure EndRegs (s : MachineState) (base : Word) (l : ℕ) : Prop where
  sp : s.getReg .x2 = base
  addr : s.getReg .x7 = digsBase
  first : s.getReg .x5 = BitVec.ofNat 64 (L l-3)
  second : s.getReg .x14 = BitVec.ofNat 64 (L l-2)
  third : s.getReg .x13 = BitVec.ofNat 64 (L l-1)
  m : s.getReg .x15 = BitVec.ofNat 64 (fM l)

def insideRegs : List Reg := [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,
  .x17,.x18,.x19,.x20,.x21,.x28,.x29,.x30,.x31]

structure Unpacked (s u : MachineState) (base : Word) (l : ℕ) (ds : List ℕ) : Prop where
  regs : RegsPreserved insideRegs s u
  saved : RankSaved s u base
  mem : ∀ a, outsideStack base a → (a.toNat < 1887312 ∨ 1887488 ≤ a.toNat) → u.getMem a = s.getMem a
  read : ∀ k < L l, (u.getMem (digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l
  len : ds.length = L l
  valid : HT.validDigits l ds = (decide (ds.count (w l - 1) ≤ 2) && foldedOK l ds)

structure AtTests (s u : MachineState) (base : Word) (l : ℕ) (ds : List ℕ) : Prop extends Unpacked s u base l ds where
  pc : u.pc = 0x56a4
  done : u.getReg .x9 = 0
  full : u.getReg .x6 = BitVec.ofNat 64 (ds.count (w l - 1))
  endRegs : EndRegs u base l

/-- 2 instructions, 2 ordinary cycles. -/
def atZeroCode : List (BitVec 32) := [
  0x00000513#32, 0x04049c63#32]

shrincs_block atZeroRun := symRun {noAlias := true} atZeroCode 0x1000#64 2

theorem atZero_at : CodeAt signImage 0x56a4#64 atZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def atFullCode : List (BitVec 32) := [
  0x00300593#32, 0x04b37863#32]

shrincs_block atFullRun := symRun {noAlias := true} atFullCode 0x1000#64 2

theorem atFull_at : CodeAt signImage 0x56ac#64 atFullCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def getTripleCode : List (BitVec 32) := [
  0x00329293#32, 0x005382b3#32, 0x0002b583#32, 0x00371713#32, 0x00e38733#32,
  0x00073603#32, 0x00369693#32, 0x00d386b3#32, 0x0006b683#32, 0x00200513#32,
  0xffd78713#32]

shrincs_block getTripleRun := symRun {noAlias := true} getTripleCode 0x1000#64 11

theorem getTriple_at : CodeAt signImage 0x56b4#64 getTripleCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def foldNoCode : List (BitVec 32) := [
  0x00000513#32]

shrincs_block foldNoRun := symRun {noAlias := true} foldNoCode 0x1000#64 1

theorem foldNo_at : CodeAt signImage 0x56fc#64 foldNoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def foldFiveCode : List (BitVec 32) := [
  0x00500513#32]

shrincs_block foldFiveRun := symRun {noAlias := true} foldFiveCode 0x1000#64 1

theorem foldFive_at : CodeAt signImage 0x56f0#64 foldFiveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def foldYesCode : List (BitVec 32) := [
  0xffa78813#32, 0x00100513#32]

shrincs_block foldYesRun := symRun {noAlias := true} foldYesCode 0x1000#64 2

theorem foldYes_at : CodeAt signImage 0x5724#64 foldYesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def foldBitCode : List (BitVec 32) := [
  0x00f5b533#32, 0x00154513#32, 0xfc5ff06f#32]

shrincs_block foldBitRun := symRun {noAlias := true} foldBitCode 0x1000#64 3

theorem foldBit_at : CodeAt signImage 0x5734#64 foldBitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def popDigitsCode : List (BitVec 32) := [
  0x03813083#32, 0x03013403#32, 0x02813483#32, 0x02013903#32, 0x01813983#32,
  0x01013a03#32, 0x00813a83#32, 0x04010113#32]

shrincs_block popDigitsRun := symRun {noAlias := true} popDigitsCode 0x1000#64 8

theorem popDigits_at : CodeAt signImage 0x5700#64 popDigitsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem branch_only (s : MachineState) (pc : Word) (i : Instr)
    (hf : fetch signImage (initialMachine.setPC pc) = some (.base i))
    (ho : ordinaryStep (s.setPC pc) (.base i) = some (execInstrBr (s.setPC pc) i))
    (hc : instructionCycles (.base i) = 1) :
    Steps signImage (s.setPC pc) 1 1 (execInstrBr (s.setPC pc) i) :=
  (Steps.step (s := s.setPC pc) hf ho (.refl _)).of_eq rfl (by rw [hc])


structure Triple (s : MachineState) (m x y z : ℕ) : Prop where
  a : (s.getReg .x11).toNat = x
  b : (s.getReg .x12).toNat = y
  c : (s.getReg .x13).toNat = z
  bound : (s.getReg .x14).toNat = m-3
  dim : (s.getReg .x15).toNat = m
  min : 6 ≤ m

def resultWord (ok : Bool) : Word := if ok then 1 else 0
def foldRegs : List Reg := [.x10,.x16]

def TestRun (s : MachineState) (b : Bool) (limit : ℕ) : Prop :=
  ∃ u k, Steps signImage s k k u ∧ k ≤ limit ∧ u.pc = 0x5700 ∧
    u.getReg .x10 = resultWord b ∧ RegsPreserved foldRegs s u ∧ u.mem = s.mem

theorem TestRun.pre {s u : MachineState} {b : Bool} {n k m : ℕ} (h : TestRun u b n)
    (hu : Steps signImage s k k u) (hk : k+n ≤ m) (hg : RegsPreserved foldRegs s u)
    (hm : u.mem = s.mem) : TestRun s b m := by
  obtain ⟨v,i,hv,hi,pv,rv,gv,mv⟩ := h
  exact ⟨v,_,hu.trans hv,by omega,pv,rv,hg.trans gv (fun _ => id) (fun _ => id),mv.trans hm⟩

theorem TestRun.jump {s : MachineState} {p q : Word} {b : Bool} {n k m : ℕ}
    (h : TestRun (s.setPC q) b n) (hu : Steps signImage (s.setPC p) k k (s.setPC q))
    (hk : k+n ≤ m) : TestRun (s.setPC p) b m :=
  h.pre hu hk (fun _ _ => rfl) rfl

theorem fold_no (s : MachineState) : TestRun (s.setPC 0x56fc) false 1 := by
  have hh := symRun_reloc foldNoRun rfl foldNo_at (s.setPC 0x56fc) rfl (by trivial)
  exact ⟨_,_,hh,by decide,rfl,rfl,SymState.regsPreserved rfl _ _,rfl⟩

theorem Triple.keep {s u : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (g : RegsPreserved foldRegs s u) : Triple u m x y z := by
  refine ⟨?_,?_,?_,?_,?_,h.min⟩ <;> rw [g _ (by decide)]
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.bound
  · exact h.dim

theorem fold_bit {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z) :
    TestRun (s.setPC 0x5734) (decide (m ≤ x)) 3 := by
  have hh := symRun_reloc foldBitRun rfl foldBit_at (s.setPC 0x5734) rfl (by trivial)
  refine ⟨_,_,hh,by decide,rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [SymState.toState_getReg,foldBitRun.res,RegFile.get,E.eval,BinOp.eval,
    MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.a,h.dim,resultWord,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem at_one (s : MachineState) (h : s.getReg .x10 = 1) :
    TestRun (s.setPC 0x5700) true 0 :=
  ⟨_,0,.refl _,le_rfl,rfl,h,.refl _ _,rfl⟩

theorem finish_fold {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (ho : s.getReg .x10 = 1) (h₆ : (s.getReg .x16).toNat = m-6) :
    TestRun (s.setPC 0x572c) (decide (m-6 ≤ z) || decide (m-3 ≤ y) || decide (m ≤ x)) 5 := by
  have h₀ := branch_only s 0x572c (.BGEU .x13 .x16 8148) rfl rfl rfl
  have h₁ := branch_only s 0x5730 (.BGEU .x12 .x14 8144) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.b,h.c,
    h.bound,h₆] at h₀ h₁
  by_cases hz : m-6 ≤ z
  · rw [if_pos (by omega)] at h₀
    rw [show (s.setPC 0x572c).pc + signExtend13 8148 = 0x5700 by change (0x572c : Word) + _ = _;decide] at h₀
    simp only [decide_eq_true hz,Bool.true_or]
    exact (at_one s ho).jump h₀ (by decide)
  rw [if_neg (by omega)] at h₀
  simp only [decide_eq_false hz,Bool.false_or]
  by_cases hy : m-3 ≤ y
  · rw [if_pos (by omega)] at h₁
    rw [show (s.setPC 0x5730).pc + signExtend13 8144 = 0x5700 by change (0x5730 : Word) + _ = _;decide] at h₁
    simp only [decide_eq_true hy,Bool.true_or]
    exact (at_one s ho).jump (h₀.trans h₁) (by decide)
  rw [if_neg (by omega)] at h₁
  simp only [decide_eq_false hy,Bool.false_or]
  exact (fold_bit h).jump (h₀.trans h₁) (by decide)

theorem fold_third {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z) :
    TestRun (s.setPC 0x5724) (decide (m-6 ≤ z) || decide (m-3 ≤ y) || decide (m ≤ x)) 7 := by
  have hh := symRun_reloc foldYesRun rfl foldYes_at (s.setPC 0x5724) rfl (by trivial)
  have hv : ∃ v, Steps signImage (s.setPC 0x5724) 2 2 v ∧ v.pc = 0x572c ∧
      v.getReg .x10 = 1 ∧ v.getReg .x16 = s.getReg .x15 + 18446744073709551610#64 ∧
      RegsPreserved foldRegs (s.setPC 0x5724) v ∧ v.mem = s.mem :=
    ⟨_,hh,rfl,rfl,rfl,SymState.regsPreserved rfl _ _,rfl⟩
  obtain ⟨u,hu,pu,ou,vu,gu,mu⟩ := hv
  have hm : (u.getReg .x16).toNat = m-6 := by
    have := h.min
    have hb := (s.getReg .x15).isLt
    rw [h.dim] at hb
    rw [vu,BitVec.toNat_add,h.dim,show (18446744073709551610#64).toNat = 18446744073709551610 by rfl]
    omega
  have he := finish_fold (h.keep (show RegsPreserved foldRegs s u from gu)) ou hm
  rw [← pu,show u.setPC u.pc = u by rfl] at he
  exact he.pre hu (by decide) gu mu

def lastOK (m x y z : ℕ) := decide (m-6 ≤ z) || decide (m-3 ≤ y) || decide (m ≤ x)
def twoOK (m x y z : ℕ) :=
  (decide (3 ≤ y) || decide (6 ≤ x) || decide (m ≤ z)) && lastOK m x y z

theorem fold_tail {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (ha : s.getReg .x10 = 5) (hy : y < 3) :
    TestRun (s.setPC 0x56f4) (twoOK m x y z) 9 := by
  have h₀ := branch_only s 0x56f4 (.BLTU .x10 .x11 48) rfl rfl rfl
  have h₁ := branch_only s 0x56f8 (.BGEU .x13 .x15 44) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.a,h.c,ha,h.dim,
    show (5 : Word).toNat = 5 by rfl] at h₀ h₁
  simp only [twoOK,decide_eq_false (by omega : ¬3 ≤ y),Bool.false_or]
  by_cases hx : 6 ≤ x
  · rw [if_pos (by omega)] at h₀
    simp only [decide_eq_true hx,Bool.true_or,Bool.true_and]
    exact (fold_third h).jump h₀ (by decide)
  rw [if_neg (by omega)] at h₀
  simp only [decide_eq_false hx,Bool.false_or]
  by_cases hz : m ≤ z
  · rw [if_pos (by omega)] at h₁
    simp only [decide_eq_true hz,Bool.true_and]
    exact (fold_third h).jump (h₀.trans h₁) (by decide)
  rw [if_neg (by omega)] at h₁
  simp only [decide_eq_false hz,Bool.false_and]
  exact (fold_no s).jump (h₀.trans h₁) (by decide)

theorem fold_second {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (ha : s.getReg .x10 = 2) :
    TestRun (s.setPC 0x56ec) (twoOK m x y z) 11 := by
  have h₀ := branch_only s 0x56ec (.BLTU .x10 .x12 56) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.b,ha,
    show (2 : Word).toNat = 2 by rfl] at h₀
  by_cases hy : 3 ≤ y
  · rw [if_pos (by omega)] at h₀
    simp only [twoOK,decide_eq_true hy,Bool.true_or,Bool.true_and]
    exact (fold_third h).jump h₀ (by decide)
  rw [if_neg (by omega)] at h₀
  have hh := symRun_reloc foldFiveRun rfl foldFive_at (s.setPC 0x56f0) rfl (by trivial)
  have hv : ∃ v, Steps signImage (s.setPC 0x56f0) 1 1 v ∧ v.pc = 0x56f4 ∧
      v.getReg .x10 = 5 ∧ RegsPreserved foldRegs (s.setPC 0x56f0) v ∧ v.mem = s.mem :=
    ⟨_,hh,rfl,rfl,SymState.regsPreserved rfl _ _,rfl⟩
  obtain ⟨u,hu,pu,ou,gu,mu⟩ := hv
  have he := fold_tail (h.keep (show RegsPreserved foldRegs s u from gu)) ou (by omega)
  rw [← pu,show u.setPC u.pc = u by rfl] at he
  exact he.pre (h₀.trans hu) (by decide) gu mu

theorem fold_all {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (ha : s.getReg .x10 = 2) :
    TestRun (s.setPC 0x56e0) (!foldBad m x y z) 14 := by
  have h₀ := branch_only s 0x56e0 (.BLTU .x10 .x11 12) rfl rfl rfl
  have h₁ := branch_only s 0x56e4 (.BGEU .x13 .x14 8) rfl rfl rfl
  have h₂ := branch_only s 0x56e8 (.BLTU .x12 .x15 20) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.a,h.b,h.c,
    h.bound,h.dim,ha,show (2 : Word).toNat = 2 by rfl] at h₀ h₁ h₂
  simp only [foldBad,Bool.not_not,Bool.and_assoc]
  by_cases hx : 3 ≤ x
  · rw [if_pos (by omega)] at h₀
    simp only [decide_eq_true hx,Bool.true_or,Bool.true_and]
    exact (fold_second h ha).jump h₀ (by decide)
  rw [if_neg (by omega)] at h₀
  simp only [decide_eq_false hx,Bool.false_or]
  by_cases hz : m-3 ≤ z
  · rw [if_pos (by omega)] at h₁
    simp only [decide_eq_true hz,Bool.true_or,Bool.true_and]
    exact (fold_second h ha).jump (h₀.trans h₁) (by decide)
  rw [if_neg (by omega)] at h₁
  simp only [decide_eq_false hz,Bool.false_or]
  by_cases hy : m ≤ y
  · rw [if_neg (by omega)] at h₂
    simp only [decide_eq_true hy,Bool.true_and]
    exact (fold_second h ha).jump ((h₀.trans h₁).trans h₂) (by decide)
  rw [if_pos (by omega)] at h₂
  simp only [decide_eq_false hy,Bool.false_and]
  exact (fold_no s).jump ((h₀.trans h₁).trans h₂) (by decide)

def verdictRegs : List Reg := [.x5,.x10,.x11,.x12,.x13,.x14,.x16]

structure Tested (s u : MachineState) (b : Bool) : Prop where
  pc : u.pc = 0x5700
  value : u.getReg .x10 = resultWord b
  regs : RegsPreserved verdictRegs s u
  mem : u.mem = s.mem

def countPC (ds : List ℕ) (l : ℕ) : Word :=
  if ds.count (w l-1) ≤ 2 then 0x56b4 else 0x5700

theorem test_count {s u : MachineState} {l : ℕ} {ds : List ℕ} (h : AtTests s u base l ds)
    (hl : l < 4) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = countPC ds l ∧ v.getReg .x10 = 0 ∧
      RegsPreserved [.x10,.x11] u v ∧ v.mem = u.mem := by
  have hh := symRun_reloc atZeroRun rfl atZero_at u h.pc (by trivial)
  obtain ⟨t,ht,pt,ot,gt,mt⟩ : ∃ t, Steps signImage u 2 2 t ∧ t.pc = 0x56ac ∧
      t.getReg .x10 = 0 ∧ RegsPreserved [.x10] u t ∧ t.mem = u.mem := by
    refine ⟨_,hh,?_,rfl,SymState.regsPreserved rfl _ _,rfl⟩
    simp only [SymState.toState_pc,atZeroRun.res,E.eval,CmpOp.eval,h.done]
    rfl
  have hf := symRun_reloc atFullRun rfl atFull_at t pt (by trivial)
  obtain ⟨v,hv,pv,gv,mv⟩ : ∃ v, Steps signImage t 2 2 v ∧ v.pc = countPC ds l ∧
      RegsPreserved [.x11] t v ∧ v.mem = t.mem := by
    refine ⟨_,hf,?_,SymState.regsPreserved rfl _ _,rfl⟩
    have hcnt : ds.count (w l-1) ≤ L l := h.len ▸ List.count_le_length
    have hh' := (gt _ (by decide : Reg.x6 ∉ [.x10])).trans h.full
    have := smallL hl
    simp only [SymState.toState_pc,atFullRun.res,E.eval,CmpOp.eval,hh',
      Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,
      bv_ofNat_toNat_of_lt (by omega : ds.count (w l-1) < 2^64),
      show (3#64).toNat = 3 by rfl,countPC]
    split_ifs <;> first | rfl | omega
  exact ⟨_,ht.trans hv,pv,(gv _ (by decide)).trans ot,
    gt.trans gv (by simp) (by simp),mv.trans mt⟩

theorem read_triple {s u v : MachineState} {l : ℕ} {ds : List ℕ} (h : AtTests s u base l ds)
    (hl : l < 4) (hp : v.pc = 0x56b4) (hg : RegsPreserved [.x10,.x11] u v)
    (hm : v.mem = u.mem) :
    ∃ t, Steps signImage v 11 11 t ∧ t.pc = 0x56e0 ∧ t.getReg .x10 = 2 ∧
      Triple t (fM l) (ds.getD (L l-3) 0) (ds.getD (L l-3+1) 0) (ds.getD (L l-3+2) 0) ∧
      RegsPreserved verdictRegs v t ∧ t.mem = v.mem := by
  have en := h.endRegs
  have a := (hg _ (by decide : Reg.x5 ∉ [.x10,.x11])).trans en.first
  have b := (hg _ (by decide : Reg.x14 ∉ [.x10,.x11])).trans en.second
  have c := (hg _ (by decide : Reg.x13 ∉ [.x10,.x11])).trans en.third
  have d := (hg _ (by decide : Reg.x7 ∉ [.x10,.x11])).trans en.addr
  have m := (hg _ (by decide : Reg.x15 ∉ [.x10,.x11])).trans en.m
  have len := smallL hl
  have valid (i : ℕ) (hi : i < L l) : accessValid (digs i) 8 = true :=
    cell_valid digs_room (hi.trans_le len.2)
  have ho : getTripleRun.res.obligs v := by
    simp only [Result.obligs,getTripleRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,a,b,c,d,show (3#64).toNat % 64 = 3 by rfl,digs_address,
      show 0#64 = (0 : Word) by rfl,add_zero]
    repeat' first | constructor | exact valid _ (by omega)
  have hh := symRun_reloc getTripleRun rfl getTriple_at v hp ho
  have val (i : ℕ) (hi : i < L l) : (v.getMem (digs i)).toNat = ds.getD i 0 :=
    (congrArg BitVec.toNat (congrFun hm _)).trans (h.read i hi).1
  refine ⟨_,hh,rfl,rfl,⟨?_,?_,?_,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,BinOp.eval,
      a,d,show (3#64).toNat % 64 = 3 by rfl,digs_address]
    exact val _ (by omega)
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,BinOp.eval,
      b,d,show (3#64).toNat % 64 = 3 by rfl,digs_address]
    rw [show L l-3+1 = L l-2 by omega];exact val _ (by omega)
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,BinOp.eval,
      c,d,show (3#64).toNat % 64 = 3 by rfl,digs_address]
    rw [show L l-3+2 = L l-1 by omega];exact val _ (by omega)
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,BinOp.eval,m]
    interval_cases l <;> rfl
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,m]
    interval_cases l <;> rfl
  · interval_cases l <;> decide

theorem verdict {s u : MachineState} {l : ℕ} {ds : List ℕ} (h : AtTests s u base l ds)
    (hl : l < 4) : ∃ v k, Steps signImage u k k v ∧ k ≤ 29 ∧ Tested u v (HT.validDigits l ds) := by
  obtain ⟨v,hv,pv,ov,gv,mv⟩ := test_count h hl
  have gr : RegsPreserved verdictRegs u v := gv.mono (by simp [verdictRegs])
  rw [h.valid]
  unfold countPC at pv
  split at pv
  · rename_i he
    simp only [decide_eq_true he,Bool.true_and]
    obtain ⟨t,ht,pt,ot,ct,gt,mt⟩ := read_triple h hl pv gv mv
    have hh := fold_all ct ot
    rw [← pt,show t.setPC t.pc = t by rfl] at hh
    obtain ⟨z,k,hz,hk,pz,oz,gz,mz⟩ := hh
    exact ⟨_,_,(hv.trans ht).trans hz,by omega,pz,oz,
      (gr.trans gt (fun _ => id) (fun _ => id)).trans gz (fun _ => id)
        (by simp [foldRegs,verdictRegs]),mz.trans (mt.trans mv)⟩
  · rename_i he
    simp only [decide_eq_false he,Bool.false_and]
    exact ⟨v,4,hv,by decide,pv,ov,gr,mv⟩

theorem retDigit_at : CodeAt signImage 0x5720#64 [0x00008067#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def digitPopped (s : MachineState) := popDigitsRun.res.st.toState s 0x5720



end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 17 instructions, 17 ordinary cycles. -/
def paramsCode : List (BitVec 32) := [
  0x00351693#32, 0x00fff737#32, 0x0b870713#32, 0x00d70733#32, 0x00073803#32,
  0x00fff737#32, 0x15870713#32, 0x00d70733#32, 0x00073e83#32, 0x00fff737#32,
  0x07870713#32, 0x00d706b3#32, 0x0006b883#32, 0xffe80713#32, 0x00300793#32,
  0xfff80693#32, 0x00f51463#32]

shrincs_block paramsRun := symRun {noAlias := true} paramsCode 0x5508#64 17

theorem params_at : CodeAt signImage 0x5508#64 paramsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def tableOneCode : List (BitVec 32) := [
  0x00100513#32]

shrincs_block tableOneRun := symRun {noAlias := true} tableOneCode 0x554c#64 1

theorem tableOne_at : CodeAt signImage 0x554c#64 tableOneCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 30 instructions, 36 ordinary cycles. -/
def rankStackCode : List (BitVec 32) := [
  0xfc010113#32, 0x02113c23#32, 0x02813823#32, 0x02913423#32, 0x03213023#32,
  0x01313c23#32, 0x01413823#32, 0x01513423#32, 0x04010413#32, 0x00000313#32,
  0x00000e13#32, 0xffd80293#32, 0xfffe8e93#32, 0x00175793#32, 0x000283b7#32,
  0x1403839b#32, 0x02750533#32, 0x00aff3b7#32, 0xdb038393#32, 0x00a38533#32,
  0x00188393#32, 0x027683b3#32, 0x00439393#32, 0x00750533#32, 0xfff8cf13#32,
  0x00183f93#32, 0x01f80fb3#32, 0x001cd3b7#32, 0xc5038393#32, 0x0600006f#32]

shrincs_block rankStackRun := symRun {noAlias := true} rankStackCode 0x5550#64 30

theorem rankStack_at : CodeAt signImage 0x5550#64 rankStackCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def lengths (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 16773304#64
def widths (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 16773464#64
def sums (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 16773240#64

structure RankParams (s : MachineState) (l : ℕ) : Prop where
  len : s.getMem (lengths l) = BitVec.ofNat 64 (L l)
  width : s.getMem (widths l) = BitVec.ofNat 64 (w l)
  sum : s.getMem (sums l) = BitVec.ofNat 64 (V l)

theorem params_loaded {l : ℕ} (hl : l < 4) : RankParams Caller.signer.loaded l := by
  constructor
  · apply image_word .signer (17+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ signData.length;rw [signData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .signer (37+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ signData.length;rw [signData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .signer (9+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ signData.length;rw [signData_length];omega)
    interval_cases l <;> decide +kernel

structure Start (s : MachineState) (l r : ℕ) : Prop where
  pc : s.pc = 0x5508
  layer : s.getReg .x10 = BitVec.ofNat 64 l
  lo : s.getReg .x11 = lo64 r
  hi : s.getReg .x12 = hi64 r

def rankTemps : List Reg := [.x10,.x13,.x14,.x15,.x16,.x17,.x29]

structure Indexed (s v : MachineState) (l : ℕ) : Prop where
  pc : v.pc = if l = 3 then 0x554c else 0x5550
  len : v.getReg .x16 = BitVec.ofNat 64 (L l)
  width : v.getReg .x29 = BitVec.ofNat 64 (w l)
  sum : v.getReg .x17 = BitVec.ofNat 64 (V l)
  second : v.getReg .x14 = BitVec.ofNat 64 (L l-2)
  third : v.getReg .x13 = BitVec.ofNat 64 (L l-1)
  regs : RegsPreserved [.x13,.x14,.x15,.x16,.x17,.x29] s v
  mem : v.mem = s.mem

theorem index_layer {s : MachineState} {l r : ℕ} (h : Start s l r) (hl : l < 4)
    (hp : RankParams s l) : ∃ v, Steps signImage s 17 17 v ∧ Indexed s v l := by
  have hx : (BitVec.ofNat 64 l <<< 3) = BitVec.ofNat 64 (8*l) := by interval_cases l <;> decide
  have ho : paramsRun.res.obligs s := by
    simp only [Result.obligs,paramsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h.layer,show (3#64).toNat % 64 = 3 by rfl,hx]
    interval_cases l <;> decide
  have hh := symRun_sound paramsRun params_at s h.pc ho
  have a := hp.len
  have b := hp.width
  have c := hp.sum
  unfold lengths at a
  unfold widths at b
  unfold sums at c
  refine ⟨_,hh,?_,?_,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [Result.toState,SymState.toState_pc,SymState.toState_getReg,paramsRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.layer,show (3#64).toNat % 64 = 3 by rfl,hx,
    a,b,c]
  all_goals interval_cases l <;> rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v : MachineState} {base : Word} {l r : ℕ}

structure AtStack (s u : MachineState) (l : ℕ) : Prop where
  pc : u.pc = 0x5550
  table : u.getReg .x10 = BitVec.ofNat 64 (if l = 3 then 1 else l)
  len : u.getReg .x16 = BitVec.ofNat 64 (L l)
  width : u.getReg .x29 = BitVec.ofNat 64 (w l)
  sum : u.getReg .x17 = BitVec.ofNat 64 (V l)
  second : u.getReg .x14 = BitVec.ofNat 64 (L l-2)
  third : u.getReg .x13 = BitVec.ofNat 64 (L l-1)
  regs : RegsPreserved rankTemps s u
  mem : u.mem = s.mem

theorem setup (h : Start s l r) (hl : l < 4) (params : RankParams s l) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 18 ∧ AtStack s u l := by
  obtain ⟨v,sv,i⟩ := index_layer h hl params
  by_cases eq : l = 3
  · have run := symRun_sound tableOneRun tableOne_at v
      (by rw [i.pc,if_pos eq];rfl) (by constructor)
    have g : RegsPreserved [.x10] v (tableOneRun.res.toState v) :=
      SymState.regsPreserved rfl v _
    refine ⟨_,18,sv.trans run,le_rfl,rfl,by rw [if_pos eq];rfl,
      (g _ (by decide)).trans i.len,(g _ (by decide)).trans i.width,
      (g _ (by decide)).trans i.sum,(g _ (by decide)).trans i.second,
      (g _ (by decide)).trans i.third,i.regs.trans g (by decide) (by decide),i.mem⟩
  · exact ⟨_,17,sv,by decide,by rw [i.pc,if_neg eq],
      by rw [if_neg eq];exact (i.regs _ (by decide)).trans h.layer,
      i.len,i.width,i.sum,i.second,i.third,i.regs.mono (by decide),i.mem⟩

def FrameBase (p : Word) := p = 16769024 ∨ p = 16768800 ∨ p = 16768576

def stacked (s : MachineState) := rankStackRun.res.toState s

theorem setup_frame (h : AtStack s u l) (sp : u.getReg .x2 = base+64#64) (room : FrameBase base) :
    Steps signImage u 30 36 (stacked u) := by
  apply symRun_sound rankStackRun rankStack_at u h.pc
  simp only [Result.obligs,rankStackRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  rcases room with rfl|rfl|rfl <;> decide

def stackTemps : List Reg := [.x2,.x5,.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
  .x28,.x29,.x30,.x31]

theorem AtStack.preserved (h : AtStack s u l) :
    RegsPreserved stackTemps s (stacked u) :=
  h.regs.trans (SymState.regsPreserved (clob:=stackTemps) rfl u _) (by decide) (fun _ => id)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v : MachineState} {base : Word} {l r : ℕ}

theorem stack_high (h : FrameBase base) : 12859520 ≤ base.toNat := by
  rcases h with rfl | rfl | rfl <;> decide

theorem stack_keeps (s : MachineState) (hs : s.getReg .x2 = base + 64#64)
    (h : FrameBase base) (a : Word) (ha : outsideStack base a) :
    (stacked s).getMem a = s.getMem a := by
  rw [stacked,Result.toState,SymState.toState_getMem]
  apply memEval_eq_of_ne
  simp only [rankStackRun.res,List.forall_mem_cons,Addr.eval,E.eval,hs]
  repeat' apply And.intro
  all_goals first | (intro he;subst a;rcases h with rfl|rfl|rfl <;> exact absurd ha (by unfold outsideStack;decide)) | simp

theorem save_regs (h : AtStack s u l) (hs : u.getReg .x2 = base + 64#64) :
    RankSaved s (stacked u) base := by
  constructor
  all_goals
    rw [stacked,Result.toState,SymState.toState_getMem]
    simp only [rankStackRun.res,memEval,Addr.eval,E.eval,hs,add_assoc,add_left_cancel_iff,BitVec.reduceAdd,BitVec.reduceEq,if_true,if_false]
  all_goals exact h.regs _ (by decide)

theorem RankSaved.keep (h : RankSaved s u base) (room : FrameBase base)
    (hm : ∀ a : Word, base.toNat ≤ a.toNat → a.toNat < base.toNat+64 → v.getMem a = u.getMem a) :
    RankSaved s v base := by
  constructor
  all_goals rw [hm _ (by rcases room with rfl|rfl|rfl <;> decide)
    (by rcases room with rfl|rfl|rfl <;> decide)]
  exact h.r1
  exact h.r8
  exact h.r9
  exact h.r18
  exact h.r19
  exact h.r20
  exact h.r21

theorem init_end (h : AtStack s u l) (hl : l < 4) (hs : u.getReg .x2 = base + 64#64) :
    EndRegs (stacked u) base l := by
  constructor
  all_goals simp only [stacked,Result.toState,SymState.toState_getReg,rankStackRun.res,
    RegFile.get,E.eval,BinOp.eval,h.len,h.second,h.third,hs,add_assoc,BitVec.reduceAdd,show 0#64 = (0:Word) by rfl,add_zero]
  all_goals interval_cases l <;> rfl

theorem init_counters (h : AtStack s u l) (hl : l < 4) :
    Counters (stacked u) l 0 0 := by
  constructor
  all_goals simp only [stacked,Result.toState,SymState.toState_getReg,rankStackRun.res,
    RegFile.get,E.eval,BinOp.eval,h.len,h.width,h.sum]
  all_goals interval_cases l <;> rfl

theorem init_position (h : AtStack s u l) (hl : l < 4) (a : Start s l r) :
    Position (stacked u) l (L l) (V l) r := by
  refine ⟨?_,?_,?_,(h.preserved _ (by decide)).trans a.lo,(h.preserved _ (by decide)).trans a.hi,?_⟩
  · interval_cases l <;> rfl
  · simp only [stacked,Result.toState,SymState.toState_getReg,rankStackRun.res,
      RegFile.get,E.eval,BinOp.eval,h.table,h.third,h.sum]
    interval_cases l <;> rfl
  · exact h.sum
  · have := smallL hl;omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {base : Word}

theorem to_tests {s : MachineState} {l r : ℕ} (h : Start s l r) (hl : l < 4)
    (hp : RankParams s l) (hsp : s.getReg .x2 = base+64#64) (room : FrameBase base)
    (hr : r < NX l) (hs : Init.Books s) :
    ∃ u m k, Steps signImage s m k u ∧ m ≤ 2732 ∧ k ≤ 2738 ∧ AtTests s u base l (wordDigits l r) := by
  obtain ⟨v,n,hv,hn,cv⟩ := setup h hl hp
  have sp := (cv.regs _ (by decide : Reg.x2 ∉ rankTemps)).trans hsp
  have ht := setup_frame cv sp room
  have big := stack_high room
  have books : Init.Books (stacked v) := hs.keep fun a _ ha =>
    (stack_keeps v sp room a (.inl (by omega))).trans (congrFun cv.mem a)
  have ht' : HasRows (stacked v) l := books l hl
  obtain ⟨u,k,hu,hk,cu⟩ := word_loop hl hr (init_position cv hl h) (init_counters cv hl) ht'
  have gu := cu.regs
  have sv := save_regs cv sp
  have hg : RegsPreserved insideRegs s u :=
    cv.preserved.trans gu (by simp [insideRegs,stackTemps])
      (by simp [digitRegs,needRegs,insideRegs])
  have en := init_end cv hl sp
  have eu : EndRegs u base l :=
    ⟨(gu _ (by decide)).trans en.sp,(gu _ (by decide)).trans en.addr,
      (gu _ (by decide)).trans en.first,(gu _ (by decide)).trans en.second,
      (gu _ (by decide)).trans en.third,(gu _ (by decide)).trans en.m⟩
  refine ⟨_,_,_,(hv.trans ht).trans hu,by omega,by omega,
    ⟨hg,sv.keep room (fun a ha _ => cu.keep hl a (.inr (by omega))),?_,
      fun i hi => cu.get hl hi,cu.len,cu.valid⟩,cu.pc,cu.zero,?_,eu⟩
  · intro a ha hb
    exact (cu.keep hl a hb).trans ((stack_keeps v sp room a ha).trans (congrFun cv.mem a))
  · rw [cu.full,Nat.zero_add]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {base : Word}

theorem unwind_regs {s u : MachineState} (h : RankSaved s u base) (hu : u.getReg .x2 = base)
    (hs : s.getReg .x2 = base+64#64) (hg : RegsPreserved insideRegs s u)
    (r : Reg) (hr : r ∈ preserved) : (digitPopped u).getReg r = s.getReg r := by
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [digitPopped,SymState.toState_getReg,popDigitsRun.res,RegFile.get,E.eval,
    BinOp.eval,hu]
  · exact h.r1
  · rw [hs]
  · exact h.r8
  · exact h.r9
  · exact h.r18
  · exact h.r19
  · exact h.r20
  · exact h.r21
  all_goals exact hg _ (by decide)

structure ReturnedWord (s v : MachineState) (base : Word) (l : ℕ) (ds : List ℕ) : Prop where
  pc : v.pc = s.getReg .x1 &&& ~~~1#64
  ok : v.getReg .x10 = resultWord (HT.validDigits l ds)
  regs : ∀ r ∈ preserved, v.getReg r = s.getReg r
  read : ∀ k < L l, (v.getMem (digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l
  mem : ∀ a, outsideStack base a → (a.toNat < 1887312 ∨ 1887488 ≤ a.toNat) → v.getMem a = s.getMem a

theorem unwind {s u v : MachineState} {l : ℕ} {ds : List ℕ} (room : FrameBase base)
    (hs : s.getReg .x2 = base+64#64) (hu : AtTests s u base l ds)
    (hv : Tested u v (HT.validDigits l ds)) :
    ∃ z, Steps signImage v 9 9 z ∧ ReturnedWord s z base l ds := by
  have sp := (hv.regs _ (by decide : Reg.x2 ∉ verdictRegs)).trans hu.endRegs.sp
  have sv := hu.saved.keep (v:=v) room (fun a _ _ => congrFun hv.mem a)
  have hg : RegsPreserved insideRegs s v := hu.regs.trans hv.regs (fun _ => id)
    (by simp [verdictRegs,insideRegs])
  have rg := unwind_regs sv sp hs hg
  have ho : popDigitsRun.res.obligs v := by
    simp only [Result.obligs,popDigitsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
    rcases room with rfl|rfl|rfl <;> decide
  have ht : Steps signImage v 8 8 (digitPopped v) :=
    symRun_reloc popDigitsRun rfl popDigits_at v hv.pc ho
  have hz := Steps.of_ret retDigit_at 0 rfl (digitPopped v) rfl
  refine ⟨_,ht.trans hz,?_,?_,?_,?_,?_⟩
  · change (digitPopped v).getReg .x1 &&& ~~~1#64 = _
    rw [rg _ (by decide)]
  · simp only [MachineState.getReg_setPC,digitPopped,SymState.toState_getReg,
      popDigitsRun.res,RegFile.get,E.eval,hv.value]
  · intro r hr;rw [MachineState.getReg_setPC,rg r hr]
  · intro k hk
    have he : v.getMem (digs k) = u.getMem (digs k) := congrFun hv.mem _
    change (v.getMem _).toNat = _ ∧ _
    rw [he]
    exact hu.read k hk
  · intro a ha hb
    exact (congrFun hv.mem a).trans (hu.mem a ha hb)

/-- Full signer unranking, from entry through RET. The bound includes
the maximum-count rejection and every path through the folded digit tests. -/
theorem unrank_run {s : MachineState} {l r : ℕ} (h : Start s l r) (hl : l < 4)
    (hp : RankParams s l) (hsp : s.getReg .x2 = base+64#64) (room : FrameBase base)
    (hr : r < NX l)
    (hs : Init.Books s) :
    ∃ u m k, Steps signImage s m k u ∧ m ≤ 2770 ∧ k ≤ 2776 ∧
      ReturnedWord s u base l (wordDigits l r) := by
  obtain ⟨v,n,k,hv,hn,hk,cv⟩ := to_tests h hl hp hsp room hr hs
  obtain ⟨t,i,ht,hi,ct⟩ := verdict cv hl
  obtain ⟨u,hu,cu⟩ := unwind room hsp cv ct
  exact ⟨_,_,_,(hv.trans ht).trans hu,by omega,by omega,cu⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem offer_ok (l : ℕ) (hl : l < 4) (x : Answer) :
    input x < KH * CT l * NX l ↔
      if highWord x = upper l then
        (if b x = medium l then (lowWord x).toNat < (lower l).toNat
          else (b x).toNat < (medium l).toNat)
      else (highWord x).toNat < (upper l).toNat := by
  have eq := inRange_eq x l hl
  rw [inRange,tailLess] at eq
  change input x < Levels.limit l ↔ _
  unfold input
  split_ifs at eq ⊢ <;> simpa only [decide_eq_decide] using eq

theorem offer_carry (l : ℕ) (hl : l < 4) (x : Answer) :
    rv64_remu ((takeWord (residual l x) (NX l) ^^^ 1#64) + wordQ l x)
      (BitVec.ofNat 64 (CT l)) = BitVec.ofNat 64 (input x / NX l % CT l) := by
  obtain ⟨hp,ht⟩ := (nx_bounds l hl).2.2.2
  have he : BitVec.ofNat 64 (CT l) ≠ 0#64 := by
    rw [Ne,BitVec.toNat_eq,bv_ofNat_toNat_of_lt ht,show (0#64).toNat = 0 by rfl];omega
  have adj : adjust (residual l x) (NX l) ≤ 1 := by unfold adjust;split <;> omega
  have hq := (approximation l _ hl (show input x < 2^144 from Nat.mod_lt _ (by decide))).2.2
  rw [BitVec.toNat_eq,rv64_remu_toNat _ _ he,bv_ofNat_toNat_of_lt ht,
    bv_ofNat_toNat_of_lt ((Nat.mod_lt _ hp).trans ht),adjust_bit,BitVec.toNat_add,
    wordQ_spec l hl,bv_ofNat_toNat_of_lt (by omega : adjust (residual l x) (NX l) < 2^64),
    Nat.mod_eq_of_lt (by omega : adjust (residual l x) (NX l) + approx l (input x) < 2^64),Nat.add_comm,(division_result l hl x).1]

theorem offer_rank (l : ℕ) (hl : l < 4) (x : Answer) :
    let r := residual l x
    let m := -(takeWord r (NX l) ^^^ 1#64)
    lo64 r - (m &&& lo64 (NX l)) = lo64 (input x % NX l) ∧
    hi64 r - (m &&& hi64 (NX l)) - borrow (lo64 r) (m &&& lo64 (NX l)) =
      hi64 (input x % NX l) := by
  dsimp only
  rw [adjust_bit,← (division_result l hl x).2]
  exact second_subtraction (residual_spec l hl x).2.2

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Rank

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def negative := 2^128 - NX 0

theorem erase_full (k x : ℕ) :
    lo64 (k * 2^128 + x) = lo64 x ∧ hi64 (k * 2^128 + x) = hi64 x := by
  constructor
  · rw [BitVec.toNat_eq,lo_nat,lo_nat];omega
  · rw [BitVec.toNat_eq,hi_nat,hi_nat];omega

theorem first_addition (x : Answer) :
    let q := wordQ 0 x
    let m := q * lo64 negative
    m + lowWord x = lo64 (residual 0 x) ∧
    rv64_mulhu q (lo64 negative) + q * hi64 negative + b x + borrow (m + lowWord x) m =
      hi64 (residual 0 x) := by
  obtain ⟨he,_,_⟩ := residual_spec 0 (by decide) x
  have eq : approx 0 (input x) * negative + input x =
      approx 0 (input x) * 2^128 + residual 0 x := by
    nth_rw 2 [← he]
    rw [← Nat.add_assoc,← Nat.mul_add,show negative + NX 0 = 2^128 by decide]
  have h := Init.Prefix.plus128 (approx 0 (input x) * negative) (input x)
  rw [eq,(erase_full _ _).1,(erase_full _ _).2,(input_words x).1,(input_words x).2] at h
  obtain ⟨h₁,h₂⟩ := mul128 (wordQ 0 x) negative (by decide)
  rw [wordQ_spec 0 (by decide)] at h₁ h₂
  dsimp only
  rw [h₁,h₂]
  exact h

theorem second_addition (x : Answer) :
    let r := residual 0 x
    let m := -BitVec.ofNat 64 (adjust r (NX 0))
    lo64 r + (m &&& lo64 negative) = lo64 (input x % NX 0) ∧
    hi64 r + (m &&& hi64 negative) + borrow (lo64 r + (m &&& lo64 negative)) (lo64 r) =
      hi64 (input x % NX 0) := by
  dsimp only
  rw [← (division_result 0 (by decide) x).2]
  generalize residual 0 x = r
  unfold adjust corrected
  split
  · simp [borrow,BitVec.ult_iff_toNat_lt]
  · rename_i h
    have hp := Init.Prefix.plus128 r negative
    have eq : r + negative = 1 * 2^128 + (r-NX 0) := by
      have : negative + NX 0 = 2^128 := by decide
      omega
    rw [eq,(erase_full _ _).1,(erase_full _ _).2] at hp
    exact hp

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 14 instructions, 26 ordinary cycles. -/
def approxZeroCode : List (BitVec 32) := [
  0x0105d693#32, 0x03061613#32, 0x00d66633#32, 0x03d63633#32, 0x01065613#32,
  0x02f606b3#32, 0x03063733#32, 0x00d706b3#32, 0x00b685b3#32, 0x030606b3#32,
  0x00a68533#32, 0x00d536b3#32, 0x00d585b3#32, 0x01558663#32]

shrincs_block approxZeroRun := symRun {noAlias := true} approxZeroCode 0x2028#64 14

theorem approxZero_at : CodeAt signImage 0x2028#64 approxZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def highFirstCode : List (BitVec 32) := [
  0x00bab6b3#32, 0x00c0006f#32]

shrincs_block highFirstRun := symRun {noAlias := true} highFirstCode 0x2060#64 2

theorem highFirst_at : CodeAt signImage 0x2060#64 highFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def lowFirstCode : List (BitVec 32) := [
  0xea043683#32, 0x00a6b6b3#32]

shrincs_block lowFirstRun := symRun {noAlias := true} lowFirstCode 0x2068#64 2

theorem lowFirst_at : CodeAt signImage 0x2068#64 lowFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 7 ordinary cycles. -/
def checkResidCode : List (BitVec 32) := [
  0xda033703#32, 0x00c68633#32, 0x03367633#32, 0xf2e614e3#32]

shrincs_block checkResidRun := symRun {noAlias := true} checkResidCode 0x2070#64 4

theorem checkResid_at : CodeAt signImage 0x2070#64 checkResidCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def testAgainCode : List (BitVec 32) := [
  0x01558663#32]

shrincs_block testAgainRun := symRun {noAlias := true} testAgainCode 0x2080#64 1

theorem testAgain_at : CodeAt signImage 0x2080#64 testAgainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def highAgainCode : List (BitVec 32) := [
  0x00bab633#32, 0x00c0006f#32]

shrincs_block highAgainRun := symRun {noAlias := true} highAgainCode 0x2084#64 2

theorem highAgain_at : CodeAt signImage 0x2084#64 highAgainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def lowAgainCode : List (BitVec 32) := [
  0xea043603#32, 0x00a63633#32]

shrincs_block lowAgainRun := symRun {noAlias := true} lowAgainCode 0x208c#64 2

theorem lowAgain_at : CodeAt signImage 0x208c#64 lowAgainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def correctZeroCode : List (BitVec 32) := [
  0x40c00633#32, 0x00078993#32, 0x00f676b3#32, 0x00d586b3#32, 0x00080b13#32,
  0x010675b3#32, 0x00b505b3#32, 0x00a5b633#32, 0x00c68633#32, 0x00000513#32]

shrincs_block correctZeroRun := symRun {noAlias := true} correctZeroCode 0x2094#64 10

theorem correctZero_at : CodeAt signImage 0x2094#64 correctZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def below := NX 0 - 1

def adj (x : Answer) := BitVec.ofNat 64 (adjust (residual 0 x) (NX 0))

theorem test_upper {x : Answer} (ne : hi64 (residual 0 x) ≠ hi64 below) :
    borrow (hi64 below) (hi64 (residual 0 x)) = adj x := by
  have h := (residual_spec 0 (by decide) x).2.2
  rw [Ne,BitVec.toNat_eq,hi_nat,hi_nat] at ne
  simp only [adj,adjust,borrow,BitVec.ult_iff_toNat_lt,hi_nat,below,NX] at *
  split_ifs <;> first | rfl | omega

theorem test_lower {x : Answer} (he : hi64 (residual 0 x) = hi64 below) :
    borrow (lo64 below) (lo64 (residual 0 x)) = adj x := by
  have h := (residual_spec 0 (by decide) x).2.2
  rw [BitVec.toNat_eq,hi_nat,hi_nat] at he
  simp only [adj,adjust,borrow,BitVec.ult_iff_toNat_lt,lo_nat,below,NX] at *
  split_ifs <;> first | rfl | omega

def scratch : List Reg := [.x10,.x11,.x12,.x13,.x14]

structure Start (s : MachineState) (x : Answer) : Prop where
  pc : s.pc = 0x2028
  low : s.getReg .x10 = lowWord x
  mid : s.getReg .x11 = b x
  top : s.getReg .x12 = c x
  inv : s.getReg .x29 = BitVec.ofNat 64 (inverse 0)
  pos : s.getReg .x21 = hi64 below
  lo : s.getReg .x16 = lo64 negative
  hi : s.getReg .x15 = hi64 negative

structure Estimated (s u : MachineState) (x : Answer) : Prop where
  pc : u.pc = if hi64 (residual 0 x) = hi64 below then 0x2068 else 0x2060
  q : u.getReg .x12 = wordQ 0 x
  a : u.getReg .x10 = lo64 (residual 0 x)
  b : u.getReg .x11 = hi64 (residual 0 x)
  regs : RegsPreserved scratch s u
  mem : u.mem = s.mem

theorem estimate {s : MachineState} {x : Answer} (h : Start s x) :
    ∃ u, Steps signImage s 14 26 u ∧ Estimated s u x := by
  have hh := symRun_sound approxZeroRun approxZero_at s h.pc (by trivial)
  obtain ⟨ha,hb⟩ := first_addition x
  have hq : rv64_mulhu ((c x <<< 48) ||| (b x >>> 16)) (BitVec.ofNat 64 (inverse 0)) >>> 16 =
      wordQ 0 x := by rw [mulhu_symm];rfl
  refine ⟨_,hh,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [Result.toState,SymState.toState_pc,SymState.toState_getReg,approxZeroRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.low,h.mid,h.top,h.inv,h.pos,h.lo,h.hi,
    show (16#64).toNat % 64 = 16 by rfl,show (48#64).toNat % 64 = 48 by rfl,beq_iff_eq,hq]
  · unfold borrow at hb
    rw [hb];split <;> rfl
  · exact ha
  · exact hb

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem First_compare {u : MachineState} {x : Answer}
    (hp : u.pc = if hi64 (residual 0 x) = hi64 below then 0x2068 else 0x2060)
    (lo : u.getReg .x10 = lo64 (residual 0 x)) (hi : u.getReg .x11 = hi64 (residual 0 x))
    (m : u.getReg .x21 = hi64 below) (fp : u.getReg .x8 = 16769472)
    (n : u.getMem 16769120 = lo64 below) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = 0x2070 ∧ RegsPreserved [.x13] u v ∧
      v.mem = u.mem ∧ v.getReg .x13 = adj x := by
  split at hp
  · rename_i he
    have ho : lowFirstRun.res.obligs u := by
      simp only [Result.obligs,lowFirstRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
      decide
    have hh := symRun_sound lowFirstRun lowFirst_at u hp ho
    refine ⟨_,hh,rfl,SymState.regsPreserved rfl u _,rfl,?_⟩
    have addr : u.getMem ((16769472:Word) + 18446744073709551264#64) = lo64 below := n
    simp only [Result.toState,SymState.toState_getReg,lowFirstRun.res,RegFile.get,E.eval,
      BinOp.eval,lo,fp,addr]
    exact test_lower he
  · rename_i he
    have hh := symRun_sound highFirstRun highFirst_at u hp (by trivial)
    refine ⟨_,hh,rfl,SymState.regsPreserved rfl u _,rfl,?_⟩
    simp only [Result.toState,SymState.toState_getReg,highFirstRun.res,RegFile.get,E.eval,
      BinOp.eval,hi,m]
    exact test_upper he

theorem Again_compare {u : MachineState} {x : Answer}
    (hp : u.pc = if hi64 (residual 0 x) = hi64 below then 0x208c else 0x2084)
    (lo : u.getReg .x10 = lo64 (residual 0 x)) (hi : u.getReg .x11 = hi64 (residual 0 x))
    (m : u.getReg .x21 = hi64 below) (fp : u.getReg .x8 = 16769472)
    (n : u.getMem 16769120 = lo64 below) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = 0x2094 ∧ RegsPreserved [.x12] u v ∧
      v.mem = u.mem ∧ v.getReg .x12 = adj x := by
  split at hp
  · rename_i he
    have ho : lowAgainRun.res.obligs u := by
      simp only [Result.obligs,lowAgainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
      decide
    have hh := symRun_sound lowAgainRun lowAgain_at u hp ho
    refine ⟨_,hh,rfl,SymState.regsPreserved rfl u _,rfl,?_⟩
    have addr : u.getMem ((16769472:Word) + 18446744073709551264#64) = lo64 below := n
    simp only [Result.toState,SymState.toState_getReg,lowAgainRun.res,RegFile.get,E.eval,
      BinOp.eval,lo,fp,addr]
    exact test_lower he
  · rename_i he
    have hh := symRun_sound highAgainRun highAgain_at u hp (by trivial)
    refine ⟨_,hh,rfl,SymState.regsPreserved rfl u _,rfl,?_⟩
    simp only [Result.toState,SymState.toState_getReg,highAgainRun.res,RegFile.get,E.eval,
      BinOp.eval,hi,m]
    exact test_upper he

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u : MachineState} {x : Answer} {t : ℕ}

structure Context (s : MachineState) (t : ℕ) : Prop where
  fp : s.getReg .x8 = 16769472
  belowLo : s.getMem 16769120 = lo64 below
  ptr : s.getReg .x6 = 0xaff000
  target : s.getMem 11529632 = BitVec.ofNat 64 t
  ct : s.getReg .x19 = BitVec.ofNat 64 (CT 0)
  bound : t < CT 0

def matchCarry (x : Answer) (t : ℕ) := input x / NX 0 % CT 0 = t
local instance (x : Answer) (t : ℕ) : Decidable (matchCarry x t) := by unfold matchCarry;infer_instance

theorem matches_iff (hc : Context s t) (x : Answer) :
    rv64_remu (adj x + wordQ 0 x) (BitVec.ofNat 64 (CT 0)) = BitVec.ofNat 64 t ↔ matchCarry x t := by
  rw [adj,← adjust_bit,Rank.offer_carry 0 (by decide),BitVec.toNat_eq,
    bv_ofNat_toNat_of_lt ((Nat.mod_lt _ (show 0 < CT 0 by decide)).trans (show CT 0 < 2^64 by decide)),
    bv_ofNat_toNat_of_lt (hc.bound.trans (by decide))]
  rfl

theorem check_carry (h : Start s x) (hc : Context s t) (he : Estimated s u x) :
    ∃ v, Steps signImage u 6 9 v ∧ v.pc = (if matchCarry x t then 0x2080 else 0x1fa4) ∧
      v.getReg .x10 = lo64 (residual 0 x) ∧ v.getReg .x11 = hi64 (residual 0 x) ∧
      RegsPreserved scratch u v ∧ v.mem = u.mem := by
  obtain ⟨w,hw,pw,gw,mw,aw⟩ := First_compare he.pc he.a he.b
    ((he.regs _ (by decide)).trans h.pos) ((he.regs _ (by decide)).trans hc.fp)
    ((congrFun he.mem _).trans hc.belowLo)
  have gr : RegsPreserved scratch s w := he.regs.trans gw (fun _ => id) (by simp [scratch])
  have p := (gr _ (by decide)).trans hc.ptr
  have c := (gr _ (by decide)).trans hc.ct
  have q := (gw _ (by decide)).trans he.q
  have ht : w.getMem ((0xaff000:Word)+18446744073709551008#64) = BitVec.ofNat 64 t :=
    (congrFun (mw.trans he.mem) _).trans hc.target
  have ho : checkResidRun.res.obligs w := by
    simp only [Result.obligs,checkResidRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p]
    decide
  have hh := symRun_sound checkResidRun checkResid_at w pw ho
  have g : RegsPreserved [.x12,.x14] w (checkResidRun.res.toState w) := SymState.regsPreserved rfl w _
  refine ⟨_,hw.trans hh,?_,(g _ (by decide)).trans ((gw _ (by decide)).trans he.a),
    (g _ (by decide)).trans ((gw _ (by decide)).trans he.b),
    gw.trans g (by simp [scratch]) (by simp [scratch]),mw⟩
  simp only [Result.toState,SymState.toState_pc,checkResidRun.res,E.eval,BinOp.eval,
    CmpOp.eval,q,aw,p,c,ht,bne_iff_ne,ne_eq,matches_iff hc]
  by_cases ok : matchCarry x t <;> simp only [ok,not_true_eq_false,not_false_eq_true,if_true,if_false] <;> rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 2 instructions, 2 ordinary cycles. -/
def callRankCode : List (BitVec 32) := [
  0x00003097#32, 0x44c080e7#32]

shrincs_block callRankRun := symRun {noAlias := true} callRankCode 0x20bc#64 2

theorem callRank_at : CodeAt signImage 0x20bc#64 callRankCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

variable {s u v : MachineState} {x : Answer} {t : ℕ}

def callRegs : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x19,.x22]

structure AtCall (s v : MachineState) (x : Answer) : Prop where
  entry : Rank.Start v 0 (input x % NX 0)
  link : v.getReg .x1 = 0x20c4
  keepHi : v.getReg .x19 = hi64 negative
  keepLo : v.getReg .x22 = lo64 negative
  regs : RegsPreserved callRegs s v
  mem : v.mem = s.mem

theorem to_call (h : Start s x) (hc : Context s t)
    (pu : u.pc = 0x2080) (a : u.getReg .x10 = lo64 (residual 0 x))
    (b : u.getReg .x11 = hi64 (residual 0 x)) (g : RegsPreserved scratch s u) (m : u.mem = s.mem) :
    ∃ v, Steps signImage u 15 15 v ∧ AtCall s v x := by
  have hv := symRun_sound testAgainRun testAgain_at u pu (by trivial)
  let v := testAgainRun.res.toState u
  have gv : RegsPreserved [] u v := SymState.regsPreserved rfl u _
  have p : v.pc = if hi64 (residual 0 x) = hi64 below then 0x208c else 0x2084 := by
    simp only [v,Result.toState,SymState.toState_pc,testAgainRun.res,E.eval,CmpOp.eval,
      b,(g _ (by decide : Reg.x21 ∉ scratch)).trans h.pos,beq_iff_eq]
    split <;> rfl
  obtain ⟨w,hw,pw,gw,mw,aw⟩ := Again_compare p ((gv _ (by decide)).trans a)
    ((gv _ (by decide)).trans b) ((gv _ (by decide)).trans ((g _ (by decide)).trans h.pos))
    ((gv _ (by decide)).trans ((g _ (by decide)).trans hc.fp)) ((congrFun m _).trans hc.belowLo)
  have gr : RegsPreserved scratch s w :=
    (g.trans gv (fun _ => id) (by simp)).trans gw (fun _ => id) (by simp [scratch])
  have high := (gr _ (by decide)).trans h.hi
  have low := (gr _ (by decide)).trans h.lo
  have al := (gw _ (by decide)).trans ((gv _ (by decide)).trans a)
  have bl := (gw _ (by decide)).trans ((gv _ (by decide)).trans b)
  let z := correctZeroRun.res.toState w
  have hz : Steps signImage w 10 10 z := symRun_sound correctZeroRun correctZero_at w pw (by trivial)
  have gz : RegsPreserved callRegs w z := SymState.regsPreserved rfl w _
  have hk := symRun_sound callRankRun callRank_at z (show z.pc = 0x20bc#64 from rfl) (by trivial)
  have gk : RegsPreserved [.x1] z (callRankRun.res.toState z) := SymState.regsPreserved rfl _ _
  refine ⟨_,((hv.trans hw).trans hz).trans hk,
    ⟨rfl,rfl,(gk _ (by decide)).trans ?_,(gk _ (by decide)).trans ?_⟩,rfl,
    (gk _ (by decide)).trans ?_,(gk _ (by decide)).trans ?_,
    (gr.trans gz (by simp [scratch,callRegs]) (fun _ => id)).trans gk (fun _ => id)
      (by simp [callRegs]),mw.trans m⟩
  all_goals simp only [z,Result.toState,SymState.toState_getReg,correctZeroRun.res,RegFile.get,
    E.eval,BinOp.eval,high,low,al,bl,aw,show 0#64 = (0:Word) by rfl,zero_sub]
  · exact (second_addition x).1
  · exact (second_addition x).2

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


theorem unrank_length (w n t r : ℕ) : (HT.unrank w n t r).length = n := by
  induction n generalizing t r with
  | zero => rfl
  | succ n ih =>
    rw [HT.unrank]
    cases HT.selectDigit w n t (min (w-1) t) 0 r
    exact congrArg Nat.succ (ih _ _)

def ConstantData (s : MachineState) :=
  ∀ a : Word, 16773168 ≤ a.toNat → s.getMem a = Caller.signer.loaded.getMem a

variable {s u v : MachineState} {l r : ℕ} {base : Word}

theorem params (h : ConstantData s) (hl : l < 4) : Rank.RankParams s l := by
  have hp := Rank.params_loaded hl
  exact ⟨(h _ (by interval_cases l <;> decide)).trans hp.len,
    (h _ (by interval_cases l <;> decide)).trans hp.width,
    (h _ (by interval_cases l <;> decide)).trans hp.sum⟩

theorem digits_at (h : Rank.ReturnedWord s u base l (wordDigits l r))
    (hl : l < 4) (hdata : ConstantData u) : LowerLeaf.Digits u l (wordDigits l r) := by
  refine ⟨unrank_length _ _ _ _,fun i hi => (h.read i hi).2,?_,?_⟩
  · intro i hi
    have eq : LowerLeaf.digitsAt i = Rank.digs i := by
      unfold LowerLeaf.digitsAt Rank.digs Rank.digsBase cell
      rw [← bv_ofNat_add]
      rfl
    rw [eq,← (h.read i hi).1,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [hdata _ (by interval_cases l <;> decide)]
    apply image_word .signer (49+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ signData.length;rw [signData_length];omega)
    interval_cases l <;> decide +kernel

theorem ranks_preserve (h : Rank.ReturnedWord s u base l (wordDigits l r))
    (hb : Rank.FrameBase base) (data : ConstantData s) : ConstantData u := by
  intro a ha
  exact (h.mem a (.inr (by apply le_trans _ ha;rcases hb with rfl|rfl|rfl <;> decide))
    (.inr (by omega))).trans (data a ha)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v : MachineState} {x : Answer} {t : ℕ}

def ds (x : Answer) := wordDigits 0 (input x % NX 0)

structure AtReturn (s v : MachineState) (x : Answer) : Prop where
  pc : v.pc = 0x20c4
  result : v.getReg .x10 = Rank.resultWord (HT.validDigits 0 (ds x))
  digits : LowerLeaf.Digits v 0 (ds x)
  high : v.getReg .x19 = hi64 negative
  low : v.getReg .x22 = lo64 negative
  regs : ∀ r ∈ preserved, r ≠ .x1 → r ≠ .x19 → r ≠ .x22 → v.getReg r = s.getReg r
  mem : ∀ a : Word, (a.toNat < 16769024 ∨ 16769088 ≤ a.toNat) →
    (a.toNat < 1887312 ∨ 1887488 ≤ a.toNat) → v.getMem a = s.getMem a

theorem invoke (h : AtCall s v x) (sp : s.getReg .x2 = 16769088)
    (books : Init.Books s) (data : ConstantData s) :
    ∃ u n k, Steps signImage v n k u ∧ n ≤ 2770 ∧ k ≤ 2776 ∧ AtReturn s u x := by
  have c : ConstantData v := fun a ha => (congrFun h.mem a).trans (data a ha)
  have b : Init.Books v := books.keep (fun a _ _ => congrFun h.mem a)
  have room : Rank.FrameBase 16769024 := Or.inl rfl
  have ps : v.getReg .x2 = (16769024:Word)+64#64 := (h.regs _ (by decide)).trans sp
  obtain ⟨u,n,k,hu,hn,hk,r⟩ := Rank.unrank_run h.entry (by decide) (params c (by decide)) ps
    room (Nat.mod_lt _ (by decide)) b
  refine ⟨_,_,_,hu,hn,hk,by rw [r.pc,h.link];rfl,r.ok,
    digits_at r (by decide) (ranks_preserve r room c),
    (r.regs _ (by decide)).trans h.keepHi,(r.regs _ (by decide)).trans h.keepLo,?_,?_⟩
  · intro w hw ne₁ ne₂ ne₃
    apply (r.regs w hw).trans
    apply h.regs
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | contradiction | decide
  · intro a ha hd
    exact (r.mem a ha hd).trans (congrFun h.mem a)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 5 instructions, 5 ordinary cycles. -/
def sieveHiCode : List (BitVec 32) := [
  0xf5843603#32, 0xf4843503#32, 0xf5043583#32, 0x009676b3#32, 0x00969863#32]

shrincs_block sieveHiRun := symRun {noAlias := true} sieveHiCode 0x2008#64 5

theorem sieveHi_at : CodeAt signImage 0x2008#64 sieveHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def sieveEqCode : List (BitVec 32) := [
  0xf7458ee3#32]

shrincs_block sieveEqRun := symRun {noAlias := true} sieveEqCode 0x201c#64 1

theorem sieveEq_at : CodeAt signImage 0x201c#64 sieveEqCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def sieveMidCode : List (BitVec 32) := [
  0x00ba36b3#32, 0xf80690e3#32]

shrincs_block sieveMidRun := symRun {noAlias := true} sieveMidCode 0x2020#64 2

theorem sieveMid_at : CodeAt signImage 0x2020#64 sieveMidCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def sieveLowCode : List (BitVec 32) := [
  0xe9843683#32, 0x00a6b6b3#32, 0x08068463#32]

shrincs_block sieveLowRun := symRun {noAlias := true} sieveLowCode 0x1f98#64 3

theorem sieveLow_at : CodeAt signImage 0x1f98#64 sieveLowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

variable {s u v : MachineState} {x : Answer} {t : ℕ}

def lastLow : Word := lower 0 - 1
def siftPC (x : Answer) : Word := if input x < Levels.limit 0 then 0x2028 else 0x1fa4

theorem hi_and (x : Answer) : c x &&& upper 0 = highWord x := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,show (upper 0).toNat = 2^16-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,highWord,bv_shl_shr_toNat _ _ (by decide)]

theorem low_test (x : Answer) (he : highWord x = upper 0) (eq : b x = medium 0) :
    input x < Levels.limit 0 ↔ ¬ lastLow.toNat < (lowWord x).toNat := by
  change input x < KH * CT 0 * NX 0 ↔ _
  rw [Rank.offer_ok 0 (by decide),if_pos he,if_pos eq]
  have hh : lastLow.toNat + 1 = (lower 0).toNat := by decide
  omega

theorem mid_test (x : Answer) (he : highWord x = upper 0) (ne : b x ≠ medium 0) :
    input x < Levels.limit 0 ↔ ¬ (medium 0).toNat < (b x).toNat := by
  change input x < KH * CT 0 * NX 0 ↔ _
  rw [Rank.offer_ok 0 (by decide),if_pos he,if_neg ne]
  rw [Ne,BitVec.toNat_eq] at ne
  omega

theorem hi_test (x : Answer) (he : highWord x ≠ upper 0) : siftPC x = 0x2028 := by
  unfold siftPC
  apply if_pos
  change input x < KH * CT 0 * NX 0
  rw [Rank.offer_ok 0 (by decide),if_neg he]
  rw [Ne,BitVec.toNat_eq] at he
  rw [highWord,bv_shl_shr_toNat _ _ (by decide)] at he ⊢
  have : (upper 0).toNat = 65535 := by decide
  omega

structure Received (s : MachineState) (x : Answer) : Prop where
  pc : s.pc = 0x2008
  fp : s.getReg .x8 = 16769472
  mask : s.getReg .x9 = upper 0
  mediumReg : s.getReg .x20 = medium 0
  lowVal : s.getMem 16769112 = lastLow
  low : s.getMem 16769288 = lowWord x
  middle : s.getMem 16769296 = b x
  top : s.getMem 16769304 = c x

structure Words (s u : MachineState) (x : Answer) : Prop where
  a : u.getReg .x10 = lowWord x
  mid : u.getReg .x11 = b x
  top : u.getReg .x12 = c x
  regs : RegsPreserved scratch s u
  mem : u.mem = s.mem

theorem sieve_hi (h : Received s x) :
    ∃ u, Steps signImage s 5 5 u ∧ Words s u x ∧
      u.pc = if highWord x = upper 0 then 0x201c else 0x2028 := by
  have ho : sieveHiRun.res.obligs s := by
    simp only [Result.obligs,sieveHiRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    decide
  have hs := symRun_sound sieveHiRun sieveHi_at s h.pc ho
  have hc : s.getMem ((16769472:Word)+18446744073709551448#64) = c x := h.top
  refine ⟨_,hs,⟨?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩,?_⟩
  all_goals simp only [Result.toState,SymState.toState_pc,SymState.toState_getReg,sieveHiRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.fp,h.mask,hc,hi_and,bne_iff_ne,ne_eq]
  · exact h.low
  · exact h.middle
  · by_cases he : highWord x = upper 0 <;>
      simp only [he,not_true_eq_false,not_false_eq_true,if_true,if_false] <;> rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v : MachineState} {x : Answer} {t : ℕ}

theorem Words.keep (hu : Words s u x) (rg : RegsPreserved [.x13] u v) (me : v.mem = u.mem) :
    Words s v x :=
  ⟨(rg _ (by decide)).trans hu.a,(rg _ (by decide)).trans hu.mid,(rg _ (by decide)).trans hu.top,
    hu.regs.trans rg (fun _ => id) (by simp [scratch]),me.trans hu.mem⟩

theorem sieve_lo (h : Received s x) (w : Words s u x) (he : highWord x = upper 0)
    (hp : u.pc = if b x = medium 0 then 0x1f98 else 0x2020) :
    ∃ v n, Steps signImage u n n v ∧ n ≤ 3 ∧ Words s v x ∧ v.pc = siftPC x := by
  split at hp
  · rename_i eq
    have fp := (w.regs _ (by decide)).trans h.fp
    have ho : sieveLowRun.res.obligs u := by
      simp only [Result.obligs,sieveLowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
      decide
    have hm : u.getMem ((16769472:Word)+18446744073709551256#64) = lastLow :=
      (congrFun w.mem _).trans h.lowVal
    have hh := symRun_sound sieveLowRun sieveLow_at u hp ho
    refine ⟨_,_,hh,by decide,w.keep (SymState.regsPreserved rfl u _) rfl,?_⟩
    simp only [Result.toState,SymState.toState_pc,sieveLowRun.res,E.eval,BinOp.eval,CmpOp.eval,
      fp,hm,w.a,BitVec.ult_iff_toNat_lt,beq_iff_eq,siftPC,low_test x he eq]
    split <;> simp
  · rename_i ne
    have m := (w.regs _ (by decide)).trans h.mediumReg
    have hh := symRun_sound sieveMidRun sieveMid_at u hp (by trivial)
    refine ⟨_,_,hh,by decide,w.keep (SymState.regsPreserved rfl u _) rfl,?_⟩
    simp only [Result.toState,SymState.toState_pc,sieveMidRun.res,E.eval,BinOp.eval,CmpOp.eval,
      m,w.mid,BitVec.ult_iff_toNat_lt,bne_iff_ne,siftPC,mid_test x he ne]
    split <;> simp

theorem sift (h : Received s x) :
    ∃ v n, Steps signImage s n n v ∧ n ≤ 9 ∧ Words s v x ∧ v.pc = siftPC x := by
  obtain ⟨u,hu,w,p⟩ := sieve_hi h
  split at p
  · rename_i eq
    let r := sieveEqRun.res.toState u
    have hr : Steps signImage u 1 1 r := symRun_sound sieveEqRun sieveEq_at u p (by trivial)
    have m := (w.regs _ (by decide)).trans h.mediumReg
    have pr : r.pc = if b x = medium 0 then 0x1f98 else 0x2020 := by
      simp only [r,Result.toState,SymState.toState_pc,sieveEqRun.res,E.eval,CmpOp.eval,
        w.mid,m,beq_iff_eq]
      split <;> rfl
    obtain ⟨v,n,hv,hn,wv,pv⟩ := sieve_lo h (w.keep (SymState.regsPreserved rfl u _) rfl) eq pr
    exact ⟨_,_,(hu.trans hr).trans hv,by omega,wv,pv⟩
  · rename_i ne
    exact ⟨_,_,hu,by decide,w,p.trans (hi_test x ne).symm⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v : MachineState} {x : Answer} {t : ℕ}

structure MachineParams (s : MachineState) (t : ℕ) : Prop extends Context s t where
  inv : s.getReg .x29 = BitVec.ofNat 64 (inverse 0)
  pos : s.getReg .x21 = hi64 below
  lo : s.getReg .x16 = lo64 negative
  hi : s.getReg .x15 = hi64 negative
  sp : s.getReg .x2 = 16769088
  books : Init.Books s
  data : ConstantData s

inductive Classified (s v : MachineState) (t : ℕ) (x : Answer) (k : ℕ) : Prop
  | miss (hn : hit 0 t x = none) (pc : v.pc = 0x1fa4)
      (regs : RegsPreserved scratch s v) (mem : v.mem = s.mem) (cost : k ≤ 44)
  | matched (he : hit 0 t x = some (ds x)) (post : AtReturn s v x) (cost : k ≤ 2835)

theorem classify (h : Received s x) (mp : MachineParams s t) :
    ∃ v n k, Steps signImage s n k v ∧ Classified s v t x (max n k) := by
  obtain ⟨u,n,hu,hn,w,pu⟩ := sift h
  let (x : Answer) (t : ℕ) : Decidable (matchCarry x t) := by unfold matchCarry;infer_instance
  have result : hit 0 t x = if input x < Levels.limit 0 ∧ matchCarry x t
      then some (ds x) else none := by rfl
  unfold siftPC at pu
  split at pu
  · rename_i ok
    have g := w.regs
    have hs : Start u x := ⟨pu,w.a,w.mid,w.top,(g _ (by decide)).trans mp.inv,
      (g _ (by decide)).trans mp.pos,(g _ (by decide)).trans mp.lo,(g _ (by decide)).trans mp.hi⟩
    have hc : Context u t := ⟨(g _ (by decide)).trans mp.fp,(congrFun w.mem _).trans mp.belowLo,
      (g _ (by decide)).trans mp.ptr,(congrFun w.mem _).trans mp.target,
      (g _ (by decide)).trans mp.ct,mp.bound⟩
    obtain ⟨a,ha,ea⟩ := estimate hs
    obtain ⟨b,hb,pb,lb,mb,gb,eb⟩ := check_carry hs hc ea
    have gr : RegsPreserved scratch u b := ea.regs.trans gb (fun _ => id) (fun _ => id)
    have me : b.mem = u.mem := eb.trans ea.mem
    have run := (hu.trans ha).trans hb
    split at pb
    · rename_i ht
      obtain ⟨v,hv,cv⟩ := to_call hs hc pb lb mb gr me
      have hc' : AtCall s v x :=
        ⟨cv.entry,cv.link,cv.keepHi,cv.keepLo,
          g.trans cv.regs (by simp [scratch,callRegs]) (fun _ => id),cv.mem.trans w.mem⟩
      obtain ⟨z,i,j,hz,hi,hj,cz⟩ := invoke hc' mp.sp mp.books mp.data
      exact ⟨_,_,_,(run.trans hv).trans hz,
        .matched (result.trans (if_pos ⟨ok,ht⟩)) cz (by omega)⟩
    · rename_i bad
      exact ⟨_,_,_,run,.miss (result.trans (if_neg (fun r => bad r.2))) pb
        (g.trans gr (fun _ => id) (fun _ => id)) (me.trans w.mem) (by omega)⟩
  · rename_i bad
    exact ⟨_,_,_,hu,.miss (result.trans (if_neg (fun r => bad r.1))) pu
      w.regs w.mem (by omega)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 20 instructions, 20 ordinary cycles. -/
def counterAskCode : List (BitVec 32) := [
  0xff0e3503#32, 0x6208b603#32, 0x00a51513#32, 0x02f61613#32, 0x00a66533#32,
  0x00850513#32, 0x00559593#32, 0xf0a43423#32, 0x00b3e533#32, 0xf0a43823#32,
  0xf1743c23#32, 0xf3843023#32, 0xf3943423#32, 0xf3a43823#32, 0xf2043c23#32,
  0xf4043023#32, 0xf0840513#32, 0x04000593#32, 0xf4840613#32, 0x00000293#32]

shrincs_block counterAskRun := symRun {noAlias := true} counterAskCode 0x1fb4#64 20

theorem counterAsk_at : CodeAt signImage 0x1fb4#64 counterAskCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

structure BatchInputs (s : MachineState) (p : Pos) (a b : Triple) : Prop where
  tree : (s.getMem 364528).toNat = HT.tree p 0
  leaf : (s.getMem 362016).toNat = HT.leaf p 0
  tr : s.getReg .x28 = 0x59000
  lf : s.getReg .x17 = 0x58000
  r0 : s.getReg .x7 = a.low <<< 40
  r1 : s.getReg .x23 = mix40 a.low a.middle
  r2 : s.getReg .x24 = (b.low <<< 41) ||| mix40 a.middle a.high
  r3 : s.getReg .x25 = mix41 b.low b.middle
  r4 : s.getReg .x26 = mix41 b.middle b.high

structure HashStart (s : MachineState) (p : Pos) (a b : Triple) (i : ℕ) : Prop extends BatchInputs s p a b where
  pc : s.pc = 0x1fb4
  fp : s.getReg .x8 = 16769472
  counter : s.getReg .x11 = BitVec.ofNat 64 i

def sent (s : MachineState) := counterAskRun.res.toState s

def blockData (s : MachineState) (a b : Triple) (i : ℕ) :=
  words (wordHead 0 (s.getMem 364528) (s.getMem 362016)) (BitVec.ofNat 64 i <<< 5) a b

theorem store (h : HashStart s p a b i) (q : Word) :
    (sent s).getMem q = storeBlock s 16769224 (blockData s a b i) q := by
  rw [sent,Result.toState,SymState.toState_getMem]
  simp only [counterAskRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,h.tr,h.lf,h.r0,h.r1,h.r2,
    h.r3,h.r4,h.counter,blockData,storeBlock,words,wordHead,zero_add]
  rfl

theorem send (h : HashStart s p a b i) (hi : i < CR 0)
    (ha : a.Holds roots.1) (hb : b.Holds roots.2) :
    Steps signImage s 20 20 (sent s) ∧ hashArgumentsValid (sent s) = true ∧
    hashInput (sent s) = asQuery (HT.wordBlock p 0 i roots) ∧
    (sent s).getReg .x12 = 16769288 ∧ (sent s).getReg .x5 = 0 ∧
    RegsPreserved [.x5,.x10,.x11,.x12] s (sent s) := by
  have ho : counterAskRun.res.obligs s := by
    simp only [Result.obligs,counterAskRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp,h.tr,h.lf]
    decide
  have hh := symRun_sound counterAskRun counterAsk_at s h.pc ho
  have h₁ : (sent s).getReg .x10 = 16769224 := by
    simp only [sent,Result.toState,SymState.toState_getReg,counterAskRun.res,RegFile.get,E.eval,BinOp.eval,h.fp]
    rfl
  have h₂ : (sent s).getReg .x11 = 64 := rfl
  have h₃ : (sent s).getReg .x12 = 16769288 := by
    simp only [sent,Result.toState,SymState.toState_getReg,counterAskRun.res,RegFile.get,E.eval,BinOp.eval,h.fp]
    rfl
  refine ⟨hh,hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) (by decide) (by decide)
    (by decide) (by decide),?_,h₃,rfl,SymState.regsPreserved rfl s _⟩
  rw [read_block (store h) (by decide) (by decide) h₁ h₂]
  have e : wordExtra 0 (BitVec.ofNat 64 i) = BitVec.ofNat 64 i <<< 5 := by
    change BitVec.allOnes 64 &&& _ = _
    rw [BitVec.and_comm,BitVec.and_allOnes]
  have small : i < 2^24 := hi.trans (by decide)
  have val : (BitVec.ofNat 64 i).toNat = i := bv_ofNat_toNat_of_lt (small.trans (by decide))
  unfold blockData
  rw [← e]
  exact congrArg asQuery (word_block (pair:=roots) (a:=a) (b:=b) (layer:=0) (off:=0)
    (by decide : 0 < 4) rfl h.tree h.leaf rfl val small ha hb)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


open KeyRoot (Within)

variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

def free (q : Word) : Prop :=
  (q.toNat < 16769024 ∨ 16769088 ≤ q.toNat) ∧ (q.toNat < 16769224 ∨ 16769320 ≤ q.toNat) ∧
  (q.toNat < 1887312 ∨ 1887488 ≤ q.toNat)
def fixed (q : Word) : Prop := free q ∧ q ≠ 12711792 ∧ q ≠ 2531696

def Frame (s u : MachineState) := ∀ q, fixed q → u.getMem q = s.getMem q
theorem Frame.trans (h : Frame s u) (h' : Frame u v) : Frame s v :=
  fun q hq => (h' q hq).trans (h q hq)

structure Memory (s : MachineState) (p : Pos) (a : Triple) (t : ℕ) : Prop where
  tree : (s.getMem 364528).toNat = HT.tree p 0
  leaf : (s.getMem 362016).toNat = HT.leaf p 0
  data : ConstantData s
  books : Init.Books s
  lowVal : s.getMem 16769112 = lastLow
  belowLo : s.getMem 16769120 = lo64 below
  target : s.getMem 11529632 = BitVec.ofNat 64 t
  savedCt : s.getMem 16769104 = BitVec.ofNat 64 (CT 0)
  savedR : s.getMem 16769096 = a.low <<< 40
  savedInv : s.getMem 16769088 = BitVec.ofNat 64 (inverse 0)

theorem Memory.keep (h : Memory s p a t) (fr : Frame s u) : Memory u p a t := by
  have eff (q : Word) (hq : 16773168 ≤ q.toNat) : fixed q := by
    unfold fixed free
    refine ⟨⟨.inr (by omega),.inr (by omega),.inr (by omega)⟩,?_,?_⟩
    all_goals intro eq;subst q;exact absurd hq (by decide)
  refine ⟨?_,?_,fun q hq => (fr q (eff q hq)).trans (h.data q hq),h.books.keep ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [fr _ (by unfold fixed free;decide)];exact h.tree
  · rw [fr _ (by unfold fixed free;decide)];exact h.leaf
  · intro q hq hl
    apply fr
    refine ⟨⟨.inl (by omega),.inl (by omega),.inr (by omega)⟩,?_,?_⟩
    · intro eq;subst q;exact absurd hl (by decide)
    · intro eq;subst q;exact absurd hq (by decide)
  all_goals rw [fr _ (by unfold fixed free;decide)]
  exact h.lowVal
  exact h.belowLo
  exact h.target
  exact h.savedCt
  exact h.savedR
  exact h.savedInv

structure Constants (s : MachineState) (a b : Triple) : Prop where
  sp : s.getReg .x2 = 16769088
  fp : s.getReg .x8 = 16769472
  mask : s.getReg .x9 = upper 0
  count : s.getReg .x18 = BitVec.ofNat 64 (CR 0)
  mediumReg : s.getReg .x20 = medium 0
  pos : s.getReg .x21 = hi64 below
  r1 : s.getReg .x23 = mix40 a.low a.middle
  r2 : s.getReg .x24 = (b.low <<< 41) ||| mix40 a.middle a.high
  r3 : s.getReg .x25 = mix41 b.low b.middle
  r4 : s.getReg .x26 = mix41 b.middle b.high
  ctr : s.getReg .x27 = 0xc1f000

structure Volatile (s : MachineState) (a : Triple) : Prop where
  tr : s.getReg .x28 = 0x59000
  lf : s.getReg .x17 = 0x58000
  r0 : s.getReg .x7 = a.low <<< 40
  ptr : s.getReg .x6 = 0xaff000
  ct : s.getReg .x19 = BitVec.ofNat 64 (CT 0)
  inv : s.getReg .x29 = BitVec.ofNat 64 (inverse 0)
  lo : s.getReg .x16 = lo64 negative
  hi : s.getReg .x15 = hi64 negative

structure Core (s : MachineState) (p : Pos) (a b : Triple) (t i k : ℕ) : Prop where
  mem : Memory s p a t
  const : Constants s a b
  num : s.getMem 12711792 = BitVec.ofNat 64 i
  skip : s.getMem 2531696 = BitVec.ofNat 64 k
  kt : k ≤ 13
  bound : t < CT 0
  limit : i < CR 0

structure Ready (s : MachineState) (p : Pos) (a b : Triple) (t i k : ℕ) : Prop extends Core s p a b t i k where
  temps : Volatile s a
  pc : s.pc = 0x1fb4
  counter : s.getReg .x11 = BitVec.ofNat 64 i

theorem Ready.start (h : Ready s p a b t i k) : HashStart s p a b i :=
  ⟨⟨h.mem.tree,h.mem.leaf,h.temps.tr,h.temps.lf,h.temps.r0,h.const.r1,h.const.r2,h.const.r3,
    h.const.r4⟩,h.pc,h.const.fp,h.counter⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


open KeyRoot (Within)

variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

def tempRegs : List Reg := [.x5,.x10,.x11,.x12,.x13,.x14]

def preservedCore : List Reg :=
  [.x1,.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x19,.x22,.x28,.x29,.x30,.x31]

theorem Constants.keep (h : Constants s a b) (g : RegsPreserved preservedCore s u) : Constants u a b := by
  cases h
  constructor
  all_goals rw [g _ (by decide)];assumption


theorem Volatile.keep (h : Volatile s a) (g : RegsPreserved tempRegs s u) : Volatile u a := by
  cases h
  constructor
  all_goals rw [g _ (by decide)];assumption


theorem Core.keep (h : Core s p a b t i k) (g : RegsPreserved preservedCore s u)
    (m : ∀ q, free q → u.getMem q = s.getMem q) : Core u p a b t i k :=
  ⟨h.mem.keep (fun q hq => m q hq.1),h.const.keep g,
    (m _ (by unfold free;decide)).trans h.num,(m _ (by unfold free;decide)).trans h.skip,
    h.kt,h.bound,h.limit⟩

structure AfterHash (s u : MachineState) (p : Pos) (a b : Triple) (t i k : ℕ) (x : Answer) : Prop where
  received : Received u x
  core : Core u p a b t i k
  temps : Volatile u a
  frame : Frame s u

theorem AfterHash.params (h : AfterHash s u p a b t i k x) : MachineParams u t :=
  ⟨⟨h.core.const.fp,h.core.mem.belowLo,h.temps.ptr,h.core.mem.target,h.temps.ct,h.core.bound⟩,
    h.temps.inv,h.core.const.pos,h.temps.lo,h.temps.hi,h.core.const.sp,h.core.mem.books,h.core.mem.data⟩

theorem counter_hash (h : Ready s p a b t i k) (ha : a.Holds roots.1) (hb : b.Holds roots.2) :
    Within signImage s (ask (HT.wordBlock p 0 i roots)) 150 (fun u x => AfterHash s u p a b t i k x) := by
  obtain ⟨ss,hv,hq,hd,h5,rv⟩ := send h.start h.limit ha hb
  have hf : fetch signImage (sent s) = some (.base .ECALL) := by
    unfold fetch;rw [show (sent s).pc = 0x2004 from rfl];rfl
  refine (SimRun.steps_then ss (SimRun.of_hash hf h5 hv hq)).conseq (by decide) ?_
  rintro _ x _ ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sent s) x
  rw [hd] at hw
  have hm (q : Word) (hq : free q) : (writeHash (sent s) x).getMem q = s.getMem q := by
    rw [writeHash_getMem_ne,store h.start,storeBlock]
    · repeat' rw [if_neg (by intro e;subst q;exact absurd hq (by unfold free;decide))]
    all_goals rw [hd];intro e;subst q;exact absurd hq (by unfold free;decide)
  have gr : RegsPreserved tempRegs s (writeHash (sent s) x) := by
    intro r hr
    rw [writeHash_getReg]
    exact rv.mono (by simp [tempRegs]) r hr
  have core := h.toCore.keep (gr.mono (by simp [tempRegs,preservedCore])) hm
  exact ⟨⟨⟨(writeHash_pc _ _).trans (by rfl),core.const.fp,core.const.mask,
    core.const.mediumReg,core.mem.lowVal,hw.1,hw.2.1,hw.2.2.1⟩,core,h.temps.keep gr,
    fun q hq => hm q hq.1⟩,le_rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 4 instructions, 4 ordinary cycles. -/
def incrementCode : List (BitVec 32) := [
  0x770db583#32, 0x00158593#32, 0x76bdb823#32, 0x1525fc63#32]

shrincs_block incrementRun := symRun {noAlias := true} incrementCode 0x1fa4#64 4

theorem increment_at : CodeAt signImage 0x1fa4#64 incrementCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def checkOkCode : List (BitVec 32) := [
  0x02051e63#32]

shrincs_block checkOkRun := symRun {noAlias := true} checkOkCode 0x20c4#64 1

theorem checkOk_at : CodeAt signImage 0x20c4#64 checkOkCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def rejectCode : List (BitVec 32) := [
  0x0026a637#32, 0x17063503#32, 0xfff50593#32, 0x16b63823#32, 0x00098793#32,
  0x000b0813#32, 0xe9043983#32, 0x00aff337#32, 0xe8843383#32, 0x000588b7#32,
  0x00059e37#32, 0xe8043e83#32, 0xea0516e3#32]

shrincs_block rejectRun := symRun {noAlias := true} rejectCode 0x20c8#64 13

theorem reject_at : CodeAt signImage 0x20c8#64 rejectCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def giveUpCode : List (BitVec 32) := [
  0x0180006f#32]

shrincs_block giveUpRun := symRun {noAlias := true} giveUpCode 0x20fc#64 1

theorem giveUp_at : CodeAt signImage 0x20fc#64 giveUpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def readCtrCode : List (BitVec 32) := [
  0x00c1f537#32, 0x77053583#32]

shrincs_block readCtrRun := symRun {noAlias := true} readCtrCode 0x2100#64 2

theorem readCtr_at : CodeAt signImage 0x2100#64 readCtrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def lastCtrCode : List (BitVec 32) := [
  0x000b8537#32, 0x00c5051b#32, 0x00a59663#32]

shrincs_block lastCtrRun := symRun {noAlias := true} lastCtrCode 0x2108#64 3

theorem lastCtr_at : CodeAt signImage 0x2108#64 lastCtrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

def Out (s u : MachineState) (y : Option (ℕ × List ℕ)) : Prop :=
  Frame s u ∧ u.getReg .x2 = 16769088 ∧ u.getReg .x8 = 16769472 ∧
    match y with
    | none => u.pc = 0x2114
    | some (j,d) => u.pc = 0x211c ∧ j < CR 0 ∧ u.getMem 12711792 = BitVec.ofNat 64 j ∧
        LowerLeaf.Digits u 0 d

theorem Out.trans {y : Option (ℕ × List ℕ)} (h : Frame s u) (o : Out u v y) :
    Out s v y := ⟨h.trans o.1,o.2⟩

def Next (s : MachineState) (p : Pos) (a b : Triple) (t i k : ℕ) : Prop :=
  if i < CR 0 then Ready s p a b t i k
  else s.pc = 0x2108 ∧ s.getReg .x11 = BitVec.ofNat 64 (CR 0) ∧
    s.getReg .x2 = 16769088 ∧ s.getReg .x8 = 16769472

theorem next (h : Core s p a b t i k) (tr : Volatile s a) (pc : s.pc = 0x1fa4) :
    ∃ u, Steps signImage s 4 4 u ∧ Frame s u ∧ Next u p a b t (i+1) k := by
  have ho : incrementRun.res.obligs s := by
    simp only [Result.obligs,incrementRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.const.ctr]
    decide
  let u := incrementRun.res.toState s
  have hh : Steps signImage s 4 4 u := symRun_sound incrementRun increment_at s pc ho
  have g : RegsPreserved [.x11] s u := SymState.regsPreserved rfl s _
  have val : s.getMem ((0xc1f000:Word)+1904#64) = BitVec.ofNat 64 i := h.num
  have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := by
    exact bv_ofNat_add i 1
  have c : u.getReg .x11 = BitVec.ofNat 64 (i+1) := by
    simp only [u,Result.toState,SymState.toState_getReg,incrementRun.res,RegFile.get,E.eval,
      BinOp.eval,h.const.ctr,val,inc]
  have m (q : Word) (hq : q ≠ 12711792) : u.getMem q = s.getMem q := by
    have ne : q ≠ (0xc1f000:Word)+1904#64 := hq
    simp only [u,Result.toState,SymState.toState_getMem,incrementRun.res,memEval,Addr.eval,E.eval,
      h.const.ctr,if_neg ne]
  have fr : Frame s u := fun q hq => m q hq.2.1
  have lim := h.limit
  have bnd : CR 0 < 2^63 := by decide
  have p' : u.pc = if i+1 < CR 0 then 0x1fb4 else 0x2108 := by
    simp only [u,Result.toState,SymState.toState_pc,incrementRun.res,E.eval,BinOp.eval,
      CmpOp.eval,h.const.ctr,h.const.count,val,inc]
    have e : ((BitVec.ofNat 64 (i+1)).ult (BitVec.ofNat 64 (CR 0)) = true) ↔ i+1 < CR 0 := by
      rw [BitVec.ult_iff_toNat_lt,bv_ofNat_toNat_of_lt (by omega : i+1 < 2^64),
        bv_ofNat_toNat_of_lt (by omega : CR 0 < 2^64)]
    by_cases hlt : i+1 < CR 0
    · rw [e.mpr hlt,if_pos hlt];rfl
    · rw [Bool.eq_false_iff.mpr (mt e.mp hlt),if_neg hlt];rfl
  have co := h.const.keep (g.mono (by simp [preservedCore]))
  refine ⟨_,hh,fr,?_⟩
  unfold Next
  split
  · rename_i lt
    refine ⟨⟨h.mem.keep fr,co,?_,(m _ (by decide)).trans h.skip,h.kt,h.bound,lt⟩,
      tr.keep (g.mono (by simp [tempRegs])),p'.trans (if_pos lt),c⟩
    simp only [u,Result.toState,SymState.toState_getMem,incrementRun.res,memEval,Addr.eval,E.eval,
      BinOp.eval,h.const.ctr,val,inc,if_pos (show (12711792 : Word) = 0xc1f000+1904#64 by decide)]
  · rename_i nlt
    exact ⟨p'.trans (if_neg nlt),c.trans (congrArg _ (by omega)),co.sp,co.fp⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

theorem finish_test {j : ℕ} (pc : s.pc = 0x2108) (ctr : s.getReg .x11 = BitVec.ofNat 64 j)
    (hj : j ≤ CR 0) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = (if j < CR 0 then 0x211c else 0x2114) ∧
      RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  have hh := symRun_sound lastCtrRun lastCtr_at s pc (by trivial)
  have lim : CR 0 < 2^64 := by decide
  have eq : BitVec.ofNat 64 j ≠ 753676#64 ↔ j < CR 0 := by
    rw [Ne,BitVec.toNat_eq,bv_ofNat_toNat_of_lt (hj.trans_lt lim),
      show (753676#64).toNat = CR 0 by rfl]
    omega
  refine ⟨_,hh,?_,SymState.regsPreserved rfl s _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,lastCtrRun.res,E.eval,CmpOp.eval,ctr,
    bne_iff_ne]
  simp only [eq];split <;> rfl

theorem exhausted (h : Next s p a b t (CR 0) k) : ∃ u, Steps signImage s 3 3 u ∧ Out s u none := by
  rw [Next,if_neg (Nat.lt_irrefl _)] at h
  obtain ⟨u,hu,pu,g,m⟩ := finish_test h.1 h.2.1 le_rfl
  exact ⟨_,hu,fun q _ => congrFun m q,(g _ (by decide)).trans h.2.2.1,
    (g _ (by decide)).trans h.2.2.2,pu.trans (if_neg (Nat.lt_irrefl _))⟩

theorem return_branch (h : AtReturn s u x) :
    ∃ v, Steps signImage u 1 1 v ∧
      v.pc = (if HT.validDigits 0 (ds x) then 0x2100 else 0x20c8) ∧
      RegsPreserved [] u v ∧ v.mem = u.mem := by
  have hh := symRun_sound checkOkRun checkOk_at u h.pc (by trivial)
  refine ⟨_,hh,?_,SymState.regsPreserved rfl u _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,checkOkRun.res,E.eval,CmpOp.eval,h.result,Rank.resultWord]
  cases HT.validDigits 0 (ds x) <;> rfl

theorem accept (h : Core s p a b t i k) (pc : s.pc = 0x2100)
    (d : LowerLeaf.Digits s 0 (ds x)) :
    ∃ u, Steps signImage s 5 5 u ∧ Out s u (some (i,ds x)) := by
  have hh := symRun_sound readCtrRun readCtr_at s pc (by
    simp only [Result.obligs,readCtrRun.res,Oblig.all])
  let w := readCtrRun.res.toState s
  have g : RegsPreserved [.x10,.x11] s w := SymState.regsPreserved rfl s _
  have hw : w.getReg .x11 = BitVec.ofNat 64 i := h.num
  obtain ⟨u,hu,pu,gu,m⟩ := finish_test (s:=w) rfl hw h.limit.le
  have dg : LowerLeaf.Digits u 0 (ds x) :=
    ⟨d.size,d.bound,fun c hc => (congrFun m _).trans (d.data c hc),(congrFun m _).trans d.offset⟩
  exact ⟨_,hh.trans hu,fun q _ => congrFun m q,
    (gu _ (by decide)).trans ((g _ (by decide)).trans h.const.sp),
    (gu _ (by decide)).trans ((g _ (by decide)).trans h.const.fp),
    pu.trans (if_pos h.limit),h.limit,(congrFun m _).trans h.num,dg⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

def skipped (s : MachineState) := rejectRun.res.toState s

theorem skip (h : Core s p a b t i k) (pc : s.pc = 0x20c8)
    (hi : s.getReg .x19 = hi64 negative) (lo : s.getReg .x22 = lo64 negative) :
    Steps signImage s 13 13 (skipped s) ∧ Frame s (skipped s) ∧
    (if k = 0 then (skipped s).pc = 0x20fc ∧ (skipped s).getReg .x2 = 16769088 ∧
      (skipped s).getReg .x8 = 16769472 else
      (skipped s).pc = 0x1fa4 ∧ Core (skipped s) p a b t i (k-1) ∧ Volatile (skipped s) a) := by
  have fp := h.const.fp
  have ho : rejectRun.res.obligs s := by
    simp only [Result.obligs,rejectRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
    decide
  have g : RegsPreserved preservedCore s (skipped s) := SymState.regsPreserved rfl s _
  have me (q : Word) (n : q ≠ 2531696) : (skipped s).getMem q = s.getMem q := by
    have ne : q ≠ 2531696#64 := n
    simp only [skipped,Result.toState,SymState.toState_getMem,rejectRun.res,memEval,
      Addr.eval,E.eval,if_neg ne]
  have fr : Frame s (skipped s) := fun q hq => me q hq.2.2
  have co := h.const.keep g
  have val : s.getMem 2531696#64 = BitVec.ofNat 64 k := h.skip
  have kt := h.kt
  have nz : BitVec.ofNat 64 k ≠ 0#64 ↔ k ≠ 0 := by
    rw [Ne,BitVec.toNat_eq,bv_ofNat_toNat_of_lt (by omega : k < 2^64)]
    rfl
  have br : (skipped s).pc = if k = 0 then 0x20fc else 0x1fa4 := by
    simp only [skipped,Result.toState,SymState.toState_pc,rejectRun.res,E.eval,CmpOp.eval,
      val,bne_iff_ne,nz]
    by_cases eq : k = 0
    · subst k;rfl
    · rw [if_neg eq,if_pos eq]
      rfl
  refine ⟨symRun_sound rejectRun reject_at s pc ho,fr,?_⟩
  split
  · rename_i he
    exact ⟨br.trans (if_pos he),co.sp,co.fp⟩
  · rename_i ne
    refine ⟨br.trans (if_neg ne),⟨h.mem.keep fr,co,(me _ (by decide)).trans h.num,
      ?_,by omega,h.bound,h.limit⟩,?_⟩
    · have dec : BitVec.ofNat 64 k + 18446744073709551615#64 = BitVec.ofNat 64 (k-1) := by
        rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          BitVec.toNat_ofNat];omega
      simp only [skipped,Result.toState,SymState.toState_getMem,rejectRun.res,memEval,Addr.eval,
        E.eval,BinOp.eval,val,dec,if_pos (show (2531696:Word) = 2531696#64 by decide)]
    · constructor
      all_goals simp only [skipped,Result.toState,SymState.toState_getReg,rejectRun.res,RegFile.get,
        E.eval,BinOp.eval,fp,lo,hi]
      · rfl
      · rfl
      · exact h.mem.savedR
      · rfl
      · exact h.mem.savedCt
      · exact h.mem.savedInv

theorem give_up (pc : s.pc = 0x20fc) (sp : s.getReg .x2 = 16769088) (fp : s.getReg .x8 = 16769472) :
    ∃ v, Steps signImage s 1 1 v ∧ Out s v none :=
  ⟨_,symRun_sound giveUpRun giveUp_at s pc (by trivial),fun _ _ => rfl,sp,fp,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

theorem returnedCore (h : Core s p a b t i k) (r : AtReturn s u x) :
    Core u p a b t i k := by
  refine h.keep ?_ (fun q hq => r.mem q hq.1 hq.2.2)
  intro w hw
  have mem : w ∈ preserved ∨ w = .x0 := by
    cases w <;> first | decide | exact (hw (by decide)).elim
  rcases mem with hm|rfl
  · exact r.regs w hm (by intro e;subst w;exact hw (by decide))
      (by intro e;subst w;exact hw (by decide)) (by intro e;subst w;exact hw (by decide))
  · rfl

inductive Outcome (s v : MachineState) (p : Pos) (a b : Triple) (t i k : ℕ)
    (x : Answer) (n : ℕ) : Prop where
  | miss (he : hit 0 t x = none) (fr : Frame s v) (hv : Next v p a b t (i+1) k) (hc : n ≤ 48)
  | ok (he : hit 0 t x = some (ds x)) (hv : HT.validDigits 0 (ds x) = true)
      (o : Out s v (some (i,ds x))) (hc : n ≤ 2853)
  | stop (he : hit 0 t x = some (ds x)) (hv : HT.validDigits 0 (ds x) = false)
      (zero : k = 0) (o : Out s v none) (hc : n ≤ 2853)
  | retry (he : hit 0 t x = some (ds x)) (hv : HT.validDigits 0 (ds x) = false)
      (pos : k ≠ 0) (fr : Frame s v) (vnext : Next v p a b t (i+1) (k-1)) (hc : n ≤ 2853)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

theorem decide_hit (h : AfterHash s u p a b t i k x) :
    ∃ v j c, Steps signImage u j c v ∧ Outcome s v p a b t i k x (max j c) := by
  obtain ⟨w,j,c,sw,hw⟩ := classify h.received h.params
  cases hw with
  | miss he pc g m cost =>
    have cw := h.core.keep (g.mono (by simp [scratch,preservedCore])) (fun q _ => congrFun m q)
    have tr := h.temps.keep (g.mono (by simp [scratch,tempRegs]))
    obtain ⟨v,sv,fr,nv⟩ := next cw tr pc
    have fw : Frame u w := fun q _ => congrFun m q
    exact ⟨_,_,_,sw.trans sv,.miss he (h.frame.trans (fw.trans fr)) nv (by omega)⟩
  | matched he r cost =>
    obtain ⟨z,sz,pz,gz,mz⟩ := return_branch r
    have cz := (returnedCore h.core r).keep (gz.mono (by simp)) (fun q _ => congrFun mz q)
    have fz : Frame s z := h.frame.trans
      (fun q hq => (congrFun mz q).trans (r.mem q hq.1.1 hq.1.2.2))
    have run := sw.trans sz
    cases ok : HT.validDigits 0 (ds x) with
    | true =>
      rw [ok,if_pos rfl] at pz
      have dg : LowerLeaf.Digits z 0 (ds x) := ⟨r.digits.size,r.digits.bound,
        fun i hi => (congrFun mz _).trans (r.digits.data i hi),(congrFun mz _).trans r.digits.offset⟩
      obtain ⟨y,sy,oy⟩ := accept cz pz dg
      exact ⟨_,_,_,run.trans sy,.ok he ok (Out.trans fz oy) (by omega)⟩
    | false =>
      rw [ok,if_neg (by decide : ¬ false = true)] at pz
      obtain ⟨sy,fy,py⟩ := skip cz pz ((gz _ (by decide)).trans r.high)
        ((gz _ (by decide)).trans r.low)
      have step := run.trans sy
      split at py
      · rename_i zero
        obtain ⟨y,hy,oy⟩ := give_up py.1 py.2.1 py.2.2
        exact ⟨_,_,_,step.trans hy,.stop he ok zero (Out.trans (fz.trans fy) oy) (by omega)⟩
      · rename_i pos
        obtain ⟨v,hv,fv,nv⟩ := next py.2.1 py.2.2 py.1
        exact ⟨_,_,_,step.trans hv,.retry he ok pos ((fz.trans fy).trans fv) nv (by omega)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


open KeyRoot (Within)
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM)

variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

def allowance (f k : ℕ) := 198*f+2805*(k+1)+3

def program (p : Pos) (roots : Node × Node) (t f i k : ℕ) :=
  searchSkipM (fun j => asQuery (HT.wordBlock p 0 j roots))
    (hit 0 t) (HT.validDigits 0) f i k

/-- Each miss pays for one more hash and a counter increment.
Only a matched carry can invoke unranking, so its additional cost is
paid at most once for each remaining skip and the final trial. -/
theorem loop (ha : a.Holds roots.1) (hb : b.Holds roots.2) (f : ℕ)
    (h : Next s p a b t i k) (hi : i + f = CR 0) :
    Within signImage s (program p roots t f i k) (allowance f k) (Out s) := by
  induction f generalizing s i k with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    obtain ⟨v,hv,ov⟩ := exhausted h
    rw [program,searchSkipM]
    exact (Within.prefix_steps hv (Within.ret none ov) (e:=3) le_rfl le_rfl).weaken
      (by unfold allowance;omega) (fun _ _ => id)
  | succ f ih =>
    have hlt : i < CR 0 := by omega
    rw [Next,if_pos hlt] at h
    rw [program,searchSkipM.eq_def]
    dsimp only
    rw [show allowance (f+1) k = 150 + (48 + allowance f k) by unfold allowance;omega]
    refine (counter_hash h ha hb).bind ?_
    intro u x c
    obtain ⟨v,j,r,run,y⟩ := decide_hit c
    cases y with
    | miss he fr nv hc =>
      rw [he]
      dsimp only
      exact Within.prefix_steps run
        ((ih nv (by omega)).weaken le_rfl (fun _ _ z => Out.trans fr z))
        (e:=48) (by omega) (by omega)
    | ok he hv o hc =>
      rw [he]
      dsimp only
      rw [if_pos hv]
      exact (Within.prefix_steps run (Within.ret _ o) (e:=2853) (by omega) (by omega)).weaken
        (by unfold allowance;omega) (fun _ _ => id)
    | stop he hv zero o hc =>
      subst k
      rw [he]
      dsimp only
      rw [if_neg (by rw [hv];decide)]
      exact (Within.prefix_steps run (Within.ret _ o) (e:=2853) (by omega) (by omega)).weaken
        (by unfold allowance;omega) (fun _ _ => id)
    | retry he hv pos fr nv hc =>
      rw [he]
      dsimp only
      rw [if_neg (by rw [hv];decide)]
      cases k with
      | zero => exact (pos rfl).elim
      | succ k =>
        have recRun := ih (k:=k) nv (by omega)
        exact (Within.prefix_steps run recRun (e:=2853) (by omega) (by omega)).weaken
          (by unfold allowance;omega) (fun _ _ z => Out.trans fr z)

theorem counter (ha : a.Holds roots.1) (hb : b.Holds roots.2) (sib : Node)
    (h : Ready s p a b (sib.toNat % CT 0) 0 13) :
    Within signImage s (counterM p sib roots) (allowance (CR 0) 13) (Out s) :=
  loop ha hb (CR 0) (i:=0) (by rw [Next,if_pos (by decide)];exact h) (by decide)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Init (residueRun residue_at residue clobber)
theorem residue_mask (x : Word) :
    x <<< 32 >>> 32 = x &&& 0xffffffff := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_and]
  change _ = x.toNat &&& (2^32-1)
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem remainder {link : Word} (s : MachineState) (hp : s.pc = 0x1bbc)
    (hs : s.getReg .x2 = 16769088) (hr : s.getReg .x1 = link)
    (ret : link = 0x1ec4 ∨ link = 0x2234) :
    ∃ u, Steps signImage s 24 36 u ∧ u.pc = link ∧
      u.getReg .x10 = residue (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) ∧
      RegsPreserved clobber s u ∧ (∀ q : Word, q.toNat < 16769072 ∨ 16769088 ≤ q.toNat → u.getMem q = s.getMem q) := by
  have ho : residueRun.res.obligs s := by
    simp only [Result.obligs,residueRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have h := symRun_sound residueRun residue_at s hp ho
  refine ⟨_,h,?_,?_,?_,?_⟩
  · simp only [Result.toState,SymState.toState_pc,residueRun.res,E.eval,BinOp.eval,hr]
    rcases ret with rfl | rfl <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,residueRun.res,RegFile.get,E.eval,
      BinOp.eval,residue,Digits.part,Digits.join,show (0:Word) <<< 32 = 0#64 from rfl,BitVec.zero_or,
      show (32#64).toNat % 64 = 32 from rfl,residue_mask]
  · intro a ha
    by_cases hx : a = .x2
    · subst a
      simp only [Result.toState,SymState.toState_getReg,residueRun.res,RegFile.get,E.eval,
        BinOp.eval,hs]
    by_cases hy : a = .x8
    · subst a
      rfl
    exact SymState.regsPreserved (st := residueRun.res.st) (clob := [.x1,.x2,.x8,.x10,.x11,.x13]) rfl s _ a
      (by simp [clobber] at ha ⊢;tauto)
  · intro p hw
    simp only [Result.toState,SymState.toState_getMem,residueRun.res,memEval,
      Addr.eval,E.eval,hs]
    split_ifs <;> first | rfl | (exfalso;subst p;revert hw;decide)


theorem remainder_value {l : ℕ} (hl : l < 4) {s : MachineState} {sib : Node}
    (h : (⟨s.getReg .x10,s.getReg .x11,0⟩ : Triple).Holds sib)
    (ct : s.getReg .x12 = BitVec.ofNat 64 (CT l)) :
    residue (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) =
      BitVec.ofNat 64 (sib.toNat % CT l) := by
  have low : 0 < (s.getReg .x12).toNat := by rw [ct];interval_cases l <;> decide
  have small : (s.getReg .x12).toNat ≤ 2^32 := by rw [ct];interval_cases l <;> decide
  obtain ⟨hp,ht⟩ := (nx_bounds l hl).2.2.2
  have value : sib.toNat = (s.getReg .x10).toNat + (s.getReg .x11).toNat * 2^64 := by
    simpa using Triple.value h
  rw [BitVec.toNat_eq,Init.residue_val _ _ _ low small,ct,bv_ofNat_toNat_of_lt ht,
    bv_ofNat_toNat_of_lt ((Nat.mod_lt _ hp).trans ht),value]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 11 instructions, 11 ordinary cycles. -/
def loadSibCode : List (BitVec 32) := [
  0x00059537#32, 0xfb853583#32, 0xfb053503#32, 0x0026a6b7#32, 0x00d00613#32,
  0x16c6b823#32, 0x0000e637#32, 0xe9f6099b#32, 0x00098613#32, 0x00000097#32,
  0xd00080e7#32]

shrincs_block loadSibRun := symRun {noAlias := true} loadSibCode 0x1e98#64 11

theorem loadSib_at : CodeAt signImage 0x1e98#64 loadSibCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 53 instructions, 53 ordinary cycles. -/
def loadArgsCode : List (BitVec 32) := [
  0x00000593#32, 0x00aff337#32, 0xdaa33023#32, 0xf6843503#32, 0xf7043603#32,
  0xf7843683#32, 0xf8043703#32, 0xf8843783#32, 0xf9043803#32, 0x02851393#32,
  0x01855513#32, 0x02861893#32, 0x00a8ebb3#32, 0x01865613#32, 0x02869693#32,
  0x00c6e633#32, 0x02971513#32, 0x00c56c33#32, 0x01775713#32, 0x02979513#32,
  0x00e56cb3#32, 0x0177d793#32, 0x02981813#32, 0x00f86d33#32, 0x00090813#32,
  0x00048793#32, 0x00c1fdb7#32, 0x760db823#32, 0x000588b7#32, 0x00059e37#32,
  0x000104b7#32, 0xfff4849b#32, 0x00fff537#32, 0x04053e83#32, 0x4d9eb537#32,
  0x5775051b#32, 0x00f51513#32, 0x60b50a93#32, 0x00fff537#32, 0x05853503#32,
  0xeaa43023#32, 0x00fff537#32, 0x03053a03#32, 0x00fff537#32, 0x06053503#32,
  0xe8a43c23#32, 0x002a9a93#32, 0x000b8937#32, 0x00c9091b#32, 0xe9343823#32,
  0xe8743423#32, 0xe9d43023#32, 0x0200006f#32]

shrincs_block loadArgsRun := symRun {noAlias := true} loadArgsCode 0x1ec4#64 53

theorem loadArgs_at : CodeAt signImage 0x1ec4#64 loadArgsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

variable {sib : Node}
theorem mediumReg_data (h : ConstantData s) : s.getMem 16773168 = medium 0 := by
  rw [h _ (by decide)]
  exact image_word .signer 0 _ _ (by decide)
    (by change _ ≤ signData.length;rw [signData_length];decide) (by decide +kernel)

theorem negHigh_data (h : ConstantData s) : s.getMem 16773176 = hi64 negative := by
  rw [h _ (by decide)]
  exact image_word .signer 1 _ _ (by decide)
    (by change _ ≤ signData.length;rw [signData_length];decide) (by decide +kernel)

theorem reciprocal_data (h : ConstantData s) : s.getMem 16773184 = BitVec.ofNat 64 (inverse 0) := by
  rw [h _ (by decide)]
  exact image_word .signer 2 _ _ (by decide)
    (by change _ ≤ signData.length;rw [signData_length];decide) (by decide +kernel)

theorem rankLow_data (h : ConstantData s) : s.getMem 16773208 = lo64 below := by
  rw [h _ (by decide)]
  exact image_word .signer 5 _ _ (by decide)
    (by change _ ≤ signData.length;rw [signData_length];decide) (by decide +kernel)

theorem limitLow_data (h : ConstantData s) : s.getMem 16773216 = lastLow := by
  rw [h _ (by decide)]
  exact image_word .signer 6 _ _ (by decide)
    (by change _ ≤ signData.length;rw [signData_length];decide) (by decide +kernel)

theorem negLow_data (h : ConstantData s) : s.getMem 16773232 = lo64 negative := by
  rw [h _ (by decide)]
  exact image_word .signer 8 _ _ (by decide)
    (by change _ ≤ signData.length;rw [signData_length];decide) (by decide +kernel)

structure Entry (s : MachineState) (p : Pos) (sib : Node) (roots : Node × Node) : Prop where
  pc : s.pc = 0x1e98
  stack : s.getReg .x2 = 16769088
  frame : s.getReg .x8 = 16769472
  high : s.getReg .x9 = hi64 negative
  low : s.getReg .x18 = lo64 negative
  tree : (s.getMem 364528).toNat = HT.tree p 0
  leaf : (s.getMem 362016).toNat = HT.leaf p 0
  sib : (⟨s.getMem 364464,s.getMem 364472,0⟩ : Triple).Holds sib
  left : (loadNode s 16769320).Holds roots.1
  right : (loadNode s 16769344).Holds roots.2
  data : ConstantData s
  books : Init.Books s

def Before (s v : MachineState) := ∀ q : Word, (q.toNat < 16769072 ∨ 16769088 ≤ q.toNat) →
  q ≠ 2531696 → v.getMem q = s.getMem q

structure AtArgs (s v : MachineState) (t : ℕ) : Prop where
  pc : v.pc = 0x1ec4
  stack : v.getReg .x2 = 16769088
  frame : v.getReg .x8 = 16769472
  high : v.getReg .x9 = hi64 negative
  low : v.getReg .x18 = lo64 negative
  ct : v.getReg .x19 = BitVec.ofNat 64 (CT 0)
  result : v.getReg .x10 = BitVec.ofNat 64 t
  skips : v.getMem 2531696 = 13
  mem : Before s v

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

variable {sib : Node}
theorem at_args (h : Entry s p sib roots) :
    ∃ v, Steps signImage s 35 47 v ∧ AtArgs s v (sib.toNat % CT 0) := by
  let u := loadSibRun.res.toState s
  have hs : Steps signImage s 11 11 u := symRun_sound loadSibRun loadSib_at s h.pc (by
    simp only [Result.obligs,loadSibRun.res,Oblig.all])
  have g : RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x19] s u := SymState.regsPreserved rfl s _
  have me (q : Word) (hq : q ≠ 2531696) : u.getMem q = s.getMem q := by
    have ne : q ≠ 2531696#64 := hq
    simp only [u,Result.toState,SymState.toState_getMem,loadSibRun.res,memEval,Addr.eval,E.eval,if_neg ne]
  have sp := (g _ (by decide)).trans h.stack
  obtain ⟨v,hv,pc,value,gv,mv⟩ := remainder u rfl sp (link:=0x1ec4) rfl (Or.inl rfl)
  have word : (⟨u.getReg .x10,u.getReg .x11,0⟩ : Triple).Holds sib := h.sib
  refine ⟨_,hs.trans hv,pc,(gv _ (by decide)).trans sp,
    (gv _ (by decide)).trans ((g _ (by decide)).trans h.frame),
    (gv _ (by decide)).trans ((g _ (by decide)).trans h.high),
    (gv _ (by decide)).trans ((g _ (by decide)).trans h.low),
    (gv _ (by decide)).trans (by rfl),
    value.trans (remainder_value (by decide : 0 < 4) word rfl),
    (mv _ (by decide)).trans (by rfl),fun q hq ne => (mv q hq).trans (me q ne)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

def deck (s : MachineState) := loadArgsRun.res.toState s

def safe (q : Word) :=
  (q.toNat < 16769088 ∨ 16769128 ≤ q.toNat) ∧ q ≠ 11529632 ∧ q ≠ 12711792

theorem deck_steps (h : AtArgs s v t) : Steps signImage v 53 53 (deck v) := by
  apply symRun_sound loadArgsRun loadArgs_at v h.pc
  simp only [Result.obligs,loadArgsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
  decide

theorem deck_mem (h : AtArgs s v t) (q : Word) (hq : safe q) : (deck v).getMem q = v.getMem q := by
  rw [deck,Result.toState,SymState.toState_getMem]
  apply memEval_eq_of_ne
  simp only [loadArgsRun.res,List.forall_mem_cons,Addr.eval,E.eval,h.frame]
  repeat' apply And.intro
  all_goals first | (intro e;subst q;exact absurd hq (by unfold safe;decide)) | simp

theorem deck_data (h : AtArgs s v t) (c : ConstantData s) : ConstantData v := by
  intro q hq
  exact (h.mem q (.inr (by omega)) (by intro e;subst q;exact absurd hq (by decide))).trans (c q hq)

theorem deck_regs (h : AtArgs s v t) (c : ConstantData v) :
    Constants (deck v) (loadNode v 16769320) (loadNode v 16769344) ∧
    Volatile (deck v) (loadNode v 16769320) := by
  have hm : v.getMem 16773168#64 = medium 0 := mediumReg_data c
  have inv : v.getMem 16773184#64 = BitVec.ofNat 64 (inverse 0) := reciprocal_data c
  have fp : v.getReg .x8 = 16769472#64 := h.frame
  constructor <;> constructor
  all_goals simp only [deck,Result.toState,SymState.toState_getReg,loadArgsRun.res,RegFile.get,E.eval,
    BinOp.eval,fp,h.stack,h.low,h.high,h.ct,hm,inv,BitVec.reduceAdd]
  all_goals rfl

theorem deck_map (h : AtArgs s v t) (c : ConstantData v) (q : Word) :
    (deck v).getMem q =
      if q = 16769088#64 then BitVec.ofNat 64 (inverse 0) else
      if q = 16769096#64 then (loadNode v 16769320).low <<< 40 else
      if q = 16769104#64 then BitVec.ofNat 64 (CT 0) else
      if q = 16769112#64 then lastLow else
      if q = 16769120#64 then lo64 below else
      if q = 12711792#64 then 0 else
      if q = 11529632#64 then BitVec.ofNat 64 t else v.getMem q := by
  have fp : v.getReg .x8 = 16769472#64 := h.frame
  have hl : v.getMem 16773216#64 = lastLow := limitLow_data c
  have hr : v.getMem 16773208#64 = lo64 below := rankLow_data c
  have inv : v.getMem 16773184#64 = BitVec.ofNat 64 (inverse 0) := reciprocal_data c
  simp only [deck,Result.toState,SymState.toState_getMem,loadArgsRun.res,memEval,Addr.eval,
    E.eval,BinOp.eval,fp,h.ct,h.result,BitVec.reduceAdd,hl,hr,inv]
  rfl

theorem deck_stored (h : AtArgs s v t) (c : ConstantData v) :
    (deck v).getMem 16769112#64 = lastLow ∧
    (deck v).getMem 16769120#64 = lo64 below ∧
    (deck v).getMem 11529632#64 = BitVec.ofNat 64 t ∧
    (deck v).getMem 16769104#64 = BitVec.ofNat 64 (CT 0) ∧
    (deck v).getMem 16769096#64 = (loadNode v 16769320).low <<< 40 ∧
    (deck v).getMem 16769088#64 = BitVec.ofNat 64 (inverse 0) ∧
    (deck v).getMem 12711792#64 = 0 := by
  repeat' apply And.intro
  all_goals rw [deck_map h c];rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


open KeyRoot (Within)

variable {s u v : MachineState} {x : Answer} {t i k : ℕ}
variable {p : Pos} {a b : Triple} {roots : Node × Node}

variable {sib : Node}

theorem prepare (h : Entry s p sib roots) (hv : AtArgs s v t) (ht : t < CT 0) :
    Ready (deck v) p (loadNode v 16769320) (loadNode v 16769344) t 0 13 := by
  have c := deck_data hv h.data
  obtain ⟨co,vol⟩ := deck_regs hv c
  obtain ⟨ll,rl,tr,ct,sr,inv,num⟩ := deck_stored hv c
  have keep (q : Word) (hq : safe q) (hs : q.toNat < 16769072 ∨ 16769088 ≤ q.toNat)
      (ne : q ≠ 2531696) : (deck v).getMem q = s.getMem q :=
    (deck_mem hv q hq).trans (hv.mem q hs ne)
  have high : ConstantData (deck v) := by
    intro q hq
    apply Eq.trans _ (c q hq)
    refine deck_mem hv q ⟨.inr (by omega),?_,?_⟩
    all_goals intro e;subst q;exact absurd hq (by decide)
  have books : Init.Books (deck v) := by
    refine h.books.keep (fun q low hi => keep q ⟨.inl (by omega),?_,?_⟩ (.inl (by omega)) ?_)
    all_goals intro e;subst q;first | exact absurd low (by decide) | exact absurd hi (by decide)
  refine ⟨⟨⟨?_,?_,high,books,ll,rl,tr,ct,sr,inv⟩,co,num,
    (deck_mem hv _ (by unfold safe;decide)).trans hv.skips,le_rfl,ht,by decide⟩,vol,rfl,rfl⟩
  · rw [keep _ (by unfold safe;decide) (by decide) (by decide),h.tree]
  · rw [keep _ (by unfold safe;decide) (by decide) (by decide),h.leaf]

theorem held (hv : AtArgs s v t) {q : Word} {node : Node} (h : (loadNode s q).Holds node)
    (h0 : 16769088 ≤ q.toNat) (h1 : q.toNat < 16770000) : (loadNode v q).Holds node := by
  have m (a : Word) (ha : 16769088 ≤ a.toNat) : v.getMem a = s.getMem a :=
    hv.mem _ (.inr ha) (by intro e;subst a;exact absurd ha (by decide))
  rw [loadNode,m q h0,m (q+8#64) (by rw [BitVec.toNat_add,show (8#64).toNat = 8 by rfl];omega),
    m (q+16#64) (by rw [BitVec.toNat_add,show (16#64).toNat = 16 by rfl];omega)]
  exact h

def unchanged (q : Word) := fixed q ∧ safe q

def Finished (s u : MachineState) (y : Option (ℕ × List ℕ)) : Prop :=
  (∀ q : Word, unchanged q → u.getMem q = s.getMem q) ∧ u.getReg .x2 = 16769088 ∧
    u.getReg .x8 = 16769472 ∧
    match y with
    | none => u.pc = 0x2114
    | some (j,d) => u.pc = 0x211c ∧ j < CR 0 ∧ u.getMem 12711792 = BitVec.ofNat 64 j ∧
        LowerLeaf.Digits u 0 d

theorem run_counter (h : Entry s p sib roots) :
    Within signImage s (counterM p sib roots) 149267221 (Finished s) := by
  obtain ⟨v,hv,z⟩ := at_args h
  have ready := prepare h z (Nat.mod_lt _ (by decide))
  have r := counter (roots:=roots) (held z h.left (by decide) (by decide))
    (held z h.right (by decide) (by decide)) sib ready
  refine (Within.prefix_steps (hv.trans (deck_steps z)) r (e:=100) (by decide) le_rfl).weaken
    (by decide) ?_
  rintro u x ⟨fr,rest⟩
  refine ⟨?_,rest⟩
  intro q hq
  exact (fr q hq.1).trans ((deck_mem z q hq.2).trans
    (z.mem q (by have := hq.1.1.1;omega) hq.1.2.2))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Counter
