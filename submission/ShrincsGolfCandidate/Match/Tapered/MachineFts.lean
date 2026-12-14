import ShrincsGolfCandidate.Match.Tapered.MachineWalk

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace FtsVerify
open Routing Limbs Contest RingWalk

/-- 40 instructions, 40 ordinary cycles. -/
def frameCode : List (BitVec 32) := [
  0xf0010113#32, 0x0e113c23#32, 0x0e813823#32, 0x0e913423#32, 0x0f213023#32,
  0x0d313c23#32, 0x0d413823#32, 0x0d513423#32, 0x0d613023#32, 0x0b713c23#32,
  0x0b813823#32, 0x0b913423#32, 0x0ba13023#32, 0x09b13c23#32, 0x10010413#32,
  0xf0a43023#32, 0xfff00513#32, 0x00755a13#32, 0x000129b7#32, 0xf8098993#32,
  0x18898a93#32, 0x1889b603#32, 0x00010cb7#32, 0x010c8c93#32, 0x028cb503#32,
  0x000124b7#32, 0x29848493#32, 0x020cb583#32, 0x1884b683#32, 0xf4a43423#32,
  0x018cb503#32, 0xf4b43023#32, 0x00600b13#32, 0x40db0733#32, 0xf2a43c23#32,
  0xf2040513#32, 0x03100593#32, 0x00200693#32, 0xf3840793#32, 0x03100913#32]

shrincs_block frameRun := symRun {noAlias := true} frameCode 0x1000#64 40

theorem frame_at : CodeAt verifyImage 0x205c#64 frameCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- Working regions consist of ringWalk's 144-byte frame and the FTS
scratch nodes, query and answer. The return pointer lies between them. -/
def Safe (a : Word) : Prop :=
  a.toNat < 16319936 ∨ (16320080 ≤ a.toNat ∧ a.toNat < 16320088) ∨
    16320232 ≤ a.toNat

def Quiet (s u : MachineState) : Prop := ∀ a, Safe a → u.getMem a = s.getMem a

theorem Quiet.trans {s t u : MachineState} (h : Quiet s t) (g : Quiet t u) : Quiet s u :=
  fun a ha => (g a ha).trans (h a ha)

def digit (j : ℕ) : Word := BitVec.ofNat 64 (65552 + 24*j)

structure Given (s : MachineState) (r : Route) (o : Opening) (other : Node) : Prop where
  pos : (s.getMem 0x11d88).toNat = r.pos.val
  root : (s.getMem (cell 0x11df0 0)).toNat = r.root.toNat
  bits : ∀ j, j < 49 → (s.getMem (cell 0x11df0 (j+1))).toNat = (r.branch j).toNat
  rows : Rows s 0x11df0 r 49
  depths : ∀ j, j < 50 → (s.getMem (cell 0x11df0 (149+j))).toNat = (r.depth j).val
  cut : NodeAt s (digit 1) o.privateCut
  edge : ∀ j, j < 49 → NodeAt s (digit (j+2)) (o.edge j)
  peer : NodeAt s (digit 0) other

theorem digit_nat {j : ℕ} (hj : j ≤ 50) : (digit j).toNat = 65552 + 24*j := by
  simp only [digit,BitVec.toNat_ofNat]
  omega

theorem given_of_mem {s u : MachineState} {r : Route} {o : Opening} {y : Node}
    (h : Given s r o y) (hm : ∀ a : Word, a.toNat < 16319936 → u.getMem a = s.getMem a) :
    Given u r o y := by
  have tab (j : ℕ) (hj : j < 199) : u.getMem (cell 0x11df0 j) = s.getMem (cell 0x11df0 j) :=
    hm _ (by rw [cell_nat (by unfold room; decide : room 0x11df0 199) hj.le,show (0x11df0 : Word).toNat = 73200 by rfl];omega)
  have val (j : ℕ) (hj : j ≤ 50) (x : Node) (hx : NodeAt s (digit j) x) :
      NodeAt u (digit j) x := by
    have he := digit_nat hj
    rwa [NodeAt,hm _ (by omega),hm _ (by rw [BitVec.toNat_add,show (8#64).toNat = 8 by rfl,he,Nat.mod_eq_of_lt (by omega)];omega),
      hm _ (by rw [BitVec.toNat_add,show (16#64).toNat = 16 by rfl,he,Nat.mod_eq_of_lt (by omega)];omega)]
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,val 1 (by decide) _ h.cut,fun j hj =>
    val _ (by omega) _ (h.edge j hj),val 0 (by decide) _ h.peer⟩
  · rw [hm _ (by decide)]; exact h.pos
  · rw [tab _ (by decide)]; exact h.root
  · intro j hj; rw [tab _ (by omega)]; exact h.bits _ hj
  · intro j hj; rw [tab _ (by omega)]; exact h.rows.indices _ hj
  · intro j hj; rw [tab _ (by omega)]; exact h.rows.siblings _ hj
  · intro j hj; rw [tab _ (by omega)]; exact h.depths _ hj

theorem Given.keep {s u : MachineState} {r : Route} {o : Opening} {y : Node}
    (h : Given s r o y) (hm : Quiet s u) : Given u r o y :=
  given_of_mem h (fun a ha => hm a (.inl ha))

def framed (s : MachineState) := frameRun.res.st.toState s 0x20fc

theorem frame_steps (s : MachineState) (hp : s.pc = 0x205c) (hs : s.getReg .x2 = 16320336) :
    Steps verifyImage s 40 40 (framed s) := by
  have ho : frameRun.res.obligs s := by
    simp only [Result.obligs,frameRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    repeat' apply And.intro
    all_goals decide
  exact symRun_reloc frameRun rfl frame_at s hp ho

theorem frame_keeps (s : MachineState) (hs : s.getReg .x2 = 16320336) (a : Word)
    (ha : a.toNat < 16319936 ∨ 16320336 ≤ a.toNat) :
    (framed s).getMem a = s.getMem a := by
  rw [framed,SymState.toState_getMem]
  apply memEval_eq_of_ne
  simp only [frameRun.res,List.forall_mem_cons,
    Addr.eval,E.eval,hs]
  repeat' apply And.intro
  all_goals first | (intro he; subst a; exact absurd ha (by decide)) | simp


def workA : Word := 16320112
def workB : Word := 16320088
def tmp : Word := 16320136

structure Prepared (s : MachineState) (dst : Word) (d : Site) (n : ℕ) (x : Node) : Prop where
  sp : s.getReg .x2 = 16320080
  out : s.getReg .x10 = dst
  lvl : (s.getReg .x11).toNat = d.layer
  idx : (s.getReg .x12).toNat = d.idx
  op : (s.getReg .x13).toNat = d.op
  start : (s.getReg .x14).toNat = 6-n
  src : s.getReg .x15 = tmp
  pos : (s.getMem 0x11d88).toNat = d.pos.val
  node : NodeAt s tmp x

structure BottomRegs (s : MachineState) : Prop where
  fp : s.getReg .x8 = 16320336
  dep : s.getReg .x9 = 0x12298
  layer : s.getReg .x18 = 49
  base : s.getReg .x19 = 0x11f80
  mask : s.getReg .x20 = 0x1ffffffffffffff
  ptr : s.getReg .x21 = 0x12108
  six : s.getReg .x22 = 6
  digits : s.getReg .x25 = 0x10010

theorem from_six (a : Word) {n : ℕ} (ha : a.toNat = n) (hn : n ≤ 6) :
    ((6 : Word) - a).toNat = 6-n := by
  rw [BitVec.toNat_sub,ha,show (6 : Word).toNat = 6 by rfl]
  omega


theorem copy_node {s u : MachineState} {p t : Word} {x : Node} (h : NodeAt s p x)
    (co : u.getMem t = s.getMem p ∧ u.getMem (t+8#64) = s.getMem (p+8#64) ∧
      u.getMem (t+16#64) = s.getMem (p+16#64)) : NodeAt u t x := by
  rw [NodeAt,co.1,co.2.1,co.2.2]
  exact h

def frameWord (s : MachineState) (sp a : Word) : Word :=
  if a = sp+18446744073709551416#64 then s.getMem 65576#64 else
  if a = sp+18446744073709551424#64 then s.getMem 65584#64 else
  if a = sp+18446744073709551432#64 then s.getMem 65592#64 else
  if a = sp+18446744073709551360#64 then s.getReg .x10 else
  if a = sp+18446744073709551512#64 then s.getReg .x27 else
  if a = sp+18446744073709551520#64 then s.getReg .x26 else
  if a = sp+18446744073709551528#64 then s.getReg .x25 else
  if a = sp+18446744073709551536#64 then s.getReg .x24 else
  if a = sp+18446744073709551544#64 then s.getReg .x23 else
  if a = sp+18446744073709551552#64 then s.getReg .x22 else
  if a = sp+18446744073709551560#64 then s.getReg .x21 else
  if a = sp+18446744073709551568#64 then s.getReg .x20 else
  if a = sp+18446744073709551576#64 then s.getReg .x19 else
  if a = sp+18446744073709551584#64 then s.getReg .x18 else
  if a = sp+18446744073709551592#64 then s.getReg .x9 else
  if a = sp+18446744073709551600#64 then s.getReg .x8 else
  if a = sp+18446744073709551608#64 then s.getReg .x1 else
  s.getMem a

theorem frame_word (s : MachineState) (hs : s.getReg .x2 = 16320336) (a : Word) :
    (framed s).getMem a = frameWord s 16320336 a := by
  rw [framed,SymState.toState_getMem]
  simp only [frameRun.res,memEval,Addr.eval,E.eval,hs]
  rfl

theorem frame_copy (s : MachineState) (hs : s.getReg .x2 = 16320336) :
    (framed s).getMem tmp = s.getMem (digit 1) ∧
    (framed s).getMem (tmp+8#64) = s.getMem (digit 1+8#64) ∧
    (framed s).getMem (tmp+16#64) = s.getMem (digit 1+16#64) := by
  rw [frame_word s hs,frame_word s hs,frame_word s hs]
  exact ⟨rfl,rfl,rfl⟩

theorem frame_setup {s : MachineState} {r : Route} {o : Opening} {y : Node}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) :
    BottomRegs (framed s) ∧ Prepared (framed s) workA (terminal r (r.index 49))
      (r.depth 49).val o.privateCut := by
  have hh := given_of_mem h (fun a ha => frame_keeps s hs a (.inl ha))
  have ht := copy_node h.cut (frame_copy s hs)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,hh.pos,ht⟩⟩
  all_goals simp only [framed,SymState.toState_getReg,frameRun.res,RegFile.get,E.eval,BinOp.eval,hs]
  all_goals try decide
  · rfl
  · change (s.getMem 73992#64).toNat = r.index 49
    rw [show 73992#64 = cell 0x11df0 (50+49) by decide]
    exact h.rows.indices 49 le_rfl
  · rfl
  · rw [show 74784#64 = cell 0x11df0 (149+49) by decide]
    exact from_six _ (h.depths 49 (by decide)) (by omega)

def Jumps (s : MachineState) (ret : Word) : Prop :=
  ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = startPC .verifier ∧
    u.getReg .x1 &&& ~~~1#64 = ret ∧ RegsPreserved [.x1] s u ∧ u.mem = s.mem

theorem terminal_jump (s : MachineState) (hp : s.pc = 0x20fc) :
    Jumps s 0x2104 := by
  let v := execInstrBr s (.AUIPC .x1 1)
  have hf : fetch verifyImage s = some (.base (.AUIPC .x1 1)) := by unfold fetch;rw [hp];rfl
  have h : Steps verifyImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x2100 := by change s.pc + 4 = _; rw [hp]; rfl
  have hv : fetch verifyImage v = some (.base (.JALR .x1 .x1 0xcf4)) := by unfold fetch;rw [pv];rfl
  have h2 : Steps verifyImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0xcf4)) :=
    Steps.step hv rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,rfl⟩
  · simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),hp]
    rfl
  · change (v.pc + 4) &&& ~~~1#64 = _
    rw [pv]; rfl
  · intro r hr
    have ne : r ≠ .x1 := by simpa using hr
    simp only [v,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

theorem along_jump (s : MachineState) (hp : s.pc = 0x2234) :
    Jumps s 0x223c := by
  let v := execInstrBr s (.AUIPC .x1 1)
  have hf : fetch verifyImage s = some (.base (.AUIPC .x1 1)) := by unfold fetch;rw [hp];rfl
  have h : Steps verifyImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x2238 := by change s.pc + 4 = _; rw [hp]; rfl
  have hv : fetch verifyImage v = some (.base (.JALR .x1 .x1 0xbbc)) := by unfold fetch;rw [pv];rfl
  have h2 : Steps verifyImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0xbbc)) :=
    Steps.step hv rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,rfl⟩
  · simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),hp]
    rfl
  · change (v.pc + 4) &&& ~~~1#64 = _
    rw [pv]; rfl
  · intro r hr
    have ne : r ≠ .x1 := by simpa using hr
    simp only [v,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

theorem across_jump (s : MachineState) (hp : s.pc = 0x2270) :
    Jumps s 0x2278 := by
  let v := execInstrBr s (.AUIPC .x1 1)
  have hf : fetch verifyImage s = some (.base (.AUIPC .x1 1)) := by unfold fetch;rw [hp];rfl
  have h : Steps verifyImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x2274 := by change s.pc + 4 = _; rw [hp]; rfl
  have hv : fetch verifyImage v = some (.base (.JALR .x1 .x1 0xb80)) := by unfold fetch;rw [pv];rfl
  have h2 : Steps verifyImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0xb80)) :=
    Steps.step hv rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,rfl⟩
  · simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),hp]
    rfl
  · change (v.pc + 4) &&& ~~~1#64 = _
    rw [pv]; rfl
  · intro r hr
    have ne : r ≠ .x1 := by simpa using hr
    simp only [v,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

theorem stack_free {a : Word} (ha : a.toNat < 16319936 ∨ 16320080 ≤ a.toNat) :
    outsideFrame 16320080 a := by
  intro n hn hi he
  rw [he, back_nat (by unfold FrameOK; decide) _ hi hn,
    show (16320080 : Word).toNat = 16320080 by rfl] at ha
  omega

theorem safe_ne {a p : Word} (ha : Safe a)
    (hp : p = tmp ∨ p = workA ∨ p = workB) : untouched a p := by
  rcases hp with rfl|rfl|rfl <;> unfold untouched <;> refine ⟨?_,?_,?_⟩ <;>
    intro he <;> subst a <;> exact absurd ha (by unfold Safe; decide)

def temps : List Reg := .x1 :: RingWalk.clobbers

structure Returned (s u : MachineState) (ret dst : Word) (x : Node) : Prop where
  pc : u.pc = ret
  regs : RegsPreserved temps s u
  output : NodeAt u dst x
  keep : Quiet s u
  first : dst = workB → ∀ z, NodeAt s workA z → NodeAt u workA z


theorem through_call {s : MachineState} {d : Site} {n : ℕ} {ret dst : Word} {x : Node}
    (h : Prepared s dst d n x) (hd : d.Valid) (hn : n ≤ 6) (hj : Jumps s ret)
    (ho : dst = workA ∨ dst = workB) :
    SimRun verifyImage s (walk ask d n (6-n) x) (45 + 52*n)
      (fun u z c => Returned s u ret dst z ∧ c.calls = n ∧ c.blocks = n ∧
        c.cycles ≤ 45 + 191*n) := by
  obtain ⟨v,hv,pv,link,rv,mem⟩ := hj
  have mv (a : Word) : v.getMem a = s.getMem a := congrFun mem a
  have vsp := (rv .x2 (by decide)).trans h.sp
  have vo := (rv .x10 (by decide)).trans h.out
  have vs : v.getReg (nodeReg .verifier) = tmp := (rv _ (by decide)).trans h.src
  have hx : NodeAt v tmp x := copy_node h.node ⟨mv _,mv _,mv _⟩
  have cv : Call .verifier v d (6-n) 6 x := by
    refine ⟨⟨?_,?_,?_,?_,rfl,?_,?_,?_⟩,pv,?_,?_,?_,?_,?_⟩
    · rw [rv _ (by decide)];exact h.lvl
    · rw [rv _ (by decide)];exact h.idx
    · rw [rv _ (by decide)];exact h.op
    · rw [rv _ (by decide)];exact h.start
    · rw [mv];exact h.pos
    · rw [vs];unfold accessible;decide
    · rw [vs];exact hx
    · rw [vo];rcases ho with rfl|rfl <;> unfold accessible <;> decide
    · rw [vsp];unfold FrameOK;decide
    · rw [vsp,vs];exact ⟨stack_free (by decide),stack_free (by decide),stack_free (by decide)⟩
    · rw [vsp];exact stack_free (by decide)
    · rw [vs];unfold untouched;decide
  have hh := RingWalk.run .verifier v d (6-n) 6 n x hd cv le_rfl (by omega)
  refine (SimRun.steps_then hv hh).conseq (by omega) ?_
  rintro u z c ⟨fee,⟨hu,cu,bu,tu⟩,_,rfl⟩ _
  have mu := hu.mem
  rw [vsp,vs,vo] at mu
  have out := hu.output
  rw [vo] at out
  refine ⟨⟨hu.pc.trans link,rv.trans hu.regs (by simp [temps,clobbers]) (by simp [temps,clobbers]),
    out,?_,?_⟩,?_,?_,?_⟩
  · intro a ha
    rw [mu a (stack_free (by unfold Safe at ha;omega)) (safe_ne ha (.inl rfl))
      (safe_ne ha (.inr ho)),mv]
  · intro he y hy
    rw [he] at mu
    apply copy_node hy
    refine ⟨?_,?_,?_⟩ <;> rw [mu _ (stack_free (by decide)) (by unfold untouched;decide)
      (by unfold untouched;decide),mv]
  · simp [ExecCost.add,cu]
  · simp [ExecCost.add,bu]
  · change 2 + fee.cycles ≤ _
    split at tu <;> omega


structure AtBottom (s u : MachineState) (z : Node) : Prop where
  pc : u.pc = 0x2104
  sp : u.getReg .x2 = 16320080
  regs : BottomRegs u
  node : NodeAt u workA z
  keep : Quiet (framed s) u

theorem first_walk {s : MachineState} {r : Route} {o : Opening} {y : Node}
    (h : Given s r o y) (hp : s.pc = 0x205c) (hs : s.getReg .x2 = 16320336) :
    SimRun verifyImage s
      (walk ask (terminal r (r.index 49)) (r.depth 49).val (6-(r.depth 49).val) o.privateCut)
      (85 + 52*(r.depth 49).val)
      (fun u z c => AtBottom s u z ∧ c.calls = (r.depth 49).val ∧
        c.blocks = (r.depth 49).val ∧ c.cycles ≤ 85 + 191*(r.depth 49).val) := by
  have st := frame_steps s hp hs
  obtain ⟨regs,prep⟩ := frame_setup h hs
  have hv : (terminal r (r.index 49)).Valid :=
    ⟨le_rfl,index_bound r _,by change 2 ≤ 4;decide,by change 0 < 6;decide⟩
  have hx := through_call prep hv (by omega) (terminal_jump _ rfl) (.inl rfl)
  refine (SimRun.steps_then st hx).conseq (by omega) ?_
  rintro u z c ⟨fee,⟨hu,cu,bu,tu⟩,_,rfl⟩ _
  have rr := hu.regs
  refine ⟨⟨hu.pc,(rr _ (by decide)).trans prep.sp,
    ⟨(rr _ (by decide)).trans regs.fp,(rr _ (by decide)).trans regs.dep,
     (rr _ (by decide)).trans regs.layer,(rr _ (by decide)).trans regs.base,
     (rr _ (by decide)).trans regs.mask,(rr _ (by decide)).trans regs.ptr,
     (rr _ (by decide)).trans regs.six,(rr _ (by decide)).trans regs.digits⟩,
    hu.output,hu.keep⟩,?_,?_,?_⟩
  · simp [ExecCost.add,cu]
  · simp [ExecCost.add,bu]
  · change 40 + fee.cycles ≤ _
    omega

end FtsVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace FtsVerify
open Routing Limbs Contest RingWalk

/-- Three RV64 words representing a node in the 129-bit alphabet. -/
structure Triple where
  low : Word
  middle : Word
  high : Word

def Triple.Holds (t : Triple) (x : Node) : Prop :=
  registers t.low t.middle t.high = x ∧ t.high.toNat < 2

def loadNode (s : MachineState) (p : Word) : Triple :=
  ⟨s.getMem p,s.getMem (p+8#64),s.getMem (p+16#64)⟩

theorem Triple.value {t : Triple} {x : Node} (h : t.Holds x) :
    x.toNat = t.low.toNat + (t.middle.toNat + t.high.toNat * 2^64) * 2^64 := by
  rw [← h.1,registers,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have := t.low.isLt
  have := t.middle.isLt
  have := h.2
  omega

def blend9 (x y : Word) := (y <<< 9) ||| (x >>> 55)

theorem blend9_spec (x y : Word) :
    (blend9 x y).toNat = x.toNat / 2^55 + y.toNat % 2^55 * 2^9 := by
  have h : (x >>> 55).toNat < 2^9 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have := x.isLt;omega
  rw [blend9,BitVec.or_comm,concatenate _ _ 9 55 rfl h,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

def payload (tag pos : Word) (a b : Triple) : ℕ → Word
  | 0 => tag
  | 1 => (pos >>> 32) ||| (a.low <<< 8)
  | 2 => blend a.low a.middle
  | 3 => blend a.middle a.high ||| (b.low <<< 9)
  | 4 => blend9 b.low b.middle
  | 5 => blend9 b.middle b.high
  | _ => 0

def HeaderOK (tag : Word) (d : Site) : Prop :=
  tag.toNat = 64 + siteTag d + d.pos.val % 2^32 * 2^32

theorem payload_correct (d : Site) (x y : Node) (tag pos : Word) (a b : Triple)
    (hd : d.Valid) (hs : d.step = 0) (ht : HeaderOK tag d) (hp : pos.toNat = d.pos.val)
    (ha : a.Holds x) (hb : b.Holds y) :
    S2795.Wire.packWords 8 (payload tag pos a b) = wire d x y := by
  have he : (S2795.Wire.packWords 8 (payload tag pos a b)).toNat =
      tag.toNat + ((pos >>> 32) ||| (a.low <<< 8)).toNat * 2^64 +
      (blend a.low a.middle).toNat * 2^128 +
      (blend a.middle a.high ||| (b.low <<< 9)).toNat * 2^192 +
      (blend9 b.low b.middle).toNat * 2^256 + (blend9 b.middle b.high).toNat * 2^320 := by
    simp only [S2795.Wire.packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num [payload,show (0 : Word).toNat = 0 from rfl]
  have hp' : (pos >>> 32).toNat = d.pos.val / 2^32 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hp]
  have hv : d.pos.val < 2^37 := lt_trans d.pos.isLt (by decide)
  have hh := ha.2
  have hh' := hb.2
  have hm : (blend a.middle a.high).toNat < 2^9 := by
    rw [blend_spec];have := a.middle.isLt;omega
  apply BitVec.eq_of_toNat_eq
  unfold HeaderOK at ht
  rw [he,ht,concatenate _ _ 8 56 rfl (by omega),hp',blend_spec,concatenate _ _ 9 55 rfl hm,
    blend_spec,blend9_spec,blend9_spec,wire_exact hd,blockNum,Site.addr,hs,
    Triple.value ha,Triple.value hb,siteTag]
  omega

def botTag (idx pos : Word) := (idx <<< 14) ||| (pos <<< 32) ||| 0xc003140#64

theorem bot_tag (r : Route) (i p : Word) (hi : i.toNat = r.index 49)
    (hp : p.toNat = r.pos.val) : HeaderOK (botTag i p) (bottom r (r.index 49)) := by
  have hb := index_bound r 49
  have hx : (12608#64 ||| (i <<< 14)).toNat = 12608 + r.index 49 * 2^14 := by
    rw [concatenate _ _ 14 50 rfl (by decide),hi,show (12608#64).toNat = 12608 by rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hy : (12608#64 ||| (i <<< 14) ||| (3#64 <<< 26)).toNat =
      12608 + r.index 49 * 2^14 + 3 * 2^26 := by
    rw [concatenate _ _ 26 38 rfl (by omega),hx,show (3#64).toNat % 2^38 = 3 by decide]
  have he : botTag i p = (12608#64 ||| (i <<< 14) ||| (3#64 <<< 26)) ||| (p <<< 32) := by
    rw [botTag,show 0xc003140#64 = 12608#64 ||| (3#64 <<< 26) by decide]
    rw [BitVec.or_comm _ (12608#64 ||| _),BitVec.or_assoc,BitVec.or_assoc,
      BitVec.or_assoc,← BitVec.or_assoc (3#64 <<< 26),
      BitVec.or_comm (3#64 <<< 26) (i <<< 14),BitVec.or_assoc]
  rw [HeaderOK,he,concatenate _ _ 32 32 rfl (by omega),hy,hp]
  unfold siteTag bottom
  simp only
  omega


def parentTag (layer idx pos : Word) := (layer ||| (idx <<< 14) ||| (pos <<< 32)) + 64#64

theorem parent_tag (r : Route) (l : ℕ) (lvl i p : Word) (hl : l < 49)
    (hw : lvl.toNat = 256*l) (hi : i.toNat = r.index l) (hp : p.toNat = r.pos.val) :
    HeaderOK (parentTag lvl i p) (merge r l (r.index l)) := by
  have hb := index_bound r l
  have hx : (lvl ||| (i <<< 14)).toNat = 256*l + r.index l * 2^14 := by
    rw [concatenate _ _ 14 50 rfl (by omega),hw,hi,Nat.mod_eq_of_lt (by omega)]
  rw [HeaderOK,parentTag,BitVec.toNat_add,concatenate _ _ 32 32 rfl (by omega),
    hx,hp,show (64#64).toNat = 64 by rfl]
  unfold siteTag merge
  simp only
  omega

def zeroNode : Triple := ⟨0,0,0⟩

theorem empty_node : zeroNode.Holds 0 := ⟨rfl,by change (0 : Word).toNat < 2;decide⟩

def replyPtr : Word := 16320200

structure ToHash (s : MachineState) (q : Block) : Prop where
  src : s.getReg .x10 = tmp
  len : s.getReg .x11 = 64
  dst : s.getReg .x12 = replyPtr
  mode : s.getReg .x5 = 0
  data : S2795.Wire.packWords 8 (fun j => s.getMem (tmp + BitVec.ofNat 64 (8*j))) = q

theorem ToHash.query {s : MachineState} {q : Block} (h : ToHash s q) :
    hashArgumentsValid s = true ∧ hashInput s = asQuery q := by
  refine ⟨hashArgumentsValid_of s _ _ 1 h.src h.len h.dst
    (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  unfold hashInput
  rw [h.len,h.src]
  apply congrArg (fun block : Block => asQuery block)
  apply BitVec.eq_of_toNat_eq
  change (readBuffer _ _ (8*8)).toNat = _
  rw [readBuffer_eq_packWords s tmp 8 (by decide) (by decide),BitVec.toNat_cast,h.data]

structure Answered (s u : MachineState) (ans : Answer) : Prop where
  pc : u.pc = s.pc + 4
  regs : ∀ r, u.getReg r = s.getReg r
  keep : Quiet s u
  first : u.getMem replyPtr = ans.extractLsb' 0 64
  second : u.getMem (replyPtr+8#64) = b ans
  third : u.getMem (replyPtr+16#64) = c ans
  fourth : u.getMem (replyPtr+24#64) = d ans

theorem exec_hash {s : MachineState} {q : Block} (h : ToHash s q)
    (hf : fetch verifyImage s = some (.base .ECALL)) :
    SimRun verifyImage s (ask q) 1
      (fun u ans cost => Answered s u ans ∧ cost.blocks = 1 ∧ cost.calls = 1 ∧ cost.cycles = 130) := by
  obtain ⟨hv,hq⟩ := h.query
  refine (SimRun.of_hash hf h.mode hv hq).conseq le_rfl ?_
  rintro _ ans _ ⟨rfl,rfl⟩ _
  have hw := writeHash_getMem_words s ans
  rw [h.dst] at hw
  refine ⟨⟨writeHash_pc _ _,writeHash_getReg _ _,?_,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩,rfl,rfl,rfl⟩
  intro a ha
  apply writeHash_getMem_ne <;> rw [h.dst] <;> intro he <;> subst a <;>
    exact absurd ha (by unfold Safe;decide)

/-- 33 instructions, 33 ordinary cycles. -/
def bottomQCode : List (BitVec 32) := [
  0x1889b503#32, 0xf2043583#32, 0x00012bb7#32, 0xd88bb603#32, 0xf2843683#32,
  0xf3043703#32, 0x00e51513#32, 0x02061793#32, 0x00f56533#32, 0x0c0037b7#32,
  0x1407879b#32, 0x00f56533#32, 0xf2a43c23#32, 0x02065613#32, 0x00859513#32,
  0x00a66533#32, 0xf4a43023#32, 0x0385d593#32, 0x00869513#32, 0x00b56533#32,
  0xf4a43423#32, 0x0386d693#32, 0x00871713#32, 0x00d766b3#32, 0xf4d43823#32,
  0xf4043c23#32, 0xf6043023#32, 0xf6043423#32, 0xf6043823#32, 0xf3840513#32,
  0x04000593#32, 0xf7840613#32, 0x00000293#32]

shrincs_block bottomQRun := symRun {noAlias := true} bottomQCode 0x1000#64 33

theorem bottomQ_at : CodeAt verifyImage 0x2104#64 bottomQCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def putQuery (s : MachineState) (f : ℕ → Word) (a : Word) :=
  if a = 16320336+18446744073709551472#64 then f 7 else
  if a = 16320336+18446744073709551464#64 then f 6 else
  if a = 16320336+18446744073709551456#64 then f 5 else
  if a = 16320336+18446744073709551448#64 then f 4 else
  if a = 16320336+18446744073709551440#64 then f 3 else
  if a = 16320336+18446744073709551432#64 then f 2 else
  if a = 16320336+18446744073709551424#64 then f 1 else
  if a = 16320336+18446744073709551416#64 then f 0 else
  s.getMem a

theorem query_keep {s u : MachineState} {f : ℕ → Word}
    (h : ∀ a, u.getMem a = putQuery s f a) : Quiet s u := by
  intro a ha
  rw [h,putQuery]
  repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold Safe;decide))]

theorem get_query {s u : MachineState} {f : ℕ → Word}
    (h : ∀ a, u.getMem a = putQuery s f a) :
    S2795.Wire.packWords 8 (fun j => u.getMem (tmp + BitVec.ofNat 64 (8*j))) =
    S2795.Wire.packWords 8 f := by
  apply BitVec.eq_of_toNat_eq
  rw [S2795.Wire.packWords_toNat,S2795.Wire.packWords_toNat]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h]
  have hj' := Finset.mem_range.mp hj
  interval_cases j <;> rfl

def bottomSent (s : MachineState) := bottomQRun.res.st.toState s 0x2188

def botWords (s : MachineState) := payload
  (botTag (s.getMem 0x12108) (s.getMem 0x11d88)) (s.getMem 0x11d88)
  (loadNode s workA) zeroNode

theorem bottom_mem {s : MachineState} (h : BottomRegs s) (a : Word) :
    (bottomSent s).getMem a = putQuery s (botWords s) a := by
  rw [bottomSent,SymState.toState_getMem]
  simp only [bottomQRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,h.base]
  unfold putQuery botWords
  simp only [payload,zeroNode,show ((0 : Word) <<< 9) = 0#64 by rfl,BitVec.or_zero]
  rfl

def hashTemps : List Reg := [.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x23]

theorem bottom_steps {s : MachineState} {r : Route} {o : Opening} {y z : Node}
    (h : Given s r o y) (hr : BottomRegs s) (hp : s.pc = 0x2104) (hz : NodeAt s workA z) :
    Steps verifyImage s 33 33 (bottomSent s) ∧
    ToHash (bottomSent s) (wire (bottom r (r.index 49)) z 0) ∧
    (bottomSent s).getReg .x23 = 0x12000 ∧ RegsPreserved hashTemps s (bottomSent s) := by
  have ho : bottomQRun.res.obligs s := by
    simp only [Result.obligs,bottomQRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.fp,hr.base]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_reloc bottomQRun rfl bottomQ_at s hp ho
  refine ⟨hh,⟨?_,?_,?_,?_,?_⟩,?_,SymState.regsPreserved rfl s _⟩
  · simp only [bottomSent,SymState.toState_getReg,bottomQRun.res,RegFile.get,E.eval,hr.fp,BinOp.eval]
    rfl
  · rfl
  · simp only [bottomSent,SymState.toState_getReg,bottomQRun.res,RegFile.get,E.eval,hr.fp,BinOp.eval]
    rfl
  · rfl
  · rw [get_query (bottom_mem hr)]
    have hv : (bottom r (r.index 49)).Valid :=
      ⟨le_rfl,index_bound r _,by change 3 ≤ 4;decide,by change 0 < 6;decide⟩
    exact payload_correct _ _ _ _ _ (loadNode s workA) zeroNode hv rfl
      (bot_tag _ _ _ (h.rows.indices 49 le_rfl) h.pos) h.pos hz empty_node
  · rfl


structure HashReply (s : MachineState) (ans : Answer) : Prop where
  first : s.getMem replyPtr = ans.extractLsb' 0 64
  second : s.getMem (replyPtr+8#64) = b ans
  third : s.getMem (replyPtr+16#64) = c ans
  fourth : s.getMem (replyPtr+24#64) = d ans

structure AfterBottom (s u : MachineState) (ans : Answer) : Prop where
  pc : u.pc = 0x218c
  sp : u.getReg .x2 = 16320080
  regs : BottomRegs u
  globalPtr : u.getReg .x23 = 0x12000
  reply : HashReply u ans
  keep : Quiet (framed s) u

theorem bottom_hash {s t : MachineState} {r : Route} {o : Opening} {y z : Node}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (ht : AtBottom s t z) :
    SimRun verifyImage t (ask (wire (bottom r (r.index 49)) z 0)) 34
      (fun u ans fee => AfterBottom s u ans ∧ fee.calls = 1 ∧
        fee.blocks = 1 ∧ fee.cycles = 163) := by
  have given := given_of_mem h (fun a ha => frame_keeps s hs a (.inl ha))
  obtain ⟨st,q,g,regs⟩ := bottom_steps (given.keep ht.keep) ht.regs ht.pc ht.node
  have hf : fetch verifyImage (bottomSent t) = some (.base .ECALL) := by
    unfold fetch
    rw [show (bottomSent t).pc = 0x2188 by rfl]
    rfl
  refine (SimRun.steps_then st (exec_hash q hf)).conseq le_rfl ?_
  rintro u ans cost ⟨c,⟨hu,hb,hc,hy⟩,_,rfl⟩ _
  have rr (r : Reg) (hn : r ∉ hashTemps) := (hu.regs r).trans (regs r hn)
  have hr := ht.regs
  refine ⟨⟨hu.pc.trans (by rfl),(rr _ (by decide)).trans ht.sp,
    ⟨(rr _ (by decide)).trans hr.fp,(rr _ (by decide)).trans hr.dep,
     (rr _ (by decide)).trans hr.layer,(rr _ (by decide)).trans hr.base,
     (rr _ (by decide)).trans hr.mask,(rr _ (by decide)).trans hr.ptr,
     (rr _ (by decide)).trans hr.six,(rr _ (by decide)).trans hr.digits⟩,
    (hu.regs _).trans g,⟨hu.first,hu.second,hu.third,hu.fourth⟩,
    (ht.keep.trans (query_keep (bottom_mem hr))).trans hu.keep⟩,?_,?_,?_⟩ <;>
    simp [ExecCost.add,hc,hb,hy]

/-- Entry to a row processing the parent at layer l. -/
structure LoopRegs (s : MachineState) (l : ℕ) : Prop where
  sp : s.getReg .x2 = 16320080
  fp : s.getReg .x8 = 16320336
  bit : s.getReg .x9 = cell 0x11df0 (l+1)
  layer : (s.getReg .x18).toNat = l+1
  tag : (s.getReg .x19).toNat = 256*l
  mask : s.getReg .x20 = 0x1ffffffffffffff
  ptr : s.getReg .x21 = cell 0x11df0 (50+(l+1))
  six : s.getReg .x22 = 6
  globalPtr : s.getReg .x23 = 0x12000
  modulus : s.getReg .x24 = 135
  edge : s.getReg .x25 = digit (l+2)
  dep : s.getReg .x26 = cell 0x11df0 (149+l)
  sibling : s.getReg .x27 = cell 0x11df0 (100+l)

structure AtRow (s u : MachineState) (l : ℕ) (x : Node) : Prop where
  pc : u.pc = 0x2204
  regs : LoopRegs u l
  node : NodeAt u workA x
  keep : Quiet (framed s) u

/-- 30 instructions, 36 ordinary cycles. -/
def bottomAnsCode : List (BitVec 32) := [
  0xf7843503#32, 0xf8843583#32, 0xf8043603#32, 0xf9043683#32, 0x08700c13#32,
  0x0385f5b3#32, 0x00759593#32, 0x03965713#32, 0x00e5e5b3#32, 0x0016d713#32,
  0x00e585b3#32, 0x03f69693#32, 0x43f6d693#32, 0x0446f693#32, 0x00d585b3#32,
  0x0385f5b3#32, 0x01467633#32, 0x03959693#32, 0x00c6e633#32, 0x0075d593#32,
  0xf2a43023#32, 0xf2c43423#32, 0xf2b43823#32, 0x4b0c8c93#32, 0x18048d13#32,
  0x00012db7#32, 0x290d8d93#32, 0x000124b7#32, 0xf7848493#32, 0x000039b7#32]

shrincs_block bottomAnsRun := symRun {noAlias := true} bottomAnsCode 0x1000#64 30

theorem bottomAns_at : CodeAt verifyImage 0x218c#64 bottomAnsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def chainNode (x : Answer) : Triple :=
  ⟨x.extractLsb' 0 64,(chainHigh x <<< 57) ||| (b x &&& 0x1ffffffffffffff),chainHigh x >>> 7⟩

theorem chain_node (x : Answer) : (chainNode x).Holds (reduce chainRadix x) := by
  unfold Triple.Holds chainNode
  dsimp only
  rw [BitVec.or_comm,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  refine ⟨Limbs.chain x,?_⟩
  rw [chain_high];omega

def storeA (s : MachineState) (t : Triple) (a : Word) :=
  if a = workA+16#64 then t.high else if a = workA+8#64 then t.middle else
  if a = workA then t.low else s.getMem a

theorem storeA_spec {s u : MachineState} {t : Triple} {x : Node}
    (h : ∀ a, u.getMem a = storeA s t a) (ht : t.Holds x) : Quiet s u ∧ NodeAt u workA x := by
  constructor
  · intro a ha
    rw [h,storeA]
    repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold Safe;decide))]
  · rw [NodeAt,h,h,h]
    exact ht

def atFirstRow (s : MachineState) := bottomAnsRun.res.st.toState s 0x2204

theorem bottom_store {s u : MachineState} {x : Answer} (h : AfterBottom s u x) (a : Word) :
    (atFirstRow u).getMem a = storeA u (chainNode x) a := by
  rw [atFirstRow,SymState.toState_getMem]
  simp only [bottomAnsRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.regs.fp,h.regs.mask,
    show (16320336 : Word)+18446744073709551480#64 = replyPtr by rfl,
    show (16320336 : Word)+18446744073709551488#64 = replyPtr+8#64 by rfl,
    show (16320336 : Word)+18446744073709551496#64 = replyPtr+16#64 by rfl,
    show (16320336 : Word)+18446744073709551504#64 = replyPtr+24#64 by rfl,
    h.reply.first,h.reply.second,h.reply.third,h.reply.fourth,
    show (63#64).toNat % 64 = 63 from rfl,parity]
  rw [add_right_comm _ (d x >>> ((1#64).toNat % 64))]
  rfl

theorem bottom_reply {s u : MachineState} {x : Answer} (h : AfterBottom s u x) :
    ∃ v, Steps verifyImage u 30 36 v ∧ AtRow s v 48 (reduce chainRadix x) := by
  have ho : bottomAnsRun.res.obligs u := by
    simp only [Result.obligs,bottomAnsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.regs.fp]
    decide
  have hh := symRun_reloc bottomAnsRun rfl bottomAns_at u h.pc ho
  obtain ⟨hm,hx⟩ := storeA_spec (bottom_store h) (chain_node x)
  refine ⟨atFirstRow u,hh,rfl,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hx,h.keep.trans hm⟩
  all_goals simp only [atFirstRow,SymState.toState_getReg,bottomAnsRun.res,RegFile.get,E.eval,
    BinOp.eval,h.sp,h.regs.fp,h.regs.dep,h.regs.layer,h.regs.mask,h.regs.ptr,
    h.regs.six,h.globalPtr,h.regs.digits]
  all_goals rfl


theorem bottom_finish {s t : MachineState} {r : Route} {o : Opening} {y z : Node}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (ht : AtBottom s t z) :
    SimRun verifyImage t (do
      let a ← ask (wire (bottom r (r.index 49)) z 0)
      pure (reduce chainRadix a)) 64
      (fun u x c => AtRow s u 48 x ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 199) := by
  have hh := (bottom_hash h hs ht).then_steps_var (M := 30)
    (Q := fun u ans fee => AtRow s u 48 (reduce chainRadix ans) ∧
      fee.calls = 1 ∧ fee.blocks = 1 ∧ fee.cycles = 199) (by
      rintro u x fee ⟨hu,hc,hb,hy⟩ _
      obtain ⟨v,hv,cv⟩ := bottom_reply hu
      exact ⟨30,36,v,le_rfl,hv,cv,by simp [ExecCost.add,hc],
        by simp [ExecCost.add,hb],by simp [ExecCost.add,hy]⟩)
  have hv := hh.map (reduce chainRadix)
  rw [map_eq_bind_pure_comp] at hv
  refine hv.conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

/-- Verification through the terminal chain and bottom hash, before the
49 path rows. The zero-depth case uses the early return from ringWalk. -/
theorem base_round {s : MachineState} {r : Route} {o : Opening} {y : Node}
    (h : Given s r o y) (hp : s.pc = 0x205c) (hs : s.getReg .x2 = 16320336) :
    SimRun verifyImage s (ftsVerifyRoundsM ask r o 0) (149 + 52*(r.depth 49).val)
      (fun u z c => AtRow s u 48 z ∧ c.calls = (r.depth 49).val+1 ∧
        c.blocks = (r.depth 49).val+1 ∧ c.cycles ≤ 284 + 191*(r.depth 49).val) := by
  rw [ftsVerifyRoundsM]
  refine (SimRun.bind (m₂ := 64)
    (P₂ := fun _ _ _ u z c => AtRow s u 48 z ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 199)
    (first_walk h hp hs) ?_).conseq (by omega) ?_
  · rintro t z c ⟨ht,_⟩ _
    exact bottom_finish h hs ht
  · rintro u z c ⟨t,_,c₁,c₂,⟨_,ca,ba,ya⟩,_,⟨hu,cb,bb,yb⟩,_,rfl⟩ _
    refine ⟨hu,?_,?_,?_⟩ <;> simp only [ExecCost.add,ca,cb,ba,bb,yb]
    omega

end FtsVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace FtsVerify
open Routing Limbs Contest RingWalk

/-- 12 instructions, 12 ordinary cycles. -/
def alongCode : List (BitVec 32) := [
  0xf3043503#32, 0xf2843583#32, 0xf2043683#32, 0x000ab603#32, 0xf4a43423#32,
  0xf4b43023#32, 0xf2d43c23#32, 0xf2040513#32, 0x00100693#32, 0xf3840793#32,
  0x00090593#32, 0x00000713#32]

shrincs_block alongRun := symRun {noAlias := true} alongCode 0x1000#64 12

theorem along_at : CodeAt verifyImage 0x2204#64 alongCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def acrossCode : List (BitVec 32) := [
  0x000db603#32, 0x000d3503#32, 0x010cb583#32, 0x008cb683#32, 0x000cb783#32,
  0x40ab0733#32, 0xf4b43423#32, 0xf4d43023#32, 0xf2f43c23#32, 0xf0840513#32,
  0x00100693#32, 0xf3840793#32, 0x00090593#32]

shrincs_block acrossRun := symRun {noAlias := true} acrossCode 0x1000#64 13

theorem across_at : CodeAt verifyImage 0x223c#64 acrossCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def rowTemps : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,
  .x16,.x17,.x28,.x29,.x30,.x31]

theorem LoopRegs.keep {s u : MachineState} {l : ℕ}
    (h : LoopRegs s l) (r : RegsPreserved rowTemps s u) : LoopRegs u l := by
  constructor <;> rw [r _ (by decide)]
  exact h.sp
  exact h.fp
  exact h.bit
  exact h.layer
  exact h.tag
  exact h.mask
  exact h.ptr
  exact h.six
  exact h.globalPtr
  exact h.modulus
  exact h.edge
  exact h.dep
  exact h.sibling

theorem LoopRegs.after_walk {s u : MachineState} {l : ℕ} (h : LoopRegs s l)
    (r : RegsPreserved temps s u) : LoopRegs u l :=
  h.keep (r.mono (by simp [temps,clobbers,rowTemps]))

def putTmp (s : MachineState) (p a : Word) :=
  if a = tmp then s.getMem p else if a = tmp+8#64 then s.getMem (p+8#64) else
  if a = tmp+16#64 then s.getMem (p+16#64) else s.getMem a

theorem put_tmp {s u : MachineState} {p : Word} {x : Node} (h : NodeAt s p x)
    (hm : ∀ a, u.getMem a = putTmp s p a) :
    NodeAt u tmp x ∧ Quiet s u ∧ ∀ z, NodeAt s workA z → NodeAt u workA z := by
  refine ⟨copy_node h ?_,?_,?_⟩
  · rw [hm,hm,hm];exact ⟨rfl,rfl,rfl⟩
  · intro a ha
    rw [hm,putTmp]
    repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold Safe;decide))]
  · intro z hz
    apply copy_node hz
    rw [hm,hm,hm];exact ⟨rfl,rfl,rfl⟩

theorem table_room : room 0x11df0 199 := by unfold room;decide

theorem digit_valid {j : ℕ} (hj : j ≤ 50) : accessible (digit j) := by
  have hp := digit_nat hj
  have h8 : (digit j+8#64).toNat = 65560 + 24*j := by
    rw [BitVec.toNat_add,hp,show (8#64).toNat = 8 from rfl];omega
  have h16 : (digit j+16#64).toNat = 65568 + 24*j := by
    rw [BitVec.toNat_add,hp,show (16#64).toNat = 16 from rfl];omega
  refine ⟨?_,?_,?_⟩ <;> apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega

def alongState (s : MachineState) := alongRun.res.st.toState s 0x2234
def acrossState (s : MachineState) := acrossRun.res.st.toState s 0x2270

theorem along_mem {s : MachineState} {l : ℕ} (h : LoopRegs s l) (a : Word) :
    (alongState s).getMem a = putTmp s workA a := by
  rw [alongState,SymState.toState_getMem]
  simp only [alongRun.res,memEval,Addr.eval,E.eval,h.fp]
  rfl

theorem across_mem {s : MachineState} {l : ℕ} (h : LoopRegs s l) (a : Word) :
    (acrossState s).getMem a = putTmp s (digit (l+2)) a := by
  rw [acrossState,SymState.toState_getMem]
  simp only [acrossRun.res,memEval,Addr.eval,E.eval,h.fp,h.edge,
    show 0#64 = (0 : Word) from rfl]
  rfl

theorem along_steps {s : MachineState} {r : Route} {o : Opening} {x y : Node} {l : ℕ}
    (h : Given s r o y) (hr : LoopRegs s l) (hp : s.pc = 0x2204) (hl : l < 49)
    (hx : NodeAt s workA x) :
    Steps verifyImage s 12 12 (alongState s) ∧ LoopRegs (alongState s) l ∧
    Quiet s (alongState s) ∧
    Prepared (alongState s) workA (incoming r (l+1) (r.index (l+1))) 6 x := by
  have ho : alongRun.res.obligs s := by
    simp only [Result.obligs,alongRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.fp,
      hr.ptr,show 0#64 = (0 : Word) from rfl,add_zero]
    repeat' apply And.intro
    all_goals first | decide | exact cell_valid table_room (by omega)
  have hh := symRun_reloc alongRun rfl along_at s hp ho
  obtain ⟨hc,hm,_⟩ := put_tmp hx (along_mem hr)
  have hu : LoopRegs (alongState s) l := hr.keep (SymState.regsPreserved rfl s _)
  refine ⟨hh,hu,hm,⟨hu.sp,?_,?_,?_,?_,?_,?_,(h.keep hm).pos,hc⟩⟩
  all_goals simp only [alongState,SymState.toState_getReg,alongRun.res,RegFile.get,E.eval,
    BinOp.eval,hr.fp,hr.ptr,show 0#64 = (0 : Word) from rfl]
  · rfl
  · exact hr.layer
  · exact h.rows.indices _ (by omega)
  · rfl
  · rfl
  · rfl


theorem across_steps {s : MachineState} {r : Route} {o : Opening} {x y : Node} {l : ℕ}
    (h : Given s r o y) (hr : LoopRegs s l) (hp : s.pc = 0x223c) (hl : l < 49)
    (hx : NodeAt s workA x) :
    Steps verifyImage s 13 13 (acrossState s) ∧ LoopRegs (acrossState s) l ∧
    Quiet s (acrossState s) ∧ NodeAt (acrossState s) workA x ∧
    Prepared (acrossState s) workB (incoming r (l+1) (r.sibling l)) (r.depth l).val (o.edge l) := by
  obtain ⟨a,b,c⟩ := digit_valid (show l+2 ≤ 50 by omega)
  have ho : acrossRun.res.obligs s := by
    simp only [Result.obligs,acrossRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.fp,
      hr.edge,hr.dep,hr.sibling,show 0#64 = (0 : Word) from rfl,add_zero]
    exact ⟨by decide,by decide,by decide,a,b,c,cell_valid table_room (by omega),
      cell_valid table_room (by omega)⟩
  have hh := symRun_reloc acrossRun rfl across_at s hp ho
  obtain ⟨hc,hm,hz⟩ := put_tmp (h.edge _ hl) (across_mem hr)
  have hu : LoopRegs (acrossState s) l := hr.keep (SymState.regsPreserved rfl s _)
  refine ⟨hh,hu,hm,hz _ hx,⟨hu.sp,?_,?_,?_,?_,?_,?_,(h.keep hm).pos,hc⟩⟩
  all_goals simp only [acrossState,SymState.toState_getReg,acrossRun.res,RegFile.get,E.eval,
    BinOp.eval,hr.fp,hr.six,hr.sibling,hr.dep,show 0#64 = (0 : Word) from rfl]
  · rfl
  · exact hr.layer
  · exact h.rows.siblings _ hl
  · rfl
  · exact from_six _ (h.depths l (by omega)) (by omega)
  · rfl

structure Along (s u : MachineState) (l : ℕ) (x : Node) : Prop where
  pc : u.pc = 0x223c
  regs : LoopRegs u l
  node : NodeAt u workA x
  keep : Quiet (framed s) u

structure Across (s u : MachineState) (l : ℕ) (a b : Node) : Prop where
  pc : u.pc = 0x2278
  regs : LoopRegs u l
  left : NodeAt u workA a
  right : NodeAt u workB b
  keep : Quiet (framed s) u

theorem along_walk {s u : MachineState} {r : Route} {o : Opening} {x y : Node} {l : ℕ}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (hu : AtRow s u l x) (hl : l < 49) :
    SimRun verifyImage u (walk ask (incoming r (l+1) (r.index (l+1))) 6 0 x) 369
      (fun v z c => Along s v l z ∧ c.calls = 6 ∧ c.blocks = 6 ∧ c.cycles ≤ 1203) := by
  have g := given_of_mem h (fun a ha => frame_keeps s hs a (.inl ha))
  obtain ⟨st,reg,hm,prep⟩ := along_steps (g.keep hu.keep) hu.regs hu.pc hl hu.node
  have hv : (incoming r (l+1) (r.index (l+1))).Valid :=
    ⟨hl,index_bound r _,by change 1 ≤ 4;decide,by change 0 < 6;decide⟩
  have hw := through_call prep hv le_rfl (along_jump _ rfl) (.inl rfl)
  refine (SimRun.steps_then st hw).conseq le_rfl ?_
  rintro v z c ⟨fee,⟨hx,hc,hb,hy⟩,_,rfl⟩ _
  refine ⟨⟨hx.pc,reg.after_walk hx.regs,hx.output,(hu.keep.trans hm).trans hx.keep⟩,?_,?_,?_⟩
  · simp [ExecCost.add,hc]
  · simp [ExecCost.add,hb]
  · change 12 + fee.cycles ≤ _
    omega

theorem across_walk {s u : MachineState} {r : Route} {o : Opening} {x y : Node} {l : ℕ}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (hu : Along s u l x) (hl : l < 49) :
    SimRun verifyImage u (walk ask (incoming r (l+1) (r.sibling l)) (r.depth l).val
        (6-(r.depth l).val) (o.edge l)) (58+52*(r.depth l).val)
      (fun v z c => Across s v l x z ∧ c.calls = (r.depth l).val ∧
        c.blocks = (r.depth l).val ∧ c.cycles ≤ 58+191*(r.depth l).val) := by
  have g := given_of_mem h (fun a ha => frame_keeps s hs a (.inl ha))
  obtain ⟨st,reg,hm,hz,prep⟩ := across_steps (g.keep hu.keep) hu.regs hu.pc hl hu.node
  have hv : (incoming r (l+1) (r.sibling l)).Valid :=
    ⟨hl,lt_of_lt_of_le (r.sibling_lt l) (width_bound _),
      by change 1 ≤ 4;decide,by change 0 < 6;decide⟩
  have hw := through_call prep hv (by omega) (across_jump _ rfl) (.inr rfl)
  refine (SimRun.steps_then st hw).conseq (by omega) ?_
  rintro v z c ⟨fee,⟨hx,hc,hb,hy⟩,_,rfl⟩ _
  refine ⟨⟨hx.pc,reg.after_walk hx.regs,hx.first rfl _ hz,hx.output,
    (hu.keep.trans hm).trans hx.keep⟩,?_,?_,?_⟩
  · simp [ExecCost.add,hc]
  · simp [ExecCost.add,hb]
  · change 13 + fee.cycles ≤ _
    omega

/-- 9 instructions, 9 ordinary cycles. -/
def orientCode : List (BitVec 32) := [
  0xf2043703#32, 0xf2843503#32, 0xf3043583#32, 0xf0843803#32, 0x0004c603#32,
  0xf1043283#32, 0xf1843883#32, 0x00167613#32, 0x00061a63#32]

shrincs_block orientRun := symRun {noAlias := true} orientCode 0x1000#64 9

theorem orient_at : CodeAt verifyImage 0x2278#64 orientCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def straightCode : List (BitVec 32) := [
  0x00080793#32, 0x00028613#32, 0x00088693#32, 0x01c0006f#32]

shrincs_block straightRun := symRun {noAlias := true} straightCode 0x1000#64 4

theorem straight_at : CodeAt verifyImage 0x229c#64 straightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def flippedCode : List (BitVec 32) := [
  0x00070793#32, 0x00050613#32, 0x00058693#32, 0x00080713#32, 0x00028513#32,
  0x00088593#32]

shrincs_block flippedRun := symRun {noAlias := true} flippedCode 0x1000#64 6

theorem flipped_at : CodeAt verifyImage 0x22ac#64 flippedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def argLeft (s : MachineState) : Triple := ⟨s.getReg .x14,s.getReg .x10,s.getReg .x11⟩
def argRight (s : MachineState) : Triple := ⟨s.getReg .x15,s.getReg .x12,s.getReg .x13⟩
def preRight (s : MachineState) : Triple := ⟨s.getReg .x16,s.getReg .x5,s.getReg .x17⟩

theorem orient_steps {s : MachineState} {l : ℕ} {a b : Node} {bit : Bool}
    (hp : s.pc = 0x2278) (hr : LoopRegs s l) (hl : l < 49)
    (hbit : (s.getMem (cell 0x11df0 (l+1))).toNat = bit.toNat)
    (ha : NodeAt s workA a) (hb : NodeAt s workB b) :
    ∃ u, Steps verifyImage s 9 9 u ∧ u.pc = (if bit then 0x22ac else 0x229c) ∧
      (argLeft u).Holds a ∧ (preRight u).Holds b ∧ RegsPreserved rowTemps s u ∧ u.mem = s.mem := by
  have ho : orientRun.res.obligs s := by
    simp only [Result.obligs,orientRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.fp,
      hr.bit,show 0#64 = (0 : Word) from rfl,add_zero]
    have e := cell_nat table_room (show l+1 ≤ 199 by omega)
    rw [show (0x11df0 : Word).toNat = 73200 by rfl] at e
    exact ⟨by decide,by decide,by omega,accessValid_of_nat _ _ (by unfold MEMORY_BYTES;omega)
      (by omega),by decide,by decide,by decide,by decide⟩
  have h := symRun_reloc orientRun rfl orient_at s hp ho
  refine ⟨_,h,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,orientRun.res,E.eval,CmpOp.eval,BinOp.eval,UnOp.eval,
      hr.bit,show 0#64 = (0 : Word) from rfl]
    have e : s.getMem (cell 0x11df0 (l+1)) = BitVec.ofNat 64 bit.toNat := by
      rw [← hbit,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (BitVec.isLt _)]
    rw [e];cases bit <;> rfl
  · simp only [argLeft,SymState.toState_getReg,orientRun.res,RegFile.get,E.eval,hr.fp]
    exact ha
  · simp only [preRight,SymState.toState_getReg,orientRun.res,RegFile.get,E.eval,hr.fp]
    exact hb


theorem branch_steps {s : MachineState} {a b : Node} (bit : Bool)
    (hp : s.pc = (if bit then 0x22ac else 0x229c))
    (ha : (argLeft s).Holds a) (hb : (preRight s).Holds b) :
    ∃ u n, Steps verifyImage s n n u ∧ n ≤ 6 ∧ u.pc = 0x22c4 ∧
      (argLeft u).Holds (orient bit a b).1 ∧ (argRight u).Holds (orient bit a b).2 ∧
      RegsPreserved rowTemps s u ∧ u.mem = s.mem := by
  cases bit with
  | false =>
    have h := symRun_reloc straightRun rfl straight_at s hp (by trivial)
    refine ⟨_,_,h,by decide,rfl,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
    · simp only [argLeft,SymState.toState_getReg,straightRun.res,RegFile.get,E.eval]
      exact ha
    · simp only [argRight,SymState.toState_getReg,straightRun.res,RegFile.get,E.eval]
      exact hb
  | true =>
    have h := symRun_reloc flippedRun rfl flipped_at s hp (by trivial)
    refine ⟨_,_,h,by decide,rfl,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
    · simp only [argLeft,SymState.toState_getReg,flippedRun.res,RegFile.get,E.eval]
      exact hb
    · simp only [argRight,SymState.toState_getReg,flippedRun.res,RegFile.get,E.eval]
      exact ha

structure Oriented (s u : MachineState) (l : ℕ) (x y : Node) : Prop where
  pc : u.pc = 0x22c4
  regs : LoopRegs u l
  left : (argLeft u).Holds x
  right : (argRight u).Holds y
  keep : Quiet (framed s) u

theorem arrange {s u : MachineState} {r : Route} {o : Opening} {a b y : Node} {l : ℕ}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (hu : Across s u l a b) (hl : l < 49) :
    ∃ v n, Steps verifyImage u n n v ∧ n ≤ 15 ∧
      Oriented s v l (orient (r.branch l) a b).1 (orient (r.branch l) a b).2 := by
  have g := given_of_mem h (fun p ha => frame_keeps s hs p (.inl ha))
  obtain ⟨t,st,pt,ta,tb,rt,mt⟩ := orient_steps hu.pc hu.regs hl
    ((g.keep hu.keep).bits _ hl) hu.left hu.right
  obtain ⟨v,n,sv,hn,pv,va,vb,rv,mv⟩ := branch_steps _ pt ta tb
  exact ⟨v,_,st.trans sv,by omega,pv,(hu.regs.keep rt).keep rv,va,vb,
    hu.keep.trans (fun p _ => congrFun (mv.trans mt) p)⟩

/-- 36 instructions, 36 ordinary cycles. -/
def mergeQCode : List (BitVec 32) := [
  0xff8ab803#32, 0xd88bb883#32, 0x00e81813#32, 0x02089293#32, 0x0109e833#32,
  0x00586833#32, 0x04080813#32, 0xf3043c23#32, 0x0208d813#32, 0x00871893#32,
  0x01186833#32, 0xf5043023#32, 0x03875713#32, 0x00851813#32, 0x00e86733#32,
  0xf4e43423#32, 0x03855513#32, 0x00859593#32, 0x00a5e533#32, 0x00979593#32,
  0x00b56533#32, 0xf4a43823#32, 0x0377d793#32, 0x00961513#32, 0x00f56533#32,
  0xf4a43c23#32, 0x03765613#32, 0x00969693#32, 0x00c6e633#32, 0xf6c43023#32,
  0xf6043423#32, 0xf6043823#32, 0xf3840513#32, 0x04000593#32, 0xf7840613#32,
  0x00000293#32]

shrincs_block mergeQRun := symRun {noAlias := true} mergeQCode 0x1000#64 36

theorem mergeQ_at : CodeAt verifyImage 0x22c4#64 mergeQCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem cell_prev (base : Word) (j : ℕ) :
    cell base (j+1) + 18446744073709551608#64 = cell base j := by
  rw [← cell_next,add_assoc,show 8#64+18446744073709551608#64 = (0 : Word) by rfl,add_zero]

def mergeSent (s : MachineState) := mergeQRun.res.st.toState s 0x2354

def mergeWords (s : MachineState) (l : ℕ) := payload
  (parentTag (s.getReg .x19) (s.getMem (cell 0x11df0 (50+l))) (s.getMem 0x11d88))
  (s.getMem 0x11d88) (argLeft s) (argRight s)

theorem merge_mem {s : MachineState} {l : ℕ} (h : LoopRegs s l) (a : Word) :
    (mergeSent s).getMem a = putQuery s (mergeWords s l) a := by
  rw [mergeSent,SymState.toState_getMem]
  simp only [mergeQRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,h.ptr,h.globalPtr,
    show 50+(l+1) = 50+l+1 by omega,cell_prev]
  rfl

theorem merge_steps {s t : MachineState} {r : Route} {o : Opening} {x y z : Node} {l : ℕ}
    (g : Given t r o z) (h : Oriented s t l x y) (hl : l < 49) :
    Steps verifyImage t 36 36 (mergeSent t) ∧ LoopRegs (mergeSent t) l ∧
    ToHash (mergeSent t) (wire (merge r l (r.index l)) x y) := by
  have hr := h.regs
  have ho : mergeQRun.res.obligs t := by
    simp only [Result.obligs,mergeQRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.fp,
      hr.ptr,hr.globalPtr,show 50+(l+1) = 50+l+1 by omega,cell_prev]
    repeat' apply And.intro
    all_goals first | decide | exact cell_valid table_room (by omega)
  have hh := symRun_reloc mergeQRun rfl mergeQ_at t h.pc ho
  refine ⟨hh,hr.keep (SymState.regsPreserved rfl t _),⟨?_,rfl,?_,rfl,?_⟩⟩
  · simp only [mergeSent,SymState.toState_getReg,mergeQRun.res,RegFile.get,E.eval,hr.fp,BinOp.eval]
    rfl
  · simp only [mergeSent,SymState.toState_getReg,mergeQRun.res,RegFile.get,E.eval,hr.fp,BinOp.eval]
    rfl
  · rw [get_query (merge_mem hr)]
    have hv : (merge r l (r.index l)).Valid :=
      ⟨hl.le,index_bound r _,by change 0 ≤ 4;decide,by change 0 < 6;decide⟩
    exact payload_correct _ _ _ _ _ _ _ hv rfl
      (parent_tag r l _ _ _ hl hr.tag (g.rows.indices _ hl.le) g.pos) g.pos h.left h.right

structure Merged (s u : MachineState) (l : ℕ) (x : Answer) : Prop where
  pc : u.pc = 0x2358
  regs : LoopRegs u l
  reply : HashReply u x
  keep : Quiet (framed s) u

theorem merge_hash {s u : MachineState} {r : Route} {o : Opening} {a b y : Node} {l : ℕ}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (hu : Across s u l a b) (hl : l < 49) :
    SimRun verifyImage u (ask (wire (merge r l (r.index l)) (orient (r.branch l) a b).1
        (orient (r.branch l) a b).2)) 52
      (fun v ans fee => Merged s v l ans ∧ fee.calls = 1 ∧ fee.blocks = 1 ∧ fee.cycles ≤ 181) := by
  obtain ⟨t,n,st,hn,ht⟩ := arrange h hs hu hl
  have g := given_of_mem h (fun p ha => frame_keeps s hs p (.inl ha))
  obtain ⟨sw,rw',hw⟩ := merge_steps (g.keep ht.keep) ht hl
  have hf : fetch verifyImage (mergeSent t) = some (.base .ECALL) := by
    unfold fetch
    rw [show (mergeSent t).pc = 0x2354 by rfl]
    rfl
  refine (SimRun.steps_then (st.trans sw) (exec_hash hw hf)).conseq (by omega) ?_
  rintro v ans cost ⟨fee,⟨hv,hb,hc,hy⟩,_,rfl⟩ _
  refine ⟨⟨hv.pc.trans (by rfl),rw'.keep (fun r _ => hv.regs r),
    ⟨hv.first,hv.second,hv.third,hv.fourth⟩,
    (ht.keep.trans (query_keep (merge_mem ht.regs))).trans hv.keep⟩,?_,?_,?_⟩
  · simp [ExecCost.add,hc]
  · simp [ExecCost.add,hb]
  · change n+36+fee.cycles ≤ _
    omega

end FtsVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace FtsVerify
open Routing Limbs Contest RingWalk

/-- 5 instructions, 8 ordinary cycles. -/
def mergeAnsCode : List (BitVec 32) := [
  0xf8043503#32, 0xf8843603#32, 0xf9043583#32, 0x03867633#32, 0x06098663#32]

shrincs_block mergeAnsRun := symRun {noAlias := true} mergeAnsCode 0x1000#64 5

theorem mergeAns_at : CodeAt verifyImage 0x2358#64 mergeAnsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 26 instructions, 29 ordinary cycles. -/
def advanceRowCode : List (BitVec 32) := [
  0x03955693#32, 0x00761613#32, 0x00d66633#32, 0x0015d693#32, 0x00d60633#32,
  0x03f59593#32, 0x43f5d593#32, 0x0445f593#32, 0x00b605b3#32, 0x0385f5b3#32,
  0x01457533#32, 0xf7843603#32, 0x03959693#32, 0x00a6e533#32, 0x0075d593#32,
  0xf2c43023#32, 0xf2a43423#32, 0xf2b43823#32, 0xf0098993#32, 0xfe8c8c93#32,
  0xff8d0d13#32, 0xff8d8d93#32, 0xff848493#32, 0xff8a8a93#32, 0xfff90913#32,
  0xe35ff06f#32]

shrincs_block advanceRowRun := symRun {noAlias := true} advanceRowCode 0x1000#64 26

theorem advanceRow_at : CodeAt verifyImage 0x236c#64 advanceRowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 20 instructions, 26 ordinary cycles. -/
def rootCode : List (BitVec 32) := [
  0x03855693#32, 0x00861613#32, 0x00d66633#32, 0x08700693#32, 0x02d5f5b3#32,
  0x00b605b3#32, 0x02d5f5b3#32, 0x00851513#32, 0x00855513#32, 0x03859613#32,
  0x00a66533#32, 0xf7843603#32, 0x000126b7#32, 0xdf06c683#32, 0x0085d593#32,
  0xf2c43023#32, 0xf2a43423#32, 0x0016f693#32, 0xf2b43823#32, 0x02069663#32]

shrincs_block rootRun := symRun {noAlias := true} rootCode 0x1000#64 20

theorem root_at : CodeAt verifyImage 0x23d4#64 rootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Selected (s u : MachineState) (l : ℕ) (x : Answer) : Prop where
  pc : u.pc = if l = 0 then 0x23d4 else 0x236c
  regs : LoopRegs u l
  lo : u.getMem replyPtr = x.extractLsb' 0 64
  m : u.getReg .x10 = b x
  hi : u.getReg .x12 = rv64_remu (c x) 135
  top : u.getReg .x11 = d x
  keep : Quiet (framed s) u

theorem select_steps {s u : MachineState} {l : ℕ} {x : Answer}
    (h : Merged s u l x) :
    ∃ v, Steps verifyImage u 5 8 v ∧ Selected s v l x := by
  have hr := h.regs
  have ho : mergeAnsRun.res.obligs u := by
    simp only [Result.obligs,mergeAnsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.fp]
    decide
  have ht := symRun_reloc mergeAnsRun rfl mergeAns_at u h.pc ho
  refine ⟨_,ht,?_,hr.keep (SymState.regsPreserved rfl u _),h.reply.first,?_,?_,?_,h.keep⟩
  · have hh : u.getReg .x19 = 0 ↔ l = 0 := by
      rw [BitVec.toNat_eq,hr.tag,show (0 : Word).toNat = 0 by rfl]
      omega
    simp only [SymState.toState_pc,mergeAnsRun.res,E.eval,CmpOp.eval,beq_iff_eq,
      show 0#64 = (0 : Word) by rfl,hh]
    split <;> rfl
  all_goals simp only [SymState.toState_getReg,mergeAnsRun.res,RegFile.get,E.eval,BinOp.eval,
    hr.fp,hr.modulus]
  · exact h.reply.second
  · rw [show (16320336 : Word)+18446744073709551496#64 = replyPtr+16#64 by rfl,h.reply.third]
  · exact h.reply.fourth

def moveUp (u : MachineState) := advanceRowRun.res.st.toState u 0x2204

theorem advance_mem {s u : MachineState} {l : ℕ} {x : Answer}
    (h : Selected s u l x) (a : Word) :
    (moveUp u).getMem a = storeA u (chainNode x) a := by
  rw [moveUp,SymState.toState_getMem]
  simp only [advanceRowRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.regs.fp,h.regs.mask,
    h.m,h.hi,h.top,h.regs.modulus,show (16320336 : Word)+18446744073709551480#64 = replyPtr by rfl,h.lo,
    show (63#64).toNat % 64 = 63 from rfl,parity]
  rw [add_right_comm _ (d x >>> ((1#64).toNat % 64))]
  rfl

theorem digit_prev (j : ℕ) :
    digit (j+1) + 18446744073709551592#64 = digit j := by
  have hh : digit (j+1) = digit j + 24#64 := by
    rw [digit,digit,show 24#64 = BitVec.ofNat 64 24 by rfl,bv_ofNat_add]
    congr 1
  rw [hh,add_assoc,show 24#64 + 18446744073709551592#64 = (0 : Word) by rfl,add_zero]

theorem advance_regs {u : MachineState} {l : ℕ} (hr : LoopRegs u (l+1)) (hl : l+1 < 49) :
    LoopRegs (moveUp u) l := by
  constructor <;> simp only [moveUp,SymState.toState_getReg,advanceRowRun.res,RegFile.get,E.eval,
    BinOp.eval,hr.sp,hr.fp,hr.bit,hr.ptr,hr.mask,hr.six,hr.globalPtr,hr.modulus,hr.dep,
    hr.sibling,hr.edge,show 50+(l+1+1) = 50+(l+1)+1 by omega,
    show 149+(l+1) = 149+l+1 by omega,show 100+(l+1) = 100+l+1 by omega,
    show l+1+2 = l+2+1 by omega,cell_prev,digit_prev]
  · rw [BitVec.toNat_add,hr.layer,show (18446744073709551615#64).toNat = 2^64-1 by rfl]
    omega
  · rw [BitVec.toNat_add,hr.tag,show (18446744073709551360#64).toNat = 2^64-256 by rfl]
    omega

theorem advance_steps {s u : MachineState} {l : ℕ} {x : Answer}
    (h : Selected s u (l+1) x) (hl : l+1 < 49) :
    ∃ v, Steps verifyImage u 26 29 v ∧ AtRow s v l (reduce chainRadix x) := by
  have ho : advanceRowRun.res.obligs u := by
    simp only [Result.obligs,advanceRowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.regs.fp]
    decide
  have hh := symRun_reloc advanceRowRun rfl advanceRow_at u h.pc ho
  obtain ⟨hm,hx⟩ := storeA_spec (advance_mem h) (chain_node x)
  exact ⟨moveUp u,hh,rfl,advance_regs h.regs hl,hx,h.keep.trans hm⟩


theorem merge_prefix (x : Answer) :
    ((rv64_remu (c x) 135 <<< 8) ||| (b x >>> 56)) =
      (b x >>> 56) + (rv64_remu (c x) 135 <<< 8) := by
  have hb : (b x >>> 56).toNat < 2^8 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have := (b x).isLt;omega
  rw [BitVec.toNat_eq,BitVec.or_comm,concatenate _ _ 8 56 rfl hb,BitVec.toNat_add,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,rv64_remu_toNat _ _ (by decide),
    show (135 : Word).toNat = 135 by rfl]
  omega

theorem mask_mid (w : Word) :
    (w <<< 8) >>> 8 = w &&& 0x00ffffffffffffff := by
  rw [BitVec.toNat_eq,bv_shl_shr_toNat _ _ (by decide),BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod w.toNat 56).symm

def rootNode (x : Answer) : Triple :=
  ⟨x.extractLsb' 0 64,(merkleHigh x <<< 56) ||| (b x &&& 0x00ffffffffffffff),merkleHigh x >>> 8⟩

theorem root_node (x : Answer) : (rootNode x).Holds (reduce merkleRadix x) := by
  have hh : merkleHigh x >>> 8 = 0 := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,merkle_high,
      show (0 : Word).toNat = 0 by rfl]
    omega
  unfold Triple.Holds rootNode
  dsimp only
  rw [BitVec.or_comm,hh]
  exact ⟨Limbs.merkle x,by decide⟩

theorem root_mem {s u : MachineState} {x : Answer} (h : Selected s u 0 x) (pc a : Word) :
    (rootRun.res.st.toState u pc).getMem a = storeA u (rootNode x) a := by
  rw [SymState.toState_getMem]
  simp only [rootRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.regs.fp,h.m,h.hi,h.top,
    show (16320336 : Word)+18446744073709551480#64 = replyPtr by rfl,h.lo,show (8#64).toNat % 64 = 8 from rfl,
    show (56#64).toNat % 64 = 56 from rfl,merge_prefix,mask_mid]
  rfl

structure AtRoot (s u : MachineState) (bit : Bool) (x : Node) : Prop where
  pc : u.pc = if bit then 0x244c else 0x2424
  sp : u.getReg .x2 = 16320080
  fp : u.getReg .x8 = 16320336
  node : NodeAt u workA x
  keep : Quiet (framed s) u

theorem root_steps {s u : MachineState} {r : Route} {o : Opening} {y : Node} {x : Answer}
    (g : Given s r o y) (hs : s.getReg .x2 = 16320336) (h : Selected s u 0 x) :
    ∃ v, Steps verifyImage u 20 26 v ∧ AtRoot s v r.root (reduce merkleRadix x) := by
  have ho : rootRun.res.obligs u := by
    simp only [Result.obligs,rootRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.regs.fp]
    decide
  have hh := symRun_reloc rootRun rfl root_at u h.pc ho
  have gg := given_of_mem g (fun a ha => frame_keeps s hs a (.inl ha))
  have hb := (gg.keep h.keep).root
  have he : u.getMem 73200#64 = BitVec.ofNat 64 r.root.toNat := by
    rw [← hb,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (BitVec.isLt _)]
    rfl
  have hm := storeA_spec (root_mem h (E.eval u rootRun.res.pc + (0x23d4#64 - 0x1000#64)))
    (root_node x)
  refine ⟨_,hh,?_,h.regs.sp,h.regs.fp,hm.2,h.keep.trans hm.1⟩
  simp only [SymState.toState_pc,rootRun.res,E.eval,CmpOp.eval,BinOp.eval,UnOp.eval,he]
  cases r.root <;> rfl

def Done (s u : MachineState) (r : Route) (l : ℕ) (x : Node) :=
  if l = 0 then AtRoot s u r.root x else AtRow s u (l-1) x

def finishNode (l : ℕ) (x : Answer) :=
  reduce (if l = 0 then merkleRadix else chainRadix) x

theorem finish_steps {s u : MachineState} {r : Route} {o : Opening}
    {y : Node} {x : Answer} {l : ℕ} (h : Given s r o y)
    (hs : s.getReg .x2 = 16320336) (hu : Merged s u l x) (hl : l < 49) :
    ∃ n m v, n ≤ 31 ∧ Steps verifyImage u n m v ∧ m ≤ 37 ∧ Done s v r l (finishNode l x) := by
  obtain ⟨w,hw,sw⟩ := select_steps hu
  cases l with
  | zero =>
    obtain ⟨v,hv,cv⟩ := root_steps h hs sw
    simp only [Done,finishNode,if_true]
    exact ⟨_,_,v,by decide,hw.trans hv,by decide,cv⟩
  | succ l =>
    obtain ⟨v,hv,cv⟩ := advance_steps sw hl
    simp only [Done,finishNode,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact ⟨_,_,v,by decide,hw.trans hv,by decide,cv⟩

def RowResult (s u : MachineState) (r : Route) (l : ℕ) (z : Node)
    (c : ExecCost) (hashes cycles : ℕ) : Prop :=
  Done s u r l z ∧ c.calls = hashes ∧ c.blocks = hashes ∧ c.cycles ≤ cycles

def mergeCall (r : Route) (l : ℕ) (a b : Node) : OracleComp HashSpec Node := do
  let p := orient (r.branch l) a b
  let x ← ask (wire (merge r l (r.index l)) p.1 p.2)
  pure (finishNode l x)

theorem finish_merge {s u : MachineState} {r : Route} {o : Opening} {a b y : Node} {l : ℕ}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (hu : Across s u l a b) (hl : l < 49) :
    SimRun verifyImage u (mergeCall r l a b) 83
      (fun v z c => RowResult s v r l z c 1 218) := by
  have hh := (merge_hash h hs hu hl).then_steps_var (M := 31)
    (Q := fun v ans c => RowResult s v r l (finishNode l ans) c 1 218) (by
      rintro w x fee ⟨hw,hc,hb,hy⟩ _
      obtain ⟨n,m,v,hn,hv,hm,cv⟩ := finish_steps h hs hw hl
      refine ⟨n,m,v,hn,hv,cv,?_,?_,?_⟩
      · simp [ExecCost.add,hc]
      · simp [ExecCost.add,hb]
      · change fee.cycles + m ≤ _
        omega)
  have hv := hh.map (finishNode l)
  rw [map_eq_bind_pure_comp] at hv
  refine hv.conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

def siblingCall (r : Route) (o : Opening) (l : ℕ) (a : Node) : OracleComp HashSpec Node := do
  let b ← walk ask (incoming r (l+1) (r.sibling l)) (r.depth l).val (6-(r.depth l).val) (o.edge l)
  mergeCall r l a b

theorem finish_sibling {s u : MachineState} {r : Route} {o : Opening} {a y : Node} {l : ℕ}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (hu : Along s u l a) (hl : l < 49) :
    SimRun verifyImage u (siblingCall r o l a) (141 + 52*(r.depth l).val)
      (fun v z c => RowResult s v r l z c ((r.depth l).val+1) (276 + 191*(r.depth l).val)) := by
  unfold siblingCall
  refine (SimRun.bind (m₂ := 83) (P₂ := fun _ _ _ v z c => RowResult s v r l z c 1 218)
    (across_walk h hs hu hl) ?_).conseq (by omega) ?_
  · rintro t b c ⟨ht,_⟩ _
    exact finish_merge h hs ht hl
  · rintro v z c ⟨_,_,c₁,c₂,⟨_,qa,ba,ya⟩,_,⟨hv,qb,bb,yb⟩,_,rfl⟩ _
    refine ⟨hv,?_,?_,?_⟩ <;> simp only [ExecCost.add,qa,qb,ba,bb]
    omega

def rowCall (r : Route) (o : Opening) (l : ℕ) (x : Node) : OracleComp HashSpec Node := do
  let a ← walk ask (incoming r (l+1) (r.index (l+1))) 6 0 x
  siblingCall r o l a

theorem finish_row {s u : MachineState} {r : Route} {o : Opening} {x y : Node} {l : ℕ}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (hu : AtRow s u l x) (hl : l < 49) :
    SimRun verifyImage u (rowCall r o l x) (510 + 52*(r.depth l).val)
      (fun v z c => RowResult s v r l z c ((r.depth l).val+7) (1479 + 191*(r.depth l).val)) := by
  unfold rowCall
  refine (SimRun.bind (m₂ := 141 + 52*(r.depth l).val)
    (P₂ := fun _ _ _ v z c => RowResult s v r l z c ((r.depth l).val+1)
      (276 + 191*(r.depth l).val)) (along_walk h hs hu hl) ?_).conseq (by omega) ?_
  · rintro t a c ⟨ht,_⟩ _
    exact finish_sibling h hs ht hl
  · rintro v z c ⟨_,_,c₁,c₂,⟨_,qa,ba,ya⟩,_,⟨hv,qb,bb,yb⟩,_,rfl⟩ _
    refine ⟨hv,?_,?_,?_⟩ <;> simp only [ExecCost.add,qa,qb,ba,bb] <;> omega


theorem unroll (r : Route) (o : Opening) (n : ℕ) :
    ftsVerifyRoundsM ask r o (n+1) =
      (ftsVerifyRoundsM ask r o n >>= rowCall r o (48-n)) := by
  rw [ftsVerifyRoundsM]
  rfl

theorem rounds {s : MachineState} {r : Route} {o : Opening} {y : Node}
    (h : Given s r o y) (hp : s.pc = 0x205c) (hs : s.getReg .x2 = 16320336)
    (n : ℕ) (hn : n ≤ 49) :
    SimRun verifyImage s (ftsVerifyRoundsM ask r o n)
      (149 + 510*n + 52*depthSum r.depth n)
      (fun v z c => RowResult s v r (49-n) z c
        (1+7*n+depthSum r.depth n) (284+1479*n+191*depthSum r.depth n)) := by
  induction n with
  | zero =>
    rw [depthSum]
    refine (base_round h hp hs).conseq (by omega) ?_
    rintro v z c ⟨hv,ca,ba,ya⟩ _
    refine ⟨?_,by omega,by omega,by omega⟩
    rw [Done,if_neg (by decide)]
    exact hv
  | succ n ih =>
    rw [unroll,depthSum]
    have hl : 48-n < 49 := by omega
    refine (SimRun.bind (m₂ := 510 + 52*(r.depth (48-n)).val)
      (P₂ := fun _ _ _ v z c => RowResult s v r (48-n) z c ((r.depth (48-n)).val+7)
        (1479+191*(r.depth (48-n)).val)) (ih (by omega)) ?_).conseq (by omega) ?_
    · rintro t x _ ⟨ht,_⟩ _
      rw [Done,if_neg (by omega),show 49-n-1 = 48-n by omega] at ht
      exact finish_row h hs ht hl
    · rintro v z c ⟨_,_,c₁,c₂,⟨_,qa,ba,ya⟩,_,⟨hv,qb,bb,yb⟩,_,rfl⟩ _
      rw [show 49-(n+1) = 48-n by omega]
      refine ⟨hv,?_,?_,?_⟩ <;> simp only [ExecCost.add,qa,qb,ba,bb] <;> omega

/-- The 99 ring walks take 414 oracle steps. The terminal bottom hash
and the 49 parent hashes bring the total to 464 one-block calls. -/
theorem to_root {s : MachineState} {r : Route} {o : Opening} {y : Node}
    (h : Given s r o y) (hp : s.pc = 0x205c) (hs : s.getReg .x2 = 16320336) :
    SimRun verifyImage s (ftsVerifyRoundsM ask r o 49) 31379
      (fun v z c => AtRoot s v r.root z ∧ c.calls = 464 ∧ c.blocks = 464 ∧ c.cycles ≤ 95675) := by
  have hv := rounds h hp hs 49 le_rfl
  rw [r.total] at hv
  refine hv.conseq (by decide) ?_
  rintro v z c ⟨hr,hc,hb,hy⟩ _
  rw [Done,if_pos (by decide)] at hr
  exact ⟨hr,hc,hb,hy⟩

end FtsVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace FtsVerify
open Routing Limbs Contest RingWalk

/-- 10 instructions, 10 ordinary cycles. -/
def rLeftCode : List (BitVec 32) := [
  0xf3043503#32, 0xf2843583#32, 0xf2043603#32, 0xf0043683#32, 0x00a6b823#32,
  0x00b6b423#32, 0x00c6b023#32, 0x00010637#32, 0x01060613#32, 0x02c0006f#32]

shrincs_block rLeftRun := symRun {noAlias := true} rLeftCode 0x1000#64 10

theorem rLeft_at : CodeAt verifyImage 0x2424#64 rLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def rRightCode : List (BitVec 32) := [
  0x00010537#32, 0x01053583#32, 0x01050513#32, 0x01053603#32, 0x00853503#32,
  0xf0043683#32, 0x00b6b023#32, 0x00c6b823#32, 0x00a6b423#32, 0xf2040613#32]

shrincs_block rRightRun := symRun {noAlias := true} rRightCode 0x1000#64 10

theorem rRight_at : CodeAt verifyImage 0x244c#64 rRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def lastCopyCode : List (BitVec 32) := [
  0x01063503#32, 0x00863583#32, 0x00063603#32, 0x02a6b423#32, 0x02b6b023#32,
  0x00c6bc23#32]

shrincs_block lastCopyRun := symRun {noAlias := true} lastCopyCode 0x1000#64 6

theorem lastCopy_at : CodeAt verifyImage 0x2474#64 lastCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def firstOut : Word := 16320456
def nextOut : Word := 16320480

theorem destination {s u : MachineState} (hs : s.getReg .x2 = 16320336)
    (hd : s.getReg .x10 = firstOut) (h : Quiet (framed s) u) :
    u.getMem (16320336 + 18446744073709551360#64) = firstOut := by
  rw [h _ (by unfold Safe;decide),frame_word s hs,← hd]
  rfl

structure Copied (s u : MachineState) (src dst : Word) : Prop where
  data : ∀ x, NodeAt s src x → NodeAt u dst x
  keep : ∀ a, untouched a dst → u.getMem a = s.getMem a

def copyNormal (s : MachineState) := rLeftRun.res.st.toState s 0x2474
def copyReverse (s : MachineState) := rRightRun.res.st.toState s 0x2474
def copySecond (s : MachineState) := lastCopyRun.res.st.toState s 0x248c

theorem copied_normal {s : MachineState} (hf : s.getReg .x8 = 16320336)
    (hd : s.getMem (16320336 + 18446744073709551360#64) = firstOut) :
    Copied s (copyNormal s) workA firstOut := by
  have hm (a : Word) : (copyNormal s).getMem a = copiedTo s workA firstOut a := by
    rw [copyNormal,SymState.toState_getMem]
    simp only [rLeftRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf,hd,
      show 0#64 = (0 : Word) by rfl,add_zero]
    rfl
  constructor
  · intro x hx
    apply copy_node hx
    rw [hm,hm,hm];exact ⟨rfl,rfl,rfl⟩
  · intro a ha
    rw [hm,copiedTo,if_neg ha.1,if_neg ha.2.1,if_neg ha.2.2]

theorem copied_reverse {s : MachineState} (hf : s.getReg .x8 = 16320336)
    (hd : s.getMem (16320336 + 18446744073709551360#64) = firstOut) :
    Copied s (copyReverse s) (digit 0) firstOut := by
  have hm (a : Word) : (copyReverse s).getMem a =
      if a = firstOut+8#64 then s.getMem (digit 0+8#64) else
      if a = firstOut+16#64 then s.getMem (digit 0+16#64) else
      if a = firstOut then s.getMem (digit 0) else s.getMem a := by
    rw [copyReverse,SymState.toState_getMem]
    simp only [rRightRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf,hd,
      show 0#64 = (0 : Word) by rfl,add_zero]
    rfl
  constructor
  · intro x hx
    apply copy_node hx
    rw [hm,hm,hm];exact ⟨rfl,rfl,rfl⟩
  · intro a ha
    rw [hm,if_neg ha.2.1,if_neg ha.2.2,if_neg ha.1]

theorem copied_second {s : MachineState} (hd : s.getReg .x13 = firstOut) :
    Copied s (copySecond s) (s.getReg .x12) nextOut := by
  have hm (a : Word) : (copySecond s).getMem a = copiedTo s (s.getReg .x12) nextOut a := by
    rw [copySecond,SymState.toState_getMem]
    simp only [lastCopyRun.res,memEval,Addr.eval,E.eval,hd,
      show 0#64 = (0 : Word) by rfl]
    rfl
  constructor
  · intro x hx
    apply copy_node hx
    rw [hm,hm,hm];exact ⟨rfl,rfl,rfl⟩
  · intro a ha
    rw [hm,copiedTo,if_neg ha.1,if_neg ha.2.1,if_neg ha.2.2]


theorem Copied.other {s u : MachineState} {p t w : Word} {x : Node}
    (c : Copied s u p t) (h : NodeAt s w x) (h0 : untouched w t)
    (h1 : untouched (w+8#64) t) (h2 : untouched (w+16#64) t) : NodeAt u w x :=
  copy_node h ⟨c.keep _ h0,c.keep _ h1,c.keep _ h2⟩

structure HalfOut (s u : MachineState) (x y : Node) : Prop where
  pc : u.pc = 0x2474
  sp : u.getReg .x2 = 16320080
  dst : u.getReg .x13 = firstOut
  left : NodeAt u firstOut x
  right : NodeAt u (u.getReg .x12) y
  valid : accessible (u.getReg .x12)
  keep : ∀ a, Safe a → untouched a firstOut → u.getMem a = (framed s).getMem a

theorem first_copy {s u : MachineState} {x y : Node} {bit : Bool}
    (h : AtRoot s u bit x) (hs : s.getReg .x2 = 16320336)
    (hd : s.getReg .x10 = firstOut) (hy : NodeAt u (digit 0) y) :
    ∃ v, Steps verifyImage u 10 10 v ∧ HalfOut s v (orient bit x y).1 (orient bit x y).2 := by
  have hd' := destination hs hd h.keep
  cases bit with
  | false =>
    have ho : rLeftRun.res.obligs u := by
      simp only [Result.obligs,rLeftRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        BinOp.eval,h.fp,hd']
      decide
    have hh := symRun_reloc rLeftRun rfl rLeft_at u h.pc ho
    have hc := copied_normal h.fp hd'
    have hv : (copyNormal u).getReg .x13 = firstOut := by
      simp only [copyNormal,SymState.toState_getReg,rLeftRun.res,RegFile.get,E.eval,
        BinOp.eval,h.fp,hd']
    refine ⟨copyNormal u,hh,rfl,h.sp,hv,hc.data _ h.node,?_,?_,
      fun a ha he => (hc.keep a he).trans (h.keep a ha)⟩
    · rw [show (copyNormal u).getReg .x12 = digit 0 by rfl]
      exact hc.other hy (by unfold untouched;decide) (by unfold untouched;decide)
        (by unfold untouched;decide)
    · rw [show (copyNormal u).getReg .x12 = digit 0 by rfl]
      unfold accessible;decide
  | true =>
    have ho : rRightRun.res.obligs u := by
      simp only [Result.obligs,rRightRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        BinOp.eval,h.fp,hd']
      decide
    have hh := symRun_reloc rRightRun rfl rRight_at u h.pc ho
    have hc := copied_reverse h.fp hd'
    have hv : (copyReverse u).getReg .x13 = firstOut := by
      simp only [copyReverse,SymState.toState_getReg,rRightRun.res,RegFile.get,E.eval,
        BinOp.eval,h.fp,hd']
    have hw : (copyReverse u).getReg .x12 = workA := by
      simp only [copyReverse,SymState.toState_getReg,rRightRun.res,RegFile.get,E.eval,
        BinOp.eval,h.fp]
      rfl
    refine ⟨copyReverse u,hh,rfl,h.sp,hv,hc.data _ hy,?_,?_,
      fun a ha he => (hc.keep a he).trans (h.keep a ha)⟩
    · rw [hw]
      exact hc.other h.node (by unfold untouched;decide) (by unfold untouched;decide)
        (by unfold untouched;decide)
    · rw [hw];unfold accessible;decide

structure Written (s u : MachineState) (x y : Node) : Prop where
  pc : u.pc = 0x248c
  sp : u.getReg .x2 = 16320080
  left : NodeAt u firstOut x
  right : NodeAt u nextOut y
  keep : ∀ a, Safe a → untouched a firstOut → untouched a nextOut →
    u.getMem a = (framed s).getMem a

theorem second_copy {s u : MachineState} {x y : Node} (h : HalfOut s u x y) :
    ∃ v, Steps verifyImage u 6 6 v ∧ Written s v x y := by
  have ho : lastCopyRun.res.obligs u := by
    simp only [Result.obligs,lastCopyRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.dst,
      show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨by decide,by decide,by decide,h.valid.1,h.valid.2.1,h.valid.2.2⟩
  have hh := symRun_reloc lastCopyRun rfl lastCopy_at u h.pc ho
  have hc := copied_second h.dst
  exact ⟨copySecond u,hh,rfl,h.sp,hc.other h.left (by unfold untouched;decide)
      (by unfold untouched;decide) (by unfold untouched;decide),hc.data _ h.right,
    fun a ha he ht => (hc.keep a ht).trans (h.keep a ha he)⟩

/-- 14 instructions, 14 ordinary cycles. -/
def popCode : List (BitVec 32) := [
  0x0f813083#32, 0x0f013403#32, 0x0e813483#32, 0x0e013903#32, 0x0d813983#32,
  0x0d013a03#32, 0x0c813a83#32, 0x0c013b03#32, 0x0b813b83#32, 0x0b013c03#32,
  0x0a813c83#32, 0x0a013d03#32, 0x09813d83#32, 0x10010113#32]

shrincs_block popRun := symRun {noAlias := true} popCode 0x1000#64 14

theorem pop_at : CodeAt verifyImage 0x248c#64 popCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem ret_at : CodeAt verifyImage 0x24c4#64 [0x00008067#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def popped (u : MachineState) := popRun.res.st.toState u 0x24c4

def preserved : List Reg := [.x1,.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

theorem restored {s u : MachineState} {x y : Node} (h : Written s u x y)
    (hs : s.getReg .x2 = 16320336) (r : Reg) (hr : r ∈ preserved) :
    (popped u).getReg r = s.getReg r := by
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [popped,SymState.toState_getReg,popRun.res,RegFile.get,E.eval,
    BinOp.eval,h.sp]
  case inr.inl => rw [hs];rfl
  all_goals
    rw [h.keep _ (by unfold Safe;decide) (by unfold untouched;decide)
      (by unfold untouched;decide),frame_word s hs]
    rfl

structure ResultAt (s u : MachineState) (pair : Node × Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  regs : ∀ r, r ∈ preserved → u.getReg r = s.getReg r
  left : NodeAt u firstOut pair.1
  right : NodeAt u nextOut pair.2
  mem : ∀ a : Word, (a.toNat < 16319936 ∨ 16320336 ≤ a.toNat) →
    untouched a firstOut → untouched a nextOut → u.getMem a = s.getMem a

theorem restore_steps {s u : MachineState} {x y : Node} (h : Written s u x y)
    (hs : s.getReg .x2 = 16320336) :
    ∃ v, Steps verifyImage u 15 15 v ∧ ResultAt s v (x,y) := by
  have ho : popRun.res.obligs u := by
    simp only [Result.obligs,popRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  have hu : Steps verifyImage u 14 14 (popped u) := symRun_reloc popRun rfl pop_at u h.pc ho
  have hv := Steps.of_ret ret_at 0 rfl (popped u) rfl
  refine ⟨_,hu.trans hv,?_,?_,?_,?_,?_⟩
  · change (popped u).getReg .x1 &&& ~~~1#64 = _
    rw [restored h hs _ (by decide)]
  · intro r hr
    rw [MachineState.getReg_setPC,restored h hs r hr]
  · exact copy_node h.left ⟨rfl,rfl,rfl⟩
  · exact copy_node h.right ⟨rfl,rfl,rfl⟩
  · intro a ha ht hw
    change u.getMem a = s.getMem a
    rw [h.keep a (by unfold Safe;omega) ht hw,frame_keeps s hs a ha]

theorem exit_steps {s u : MachineState} {r : Route} {o : Opening} {x y : Node}
    (h : Given s r o y) (hs : s.getReg .x2 = 16320336) (hd : s.getReg .x10 = firstOut)
    (hu : AtRoot s u r.root x) :
    ∃ v, Steps verifyImage u 31 31 v ∧ ResultAt s v (orient r.root x y) := by
  have gg := given_of_mem h (fun a ha => frame_keeps s hs a (.inl ha))
  obtain ⟨t,ht,ct⟩ := first_copy hu hs hd (gg.keep hu.keep).peer
  obtain ⟨w,hw,cw⟩ := second_copy ct
  obtain ⟨v,hv,cv⟩ := restore_steps cw hs
  exact ⟨_,(ht.trans hw).trans hv,cv⟩


/-- Native FTS verification, including both output orderings and RET.
This covers every sequence of oracle answers and every valid depth schedule. -/
theorem run {s : MachineState} {r : Route} {o : Opening} {y : Node}
    (h : Given s r o y) (hp : s.pc = 0x205c) (hs : s.getReg .x2 = 16320336)
    (hd : s.getReg .x10 = firstOut) :
    SimRun verifyImage s (ftsVerifyM ask r o y) 31410
      (fun u pair cost => ResultAt s u pair ∧ cost.calls = 464 ∧
        cost.blocks = 464 ∧ cost.cycles ≤ 95706) := by
  have hh := (to_root h hp hs).then_steps_var (M := 31)
    (Q := fun v x c => ResultAt s v (orient r.root x y) ∧
      c.calls = 464 ∧ c.blocks = 464 ∧ c.cycles ≤ 95706) (by
      rintro u x fee ⟨hu,hc,hb,hy⟩ _
      obtain ⟨v,hv,cv⟩ := exit_steps h hs hd hu
      refine ⟨31,31,v,le_rfl,hv,cv,?_,?_,?_⟩
      · simp [ExecCost.add,hc]
      · simp [ExecCost.add,hb]
      · change fee.cycles + 31 ≤ _
        omega)
  have hv := hh.map (fun x => orient r.root x y)
  rw [map_eq_bind_pure_comp] at hv
  unfold ftsVerifyM
  refine hv.conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

end FtsVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace FtsVerify
open Routing Limbs Contest RingWalk

/-- Caller saves its frame pointer in s0. Each of the two adjacent
calls passes a buffer inside that frame. -/
structure Invocation (s u : MachineState) (pc ret arg : Word) : Prop where
  target : u.pc = pc
  link : u.getReg .x1 = ret
  argReg : u.getReg .x10 = arg
  reg : RegsPreserved [.x1,.x10] s u
  mem : u.mem = s.mem

theorem invoke_route (s : MachineState) (hp : s.pc = 0x1534) (hf : s.getReg .x8 = 16320800) :
    ∃ u, Steps verifyImage s 3 3 u ∧ Invocation s u 0x1e44 0x1540 16320504 := by
  let v := execInstrBr s (.ADDI .x10 .x8 0xed8)
  let w := execInstrBr v (.AUIPC .x1 1)
  have fs : fetch verifyImage s = some (.base (.ADDI .x10 .x8 0xed8)) := by unfold fetch;rw [hp];rfl
  have hv : Steps verifyImage s 1 1 v := Steps.step fs rfl (.refl _)
  have pv : v.pc = 0x1538 := by change s.pc + 4 = _;rw [hp];rfl
  have fv : fetch verifyImage v = some (.base (.AUIPC .x1 1)) := by unfold fetch;rw [pv];rfl
  have hw : Steps verifyImage v 1 1 w := Steps.step fv rfl (.refl _)
  have pw : w.pc = 0x153c := by change v.pc + 4 = _;rw [pv];rfl
  have fw : fetch verifyImage w = some (.base (.JALR .x1 .x1 0x90c)) := by unfold fetch;rw [pw];rfl
  have hu : Steps verifyImage w 1 1 (execInstrBr w (.JALR .x1 .x1 0x90c)) :=
    Steps.step fw rfl (.refl _)
  refine ⟨_,(hv.trans hw).trans hu,?_,?_,?_,?_,rfl⟩
  · simp only [w,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),pv]
    rfl
  · change w.pc + 4 = _
    rw [pw];rfl
  · simp only [w,v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x10),
      MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0),hf]
    rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [w,v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr.1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr.2)]

theorem invoke_fts (s : MachineState) (hp : s.pc = 0x1540) (hf : s.getReg .x8 = 16320800) :
    ∃ u, Steps verifyImage s 3 3 u ∧ Invocation s u 0x205c 0x154c firstOut := by
  let v := execInstrBr s (.ADDI .x10 .x8 0xea8)
  let w := execInstrBr v (.AUIPC .x1 1)
  have fs : fetch verifyImage s = some (.base (.ADDI .x10 .x8 0xea8)) := by unfold fetch;rw [hp];rfl
  have hv : Steps verifyImage s 1 1 v := Steps.step fs rfl (.refl _)
  have pv : v.pc = 0x1544 := by change s.pc + 4 = _;rw [hp];rfl
  have fv : fetch verifyImage v = some (.base (.AUIPC .x1 1)) := by unfold fetch;rw [pv];rfl
  have hw : Steps verifyImage v 1 1 w := Steps.step fv rfl (.refl _)
  have pw : w.pc = 0x1548 := by change v.pc + 4 = _;rw [pv];rfl
  have fw : fetch verifyImage w = some (.base (.JALR .x1 .x1 0xb18)) := by unfold fetch;rw [pw];rfl
  have hu : Steps verifyImage w 1 1 (execInstrBr w (.JALR .x1 .x1 0xb18)) :=
    Steps.step fw rfl (.refl _)
  refine ⟨_,(hv.trans hw).trans hu,?_,?_,?_,?_,rfl⟩
  · simp only [w,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),pv]
    rfl
  · change w.pc + 4 = _
    rw [pw];rfl
  · simp only [w,v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x10),
      MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0),hf]
    rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [w,v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr.1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr.2)]

structure Loaded (s : MachineState) (q : Digest) (o : Opening) (y : Node) : Prop where
  pos : (s.getMem 0x11d88).toNat = q.1.val
  cut : NodeAt s (digit 1) o.privateCut
  edge : ∀ j, j < 49 → NodeAt s (digit (j+2)) (o.edge j)
  peer : NodeAt s (digit 0) y
  fit : (Caller.verifier.input s).num < 2^242
  rank : (Caller.verifier.input s).num % routes = q.2.val
  tables : Routing.Tables .verifier s

theorem Loaded.transfer {s u : MachineState} {q : Digest} {o : Opening} {y : Node}
    (h : Loaded s q o y) (hm : u.mem = s.mem) : Loaded u q o y := by
  cases s
  cases u
  cases hm
  exact ⟨h.pos,h.cut,h.edge,h.peer,h.fit,h.rank,h.tables.ring,h.tables.depth⟩


def Clear (a : Word) := outside a 0x11df0 0 199 ∧
  (a.toNat < 16319936 ∨ 16320336 ≤ a.toNat)

theorem route_preserves {s u : MachineState} {q : Digest} (h : Routed .verifier s u q)
    (a : Word) (ha : Clear a) : u.getMem a = s.getMem a := by
  rw [h.mem a ha.1,Caller.saved]
  have hh := ha.2
  rw [if_neg (by intro e;subst a;exact absurd hh (by decide)),
    if_neg (by intro e;subst a;exact absurd hh (by decide))]

theorem clear_low {a : Word} (ha : a.toNat < 73200) : Clear a := by
  refine ⟨.inl ?_,.inl (by omega)⟩
  change a.toNat < 73200
  exact ha

theorem loaded_to_given {s u : MachineState} {q : Digest} {o : Opening} {y : Node}
    (h : Loaded s q o y) (hr : Routed .verifier s u q) : Given u q.route o y := by
  have hm := route_preserves hr
  have val (j : ℕ) (hj : j ≤ 50) (x : Node) (hx : NodeAt s (digit j) x) : NodeAt u (digit j) x := by
    have hh := digit_nat hj
    refine copy_node hx ⟨hm _ (clear_low (by omega)),hm _ (clear_low ?_),hm _ (clear_low ?_)⟩
    · rw [BitVec.toNat_add,hh,show (8#64).toNat = 8 by rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [BitVec.toNat_add,hh,show (16#64).toNat = 16 by rfl,Nat.mod_eq_of_lt (by omega)]
      omega
  exact ⟨by rw [hm _ (clear_low (by decide))];exact h.pos,hr.bits.1,hr.bits.2,hr.rows,
    hr.depths,val _ (by decide) _ h.cut,fun j hj => val _ (by omega) _ (h.edge _ hj),
    val _ (by decide) _ h.peer⟩

structure Called (s u : MachineState) (q : Digest) (o : Opening) (y : Node) : Prop where
  pc : u.pc = 0x205c
  sp : u.getReg .x2 = 16320336
  out : u.getReg .x10 = firstOut
  link : u.getReg .x1 = 0x154c
  data : Given u q.route o y
  regs : ∀ r, r ∈ preserved → r ≠ .x1 → u.getReg r = s.getReg r
  mem : ∀ a, Clear a → u.getMem a = s.getMem a

theorem route_and_call {s : MachineState} {q : Digest} {o : Opening} {y : Node}
    (h : Loaded s q o y) (hp : s.pc = 0x1534) (hs : s.getReg .x2 = 16320336)
    (hf : s.getReg .x8 = 16320800) :
    ∃ u n m, Steps verifyImage s n m u ∧ n ≤ 1907 ∧ m ≤ 2384 ∧ Called s u q o y := by
  obtain ⟨v,hv,cv⟩ := invoke_route s hp hf
  have gv := h.transfer cv.mem
  obtain ⟨t,n,m,ht,hn,hm,ct⟩ := run_route .verifier v q cv.target
    ((cv.reg _ (by decide)).trans hs) cv.argReg gv.fit gv.rank gv.tables.ring gv.tables.depth
  have pt : t.pc = 0x1540 := by rw [ct.pc,cv.link];rfl
  have ft := (ct.regs .x8 (by decide)).trans ((cv.reg _ (by decide)).trans hf)
  obtain ⟨u,hu,cu⟩ := invoke_fts t pt ft
  have reg (r : Reg) (hr : r ∈ preserved) (hne : r ≠ .x1) : u.getReg r = s.getReg r := by
    have hn : r ∉ [Reg.x1,Reg.x10] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨hne,fun e => absurd (e ▸ hr : Reg.x10 ∈ preserved) (by decide)⟩
    have hnr : r ∉ routeTemps := by
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [cu.reg _ hn,ct.regs _ hnr,cv.reg _ hn]
  refine ⟨u,_,_,(hv.trans ht).trans hu,by omega,by omega,cu.target,
    (reg _ (by decide) (by decide)).trans hs,cu.argReg,cu.link,?_,reg,?_⟩
  · exact given_of_mem (loaded_to_given gv ct) (fun a _ => congrFun cu.mem a)
  · intro a ha
    exact (congrFun cu.mem a).trans ((route_preserves ct a ha).trans (congrFun cv.mem a))


structure ToLevels (s u : MachineState) (pair : Node × Node) : Prop where
  pc : u.pc = 0x154c
  regs : ∀ r, r ∈ preserved → r ≠ .x1 → u.getReg r = s.getReg r
  left : NodeAt u firstOut pair.1
  right : NodeAt u nextOut pair.2
  mem : ∀ a, Clear a → untouched a firstOut → untouched a nextOut → u.getMem a = s.getMem a

/-- From the end of the padding checks to the start of the hypertree
loop, including both AUIPC/JALR calls and their returns. -/
theorem route_and_verify {s : MachineState} {q : Digest} {o : Opening} {y : Node}
    (h : Loaded s q o y) (hp : s.pc = 0x1534) (hs : s.getReg .x2 = 16320336)
    (hf : s.getReg .x8 = 16320800) :
    SimRun verifyImage s (ftsVerifyM ask q.route o y) 33317
      (fun u pair cost => ToLevels s u pair ∧ cost.calls = 464 ∧
        cost.blocks = 464 ∧ cost.cycles ≤ 98090) := by
  obtain ⟨t,n,m,ht,hn,hm,ct⟩ := route_and_call h hp hs hf
  have hh := run ct.data ct.pc ct.sp ct.out
  refine (SimRun.steps_then ht hh).conseq (by omega) ?_
  rintro u pair c ⟨fee,⟨hu,hc,hb,hy⟩,_,rfl⟩ _
  refine ⟨⟨?_,?_,hu.left,hu.right,?_⟩,?_,?_,?_⟩
  · rw [hu.pc,ct.link];rfl
  · exact fun r hr he => (hu.regs r hr).trans (ct.regs r hr he)
  · exact fun a ha h₁ h₂ => (hu.mem a ha.2 h₁ h₂).trans (ct.mem a ha)
  · simp [ExecCost.add,hc]
  · simp [ExecCost.add,hb]
  · change m+fee.cycles ≤ _
    omega

end FtsVerify
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Levels
open Routing Limbs Contest RingWalk FtsVerify

/-- Paired hypertree queries use a 104-bit header before their 129-bit nodes. -/
def mix40 (a b : Word) := (b <<< 40) ||| (a >>> 24)
def mix41 (a b : Word) := (b <<< 41) ||| (a >>> 23)

theorem mix40_spec (a b : Word) :
    (mix40 a b).toNat = a.toNat / 2^24 + b.toNat % 2^24 * 2^40 := by
  have h : (a >>> 24).toNat < 2^40 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have := a.isLt;omega
  rw [mix40,BitVec.or_comm,concatenate _ _ 40 24 rfl h,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem mix41_spec (a b : Word) :
    (mix41 a b).toNat = a.toNat / 2^23 + b.toNat % 2^23 * 2^41 := by
  have h : (a >>> 23).toNat < 2^41 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have := a.isLt;omega
  rw [mix41,BitVec.or_comm,concatenate _ _ 41 23 rfl h,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

def words (head extra : Word) (a b : Triple) : ℕ → Word
  | 0 => head
  | 1 => (a.low <<< 40) ||| extra
  | 2 => mix40 a.low a.middle
  | 3 => (b.low <<< 41) ||| mix40 a.middle a.high
  | 4 => mix41 b.low b.middle
  | 5 => mix41 b.middle b.high
  | _ => 0

theorem words_value {head extra : Word} {a b : Triple} {x y : Node}
    (ha : a.Holds x) (hb : b.Holds y) (he : extra.toNat < 2^40) :
    (S2795.Wire.packWords 8 (words head extra a b)).toNat =
      head.toNat + extra.toNat * 2^64 + 2^104*(x.toNat + 2^129*y.toNat) := by
  have hw : (S2795.Wire.packWords 8 (words head extra a b)).toNat =
      head.toNat + ((a.low <<< 40) ||| extra).toNat * 2^64 +
      (mix40 a.low a.middle).toNat * 2^128 +
      ((b.low <<< 41) ||| mix40 a.middle a.high).toNat * 2^192 +
      (mix41 b.low b.middle).toNat * 2^256 + (mix41 b.middle b.high).toNat * 2^320 := by
    simp only [S2795.Wire.packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num [words,show (0 : Word).toNat = 0 from rfl]
  have hh := ha.2
  have hh' := hb.2
  have hm : (mix40 a.middle a.high).toNat < 2^41 := by
    rw [mix40_spec];have := a.middle.isLt;omega
  rw [hw,BitVec.or_comm _ extra,concatenate _ _ 40 24 rfl he,mix40_spec,
    BitVec.or_comm _ (mix40 a.middle a.high),concatenate _ _ 41 23 rfl hm,mix40_spec,
    mix41_spec,mix41_spec,Triple.value ha,Triple.value hb]
  omega

theorem pair_block {head extra : Word} {a b : Triple} {x y : Node}
    (ha : a.Holds x) (hb : b.Holds y) (he : extra.toNat < 2^40)
    (tag l tr i c st ctr : ℕ)
    (ht : head.toNat + extra.toNat * 2^64 =
      tag + 256 * (l + 4 * (tr + 2^37 * (i + 1024 * (c + 32 * (st + 128 * ctr)))))) :
    S2795.Wire.packWords 8 (words head extra a b) = HT.block tag l tr i c st ctr x y 0 := by
  have hw := words_value (head := head) ha hb he
  rw [ht] at hw
  apply BitVec.eq_of_toNat_eq
  rw [HT.block,BitVec.toNat_ofNat,show (0 : Node).toNat = 0 from rfl]
  have := (S2795.Wire.packWords 8 (words head extra a b)).isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem public_block {a b : Triple} {x y : Node} (ha : a.Holds x) (hb : b.Holds y) :
    S2795.Wire.packWords 8 (words 0x1000000000000307 0 a b) =
      HT.parent 3 0 0 8 0 (x,y) :=
  pair_block ha hb (by decide) _ _ _ _ _ _ _ (by decide)

/-- 41 instructions, 41 ordinary cycles. -/
def publicQCode : List (BitVec 32) := [
  0xea843503#32, 0xeb043583#32, 0xeb843603#32, 0x000126b7#32, 0xdb068693#32,
  0x0186b683#32, 0xec043703#32, 0xec843783#32, 0xed043803#32, 0x00a69693#32,
  0x00100893#32, 0x03c89893#32, 0x30788893#32, 0x0116e6b3#32, 0xf4d43c23#32,
  0x02851693#32, 0xf6d43023#32, 0x01855513#32, 0x02859693#32, 0x00a6e533#32,
  0xf6a43423#32, 0x0185d593#32, 0x02861613#32, 0x00b665b3#32, 0x02971513#32,
  0x00b56533#32, 0xf6a43823#32, 0x01775713#32, 0x02979513#32, 0x00e56533#32,
  0xf6a43c23#32, 0x0177d793#32, 0x02981813#32, 0x00f86533#32, 0xf8a43023#32,
  0xf8043423#32, 0xf8043823#32, 0xf5840513#32, 0x04000593#32, 0xe4840613#32,
  0x00000293#32]

shrincs_block publicQRun := symRun {noAlias := true} publicQCode 0x1000#64 41

theorem publicQ_at : CodeAt verifyImage 0x17b8#64 publicQCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def storeBlock (s : MachineState) (p : Word) (f : ℕ → Word) (a : Word) : Word :=
  if a = p + 56#64 then f 7 else
  if a = p + 48#64 then f 6 else
  if a = p + 40#64 then f 5 else
  if a = p + 32#64 then f 4 else
  if a = p + 24#64 then f 3 else
  if a = p + 16#64 then f 2 else
  if a = p + 8#64 then f 1 else
  if a = p + 0#64 then f 0 else
  s.getMem a

theorem load_block {s u : MachineState} {p : Word} {f : ℕ → Word}
    (h : ∀ a, u.getMem a = storeBlock s p f a) (j : ℕ) (hj : j < 8) :
    u.getMem (p + BitVec.ofNat 64 (8*j)) = f j := by
  rw [h]
  interval_cases j <;> simp [storeBlock]

theorem read_block {s u : MachineState} {p : Word} {f : ℕ → Word}
    (h : ∀ a, u.getMem a = storeBlock s p f a)
    (hp : p.toNat % 8 = 0) (hb : p.toNat + 8*8 < 2^64)
    (h₁ : u.getReg .x10 = p) (h₂ : u.getReg .x11 = 64) :
    hashInput u = asQuery (S2795.Wire.packWords 8 f) := by
  unfold hashInput
  rw [h₂,h₁]
  apply congrArg (fun block : Block => asQuery block)
  apply BitVec.eq_of_toNat_eq
  change (readBuffer _ _ (8*8)).toNat = _
  rw [readBuffer_eq_packWords u p 8 hp hb,BitVec.toNat_cast,
    S2795.Wire.packWords_toNat,S2795.Wire.packWords_toNat]
  apply Finset.sum_congr rfl
  intro j hj
  rw [load_block h j (Finset.mem_range.mp hj)]

structure PublicKeyAt (s : MachineState) (pk : BitVec 128) : Prop where
  low : s.getMem 32 = pk.extractLsb' 0 64
  high : s.getMem 40 = pk.extractLsb' 64 64

structure FinalPair (s : MachineState) (pk : BitVec 128) (pair : Node × Node) : Prop where
  pc : s.pc = 0x17b8
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  tree : s.getMem 0x11dc8 = 0
  key : PublicKeyAt s pk
  left : NodeAt s firstOut pair.1
  right : NodeAt s nextOut pair.2

def publicSent (s : MachineState) := publicQRun.res.st.toState s 0x185c
def publicWords (s : MachineState) :=
  words 0x1000000000000307 0 (loadNode s firstOut) (loadNode s nextOut)

theorem public_mem {s : MachineState} {pk : BitVec 128} {pair : Node × Node}
    (h : FinalPair s pk pair) (a : Word) :
    (publicSent s).getMem a = storeBlock s 16320632 (publicWords s) a := by
  rw [publicSent,SymState.toState_getMem]
  simp only [publicQRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,
    show 73160#64 = (0x11dc8 : Word) from rfl,h.tree]
  unfold storeBlock publicWords
  simp only [words,show (0 : Word) = 0#64 from rfl,BitVec.or_zero]
  rfl


theorem public_steps {s : MachineState} {pk : BitVec 128} {pair : Node × Node}
    (h : FinalPair s pk pair) :
    Steps verifyImage s 41 41 (publicSent s) ∧ hashArgumentsValid (publicSent s) = true ∧
    hashInput (publicSent s) = asQuery (HT.parent 3 0 0 8 0 pair) ∧
    (publicSent s).getReg .x12 = 16320360 ∧ (publicSent s).getReg .x5 = 0 ∧
    (publicSent s).getReg .x8 = 16320800 := by
  have ho : publicQRun.res.obligs s := by
    simp only [Result.obligs,publicQRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_reloc publicQRun rfl publicQ_at s h.pc ho
  have h₁ : (publicSent s).getReg .x10 = 16320632 := by
    simp only [publicSent,SymState.toState_getReg,publicQRun.res,RegFile.get,E.eval,BinOp.eval,h.fp]
    rfl
  have h₂ : (publicSent s).getReg .x11 = 64 := rfl
  have h₃ : (publicSent s).getReg .x12 = 16320360 := by
    simp only [publicSent,SymState.toState_getReg,publicQRun.res,RegFile.get,E.eval,BinOp.eval,h.fp]
    rfl
  refine ⟨hh,hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) (by decide) (by decide)
    (by decide) (by decide),?_,h₃,rfl,h.fp⟩
  rw [read_block (public_mem h) (by decide) (by decide) h₁ h₂]
  exact congrArg asQuery (public_block (a := loadNode s firstOut) (b := loadNode s nextOut)
    h.left h.right)

structure Compare (u : MachineState) (pk : BitVec 128) (ans : Answer) : Prop where
  pc : u.pc = 0x1860
  frame : Frame .verify u
  fp : u.getReg .x8 = 16320800
  key : PublicKeyAt u pk
  low : u.getMem 16320360 = ans.extractLsb' 0 64
  high : u.getMem 16320368 = ans.extractLsb' 64 64

theorem public_hash {s : MachineState} {pk : BitVec 128} {pair : Node × Node}
    (h : FinalPair s pk pair) :
    SimRun verifyImage s (ask (HT.parent 3 0 0 8 0 pair)) 42
      (fun u ans c => Compare u pk ans ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 171) := by
  obtain ⟨st,hv,hq,h₃,h₅,h₈⟩ := public_steps h
  have hf : fetch verifyImage (publicSent s) = some (.base .ECALL) := by
    unfold fetch;rw [show (publicSent s).pc = 0x185c from rfl];rfl
  refine (SimRun.steps_then st (SimRun.of_hash hf h₅ hv hq)).conseq le_rfl ?_
  rintro u ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (publicSent s) ans
  rw [h₃] at hw
  have keep (a : Word) (ha : a.toNat ≤ 40 ∨ 16320792 ≤ a.toNat) :
      (writeHash (publicSent s) ans).getMem a = s.getMem a := by
    rw [writeHash_getMem_ne,public_mem h,storeBlock]
    · repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by decide))]
    all_goals rw [h₃];intro he;subst a;exact absurd ha (by decide)
  refine ⟨⟨(writeHash_pc _ _).trans (by rfl),⟨?_,?_⟩,(writeHash_getReg _ _ _).trans h₈,
    ⟨?_,?_⟩,hw.1,hw.2.1⟩,rfl,rfl,rfl⟩
  · rw [writeHash_getReg];exact h.frame.1
  · rw [keep _ (by decide)];exact h.frame.2
  · rw [keep _ (by decide)];exact h.key.low
  · rw [keep _ (by decide)];exact h.key.high

/-- 9 instructions, 9 ordinary cycles. -/
def compareKeyCode : List (BitVec 32) := [
  0xe4843503#32, 0x02003583#32, 0xe5043603#32, 0x02803683#32, 0x00b54533#32,
  0x00d64633#32, 0x00c56533#32, 0x00a03533#32, 0x0080006f#32]

shrincs_block compareKeyRun := symRun {noAlias := true} compareKeyCode 0x1000#64 9

theorem compareKey_at : CodeAt verifyImage 0x1860#64 compareKeyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def rejectCode : List (BitVec 32) := [
  0x00100513#32]

shrincs_block rejectRun := symRun {noAlias := true} rejectCode 0x1000#64 1

theorem reject_at : CodeAt verifyImage 0x1884#64 rejectCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem low_eq (ans : Answer) (pk : BitVec 128) :
    ((ans.extractLsb' 0 64 ^^^ pk.extractLsb' 0 64) |||
      (ans.extractLsb' 64 64 ^^^ pk.extractLsb' 64 64)) = 0#64 ↔ ans.extractLsb' 0 128 = pk := by
  rw [BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,BitVec.xor_eq_zero_iff]
  constructor
  · rintro ⟨hl,hh⟩
    have h := congrArg₂ (fun hi lo : Word => hi ++ lo) hh hl
    change ans.extractLsb' 64 64 ++ ans.extractLsb' 0 64 =
      pk.extractLsb' 64 64 ++ pk.extractLsb' 0 64 at h
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
      BitVec.extractLsb'_append_extractLsb'] at h
    exact h
  · intro e
    rw [← e,BitVec.extractLsb'_extractLsb'_of_le (by decide),
      BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    exact ⟨rfl,rfl⟩

def Finished (s : MachineState) (ok : Bool) : Prop :=
  s.pc = finalPC .verify ∧ Frame .verify s ∧ (s.getReg .x10 = 0 ↔ ok = true)

theorem Finished.result {s : MachineState} {ok : Bool} (h : Finished s ok) :
    returned .verify s = if ok then some () else none := by
  simp only [verify_return,h.2.2]

theorem reject_steps {s : MachineState} (hp : s.pc = 0x1884) (hf : Frame .verify s) :
    ∃ u, Steps verifyImage s 1 1 u ∧ Finished u false := by
  have h := symRun_reloc rejectRun rfl reject_at s hp (by trivial)
  refine ⟨_,h,rfl,hf,?_⟩
  simp only [SymState.toState_getReg,rejectRun.res,RegFile.get,E.eval]
  decide

theorem compare_steps {s : MachineState} {pk : BitVec 128} {ans : Answer}
    (h : Compare s pk ans) :
    ∃ u, Steps verifyImage s 9 9 u ∧ Finished u (ans.extractLsb' 0 128 == pk) := by
  have ho : compareKeyRun.res.obligs s := by
    simp only [Result.obligs,compareKeyRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    decide
  have hh := symRun_reloc compareKeyRun rfl compareKey_at s h.pc ho
  refine ⟨_,hh,rfl,h.frame,?_⟩
  simp only [SymState.toState_getReg,compareKeyRun.res,RegFile.get,E.eval,BinOp.eval,h.fp,
    show (16320800 : Word)+18446744073709551176#64 = 16320360 by rfl,
    show (16320800 : Word)+18446744073709551184#64 = 16320368 by rfl,
    show 32#64 = (32 : Word) by rfl,show 40#64 = (40 : Word) by rfl,
    h.low,h.high,h.key.low,h.key.high,beq_iff_eq]
  have snez (w : Word) : (if (0#64).ult w then (1 : Word) else 0) = 0 ↔ w = 0#64 := by
    simp only [BitVec.ult_iff_toNat_lt,BitVec.toNat_eq (x := w),show (0#64).toNat = 0 from rfl]
    split
    · exact iff_of_false (by decide) (by omega)
    · exact iff_of_true rfl (by omega)
  rw [snez,low_eq]


theorem last_level {s : MachineState} {pk : BitVec 128} {pair : Node × Node}
    (h : FinalPair s pk pair) (p : Pos) (data : HTFields) (ctr top : ℕ) :
    SimRun verifyImage s (HT.levelsM ask pk p data ctr top [] pair) 51
      (fun u ok c => Finished u ok ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 180) := by
  have hh := (public_hash h).then_steps_var (M := 9)
    (Q := fun v x c => Finished v (x.extractLsb' 0 128 == pk) ∧
      c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 180) (by
      rintro u x fee ⟨hu,hc,hb,hy⟩ _
      obtain ⟨v,hv,cv⟩ := compare_steps hu
      refine ⟨9,9,v,le_rfl,hv,cv,?_,?_,?_⟩ <;> simp [ExecCost.add,hc,hb,hy])
  have hr := hh.map (fun x => x.extractLsb' 0 128 == pk)
  rw [map_eq_bind_pure_comp] at hr
  rw [HT.levelsM,HT.rootM,bind_assoc]
  simp only [pure_bind]
  refine hr.conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

end Levels
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Levels
open Routing Limbs Contest RingWalk FtsVerify

def wordHead (layer tree leaf : Word) : Word :=
  ((leaf <<< 47) ||| (layer + (tree <<< 10))) + 8#64

def wordExtra (off ctr : Word) : Word :=
  ((if (0#64).ult off then (1 : Word) else 0) + 18446744073709551615#64) &&& (ctr <<< 5)

theorem head_spec {p : Pos} {l : ℕ} {layer tree leaf : Word} (hl : l < 4)
    (ha : layer.toNat = 256*l) (ht : tree.toNat = HT.tree p l) (hf : leaf.toNat = HT.leaf p l) :
    (wordHead layer tree leaf).toNat =
      8 + 256*(l+4*(HT.tree p l + 2^37 * HT.leaf p l)) := by
  have htr := Address.tree_lt p l
  have hle := Address.leaf_lt p l
  have he : (layer + (tree <<< 10)).toNat = 256*l + HT.tree p l*2^10 := by
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,ha,ht];omega
  rw [wordHead,BitVec.toNat_add,BitVec.or_comm,concatenate _ _ 47 17 rfl (by omega),he,
    hf,show (8#64).toNat = 8 by rfl]
  omega

theorem extra_spec {l k : ℕ} {off ctr : Word} (ho : off.toNat = 8*l)
    (hc : ctr.toNat = k) (hk : k < 2^24) :
    (wordExtra off ctr).toNat = (if l = 0 then k else 0) * 2^5 := by
  have he : ((0#64).ult off = true) ↔ l ≠ 0 := by
    rw [BitVec.ult_iff_toNat_lt,ho,show (0#64).toNat = 0 by rfl];omega
  unfold wordExtra
  by_cases hl : l = 0
  · rw [if_neg (mt he.mp (not_not.mpr hl)),if_pos hl,
      show (0 : Word) + 18446744073709551615#64 = BitVec.allOnes 64 from rfl,
      BitVec.and_comm,BitVec.and_allOnes,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hc,Nat.mod_eq_of_lt (by omega)]
  · rw [if_pos (he.mpr hl),if_neg hl,show (1 : Word)+18446744073709551615#64 = 0#64 by rfl,
      BitVec.zero_and];rfl

theorem word_block {p : Pos} {l k : ℕ} {off ctr layer tree leaf : Word}
    {a b : Triple} {pair : Node × Node}
    (hl : l < 4) (ha : layer.toNat = 256*l) (ht : tree.toNat = HT.tree p l)
    (hf : leaf.toNat = HT.leaf p l) (ho : off.toNat = 8*l) (hc : ctr.toNat = k)
    (hk : k < 2^24) (hx : a.Holds pair.1) (hy : b.Holds pair.2) :
    S2795.Wire.packWords 8 (words (wordHead layer tree leaf) (wordExtra off ctr) a b) =
      HT.wordBlock p l k pair := by
  have hh := head_spec hl ha ht hf
  have hg := extra_spec ho hc hk
  apply pair_block hx hy
  · rw [hg]; split <;> omega
  · rw [hh,hg];omega

/-- 9 instructions, 9 ordinary cycles. -/
def startLevelsCode : List (BitVec 32) := [
  0x00000a93#32, 0x00000b13#32, 0x00000993#32, 0x4e8a0b93#32, 0x00f91c37#32,
  0x6c8c0c13#32, 0x4c8a3c83#32, 0x00f91d37#32, 0x720d0d13#32]

shrincs_block startLevelsRun := symRun {noAlias := true} startLevelsCode 0x1000#64 9

theorem startLevels_at : CodeAt verifyImage 0x154c#64 startLevelsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 14 ordinary cycles. -/
def putNonceCode : List (BitVec 32) := [
  0x00f91537#32, 0x9c050513#32, 0x01650533#32, 0x00053a03#32, 0x034cf533#32,
  0x000115b7#32, 0x2905b583#32, 0x00011637#32, 0x27060613#32, 0x01660633#32,
  0x00a63023#32]

shrincs_block putNonceRun := symRun {noAlias := true} putNonceCode 0x1000#64 11

theorem putNonce_at : CodeAt verifyImage 0x1570#64 putNonceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- The remaining mixed-radix nonce digits, least significant first. -/
def salts (z : HTFields) : ℕ → ℕ
  | 0 => HT.nonce z 0 + 11 * (HT.nonce z 1 + 10 * (HT.nonce z 2 + 10 * HT.nonce z 3))
  | 1 => HT.nonce z 1 + 10 * (HT.nonce z 2 + 10 * HT.nonce z 3)
  | 2 => HT.nonce z 2 + 10 * HT.nonce z 3
  | 3 => HT.nonce z 3
  | _ => 0

theorem split_salts (z : HTFields) (l : ℕ) (hl : l < 4) :
    salts z l % R_nonce l = HT.nonce z l ∧ salts z l / R_nonce l = salts z (l+1) := by
  have a : HT.nonce z 0 < 11 := z.1.1.isLt
  have b : HT.nonce z 1 < 10 := z.1.2.1.isLt
  have c : HT.nonce z 2 < 10 := z.1.2.2.1.isLt
  have d : HT.nonce z 3 < 12 := z.1.2.2.2.isLt
  interval_cases l <;> simp only [salts,R_nonce] <;> omega

structure LayerRegs (s : MachineState) (l : ℕ) : Prop where
  sp : s.getReg .x2 = 16320336
  fp : s.getReg .x8 = 16320800
  layer : (s.getReg .x19).toNat = l
  tag : (s.getReg .x21).toNat = 256*l
  off : s.getReg .x22 = BitVec.ofNat 64 (8*l)
  auth : s.getReg .x23 = digit (52+l) + 8#64
  bound : s.getReg .x24 = BitVec.ofNat 64 (16324296 + 24*l)
  mul : s.getReg .x26 = BitVec.ofNat 64 (16324384 + 16*l)

def levelTemps : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x20,
  .x25,.x28,.x29,.x30,.x31]

theorem LayerRegs.keep {s u : MachineState} {l : ℕ}
    (h : LayerRegs s l) (r : RegsPreserved levelTemps s u) : LayerRegs u l := by
  constructor <;> rw [r _ (by decide)]
  exact h.sp
  exact h.fp
  exact h.layer
  exact h.tag
  exact h.off
  exact h.auth
  exact h.bound
  exact h.mul

structure CurrentPair (s : MachineState) (pair : Node × Node) : Prop where
  left : NodeAt s firstOut pair.1
  right : NodeAt s nextOut pair.2

structure AtLevel (s : MachineState) (z : HTFields) (l : ℕ) (pair : Node × Node) : Prop where
  pc : s.pc = 0x1570
  regs : LayerRegs s l
  rest : (s.getReg .x25).toNat = salts z l
  roots : CurrentPair s pair

theorem start_levels {s u : MachineState} {z : HTFields} {pair : Node × Node}
    (h : ToLevels s u pair) (hs : s.getReg .x2 = 16320336) (hf : s.getReg .x8 = 16320800)
    (hd : s.getReg .x20 = 65552) (hn : (s.getMem (digit 51)).toNat = salts z 0) :
    ∃ v, Steps verifyImage u 9 9 v ∧ AtLevel v z 0 pair ∧ v.mem = u.mem := by
  have he := (h.regs .x20 (by decide) (by decide)).trans hd
  have ho : startLevelsRun.res.obligs u := by
    simp only [Result.obligs,startLevelsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,he]
    decide
  have hh := symRun_reloc startLevelsRun rfl startLevels_at u h.pc ho
  have hm := h.mem (digit 51) (clear_low (by decide)) (by unfold untouched;decide)
    (by unfold untouched;decide)
  refine ⟨_,hh,⟨rfl,⟨(h.regs _ (by decide) (by decide)).trans hs,
    (h.regs _ (by decide) (by decide)).trans hf,rfl,rfl,rfl,?_,rfl,rfl⟩,?_,h.left,h.right⟩,rfl⟩
  · simp only [SymState.toState_getReg,startLevelsRun.res,RegFile.get,E.eval,BinOp.eval,he]
    rfl
  · simp only [SymState.toState_getReg,startLevelsRun.res,RegFile.get,E.eval,BinOp.eval,he]
    rw [show (65552 : Word) + 1224#64 = digit 51 by rfl,hm,hn]


def nonceAddr (l : ℕ) := cell 70256 l
def nonceRad (l : ℕ) := cell 16320960 l

theorem cell4_valid (base : Word) (l : ℕ) (hb : room base 4) (hl : l < 4) :
    accessValid (base + BitVec.ofNat 64 (8*l)) 8 = true := cell_valid hb hl

theorem nonce_addr {l : ℕ} (hl : l < 4) :
    70256 ≤ (nonceAddr l).toNat ∧ (nonceAddr l).toNat < 70288 := by
  rw [nonceAddr,cell_nat (by unfold room;decide : room 70256 4) hl.le,
    show (70256 : Word).toNat = 70256 by rfl]
  omega

def nonceState (s : MachineState) := putNonceRun.res.st.toState s 0x159c

theorem nonce_mem {s : MachineState} {l : ℕ} (hr : LayerRegs s l) (a : Word) :
    (nonceState s).getMem a = if a = nonceAddr l then
      rv64_remu (s.getReg .x25) (s.getMem (nonceRad l)) else s.getMem a := by
  rw [nonceState,SymState.toState_getMem]
  simp only [putNonceRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hr.off]
  rw [add_comm _ 70256#64,add_comm _ 16320960#64];rfl

structure AtWord (s : MachineState) (z : HTFields) (l k : ℕ) (pair : Node × Node) : Prop where
  pc : s.pc = 0x159c
  regs : LayerRegs s l
  rest : (s.getReg .x25).toNat = salts z l
  rad : (s.getReg .x20).toNat = R_nonce l
  ctr : (s.getReg .x11).toNat = k
  nonce : (s.getMem (nonceAddr l)).toNat = HT.nonce z l
  roots : CurrentPair s pair

theorem put_nonce {s : MachineState} {z : HTFields} {l k : ℕ} {pair : Node × Node}
    (h : AtLevel s z l pair) (hl : l < 4)
    (hr : (s.getMem (nonceRad l)).toNat = R_nonce l) (hk : (s.getMem 70288).toNat = k) :
    Steps verifyImage s 11 14 (nonceState s) ∧ AtWord (nonceState s) z l k pair ∧
    ∀ a, a ≠ nonceAddr l → (nonceState s).getMem a = s.getMem a := by
  have ho : putNonceRun.res.obligs s := by
    simp only [Result.obligs,putNonceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.regs.off]
    rw [add_comm _ 70256#64,add_comm _ 16320960#64]
    exact ⟨cell4_valid _ _ (by unfold room;decide) hl,cell4_valid _ _ (by unfold room;decide) hl⟩
  have hh := symRun_reloc putNonceRun rfl putNonce_at s h.pc ho
  have keep (a : Word) (ha : a ≠ nonceAddr l) : (nonceState s).getMem a = s.getMem a := by
    rw [nonce_mem h.regs,if_neg ha]
  have ne (a : Word) (ha : 70288 ≤ a.toNat) : a ≠ nonceAddr l := by
    intro he; rw [he] at ha;exact (nonce_addr hl).2.not_ge ha
  refine ⟨hh,⟨rfl,h.regs.keep (SymState.regsPreserved rfl s _),h.rest,?_,?_,?_,
    copy_node h.roots.left ?_,copy_node h.roots.right ?_⟩,keep⟩
  · simp only [nonceState,SymState.toState_getReg,putNonceRun.res,RegFile.get,E.eval,
      BinOp.eval,h.regs.off]
    rw [add_comm];exact hr
  · exact hk
  · have he : s.getMem (nonceRad l) ≠ 0#64 := by
      rw [Ne,BitVec.toNat_eq,hr]
      interval_cases l <;> decide
    rw [nonce_mem h.regs,if_pos rfl,rv64_remu_toNat _ _ he,h.rest,hr,(split_salts z l hl).1]
  all_goals exact ⟨keep _ (ne _ (by decide)),keep _ (ne _ (by decide)),keep _ (ne _ (by decide))⟩

/-- 51 instructions, 51 ordinary cycles. -/
def wordQCode : List (BitVec 32) := [
  0x01603533#32, 0x00559593#32, 0xea843603#32, 0xeb043683#32, 0xeb843703#32,
  0xec043783#32, 0xec843803#32, 0x000128b7#32, 0xdb088893#32, 0x016888b3#32,
  0x0008b883#32, 0x000122b7#32, 0xd9028293#32, 0x016282b3#32, 0x0002b283#32,
  0xed043303#32, 0x00a89893#32, 0x011a88b3#32, 0x02f29293#32, 0x0112e8b3#32,
  0x00888893#32, 0xfff50513#32, 0x00b57533#32, 0xe7143423#32, 0x02861593#32,
  0x00a5e533#32, 0xe6a43823#32, 0x01865613#32, 0x02869513#32, 0x00c56533#32,
  0xe6a43c23#32, 0x0186d693#32, 0x02871713#32, 0x00d766b3#32, 0x02979513#32,
  0x00d56533#32, 0xe8a43023#32, 0x0177d793#32, 0x02981513#32, 0x00f56533#32,
  0xe8a43423#32, 0x01785513#32, 0x02931313#32, 0x00a36533#32, 0xe8a43823#32,
  0xe8043c23#32, 0xea043023#32, 0xe6840513#32, 0x04000593#32, 0xf5840613#32,
  0x00000293#32]

shrincs_block wordQRun := symRun {noAlias := true} wordQCode 0x1000#64 51

theorem wordQ_at : CodeAt verifyImage 0x159c#64 wordQCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def wordSent (s : MachineState) := wordQRun.res.st.toState s 0x1668

def wordData (s : MachineState) (l : ℕ) := words
  (wordHead (s.getReg .x21) (s.getMem (cell 73136 l)) (s.getMem (cell 73104 l)))
  (wordExtra (BitVec.ofNat 64 (8*l)) (s.getReg .x11))
  (loadNode s firstOut) (loadNode s nextOut)

theorem word_mem {s : MachineState} {l : ℕ} (hr : LayerRegs s l) (a : Word) :
    (wordSent s).getMem a = storeBlock s 16320392 (wordData s l) a := by
  rw [wordSent,SymState.toState_getMem]
  simp only [wordQRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hr.fp,hr.off]
  rw [add_comm _ 73104#64,add_comm _ 73136#64]
  rfl

structure Coordinates (s : MachineState) (p : Pos) (l : ℕ) : Prop where
  tree : (s.getMem (cell 73136 l)).toNat = HT.tree p l
  leaf : (s.getMem (cell 73104 l)).toNat = HT.leaf p l

theorem word_steps {s : MachineState} {z : HTFields} {l k : ℕ} {p : Pos} {pair : Node × Node}
    (h : AtWord s z l k pair) (hl : l < 4) (hk : k < 2^24) (hc : Coordinates s p l) :
    Steps verifyImage s 51 51 (wordSent s) ∧ hashArgumentsValid (wordSent s) = true ∧
    hashInput (wordSent s) = asQuery (HT.wordBlock p l k pair) ∧
    (wordSent s).getReg .x12 = 16320632 ∧ (wordSent s).getReg .x5 = 0 ∧
    RegsPreserved [.x5,.x6,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17] s (wordSent s) := by
  have hr := h.regs
  have ho : wordQRun.res.obligs s := by
    simp only [Result.obligs,wordQRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.fp,hr.off]
    repeat' apply And.intro
    all_goals try decide
    all_goals rw [add_comm];exact cell4_valid _ _ (by unfold room;decide) hl
  have hh := symRun_reloc wordQRun rfl wordQ_at s h.pc ho
  have h₁ : (wordSent s).getReg .x10 = 16320392 := by
    simp only [wordSent,SymState.toState_getReg,wordQRun.res,RegFile.get,E.eval,BinOp.eval,hr.fp]
    rfl
  have h₂ : (wordSent s).getReg .x11 = 64 := rfl
  have h₃ : (wordSent s).getReg .x12 = 16320632 := by
    simp only [wordSent,SymState.toState_getReg,wordQRun.res,RegFile.get,E.eval,BinOp.eval,hr.fp]
    rfl
  refine ⟨hh,hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) (by decide) (by decide)
    (by decide) (by decide),?_,h₃,rfl,SymState.regsPreserved rfl s _⟩
  rw [read_block (word_mem hr) (by decide) (by decide) h₁ h₂]
  have he : (BitVec.ofNat 64 (8*l)).toNat = 8*l := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact congrArg asQuery (word_block (pair := pair) (a := loadNode s firstOut)
    (b := loadNode s nextOut) hl hr.tag hc.tree hc.leaf he h.ctr hk h.roots.left h.roots.right)


def outsideWord (a : Word) := (a.toNat < 16320392 ∨ 16320456 ≤ a.toNat) ∧
  (a.toNat < 16320632 ∨ 16320664 ≤ a.toNat)

theorem answer_keeps {s : MachineState} {l : ℕ} (hr : LayerRegs s l)
    (hd : (wordSent s).getReg .x12 = 16320632) (ans : Answer) (a : Word) (ha : outsideWord a) :
    (writeHash (wordSent s) ans).getMem a = s.getMem a := by
  rw [writeHash_getMem_ne,word_mem hr,storeBlock]
  · repeat' rw [if_neg (by intro e;subst a;exact absurd ha (by unfold outsideWord;decide))]
  all_goals rw [hd];intro e;subst a;exact absurd ha (by unfold outsideWord;decide)

structure AtCheck (s u : MachineState) (z : HTFields) (l : ℕ) (x : Answer) : Prop where
  pc : u.pc = 0x166c
  regs : LayerRegs u l
  rest : (u.getReg .x25).toNat = salts z l
  rad : (u.getReg .x20).toNat = R_nonce l
  nonce : (u.getMem (nonceAddr l)).toNat = HT.nonce z l
  first : u.getMem 16320632 = x.extractLsb' 0 64
  second : u.getMem 16320640 = b x
  third : u.getMem 16320648 = c x
  last : u.getMem 16320656 = d x
  mem : ∀ a, outsideWord a → a ≠ nonceAddr l → u.getMem a = s.getMem a

theorem nonce_below {l : ℕ} (hl : l < 4) : outsideWord (nonceAddr l) := by
  have := (nonce_addr hl).2
  unfold outsideWord;omega

theorem after_nonce {s u : MachineState} {p : Pos} {l : ℕ} (hc : Coordinates s p l)
    (hl : l < 4) (hm : ∀ a, a ≠ nonceAddr l → u.getMem a = s.getMem a) :
    Coordinates u p l := by
  have ne (base : Word) (hb : room base 4) (hv : 73104 ≤ base.toNat) :
      cell base l ≠ nonceAddr l := by
    have hh := (nonce_addr hl).2
    intro he;rw [← he,cell_nat hb hl.le] at hh;omega
  constructor
  · rw [hm _ (ne _ (by unfold room;decide) (by decide))];exact hc.tree
  · rw [hm _ (ne _ (by unfold room;decide) (by decide))];exact hc.leaf

/-- The nonce store and WOTS query, valid on all four hypertree layers. -/
theorem word_hash {s : MachineState} {z : HTFields} {l k : ℕ} {p : Pos} {pair : Node × Node}
    (h : AtLevel s z l pair) (hl : l < 4) (hk : k < 2^24) (hc : Coordinates s p l)
    (hr : (s.getMem (nonceRad l)).toNat = R_nonce l) (hc₀ : (s.getMem 70288).toNat = k) :
    SimRun verifyImage s (ask (HT.wordBlock p l k pair)) 63
      (fun u x c => AtCheck s u z l x ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 195) := by
  obtain ⟨st,ct,mt⟩ := put_nonce h hl hr hc₀
  obtain ⟨sv,hv,hq,hd,h₅,rv⟩ := word_steps ct hl hk (after_nonce hc hl mt)
  have hf : fetch verifyImage (wordSent (nonceState s)) = some (.base .ECALL) := by
    unfold fetch;rw [show (wordSent (nonceState s)).pc = 0x1668 from rfl];rfl
  refine (SimRun.steps_then (st.trans sv) (SimRun.of_hash hf h₅ hv hq)).conseq le_rfl ?_
  rintro _ x _ ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (wordSent (nonceState s)) x
  rw [hd] at hw
  have hm := answer_keeps ct.regs hd x
  have rr : RegsPreserved levelTemps (nonceState s) (writeHash (wordSent (nonceState s)) x) := by
    intro r hn
    rw [writeHash_getReg]
    exact rv.mono (by simp [levelTemps]) r hn
  refine ⟨⟨(writeHash_pc _ _).trans (by rfl),ct.regs.keep rr,?_,?_,?_,hw.1,
    hw.2.1,hw.2.2.1,hw.2.2.2,fun a ha he => (hm a ha).trans (mt a he)⟩,rfl,rfl,rfl⟩
  · rw [writeHash_getReg,rv _ (by decide)];exact ct.rest
  · rw [writeHash_getReg,rv _ (by decide)];exact ct.rad
  · rw [hm _ (nonce_below hl)];exact ct.nonce

end Levels
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Levels
open Routing Limbs Contest RingWalk FtsVerify

/-- 7 instructions, 7 ordinary cycles. -/
def testHighCode : List (BitVec 32) := [
  0xf6843603#32, 0xf5843503#32, 0x000c3683#32, 0xf6043583#32, 0x03061613#32,
  0x03065713#32, 0x00d71a63#32]

shrincs_block testHighRun := symRun {noAlias := true} testHighCode 0x1000#64 7

theorem testHigh_at : CodeAt verifyImage 0x166c#64 testHighCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def testMiddleCode : List (BitVec 32) := [
  0xff8c3683#32, 0x00d58a63#32]

shrincs_block testMiddleRun := symRun {noAlias := true} testMiddleCode 0x1000#64 2

theorem testMiddle_at : CodeAt verifyImage 0x1688#64 testMiddleCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def middleLtCode : List (BitVec 32) := [
  0x00d5b6b3#32, 0x0140006f#32]

shrincs_block middleLtRun := symRun {noAlias := true} middleLtCode 0x1000#64 2

theorem middleLt_at : CodeAt verifyImage 0x1690#64 middleLtCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def highLtCode : List (BitVec 32) := [
  0x00d76a63#32]

shrincs_block highLtRun := symRun {noAlias := true} highLtCode 0x1000#64 1

theorem highLt_at : CodeAt verifyImage 0x1698#64 highLtCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def highFailCode : List (BitVec 32) := [
  0x1e80006f#32]

shrincs_block highFailRun := symRun {noAlias := true} highFailCode 0x1000#64 1

theorem highFail_at : CodeAt verifyImage 0x169c#64 highFailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def lowLtCode : List (BitVec 32) := [
  0xff0c3683#32, 0x00d536b3#32]

shrincs_block lowLtRun := symRun {noAlias := true} lowLtCode 0x1000#64 2

theorem lowLt_at : CodeAt verifyImage 0x16a0#64 lowLtCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def toCarryCode : List (BitVec 32) := [
  0x1c068e63#32]

shrincs_block toCarryRun := symRun {noAlias := true} toCarryCode 0x1000#64 1

theorem toCarry_at : CodeAt verifyImage 0x16a8#64 toCarryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def limit (l : ℕ) := KH * CT l * NX l
def boundPtr (l : ℕ) := BitVec.ofNat 64 (16324296 + 24*l)
def upper (l : ℕ) := BitVec.ofNat 64 (limit l / 2^128)
def medium (l : ℕ) := BitVec.ofNat 64 (limit l / 2^64)
def lower (l : ℕ) := BitVec.ofNat 64 (limit l)

structure Bounds (s : MachineState) (l : ℕ) : Prop where
  hi : s.getMem (boundPtr l) = upper l
  mid : s.getMem (boundPtr l + 18446744073709551608#64) = medium l
  low : s.getMem (boundPtr l + 18446744073709551600#64) = lower l

/-- Read one aligned literal directly from the corresponding eight image
bytes. This avoids normalizing a full sequence of data-segment stores. -/
theorem image_word (k : Caller) (j : ℕ) (a v : Word)
    (ha : a = k.addr + BitVec.ofNat 64 (8*j)) (hj : 8*j+8 ≤ k.img.data.length)
    (hv : bytesToWordLE ((k.img.data.drop (8*j)).take 8) = v) :
    k.loaded.getMem a = v := by
  rw [ha,← hv]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let x := i/8
  have hx : x < 8 := by unfold x;omega
  have he := k.data_bounds
  have hz := getByte_aligned_eq k.loaded k.addr he.1 j x hx (by omega)
  have had : BitVec.ofNat 64 (k.addr.toNat + (8*j+x)) =
      k.addr + BitVec.ofNat 64 (8*j+x) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have ht := getByte_writeBytesAsWords_eq initialMachine k.addr k.img.data he.1 he.2
    (8*j+x) (by omega)
  rw [had] at hz
  have hu : extractByte (k.loaded.getMem (k.addr + BitVec.ofNat 64 (8*j))) x =
      extractByte (bytesToWordLE ((k.img.data.drop (8*j)).take 8)) x := by
    rw [← hz,extractByte_bytesToWordLE _ _ hx,List.getElem?_take_of_lt hx,List.getElem?_drop,
      List.getElem?_eq_getElem (by omega)]
    exact ht
  have hb := congrArg (fun w : Byte => w.getLsbD (i%8)) hu
  have hr : i%8 < 8 := Nat.mod_lt _ (by decide)
  simp only [extractByte_getLsbD,hr,decide_true,Bool.true_and,
    show x*8+i%8 = i by unfold x;omega] at hb
  exact hb

theorem loaded_bounds (l : ℕ) (hl : l < 4) : Bounds Caller.verifier.loaded l := by
  constructor
  · apply image_word .verifier (435+3*l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .verifier (434+3*l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .verifier (433+3*l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel

theorem loaded_nonce (l : ℕ) (hl : l < 4) :
    (Caller.verifier.loaded.getMem (nonceRad l)).toNat = R_nonce l := by
  have e : Caller.verifier.loaded.getMem (nonceRad l) = BitVec.ofNat 64 (R_nonce l) := by
    apply image_word .verifier (18+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel
  rw [e];interval_cases l <;> decide

theorem Bounds.keep {s u : MachineState} {l : ℕ} (h : Bounds s l) (hl : l < 4)
    (hm : ∀ a : Word, 16320816 ≤ a.toNat → u.getMem a = s.getMem a) :
    Bounds u l := by
  constructor
  · rw [hm _ (by interval_cases l <;> decide),h.hi]
  · rw [hm _ (by interval_cases l <;> decide),h.mid]
  · rw [hm _ (by interval_cases l <;> decide),h.low]

theorem initial_bounds (i : Input candidate.sizes .verify) (l : ℕ) (hl : l < 4) :
    Bounds (setup .verify (bodyStart .verify i)) l ∧
    ((setup .verify (bodyStart .verify i)).getMem (nonceRad l)).toNat = R_nonce l := by
  refine ⟨(loaded_bounds l hl).keep hl (setup_data .verifier i),?_⟩
  have e := setup_data .verifier i (nonceRad l) (by interval_cases l <;> decide)
  exact (congrArg BitVec.toNat e).trans (loaded_nonce l hl)

def lowWord (x : Answer) := x.extractLsb' 0 64
def highWord (x : Answer) := ((c x <<< 48) >>> 48)

theorem input_value (x : Answer) : x.toNat % 2^144 = (lowWord x).toNat +
    (b x).toNat * 2^64 + (highWord x).toNat * 2^128 := by
  rw [highWord,bv_shl_shr_toNat _ _ (by decide)]
  simp only [lowWord,b,c,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  omega

theorem limit_value (l : ℕ) (hl : l < 4) :
    limit l = (lower l).toNat + (medium l).toNat * 2^64 + (upper l).toNat * 2^128 := by
  interval_cases l <;> decide

def testTemps : List Reg := [.x10,.x11,.x12,.x13,.x14]
def checkPC (v : Bool) : Word := if v then 0x16ac else 0x1884

structure Testing (s u : MachineState) (x : Answer) : Prop where
  lo : u.getReg .x10 = lowWord x
  mid : u.getReg .x11 = b x
  sh : u.getReg .x12 = c x <<< 48
  regs : RegsPreserved testTemps s u
  mem : u.mem = s.mem

theorem Testing.keep {s u v : MachineState} {x : Answer}
    (h : Testing s u x) (hr : RegsPreserved [.x13] u v) (hm : v.mem = u.mem) :
    Testing s v x :=
  ⟨(hr _ (by decide)).trans h.lo,(hr _ (by decide)).trans h.mid,(hr _ (by decide)).trans h.sh,
    h.regs.trans hr (fun _ a => a) (by simp [testTemps]),hm.trans h.mem⟩

theorem high_steps {s u : MachineState} {l : ℕ} {x : Answer} {z : HTFields}
    (h : AtCheck s u z l x) (hl : l < 4) (hb : Bounds u l) :
    ∃ v, Steps verifyImage u 7 7 v ∧ Testing u v x ∧
      v.pc = (if highWord x = upper l then 0x1688 else 0x1698) ∧
      v.getReg .x14 = highWord x ∧ v.getReg .x13 = upper l := by
  have hr : u.getReg .x24 = boundPtr l := h.regs.bound
  have ho : testHighRun.res.obligs u := by
    simp only [Result.obligs,testHighRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.regs.fp,
      hr,show 0#64 = (0 : Word) by rfl,add_zero]
    interval_cases l <;> decide
  have hh := symRun_reloc testHighRun rfl testHigh_at u h.pc ho
  refine ⟨_,hh,⟨?_,?_,?_,SymState.regsPreserved rfl u _,rfl⟩,?_,?_,?_⟩
  all_goals simp only [SymState.toState_getReg,SymState.toState_pc,testHighRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.regs.fp,hr,show 0#64 = (0 : Word) by rfl,
    show (16320800 : Word)+18446744073709551448#64 = 16320632 by rfl,
    show (16320800 : Word)+18446744073709551456#64 = 16320640 by rfl,
    show (16320800 : Word)+18446744073709551464#64 = 16320648 by rfl,
    h.first,h.second,h.third,hb.hi,show (48#64).toNat % 64 = 48 by rfl]
  all_goals try rfl
  simp only [bne_iff_ne,ne_eq,highWord]
  split_ifs <;> first | contradiction | rfl

theorem high_branch {s : MachineState} {x y : Word} (hp : s.pc = 0x1698)
    (hx : s.getReg .x14 = x) (hy : s.getReg .x13 = y) :
    ∃ v n, Steps verifyImage s n n v ∧ n ≤ 2 ∧
      v.pc = checkPC (decide (x.toNat < y.toNat)) ∧ RegsPreserved [.x13] s v ∧ v.mem = s.mem := by
  obtain ⟨u,hu,pu,ru,mu⟩ : ∃ u, Steps verifyImage s 1 1 u ∧
      u.pc = (if x.toNat < y.toNat then 0x16ac else 0x169c) ∧
      RegsPreserved [.x13] s u ∧ u.mem = s.mem := by
    have h := symRun_reloc highLtRun rfl highLt_at s hp (by trivial)
    refine ⟨_,h,?_,SymState.regsPreserved rfl s _,rfl⟩
    simp only [SymState.toState_pc,highLtRun.res,E.eval,CmpOp.eval,hx,hy,BitVec.ult_iff_toNat_lt]
    split <;> rfl
  by_cases he : x.toNat < y.toNat
  · rw [if_pos he] at pu
    exact ⟨u,1,hu,by decide,by simp [checkPC,he,pu],ru,mu⟩
  · rw [if_neg he] at pu
    have hv := symRun_reloc highFailRun rfl highFail_at u pu (by trivial)
    refine ⟨_,_,hu.trans hv,by decide,?_,?_,?_⟩
    · rw [checkPC,decide_eq_false he];rfl
    · exact ru.trans (SymState.regsPreserved rfl u _ : RegsPreserved [.x13] _ _)
        (fun _ a => a) (fun _ a => a)
    · exact mu


theorem middle_steps {s : MachineState} {l : ℕ} {x : Word} (hp : s.pc = 0x1688)
    (hx : s.getReg .x11 = x) (ha : s.getReg .x24 = boundPtr l)
    (hl : l < 4) (hb : Bounds s l) :
    ∃ u, Steps verifyImage s 2 2 u ∧
      u.pc = (if x = medium l then 0x16a0 else 0x1690) ∧ u.getReg .x13 = medium l ∧
      RegsPreserved [.x13] s u ∧ u.mem = s.mem := by
  have ho : testMiddleRun.res.obligs s := by
    simp only [Result.obligs,testMiddleRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha]
    interval_cases l <;> decide
  have hh := symRun_reloc testMiddleRun rfl testMiddle_at s hp ho
  refine ⟨_,hh,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,testMiddleRun.res,E.eval,BinOp.eval,CmpOp.eval,hx,ha,hb.mid,beq_iff_eq]
    split <;> rfl
  · simp only [SymState.toState_getReg,testMiddleRun.res,RegFile.get,E.eval,BinOp.eval,ha,hb.mid]

theorem lt_steps {s : MachineState} {l : ℕ} {x : Answer} (hl : l < 4) (hb : Bounds s l)
    (ha : s.getReg .x24 = boundPtr l) (hx : s.getReg .x10 = lowWord x)
    (hy : s.getReg .x11 = b x) (hm : s.getReg .x13 = medium l)
    (hp : s.pc = (if b x = medium l then 0x16a0 else 0x1690)) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = 0x16a8 ∧
      u.getReg .x13 = (if (if b x = medium l then (lowWord x).toNat < (lower l).toNat
        else (b x).toNat < (medium l).toNat) then 1 else 0) ∧
      RegsPreserved [.x13] s u ∧ u.mem = s.mem := by
  split at hp
  · rename_i he
    have ho : lowLtRun.res.obligs s := by
      simp only [Result.obligs,lowLtRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha]
      interval_cases l <;> decide
    have hh := symRun_reloc lowLtRun rfl lowLt_at s hp ho
    refine ⟨_,hh,rfl,?_,SymState.regsPreserved rfl s _,rfl⟩
    simp only [SymState.toState_getReg,lowLtRun.res,RegFile.get,E.eval,BinOp.eval,
      hx,ha,hb.low,BitVec.ult_iff_toNat_lt,if_pos he]
  · rename_i he
    have hh := symRun_reloc middleLtRun rfl middleLt_at s hp (by trivial)
    refine ⟨_,hh,rfl,?_,SymState.regsPreserved rfl s _,rfl⟩
    simp only [SymState.toState_getReg,middleLtRun.res,RegFile.get,E.eval,BinOp.eval,
      hy,hm,BitVec.ult_iff_toNat_lt,if_neg he]


def tailLess (x : Answer) (l : ℕ) : Bool :=
  decide (if b x = medium l then (lowWord x).toNat < (lower l).toNat
    else (b x).toNat < (medium l).toNat)

theorem to_carry {s : MachineState} {flag : Bool} (hp : s.pc = 0x16a8)
    (h : s.getReg .x13 = if flag then 1 else 0) :
    ∃ u, Steps verifyImage s 1 1 u ∧ u.pc = checkPC flag ∧
      RegsPreserved [.x13] s u ∧ u.mem = s.mem := by
  have hh := symRun_reloc toCarryRun rfl toCarry_at s hp (by trivial)
  refine ⟨_,hh,?_,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_pc,toCarryRun.res,E.eval,CmpOp.eval,h]
  cases flag <;> rfl

theorem Bounds.same {s u : MachineState} {l : ℕ} (h : Bounds s l)
    (hm : u.mem = s.mem) : Bounds u l :=
  ⟨(congrFun hm _).trans h.hi,(congrFun hm _).trans h.mid,(congrFun hm _).trans h.low⟩

theorem tail_steps {s t : MachineState} {l : ℕ} {x : Answer} (hl : l < 4)
    (h : Testing s t x) (hp : t.pc = 0x1688) (ha : s.getReg .x24 = boundPtr l)
    (hb : Bounds s l) :
    ∃ u, Steps verifyImage t 5 5 u ∧ Testing s u x ∧ u.pc = checkPC (tailLess x l) := by
  have ht := (h.regs .x24 (by decide)).trans ha
  obtain ⟨v,hv,pv,vm,rv,mv⟩ := middle_steps hp h.mid ht hl (hb.same h.mem)
  have cv := h.keep rv mv
  obtain ⟨w,hw,pw,ww,rw',mw⟩ := lt_steps hl (hb.same cv.mem)
    ((rv .x24 (by decide)).trans ht) cv.lo cv.mid vm pv
  have he : w.getReg .x13 = if tailLess x l then 1 else 0 := by
    simp only [tailLess,decide_eq_true_eq,ww]
  obtain ⟨u,hu,pu,ru,mu⟩ := to_carry pw he
  exact ⟨_,(hv.trans hw).trans hu,(cv.keep rw' mw).keep ru mu,pu⟩

def inRange (x : Answer) (l : ℕ) := decide (x.toNat % 2^144 < limit l)

theorem inRange_eq (x : Answer) (l : ℕ) (hl : l < 4) :
    inRange x l = if highWord x = upper l then tailLess x l
      else decide ((highWord x).toNat < (upper l).toNat) := by
  unfold inRange
  have lo := (lowWord x).isLt
  have lm := (b x).isLt
  have bl := (lower l).isLt
  have bm := (medium l).isLt
  rw [input_value,limit_value l hl]
  split
  · rename_i he
    rw [he,tailLess]
    apply decide_eq_decide.mpr
    split
    · rename_i hm
      rw [hm]
      omega
    · rename_i hm
      rw [BitVec.toNat_eq] at hm
      omega
  · rename_i he
    rw [BitVec.toNat_eq] at he
    apply decide_eq_decide.mpr
    omega


theorem test_range {s u : MachineState} {l : ℕ} {x : Answer} {z : HTFields}
    (h : AtCheck s u z l x) (hl : l < 4) (hb : Bounds u l) :
    ∃ v n, Steps verifyImage u n n v ∧ n ≤ 12 ∧ Testing u v x ∧
      v.pc = checkPC (inRange x l) := by
  obtain ⟨t,ht,ct,pt,th,tu⟩ := high_steps h hl hb
  rw [inRange_eq _ _ hl]
  by_cases he : highWord x = upper l
  · rw [if_pos he] at pt ⊢
    obtain ⟨v,hv,cv,pv⟩ := tail_steps hl ct pt h.regs.bound hb
    exact ⟨_,_,ht.trans hv,by decide,cv,pv⟩
  · rw [if_neg he] at pt ⊢
    obtain ⟨v,n,hv,hn,pv,rv,mv⟩ := high_branch pt th tu
    exact ⟨_,_,ht.trans hv,by omega,ct.keep rv mv,pv⟩

theorem checked_frame {s u v : MachineState} {l : ℕ} {x : Answer} {z : HTFields}
    (hf : Frame .verify s) (h : AtCheck s u z l x) (hl : l < 4) (hv : Testing u v x) :
    Frame .verify v := by
  constructor
  · rw [hv.regs _ (by decide)]
    exact h.regs.sp
  · have he : stack .verify - 24 ≠ nonceAddr l := by
      have hh := (nonce_addr hl).2
      intro e
      rw [← e,show (stack .verify - 24).toNat = 16320792 by rfl] at hh
      omega
    exact (congrFun hv.mem _).trans ((h.mem _ (by unfold outsideWord;decide) he).trans hf.2)

theorem bounds_after {s u : MachineState} {l : ℕ} {x : Answer} {z : HTFields}
    (hb : Bounds s l) (h : AtCheck s u z l x) (hl : l < 4) : Bounds u l := by
  apply hb.keep hl
  intro a ha
  apply h.mem a (by unfold outsideWord;omega)
  intro e
  rw [e] at ha
  have := (nonce_addr hl).2
  omega

theorem reject_word {s u : MachineState} {l : ℕ} {x : Answer} {z : HTFields}
    (hf : Frame .verify s) (h : AtCheck s u z l x) (hl : l < 4) (hb : Bounds s l)
    (he : ¬ x.toNat % 2^144 < KH * CT l * NX l) :
    ∃ v n, Steps verifyImage u n n v ∧ n ≤ 13 ∧ Finished v false := by
  obtain ⟨t,n,ht,hn,ct,pt⟩ := test_range h hl (bounds_after hb h hl)
  simp only [inRange,limit,decide_eq_false he,checkPC,Bool.false_eq_true,if_false] at pt
  obtain ⟨v,hv,cv⟩ := reject_steps pt (checked_frame hf h hl ct)
  exact ⟨_,_,ht.trans hv,by omega,cv⟩


def screen (l : ℕ) (x : Answer) : Option Answer :=
  if x.toNat % 2^144 < limit l then some x else none

theorem screen_decode (l : ℕ) (x : Answer) :
    (screen l x).bind (HT.decodeWord l) = HT.decodeWord l x := by
  unfold screen limit
  split
  · rfl
  · rename_i h
    rw [HT.decodeWord]
    simp only [if_neg h,Option.bind_none]

def Screened (s v : MachineState) (z : HTFields) (l : ℕ) : Option Answer → Prop
  | none => Finished v false
  | some x => x.toNat % 2^144 < limit l ∧ v.pc = 0x16ac ∧
      ∃ u, AtCheck s u z l x ∧ Testing u v x

/-- All three comparison paths, including equality at the 144-bit cutoff. -/
theorem screen_word {s : MachineState} {z : HTFields} {l k : ℕ} {p : Pos} {pair : Node × Node}
    (h : AtLevel s z l pair) (hl : l < 4) (hk : k < 2^24) (hc : Coordinates s p l)
    (hr : (s.getMem (nonceRad l)).toNat = R_nonce l) (hc₀ : (s.getMem 70288).toNat = k)
    (hf : Frame .verify s) (hb : Bounds s l) :
    SimRun verifyImage s (screen l <$> ask (HT.wordBlock p l k pair)) 76
      (fun u result c => Screened s u z l result ∧ c.calls = 1 ∧
        c.blocks = 1 ∧ c.cycles ≤ 208) := by
  have hh := (word_hash h hl hk hc hr hc₀).then_steps_var (M := 13)
    (Q := fun v x c => Screened s v z l (screen l x) ∧
      c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles ≤ 208) (by
      rintro u x fee ⟨hu,h₁,h₂,h₃⟩ _
      unfold screen
      split
      · rename_i he
        obtain ⟨v,n,hv,hn,cv,pv⟩ := test_range hu hl (bounds_after hb hu hl)
        simp only [inRange,decide_eq_true he,checkPC,if_true] at pv
        refine ⟨n,n,v,by omega,hv,⟨he,pv,u,hu,cv⟩,?_,?_,?_⟩ <;>
          simp [ExecCost.add,h₁,h₂,h₃]
        omega
      · rename_i he
        obtain ⟨v,n,hv,hn,cv⟩ := reject_word hf hu hl hb he
        refine ⟨n,n,v,hn,hv,cv,?_,?_,?_⟩ <;> simp [ExecCost.add,h₁,h₂,h₃]
        omega)
  refine (hh.map (screen l)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

end Levels
end ShrincsGolfCandidate.Match.Tapered.Native
