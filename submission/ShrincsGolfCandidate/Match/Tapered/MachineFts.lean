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
