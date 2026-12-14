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
