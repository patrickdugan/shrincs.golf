import ShrincsGolfCandidate.Match.Tapered.MachineWire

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
def testTopCode : List (BitVec 32) := [
  0x04050863#32]

shrincs_block testTopRun := symRun {noAlias := true} testTopCode 0x1000#64 1

theorem testTop_at : CodeAt keygenImage 0x10b4#64 testTopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 19 ordinary cycles. -/
def goodPairCode : List (BitVec 32) := [
  0x00010537#32, 0x00053503#32, 0x02055593#32, 0x02051513#32, 0x01d55613#32,
  0x01b55513#32, 0x40c50533#32, 0x0014c6b7#32, 0x4a868693#32, 0x00a68533#32,
  0x00053603#32, 0x00853503#32, 0x00359713#32, 0x00559593#32, 0x40e585b3#32,
  0x00b685b3#32, 0x0005b683#32, 0x0085b583#32, 0x0100006f#32]

shrincs_block goodPairRun := symRun {noAlias := true} goodPairCode 0x1000#64 19

theorem goodPair_at : CodeAt keygenImage 0x10b8#64 goodPairCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def nonePairCode : List (BitVec 32) := [
  0x00000613#32, 0x00000693#32, 0x00000593#32]

shrincs_block nonePairRun := symRun {noAlias := true} nonePairCode 0x1000#64 3

theorem nonePair_at : CodeAt keygenImage 0x1104#64 nonePairCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 26 instructions, 26 ordinary cycles. -/
def rootBlockCode : List (BitVec 32) := [
  0x00100713#32, 0x03c71713#32, 0x30770713#32, 0xfae43823#32, 0x02861713#32,
  0xfae43c23#32, 0x01865613#32, 0x02851713#32, 0x00c76633#32, 0xfcc43023#32,
  0x01855513#32, 0x02969613#32, 0x00a66533#32, 0xfca43423#32, 0x0176d693#32,
  0x02959513#32, 0x00d56533#32, 0xfca43823#32, 0x0175d593#32, 0xfcb43c23#32,
  0xfe043023#32, 0xfe043423#32, 0xfb040513#32, 0x04000593#32, 0xf9040613#32,
  0x00000293#32]

shrincs_block rootBlockRun := symRun {noAlias := true} rootBlockCode 0x1000#64 26

theorem rootBlock_at : CodeAt keygenImage 0x1110#64 rootBlockCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def putKeyCode : List (BitVec 32) := [
  0xf9043503#32, 0x02a03023#32, 0xf9843503#32, 0x02a03423#32]

shrincs_block putKeyRun := symRun {noAlias := true} putKeyCode 0x1000#64 4

theorem putKey_at : CodeAt keygenImage 0x117c#64 putKeyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def leftRegs (s : MachineState) : FtsVerify.Triple := ⟨s.getReg .x12,s.getReg .x10,0⟩
def rightRegs (s : MachineState) : FtsVerify.Triple := ⟨s.getReg .x13,s.getReg .x11,0⟩

structure RootPair (s : MachineState) (p : Node × Node) : Prop where
  pc : s.pc = 0x1110
  frame : Frame .keygen s
  fp : s.getReg .x8 = 16776848
  left : (leftRegs s).Holds p.1
  right : (rightRegs s).Holds p.2

def rootSent (s : MachineState) := rootBlockRun.res.st.toState s 0x1178
def rootWords (s : MachineState) := Levels.words 0x1000000000000307 0 (leftRegs s) (rightRegs s)

theorem root_mem {s : MachineState} {p : Node × Node} (h : RootPair s p) (a : Word) :
    (rootSent s).getMem a = storeBlock s 16776768 (rootWords s) a := by
  simp only [rootSent,SymState.toState_getMem,rootBlockRun.res,memEval,Addr.eval,E.eval,
    BinOp.eval,h.fp,storeBlock,rootWords,Levels.words,leftRegs,rightRegs,mix40,mix41,
    show (0 : Word) = 0#64 from rfl,BitVec.or_zero,BitVec.zero_or,BitVec.zero_shiftLeft]
  rfl

theorem root_steps {s : MachineState} {p : Node × Node} (h : RootPair s p) :
    Steps keygenImage s 26 26 (rootSent s) ∧ hashArgumentsValid (rootSent s) = true ∧
    hashInput (rootSent s) = asQuery (HT.parent 3 0 0 8 0 p) ∧
    (rootSent s).getReg .x12 = 16776736 ∧ (rootSent s).getReg .x5 = 0 := by
  have ho : rootBlockRun.res.obligs s := by
    simp only [Result.obligs,rootBlockRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_reloc rootBlockRun rfl rootBlock_at s h.pc ho
  have h₁ : (rootSent s).getReg .x10 = 16776768 := by
    simp only [rootSent,SymState.toState_getReg,rootBlockRun.res,RegFile.get,E.eval,BinOp.eval,h.fp]
    decide
  have h₂ : (rootSent s).getReg .x11 = 64 := rfl
  have h₃ : (rootSent s).getReg .x12 = 16776736 := by
    simp only [rootSent,SymState.toState_getReg,rootBlockRun.res,RegFile.get,E.eval,BinOp.eval,h.fp]
    decide
  refine ⟨hh,hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) (by decide) (by decide)
    (by decide) (by decide),?_,h₃,rfl⟩
  rw [read_block (root_mem h) (by decide) (by decide) h₁ h₂]
  exact congrArg asQuery (public_block h.left h.right)

structure RootAnswer (u : MachineState) (ans : Answer) : Prop where
  pc : u.pc = 0x117c
  frame : Frame .keygen u
  fp : u.getReg .x8 = 16776848
  low : u.getMem 16776736 = ans.extractLsb' 0 64
  high : u.getMem 16776744 = ans.extractLsb' 64 64

theorem root_hash {s : MachineState} {p : Node × Node} (h : RootPair s p) :
    SimRun keygenImage s (ask (HT.parent 3 0 0 8 0 p)) 27
      (fun u ans c => RootAnswer u ans ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 156) := by
  obtain ⟨st,hv,hq,h₃,h₅⟩ := root_steps h
  have hf : fetch keygenImage (rootSent s) = some (.base .ECALL) := by
    unfold fetch;rw [show (rootSent s).pc = 0x1178 from rfl];rfl
  refine (SimRun.steps_then st (SimRun.of_hash hf h₅ hv hq)).conseq le_rfl ?_
  rintro u ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (rootSent s) ans
  rw [h₃] at hw
  have keep : (writeHash (rootSent s) ans).getMem 16776840 = s.getMem 16776840 := by
    rw [writeHash_getMem_ne,root_mem h,storeBlock]
    · simp (config := { decide := true }) only [↓reduceIte]
    all_goals rw [h₃];decide
  refine ⟨⟨(writeHash_pc _ _).trans (by rfl),⟨?_,keep.trans h.frame.2⟩,
    (writeHash_getReg _ _ _).trans h.fp,hw.1,hw.2.1⟩,rfl,rfl,rfl⟩
  rw [writeHash_getReg];exact h.frame.1

theorem read_pk (t : MachineState) (pk : PublicKey) (h0 : t.getMem 32#64 = pk.extractLsb' 0 64) (h1 : t.getMem 40#64 = pk.extractLsb' 64 64) :
    readBuffer t 32 16 = pk := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 32 16 i hi]
  have hb := getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
  rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8) = 32 + i / 8 by simp; omega] at hb
  rw [hb, extractByte_getLsbD, show i % 64 / 8 * 8 + i % 8 = i % 64 by omega]
  have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = pk.extractLsb' (64 * (i / 64)) 64 := by
    rcases (show i / 64 = 0 ∨ i / 64 = 1 by omega) with h | h <;> rw [h]
    exacts [h0, h1]
  rw [hw, BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, decide_true, Bool.true_and,
    show 64 * (i / 64) + i % 64 = i by omega]


def KeyDone (s : MachineState) (pk : PublicKey) : Prop :=
  s.pc = finalPC .keygen ∧ Frame .keygen s ∧ returned .keygen s = some pk

def wroteKey (s : MachineState) := putKeyRun.res.st.toState s 0x118c

theorem key_mem {s : MachineState} {a : Answer} (h : RootAnswer s a) (v : Word) :
    (wroteKey s).getMem v = if v = 40#64 then a.extractLsb' 64 64 else
      if v = 32#64 then a.extractLsb' 0 64 else s.getMem v := by
  simp only [wroteKey,SymState.toState_getMem,putKeyRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,
    show (16776848 : Word)+18446744073709551504#64 = 16776736 by decide,
    show (16776848 : Word)+18446744073709551512#64 = 16776744 by decide,h.low,h.high]

theorem write_key {s : MachineState} {a : Answer} (h : RootAnswer s a) :
    Steps keygenImage s 4 4 (wroteKey s) ∧ KeyDone (wroteKey s) (a.extractLsb' 0 128) := by
  have ho : putKeyRun.res.obligs s := by
    simp only [Result.obligs,putKeyRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    decide
  refine ⟨symRun_reloc putKeyRun rfl putKey_at s h.pc ho,rfl,⟨h.frame.1,?_⟩,?_⟩
  · rw [key_mem h,if_neg (by decide),if_neg (by decide)]
    exact h.frame.2
  · rw [keygen_return]
    apply congrArg some
    apply read_pk
    · rw [key_mem h,if_neg (by decide),if_pos rfl,BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    · rw [key_mem h,if_pos rfl,BitVec.extractLsb'_extractLsb'_of_le (by decide)]

theorem run_root {s : MachineState} {p : Node × Node} (h : RootPair s p) :
    SimRun keygenImage s (HT.rootM ask p) 31
      (fun u pk c => KeyDone u pk ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 160) := by
  have hh := (root_hash h).then_steps_var (M:=4)
    (Q := fun v x c => KeyDone v (x.extractLsb' 0 128) ∧
      c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 160) (by
      rintro u x fee ⟨hu,hc,hb,hy⟩ _
      obtain ⟨hv,cv⟩ := write_key hu
      refine ⟨4,4,_,le_rfl,hv,cv,?_,?_,?_⟩ <;> simp [ExecCost.add,hc,hb,hy])
  have hr := hh.map (fun x => x.extractLsb' 0 128)
  rw [map_eq_bind_pure_comp] at hr
  rw [HT.rootM]
  refine hr.conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

def valBase : Word := 1361064
def valPtr (i : ℕ) := cell valBase (3*i)
def lowPtr (w : Word) := (((w <<< 32) >>> 27) - ((w <<< 32) >>> 29)) + valBase
def highPtr (w : Word) := (((w >>> 32) <<< 5) - ((w >>> 32) <<< 3)) + valBase
def firstId (w : Word) := w.toNat % 2^32
def secondId (w : Word) := w.toNat / 2^32

theorem low_ptr (w : Word) : lowPtr w = valPtr (firstId w) := by
  unfold lowPtr valPtr cell
  rw [add_comm]
  congr 1
  have hb := w.isLt
  rw [BitVec.toNat_eq]
  simp only [BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,firstId]
  have he : w.toNat * 2^32 % 2^64 = w.toNat % 2^32 * 2^32 := by
    rw [show (2:ℕ)^64=2^32*2^32 by decide,Nat.mul_mod_mul_right]
  rw [he]
  generalize hw : w.toNat % 2^32 = a
  have ha : a < 2^32 := hw ▸ Nat.mod_lt _ (by decide)
  clear hw
  omega

theorem high_ptr (w : Word) : highPtr w = valPtr (secondId w) := by
  unfold highPtr valPtr cell
  rw [add_comm]
  congr 1
  have hb := w.isLt
  rw [BitVec.toNat_eq]
  simp only [BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,secondId]
  omega

theorem val_room : room valBase 480000 := by unfold room;decide
theorem valid_pair {i : ℕ} (hi : i < 160000) :
    accessValid (valPtr i) 8 = true ∧ accessValid (valPtr i + 8#64) 8 = true := by
  unfold valPtr
  rw [cell_next]
  exact ⟨cell_valid val_room (by omega),cell_valid val_room (by omega)⟩

def stored (s : MachineState) (i : ℕ) : FtsVerify.Triple :=
  ⟨s.getMem (valPtr i),s.getMem (valPtr i + 8#64),0⟩

structure Found (s : MachineState) (p : Node × Node) : Prop where
  first : firstId (s.getMem 65536) < 160000
  second : secondId (s.getMem 65536) < 160000
  left : (stored s (firstId (s.getMem 65536))).Holds p.1
  right : (stored s (secondId (s.getMem 65536))).Holds p.2

def selected (s : MachineState) := goodPairRun.res.st.toState s 0x1110
theorem good_steps {s : MachineState} {p : Node × Node} (h : Found s p)
    (hp : s.pc = 0x10b8) (hf : Frame .keygen s) (hb : s.getReg .x8 = 16776848) :
    Steps keygenImage s 19 19 (selected s) ∧ RootPair (selected s) p := by
  obtain ⟨h1,h2⟩ := valid_pair h.first
  obtain ⟨h3,h4⟩ := valid_pair h.second
  have el := low_ptr (s.getMem 65536)
  have er := high_ptr (s.getMem 65536)
  rw [← el] at h1 h2
  rw [← er] at h3 h4
  unfold lowPtr at h1 h2
  unfold highPtr at h3 h4
  rw [add_assoc] at h2 h4
  have ho : goodPairRun.res.obligs s := by
    simp only [Result.obligs,goodPairRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    exact ⟨h4,h3,h2,h1⟩
  have hv := symRun_reloc goodPairRun rfl goodPair_at s hp ho
  refine ⟨hv,rfl,hf,hb,?_,?_⟩
  · have hL := h.left
    rw [stored,← el,lowPtr,add_assoc] at hL
    exact hL
  · have hR := h.right
    rw [stored,← er,highPtr,add_assoc] at hR
    exact hR


def resultPair (t : Option Top) := (t.map fun v => nodes v.pair).getD ((0,0) : Node × Node)

structure TopExit (s : MachineState) (t : Option Top) : Prop where
  pc : s.pc = 0x10b4
  frame : Frame .keygen s
  fp : s.getReg .x8 = 16776848
  result : match t with
    | none => s.getReg .x10 = 0
    | some v => s.getReg .x10 ≠ 0 ∧ Found s (nodes v.pair)

theorem choose_pair {s : MachineState} {t : Option Top} (h : TopExit s t) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 20 ∧ RootPair u (resultPair t) := by
  have ht := symRun_reloc testTopRun rfl testTop_at s h.pc (by trivial)
  have hr := h.result
  cases t with
  | none =>
    have he : s.getReg .x10 = 0#64 := hr
    have pc : E.eval s testTopRun.res.pc + (0x10b4#64 - 0x1000#64) = 0x1104 := by
      simp only [testTopRun.res,E.eval,CmpOp.eval,he]
      decide
    rw [pc] at ht
    have hu := symRun_reloc nonePairRun rfl nonePair_at
      (testTopRun.res.st.toState s 0x1104) rfl (by trivial)
    refine ⟨_,_,ht.trans hu,by decide,rfl,h.frame,h.fp,⟨?_,show (0:Word).toNat < 2 by decide⟩,⟨?_,show (0:Word).toNat < 2 by decide⟩⟩
    · change registers 0 (s.getReg .x10) 0 = 0
      rw [he];decide
    · change registers 0 0 0 = 0
      decide
  | some v =>
    obtain ⟨he,hv⟩ := (show s.getReg .x10 ≠ 0#64 ∧ Found s (nodes v.pair) from hr)
    have pc : E.eval s testTopRun.res.pc + (0x10b4#64 - 0x1000#64) = 0x10b8 := by
      simp only [testTopRun.res,E.eval,CmpOp.eval,beq_iff_eq,if_neg he]
      rfl
    rw [pc] at ht
    have hf : Found (testTopRun.res.st.toState s 0x10b8) (nodes v.pair) :=
      ⟨hv.first,hv.second,hv.left,hv.right⟩
    obtain ⟨hu,cu⟩ := good_steps hf rfl h.frame h.fp
    exact ⟨_,_,ht.trans hu,by decide,cu⟩

theorem finish_root {s : MachineState} {t : Option Top} (h : TopExit s t) :
    SimRun keygenImage s (HT.rootM ask (resultPair t)) 51
      (fun u pk c => KeyDone u pk ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles ≤ 180) := by
  obtain ⟨u,k,hu,hk,cu⟩ := choose_pair h
  refine (SimRun.steps_then hu (run_root cu)).conseq (by omega) ?_
  rintro _ _ _ ⟨fee,⟨hv,h1,h2,h3⟩,_,rfl⟩ _
  simp only [ExecCost.add,Nat.zero_add]
  exact ⟨hv,h1,h2,by omega⟩


/-- The top-tree call is the only execution premise for key generation.
The extra 180 cycles include selection, the root hash and both stores. -/
theorem keygen_of_top (sk : SecretKey) {m : ℕ} (hm : m + 70 ≤ CYCLE_LIMIT)
    (ht : SimRun keygenImage (innerStart .keygen sk) (makeTopM (S2795.skSeedOf sk)) m
      (fun u t c => TopExit u t ∧ c.cycles + 200 < CYCLE_LIMIT)) :
    Body .keygen sk := by
  have hh := ht.bind (ideal₂ := fun t => HT.rootM ask (resultPair t)) (m₂:=51)
    (P₂ := fun _ _ _ u pk c => KeyDone u pk ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles ≤ 180)
    (fun _ _ _ h _ => finish_root h.1)
  apply body_of_lockstep
  apply inner_to_body .keygen sk _ (m + 51)
  · change 6 + (m + 51 + 4) ≤ CYCLE_LIMIT - 9
    omega
  rw [idealProgram,keygenIdeal]
  refine (hh.map some).conseq le_rfl ?_
  rintro u _ _ ⟨pk,⟨v,t,c,d,⟨_,hc⟩,_,⟨⟨hp,hf,hr⟩,_,_,hd⟩,_,rfl⟩,rfl⟩ _
  refine ⟨hp,hf,hr,?_⟩
  simp only [ExecCost.add,setupCost,restoreCost,exitSteps,reduceCtorEq,↓reduceIte]
  omega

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

/-- 12 instructions, 12 ordinary cycles. -/
def topPushCode : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32, 0x01000513#32,
  0x00853583#32, 0x00053503#32, 0x00010637#32, 0x00b63c23#32, 0x00a63823#32,
  0x00000097#32, 0x01c080e7#32]

shrincs_block topPushRun := symRun {noAlias := true} topPushCode 0x119c#64 12

theorem topPush_at : CodeAt keygenImage 0x119c#64 topPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def topLeaveCode : List (BitVec 32) := [
  0x00813083#32, 0x00013403#32, 0x01010113#32, 0x00000317#32, 0x0e830067#32]

shrincs_block topLeaveRun := symRun {noAlias := true} topLeaveCode 0x11cc#64 5

theorem topLeave_at : CodeAt keygenImage 0x11cc#64 topLeaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open S2795 (skSeedOf)
structure KeyStart (s : MachineState) (seed : Seed) : Prop where
  pc : s.pc = 0x119c
  ret : s.getReg .x1 = 0x10b4
  fp : s.getReg .x8 = 16776848
  frame : Frame .keygen s
  low : s.getMem 16 = seed.extractLsb' 0 64
  high : s.getMem 24 = seed.extractLsb' 64 64

structure LeafStart (s : MachineState) (seed : Seed) : Prop where
  pc : s.pc = 0x11e0
  ret : s.getReg .x1 = 0x11cc
  sp : s.getReg .x2 = 16776720
  fp : s.getReg .x8 = 16776736
  low : s.getMem 65552 = seed.extractLsb' 0 64
  high : s.getMem 65560 = seed.extractLsb' 64 64
  link : s.getMem 16776728 = 0x10b4
  saved : s.getMem 16776720 = 16776848
  outer : s.getMem 16776840 = 0x1018

def topPushed (s : MachineState) := topPushRun.res.toState s
def topMem (s : MachineState) (seed : Seed) (a : Word) :=
  if a = 65552 then seed.extractLsb' 0 64 else
  if a = 65560 then seed.extractLsb' 64 64 else
  if a = 16776720 then (16776848:Word) else
  if a = 16776728 then 0x10b4 else s.getMem a

theorem top_mem {s : MachineState} {seed : Seed} (h : KeyStart s seed) (a : Word) :
    (topPushed s).getMem a = topMem s seed a := by
  have hs : s.getReg .x2 = 16776736 := h.frame.1
  simp only [topPushed,Result.toState,SymState.toState_getMem,topPushRun.res,memEval,
    Addr.eval,E.eval,hs,h.ret,h.fp,show 16#64 = (16:Word) by rfl,
    show 24#64 = (24:Word) by rfl,h.low,h.high]
  rfl

theorem top_push {s : MachineState} {seed : Seed} (h : KeyStart s seed) :
    Steps keygenImage s 12 12 (topPushed s) ∧ LeafStart (topPushed s) seed := by
  have hs : s.getReg .x2 = 16776736 := h.frame.1
  have ho : topPushRun.res.obligs s := by
    simp only [Result.obligs,topPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  refine ⟨symRun_sound topPushRun topPush_at s h.pc ho,rfl,rfl,?_,hs,?_,?_,?_,?_,?_⟩
  · simp only [topPushed,Result.toState,SymState.toState_getReg,topPushRun.res,RegFile.get,
      E.eval,BinOp.eval,hs]
    decide
  all_goals rw [top_mem h,topMem]
  all_goals simp (config := { decide := true }) only [↓reduceIte]
  exact h.frame.2

def withSecret (sk : SecretKey) :=
  (initialMachine.writeBytesAsWords (BitVec.ofNat 64 16776864) keygenData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)

theorem key_init (sk : SecretKey) : initialState candidate .keygen sk =
    (withSecret sk).setReg .x2 16776864 := by
  have he (d v : List Byte) : VerifyInput.loadAt 16776864 d [(0,v)] =
      ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 16776864) d).writeBytesAsWords
        (BitVec.ofNat 64 0) v).setReg .x2 16776864 := rfl
  exact (VerifyInput.load_base candidate .keygen sk 16776864 keygen_base).trans
    (he keygenData (bytes sk))

theorem key_untouched (s : MachineState) (hs : s.getReg .x2 = stack .keygen)
    (a : Word) (ha : a.toNat < 32 ∨ 16776864 ≤ a.toNat) :
    (setup .keygen (enter .keygen s)).getMem a = s.getMem a := by
  simp only [setup,setupOps,station,enter,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getMem,MachineState.setPC,MachineState.setReg,MachineState.setMem,MachineState.getReg,
    beq_iff_eq,reduceCtorEq,↓reduceIte]
  change s.regs .x2 = _ at hs
  rw [hs]
  repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by decide))]

theorem key_word (sk : SecretKey) (a : Word) (ha : a.toNat < 32 ∨ 16776864 ≤ a.toNat) :
    (innerStart .keygen sk).getMem a = (withSecret sk).getMem a := by
  have he {s t : MachineState} (h : s = t.setReg .x2 16776864) :
      s.getMem a = t.getMem a := by subst s;rfl
  exact (key_untouched _ (initial_regs .keygen sk).2 a ha).trans (he (key_init sk))

theorem key_start (sk : SecretKey) : KeyStart (innerStart .keygen sk) (skSeedOf sk) := by
  obtain ⟨_,hp,hr,hf,fr⟩ := setup_steps .keygen sk
  refine ⟨hp,hr,hf,fr,?_,?_⟩
  · rw [key_word sk 16 (by decide),skSeedOf]
    refine (VerifyInput.read_input (initialMachine.writeBytesAsWords (BitVec.ofNat 64 16776864) keygenData) 0 sk (by decide) (by decide) 2 (by decide)).trans ?_
    apply BitVec.eq_of_getLsbD_eq;intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,show 0+i < 128 by omega,decide_true,Bool.true_and,← Nat.add_assoc]
  · rw [key_word sk 24 (by decide),skSeedOf]
    refine (VerifyInput.read_input (initialMachine.writeBytesAsWords (BitVec.ofNat 64 16776864) keygenData) 0 sk (by decide) (by decide) 3 (by decide)).trans ?_
    apply BitVec.eq_of_getLsbD_eq;intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
    simp only [show 64+i < 128 by omega,decide_true,Bool.true_and,← Nat.add_assoc]


def tableImage := initialMachine.writeBytesAsWords (BitVec.ofNat 64 16776864) keygenData
def TablesOK (s : MachineState) :=
  ∀ a : Word, 16776864 ≤ a.toNat → s.getMem a = tableImage.getMem a

theorem key_tables (sk : SecretKey) : TablesOK (topPushed (innerStart .keygen sk)) := by
  intro a ha
  rw [top_mem (key_start sk),topMem]
  repeat' rw [if_neg (by intro e;subst a;exact absurd ha (by decide))]
  rw [key_word _ _ (Or.inr ha)]
  exact VerifyInput.bytes_except tableImage 0 sk a (by decide) (Or.inr (by omega))

def leafPtr (i : ℕ) := cell 65568 (2*i)
def leafWords (s : MachineState) (i : ℕ) : FtsVerify.Triple :=
  ⟨s.getMem (leafPtr i),s.getMem (leafPtr i+8#64),0⟩

structure LeavesAt (s : MachineState) (xs : List Leaf) : Prop where
  len : xs.length = 412
  data : ∀ i, i < 412 → (leafWords s i).Holds ((xs.map Leaf.node).getD i 0)

structure LeafEnd (s : MachineState) (xs : List Leaf) : Prop where
  pc : s.pc = 0x11cc
  sp : s.getReg .x2 = 16776720
  link : s.getMem 16776728 = 0x10b4
  saved : s.getMem 16776720 = 16776848
  outer : s.getMem 16776840 = 0x1018
  tables : TablesOK s
  leaves : LeavesAt s xs

structure SearchStart (s : MachineState) (xs : List Leaf) : Prop where
  pc : s.pc = 0x12c0
  ret : s.getReg .x1 = 0x10b4
  fp : s.getReg .x8 = 16776848
  frame : Frame .keygen s
  tables : TablesOK s
  leaves : LeavesAt s xs

def released (s : MachineState) := topLeaveRun.res.toState s
theorem release {s : MachineState} {xs : List Leaf} (h : LeafEnd s xs) :
    Steps keygenImage s 5 5 (released s) ∧ SearchStart (released s) xs := by
  have ho : topLeaveRun.res.obligs s := by
    simp only [Result.obligs,topLeaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  refine ⟨symRun_sound topLeaveRun topLeave_at s h.pc ho,rfl,?_,?_,⟨?_,h.outer⟩,h.tables,
    ⟨h.leaves.len,h.leaves.data⟩⟩
  all_goals simp only [released,Result.toState,SymState.toState_getReg,topLeaveRun.res,
    RegFile.get,E.eval,BinOp.eval,h.sp]
  · exact h.link
  · exact h.saved
  · decide


def origin : Pos := ⟨0,by decide⟩
def findTop (xs : List Leaf) :=
  S2769.searchM (context origin 3 (xs.map Leaf.node)) (treeShape 3) (ht 3)
def asTop (xs : List Leaf) (p : Option (S2769.VT × S2769.VT)) : Option Top :=
  p.map fun pair => ⟨xs,pair⟩

def LeafSpec (budget : ℕ) :=
  ∀ (s : MachineState) (seed : Seed), LeafStart s seed → TablesOK s →
    SimRun keygenImage s (leavesM seed origin 3 []) budget
      (fun u xs c => LeafEnd u xs ∧ c.cycles ≤ budget)

def SearchSpec (budget : ℕ) :=
  ∀ (s : MachineState) (xs : List Leaf), SearchStart s xs →
    SimRun keygenImage s (findTop xs) budget
      (fun u p c => TopExit u (asTop xs p) ∧ c.cycles ≤ budget)

theorem key_leaves {b : ℕ} (hl : LeafSpec b) (sk : SecretKey) :
    SimRun keygenImage (innerStart .keygen sk) (leavesM (skSeedOf sk) origin 3 [])
      (12+b+5) (fun u xs c => SearchStart u xs ∧ c.cycles ≤ 12+b+5) := by
  obtain ⟨hs,cs⟩ := top_push (key_start sk)
  have hr := SimRun.steps_then hs (hl _ _ cs (key_tables sk))
  refine hr.then_steps_var ?_
  rintro u xs c ⟨d,⟨hu,hc⟩,_,rfl⟩ _
  obtain ⟨hv,cv⟩ := release hu
  refine ⟨5,5,_,le_rfl,hv,cv,?_⟩
  simp only [ExecCost.add]
  omega

theorem make_top {b d : ℕ} (hl : LeafSpec b) (hs : SearchSpec d) (sk : SecretKey) :
    SimRun keygenImage (innerStart .keygen sk) (makeTopM (skSeedOf sk))
      (12+b+5+d) (fun u t c => TopExit u t ∧ c.cycles ≤ 12+b+5+d) := by
  have hh := (key_leaves hl sk).bind (ideal₂ := fun xs => asTop xs <$> findTop xs) (m₂:=d)
    (P₂:=fun _ _ _ u t c => TopExit u t ∧ c.cycles ≤ d) (by
      intro u xs c h _
      refine ((hs u xs h.1).map (asTop xs)).conseq le_rfl ?_
      rintro v t fee ⟨p,hp,rfl⟩ _
      exact hp)
  rw [makeTopM]
  simp only [map_eq_bind_pure_comp] at hh
  refine hh.conseq le_rfl ?_
  rintro _ _ _ ⟨_,_,c,e,⟨_,hc⟩,_,⟨ht,he⟩,_,rfl⟩ _
  exact ⟨ht,Nat.add_le_add hc he⟩

theorem keygen_body {b d : ℕ} (hl : LeafSpec b) (hs : SearchSpec d)
    (bound : b+d+217 < CYCLE_LIMIT) (sk : SecretKey) : Body .keygen sk := by
  apply keygen_of_top sk (m:=12+b+5+d) (by omega)
  refine (make_top hl hs sk).conseq le_rfl ?_
  rintro _ _ _ ⟨ht,hc⟩ _
  exact ⟨ht,by omega⟩

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
