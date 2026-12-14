import ShrincsGolfCandidate.Match.Tapered.MachineUnpack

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

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

open S2795.Scheme (seqM)

/-- A step and cycle bound for a subroutine. Oracle charges are included. -/
def Within {α : Type} (img : Image) (s : MachineState) (p : OracleComp HashSpec α)
    (d : ℕ) (post : MachineState → α → Prop) :=
  SimRun img s p d (fun u v c => post u v ∧ c.cycles ≤ d)

namespace Within
variable {α β : Type} {img : Image} {s t : MachineState}
  {p : OracleComp HashSpec α} {d e k c : ℕ} {P : MachineState → α → Prop}

theorem weaken {Q : MachineState → α → Prop} (h : Within img s p d P)
    (he : d ≤ e) (hq : ∀ u x, P u x → Q u x) : Within img s p e Q :=
  SimRun.conseq h he fun u x _ hp _ => ⟨hq u x hp.1,hp.2.trans he⟩

theorem prefix_steps (hs : Steps img s k c t) (h : Within img t p d P)
    (hk : k ≤ e) (hc : c ≤ e) : Within img s p (e+d) P := by
  refine (SimRun.steps_then hs h).conseq (Nat.add_le_add_right hk _) ?_
  rintro _ _ _ ⟨_,⟨hp,hd⟩,_,rfl⟩ _
  exact ⟨hp,Nat.add_le_add hc hd⟩

theorem suffix_steps {Q : MachineState → α → Prop} (h : Within img s p d P)
    (hs : ∀ u x, P u x → ∃ v j y, Steps img u j y v ∧ j ≤ e ∧ y ≤ e ∧ Q v x) :
    Within img s p (d+e) Q := by
  refine SimRun.then_steps_var h ?_
  rintro u x c ⟨hp,hc⟩ _
  obtain ⟨v,j,y,hv,hj,hy,hq⟩ := hs u x hp
  exact ⟨_,_,_,hj,hv,hq,Nat.add_le_add hc hy⟩

theorem ret (x : α) (hp : P s x) : Within img s (pure x) 0 P := by
  refine (SimRun.of_steps_val x (Steps.refl (image:=img) s)).conseq le_rfl ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact ⟨hp,le_rfl⟩

theorem bind {f : α → OracleComp HashSpec β} {Q : MachineState → β → Prop}
    (h : Within img s p d P)
    (hf : ∀ u x, P u x → Within img u (f x) e Q) : Within img s (p >>= f) (d+e) Q := by
  have hb := SimRun.bind (ideal₂:=f) (m₂:=e)
    (P₂:=fun _ _ _ v y cost => Q v y ∧ cost.cycles ≤ e) h (fun u x _ hp _ => hf u x hp.1)
  refine hb.conseq le_rfl ?_
  rintro _ _ _ ⟨_,_,_,_,⟨_,hd⟩,_,⟨hq,he⟩,_,rfl⟩ _
  exact ⟨hq,Nat.add_le_add hd he⟩

theorem map {Q : MachineState → β → Prop} (h : Within img s p d P) (f : α → β)
    (hq : ∀ u x, P u x → Q u (f x)) : Within img s (f <$> p) d Q := by
  refine (SimRun.map f h).conseq le_rfl ?_
  rintro u _ _ ⟨x,⟨hp,hd⟩,rfl⟩ _
  exact ⟨hq u x hp,hd⟩

theorem series {n : ℕ} {f : ℕ → OracleComp HashSpec α}
    (I : ℕ → List α → MachineState → Prop)
    (h : ∀ i xs u, i < n → xs.length = i → I i xs u →
      Within img u (f i) d (fun v a => I (i+1) (xs ++ [a]) v))
    (h0 : I 0 [] s) :
    Within img s (seqM f n 0) (n*d) (fun u xs => xs.length = n ∧ I n xs u) := by
  have go (m i : ℕ) (xs : List α) (u : MachineState) (hi : i+m = n)
      (hl : xs.length = i) (hu : I i xs u) :
      Within img u (seqM f m i) (m*d)
        (fun v ys => (xs++ys).length = n ∧ I n (xs++ys) v) := by
    induction m generalizing i xs u with
    | zero =>
      rw [Nat.zero_mul,seqM]
      rw [Nat.add_zero] at hi
      subst i
      exact ret [] (by simpa using And.intro hl hu)
    | succ m ih =>
      rw [seqM,Nat.succ_mul,Nat.add_comm (m*d) d]
      refine (h i xs u (by omega) hl hu).bind ?_
      intro v a hv
      have hh := ih (i+1) (xs++[a]) v (by omega) (by simp [hl]) hv
      have ht := hh.map (List.cons a)
        (Q:=fun w ys => (xs++ys).length = n ∧ I n (xs++ys) w)
        (by intro w ys hw;simpa only [List.append_assoc,List.singleton_append] using hw)
      rwa [map_eq_bind_pure_comp] at ht
  simpa using go n 0 [] s (by omega) rfl h0

end Within

/-- 19 instructions, 19 ordinary cycles. -/
def leafGroupPushCode : List (BitVec 32) := [
  0xfb010113#32, 0x04113423#32, 0x04813023#32, 0x02913c23#32, 0x03213823#32,
  0x03313423#32, 0x03413023#32, 0x01513c23#32, 0x01613823#32, 0x01713423#32,
  0x01813023#32, 0x05010413#32, 0x00000513#32, 0x19c00913#32, 0x000109b7#32,
  0x02098993#32, 0x0aaaba37#32, 0x004a1a13#32, 0x19000a93#32]

shrincs_block leafGroupPushRun := symRun {noAlias := true} leafGroupPushCode 0x11e0#64 19

theorem leafGroupPush_at : CodeAt keygenImage 0x11e0#64 leafGroupPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def sizeBranchCode : List (BitVec 32) := [
  0x00c00593#32, 0x00050b13#32, 0x00090b93#32, 0x00b96463#32]

shrincs_block sizeBranchRun := symRun {noAlias := true} sizeBranchCode 0x122c#64 4

theorem sizeBranch_at : CodeAt keygenImage 0x122c#64 sizeBranchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def fullTwelveCode : List (BitVec 32) := [
  0x00c00b93#32]

shrincs_block fullTwelveRun := symRun {noAlias := true} fullTwelveCode 0x123c#64 1

theorem fullTwelve_at : CodeAt keygenImage 0x123c#64 fullTwelveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 9 ordinary cycles. -/
def coeffCallCode : List (BitVec 32) := [
  0x016b8bb3#32, 0x030b1513#32, 0x03453533#32, 0x01355513#32, 0x00000097#32,
  0x17c080e7#32]

shrincs_block coeffCallRun := symRun {noAlias := true} coeffCallCode 0x1240#64 6

theorem coeffCall_at : CodeAt keygenImage 0x1240#64 coeffCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def leafBeginCode : List (BitVec 32) := [
  0x00098c13#32, 0x000b0493#32]

shrincs_block leafBeginRun := symRun {noAlias := true} leafBeginCode 0x1258#64 2

theorem leafBegin_at : CodeAt keygenImage 0x1258#64 leafBeginCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def groupLeafCode : List (BitVec 32) := [
  0x00048513#32, 0x00000097#32, 0x438080e7#32]

shrincs_block groupLeafRun := symRun {noAlias := true} groupLeafCode 0x1260#64 3

theorem groupLeaf_at : CodeAt keygenImage 0x1260#64 groupLeafCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def leafSaveCode : List (BitVec 32) := [
  0x00bc3423#32, 0x00ac3023#32, 0x00148493#32, 0x010c0c13#32, 0xff7492e3#32]

shrincs_block leafSaveRun := symRun {noAlias := true} leafSaveCode 0x126c#64 5

theorem leafSave_at : CodeAt keygenImage 0x126c#64 leafSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def groupBumpCode : List (BitVec 32) := [
  0x00cb0513#32, 0xff490913#32, 0x0c098993#32, 0xfb5b60e3#32]

shrincs_block groupBumpRun := symRun {noAlias := true} groupBumpCode 0x1280#64 4

theorem groupBump_at : CodeAt keygenImage 0x1280#64 groupBumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def leafGroupPopCode : List (BitVec 32) := [
  0x04813083#32, 0x04013403#32, 0x03813483#32, 0x03013903#32, 0x02813983#32,
  0x02013a03#32, 0x01813a83#32, 0x01013b03#32, 0x00813b83#32, 0x00013c03#32,
  0x05010113#32, 0x00008067#32]

shrincs_block leafGroupPopRun := symRun {noAlias := true} leafGroupPopCode 0x1290#64 12

theorem leafGroupPop_at : CodeAt keygenImage 0x1290#64 leafGroupPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open S2769 (grpLeaves grpCoefs nGrps)
open S2795.Scheme (seqM)

def groupCount (g : ℕ) := min 412 (12*g)
def groupPC (g : ℕ) : Word := if g=35 then 0x1290 else 0x122c
def remaining (g : ℕ) : Word := BitVec.ofNat 64 (412 - 12*g)
theorem group_size (g : ℕ) : grpLeaves 3 g = min 12 (412-12*g) := rfl
theorem group_count (g : ℕ) (hg : g < 35) :
    groupCount g = 12*g ∧ groupCount (g+1) = 12*g + grpLeaves 3 g ∧
    0 < grpLeaves 3 g ∧ 12*g + grpLeaves 3 g ≤ 412 := by
  rw [group_size]
  unfold groupCount
  omega

theorem leaf_room : room 65568 824 := by unfold room;decide
theorem leaf_addr {i : ℕ} (hi : i ≤ 412) : (leafPtr i).toNat = 65568 + 16*i := by
  rw [leafPtr,cell_nat leaf_room (by omega)]
  change 65568 + 8*(2*i) = _
  omega
theorem leaf_mid {i : ℕ} (hi : i < 412) : (leafPtr i + 8#64).toNat = 65576 + 16*i := by
  rw [BitVec.toNat_add,leaf_addr hi.le,show (8#64).toNat = 8 by rfl]
  omega

structure Stable (s : MachineState) (seed : Seed) : Prop where
  low : s.getMem 65552 = seed.extractLsb' 0 64
  high : s.getMem 65560 = seed.extractLsb' 64 64
  ret : s.getMem 16776712 = 0x11cc
  link : s.getMem 16776728 = 0x10b4
  saved : s.getMem 16776720 = 16776848
  outer : s.getMem 16776840 = 0x1018
  tables : TablesOK s

def LeafList (s : MachineState) (xs : List Leaf) :=
  ∀ i, i < xs.length → (leafWords s i).Holds ((xs.map Leaf.node).getD i 0)

structure GroupRegs (s : MachineState) (g : ℕ) : Prop where
  left : s.getReg .x18 = remaining g
  base : s.getReg .x19 = leafPtr (12*g)
  inv : s.getReg .x20 = 0xaaab0000
  limit : s.getReg .x21 = 400

structure GroupState (seed : Seed) (g : ℕ) (gs : List (List Leaf)) (s : MachineState) : Prop where
  pc : s.pc = groupPC g
  sp : s.getReg .x2 = 16776640
  stable : Stable s seed
  len : gs.flatten.length = groupCount g
  data : LeafList s gs.flatten
  args : g < 35 → s.getReg .x10 = BitVec.ofNat 64 (12*g) ∧ GroupRegs s g

def leafPushed (s : MachineState) := leafGroupPushRun.res.toState s

theorem group_kept {s : MachineState} {seed : Seed} (h : LeafStart s seed)
    (a : Word) (ha : a.toNat < 16776640 ∨ 16776720 ≤ a.toNat) :
    (leafPushed s).getMem a = s.getMem a := by
  simp only [leafPushed,Result.toState,SymState.toState_getMem,leafGroupPushRun.res,memEval,
    Addr.eval,E.eval,h.sp]
  repeat' rw [if_neg (by intro e;subst a;exact absurd ha (by decide))]

theorem group_saved_at {s : MachineState} {seed : Seed} (h : LeafStart s seed)
    (a : Word) (ha : 16776712 ≤ a.toNat) :
    (leafPushed s).getMem a = if a = 16776712 then s.getReg .x1 else s.getMem a := by
  simp only [leafPushed,Result.toState,SymState.toState_getMem,leafGroupPushRun.res,memEval,
    Addr.eval,E.eval,h.sp]
  iterate 9 rw [if_neg (by intro e;subst a;exact absurd ha (by decide))]
  rw [show (16776720:Word) + 18446744073709551608#64 = 16776712 by decide]

theorem group_saved {s : MachineState} {seed : Seed} (h : LeafStart s seed) :
    (leafPushed s).getMem 16776712 = 0x11cc := by
  rw [group_saved_at h _ (by decide),if_pos rfl,h.ret]

theorem group_push {s : MachineState} {seed : Seed} (h : LeafStart s seed) (tb : TablesOK s) :
    Steps keygenImage s 19 19 (leafPushed s) ∧ GroupState seed 0 [] (leafPushed s) := by
  have ho : leafGroupPushRun.res.obligs s := by
    simp only [Result.obligs,leafGroupPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    repeat' apply And.intro
    all_goals decide
  have hm := group_kept h
  refine ⟨symRun_sound leafGroupPushRun leafGroupPush_at s h.pc ho,rfl,?_,
    ⟨(hm _ (by decide)).trans h.low,(hm _ (by decide)).trans h.high,group_saved h,
      (hm _ (by decide)).trans h.link,(hm _ (by decide)).trans h.saved,
      (hm _ (by decide)).trans h.outer,?_⟩,rfl,?_,?_⟩
  · simp only [leafPushed,Result.toState,SymState.toState_getReg,leafGroupPushRun.res,
      RegFile.get,E.eval,BinOp.eval,h.sp]
    decide
  · intro a ha
    rw [hm _ (Or.inr (by omega)),tb a ha]
  · intro i hi;exact False.elim (Nat.not_lt_zero i hi)
  · intro _
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩


theorem Stable.same {s u : MachineState} {seed : Seed} (h : Stable s seed)
    (hm : u.mem = s.mem) : Stable u seed := by
  cases s;cases u
  simp only at hm
  subst_vars
  exact ⟨h.low,h.high,h.ret,h.link,h.saved,h.outer,h.tables⟩

theorem LeafList.same {s u : MachineState} {xs : List Leaf} (h : LeafList s xs)
    (hm : u.mem = s.mem) : LeafList u xs := by
  intro i hi
  have he : leafWords u i = leafWords s i := by simp only [leafWords,MachineState.getMem,hm]
  rw [he]
  exact h i hi

structure Sizing (s : MachineState) (g : ℕ) : Prop extends GroupRegs s g where
  pc : s.pc = 0x1240
  start : s.getReg .x22 = BitVec.ofNat 64 (12*g)
  size : s.getReg .x23 = BitVec.ofNat 64 (grpLeaves 3 g)

theorem size_steps {s : MachineState} {g : ℕ} (hg : g < 35)
    (hp : s.pc = groupPC g) (h : GroupRegs s g) (hs : s.getReg .x10 = BitVec.ofNat 64 (12*g)) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 5 ∧ Sizing u g ∧ u.mem = s.mem ∧
      u.getReg .x2 = s.getReg .x2 := by
  have h0 : s.pc = 0x122c := hp.trans (if_neg hg.ne)
  have ht := symRun_sound sizeBranchRun sizeBranch_at s h0 (by trivial)
  have he : (sizeBranchRun.res.toState s).pc = if 412-12*g < 12 then 0x1240 else 0x123c := by
    simp only [Result.toState,SymState.toState_pc,sizeBranchRun.res,E.eval,CmpOp.eval,h.left,
      BitVec.ult_iff_toNat_lt,remaining,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 412-12*g < 2^64 by omega)]
    rfl
  by_cases hlt : 412-12*g < 12
  · rw [if_pos hlt] at he
    refine ⟨_,_,ht,by decide,⟨⟨h.left,h.base,h.inv,h.limit⟩,he,hs,?_⟩,rfl,rfl⟩
    rw [group_size,min_eq_right hlt.le]
    exact h.left
  · rw [if_neg hlt] at he
    have hu := symRun_sound fullTwelveRun fullTwelve_at _ he (by trivial)
    refine ⟨_,_,ht.trans hu,by decide,⟨⟨h.left,h.base,h.inv,h.limit⟩,rfl,hs,?_⟩,rfl,rfl⟩
    rw [group_size,min_eq_left (by omega)]
    rfl

theorem magic_group (g : ℕ) (hg : g < 35) :
    rv64_mulhu (BitVec.ofNat 64 (12*g) <<< 48) (0xaaab0000:Word) >>> 19 =
      BitVec.ofNat 64 g := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_toNat,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    show (0xaaab0000:Word).toNat = 2863333376 by decide]
  rw [Nat.mod_eq_of_lt (by omega : 12*g < 2^64),Nat.mod_eq_of_lt (by omega : g < 2^64),
    Nat.mod_eq_of_lt (by omega : 12*g*2^48 < 2^64),Nat.div_div_eq_div_mul]
  omega

structure GroupRun (s : MachineState) (g : ℕ) : Prop extends GroupRegs s g where
  start : s.getReg .x22 = BitVec.ofNat 64 (12*g)
  stop : s.getReg .x23 = BitVec.ofNat 64 (12*g+grpLeaves 3 g)

structure CoeffStart (s : MachineState) (seed : Seed) (g : ℕ) : Prop where
  pc : s.pc = 0x13cc
  ret : s.getReg .x1 = 0x1258
  sp : s.getReg .x2 = 16776640
  pair : s.getReg .x10 = BitVec.ofNat 64 g
  stable : Stable s seed

theorem coeff_steps {s : MachineState} {seed : Seed} {g : ℕ} (hg : g < 35)
    (h : Sizing s g) (hs : s.getReg .x2 = 16776640) (hm : Stable s seed) :
    ∃ u, Steps keygenImage s 6 9 u ∧ CoeffStart u seed g ∧ GroupRun u g ∧ u.mem = s.mem := by
  have ht := symRun_sound coeffCallRun coeffCall_at s h.pc (by trivial)
  refine ⟨_,ht,⟨rfl,rfl,hs,?_,hm.same rfl⟩,⟨⟨h.left,h.base,h.inv,h.limit⟩,h.start,?_⟩,rfl⟩
  · simp only [Result.toState,SymState.toState_getReg,coeffCallRun.res,RegFile.get,
      E.eval,BinOp.eval,h.start,h.inv]
    exact magic_group g hg
  · simp only [Result.toState,SymState.toState_getReg,coeffCallRun.res,RegFile.get,
      E.eval,BinOp.eval,h.start,h.size]
    rw [bv_ofNat_add,Nat.add_comm]

open S2769 (grpLeaves grpCoefs nGrps P_F)
open S2795.Scheme (seqM)

def coeffPtr (i : ℕ) := cell 81448 (3*i)
theorem coeff_addr {i : ℕ} (hi : i < 25) :
    (coeffPtr i).toNat = 81448 + 24*i := by
  rw [coeffPtr,cell_nat (show room 81448 75 by unfold room;decide) (by omega)]
  change 81448 + 8*(3*i) = _
  omega

structure CoeffAt (s : MachineState) (co : List ℕ) : Prop where
  length : 0 < co.length ∧ co.length ≤ 25
  count : (s.getMem 81440).toNat = co.length
  data : ∀ i, i < co.length → VerifyInput.ValueAt s (coeffPtr i) (co.getD i 0)
  bounded : ∀ i, i < co.length → co.getD i 0 < P_F

def keepLeafArea (s u : MachineState) :=
  ∀ a : Word, a.toNat < 65568 ∨ 72160 ≤ a.toNat → u.getMem a = s.getMem a

theorem keepLeafArea.stable {s u : MachineState} {seed : Seed}
    (h : keepLeafArea s u) (z : Stable s seed) : Stable u seed :=
  ⟨(h _ (by decide)).trans z.low,(h _ (by decide)).trans z.high,
    (h _ (by decide)).trans z.ret,(h _ (by decide)).trans z.link,
    (h _ (by decide)).trans z.saved,(h _ (by decide)).trans z.outer,
    fun a ha => (h _ (Or.inr (by omega))).trans (z.tables a ha)⟩

theorem keepLeafArea.coeff {s u : MachineState} {co : List ℕ}
    (h : keepLeafArea s u) (z : CoeffAt s co) : CoeffAt u co := by
  refine ⟨z.length,?_,?_,z.bounded⟩
  · rw [h _ (by decide),z.count]
  · intro i hi
    have h25 := hi.trans_le z.length.2
    have he := coeff_addr (hi.trans_le z.length.2)
    have hz := z.data i hi
    refine ⟨(h _ (Or.inr (by omega))).trans hz.low,(h _ (Or.inr ?_)).trans hz.mid,?_⟩
    · rw [BitVec.toNat_add,show (8#64).toNat = 8 by rfl,Nat.mod_eq_of_lt (by omega)];omega
    · rw [h _ (Or.inr (by
        rw [BitVec.toNat_add,show (16#64).toNat = 16 by rfl,Nat.mod_eq_of_lt (by omega)];omega)),hz.high]

def writeLeaf (s : MachineState) (i : ℕ) (a : Word) :=
  if a = leafPtr i then s.getReg .x10 else
  if a = leafPtr i+8#64 then s.getReg .x11 else s.getMem a

def nodeRegs (s : MachineState) : FtsVerify.Triple := ⟨s.getReg .x10,s.getReg .x11,0⟩

theorem write_leaf_frame {s u : MachineState} {i : ℕ} (hi : i < 412)
    (h : ∀ a, u.getMem a = writeLeaf s i a) : keepLeafArea s u := by
  intro a ha
  have e1 : a ≠ leafPtr i := by intro e;rw [e,leaf_addr hi.le] at ha;omega
  have e2 : a ≠ leafPtr i + 8#64 := by intro e;rw [e,leaf_mid hi] at ha;omega
  rw [h,writeLeaf,if_neg e1,if_neg e2]

theorem write_leaf {s u : MachineState} {i : ℕ} {xs : List Leaf} {leaf : Leaf}
    (hi : i < 412) (len : xs.length = i) (prev : LeafList s xs)
    (z : (nodeRegs s).Holds leaf.node) (h : ∀ a, u.getMem a = writeLeaf s i a) :
    LeafList u (xs++[leaf]) := by
  intro j hj
  have he := leaf_addr hi.le
  have hm := leaf_mid hi
  rw [List.length_append,List.length_singleton,len] at hj
  rw [List.map_append,List.map_singleton]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · have ha := leaf_addr (lt.trans hi).le
    have hb := leaf_mid (lt.trans hi)
    have eq : leafWords u j = leafWords s j := by
      rw [leafWords,leafWords,h,h,writeLeaf,writeLeaf]
      repeat' rw [if_neg (by intro e;have := congrArg BitVec.toNat e;omega)]
    rw [eq,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [List.length_map,len];omega)]
    exact prev j (by omega)
  · have eq : leafWords u j = nodeRegs s := by
      rw [leafWords,h,h,writeLeaf,writeLeaf,if_pos rfl,if_neg (by
        intro e;have := congrArg BitVec.toNat e;omega),if_pos rfl]
      rfl
    rw [eq,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [List.length_map,len]),List.length_map,len,Nat.sub_self]
    exact z


def rowPC (g j : ℕ) : Word := if j = grpLeaves 3 g then 0x1280 else 0x1260
structure Row (s : MachineState) (seed : Seed) (g j : ℕ) (co : List ℕ) : Prop where
  sp : s.getReg .x2 = 16776640
  group : GroupRun s g
  stable : Stable s seed
  coeff : CoeffAt s co
  index : s.getReg .x9 = BitVec.ofNat 64 (12*g+j)
  dest : s.getReg .x24 = leafPtr (12*g+j)

structure RowState (s : MachineState) (seed : Seed) (g j : ℕ) (co : List ℕ) (xs : List Leaf) :
    Prop extends Row s seed g j co where
  pc : s.pc = rowPC g j
  length : xs.length = 12*g+j
  leaves : LeafList s xs

structure RowDone (s : MachineState) (seed : Seed) (g j : ℕ) (co : List ℕ) (xs : List Leaf)
    (x : Leaf) : Prop extends Row s seed g j co where
  pc : s.pc = 0x126c
  leaves : LeafList s xs
  out : (nodeRegs s).Holds x.node

theorem leaf_advance (i : ℕ) : leafPtr i + 16#64 = leafPtr (i+1) := by
  rw [leafPtr,leafPtr,cell,cell,add_assoc,show 16#64 = BitVec.ofNat 64 16 from rfl,bv_ofNat_add]
  congr 2

theorem saved_pc {s : MachineState} {seed : Seed} {g j : ℕ} {co : List ℕ} {xs : List Leaf} {x : Leaf}
    (hg : g < 35) (hj : j < grpLeaves 3 g) (h : RowDone s seed g j co xs x) :
    (leafSaveRun.res.toState s).pc = rowPC g (j+1) := by
  have hb := (group_count g hg).2.2.2
  have hn : s.getReg .x9 + 1#64 = s.getReg .x23 ↔ j+1 = grpLeaves 3 g := by
    rw [h.index,h.group.stop,show 1#64 = BitVec.ofNat 64 1 by rfl,bv_ofNat_add,
      BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Result.toState,SymState.toState_pc,leafSaveRun.res,E.eval,BinOp.eval,CmpOp.eval,
    bne_iff_ne,ne_eq,hn,rowPC]
  by_cases e : j+1 = grpLeaves 3 g
  · rw [if_neg (not_not.mpr e),if_pos e];rfl
  · rw [if_pos e,if_neg e];rfl

theorem save_row {s : MachineState} {seed : Seed} {g j : ℕ} {co : List ℕ} {xs : List Leaf} {x : Leaf}
    (hg : g < 35) (hj : j < grpLeaves 3 g) (hl : xs.length = 12*g+j)
    (h : RowDone s seed g j co xs x) :
    ∃ u, Steps keygenImage s 5 5 u ∧ RowState u seed g (j+1) co (xs++[x]) := by
  have hb := (group_count g hg).2.2.2
  have hi : 12*g+j < 412 := by omega
  have h₀ : accessValid (leafPtr (12*g+j)) 8 = true := cell_valid leaf_room (by omega)
  have h₁ : accessValid (leafPtr (12*g+j)+8#64) 8 = true := by
    rw [leafPtr,cell_next]
    exact cell_valid leaf_room (by omega)
  have ho : leafSaveRun.res.obligs s := by
    simp only [Result.obligs,leafSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.dest,
      show 0#64 = (0 : Word) from rfl,add_zero,h₀,h₁,and_self]
  let u := leafSaveRun.res.toState s
  have hm (a : Word) : u.getMem a = writeLeaf s (12*g+j) a := by
    simp only [u,Result.toState,SymState.toState_getMem,leafSaveRun.res,memEval,
      Addr.eval,E.eval,h.dest,show 0#64 = (0:Word) from rfl,add_zero,writeLeaf]
  have keep := write_leaf_frame hi hm
  refine ⟨u,symRun_sound leafSaveRun leafSave_at s h.pc ho,
    ⟨⟨h.sp,⟨⟨h.group.left,h.group.base,h.group.inv,h.group.limit⟩,h.group.start,h.group.stop⟩,
      keep.stable h.stable,keep.coeff h.coeff,?_,?_⟩,saved_pc hg hj h,?_,
      write_leaf hi hl h.leaves h.out hm⟩⟩
  · change s.getReg .x9 + 1#64 = _
    rw [h.index,show 1#64 = BitVec.ofNat 64 1 from rfl,bv_ofNat_add,Nat.add_assoc]
  · change s.getReg .x24 + 16#64 = _
    rw [h.dest,leaf_advance,Nat.add_assoc]
  · simp [hl,Nat.add_assoc]


structure LeafCall (s : MachineState) (seed : Seed) (g j : ℕ) (co : List ℕ) (xs : List Leaf) :
    Prop extends Row s seed g j co where
  pc : s.pc = 0x169c
  ret : s.getReg .x1 = 0x126c
  arg : s.getReg .x10 = BitVec.ofNat 64 (12*g+j)
  leaves : LeafList s xs

theorem call_leaf {s : MachineState} {seed : Seed} {g j : ℕ} {co : List ℕ} {xs : List Leaf}
    (hj : j < grpLeaves 3 g) (h : RowState s seed g j co xs) :
    ∃ t, Steps keygenImage s 3 3 t ∧ LeafCall t seed g j co xs := by
  have ht := symRun_sound groupLeafRun groupLeaf_at s (h.pc.trans (if_neg hj.ne)) (by trivial)
  refine ⟨_,ht,⟨⟨h.sp,⟨⟨h.group.left,h.group.base,h.group.inv,h.group.limit⟩,h.group.start,
    h.group.stop⟩,h.stable.same rfl,?_,h.index,h.dest⟩,rfl,rfl,h.index,h.leaves.same rfl⟩⟩
  exact keepLeafArea.coeff (s:=s) (fun _ _ => rfl) h.coeff

def leafProgram (co : List ℕ) (g j : ℕ) :=
  buildLeafM (atLeaf origin 3 (12*g+j)) 3 co []

def BuildSpec (b : ℕ) :=
  ∀ (s : MachineState) (seed : Seed) (g j : ℕ) (co : List ℕ) (xs : List Leaf),
    g < 35 → j < grpLeaves 3 g → xs.length = 12*g+j → LeafCall s seed g j co xs →
    Within keygenImage s (leafProgram co g j) b (RowDone · seed g j co xs ·)

theorem build_row {b : ℕ} (spec : BuildSpec b)
    {s : MachineState} {seed : Seed} {g j : ℕ} {co : List ℕ} {xs : List Leaf}
    (hg : g < 35) (hj : j < grpLeaves 3 g) (h : RowState s seed g j co xs) :
    Within keygenImage s (leafProgram co g j) (3+b+5)
      (fun u x => RowState u seed g (j+1) co (xs++[x])) := by
  obtain ⟨t,ht,ct⟩ := call_leaf hj h
  have hv := spec t seed g j co xs hg hj h.length ct
  refine (Within.prefix_steps ht hv le_rfl le_rfl).suffix_steps ?_
  intro u x hu
  obtain ⟨v,hv,cv⟩ := save_row hg hj h.length hu
  exact ⟨v,_,_,hv,le_rfl,le_rfl,cv⟩

theorem build_group {b : ℕ} (spec : BuildSpec b)
    {s : MachineState} {seed : Seed} {g : ℕ} {co : List ℕ} {xs : List Leaf}
    (hg : g < 35) (h : RowState s seed g 0 co xs) :
    Within keygenImage s (seqM (leafProgram co g) (grpLeaves 3 g) 0) (12*(3+b+5))
      (fun u ys => RowState u seed g (grpLeaves 3 g) co (xs++ys)) := by
  let I := fun (j : ℕ) (ys : List Leaf) (v : MachineState) => RowState v seed g j co (xs++ys)
  have hs := Within.series (n:=grpLeaves 3 g) (d:=3+b+5) (f:=leafProgram co g)
    (img:=keygenImage) (s:=s) I (by
      intro j ys v hj _ hv
      simpa only [I,List.append_assoc] using build_row spec hg hj (show RowState v seed g j co (xs++ys) from hv))
    (by simpa only [I,List.append_nil] using h)
  exact hs.weaken (Nat.mul_le_mul_right _ (by rw [group_size];omega)) (fun _ _ hu => hu.2)


structure CoeffDone (s : MachineState) (seed : Seed) (g : ℕ) (xs : List Leaf)
    (co : List ℕ) : Prop where
  pc : s.pc = 0x1258
  sp : s.getReg .x2 = 16776640
  group : GroupRun s g
  stable : Stable s seed
  coeff : CoeffAt s co
  leaves : LeafList s xs

def CoeffSpec (a : ℕ) :=
  ∀ (s : MachineState) (seed : Seed) (g : ℕ) (xs : List Leaf),
    g < 35 → xs.length = 12*g → CoeffStart s seed g → GroupRun s g → LeafList s xs →
    Within keygenImage s (coeffsM seed origin 3 g) a (CoeffDone · seed g xs ·)

theorem start_rows {s : MachineState} {seed : Seed} {g : ℕ} {co : List ℕ} {xs : List Leaf}
    (hg : g < 35) (hl : xs.length = 12*g) (h : CoeffDone s seed g xs co) :
    ∃ t, Steps keygenImage s 2 2 t ∧ RowState t seed g 0 co xs := by
  have ht := symRun_sound leafBeginRun leafBegin_at s h.pc (by trivial)
  have hz := (group_count g hg).2.2.1
  refine ⟨_,ht,⟨⟨h.sp,⟨⟨h.group.left,h.group.base,h.group.inv,h.group.limit⟩,h.group.start,
    h.group.stop⟩,h.stable.same rfl,?_,h.group.start,h.group.base⟩,
    ?_,hl,h.leaves.same rfl⟩⟩
  · exact keepLeafArea.coeff (s:=s) (fun _ _ => rfl) h.coeff
  · rw [rowPC,if_neg hz.ne];rfl

theorem get_coeff {a : ℕ} (spec : CoeffSpec a) {s : MachineState} {seed : Seed}
    {g : ℕ} {gs : List (List Leaf)} (hg : g < 35) (h : GroupState seed g gs s) :
    Within keygenImage s (coeffsM seed origin 3 g) (14+a+2)
      (fun u co => RowState u seed g 0 co gs.flatten) := by
  have hl := h.len.trans (group_count g hg).1
  obtain ⟨arg,regs⟩ := h.args hg
  obtain ⟨v,k,hv,hk,cv,mv,pv⟩ := size_steps hg h.pc regs arg
  obtain ⟨u,hu,cu,gu,mu⟩ := coeff_steps hg cv (pv.trans h.sp) (h.stable.same mv)
  have hc := spec u seed g gs.flatten hg hl cu gu (h.data.same (mu.trans mv))
  refine (Within.prefix_steps (hv.trans hu) hc (by omega : k+6 ≤ 14) (by omega)).suffix_steps ?_
  intro t co ht
  obtain ⟨r,hr,cr⟩ := start_rows hg hl ht
  exact ⟨r,_,_,hr,le_rfl,le_rfl,cr⟩

open S2769 (grpLeaves nGrps)
open S2795.Scheme (seqM)

theorem bump_pc {s : MachineState} {g : ℕ} (hg : g < 35) (h : GroupRun s g) :
    (groupBumpRun.res.toState s).pc = groupPC (g+1) := by
  have he : (s.getReg .x22).ult (s.getReg .x21) = true ↔ g+1 ≠ 35 := by
    rw [BitVec.ult_iff_toNat_lt,h.start,h.limit,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),show (400:Word).toNat = 400 by rfl]
    omega
  simp only [Result.toState,SymState.toState_pc,groupBumpRun.res,E.eval,CmpOp.eval,he,groupPC]
  by_cases heq : g+1 = 35
  · rw [if_pos heq,if_neg (not_not.mpr heq)];rfl
  · rw [if_neg heq,if_pos heq];rfl

theorem bump_regs {s : MachineState} {g : ℕ} (hg : g+1 < 35) (h : GroupRun s g) :
    (groupBumpRun.res.toState s).getReg .x10 = BitVec.ofNat 64 (12*(g+1)) ∧
    GroupRegs (groupBumpRun.res.toState s) (g+1) := by
  refine ⟨?_,?_,?_,h.inv,h.limit⟩
  · change s.getReg .x22 + 12#64 = _
    rw [h.start,show 12#64 = BitVec.ofNat 64 12 by rfl,bv_ofNat_add,Nat.mul_succ]
  · change s.getReg .x18 + 18446744073709551604#64 = _
    rw [h.left,remaining,remaining,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 412-12*g < 2^64),
      Nat.mod_eq_of_lt (by omega : 412-12*(g+1) < 2^64)]
    omega
  · change s.getReg .x19 + 192#64 = _
    rw [h.base,leafPtr,leafPtr,cell,cell,add_assoc,show 192#64 = BitVec.ofNat 64 192 by rfl,
      bv_ofNat_add,show 8*(2*(12*g))+192=8*(2*(12*(g+1))) by omega]

theorem bump_group {s : MachineState} {seed : Seed} {g : ℕ} {gs : List (List Leaf)}
    {co : List ℕ} {xs : List Leaf} (hg : g < 35)
    (h : RowState s seed g (grpLeaves 3 g) co (gs.flatten++xs)) :
    ∃ t, Steps keygenImage s 4 4 t ∧ GroupState seed (g+1) (gs++[xs]) t := by
  have hp : s.pc = 0x1280 := h.pc.trans (if_pos rfl)
  have ht := symRun_sound groupBumpRun groupBump_at s hp (by trivial)
  have he : (gs ++ [xs]).flatten = gs.flatten ++ xs := by simp
  refine ⟨_,ht,bump_pc hg h.group,h.sp,h.stable.same rfl,?_,?_,fun hi => bump_regs hi h.group⟩
  · rw [he,h.length,(group_count g hg).2.1]
  · rw [he];exact h.leaves.same rfl

def groupProgram (seed : Seed) (g : ℕ) := do
  let co ← coeffsM seed origin 3 g
  seqM (leafProgram co g) (grpLeaves 3 g) 0

def groupCost (a b : ℕ) := 14+a+2+(12*(3+b+5)+4)

theorem one_group {a b : ℕ} (hc : CoeffSpec a) (hb : BuildSpec b) {s : MachineState}
    {seed : Seed} {g : ℕ} {gs : List (List Leaf)} (hg : g < 35)
    (h : GroupState seed g gs s) :
    Within keygenImage s (groupProgram seed g) (groupCost a b)
      (fun u xs => GroupState seed (g+1) (gs++[xs]) u) := by
  unfold groupProgram groupCost
  refine (get_coeff hc hg h).bind ?_
  intro v co hv
  refine (build_group hb hg hv).suffix_steps ?_
  intro u xs hu
  obtain ⟨t,ht,ct⟩ := bump_group (gs:=gs) (xs:=xs) hg hu
  exact ⟨t,_,_,ht,le_rfl,le_rfl,ct⟩

theorem group_pop {s : MachineState} {seed : Seed} {gs : List (List Leaf)}
    (h : GroupState seed 35 gs s) :
    ∃ u, Steps keygenImage s 12 12 u ∧ LeafEnd u gs.flatten := by
  have hp : s.pc = 0x1290 := h.pc
  have ho : leafGroupPopRun.res.obligs s := by
    simp only [Result.obligs,leafGroupPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    repeat' apply And.intro
    all_goals decide
  have ht := symRun_sound leafGroupPopRun leafGroupPop_at s hp ho
  have hl : gs.flatten.length = 412 := h.len
  refine ⟨_,ht,?_,?_,h.stable.link,h.stable.saved,h.stable.outer,h.stable.tables,⟨hl,?_⟩⟩
  · simp only [Result.toState,SymState.toState_pc,leafGroupPopRun.res,E.eval,BinOp.eval,h.sp,
      show (16776640:Word) + 72#64 = 16776712 by decide,h.stable.ret]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,leafGroupPopRun.res,RegFile.get,
      E.eval,BinOp.eval,h.sp]
    decide
  · intro i hi
    exact h.data i (by omega)


theorem group_program (seed : Seed) :
    leavesM seed origin 3 [] = List.flatten <$> seqM (groupProgram seed) 35 0 := by
  rw [leavesM,map_eq_bind_pure_comp]
  simp only [ite_self]
  rfl

def allLeafCost (a b : ℕ) := 19 + 35 * groupCost a b + 12

theorem leaf_spec {a b : ℕ} (hc : CoeffSpec a) (hb : BuildSpec b) :
    LeafSpec (allLeafCost a b) := by
  intro s seed h tb
  obtain ⟨hs,cs⟩ := group_push h tb
  have hg := Within.series (img:=keygenImage) (f:=groupProgram seed) (n:=35)
    (d:=groupCost a b) (GroupState seed)
    (by intro g gs v h1 _ hv;exact one_group hc hb h1 hv) cs
  have hp := (Within.prefix_steps hs hg le_rfl le_rfl).suffix_steps (e:=12)
    (Q:=fun v gs => LeafEnd v gs.flatten) (by
      intro u gs hu
      obtain ⟨v,hv,cv⟩ := group_pop hu.2
      exact ⟨v,_,_,hv,le_rfl,le_rfl,cv⟩)
  rw [group_program]
  exact hp.map List.flatten (Q:=LeafEnd) (fun _ _ hv => hv)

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

/-- 6 instructions, 9 ordinary cycles. -/
def countLimbsCode : List (BitVec 32) := [
  0xff400593#32, 0x02b505b3#32, 0x19c58713#32, 0x00c00593#32, 0x00100693#32,
  0x00b76463#32]

shrincs_block countLimbsRun := symRun {noAlias := true} countLimbsCode 0x13cc#64 6

theorem countLimbs_at : CodeAt keygenImage 0x13cc#64 countLimbsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def capLimbsCode : List (BitVec 32) := [
  0x00c00713#32]

shrincs_block capLimbsRun := symRun {noAlias := true} capLimbsCode 0x13e4#64 1

theorem capLimbs_at : CodeAt keygenImage 0x13e4#64 capLimbsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 18 instructions, 18 ordinary cycles. -/
def startCoeffCode : List (BitVec 32) := [
  0xdd010113#32, 0x22113423#32, 0x22813023#32, 0x20913c23#32, 0x21213823#32,
  0x21313423#32, 0x23010413#32, 0x00000793#32, 0x03969693#32, 0x00171593#32,
  0x00158593#32, 0x00014637#32, 0xe2b63023#32, 0x02f51813#32, 0x00176893#32,
  0x03989893#32, 0xe4840313#32, 0x000103b7#32]

shrincs_block startCoeffRun := symRun {noAlias := true} startCoeffCode 0x13e8#64 18

theorem startCoeff_at : CodeAt keygenImage 0x13e8#64 startCoeffCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 21 instructions, 21 ordinary cycles. -/
def seedBlockCode : List (BitVec 32) := [
  0x00f86533#32, 0x0103b583#32, 0x30950513#32, 0x0183b603#32, 0xdca43c23#32,
  0x02859513#32, 0xdea43023#32, 0x0185d593#32, 0x02861513#32, 0x00b56533#32,
  0xdea43423#32, 0x01865613#32, 0xdec43823#32, 0xde043c23#32, 0xe0043023#32,
  0xe0043423#32, 0xe0043823#32, 0xdd840513#32, 0x04000593#32, 0xe1840613#32,
  0x00000293#32]

shrincs_block seedBlockRun := symRun {noAlias := true} seedBlockCode 0x1430#64 21

theorem seedBlock_at : CodeAt keygenImage 0x1430#64 seedBlockCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def saveSeedCode : List (BitVec 32) := [
  0xe1843503#32, 0xe2043583#32, 0xe2843603#32, 0xe3043283#32, 0xfea33823#32,
  0xfeb33c23#32, 0x00c33023#32, 0x00533423#32, 0x00d787b3#32, 0x02030313#32,
  0xf8f890e3#32]

shrincs_block saveSeedRun := symRun {noAlias := true} saveSeedCode 0x1488#64 11

theorem saveSeed_at : CodeAt keygenImage 0x1488#64 saveSeedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def resetCoeffCode : List (BitVec 32) := [
  0x00014537#32, 0xe2053503#32, 0x1c050263#32]

shrincs_block resetCoeffRun := symRun {noAlias := true} resetCoeffCode 0x14b4#64 3

theorem resetCoeff_at : CodeAt keygenImage 0x14b4#64 resetCoeffCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def coeffSetupCode : List (BitVec 32) := [
  0x00000593#32, 0x00571713#32, 0xe3840613#32, 0x00c70633#32, 0x01860613#32,
  0xe3040713#32, 0x08700793#32, 0xfff00893#32, 0x0078d813#32, 0x02089893#32,
  0x0078d893#32, 0x000142b7#32, 0xe2828293#32, 0x0280006f#32]

shrincs_block coeffSetupRun := symRun {noAlias := true} coeffSetupCode 0x14c0#64 14

theorem coeffSetup_at : CodeAt keygenImage 0x14c0#64 coeffSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def coeffEndCode : List (BitVec 32) := [
  0x22813083#32, 0x22013403#32, 0x21813483#32, 0x21013903#32, 0x20813983#32,
  0x23010113#32, 0x00008067#32]

shrincs_block coeffEndRun := symRun {noAlias := true} coeffEndCode 0x1680#64 7

theorem coeffEnd_at : CodeAt keygenImage 0x1680#64 coeffEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open S2769 (grpLeaves grpCalls grpCoefs coefsOf P_F)
open S2795.Scheme (seqM)
open S2795 (joinAns)
open VerifyInput (ValueAt limbAt chunk vectorAt)

structure CoeffArgs (s : MachineState) (seed : Seed) (g : ℕ) (xs : List Leaf) : Prop where
  pc : s.pc = 0x13e8
  ret : s.getReg .x1 = 0x1258
  sp : s.getReg .x2 = 16776640
  id : s.getReg .x10 = BitVec.ofNat 64 g
  unit : s.getReg .x13 = 1
  size : s.getReg .x14 = BitVec.ofNat 64 (grpLeaves 3 g)
  stable : Stable s seed
  group : GroupRun s g
  leaves : LeafList s xs

theorem count_value (g : ℕ) (hg : g < 35) :
    BitVec.ofNat 64 g * 18446744073709551604#64 + 412#64 = remaining g := by
  rw [show 18446744073709551604#64 = -(12#64) by decide,BitVec.mul_neg,BitVec.mul_comm,
    BitVec.add_comm,← sub_eq_add_neg,remaining,BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : g < 2^64)]
  omega

theorem coeff_args {s : MachineState} {seed : Seed} {g : ℕ} {xs : List Leaf}
    (hg : g < 35) (h : CoeffStart s seed g) (hr : GroupRun s g) (hx : LeafList s xs) :
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ 10 ∧ c ≤ 10 ∧ CoeffArgs u seed g xs := by
  have hv := symRun_sound countLimbsRun countLimbs_at s h.pc (by trivial)
  have hp : (countLimbsRun.res.toState s).pc =
      if 412-12*g < 12 then 0x13e8 else 0x13e4 := by
    simp only [Result.toState,SymState.toState_pc,countLimbsRun.res,E.eval,BinOp.eval,
      CmpOp.eval,h.pair,count_value g hg,BitVec.ult_iff_toNat_lt,remaining,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 412-12*g < 2^64 by omega)]
    rfl
  by_cases hlt : 412-12*g < 12
  · rw [if_pos hlt] at hp
    refine ⟨_,_,_,hv,by decide,by decide,hp,h.ret,h.sp,h.pair,rfl,?_,h.stable.same rfl,
      ⟨⟨hr.left,hr.base,hr.inv,hr.limit⟩,hr.start,hr.stop⟩,hx.same rfl⟩
    simp only [Result.toState,SymState.toState_getReg,countLimbsRun.res,RegFile.get,E.eval,
      BinOp.eval,h.pair,count_value g hg,group_size,min_eq_right hlt.le]
    rfl
  · rw [if_neg hlt] at hp
    have hu := symRun_sound capLimbsRun capLimbs_at _ hp (by trivial)
    refine ⟨_,_,_,hv.trans hu,by decide,by decide,rfl,h.ret,h.sp,h.pair,rfl,?_,h.stable.same rfl,
      ⟨⟨hr.left,hr.base,hr.inv,hr.limit⟩,hr.start,hr.stop⟩,hx.same rfl⟩
    rw [group_size,min_eq_left (by omega)]
    rfl

theorem grp_cases {g : ℕ} (hg : g < 35) :
    grpLeaves 3 g = 12 ∨ grpLeaves 3 g = 4 := by rw [group_size];omega

theorem num_coefs {g : ℕ} (hg : g < 35) : 0 < grpCoefs 3 g ∧ grpCoefs 3 g ≤ 25 := by
  unfold grpCoefs
  rcases grp_cases hg with he|he <;> rw [he] <;> decide

theorem num_calls {g : ℕ} (hg : g < 35) : 0 < grpCalls 3 g ∧ grpCalls 3 g ≤ 13 := by
  unfold grpCalls
  rcases grp_cases hg with he|he <;> rw [he] <;> decide


/-- Registers and saved memory that survive the two coefficient loops. -/
structure CoeffFrame (s : MachineState) (seed : Seed) (g : ℕ) (xs : List Leaf) : Prop where
  sp : s.getReg .x2 = 16776080
  fp : s.getReg .x8 = 16776640
  stable : Stable s seed
  leaves : LeafList s xs
  link : s.getMem 16776632 = 0x1258
  old18 : s.getMem 16776608 = remaining g
  old19 : s.getMem 16776600 = leafPtr (12*g)
  inv : s.getReg .x20 = 0xaaab0000
  stop : s.getReg .x21 = 400
  first : s.getReg .x22 = BitVec.ofNat 64 (12*g)
  endAt : s.getReg .x23 = BitVec.ofNat 64 (12*g+grpLeaves 3 g)
  count : (s.getMem 81440).toNat = grpCoefs 3 g

def outsideCoeff (a : Word) := a.toNat < 81440 ∨ 16776640 ≤ a.toNat
def preserveCoeff (s u : MachineState) :=
  ∀ a, outsideCoeff a → u.getMem a = s.getMem a

theorem preserveCoeff.shell {s u : MachineState} {seed : Seed} {xs : List Leaf}
    (h : preserveCoeff s u) (hs : Stable s seed) (hx : LeafList s xs) (hl : xs.length ≤ 412) :
    Stable u seed ∧ LeafList u xs := by
  refine ⟨⟨(h _ (Or.inl (by decide))).trans hs.low,(h _ (Or.inl (by decide))).trans hs.high,
    (h _ (Or.inr (by decide))).trans hs.ret,(h _ (Or.inr (by decide))).trans hs.link,
    (h _ (Or.inr (by decide))).trans hs.saved,(h _ (Or.inr (by decide))).trans hs.outer,
    fun a ha => (h _ (Or.inr (by omega))).trans (hs.tables _ ha)⟩,?_⟩
  intro i hi
  have e : leafWords u i = leafWords s i := by
    rw [leafWords,leafWords,h _ (Or.inl (by rw [leaf_addr (by omega)];omega)),
      h _ (Or.inl (by rw [leaf_mid (by omega)];omega))]
  rw [e];exact hx _ hi

def seedBase : Word := 16776184
def seedPtr (j : ℕ) := cell seedBase (4*j+2)
def seedPC (g j : ℕ) : Word := if j=grpCalls 3 g then 0x14b4 else 0x1430
def seedCounter (i : ℕ) := BitVec.ofNat 64 i <<< 57

structure SeedRegs (s : MachineState) (g j : ℕ) : Prop where
  unit : s.getReg .x13 = 1#64 <<< 57
  size : s.getReg .x14 = BitVec.ofNat 64 (grpLeaves 3 g)
  next : s.getReg .x15 = seedCounter j
  base : s.getReg .x16 = BitVec.ofNat 64 g <<< 47
  limit : s.getReg .x17 = seedCounter (grpCalls 3 g)
  buf : s.getReg .x6 = seedPtr j
  seed : s.getReg .x7 = 65536

def SeedBuf (s : MachineState) (ys : List Answer) :=
  ∀ i, i < 4*ys.length → s.getMem (cell seedBase i) = limbAt (joinAns ys) i

structure SeedState (seed : Seed) (g : ℕ) (xs : List Leaf) (j : ℕ) (ys : List Answer)
    (s : MachineState) : Prop where
  pc : s.pc = seedPC g j
  frame : CoeffFrame s seed g xs
  regs : SeedRegs s g j
  buf : SeedBuf s ys

def coefPushed (s : MachineState) := startCoeffRun.res.toState s
def coefEntryMem (s : MachineState) (g : ℕ) (a : Word) :=
  if a = 81440 then BitVec.ofNat 64 (grpCoefs 3 g) else
  if a = 16776600 then leafPtr (12*g) else
  if a = 16776608 then remaining g else
  if a = 16776616 then s.getReg .x9 else
  if a = 16776624 then s.getReg .x8 else
  if a = 16776632 then 0x1258 else s.getMem a

theorem coef_mem {s : MachineState} {seed : Seed} {g : ℕ} {xs : List Leaf}
    (hg : g < 35) (h : CoeffArgs s seed g xs) (a : Word) :
    (coefPushed s).getMem a = coefEntryMem s g a := by
  have hc : (BitVec.ofNat 64 (grpLeaves 3 g) <<< 1) + 1#64 =
      BitVec.ofNat 64 (grpCoefs 3 g) := by
    unfold grpCoefs
    rcases grp_cases hg with he|he <;> rw [he] <;> decide
  simp only [coefPushed,Result.toState,SymState.toState_getMem,startCoeffRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.sp,h.ret,h.size,h.group.left,h.group.base,
    show (1#64).toNat % 64 = 1 by rfl,hc]
  rfl


theorem coef_push {s : MachineState} {seed : Seed} {g : ℕ} {xs : List Leaf}
    (hg : g < 35) (hl : xs.length = 12*g) (h : CoeffArgs s seed g xs) :
    Steps keygenImage s 18 18 (coefPushed s) ∧ SeedState seed g xs 0 [] (coefPushed s) := by
  have ho : startCoeffRun.res.obligs s := by
    simp only [Result.obligs,startCoeffRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    repeat' apply And.intro
    all_goals decide
  have hm : preserveCoeff s (coefPushed s) := by
    intro a ha
    rw [coef_mem hg h,coefEntryMem]
    repeat' rw [if_neg (by intro e;subst a;exact absurd ha (by unfold outsideCoeff;decide))]
  obtain ⟨z,t⟩ := hm.shell h.stable h.leaves (by omega)
  have nz := (num_calls hg).1
  refine ⟨symRun_sound startCoeffRun startCoeff_at s h.pc ho,
    ⟨?_,⟨?_,?_,z,t,?_,?_,?_,h.group.inv,h.group.limit,h.group.start,h.group.stop,?_⟩,
      ⟨?_,h.size,rfl,?_,?_,?_,rfl⟩,?_⟩⟩
  · rw [seedPC,if_neg nz.ne];rfl
  · simp only [coefPushed,Result.toState,SymState.toState_getReg,startCoeffRun.res,RegFile.get,
      E.eval,BinOp.eval,h.sp]
    decide
  · exact h.sp
  · rw [coef_mem hg h];rfl
  · rw [coef_mem hg h];rfl
  · rw [coef_mem hg h];rfl
  · rw [coef_mem hg h,coefEntryMem,if_pos rfl,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (num_coefs hg).2 (by decide))]
  · simp only [coefPushed,Result.toState,SymState.toState_getReg,startCoeffRun.res,RegFile.get,
      E.eval,BinOp.eval,h.unit]
    rfl
  · simp only [coefPushed,Result.toState,SymState.toState_getReg,startCoeffRun.res,RegFile.get,
      E.eval,BinOp.eval,h.id]
    rfl
  · simp only [coefPushed,Result.toState,SymState.toState_getReg,startCoeffRun.res,RegFile.get,
      E.eval,BinOp.eval,h.size,seedCounter,grpCalls]
    rcases grp_cases hg with he|he <;> rw [he] <;> decide
  · simp only [coefPushed,Result.toState,SymState.toState_getReg,startCoeffRun.res,RegFile.get,
      E.eval,BinOp.eval,h.sp]
    decide
  · intro i hi;exact False.elim (Nat.not_lt_zero i hi)

theorem begin_coefs {s : MachineState} {seed : Seed} {g : ℕ} {xs : List Leaf}
    (hg : g < 35) (hl : xs.length = 12*g) (h : CoeffStart s seed g)
    (hr : GroupRun s g) (hx : LeafList s xs) :
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ 28 ∧ c ≤ 28 ∧ SeedState seed g xs 0 [] u := by
  obtain ⟨v,k,c,hv,hk,hc,cv⟩ := coeff_args hg h hr hx
  obtain ⟨hu,cu⟩ := coef_push hg hl cv
  exact ⟨_,_,_,hv.trans hu,by omega,by omega,cu⟩

open S2769 (grpLeaves grpCalls grpCoefs coefsOf P_F)
open S2795.Scheme (seqM)
open S2795 (joinAns)
open VerifyInput (ValueAt limbAt chunk vectorAt)

def seedTag (g j : ℕ) : Word :=
  ((BitVec.ofNat 64 g <<< 47) ||| seedCounter j) + 0x309#64
def seedQuery (seed : Seed) (g j : ℕ) :=
  HT.block 9 3 (HT.tree origin 3) g j 0 0 (seed.setWidth 129) 0 0

def seedNode (seed : Seed) : FtsVerify.Triple :=
  ⟨seed.extractLsb' 0 64,seed.extractLsb' 64 64,0⟩
theorem seed_value (seed : Seed) : (seedNode seed).Holds (seed.setWidth 129) := by
  refine ⟨?_,show (0:Word).toNat < 2 by decide⟩
  have hv := seed.isLt
  simp only [registers,seedNode,BitVec.extractLsb',BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow,show (0:Word).toNat = 0 by rfl]
  rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_setWidth]
  omega

theorem seed_packet {g j : ℕ} (seed : Seed) (hg : g < 35) (hj : j < grpCalls 3 g) :
    S2795.Wire.packWords 8 (Levels.words (seedTag g j) 0 (seedNode seed) zeroNode) =
      seedQuery seed g j := by
  have hn := hj.trans_le (num_calls hg).2
  have he : (BitVec.ofNat 64 g <<< 47).toNat = g * 2^47 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : g < 2^64),Nat.mod_eq_of_lt (by omega)]
  unfold seedQuery
  refine pair_block (seed_value seed) empty_node (by decide) _ _ _ _ _ _ _ ?_
  rw [seedTag,seedCounter,BitVec.toNat_add,concatenate _ _ 57 7 rfl (by rw [he];omega),he,
      BitVec.toNat_ofNat,show (0x309#64).toNat = 777 by rfl,show (0:Word).toNat = 0 by rfl,
      show HT.tree origin 3 = 0 by rfl,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega : j < 2^7)]
  omega

def seedSent (s : MachineState) := seedBlockRun.res.toState s
def seedWords (seed : Seed) (g j : ℕ) := Levels.words (seedTag g j) 0 (seedNode seed) zeroNode

theorem seed_mem {s : MachineState} {seed : Seed} {g j : ℕ} {xs : List Leaf} {ys : List Answer}
    (h : SeedState seed g xs j ys s) (a : Word) :
    (seedSent s).getMem a = storeBlock s 16776088 (seedWords seed g j) a := by
  simp only [seedSent,Result.toState,SymState.toState_getMem,seedBlockRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.regs.base,h.regs.next,h.regs.seed,h.frame.fp,
    show (65536:Word) + 16#64 = 65552 by rfl,show (65536:Word) + 24#64 = 65560 by rfl,
    h.frame.stable.low,h.frame.stable.high]
  simp only [storeBlock,seedWords,Levels.words,seedNode,zeroNode,mix40,mix41,seedTag,
    show (0:Word) = 0#64 by rfl,BitVec.zero_shiftLeft,BitVec.or_zero,BitVec.zero_or,
    BitVec.zero_ushiftRight]
  rfl


def keepCFrame (s u : MachineState) :=
  ∀ a : Word, a.toNat < 81448 ∨ 16776600 ≤ a.toNat → u.getMem a = s.getMem a

theorem CoeffFrame.move {s u : MachineState} {seed : Seed} {g : ℕ} {xs : List Leaf}
    (h : CoeffFrame s seed g xs) (len : xs.length ≤ 412) (hm : keepCFrame s u)
    (sp : u.getReg .x2 = s.getReg .x2) (fp : u.getReg .x8 = s.getReg .x8)
    (h20 : u.getReg .x20 = s.getReg .x20) (h21 : u.getReg .x21 = s.getReg .x21)
    (h22 : u.getReg .x22 = s.getReg .x22) (h23 : u.getReg .x23 = s.getReg .x23) :
    CoeffFrame u seed g xs := by
  have hp : preserveCoeff s u := fun a ha => hm a (by unfold outsideCoeff at ha;omega)
  obtain ⟨hz,hx⟩ := hp.shell h.stable h.leaves len
  refine ⟨sp.trans h.sp,fp.trans h.fp,hz,hx,(hm _ (by decide)).trans h.link,
    (hm _ (by decide)).trans h.old18,(hm _ (by decide)).trans h.old19,
    h20.trans h.inv,h21.trans h.stop,h22.trans h.first,h23.trans h.endAt,?_⟩
  rw [hm _ (by decide),h.count]

theorem seed_send {s : MachineState} {seed : Seed} {g j : ℕ} {xs : List Leaf} {ys : List Answer}
    (hg : g < 35) (hj : j < grpCalls 3 g) (h : SeedState seed g xs j ys s) :
    Steps keygenImage s 21 21 (seedSent s) ∧ hashArgumentsValid (seedSent s) = true ∧
    hashInput (seedSent s) = asQuery (seedQuery seed g j) ∧
    (seedSent s).getReg .x12 = 16776152 ∧ (seedSent s).getReg .x5 = 0 := by
  have ho : seedBlockRun.res.obligs s := by
    simp only [Result.obligs,seedBlockRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.frame.fp,h.regs.seed]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_sound seedBlockRun seedBlock_at s (h.pc.trans (if_neg hj.ne)) ho
  have h₁ : (seedSent s).getReg .x10 = 16776088 := by
    simp only [seedSent,Result.toState,SymState.toState_getReg,seedBlockRun.res,RegFile.get,
      E.eval,BinOp.eval,h.frame.fp]
    decide
  have h₂ : (seedSent s).getReg .x11 = 64 := rfl
  have h₃ : (seedSent s).getReg .x12 = 16776152 := by
    simp only [seedSent,Result.toState,SymState.toState_getReg,seedBlockRun.res,RegFile.get,
      E.eval,BinOp.eval,h.frame.fp]
    decide
  refine ⟨hh,hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) (by decide) (by decide)
    (by decide) (by decide),?_,h₃,rfl⟩
  rw [read_block (seed_mem h) (by decide) (by decide) h₁ h₂]
  exact congrArg asQuery (seed_packet seed hg hj)

structure SeedAnswer (s : MachineState) (seed : Seed) (g j : ℕ) (xs : List Leaf)
    (ys : List Answer) (a : Answer) : Prop where
  pc : s.pc = 0x1488
  frame : CoeffFrame s seed g xs
  regs : SeedRegs s g j
  buf : SeedBuf s ys
  a0 : s.getMem 16776152 = a.extractLsb' 0 64
  a1 : s.getMem 16776160 = a.extractLsb' 64 64
  a2 : s.getMem 16776168 = a.extractLsb' 128 64
  a3 : s.getMem 16776176 = a.extractLsb' 192 64

theorem seed_room : room seedBase 55 := by unfold room;decide
theorem seed_addr {i : ℕ} (hi : i < 55) :
    (cell seedBase i).toNat = 16776184 + 8*i := cell_nat seed_room hi.le

theorem ask_seed {s : MachineState} {seed : Seed} {g j : ℕ} {xs : List Leaf} {ys : List Answer}
    (hg : g < 35) (hj : j < grpCalls 3 g) (len : xs.length ≤ 412) (hy : ys.length = j)
    (h : SeedState seed g xs j ys s) :
    Within keygenImage s (ask (seedQuery seed g j)) 151 (SeedAnswer · seed g j xs ys ·) := by
  obtain ⟨st,hv,hq,h₃,h₅⟩ := seed_send hg hj h
  have hf : fetch keygenImage (seedSent s) = some (.base .ECALL) := by
    unfold fetch;rw [show (seedSent s).pc = 0x1484 from rfl];rfl
  refine (SimRun.steps_then st (SimRun.of_hash hf h₅ hv hq)).conseq (by decide) ?_
  rintro u ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (seedSent s) ans
  rw [h₃] at hw
  have keep (a : Word) (ha : a.toNat < 16776088 ∨ 16776184 ≤ a.toNat) :
      (writeHash (seedSent s) ans).getMem a = s.getMem a := by
    rw [writeHash_getMem_ne,seed_mem h,storeBlock]
    · repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by decide))]
    all_goals rw [h₃];intro he;subst a;exact absurd ha (by decide)
  have hc : keepCFrame s (writeHash (seedSent s) ans) := fun a ha => keep a (by omega)
  have hr (r : Reg) := writeHash_getReg (seedSent s) ans r
  refine ⟨⟨(writeHash_pc _ _).trans (by rfl),h.frame.move len hc (hr _) (hr _) (hr _) (hr _) (hr _) (hr _),
    ⟨(hr _).trans h.regs.unit,(hr _).trans h.regs.size,(hr _).trans h.regs.next,(hr _).trans h.regs.base,
      (hr _).trans h.regs.limit,(hr _).trans h.regs.buf,(hr _).trans h.regs.seed⟩,
    ?_,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩,le_rfl⟩
  intro i hi
  have hn := (num_calls hg).2
  rw [keep _ (Or.inr (by rw [seed_addr (by omega)];omega)),h.buf i hi]

open S2769 (grpLeaves grpCalls grpCoefs coefsOf P_F)
open S2795.Scheme (seqM)
open S2795 (joinAns)
open VerifyInput (ValueAt limbAt chunk loaded_limb)

theorem joined_bound (xs : List Answer) : joinAns xs < 2^(64*(4*xs.length)) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hl := x.isLt
    rw [List.length_cons,joinAns,show 64*(4*(xs.length+1)) = 256+64*(4*xs.length) by omega,pow_add]
    omega

theorem joined_snoc (xs : List Answer) (x : Answer) :
    joinAns (xs++[x]) = joinAns xs + 2^(64*(4*xs.length)) * x.toNat := by
  induction xs with
  | nil => simp [joinAns]
  | cons a xs ih =>
    rw [List.cons_append,joinAns,joinAns,ih,List.length_cons,
      show 64*(4*(xs.length+1)) = 256+64*(4*xs.length) by omega,pow_add,
      Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc]

theorem joined_before {xs : List Answer} (x : Answer) {i : ℕ} (hi : i < 4*xs.length) :
    limbAt (joinAns (xs++[x])) i = limbAt (joinAns xs) i := by
  have he (n : ℕ) : (limbAt n i).toNat = n % 2^(64*(i+1)) / 2^(64*i) := by
    rw [limbAt,lo_nat,chunk,Nat.mul_succ,pow_add,Nat.mod_mul_right_div_self]
  rw [BitVec.toNat_eq,he,he,joined_snoc,
    ← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 64*(i+1) ≤ 64*(4*xs.length) by omega)),
    Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2
      (show 64*(i+1) ≤ 64*(4*xs.length) by omega))]

theorem joined_at (xs : List Answer) (x : Answer) (i : ℕ) :
    limbAt (joinAns (xs++[x])) (4*xs.length+i) = x.extractLsb' (64*i) 64 := by
  rw [loaded_limb (n:=32),limbAt,limbAt,chunk,chunk,Nat.mul_add,pow_add,
    ← Nat.div_div_eq_div_mul,joined_snoc,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (joined_bound xs),zero_add]

theorem seed_lo (j : ℕ) :
    seedPtr j + 18446744073709551600#64 = cell seedBase (4*j) := by
  rw [seedPtr,show (18446744073709551600#64) = 18446744073709551608#64+18446744073709551608#64 by decide,
    ← add_assoc,cell_prev,cell_prev]

theorem seed_bump (j : ℕ) : seedPtr j + 32#64 = seedPtr (j+1) := by
  rw [seedPtr,seedPtr,cell,cell,add_assoc,show 32#64 = BitVec.ofNat 64 32 from rfl,
    bv_ofNat_add,show 8*(4*j+2)+32 = 8*(4*(j+1)+2) by omega]

theorem counter_bump (j : ℕ) : seedCounter j + (1#64 <<< 57) = seedCounter (j+1) := by
  rw [seedCounter,seedCounter,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,show (1#64).toNat = 1 from rfl,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq]
  omega

theorem counter_eq {j k : ℕ} (hj : j ≤ 13) (hk : k ≤ 13) :
    seedCounter j = seedCounter k ↔ j=k := by
  rw [seedCounter,seedCounter,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega


def seedStore (s : MachineState) (j : ℕ) (x : Answer) (a : Word) :=
  if a = cell seedBase (4*j+3) then x.extractLsb' 192 64 else
  if a = cell seedBase (4*j+2) then x.extractLsb' 128 64 else
  if a = cell seedBase (4*j+1) then x.extractLsb' 64 64 else
  if a = cell seedBase (4*j) then x.extractLsb' 0 64 else s.getMem a

def afterSeed (s : MachineState) := saveSeedRun.res.toState s

theorem seed_store {s : MachineState} {seed : Seed} {g j : ℕ} {xs : List Leaf} {ys : List Answer}
    {x : Answer} (h : SeedAnswer s seed g j xs ys x) (a : Word) :
    (afterSeed s).getMem a = seedStore s j x a := by
  have h1 : seedPtr j + 18446744073709551608#64 = cell seedBase (4*j+1) := cell_prev _ _
  have h3 : seedPtr j + 8#64 = cell seedBase (4*j+3) := cell_next _ _
  simp only [afterSeed,Result.toState,SymState.toState_getMem,saveSeedRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.regs.buf,h.frame.fp,h1,h3,seed_lo,
    show 0#64 = (0:Word) by rfl,add_zero,
    show (16776640:Word)+18446744073709551128#64 = 16776152 by decide,
    show (16776640:Word)+18446744073709551136#64 = 16776160 by decide,
    show (16776640:Word)+18446744073709551144#64 = 16776168 by decide,
    show (16776640:Word)+18446744073709551152#64 = 16776176 by decide,
    h.a0,h.a1,h.a2,h.a3,seedStore]
  rfl

theorem seed_store_frame {s t : MachineState} {j : ℕ} {x : Answer} (hj : j < 13)
    (h : ∀ a, t.getMem a = seedStore s j x a) : keepCFrame s t := by
  intro a ha
  rw [h,seedStore]
  repeat' rw [if_neg (by intro he;rw [he,seed_addr (by omega)] at ha;omega)]

theorem seed_buf {s t : MachineState} {j : ℕ} {ys : List Answer} {x : Answer} (hj : j < 13)
    (hy : ys.length = j) (hb : SeedBuf s ys)
    (h : ∀ a, t.getMem a = seedStore s j x a) : SeedBuf t (ys++[x]) := by
  subst j
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  rw [h,seedStore]
  have ne {u v : ℕ} (hu : u < 55) (hv : v < 55) (he : u ≠ v) :
      cell seedBase u ≠ cell seedBase v := cell_ne seed_room hu.le hv.le he
  by_cases e : i < 4*ys.length
  · rw [joined_before x e,← hb i e]
    repeat' rw [if_neg (ne (by omega) (by omega) (by omega))]
  obtain ⟨k,hk,hki⟩ : ∃ k, k < 4 ∧ i = 4*ys.length+k :=
    ⟨i-4*ys.length,by omega,by omega⟩
  subst i
  rw [joined_at]
  interval_cases k <;> simp only [Nat.add_zero,↓reduceIte]
  all_goals
    repeat' rw [if_neg (ne (by omega) (by omega) (by omega))]

theorem save_answer {s : MachineState} {seed : Seed} {g j : ℕ} {xs : List Leaf} {ys : List Answer}
    {x : Answer} (hg : g < 35) (hj : j < grpCalls 3 g) (len : xs.length ≤ 412) (hy : ys.length = j)
    (h : SeedAnswer s seed g j xs ys x) :
    Steps keygenImage s 11 11 (afterSeed s) ∧ SeedState seed g xs (j+1) (ys++[x]) (afterSeed s) := by
  have hn := (num_calls hg).2
  have hi := hj.trans_le hn
  have h0 := cell_valid seed_room (i:=4*j) (by omega)
  have h1 : accessValid (seedPtr j + 18446744073709551608#64) 8 = true := by
    rw [seedPtr,cell_prev];exact cell_valid seed_room (by omega)
  have h2 : accessValid (seedPtr j) 8 = true := cell_valid seed_room (by omega)
  have h3 : accessValid (seedPtr j+8#64) 8 = true := by
    rw [seedPtr,cell_next];exact cell_valid seed_room (by omega)
  have ho : saveSeedRun.res.obligs s := by
    simp only [Result.obligs,saveSeedRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.regs.buf,
      h.frame.fp,show 0#64 = (0:Word) by rfl,add_zero,seed_lo,h0,h1,h2,h3]
    decide
  have keep := seed_store_frame hi (seed_store h)
  refine ⟨symRun_sound saveSeedRun saveSeed_at s h.pc ho,
    ⟨?_,h.frame.move len keep rfl rfl rfl rfl rfl rfl,
      ⟨h.regs.unit,h.regs.size,?_,h.regs.base,h.regs.limit,?_,h.regs.seed⟩,
      seed_buf hi hy h.buf (seed_store h)⟩⟩
  · simp only [afterSeed,Result.toState,SymState.toState_pc,saveSeedRun.res,E.eval,
      BinOp.eval,CmpOp.eval,h.regs.next,h.regs.unit,h.regs.limit,counter_bump,
      bne_iff_ne,ne_eq,counter_eq hn hi,seedPC]
    by_cases e : j+1 = grpCalls 3 g
    · rw [if_neg (not_not.mpr e.symm),if_pos e];rfl
    · rw [if_pos (Ne.symm e),if_neg e];rfl
  · change s.getReg .x15 + s.getReg .x13 = _
    rw [h.regs.next,h.regs.unit,counter_bump]
  · change s.getReg .x6 + 32#64 = _
    rw [h.regs.buf,seed_bump]

def seedProgram (seed : Seed) (g : ℕ) := seqM (fun j => ask (seedQuery seed g j)) (grpCalls 3 g) 0

theorem run_seeds {s : MachineState} {seed : Seed} {g : ℕ} {xs : List Leaf}
    (hg : g < 35) (len : xs.length ≤ 412) (h : SeedState seed g xs 0 [] s) :
    Within keygenImage s (seedProgram seed g) 2106 (fun u ys =>
      ys.length = grpCalls 3 g ∧ SeedState seed g xs (grpCalls 3 g) ys u) := by
  have hr := Within.series (n:=grpCalls 3 g) (d:=151+11) (f:=fun j => ask (seedQuery seed g j))
    (img:=keygenImage) (SeedState seed g xs) (by
      intro j ys v hj hy hv
      refine (ask_seed hg hj len hy hv).suffix_steps ?_
      intro w x hw
      obtain ⟨ht,ct⟩ := save_answer hg hj len hy hw
      exact ⟨_,_,_,ht,le_rfl,le_rfl,ct⟩) h
  exact hr.weaken (Nat.mul_le_mul_right _ (num_calls hg).2) (fun _ _ hx => hx)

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

open S2769 (P_F)

namespace Field

/-- Reducing a 161-bit numerator by P = 135 * 2^121 - 7. -/
def shiftQ (n : ℕ) := n / 2^121 / 135
def shiftR (n : ℕ) := n / 2^121 % 135
def rough (n : ℕ) := n % 2^121 + 7 * shiftQ n
def fixup (n : ℕ) := if shiftR n = 134 ∧ 2^121-7 ≤ rough n then 1 else 0
def reduced (n : ℕ) := rough n + 7 * fixup n
def upper (n : ℕ) := shiftR n + reduced n / 2^121 - 135 * fixup n

theorem rough_size {n : ℕ} (h : n < P_F*2^32) :
    shiftQ n < 2^32 ∧ rough n < 2^121 + 2^35 ∧ reduced n < 2^122 := by
  have hv : fixup n ≤ 1 := by unfold fixup;split <;> decide
  unfold P_F at h
  unfold reduced rough shiftQ
  omega

theorem reduce_div {n : ℕ} (h : n < P_F*2^32) :
    n / P_F = shiftQ n + fixup n ∧
    n % P_F = reduced n % 2^121 + 2^121 * upper n ∧
    upper n < 135 ∧
    (fixup n = 1 → reduced n / 2^121 = 1) := by
  obtain ⟨hq,hk,hr⟩ := rough_size h
  have hn : n = shiftQ n * P_F + (rough n + shiftR n * 2^121) := by
    unfold rough shiftR shiftQ P_F
    omega
  have hs : shiftR n < 135 := Nat.mod_lt _ (by decide)
  unfold upper reduced fixup
  unfold reduced fixup at hr
  unfold P_F at *
  split <;> omega

theorem half_size {x a : ℕ} (hx : x < P_F) (ha : a < 2^32) :
    x * 2^32 + a < P_F * 2^32 := by omega

theorem shift32_low (x a : ℕ) (ha : a < 2^32) :
    (x * 2^32 + a) % 2^121 = x % 2^89 * 2^32 + a := by
  have e : (x * 2^32 + a) / 2^121 = x / 2^89 := by
    rw [show (2:ℕ)^121 = 2^32*2^89 by decide,← Nat.div_div_eq_div_mul,Nat.add_comm,
      Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt ha,Nat.zero_add]
  omega

theorem shift32_high (x a : ℕ) (ha : a < 2^32) :
    (x * 2^32 + a) / 2^121 = x / 2^89 := by
  rw [show (2:ℕ)^121 = 2^32*2^89 by decide,← Nat.div_div_eq_div_mul,Nat.add_comm,
    Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt ha,Nat.zero_add]


def highBit (x : ℕ) := BitVec.ofNat 64 (x/2^128)
def mask57 : Word := BitVec.ofNat 64 (2^57-1)
def highIn (b c : Word) := (c <<< 39) ||| (b >>> 25)
def lowIn (a d : Word) := (a <<< 32) ||| d
def midIn (a b : Word) := ((b <<< 39) >>> 7) ||| (a >>> 32)
def midInAlt (a b : Word) := ((b <<< 32) ||| (a >>> 32)) &&& mask57

theorem highIn_eq {x : ℕ} (hx : x < P_F) :
    (highIn (hi64 x) (highBit x)).toNat = x / 2^89 := by
  have hh : (hi64 x >>> 25).toNat = (x / 2^64 % 2^64) / 2^25 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hi_nat]
  rw [highIn,BitVec.or_comm,concatenate _ _ 39 25 rfl (by rw [hh];omega),
    hh,highBit,BitVec.toNat_ofNat]
  unfold P_F at hx
  rw [Nat.mod_eq_of_lt (by omega : x/2^128 < 2^64),Nat.mod_eq_of_lt (by omega : x/2^128 < 2^25)]
  omega

theorem lowIn_eq (x : ℕ) (d : Word) (hd : d.toNat < 2^32) :
    lowIn (lo64 x) d = lo64 ((x*2^32+d.toNat) % 2^121) := by
  rw [lowIn,BitVec.toNat_eq,BitVec.or_comm,concatenate _ _ 32 32 rfl hd,lo_nat,lo_nat,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 32 ≤ 64)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 64 ≤ 121)),Nat.add_comm]
  rw [Nat.add_mod (x*2^32),Nat.mod_eq_of_lt (by omega : d.toNat < 2^64),
    show (2:ℕ)^64=2^32*2^32 by decide,Nat.mul_mod_mul_right,
    Nat.mod_eq_of_lt (by omega : x%2^32 * 2^32+d.toNat < 2^32*2^32)]

theorem midIn_value (x : ℕ) :
    (midIn (lo64 x) (hi64 x)).toNat = x / 2^32 % 2^57 := by
  have hl : (lo64 x >>> 32).toNat = x % 2^64 / 2^32 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,lo_nat]
  have he : ((hi64 x <<< 39) >>> 7) = (hi64 x &&& 33554431#64) <<< 32 := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      BitVec.toNat_and,show (33554431#64).toNat=2^25-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
    generalize (hi64 x).toNat = y
    rw [show (2:ℕ)^64=2^25*2^39 by decide,Nat.mul_mod_mul_right,Nat.mod_eq_of_lt (by omega : y%2^25 * 2^32 < 2^25*2^39)]
    omega
  rw [midIn,he,BitVec.or_comm,concatenate _ _ 32 32 rfl (by rw [hl];omega),hl,
    BitVec.toNat_and,show (33554431#64).toNat=2^25-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,hi_nat,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 25 ≤ 64)),
    Nat.mod_eq_of_lt (by omega : x / 2^64 % 2^25 < 2^32)]
  omega

theorem mid_alt (a b : Word) : midInAlt a b = midIn a b := by
  unfold midInAlt midIn mask57
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
  rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,show 7+i-39=i-32 by omega,
    show decide (7+i<39) = decide (i<32) by simp;omega,
    show decide (7+i<64) = decide (i<57) by simp;omega]
  by_cases h : i < 57
  · simp [hi,h]
  · rw [BitVec.getLsbD_of_ge a _ (by omega : 64 ≤ 32+i)];simp [h]

theorem midIn_eq (x d : ℕ) (hd : d < 2^32) :
    midIn (lo64 x) (hi64 x) = hi64 ((x*2^32+d) % 2^121) := by
  rw [BitVec.toNat_eq,midIn_value,hi_nat,
    show (2:ℕ)^121=2^64*2^57 by decide,Nat.mod_mul_right_div_self,
    Nat.mod_eq_of_lt (by omega : (x*2^32+d)/2^64%2^57 < 2^64),
    show (2:ℕ)^64 = 2^32*2^32 by decide,← Nat.div_div_eq_div_mul,
    Nat.add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hd,zero_add]
end Field

open S2769 (P_F)

namespace Field

theorem add_low (n : ℕ) (q : Word) : lo64 n + q = lo64 (n + q.toNat) := by
  rw [BitVec.toNat_eq,BitVec.toNat_add,lo_nat,lo_nat,Nat.mod_add_mod]

theorem quotient {n : ℕ} {h : Word} (hh : h.toNat = n / 2^121) :
    (rv64_divu h 135#64).toNat = shiftQ n ∧ (rv64_remu h 135#64).toNat = shiftR n := by
  rw [rv64_divu_toNat _ _ (by decide),rv64_remu_toNat _ _ (by decide),hh]
  exact ⟨rfl,rfl⟩

theorem seven {q : Word} (hq : q.toNat < 2^32) : ((q <<< 3) - q).toNat = 7*q.toNat := by
  rw [BitVec.toNat_sub,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega : q.toNat * 2^3 < 2^64)]
  omega

theorem order_seven (q a : Word) :
    (a - q) + (q <<< 3) = a + ((q <<< 3) - q) := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_comm (-q)]

theorem rough_words {n : ℕ} {z : Word} (h : n < P_F * 2^32) (hz : z.toNat = shiftQ n) :
    let a := lo64 (n%2^121)
    let b := hi64 (n%2^121)
    let w := a + ((z <<< 3) - z)
    w = lo64 (rough n) ∧ b + borrow w a = hi64 (rough n) := by
  dsimp only
  rw [add_carry,add_low,seven (hz.trans_lt (rough_size h).1),hz]
  exact ⟨rfl,rfl⟩

def flag (x : ℕ) : Word := if 2^121-7 ≤ x then 1 else 0

theorem small_flag {x : ℕ} (hx : x < 2^122) (h : hi64 x ≠ mask57) :
    hi64 x >>> 57 = flag x := by
  have hn : x / 2^64 ≠ 2^57-1 := by
    rw [ne_eq,BitVec.toNat_eq,mask57,hi_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by decide)] at h
    exact h
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hi_nat,flag]
  split
  · rw [show (1 : Word).toNat = 1 from rfl];omega
  · rw [show (0 : Word).toNat = 0 from rfl];omega

theorem large_flag {x : ℕ} (hx : x < 2^122) (h : hi64 x = mask57) :
    (borrow (lo64 x) 18446744073709551609#64 ^^^ 1#64) = flag x := by
  rw [BitVec.toNat_eq,mask57,hi_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by decide)] at h
  simp only [flag,borrow,BitVec.ult_iff_toNat_lt,lo_nat,
    show (18446744073709551609#64).toNat = 18446744073709551609 from rfl]
  split <;> split <;> first | decide | omega

def bumpFlag (r e : Word) := borrow (r + 18446744073709551482#64) 1#64 &&& e

theorem bump_eq {n : ℕ} {r : Word} (hr : r.toNat = shiftR n) :
    bumpFlag r (flag (rough n)) = BitVec.ofNat 64 (fixup n) := by
  have h : r.toNat < 135 := hr.trans_lt (Nat.mod_lt _ (by decide : 0 < 135))
  have he : (r + 18446744073709551482#64).ult 1#64 = true ↔ shiftR n = 134 := by
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_add,
      show (18446744073709551482#64).toNat = 18446744073709551482 from rfl,
      show (1#64).toNat = 1 from rfl]
    omega
  simp only [bumpFlag,borrow,he,flag,fixup]
  split <;> split <;> split <;> first | decide | tauto

theorem fix_cases (n : ℕ) : fixup n = 0 ∨ fixup n = 1 := by
  unfold fixup;split <;> simp

theorem fix_mask (n : ℕ) :
    ((0#64 - BitVec.ofNat 64 (fixup n)) &&& 7#64).toNat = 7*fixup n := by
  rcases fix_cases n with h|h <;> rw [h] <;> decide

def upperWord (r b c : Word) := ((0#64 - b) ||| r) + (c >>> 57)

theorem upper_value {n : ℕ} {r : Word} (h : n < P_F*2^32) (hr : r.toNat = shiftR n) :
    (upperWord r (BitVec.ofNat 64 (fixup n)) (hi64 (reduced n))).toNat = upper n := by
  have hh : (hi64 (reduced n) >>> 57).toNat = reduced n / 2^121 := by
    have hv := (rough_size h).2.2
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hi_nat,
      Nat.mod_eq_of_lt (by omega),Nat.div_div_eq_div_mul,← pow_add]
  have hv := (reduce_div h).2.2.1
  unfold upperWord
  rcases fix_cases n with e|e
  · rw [e,show 0#64 - BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.zero_or,
      BitVec.toNat_add,hh,hr,upper,e]
    unfold upper at hv
    rw [e] at hv
    omega
  · have he : (0#64 - BitVec.ofNat 64 1) ||| r = BitVec.allOnes 64 :=
      BitVec.allOnes_or
    have hm : shiftR n = 134 := by unfold fixup at e;split at e <;> simp_all
    rw [e,he,BitVec.toNat_add,hh,(reduce_div h).2.2.2 e,upper,hm,e,(reduce_div h).2.2.2 e]
    decide

def attach (b c : Word) := (c <<< 57) ||| (b &&& mask57)

theorem attach_eq {n : ℕ} {c : Word} (h : n < P_F*2^32) (hc : c.toNat = upper n) :
    attach (hi64 (reduced n)) c = hi64 (n % P_F) ∧
    c >>> 7 = highBit (n % P_F) := by
  have he := (reduce_div h).2.1
  have hb := (rough_size h).2.2
  have hu := (reduce_div h).2.2.1
  have hm : (hi64 (reduced n) &&& mask57).toNat = reduced n / 2^64 % 2^57 := by
    rw [BitVec.toNat_and,hi_nat,mask57,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : (2:ℕ)^57-1 < 2^64),
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide))]
  constructor
  · rw [attach,BitVec.toNat_eq,BitVec.or_comm,concatenate _ _ 57 7 rfl (by rw [hm];omega),
      hc,hm,hi_nat,he]
    omega
  · rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      hc,highBit,BitVec.toNat_ofNat,he]
    omega

theorem correct {n : ℕ} {r q : Word} (h : n < P_F*2^32) (hr : r.toNat = shiftR n)
    (hq : q.toNat = shiftQ n) :
    let b := bumpFlag r (flag (rough n))
    let a := lo64 (rough n)
    let y := a + ((0#64 - b) &&& 7#64)
    let z := hi64 (rough n) + borrow y a
    let t := upperWord r b z
    y = lo64 (n%P_F) ∧ attach z t = hi64 (n%P_F) ∧ t >>> 7 = highBit (n%P_F) ∧
    (q + b).toNat = n/P_F := by
  dsimp only
  rw [bump_eq hr,add_carry,add_low,fix_mask]
  obtain ⟨h1,h2⟩ := attach_eq h (upper_value h hr)
  refine ⟨?_,h1,h2,?_⟩
  · rw [BitVec.toNat_eq,lo_nat,lo_nat,(reduce_div h).2.1]
    unfold reduced
    omega
  · have hf := fix_cases n
    have hh := (rough_size h).1
    rw [BitVec.toNat_add,hq,BitVec.toNat_ofNat,(reduce_div h).1]
    omega

end Field

/-- 18 instructions, 21 ordinary cycles. -/
def readTopCode : List (BitVec 32) := [
  0x00033e03#32, 0x020e5493#32, 0x019f5f93#32, 0x02739393#32, 0x01f3efb3#32,
  0x02ffd3b3#32, 0x020e9913#32, 0x020ede93#32, 0x027f1f13#32, 0x007f5f13#32,
  0x01df6eb3#32, 0x009964b3#32, 0x00339f13#32, 0x407f0f33#32, 0x01e48f33#32,
  0x009f34b3#32, 0x009e84b3#32, 0x01048663#32]

shrincs_block readTopRun := symRun {noAlias := true} readTopCode 0x1594#64 18

theorem readTop_at : CodeAt keygenImage 0x1594#64 readTopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def rightSmallCode : List (BitVec 32) := [
  0x0394de93#32, 0x00c0006f#32]

shrincs_block rightSmallRun := symRun {noAlias := true} rightSmallCode 0x15dc#64 2

theorem rightSmall_at : CodeAt keygenImage 0x15dc#64 rightSmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def rightLargeCode : List (BitVec 32) := [
  0xff9f3e93#32, 0x001ece93#32]

shrincs_block rightLargeRun := symRun {noAlias := true} rightLargeCode 0x15e4#64 2

theorem rightLarge_at : CodeAt keygenImage 0x15e4#64 rightLargeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 8 ordinary cycles. -/
def adjustFirstCode : List (BitVec 32) := [
  0x02ffffb3#32, 0xf7af8913#32, 0x00193913#32, 0x01d97eb3#32, 0x41d0093b#32]

shrincs_block adjustFirstRun := symRun {noAlias := true} adjustFirstCode 0x15ec#64 5

theorem adjustFirst_at : CodeAt keygenImage 0x15ec#64 adjustFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def packFirstCode : List (BitVec 32) := [
  0x01f96fb3#32, 0x00797913#32, 0x012f0933#32, 0x01e93f33#32, 0x01e484b3#32,
  0x0394df13#32, 0x01ef8f33#32, 0x0114ffb3#32, 0x039f1993#32, 0x01f9efb3#32]

shrincs_block packFirstRun := symRun {noAlias := true} packFirstCode 0x1600#64 10

theorem packFirst_at : CodeAt keygenImage 0x1600#64 packFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 22 ordinary cycles. -/
def readBottomCode : List (BitVec 32) := [
  0x020e1e13#32, 0x020e5993#32, 0x007f5e13#32, 0x027e1e13#32, 0x019fdf13#32,
  0x01ee6f33#32, 0x02ff5e33#32, 0x02095f93#32, 0x02049493#32, 0x01f4efb3#32,
  0x02091913#32, 0x010ff4b3#32, 0x01396933#32, 0x003e1f93#32, 0x41c909b3#32,
  0x01f98fb3#32, 0x012fb933#32, 0x012484b3#32, 0xed0490e3#32]

shrincs_block readBottomRun := symRun {noAlias := true} readBottomCode 0x1628#64 19

theorem readBottom_at : CodeAt keygenImage 0x1628#64 readBottomCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def leftLargeCode : List (BitVec 32) := [
  0xff9fb913#32, 0x00194913#32, 0xeb9ff06f#32]

shrincs_block leftLargeRun := symRun {noAlias := true} leftLargeCode 0x1674#64 3

theorem leftLarge_at : CodeAt keygenImage 0x1674#64 leftLargeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def leftSmallCode : List (BitVec 32) := [
  0x0394d913#32]

shrincs_block leftSmallRun := symRun {noAlias := true} leftSmallCode 0x1530#64 1

theorem leftSmall_at : CodeAt keygenImage 0x1530#64 leftSmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 10 ordinary cycles. -/
def adjustLastCode : List (BitVec 32) := [
  0x01d383b3#32, 0x02ff7eb3#32, 0xf7ae8f13#32, 0x001f3f13#32, 0x012f7f33#32,
  0x01ee0e33#32, 0x41e00f33#32]

shrincs_block adjustLastRun := symRun {noAlias := true} adjustLastCode 0x1534#64 7

theorem adjustLast_at : CodeAt keygenImage 0x1534#64 adjustLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def packLastCode : List (BitVec 32) := [
  0x01df6933#32, 0x007f7e93#32, 0x01df8eb3#32, 0x01febf33#32, 0x01e48f33#32,
  0x039f5f93#32, 0x01f90fb3#32, 0xfff68493#32, 0x009f7f33#32, 0x039f9493#32,
  0x01e4ef33#32]

shrincs_block packLastRun := symRun {noAlias := true} packLastCode 0x1550#64 11

theorem packLast_at : CodeAt keygenImage 0x1550#64 packLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def putQuotCode : List (BitVec 32) := [
  0x02039393#32, 0x007e63b3#32, 0x00733023#32, 0xff830313#32, 0x007fd393#32,
  0xf6e304e3#32]

shrincs_block putQuotRun := symRun {noAlias := true} putQuotCode 0x157c#64 6

theorem putQuot_at : CodeAt keygenImage 0x157c#64 putQuotCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open S2769 (P_F)

namespace Field

def spanMask : Word := (18446744073709551615#64 <<< 32) >>> 7

structure Constants (s : MachineState) : Prop where
  radix : s.getReg .x15 = 135#64
  low : s.getReg .x16 = mask57
  mid : s.getReg .x17 = spanMask
  shift : s.getReg .x13 = 1#64 <<< 57

def changing : List Reg := [.x7,.x9,.x18,.x19,.x28,.x29,.x30,.x31]
structure Same (s u : MachineState) : Prop where
  regs : RegsPreserved changing s u
  mem : u.mem = s.mem

theorem Same.trans {s u v : MachineState} (h : Same s u) (k : Same u v) : Same s v :=
  ⟨fun r hr => (k.regs r hr).trans (h.regs r hr),k.mem.trans h.mem⟩

theorem Same.constants {s u : MachineState} (h : Same s u) (z : Constants s) : Constants u :=
  ⟨(h.regs _ (by decide)).trans z.radix,(h.regs _ (by decide)).trans z.low,
    (h.regs _ (by decide)).trans z.mid,(h.regs _ (by decide)).trans z.shift⟩

structure WordIn (s : MachineState) (x : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x1594
  consts : Constants s
  valid : accessValid (s.getReg .x6) 8 = true
  word : s.getMem (s.getReg .x6) = w
  lo : s.getReg .x29 = lo64 x
  mid : s.getReg .x30 = hi64 x
  hi : s.getReg .x7 = highBit x

def firstNum (x : ℕ) (w : Word) := x*2^32 + (w >>> 32).toNat
def firstPC (n : ℕ) : Word := if hi64 (rough n) = mask57 then 0x15e4 else 0x15dc
structure RoughFirst (s : MachineState) (n : ℕ) (w : Word) : Prop where
  pc : s.pc = firstPC n
  word : s.getReg .x28 = w
  input : (s.getReg .x31).toNat = n / 2^121
  q : (s.getReg .x7).toNat = shiftQ n
  lo : s.getReg .x30 = lo64 (rough n)
  mid : s.getReg .x9 = hi64 (rough n)

theorem upper_data (w : Word) : (w >>> 32).toNat < 2^32 := by
  have := w.isLt
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];omega

theorem rough_first {s : MachineState} {x : ℕ} {w : Word} (hx : x < P_F) (h : WordIn s x w) :
    ∃ u, Steps keygenImage s 18 21 u ∧ Same s u ∧ RoughFirst u (firstNum x w) w := by
  have ho : readTopRun.res.obligs s := by
    simp only [Result.obligs,readTopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0:Word) by rfl,add_zero,h.valid]
  have hu := symRun_sound readTopRun readTop_at s h.pc ho
  let u := readTopRun.res.toState s
  have hv : Same s u := by
    refine ⟨?_,rfl⟩
    intro r hr
    cases r <;> simp [changing] at hr <;> rfl
  let n := firstNum x w
  have hd := upper_data w
  have hq : (u.getReg .x31).toNat = n / 2^121 := by
    simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,BinOp.eval,h.mid,h.hi]
    unfold n;rw [firstNum,shift32_high _ _ hd]
    exact highIn_eq hx
  have eq : u.getReg .x7 = rv64_divu (u.getReg .x31) 135#64 := by
    simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,BinOp.eval,h.consts.radix]
  have hn : (u.getReg .x7).toNat = shiftQ n := by rw [eq];exact (quotient hq).1
  let a := lowIn (s.getReg .x29) (w >>> 32)
  let b := midIn (s.getReg .x29) (s.getReg .x30)
  have ha : a = lo64 (n % 2^121) := by unfold a;rw [h.lo];exact lowIn_eq _ _ hd
  have hb : b = hi64 (n % 2^121) := by unfold b;rw [h.lo,h.mid];exact midIn_eq _ _ hd
  have hl : u.getReg .x30 = a + (((u.getReg .x7) <<< 3) - u.getReg .x7) := by
    simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,BinOp.eval,show 0#64 = (0:Word) by rfl,h.word]
    rfl
  have hm : u.getReg .x9 = b + borrow (u.getReg .x30) a := by
    simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,BinOp.eval,show 0#64 = (0:Word) by rfl,h.word,borrow]
    rfl
  have ht := rough_words (n:=n) (half_size hx hd) hn
  rw [hl,ha,hb] at hm
  rw [ha] at hl
  have em := hm.trans ht.2
  refine ⟨u,hu,hv,?_,?_,hq,hn,hl.trans ht.1,em⟩
  · have ep : u.pc = if u.getReg .x9 = s.getReg .x16 then 0x15e4 else 0x15dc := by
      simp only [u,Result.toState,SymState.toState_pc,SymState.toState_getReg,
        readTopRun.res,RegFile.get,E.eval,CmpOp.eval,beq_iff_eq]
      rfl
    rw [ep,em,h.consts.low];rfl
  · simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,show 0#64 = (0:Word) by rfl,h.word]

structure FlagFirst (s : MachineState) (n : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x15ec
  word : s.getReg .x28 = w
  input : (s.getReg .x31).toNat = n / 2^121
  q : (s.getReg .x7).toNat = shiftQ n
  lo : s.getReg .x30 = lo64 (rough n)
  mid : s.getReg .x9 = hi64 (rough n)
  test : s.getReg .x29 = flag (rough n)

theorem flag_first {s : MachineState} {n : ℕ} {w : Word} (hn : n < P_F*2^32)
    (h : RoughFirst s n w) :
    ∃ u, Steps keygenImage s 2 2 u ∧ Same s u ∧ FlagFirst u n w := by
  have hx : rough n < 2^122 := by have := (rough_size hn).2.1;omega
  by_cases hh : hi64 (rough n) = mask57
  · have hu := symRun_sound rightLargeRun rightLarge_at s (h.pc.trans (if_pos hh)) (by trivial)
    refine ⟨_,hu,⟨?_,rfl⟩,rfl,h.word,h.input,h.q,h.lo,h.mid,?_⟩
    · intro r hr;cases r <;> simp [changing] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,rightLargeRun.res,RegFile.get,
        E.eval,BinOp.eval,h.lo]
      exact large_flag hx hh
  · have hu := symRun_sound rightSmallRun rightSmall_at s (h.pc.trans (if_neg hh)) (by trivial)
    refine ⟨_,hu,⟨?_,rfl⟩,rfl,h.word,h.input,h.q,h.lo,h.mid,?_⟩
    · intro r hr;cases r <;> simp [changing] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,rightSmallRun.res,RegFile.get,
        E.eval,BinOp.eval,h.mid]
      exact small_flag hx hh

structure AdjustFirst (s : MachineState) (n : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x1600
  word : s.getReg .x28 = w
  r : (s.getReg .x31).toNat = shiftR n
  q : (s.getReg .x7).toNat = shiftQ n
  lo : s.getReg .x30 = lo64 (rough n)
  mid : s.getReg .x9 = hi64 (rough n)
  bump : s.getReg .x29 = BitVec.ofNat 64 (fixup n)
  neg : s.getReg .x18 = 0#64 - BitVec.ofNat 64 (fixup n)

theorem adjust_first {s : MachineState} {n : ℕ} {w : Word}
    (z : Constants s) (h : FlagFirst s n w) :
    ∃ u, Steps keygenImage s 5 8 u ∧ Same s u ∧ AdjustFirst u n w := by
  let u := adjustFirstRun.res.toState s
  have he : u.getReg .x31 = rv64_remu (s.getReg .x31) 135#64 := by
    simp only [u,Result.toState,SymState.toState_getReg,adjustFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,z.radix]
  have hr := (congrArg BitVec.toNat he).trans (quotient h.input).2
  have hb : u.getReg .x29 = BitVec.ofNat 64 (fixup n) := by
    rw [← bump_eq hr]
    simp only [u,Result.toState,SymState.toState_getReg,adjustFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,h.test]
    rfl
  refine ⟨u,symRun_sound adjustFirstRun adjustFirst_at s h.pc (by trivial),⟨?_,rfl⟩,
    rfl,h.word,hr,h.q,h.lo,h.mid,hb,?_⟩
  · intro r hr';cases r <;> simp [changing] at hr' <;> rfl
  · have heq : u.getReg .x18 = BinOp.eval (.w .sub) 0#64 (u.getReg .x29) := rfl
    rw [heq,hb]
    rcases fix_cases n with h1|h1 <;> rw [h1] <;> decide
end Field

open S2769 (P_F)
namespace Field

theorem attach_low (b c : Word) : attach b c <<< 32 = b <<< 32 := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [attach,mask57,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_or,BitVec.getLsbD_and,
    BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
  simp [show i-32<57 by omega,show i-32<64 by omega]

theorem attach_high (b c : Word) :
    ((c <<< 57) ||| (b &&& spanMask)) >>> 25 = attach b c >>> 25 := by
  have he : spanMask = mask57 &&& (BitVec.allOnes 64 <<< 25) := by decide
  rw [attach,he,← BitVec.and_assoc,BitVec.ushiftRight_or_distrib,BitVec.ushiftRight_or_distrib]
  congr 1
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_allOnes]
  by_cases h : 25+i < 64
  · simp [h,hi]
  · simp [h,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

structure FirstDone (s : MachineState) (n : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x1628
  word : s.getReg .x28 = w
  q : (s.getReg .x7 + s.getReg .x29).toNat = n/P_F
  lo : s.getReg .x18 = lo64 (n%P_F)
  midLow : s.getReg .x9 <<< 32 = hi64 (n%P_F) <<< 32
  midHigh : s.getReg .x31 >>> 25 = hi64 (n%P_F) >>> 25
  hi : s.getReg .x30 >>> 7 = highBit (n%P_F)

theorem pack_first {s : MachineState} {n : ℕ} {w : Word} (hn : n < P_F*2^32)
    (z : Constants s) (h : AdjustFirst s n w) :
    ∃ u, Steps keygenImage s 10 10 u ∧ Same s u ∧ FirstDone u n w := by
  let u := packFirstRun.res.toState s
  have hp := correct hn h.r h.q
  dsimp only at hp
  rw [bump_eq h.r] at hp
  have hl : u.getReg .x18 = lo64 (rough n) + ((0#64 - BitVec.ofNat 64 (fixup n)) &&& 7#64) := by
    simp only [u,Result.toState,SymState.toState_getReg,packFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,h.lo,h.neg]
  have hm : u.getReg .x9 = hi64 (rough n) + borrow (u.getReg .x18) (lo64 (rough n)) := by
    simp only [u,Result.toState,SymState.toState_getReg,packFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,h.lo,h.mid,borrow]
  have ht : u.getReg .x30 = upperWord (s.getReg .x31) (BitVec.ofNat 64 (fixup n)) (u.getReg .x9) := by
    simp only [u,Result.toState,SymState.toState_getReg,packFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,upperWord,h.neg]
    rfl
  have ha : u.getReg .x31 = ((u.getReg .x30) <<< 57) ||| (u.getReg .x9 &&& spanMask) := by
    simp only [u,Result.toState,SymState.toState_getReg,packFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,z.mid]
    rfl
  have hmid : attach (u.getReg .x9) (u.getReg .x30) = hi64 (n%P_F) := by
    rw [ht,hm,hl];exact hp.2.1
  refine ⟨u,symRun_sound packFirstRun packFirst_at s h.pc (by trivial),⟨?_,rfl⟩,rfl,h.word,
    ?_,hl.trans hp.1,?_,?_,?_⟩
  · intro r hr;cases r <;> simp [changing] at hr <;> rfl
  · change (s.getReg .x7 + s.getReg .x29).toNat = _
    rw [h.bump];exact hp.2.2.2
  · rw [← hmid,attach_low]
  · rw [ha,attach_high,hmid]
  · rw [ht,hm,hl];exact hp.2.2.1

theorem first_half {s : MachineState} {x : ℕ} {w : Word} (hx : x < P_F) (h : WordIn s x w) :
    ∃ u, Steps keygenImage s 35 41 u ∧ Same s u ∧ FirstDone u (firstNum x w) w := by
  have hn : firstNum x w < P_F*2^32 := half_size hx (upper_data w)
  obtain ⟨a,ha,ma,ca⟩ := rough_first hx h
  obtain ⟨b,hb,mb,cb⟩ := flag_first hn ca
  obtain ⟨c,hc,mc,cc⟩ := adjust_first ((ma.trans mb).constants h.consts) cb
  have hm := (ma.trans mb).trans mc
  obtain ⟨u,hu,mu,cu⟩ := pack_first hn (hm.constants h.consts) cc
  exact ⟨_,((ha.trans hb).trans hc).trans hu,hm.trans mu,cu⟩

end Field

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

open S2769 (P_F)
namespace Field

def bottomDigit (w : Word) := (w <<< 32) >>> 32
def secondNum (n : ℕ) (w : Word) := n%P_F*2^32 + (bottomDigit w).toNat

theorem bottom_data (w : Word) : (bottomDigit w).toNat < 2^32 := upper_data _
theorem second_size (n : ℕ) (w : Word) : secondNum n w < P_F*2^32 :=
  half_size (Nat.mod_lt n (by decide)) (bottom_data w)

def secondPC (m : ℕ) : Word := if hi64 (rough m) = mask57 then 0x1674 else 0x1530
structure RoughSecond (s : MachineState) (n m : ℕ) : Prop where
  pc : s.pc = secondPC m
  prior : (s.getReg .x7 + s.getReg .x29).toNat = n/P_F
  input : (s.getReg .x30).toNat = m / 2^121
  q : (s.getReg .x28).toNat = shiftQ m
  lo : s.getReg .x31 = lo64 (rough m)
  mid : s.getReg .x9 = hi64 (rough m)

theorem rough_second {s : MachineState} {n : ℕ} {w : Word} (z : Constants s) (h : FirstDone s n w) :
    ∃ u, Steps keygenImage s 19 22 u ∧ Same s u ∧ RoughSecond u n (secondNum n w) := by
  have hu := symRun_sound readBottomRun readBottom_at s h.pc (by trivial)
  let u := readBottomRun.res.toState s
  have hv : Same s u := by
    refine ⟨?_,rfl⟩
    intro r hr;cases r <;> simp [changing] at hr <;> rfl
  let m := secondNum n w
  have hd := bottom_data w
  have hq : (u.getReg .x30).toNat = m / 2^121 := by
    change (((s.getReg .x30 >>> 7) <<< 39) ||| (s.getReg .x31 >>> 25)).toNat = _
    rw [h.hi,h.midHigh]
    unfold m;rw [secondNum,shift32_high _ _ hd]
    exact highIn_eq (Nat.mod_lt _ (by decide))
  have eq : u.getReg .x28 = rv64_divu (u.getReg .x30) 135#64 := by
    simp only [u,Result.toState,SymState.toState_getReg,readBottomRun.res,RegFile.get,
      E.eval,BinOp.eval,z.radix]
  have hn : (u.getReg .x28).toNat = shiftQ m := by rw [eq];exact (quotient hq).1
  let a := lowIn (s.getReg .x18) (bottomDigit w)
  let b := midInAlt (s.getReg .x18) (s.getReg .x9)
  have ha : a = lo64 (m % 2^121) := by unfold a;rw [h.lo];exact lowIn_eq _ _ hd
  have hb : b = hi64 (m % 2^121) := by
    unfold b midInAlt;rw [h.lo,h.midLow,← midInAlt,mid_alt];exact midIn_eq _ _ hd
  have hl : u.getReg .x31 = a + (((u.getReg .x28) <<< 3) - u.getReg .x28) := by
    rw [← order_seven]
    simp only [u,Result.toState,SymState.toState_getReg,readBottomRun.res,RegFile.get,
      E.eval,BinOp.eval,h.word]
    rfl
  have hm : u.getReg .x9 = b + borrow (u.getReg .x31) a := by
    simp only [u,Result.toState,SymState.toState_getReg,readBottomRun.res,RegFile.get,
      E.eval,BinOp.eval,h.word,z.low,borrow]
    rfl
  have ht := rough_words (n:=m) (second_size n w) hn
  rw [hl,ha,hb] at hm
  rw [ha] at hl
  have em := hm.trans ht.2
  refine ⟨u,hu,hv,?_,h.q,hq,hn,hl.trans ht.1,em⟩
  have ep : u.pc = if u.getReg .x9 ≠ s.getReg .x16 then 0x1530 else 0x1674 := by
    simp only [u,Result.toState,SymState.toState_pc,SymState.toState_getReg,
      readBottomRun.res,RegFile.get,E.eval,CmpOp.eval,bne_iff_ne]
    rfl
  rw [ep,em,z.low,ite_not];rfl

structure FlagSecond (s : MachineState) (n m : ℕ) : Prop where
  pc : s.pc = 0x1534
  prior : (s.getReg .x7 + s.getReg .x29).toNat = n/P_F
  input : (s.getReg .x30).toNat = m / 2^121
  q : (s.getReg .x28).toNat = shiftQ m
  lo : s.getReg .x31 = lo64 (rough m)
  mid : s.getReg .x9 = hi64 (rough m)
  test : s.getReg .x18 = flag (rough m)

theorem flag_second {s : MachineState} {n m : ℕ} (hn : m < P_F*2^32)
    (h : RoughSecond s n m) :
    ∃ u k, k ≤ 3 ∧ Steps keygenImage s k k u ∧ Same s u ∧ FlagSecond u n m := by
  have hx : rough m < 2^122 := by have := (rough_size hn).2.1;omega
  by_cases hh : hi64 (rough m) = mask57
  · have hu := symRun_sound leftLargeRun leftLarge_at s (h.pc.trans (if_pos hh)) (by trivial)
    refine ⟨_,3,by decide,hu,⟨?_,rfl⟩,rfl,h.prior,h.input,h.q,h.lo,h.mid,?_⟩
    · intro r hr;cases r <;> simp [changing] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,leftLargeRun.res,RegFile.get,
        E.eval,BinOp.eval,h.lo]
      exact large_flag hx hh
  · have hu := symRun_sound leftSmallRun leftSmall_at s (h.pc.trans (if_neg hh)) (by trivial)
    refine ⟨_,1,by decide,hu,⟨?_,rfl⟩,rfl,h.prior,h.input,h.q,h.lo,h.mid,?_⟩
    · intro r hr;cases r <;> simp [changing] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,leftSmallRun.res,RegFile.get,
        E.eval,BinOp.eval,h.mid]
      exact small_flag hx hh


structure SecondDone (s : MachineState) (n m : ℕ) : Prop where
  pc : s.pc = 0x157c
  upperQ : (s.getReg .x7).toNat = n/P_F
  lowerQ : (s.getReg .x28).toNat = m/P_F
  lo : s.getReg .x29 = lo64 (m%P_F)
  mid : s.getReg .x30 = hi64 (m%P_F)
  hi : s.getReg .x31 >>> 7 = highBit (m%P_F)

theorem pack_second {s : MachineState} {n m : ℕ} (hm : m < P_F*2^32)
    (z : Constants s) (h : FlagSecond s n m) :
    ∃ u, Steps keygenImage s 18 21 u ∧ Same s u ∧ SecondDone u n m := by
  let v := adjustLastRun.res.toState s
  let u := packLastRun.res.toState v
  have hv := symRun_sound adjustLastRun adjustLast_at s h.pc (by trivial)
  have hu := symRun_sound packLastRun packLast_at v rfl (by trivial)
  have hs : Same s v := by
    refine ⟨?_,rfl⟩
    intro r hr;cases r <;> simp [changing] at hr <;> rfl
  have he : v.getReg .x29 = rv64_remu (s.getReg .x30) 135#64 := by
    simp only [v,Result.toState,SymState.toState_getReg,adjustLastRun.res,RegFile.get,
      E.eval,BinOp.eval,z.radix]
  have hr := (congrArg BitVec.toNat he).trans (quotient h.input).2
  let b := bumpFlag (v.getReg .x29) (flag (rough m))
  have hq : v.getReg .x28 = s.getReg .x28 + b := by
    unfold b
    simp only [v,Result.toState,SymState.toState_getReg,adjustLastRun.res,RegFile.get,
      E.eval,BinOp.eval,h.test]
    rfl
  have hn : v.getReg .x30 = 0#64 - b := by
    unfold b
    simp only [v,Result.toState,SymState.toState_getReg,adjustLastRun.res,RegFile.get,
      E.eval,BinOp.eval,h.test]
    rfl
  have hp := correct hm hr h.q
  dsimp only at hp
  have hva : v.getReg .x31 = lo64 (rough m) := h.lo
  have hvb : v.getReg .x9 = hi64 (rough m) := h.mid
  have hl : u.getReg .x29 = lo64 (rough m) + ((0#64 - b) &&& 7#64) := by
    simp only [u,Result.toState,SymState.toState_getReg,packLastRun.res,RegFile.get,
      E.eval,BinOp.eval,hva,hn]
  let c := hi64 (rough m) + borrow (u.getReg .x29) (lo64 (rough m))
  have ht : u.getReg .x31 = upperWord (v.getReg .x29) b c := by
    simp only [c,u,Result.toState,SymState.toState_getReg,packLastRun.res,RegFile.get,
      E.eval,BinOp.eval,upperWord,hn,hva,hvb,borrow]
    rfl
  have ha : u.getReg .x30 = attach c (u.getReg .x31) := by
    have hd := (hs.constants z).shift
    simp only [c,u,Result.toState,SymState.toState_getReg,packLastRun.res,RegFile.get,
      E.eval,BinOp.eval,hva,hvb,hd,borrow,attach]
    rfl
  refine ⟨u,hv.trans hu,hs.trans ⟨?_,rfl⟩,rfl,h.prior,?_,hl.trans hp.1,?_,?_⟩
  · intro r hreg;cases r <;> simp [changing] at hreg <;> rfl
  · change (v.getReg .x28).toNat = _
    rw [hq];exact hp.2.2.2
  · rw [ha,ht];unfold c;rw [hl];exact hp.2.1
  · rw [ht];unfold c;rw [hl];exact hp.2.2.1

end Field

open S2769 (P_F)
open VerifyInput (limbAt chunk chunk_div chunk_next)
namespace Field

def fullNum (x : ℕ) (w : Word) := x*2^64 + w.toNat
theorem two_halves {x : ℕ} {w : Word} {q₀ q₁ : Word} (hx : x < P_F)
    (h₁ : q₁.toNat = firstNum x w/P_F) (h₀ : q₀.toNat = secondNum (firstNum x w) w/P_F) :
    q₀ ||| (q₁ <<< 32) = lo64 (fullNum x w / P_F) ∧
      secondNum (firstNum x w) w % P_F = fullNum x w % P_F := by
  have hb : (bottomDigit w).toNat = w.toNat%2^32 := bv_shl_shr_toNat w 32 (by decide)
  have ha : firstNum x w < P_F*2^32 := half_size hx (upper_data w)
  have hc := second_size (firstNum x w) w
  have hs : q₀.toNat < 2^32 := by rw [h₀,Nat.div_lt_iff_lt_mul (by decide),Nat.mul_comm];exact hc
  have hu : q₁.toNat < 2^32 := by rw [h₁,Nat.div_lt_iff_lt_mul (by decide),Nat.mul_comm];exact ha
  have e : fullNum x w = (firstNum x w / P_F)*2^32 * P_F + secondNum (firstNum x w) w := by
    rw [secondNum,hb,fullNum,firstNum,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    unfold P_F;omega
  rw [BitVec.toNat_eq,concatenate _ _ 32 32 rfl hs,Nat.mod_eq_of_lt hu,h₀,h₁,lo_nat,e]
  unfold P_F at *
  omega

theorem limb_step (n i : ℕ) :
    let y := fullNum (chunk n (i+1)%P_F) (limbAt n i)
    lo64 (y / P_F) = limbAt (n/P_F) i ∧ y % P_F = chunk n i % P_F := by
  dsimp only
  rw [fullNum,chunk_next,limbAt,lo_nat,Nat.mul_comm (_ % P_F) (2^64),Nat.add_comm,
    ← Nat.mod_mul,Nat.mul_comm (2^64) P_F,limbAt,chunk_div,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_mul_right P_F (2^64))]
  exact ⟨by rw [BitVec.toNat_eq,lo_nat,lo_nat,Nat.mod_mod],rfl⟩

def touched := Reg.x6 :: changing
structure WordOut (s u : MachineState) (x : ℕ) (w : Word) : Prop where
  pc : u.pc = if u.getReg .x6 = s.getReg .x14 then 0x14f8 else 0x1594
  cursor : u.getReg .x6 = s.getReg .x6 + 18446744073709551608#64
  regs : RegsPreserved touched s u
  lo : u.getReg .x29 = lo64 (fullNum x w % P_F)
  mid : u.getReg .x30 = hi64 (fullNum x w % P_F)
  hi : u.getReg .x7 = highBit (fullNum x w % P_F)
  mem : ∀ a, u.getMem a = if a = s.getReg .x6 then lo64 (fullNum x w / P_F) else s.getMem a

theorem run_word {s : MachineState} {x : ℕ} {w : Word} (hx : x < P_F) (h : WordIn s x w) :
    ∃ u k c, k ≤ 81 ∧ c ≤ 93 ∧ Steps keygenImage s k c u ∧ WordOut s u x w := by
  obtain ⟨a,ha,ma,ca⟩ := first_half hx h
  obtain ⟨b,hb,mb,cb⟩ := rough_second (ma.constants h.consts) ca
  have hn := second_size (firstNum x w) w
  obtain ⟨d,k,hk,hd,md,cd⟩ := flag_second hn cb
  have mm := (ma.trans mb).trans md
  obtain ⟨v,hv,mv,cv⟩ := pack_second hn (mm.constants h.consts) cd
  have m := mm.trans mv
  have h6 := m.regs .x6 (by decide)
  have h14 := m.regs .x14 (by decide)
  have ho : putQuotRun.res.obligs v := by
    simp only [Result.obligs,putQuotRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0:Word) by rfl,add_zero,h6,h.valid]
  let u := putQuotRun.res.toState v
  have hu : Steps keygenImage v 6 6 u := symRun_sound putQuotRun putQuot_at v cv.pc ho
  obtain ⟨hq,hr⟩ := two_halves hx cv.upperQ cv.lowerQ
  have gr : RegsPreserved touched v u := by
    intro r hr';cases r <;> simp [touched,changing] at hr' <;> rfl
  refine ⟨u,_,_,?_,?_,(((ha.trans hb).trans hd).trans hv).trans hu,
    ?_,?_,m.regs.trans gr (fun _ p => List.mem_cons_of_mem _ p) (fun _ p => p),?_,?_,?_,?_⟩
  · omega
  · omega
  · simp only [u,Result.toState,SymState.toState_pc,SymState.toState_getReg,
      putQuotRun.res,RegFile.get,E.eval,CmpOp.eval,beq_iff_eq,h14]
    rfl
  · change v.getReg .x6 + _ = _
    rw [h6];rfl
  · rw [← hr];exact cv.lo
  · rw [← hr];exact cv.mid
  · rw [← hr];exact cv.hi
  · intro p
    have hm : v.getMem p = s.getMem p := by unfold MachineState.getMem;rw [m.mem]
    simp only [u,Result.toState,SymState.toState_getMem,putQuotRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,show 0#64 = (0:Word) by rfl,add_zero,h6,hm,← hq]
    rfl

end Field

open S2769 (P_F)
open VerifyInput (limbAt chunk)
namespace Field

def ptr (i : ℕ) := cell 16776176 i
theorem ptr_step (i : ℕ) : ptr (i+1) = cell seedBase i := by
  rw [ptr,cell,cell,seedBase,show (16776176:Word) = BitVec.ofNat 64 16776176 by rfl,
    show (16776184:Word) = BitVec.ofNat 64 16776184 by rfl,bv_ofNat_add,bv_ofNat_add,
    show 16776176 + 8*(i+1) = 16776184+8*i by omega]

theorem ptr_eq {i : ℕ} (hi : i ≤ 52) : ptr i = 16776176 ↔ i = 0 := by
  rw [ptr,BitVec.toNat_eq,cell_nat (show room 16776176 52 by unfold room;decide) hi,
    show (16776176:Word).toNat = 16776176 by rfl];omega

structure Divide (s : MachineState) (n i : ℕ) : Prop where
  pc : s.pc = if i = 0 then 0x14f8 else 0x1594
  consts : Constants s
  base : s.getReg .x14 = 16776176
  cursor : s.getReg .x6 = ptr i
  lo : s.getReg .x29 = lo64 (chunk n i % P_F)
  mid : s.getReg .x30 = hi64 (chunk n i % P_F)
  hi : s.getReg .x7 = highBit (chunk n i % P_F)

def vec (s : MachineState) (n i : ℕ) :=
  ∀ j, j < i → s.getMem (cell seedBase j) = limbAt n j
def outside (i : ℕ) (a : Word) := a.toNat < 16776184 ∨ 16776184+8*i ≤ a.toNat
def keep (s u : MachineState) (i : ℕ) := ∀ a, outside i a → u.getMem a = s.getMem a

theorem descend {s : MachineState} {n i : ℕ} (hi : i < 52)
    (h : Divide s n (i+1)) (hw : s.getMem (cell seedBase i) = limbAt n i) :
    ∃ u k c, k ≤ 81 ∧ c ≤ 93 ∧ Steps keygenImage s k c u ∧ Divide u n i ∧
      RegsPreserved touched s u ∧ ∀ a, u.getMem a =
        if a = cell seedBase i then limbAt (n/P_F) i else s.getMem a := by
  have hp := h.cursor.trans (ptr_step i)
  have w : WordIn s (chunk n (i+1)%P_F) (limbAt n i) :=
    ⟨h.pc.trans (if_neg i.succ_ne_zero),h.consts,by rw [hp];exact cell_valid seed_room (by omega),
      by rw [hp,hw],h.lo,h.mid,h.hi⟩
  obtain ⟨u,k,c,hk,hc,hs,hu⟩ := run_word (Nat.mod_lt _ (by decide)) w
  obtain ⟨hq,hr⟩ := limb_step n i
  have h6 : u.getReg .x6 = ptr i := by rw [hu.cursor,h.cursor];exact cell_prev _ _
  have g := hu.regs
  refine ⟨u,k,c,hk,hc,hs,⟨?_,⟨(g _ (by decide)).trans h.consts.radix,
    (g _ (by decide)).trans h.consts.low,(g _ (by decide)).trans h.consts.mid,
    (g _ (by decide)).trans h.consts.shift⟩,(g _ (by decide)).trans h.base,h6,?_,?_,?_⟩,g,?_⟩
  · simp only [hu.pc,h6,h.base,ptr_eq (i:=i) (by omega)]
  · rw [hu.lo,hr]
  · rw [hu.mid,hr]
  · rw [hu.hi,hr]
  · intro a;rw [hu.mem,hp,hq]

theorem divide {n : ℕ} (i : ℕ) (hi : i ≤ 52) {s : MachineState}
    (h : Divide s n i) (hx : vec s n i) :
    ∃ u k c, k ≤ 81*i ∧ c ≤ 93*i ∧ Steps keygenImage s k c u ∧ Divide u n 0 ∧
      RegsPreserved touched s u ∧ vec u (n/P_F) i ∧ keep s u i := by
  induction i generalizing s with
  | zero =>
    exact ⟨s,0,0,le_rfl,le_rfl,.refl _,h,fun _ _ => rfl,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,k,c,hk,hc,hv,cv,gv,mv⟩ := descend hi h (hx i (by omega))
    have hm : vec v n i := by
      intro j hj
      rw [mv,if_neg (cell_ne seed_room (by omega) (by omega) (by omega)),hx _ (by omega)]
    obtain ⟨u,l,d,hl,hd,hu,cu,gu,xu,mu⟩ := ih (by omega) cv hm
    refine ⟨u,k+l,c+d,by omega,by omega,hv.trans hu,cu,
      gv.trans gu (fun _ p => p) (fun _ p => p),?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact xu _ lt
      · rw [mu _ (Or.inr (by rw [seed_addr (by omega)])),mv,if_pos rfl]
    · intro a ha
      unfold outside at ha
      rw [mu a (by unfold outside;omega),mv,if_neg]
      intro he
      rw [he,seed_addr (by omega)] at ha
      omega

end Field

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

/-- 9 instructions, 9 ordinary cycles. -/
def coeffOuterCode : List (BitVec 32) := [
  0x00359313#32, 0x00559e13#32, 0x406e0333#32, 0x00628333#32, 0x01d33023#32,
  0x01e33423#32, 0x00158593#32, 0x00733823#32, 0x16a58463#32]

shrincs_block coeffOuterRun := symRun {noAlias := true} coeffOuterCode 0x14f8#64 9

theorem coeffOuter_at : CodeAt keygenImage 0x14f8#64 coeffOuterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def coeffRoundCode : List (BitVec 32) := [
  0x00000e93#32, 0x00000f13#32, 0x00000393#32, 0x00060313#32, 0x0680006f#32]

shrincs_block coeffRoundRun := symRun {noAlias := true} coeffRoundCode 0x151c#64 5

theorem coeffRound_at : CodeAt keygenImage 0x151c#64 coeffRoundCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open S2769 (grpLeaves grpCalls grpCoefs coefsOf P_F)
open S2795 (joinAns)
open VerifyInput (ValueAt limbAt chunk)

def width (g : ℕ) := 4*grpCalls 3 g
theorem width_le {g : ℕ} (hg : g < 35) : 0 < width g ∧ width g ≤ 52 := by
  have := num_calls hg
  unfold width;omega

def digitPC (g j : ℕ) : Word := if j=grpCoefs 3 g then 0x1680 else 0x151c

structure DigitRegs (s : MachineState) (g j : ℕ) : Prop where
  consts : Field.Constants s
  base : s.getReg .x14 = 16776176
  endAt : s.getReg .x12 = Field.ptr (width g)
  target : s.getReg .x5 = 81448
  count : (s.getReg .x10).toNat = grpCoefs 3 g
  next : s.getReg .x11 = BitVec.ofNat 64 j

structure BufferState (s : MachineState) (seed : Seed) (g : ℕ) (xs : List Leaf) (n j : ℕ) : Prop where
  frame : CoeffFrame s seed g xs
  regs : DigitRegs s g j
  prev : ∀ i, i < j → ValueAt s (coeffPtr i) (n/P_F^i%P_F)
  vec : Field.vec s (n/P_F^j) (width g)

structure DigitsAt (s : MachineState) (seed : Seed) (g : ℕ) (xs : List Leaf) (n j : ℕ)
    : Prop extends BufferState s seed g xs n j where
  pc : s.pc = digitPC g j

theorem coeff_reset {s : MachineState} {seed : Seed} {g : ℕ} {xs : List Leaf} {ys : List Answer}
    (hg : g < 35) (len : xs.length ≤ 412) (hy : ys.length = grpCalls 3 g)
    (h : SeedState seed g xs (grpCalls 3 g) ys s) :
    ∃ u, Steps keygenImage s 17 17 u ∧ DigitsAt u seed g xs (joinAns ys) 0 := by
  have pc := h.pc.trans (if_pos rfl)
  let v := resetCoeffRun.res.toState s
  let u := coeffSetupRun.res.toState v
  have hv := symRun_sound resetCoeffRun resetCoeff_at s pc (by trivial)
  have hne : s.getMem 81440 ≠ 0#64 := by
    intro he;have hj := h.frame.count;rw [he] at hj;exact (num_coefs hg).1.ne hj
  have pv : v.pc = 0x14c0 := by
    simp only [v,Result.toState,SymState.toState_pc,resetCoeffRun.res,
      E.eval,CmpOp.eval,beq_iff_eq]
    change (if s.getMem 81440 = 0#64 then _ else _) = _
    rw [if_neg hne];rfl
  have hu := symRun_sound coeffSetupRun coeffSetup_at v pv (by trivial)
  have hp : u.getReg .x12 = Field.ptr (width g) := by
    have hf : v.getReg .x8 = 16776640 := h.frame.fp
    have hs : v.getReg .x14 = BitVec.ofNat 64 (grpLeaves 3 g) := h.regs.size
    simp only [u,Result.toState,SymState.toState_getReg,coeffSetupRun.res,RegFile.get,
      E.eval,BinOp.eval,hf,hs,width,grpCalls]
    rcases grp_cases hg with e|e <;> rw [e] <;> decide
  refine ⟨u,hv.trans hu,⟨⟨h.frame.move len (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl,
    ⟨⟨rfl,rfl,rfl,h.regs.unit⟩,?_,hp,rfl,h.frame.count,rfl⟩,?_,?_⟩,?_⟩⟩
  · simp only [u,Result.toState,SymState.toState_getReg,coeffSetupRun.res,RegFile.get,
      E.eval,BinOp.eval,show v.getReg .x8 = 16776640 from h.frame.fp];rfl
  · intro i hi;omega
  · rw [pow_zero,Nat.div_one,width,← hy];exact h.buf
  · rw [digitPC,if_neg (num_coefs hg).1.ne];rfl


theorem coeff_mid {i : ℕ} (hi : i < 25) : (coeffPtr i + 8#64).toNat = 81456 + 24*i := by
  rw [BitVec.toNat_add,coeff_addr hi,show (8#64).toNat = 8 by rfl];omega

theorem coeff_high {i : ℕ} (hi : i < 25) : (coeffPtr i + 16#64).toNat = 81464 + 24*i := by
  rw [BitVec.toNat_add,coeff_addr hi,show (16#64).toNat = 16 by rfl];omega

theorem coeff_target {i : ℕ} (hi : i < 25) :
    (81448:Word) + ((BitVec.ofNat 64 i <<< 5) - (BitVec.ofNat 64 i <<< 3)) = coeffPtr i := by
  rw [BitVec.toNat_eq,BitVec.toNat_add,show (81448:Word).toNat = 81448 from rfl,coeff_addr hi,
    BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

structure DigitReady (s : MachineState) (seed : Seed) (g : ℕ) (xs : List Leaf) (n j : ℕ) : Prop where
  frame : CoeffFrame s seed g xs
  regs : DigitRegs s g j
  prev : ∀ i, i < j → ValueAt s (coeffPtr i) (n/P_F^i%P_F)
  vec : Field.vec s (n/P_F^(j+1)) (width g)
  pc : s.pc = 0x14f8
  lo : s.getReg .x29 = lo64 (n/P_F^j%P_F)
  mid : s.getReg .x30 = hi64 (n/P_F^j%P_F)
  hi : s.getReg .x7 = Field.highBit (n/P_F^j%P_F)

theorem extract_digit {s : MachineState} {seed : Seed} {g j n : ℕ} {xs : List Leaf}
    (hg : g < 35) (len : xs.length ≤ 412) (hj : j < grpCoefs 3 g) (hn : n < 2^(64*width g))
    (h : DigitsAt s seed g xs n j) :
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ 4841 ∧ c ≤ 4841 ∧ DigitReady u seed g xs n j := by
  let v := coeffRoundRun.res.toState s
  have hv : Steps keygenImage s 5 5 v :=
    symRun_sound coeffRoundRun coeffRound_at s (h.pc.trans (if_neg hj.ne)) (by trivial)
  have hw := width_le hg
  have he : chunk (n/P_F^j) (width g) % P_F = 0 := by
    rw [chunk,Nat.div_eq_of_lt ((Nat.div_le_self _ _).trans_lt hn),Nat.zero_mod]
  have hr := h.regs
  have hz := hr.consts
  have start : Field.Divide v (n/P_F^j) (width g) :=
    ⟨by rw [if_neg hw.1.ne'];rfl,⟨hz.radix,hz.low,hz.mid,hz.shift⟩,hr.base,hr.endAt,
      by rw [he];rfl,by rw [he];rfl,by rw [he];rfl⟩
  obtain ⟨u,k,c,hk,hc,hu,cu,gu,xu,mu⟩ := Field.divide _ hw.2 start h.vec
  have keep : keepCFrame s u := by
    intro a ha
    exact mu a (by unfold Field.outside;omega)
  have frame := h.frame.move (u:=u) len keep (gu _ (by decide)) (gu _ (by decide))
    (gu _ (by decide)) (gu _ (by decide)) (gu _ (by decide)) (gu _ (by decide))
  have hh : ∀ a : Word, a.toNat < 82048 → u.getMem a = s.getMem a :=
    fun a ha => mu a (Or.inl (by omega))
  refine ⟨u,_,_,hv.trans hu,by omega,by omega,frame,
    ⟨cu.consts,cu.base,(gu _ (by decide)).trans hr.endAt,(gu _ (by decide)).trans hr.target,
      ?_,(gu _ (by decide)).trans hr.next⟩,?_,?_,cu.pc.trans (if_pos rfl),?_,?_,?_⟩
  · rw [gu _ (by decide)];exact hr.count
  · intro i hi
    have hb := (hi.trans hj).trans_le (num_coefs hg).2
    have z := h.prev i hi
    exact ⟨(hh _ (by rw [coeff_addr hb];omega)).trans z.low,
      (hh _ (by rw [coeff_mid hb];omega)).trans z.mid,
      by rw [hh _ (by rw [coeff_high hb];omega),z.high]⟩
  · rw [pow_succ,← Nat.div_div_eq_div_mul];exact xu
  · simpa [chunk] using cu.lo
  · simpa [chunk] using cu.mid
  · simpa [chunk] using cu.hi

open S2769 (grpLeaves grpCalls grpCoefs coefsOf P_F)
open S2795 (joinAns)
open VerifyInput (ValueAt limbAt chunk)

def storeDigit (s : MachineState) (j r : ℕ) (a : Word) :=
  if a = coeffPtr j + 16#64 then Field.highBit r else
  if a = coeffPtr j + 8#64 then hi64 r else
  if a = coeffPtr j then lo64 r else s.getMem a

def emitted (s : MachineState) := coeffOuterRun.res.toState s

theorem digit_store {s : MachineState} {seed : Seed} {g j n : ℕ} {xs : List Leaf}
    (hj : j < 25) (h : DigitReady s seed g xs n j) (a : Word) :
    (emitted s).getMem a = storeDigit s j (n/P_F^j%P_F) a := by
  simp only [emitted,Result.toState,SymState.toState_getMem,coeffOuterRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.regs.target,h.regs.next,h.lo,h.mid,h.hi,storeDigit,
    show 0#64 = (0:Word) by rfl,add_zero]
  rw [← coeff_target hj];rfl

theorem keep_before {s u : MachineState} {j r : ℕ} (hj : j < 25)
    (hs : ∀ a, u.getMem a = storeDigit s j r a) (a : Word)
    (ha : a.toNat < 81448+24*j ∨ 82048 ≤ a.toNat) : u.getMem a = s.getMem a := by
  rw [hs,storeDigit,if_neg (by intro e;rw [e,coeff_high hj] at ha;omega),
    if_neg (by intro e;rw [e,coeff_mid hj] at ha;omega),
    if_neg (by intro e;rw [e,coeff_addr hj] at ha;omega)]

theorem stored_value {s u : MachineState} {j r : ℕ} (hj : j < 25)
    (hr : r < P_F) (hs : ∀ a, u.getMem a = storeDigit s j r a) :
    ValueAt u (coeffPtr j) r := by
  refine ⟨?_,?_,?_⟩
  · rw [hs,storeDigit,if_neg (by rw [BitVec.toNat_eq,coeff_addr hj,coeff_high hj];omega),
      if_neg (by rw [BitVec.toNat_eq,coeff_addr hj,coeff_mid hj];omega),if_pos rfl]
  · rw [hs,storeDigit,if_neg (by rw [BitVec.toNat_eq,coeff_mid hj,coeff_high hj];omega),if_pos rfl]
  · unfold P_F at hr
    rw [hs,storeDigit,if_pos rfl,Field.highBit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem emit_digit {s : MachineState} {seed : Seed} {g j n : ℕ} {xs : List Leaf}
    (hg : g < 35) (len : xs.length ≤ 412) (hj : j < grpCoefs 3 g)
    (h : DigitReady s seed g xs n j) :
    Steps keygenImage s 9 9 (emitted s) ∧ DigitsAt (emitted s) seed g xs n (j+1) := by
  have hb := hj.trans_le (num_coefs hg).2
  have h0 : accessValid (coeffPtr j) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_addr hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have h1 : accessValid (coeffPtr j+8#64) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_mid hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have h2 : accessValid (coeffPtr j+16#64) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_high hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have ho : coeffOuterRun.res.obligs s := by
    simp only [Result.obligs,coeffOuterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.regs.target,h.regs.next,show 0#64 = (0:Word) by rfl,add_zero]
    rw [← coeff_target hb] at h0 h1 h2
    exact ⟨h2,h1,h0⟩
  have hs := digit_store hb h
  have keep := keep_before hb hs
  have hz : keepCFrame s (emitted s) := fun a ha => keep a (by omega)
  have he : s.getReg .x11 + 1#64 = BitVec.ofNat 64 (j+1) := by
    rw [h.regs.next];exact bv_ofNat_add _ _
  have hr := h.regs
  have hc := hr.consts
  refine ⟨symRun_sound coeffOuterRun coeffOuter_at s h.pc ho,
    ⟨⟨h.frame.move len hz rfl rfl rfl rfl rfl rfl,
    ⟨⟨hc.radix,hc.low,hc.mid,hc.shift⟩,hr.base,hr.endAt,hr.target,hr.count,he⟩,?_,?_⟩,?_⟩⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · have ha := lt.trans hb
      have p := h.prev i lt
      exact ⟨(keep _ (by rw [coeff_addr ha];omega)).trans p.low,
        (keep _ (by rw [coeff_mid ha];omega)).trans p.mid,
        by rw [keep _ (by rw [coeff_high ha];omega),p.high]⟩
    · exact stored_value hb (Nat.mod_lt _ (by decide)) hs
  · intro i hi
    have := (width_le hg).2
    rw [keep _ (by rw [seed_addr (by omega)];omega),h.vec i hi]
  · have eq : BitVec.ofNat 64 (j+1) = s.getReg .x10 ↔ j+1 = grpCoefs 3 g := by
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),hr.count]
    simp only [emitted,Result.toState,SymState.toState_pc,coeffOuterRun.res,E.eval,
      BinOp.eval,CmpOp.eval,beq_iff_eq,he,eq,digitPC]
    rfl

open S2769 (grpLeaves grpCalls grpCoefs coefsOf P_F)
open S2795 (joinAns)

theorem all_digits {s : MachineState} {seed : Seed} {g n : ℕ} {xs : List Leaf}
    (hg : g < 35) (len : xs.length ≤ 412) (hn : n < 2^(64*width g))
    (h : DigitsAt s seed g xs n 0) (j : ℕ) (hj : j ≤ grpCoefs 3 g) :
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ j*4850 ∧ c ≤ j*4850 ∧ DigitsAt u seed g xs n j := by
  induction j with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,h⟩
  | succ j ih =>
    obtain ⟨v,k,c,hv,hk,hc,cv⟩ := ih (by omega)
    obtain ⟨w,l,d,hw,hl,hd,cw⟩ := extract_digit hg len hj hn cv
    obtain ⟨hu,cu⟩ := emit_digit hg len hj cw
    exact ⟨_,_,_,(hv.trans hw).trans hu,by omega,by omega,cu⟩

theorem digits_len : ∀ j n, (coefsOf j n).length = j
  | 0,_ => rfl
  | j+1,n => by rw [coefsOf,List.length_cons,digits_len j]

theorem digits_get : ∀ j n i, i < j → (coefsOf j n).getD i 0 = n/P_F^i%P_F
  | j+1,n,0,_ => by simp [coefsOf]
  | j+1,n,i+1,h => by
    rw [coefsOf,List.getD_cons_succ,digits_get j _ i (by omega),
      Nat.div_div_eq_div_mul,← pow_succ']

theorem coeff_end {s : MachineState} {seed : Seed} {g n : ℕ} {xs : List Leaf}
    (hg : g < 35) (h : DigitsAt s seed g xs n (grpCoefs 3 g)) :
    ∃ u, Steps keygenImage s 7 7 u ∧ CoeffDone u seed g xs (coefsOf (grpCoefs 3 g) n) := by
  let u := coeffEndRun.res.toState s
  have z := h.frame
  have ho : coeffEndRun.res.obligs s := by
    simp only [Result.obligs,coeffEndRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,z.sp]
    decide
  have hu := symRun_sound coeffEndRun coeffEnd_at s (h.pc.trans (if_pos rfl)) ho
  refine ⟨u,hu,?_,?_,⟨⟨?_,?_,z.inv,z.stop⟩,z.first,z.endAt⟩,z.stable.same rfl,
    ⟨by rw [digits_len];exact num_coefs hg,by rw [digits_len];exact z.count,?_,?_⟩,
      z.leaves.same rfl⟩
  · simp only [u,Result.toState,SymState.toState_pc,coeffEndRun.res,E.eval,BinOp.eval,z.sp]
    change s.getMem 16776632 &&& ~~~1#64 = _
    rw [z.link];rfl
  · simp only [u,Result.toState,SymState.toState_getReg,coeffEndRun.res,RegFile.get,E.eval,BinOp.eval,z.sp]
    rfl
  · simp only [u,Result.toState,SymState.toState_getReg,coeffEndRun.res,RegFile.get,E.eval,z.sp]
    exact z.old18
  · simp only [u,Result.toState,SymState.toState_getReg,coeffEndRun.res,RegFile.get,E.eval,z.sp]
    exact z.old19
  · intro i hi
    rw [digits_len] at hi
    rw [digits_get _ _ _ hi]
    have p := h.prev i hi
    exact ⟨p.low,p.mid,p.high⟩
  · intro i hi
    rw [digits_len] at hi
    rw [digits_get _ _ _ hi];exact Nat.mod_lt _ (by decide)

theorem after_seeds {s : MachineState} {seed : Seed} {g : ℕ} {xs : List Leaf} {ys : List Answer}
    (hg : g < 35) (len : xs.length ≤ 412) (hy : ys.length = grpCalls 3 g)
    (h : SeedState seed g xs (grpCalls 3 g) ys s) :
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ 121274 ∧ c ≤ 121274 ∧
      CoeffDone u seed g xs (coefsOf (grpCoefs 3 g) (joinAns ys)) := by
  obtain ⟨v,hv,cv⟩ := coeff_reset hg len hy h
  have hn : joinAns ys < 2^(64*width g) := by rw [width,← hy];exact joined_bound ys
  obtain ⟨w,k,c,hw,hk,hc,cw⟩ := all_digits hg len hn cv _ le_rfl
  obtain ⟨u,hu,cu⟩ := coeff_end hg cw
  have := (num_coefs hg).2
  exact ⟨u,_,_,(hv.trans hw).trans hu,by omega,by omega,cu⟩

/-- All PRF answers, including all-zero and maximal strings. The maximum
is 13 calls followed by 25 descending divisions of 52 words each. -/
theorem coeff_spec : CoeffSpec 123408 := by
  intro s seed g xs hg hl h hr hx
  have len : xs.length ≤ 412 := by omega
  obtain ⟨u,k,c,hu,hk,hc,cu⟩ := begin_coefs hg hl h hr hx
  have hs := Within.prefix_steps hu (run_seeds hg len cu) hk hc
  have hp := hs.map (fun ys => coefsOf (grpCoefs 3 g) (joinAns ys))
    (Q:=fun v co => ∃ ys, ys.length = grpCalls 3 g ∧ SeedState seed g xs (grpCalls 3 g) ys v ∧
      co = coefsOf (grpCoefs 3 g) (joinAns ys)) (fun _ ys p => ⟨ys,p.1,p.2,rfl⟩)
  simp only [map_eq_bind_pure_comp] at hp
  refine hp.suffix_steps (e:=121274) (Q:=fun u co => CoeffDone u seed g xs co) ?_
  rintro v _ ⟨ys,hy,hv,rfl⟩
  exact after_seeds hg len hy hv

theorem keygen_of_build_search {b d : ℕ} (hb : BuildSpec b) (hs : SearchSpec d)
    (bound : allLeafCost 123408 b + d + 217 < CYCLE_LIMIT) (sk : SecretKey) :
    Body .keygen sk :=
  keygen_body (leaf_spec coeff_spec hb) hs bound sk

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
