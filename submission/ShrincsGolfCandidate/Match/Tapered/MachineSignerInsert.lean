import ShrincsGolfCandidate.Match.Tapered.MachineAVLSpin

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot Memory
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b4c94Code : List (BitVec 32) := [
  0x001ce8b7#32, 0xd508b883#32, 0x00389293#32, 0x00059337#32,
  0xff030313#32, 0x005302b3#32]
shrincs_block b4c94Run := symRun {noAlias := true} b4c94Code 0x4c94#64 6
theorem b4c94_at : CodeAt signImage 0x4c94#64 b4c94Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4cacCode : List (BitVec 32) := [
  0x0002b283#32]
shrincs_block b4cacRun := symRun {noAlias := true} b4cacCode 0x4cac#64 1
theorem b4cac_at : CodeAt signImage 0x4cac#64 b4cacCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4cb0Code : List (BitVec 32) := [
  0x00889893#32, 0x00a29293#32, 0x02f81813#32, 0x03951513#32,
  0xfff00313#32, 0x03931313#32, 0x00650533#32, 0x03e71313#32,
  0x011368b3#32, 0x0108e833#32, 0x00a86533#32, 0x00556533#32,
  0x00750513#32, 0x00275713#32, 0xf6a43423#32, 0x02869513#32,
  0x00a76533#32, 0xf6a43823#32, 0x0186d693#32, 0x02859513#32,
  0x00d56533#32, 0xf6a43c23#32, 0x0185d593#32, 0x02979513#32,
  0x00b56533#32, 0xf8a43023#32, 0x0177d793#32, 0x02961513#32,
  0x00f56533#32, 0xf8a43423#32, 0x01765613#32, 0xf8c43823#32,
  0xf8043c23#32, 0xfa043023#32, 0xf6840513#32, 0x04000593#32,
  0xf4840613#32, 0x00000293#32]
shrincs_block b4cb0Run := symRun {noAlias := true} b4cb0Code 0x4cb0#64 38
theorem b4cb0_at : CodeAt signImage 0x4cb0#64 b4cb0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4d48Code : List (BitVec 32) := [
  0x00000073#32]
theorem b4d48_at : CodeAt signImage 0x4d48#64 b4d48Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b4d48_fetch (s : MachineState) (h : s.pc = 0x4d48) :
    fetch signImage s = some (.base (.ECALL)) := by
  rw [CodeAt.fetch_at b4d48_at 0 0x00000073#32 rfl s h];rfl

def b4d4cCode : List (BitVec 32) := [
  0xf5043503#32, 0xf4843583#32, 0xf5843603#32, 0x00851513#32,
  0x00855513#32, 0x08700693#32, 0x02d67633#32, 0x03861613#32,
  0x00a66533#32]
shrincs_block b4d4cRun := symRun {noAlias := true} b4d4cCode 0x4d4c#64 9
theorem b4d4c_at : CodeAt signImage 0x4d4c#64 b4d4cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## The parent hash inside signer insert -/

def leftRegs (s : MachineState) : Triple := ⟨s.getReg .x13,s.getReg .x11,0⟩
def rightRegs (s : MachineState) : Triple := ⟨s.getReg .x15,s.getReg .x12,0⟩
def answerRegs (s : MachineState) : Triple := ⟨s.getReg .x11,s.getReg .x10,0⟩
def globals (s : MachineState) (l tr : ℕ) : Prop :=
  s.getMem 1891664 = addr l ∧ s.getMem (addr (364528+8*l)) = addr tr

def clobbers : List Reg := [.x5,.x6,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

structure Args (s : MachineState) (p : Word) (k i salt : ℕ) (left right : Node) : Prop where
  sp : s.getReg .x2 = p
  fp : s.getReg .x8 = cell p 24
  stack : room p 24
  height : (s.getReg .x10).toNat = k
  index : (s.getReg .x16).toNat = i
  nonce : (s.getReg .x14).toNat = salt
  leftChild : (leftRegs s).Holds left
  rightChild : (rightRegs s).Holds right

structure Input (s : MachineState) (p : Word) (l tr k i salt : ℕ) (left right : Node) : Prop
    extends Args s p k i salt left right where
  pc : s.pc = 0x4c94
  global : globals s l tr

structure Loaded (s : MachineState) (p : Word) (l tr k i salt : ℕ) (left right : Node) : Prop
    extends Args s p k i salt left right where
  pc : s.pc = 0x4cb0
  level : (s.getReg .x17).toNat = l
  treeNumber : (s.getReg .x5).toNat = tr

structure Output (s : MachineState) (p : Word) (u : MachineState) (x : Node) : Prop where
  pc : u.pc = 0x4d70
  regs : RegsPreserved clobbers s u
  mem : Search.Stable s u (p.toNat+8) (p.toNat+104)
  node : (answerRegs u).Holds x

theorem fetch_layer {s : MachineState} {p : Word} {l tr k i salt : ℕ} {left right : Node}
    (hl : l < 4) (ht : tr < 2^37) (h : Input s p l tr k i salt left right) :
    ∃ v, Steps signImage s 7 7 v ∧ RegsPreserved clobbers s v ∧ v.mem = s.mem ∧
      Loaded v p l tr k i salt left right := by
  let a := b4c94Run.res.toState s
  have sa : Steps signImage s 6 6 a := symRun_sound b4c94Run b4c94_at s h.pc (by trivial)
  have ra : RegsPreserved clobbers s a := SymState.regsPreserved rfl s _
  have ptr : a.getReg .x5 = addr (364528+8*l) := by
    change (s.getMem 1891664 <<< 3) + 364528#64 = _
    rw [h.global.1,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,addr,BitVec.toNat_ofNat,addr,BitVec.toNat_ofNat]
    change (_ + 364528) % 2^64 = (364528+8*l) % 2^64
    omega
  have ob : b4cacRun.res.obligs a := by
    change accessValid (a.getReg .x5 + 0#64) 8 = true
    rw [BitVec.add_zero,ptr];exact Aligned.valid ⟨by omega,by omega⟩
  let v := b4cacRun.res.toState a
  have sv : Steps signImage a 1 1 v := symRun_sound b4cacRun b4cac_at a rfl ob
  have rv : RegsPreserved clobbers a v := SymState.regsPreserved rfl a _
  refine ⟨v,sa.trans sv,ra.trans rv (by simp) (by simp),rfl,⟨?_,rfl,?_,?_⟩⟩
  · exact ⟨h.sp,h.fp,h.stack,h.height,h.index,h.nonce,h.leftChild,h.rightChild⟩
  · change (s.getMem 1891664).toNat = _
    rw [h.global.1,addr,BitVec.toNat_ofNat];omega
  · change (s.getMem (a.getReg .x5)).toNat = _
    rw [ptr,h.global.2,addr,BitVec.toNat_ofNat];omega
private theorem delta (p : Word) (j : ℕ) (off : Word)
    (he : off = BitVec.ofNat 64 (2^64-192+8*j)) :
    cell p 24 + off = cell p j := by
  rw [he]
  simp only [cell,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem cell_offset (p : Word) (i j : ℕ) (off : Word)
    (he : off = BitVec.ofNat 64 (8*j)) :
    cell p i + off = cell p (i+j) := by
  rw [he]
  simp only [cell,BitVec.add_assoc,← bv_ofNat_add,Nat.mul_add]

private def heightWord (s : MachineState) := s.getReg .x10 - 1#64

private theorem height_value {s : MachineState} {k : ℕ}
    (hk : 0 < k) (he : (s.getReg .x10).toNat = k) : (heightWord s).toNat = k-1 := by
  have hm := (s.getReg .x10).isLt
  rw [heightWord,BitVec.toNat_sub,he,show (1#64).toNat = 1 by rfl]
  have ee : 2^64 - 1 + k = (k-1)+2^64 := by omega
  rw [ee,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem height_shift (s : MachineState) :
    (s.getReg .x10 <<< 57) + 18302628885633695744#64 = heightWord s <<< 57 := by
  rw [heightWord,BitVec.sub_eq_add_neg,BitVec.shiftLeft_add_distrib]
  rfl

def head (s : MachineState) : Word :=
  tag (s.getReg .x16) (heightWord s) (s.getReg .x14) (s.getReg .x5) (s.getReg .x17)

def packet (s : MachineState) : ℕ → Word :=
  Levels.words (head s) (s.getReg .x14 >>> 2) (leftRegs s) (rightRegs s)

theorem packet_value {s : MachineState} {p : Word} {l tr k i salt : ℕ} {left right : Node}
    (hl : l < 4) (ht : tr < 2^37)
    (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024) (hn : salt < 2^42)
    (h : Loaded s p l tr k i salt left right) :
    S2795.Wire.packWords 8 (packet s) = HT.parent l tr i (k-1) salt (left,right) := by
  unfold packet HT.parent
  apply pair_block h.leftChild h.rightChild
  · rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,h.nonce]
    omega
  · exact parent_header hl ht hi (by omega) h.index
      (height_value hk h.height) h.nonce h.treeNumber h.level

def sent (s : MachineState) := b4cb0Run.res.toState s
def readBack (s : MachineState) := b4d4cRun.res.toState s

theorem send_steps {s : MachineState} {p : Word} (hp : s.pc = 0x4cb0)
    (hf : s.getReg .x8 = cell p 24) (hr : room p 24) :
    Steps signImage s 38 38 (sent s) := by
  apply symRun_sound b4cb0Run b4cb0_at s hp
  simp only [Result.obligs,b4cb0Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
  rw [delta p 5 18446744073709551464#64 rfl,delta p 6 18446744073709551472#64 rfl,
    delta p 7 18446744073709551480#64 rfl,delta p 8 18446744073709551488#64 rfl,
    delta p 9 18446744073709551496#64 rfl,delta p 10 18446744073709551504#64 rfl,
    delta p 11 18446744073709551512#64 rfl,delta p 12 18446744073709551520#64 rfl]
  exact ⟨cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),
    cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),
    cell_valid hr (by decide),cell_valid hr (by decide)⟩

theorem send_mem {s : MachineState} {p : Word} (hf : s.getReg .x8 = cell p 24)
    (a : Word) :
    (sent s).getMem a = storeBlock s (cell p 5) (packet s) a := by
  simp only [sent,Result.toState,SymState.toState_getMem,b4cb0Run.res,memEval,
    Addr.eval,E.eval,BinOp.eval,hf]
  unfold storeBlock packet head tag
  simp only [Levels.words,leftRegs,rightRegs,mix40,mix41,
    show (0 : Word) <<< 41 = 0#64 from rfl,show (0 : Word) <<< 40 = 0#64 from rfl,
    show (0#64) = (0 : Word) from rfl,
    show (62#64).toNat % 64 = 62 from rfl,show (47#64).toNat % 64 = 47 from rfl,
    show (57#64).toNat % 64 = 57 from rfl]
  rw [height_shift]
  rw [delta p 5 18446744073709551464#64 rfl,delta p 6 18446744073709551472#64 rfl,
    delta p 7 18446744073709551480#64 rfl,delta p 8 18446744073709551488#64 rfl,
    delta p 9 18446744073709551496#64 rfl,delta p 10 18446744073709551504#64 rfl,
    delta p 11 18446744073709551512#64 rfl,delta p 12 18446744073709551520#64 rfl]
  rw [cell_offset p 5 7 56#64 rfl,cell_offset p 5 6 48#64 rfl,cell_offset p 5 5 40#64 rfl,cell_offset p 5 4 32#64 rfl,
    cell_offset p 5 3 24#64 rfl,cell_offset p 5 2 16#64 rfl,cell_offset p 5 1 8#64 rfl,add_zero]
  have swap (x y z : Word) : x ||| (y ||| z) = y ||| (x ||| z) := by
    rw [← BitVec.or_assoc,BitVec.or_comm x y,BitVec.or_assoc]
  have head_eq : (s.getReg .x14 <<< 62 ||| s.getReg .x17 <<< 8 |||
      s.getReg .x16 <<< 47 ||| heightWord s <<< 57 ||| s.getReg .x5 <<< 10) =
      (s.getReg .x16 <<< 47 ||| heightWord s <<< 57 ||| s.getReg .x14 <<< 62 |||
        (s.getReg .x5 <<< 10 ||| s.getReg .x17 <<< 8)) := by
    simp only [BitVec.or_assoc,BitVec.or_comm,swap]
  rw [show (8#64).toNat % 64 = 8 from rfl,show (10#64).toNat % 64 = 10 from rfl,
    show (2#64).toNat % 64 = 2 from rfl,head_eq,BitVec.or_comm (s.getReg .x14 >>> 2)]
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.zero_or]
  rfl

structure Reply (s : MachineState) (p : Word) (u : MachineState) (ans : Answer) : Prop where
  pc : u.pc = 0x4d4c
  regs : RegsPreserved clobbers s u
  mem : Search.Stable s u (p.toNat+8) (p.toNat+104)
  lo : u.getMem (cell p 1) = ans.extractLsb' 0 64
  mid : u.getMem (cell p 2) = b ans
  hi : u.getMem (cell p 3) = c ans

theorem send_hash {s : MachineState} {p : Word} {l tr k i salt : ℕ} {left right : Node}
    (hl : l < 4) (ht : tr < 2^37)
    (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024) (hn : salt < 2^42)
    (h : Loaded s p l tr k i salt left right) :
    Within signImage s (ask (HT.parent l tr i (k-1) salt (left,right))) 168 (Reply s p) := by
  have hs := send_steps h.pc h.fp h.stack
  have h₁ : (sent s).getReg .x10 = cell p 5 := by
    simp only [sent,Result.toState,SymState.toState_getReg,b4cb0Run.res,RegFile.get,
      E.eval,BinOp.eval,h.fp]
    exact delta p 5 18446744073709551464#64 rfl
  have h₂ : (sent s).getReg .x11 = 64 := rfl
  have h₃ : (sent s).getReg .x12 = cell p 1 := by
    simp only [sent,Result.toState,SymState.toState_getReg,b4cb0Run.res,RegFile.get,
      E.eval,BinOp.eval,h.fp]
    exact delta p 1 18446744073709551432#64 rfl
  have h₅ : (sent s).getReg .x5 = 0 := rfl
  have hpn := h.stack.1
  have hpa := h.stack.2
  have hv : hashArgumentsValid (sent s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide)
    all_goals rw [cell_nat h.stack (by decide)]; omega
  have hx : hashInput (sent s) = asQuery (HT.parent l tr i (k-1) salt (left,right)) := by
    rw [read_block (send_mem h.fp) _ _ h₁ h₂,packet_value hl ht hk hk' hi hn h]
    all_goals rw [cell_nat h.stack (by decide)]; unfold MEMORY_BYTES at hpn; omega
  have he := b4d48_fetch (sent s) rfl
  refine (SimRun.steps_then hs (SimRun.of_hash he h₅ hv hx)).conseq (by decide) ?_
  rintro u ans fee ⟨cost,⟨rfl,rfl⟩,_,rfl⟩ _
  have hg : RegsPreserved clobbers s (sent s) := SymState.regsPreserved rfl _ _
  have hw := writeHash_getMem_words (sent s) ans
  rw [h₃,cell_offset p 1 1 8#64 rfl,cell_offset p 1 2 16#64 rfl,cell_offset p 1 3 24#64 rfl] at hw
  refine ⟨⟨(writeHash_pc _ _).trans rfl,
    fun r hr => (writeHash_getReg _ _ _).trans (hg r hr),?_,hw.1,hw.2.1,hw.2.2.1⟩,le_rfl⟩
  intro a ha
  have hn' (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j < 13) : a ≠ cell p j :=
    outside_ne (lo:=1) (hi:=13) h.stack ha hj₁ hj₂ (by omega)
  rw [writeHash_getMem_ne,send_mem h.fp,storeBlock]
  · rw [cell_offset p 5 7 56#64 rfl,cell_offset p 5 6 48#64 rfl,cell_offset p 5 5 40#64 rfl,cell_offset p 5 4 32#64 rfl,
      cell_offset p 5 3 24#64 rfl,cell_offset p 5 2 16#64 rfl,cell_offset p 5 1 8#64 rfl,cell_offset p 5 0 0#64 rfl]
    repeat' rw [if_neg (hn' _ (by decide) (by decide))]
  · rw [h₃]
    exact hn' 1 (by decide) (by decide)
  · rw [h₃,cell_offset p 1 1 8#64 rfl]
    exact hn' 2 (by decide) (by decide)
  · rw [h₃,cell_offset p 1 2 16#64 rfl]
    exact hn' 3 (by decide) (by decide)
  · rw [h₃,cell_offset p 1 3 24#64 rfl]
    exact hn' 4 (by decide) (by decide)

theorem receive_hash {s u : MachineState} {p : Word} {ans : Answer}
    (hf : s.getReg .x8 = cell p 24) (hr : room p 24) (h : Reply s p u ans) :
    Steps signImage u 9 12 (readBack u) ∧ Output s p (readBack u) (S2769.merkleNodeOf ans) := by
  have hf' := (h.regs .x8 (by decide)).trans hf
  have ho : b4d4cRun.res.obligs u := by
    simp only [Result.obligs,b4d4cRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf']
    rw [delta p 2 18446744073709551440#64 rfl,delta p 1 18446744073709551432#64 rfl,delta p 3 18446744073709551448#64 rfl]
    exact ⟨cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide)⟩
  have hg : RegsPreserved clobbers u (readBack u) := SymState.regsPreserved rfl _ _
  refine ⟨symRun_sound b4d4cRun b4d4c_at u h.pc ho,⟨rfl,fun r hs => (hg r hs).trans (h.regs r hs),fun a ha => h.mem a ha,?_⟩⟩
  have h₁ : (readBack u).getReg .x11 = ans.extractLsb' 0 64 := by
    simp only [readBack,Result.toState,SymState.toState_getReg,b4d4cRun.res,RegFile.get,E.eval,BinOp.eval,hf']
    rw [delta p 1 18446744073709551432#64 rfl,h.lo]
  have h₂ : (readBack u).getReg .x10 = parentMiddle ans := by
    simp only [readBack,Result.toState,SymState.toState_getReg,b4d4cRun.res,RegFile.get,E.eval,
      BinOp.eval,hf']
    rw [delta p 2 18446744073709551440#64 rfl,delta p 3 18446744073709551448#64 rfl,h.mid,h.hi]
    change (rv64_remu (c ans) 135 <<< 56) ||| (((b ans) <<< 8) >>> 8) = _
    rw [mask_mid]
    rfl
  rw [answerRegs,h₁,h₂,← Contest.parent_eq]
  exact parent_value ans

/-- The signer hash performs one charged query, then reduces the answer to a
128-bit parent node. -/
theorem hash_loaded {s : MachineState} {p : Word} {l tr k i salt : ℕ} {left right : Node}
    (hl : l < 4) (ht : tr < 2^37)
    (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024) (hn : salt < 2^42)
    (h : Loaded s p l tr k i salt left right) :
    Within signImage s
      (S2769.merkleNodeOf <$> ask (HT.parent l tr i (k-1) salt (left,right))) 180 (Output s p) := by
  have hs := (send_hash hl ht hk hk' hi hn h).suffix_steps (e:=12) (Q:=fun u ans =>
      Output s p u (S2769.merkleNodeOf ans)) ?_
  · exact hs.map _ (fun _ _ ht => ht)
  · intro u ans hu
    obtain ⟨hv,ht⟩ := receive_hash h.fp h.stack hu
    exact ⟨readBack u,9,12,hv,by decide,le_rfl,ht⟩

theorem hash {s : MachineState} {p : Word} {l tr k i salt : ℕ} {left right : Node}
    (hl : l < 4) (ht : tr < 2^37) (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024)
    (hn : salt < 2^42) (h : Input s p l tr k i salt left right) :
    Within signImage s
      (S2769.merkleNodeOf <$> ask (HT.parent l tr i (k-1) salt (left,right))) 187 (Output s p) := by
  obtain ⟨v,st,r,m,loaded⟩ := fetch_layer hl ht h
  have rest := hash_loaded hl ht hk hk' hi hn loaded
  refine (Within.prefix_steps st rest le_rfl le_rfl).weaken le_rfl ?_
  intro u x hx
  refine ⟨hx.pc,r.trans hx.regs (by simp) (by simp),?_,hx.node⟩
  intro q away;rw [hx.mem q away];unfold MachineState.getMem;rw [m]

theorem hash_context {s : MachineState} {p : Word} {l k i salt : ℕ} {left right : Node}
    {pos : Pos} (hl : l < 4) (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024)
    (hn : salt < 2^42) (h : Input s p l (HT.tree pos l) k i salt left right)
    (leaves : List Node) :
    Within signImage s
      (S2769.merkleNodeOf <$> S2795.Scheme.hQuery ((context pos l leaves).ask k i salt left right))
      187 (Output s p) := by
  have ht : HT.tree pos l < 2^37 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans pos.isLt (by decide))
  exact hash hl ht hk hk' hi hn h

theorem Output.value {s f : MachineState} {p : Word} {x : Node} (h : Output s p f x) :
    Unwind.stageKey f = x.toNat := by
  rw [Unwind.stageKey,Walk.joined,Triple.value h.node,answerRegs]
  simp only [show (0 : Word).toNat = 0 from rfl,Nat.zero_mul,Nat.add_zero]

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerParent

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot Memory Unwind
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b4b08Code : List (BitVec 32) := [
  0xf4010113#32, 0x0a113c23#32, 0x0a813823#32, 0x0a913423#32,
  0x0b213023#32, 0x09313c23#32, 0x09413823#32, 0x09513423#32,
  0x09613023#32, 0x07713c23#32, 0x07813823#32, 0x07913423#32,
  0x0c010413#32]
shrincs_block b4b08Run := symRun {noAlias := true} b4b08Code 0x4b08#64 13
theorem b4b08_at : CodeAt signImage 0x4b08#64 b4b08Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4b3cCode : List (BitVec 32) := [
  0x00050913#32, 0x00451513#32, 0x00791713#32, 0x40a70733#32,
  0x0026aab7#32, 0x178a8a93#32, 0x00ea8ab3#32]
shrincs_block b4b3cRun := symRun {noAlias := true} b4b3cCode 0x4b3c#64 7
theorem b4b3c_at : CodeAt signImage 0x4b3c#64 b4b3cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4b58Code : List (BitVec 32) := [
  0x028ab483#32, 0x038ab703#32, 0x020ab503#32, 0x00060993#32,
  0x00058a13#32, 0x009704bb#32, 0x008f3b37#32, 0x690b0b13#32,
  0x00323bb7#32, 0xd90b8b93#32, 0x00050e63#32]
shrincs_block b4b58Run := symRun {noAlias := true} b4b58Code 0x4b58#64 11
theorem b4b58_at : CodeAt signImage 0x4b58#64 b4b58Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4b84Code : List (BitVec 32) := [
  0x010ab503#32, 0x00100593#32, 0x06b51663#32]
shrincs_block b4b84Run := symRun {noAlias := true} b4b84Code 0x4b84#64 3
theorem b4b84_at : CodeAt signImage 0x4b84#64 b4b84Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4b90Code : List (BitVec 32) := [
  0x018ab803#32, 0x00181593#32, 0x08c0006f#32]
shrincs_block b4b90Run := symRun {noAlias := true} b4b90Code 0x4b90#64 3
theorem b4b90_at : CodeAt signImage 0x4b90#64 b4b90Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4b9cCode : List (BitVec 32) := [
  0x0a068663#32]
shrincs_block b4b9cRun := symRun {noAlias := true} b4b9cCode 0x4b9c#64 1
theorem b4b9c_at : CodeAt signImage 0x4b9c#64 b4b9cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4df8Code : List (BitVec 32) := [
  0x0b813083#32, 0x0b013403#32, 0x0a813483#32, 0x0a013903#32,
  0x09813983#32, 0x09013a03#32, 0x08813a83#32, 0x08013b03#32,
  0x07813b83#32, 0x07013c03#32, 0x06813c83#32, 0x0c010113#32,
  0x00008067#32]
shrincs_block b4df8Run := symRun {noAlias := true} b4df8Code 0x4df8#64 13
theorem b4df8_at : CodeAt signImage 0x4df8#64 b4df8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Stack discipline of the signer's insert -/

/-- sp is the stack pointer after the 192 byte insert frame is allocated. -/
structure Space (sp : ℕ) : Prop where
  below : Unwind.Room sp
  stack : room (addr sp) 24

theorem Space.nat {sp : ℕ} (h : Space sp) : (addr sp).toNat = sp := by
  have := h.below.high
  rw [addr,BitVec.toNat_ofNat];omega

def work : List Reg :=
  [.x1,.x5,.x6,.x7,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,
   .x20,.x21,.x22,.x23,.x24,.x25,.x28,.x29]

def savedReg : ℕ → Reg
  | 13 => .x25
  | 14 => .x24
  | 15 => .x23
  | 16 => .x22
  | 17 => .x21
  | 18 => .x20
  | 19 => .x19
  | 20 => .x18
  | 21 => .x9
  | 22 => .x8
  | _ => .x1

structure Frame (s u : MachineState) (sp : ℕ) : Prop where
  space : Space sp
  outer : s.getReg .x2 = cell (addr sp) 24
  rsp : u.getReg .x2 = addr sp
  fp : u.getReg .x8 = cell (addr sp) 24
  saved : ∀ j, 13 ≤ j → j ≤ 23 →
    u.getMem (cell (addr sp) j) = s.getReg (savedReg j)
  keep : RegsPreserved (.x2 :: .x8 :: work) s u

theorem Frame.move {s u v : MachineState} {sp : ℕ} (h : Frame s u sp)
    (regs : RegsPreserved work u v)
    (mem : ∀ q : Word, sp+104 ≤ q.toNat → q.toNat < sp+192 → v.getMem q = u.getMem q) :
    Frame s v sp := by
  refine ⟨h.space,h.outer,(regs .x2 (by decide)).trans h.rsp,
    (regs .x8 (by decide)).trans h.fp,?_,h.keep.trans regs (by simp) (by intro r e; simp [e])⟩
  intro j low high
  have eq := cell_nat h.space.stack (i := j) (by omega)
  rw [h.space.nat] at eq
  exact (mem _ (by omega) (by omega)).trans (h.saved _ low high)

theorem Frame.ro {s u v : MachineState} {sp c : ℕ} {rs : List Reg}
    (h : Frame s u sp) (st : Readonly u v rs c) (ok : ∀ r ∈ rs, r ∈ work) :
    Frame s v sp :=
  h.move (st.pres.mono ok) (by intro q _ _;unfold MachineState.getMem;rw [st.mem])

def opened (s : MachineState) := b4b08Run.res.toState s

private theorem delta (p : Word) (j : ℕ) (off : Word)
    (he : off = BitVec.ofNat 64 (2^64-192+8*j)) :
    cell p 24 + off = cell p j := by
  rw [he]
  simp only [cell,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem enterMem {s : MachineState} {sp : ℕ} (ptr : s.getReg .x2 = cell (addr sp) 24)
    (q : Word) :
    (opened s).getMem q =
      if q = cell (addr sp) 13 then s.getReg .x25 else
      if q = cell (addr sp) 14 then s.getReg .x24 else
      if q = cell (addr sp) 15 then s.getReg .x23 else
      if q = cell (addr sp) 16 then s.getReg .x22 else
      if q = cell (addr sp) 17 then s.getReg .x21 else
      if q = cell (addr sp) 18 then s.getReg .x20 else
      if q = cell (addr sp) 19 then s.getReg .x19 else
      if q = cell (addr sp) 20 then s.getReg .x18 else
      if q = cell (addr sp) 21 then s.getReg .x9 else
      if q = cell (addr sp) 22 then s.getReg .x8 else
      if q = cell (addr sp) 23 then s.getReg .x1 else
      s.getMem q := by
  simp only [opened,Result.toState,SymState.toState_getMem,b4b08Run.res,memEval,
    Addr.eval,E.eval,ptr]
  rw [delta (addr sp) 13 18446744073709551528#64 rfl,delta (addr sp) 14 18446744073709551536#64 rfl,
    delta (addr sp) 15 18446744073709551544#64 rfl,delta (addr sp) 16 18446744073709551552#64 rfl,
    delta (addr sp) 17 18446744073709551560#64 rfl,delta (addr sp) 18 18446744073709551568#64 rfl,
    delta (addr sp) 19 18446744073709551576#64 rfl,delta (addr sp) 20 18446744073709551584#64 rfl,
    delta (addr sp) 21 18446744073709551592#64 rfl,delta (addr sp) 22 18446744073709551600#64 rfl,
    delta (addr sp) 23 18446744073709551608#64 rfl]

theorem enter {s : MachineState} {sp : ℕ} (pc : s.pc = 0x4b08)
    (h : Space sp) (ptr : s.getReg .x2 = cell (addr sp) 24) :
    Steps signImage s 13 13 (opened s) ∧ (opened s).pc = 0x4b3c ∧ Frame s (opened s) sp ∧
    Search.Stable s (opened s) (sp+104) (sp+192) := by
  have ob : b4b08Run.res.obligs s := by
    simp only [Result.obligs,b4b08Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    rw [delta (addr sp) 13 18446744073709551528#64 rfl,delta (addr sp) 14 18446744073709551536#64 rfl,
      delta (addr sp) 15 18446744073709551544#64 rfl,delta (addr sp) 16 18446744073709551552#64 rfl,
      delta (addr sp) 17 18446744073709551560#64 rfl,delta (addr sp) 18 18446744073709551568#64 rfl,
      delta (addr sp) 19 18446744073709551576#64 rfl,delta (addr sp) 20 18446744073709551584#64 rfl,
      delta (addr sp) 21 18446744073709551592#64 rfl,delta (addr sp) 22 18446744073709551600#64 rfl,
      delta (addr sp) 23 18446744073709551608#64 rfl]
    exact ⟨cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide)⟩
  have eq (i j : ℕ) (hi : i ≤ 24) (hj : j ≤ 24) :
      cell (addr sp) i = cell (addr sp) j ↔ i = j := by
    rw [BitVec.toNat_eq,cell_nat h.stack hi,cell_nat h.stack hj];omega
  refine ⟨symRun_sound b4b08Run b4b08_at s pc ob,rfl,
    ⟨h,ptr,?_,ptr,?_,SymState.regsPreserved rfl s _⟩,?_⟩
  · change s.getReg .x2 + 18446744073709551424#64 = _
    rw [ptr,delta (addr sp) 0 18446744073709551424#64 rfl,cell]
    exact BitVec.add_zero _
  · intro j low high
    rw [enterMem ptr]
    simp only [eq j 13 (by omega) (by decide),eq j 14 (by omega) (by decide),
    eq j 15 (by omega) (by decide),eq j 16 (by omega) (by decide),
    eq j 17 (by omega) (by decide),eq j 18 (by omega) (by decide),
    eq j 19 (by omega) (by decide),eq j 20 (by omega) (by decide),
    eq j 21 (by omega) (by decide),eq j 22 (by omega) (by decide),
    eq j 23 (by omega) (by decide)]
    interval_cases j <;> rfl
  · intro q hq
    have ne (j : ℕ) (lo : 13 ≤ j) (hi : j ≤ 23) : q ≠ cell (addr sp) j := by
      rw [ne_eq,BitVec.toNat_eq,cell_nat h.stack (by omega),h.nat];omega
    rw [enterMem ptr]
    repeat' rw [if_neg (ne _ (by decide) (by decide))]

structure Returned (s f : MachineState) (g : ℕ) : Prop where
  pc : f.pc = s.getReg .x1 &&& ~~~1#64
  result : f.getReg .x10 = addr g
  regs : RegsPreserved Unwind.clobbers s f

theorem leave {s u : MachineState} {sp g : ℕ} (h : Frame s u sp)
    (pc : u.pc = 0x4df8) (id : u.getReg .x10 = addr g) :
    ∃ f, Steps signImage u 13 13 f ∧ Returned s f g ∧ f.mem = u.mem := by
  have ob : b4df8Run.res.obligs u := by
    simp only [Result.obligs,b4df8Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.rsp]
    exact ⟨cell_valid h.space.stack (i := 13) (by decide),cell_valid h.space.stack (i := 14) (by decide),
    cell_valid h.space.stack (i := 15) (by decide),cell_valid h.space.stack (i := 16) (by decide),
    cell_valid h.space.stack (i := 17) (by decide),cell_valid h.space.stack (i := 18) (by decide),
    cell_valid h.space.stack (i := 19) (by decide),cell_valid h.space.stack (i := 20) (by decide),
    cell_valid h.space.stack (i := 21) (by decide),cell_valid h.space.stack (i := 22) (by decide),
    cell_valid h.space.stack (i := 23) (by decide)⟩
  let f := b4df8Run.res.toState u
  have st : Steps signImage u 13 13 f := symRun_sound b4df8Run b4df8_at u pc ob
  have old (j : ℕ) (low : 13 ≤ j) (high : j ≤ 23) :
      u.getMem (u.getReg .x2 + addr (8*j)) = s.getReg (savedReg j) := by
    rw [h.rsp];exact h.saved j low high
  refine ⟨f,st,⟨?_,id,?_⟩,rfl⟩
  · change u.getMem (u.getReg .x2 + addr (8*23)) &&& ~~~1#64 = _
    rw [old _ (by decide) (by decide)];rfl
  · intro r hr
    cases r
    · exact h.keep .x0 (by decide)
    · exact old 23 (by decide) (by decide)
    · change u.getReg .x2 + 192#64 = _
      rw [h.rsp,h.outer];rfl
    · exact h.keep .x3 (by decide)
    · exact h.keep .x4 (by decide)
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact old 22 (by decide) (by decide)
    · exact old 21 (by decide) (by decide)
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact old 20 (by decide) (by decide)
    · exact old 19 (by decide) (by decide)
    · exact old 18 (by decide) (by decide)
    · exact old 17 (by decide) (by decide)
    · exact old 16 (by decide) (by decide)
    · exact old 15 (by decide) (by decide)
    · exact old 14 (by decide) (by decide)
    · exact old 13 (by decide) (by decide)
    · exact h.keep .x26 (by decide)
    · exact h.keep .x27 (by decide)
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact h.keep .x30 (by decide)
    · exact h.keep .x31 (by decide)

/-! ## Continuation after selecting the two children -/

def temps : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x24,.x25,.x28,.x29]

structure Pending (s u : MachineState) (sp ix base n x y : ℕ) (t : Tree) : Prop where
  frame : Frame s u sp
  layout : Layout (.seen ix base) (n+1)
  seen : Rep u (.seen ix base) n t
  slot : u.getReg .x9 = addr (base+n)
  tree : u.getReg .x18 = addr ix
  row : u.getReg .x21 = addr (treeAt ix 0)
  owners : u.getReg .x22 = 9385616
  values : u.getReg .x23 = 3288464
  left : (u.getReg .x20).toNat % 2^32 = x
  right : (u.getReg .x19).toNat % 2^32 = y
  baseMem : u.getMem (addr (treeAt ix 5)) = addr base
  count : u.getMem (addr (treeAt ix 7)) = addr n

theorem Pending.move {s u v : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : Pending s u sp ix base n x y t) (r : RegsPreserved temps u v)
    (saved : ∀ q : Word, sp+104 ≤ q.toNat → q.toNat < sp+192 → v.getMem q = u.getMem q)
    (rep : Rep v (.seen ix base) n t)
    (row : ∀ j, j < 14 → v.getMem (addr (treeAt ix j)) = u.getMem (addr (treeAt ix j))) :
    Pending s v sp ix base n x y t := by
  exact ⟨h.frame.move (r.mono (by decide)) saved,h.layout,rep,
    (r _ (by decide)).trans h.slot,(r _ (by decide)).trans h.tree,(r _ (by decide)).trans h.row,
    (r _ (by decide)).trans h.owners,(r _ (by decide)).trans h.values,
    by rw [r _ (by decide),h.left],by rw [r _ (by decide),h.right],
    (row _ (by decide)).trans h.baseMem,(row _ (by decide)).trans h.count⟩

theorem Pending.ro {s u v : MachineState} {sp ix base n x y c : ℕ} {t : Tree}
    (h : Pending s u sp ix base n x y t) (st : Readonly u v temps c) :
    Pending s v sp ix base n x y t :=
  h.move st.pres (by intro q _ _;unfold MachineState.getMem;rw [st.mem])
    (rep_mem h.seen st.mem) (by intro j _;unfold MachineState.getMem;rw [st.mem])

theorem Pending.afterHash {s u v : MachineState} {sp ix base n x y : ℕ} {t : Tree} {a : Node}
    (h : Pending s u sp ix base n x y t) (z : SignerParent.Output u (addr sp) v a) :
    StageArgs v sp ix base n x y t := by
  have low := h.frame.space.below.extra
  have mem := z.mem
  rw [h.frame.space.nat] at mem
  have next := h.move (z.regs.mono (by decide))
    (fun q hi _ => mem q (.inr hi))
    (h.seen.stable (fun q _ upper => mem q (.inl (by omega))))
    (fun j hj => by
      have ok := tree_valid h.layout.2.2.1 hj
      exact mem _ (.inl (by rw [ok.1.nat];omega)))
  exact ⟨next.frame.space.below,h.layout,next.seen,z.pc,next.frame.rsp,next.slot,next.tree,
    next.row,next.owners,next.values,next.left,next.right,next.baseMem,next.count⟩

theorem StageResult.stack {s f : MachineState} {sp ix base n x y c : ℕ} {t : Tree}
    {u : Links.Run} (r : StageResult s f sp ix base n x y c t u) (room : Unwind.Room sp)
    (q : Word) (hq : sp ≤ q.toNat) : f.getMem q = s.getMem q := by
  obtain ⟨v,_,m,seen⟩ := r.body
  obtain ⟨w,changes,mw⟩ := seen.writes
  have layout := seen.array.layout
  have cap := layout.2.2.2.2
  have low := room.extra
  have row := tree_valid layout.2.2.1 (f := 7) (by decide)
  have keep := publishSeen_keep w layout seen.verified.owner.2.1 q
    (by rw [ne_eq,BitVec.toNat_eq,row.1.nat];omega) (by unfold dirtyFlag;omega) (.inr (by omega))
  have old := changes.word layout q (.inr hq) (.inr (by omega))
  change f.mem q = _
  rw [mw]
  refine keep.trans (old.trans ?_)
  change v.mem q = _
  rw [m]
  exact stage_keep s (g := base+n) (by omega) _ _ _ _ _ (.inr (by omega))
    (.inr (by unfold valueAt;omega))

structure Completed (s u : MachineState) (sp ix base n x y : ℕ) (t : Tree)
    (f : MachineState) (node : Node) : Prop where
  returned : Returned s f (base+n)
  trace : ∃ a b c z, SignerParent.Output u (addr sp) a node ∧
    StageResult a b sp ix base n x y c t z ∧ f.mem = b.mem

theorem Pending.finish {s u : MachineState} {sp ix base n x y l tr k i salt : ℕ} {t : Tree}
    {left right : Node} (h : Pending s u sp ix base n x y t)
    (hl : l < 4) (ht : tr < 2^37) (hk : 0 < k) (hk' : k ≤ 32)
    (hi : i < 1024) (hn : salt < 2^42)
    (input : SignerParent.Input u (addr sp) l tr k i salt left right) :
    Within signImage u (S2769.merkleNodeOf <$> ask (HT.parent l tr i (k-1) salt (left,right)))
      1617 (Completed s u sp ix base n x y t) := by
  have z := SignerParent.hash hl ht hk hk' hi hn input
  refine z.suffix_steps (e:=1430) ?_
  intro a node output
  have start := h.afterHash output
  obtain ⟨b,c,body⟩ := start.dispatch
  have frame := h.frame.move (output.regs.mono (by decide))
    (fun q hi _ => output.mem q (.inr (by rw [h.frame.space.nat];omega)))
  have next := frame.move (body.regs.mono (by decide))
    (fun q hi _ => StageResult.stack body start.room q (by omega))
  obtain ⟨f,st,ret,m⟩ := leave next body.pc body.id
  have cost := body.cost
  exact ⟨f,_,_,body.steps.trans st,by omega,by omega,ret,a,b,c,_,output,body,m⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot Memory Unwind
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Entry and row lookup -/

structure Source (s : MachineState) (sp ix base n x y : ℕ) (t : Tree) : Prop where
  space : Space sp
  layout : Layout (.seen ix base) (n+1)
  seen : Rep s (.seen ix base) n t
  pc : s.pc = 0x4b08
  rsp : s.getReg .x2 = cell (addr sp) 24
  tree : s.getReg .x10 = addr ix
  left : (s.getReg .x11).toNat % 2^32 = x
  right : (s.getReg .x12).toNat % 2^32 = y
  baseMem : s.getMem (addr (treeAt ix 5)) = addr base
  count : s.getMem (addr (treeAt ix 7)) = addr n

structure Started (s v : MachineState) (sp ix base n x y : ℕ) (t : Tree) : Prop where
  steps : Steps signImage s 31 31 v
  pending : Pending s v sp ix base n x y t
  pc : v.pc = if s.getMem (addr (treeAt ix 4)) = 0 then 0x4b9c else 0x4b84
  count : v.getReg .x14 = addr n
  batch : v.getReg .x13 = s.getReg .x13
  mem : Search.Stable s v (sp+104) (sp+192)

theorem rowPtr (ix : ℕ) :
    ((addr ix <<< 7) - (addr ix <<< 4)) + 2531704#64 = addr (treeAt ix 0) := by
  have offset : (addr ix <<< 7) - (addr ix <<< 4) = addr (112*ix) := by
    simp only [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_shiftLeft,addr,
      BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  rw [offset,show 2531704#64 = addr 2531704 from rfl,Walk.plus]
  simp only [treeAt,Nat.mul_zero,Nat.zero_add,Nat.add_comm]

theorem rowField {s : MachineState} {ix : ℕ} (row : s.getReg .x21 = addr (treeAt ix 0))
    (j : ℕ) (off : Word) (eq : off = addr (8*j)) :
    s.getReg .x21 + off = addr (treeAt ix j) := by
  rw [row,eq,Walk.plus]
  simp only [treeAt,Nat.mul_zero,Nat.add_zero]

theorem slotSum {base n : ℕ} (h : base + n ≤ 160000) :
    ((addr n).truncate 32 + (addr base).truncate 32).signExtend 64 = addr (base+n) := by
  have eq : (addr n).truncate 32 + (addr base).truncate 32 = (addr (base+n)).truncate 32 := by
    simp only [BitVec.toNat_eq,BitVec.toNat_add,BitVec.truncate,BitVec.toNat_setWidth,
      addr,BitVec.toNat_ofNat];omega
  rw [eq]
  have hm : ((addr (base+n)).truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.truncate,BitVec.toNat_setWidth,
      addr,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm,BitVec.toNat_eq,
    BitVec.toNat_setWidth,BitVec.truncate,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat]
  omega

theorem Source.afterEntry {s a : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : Source s sp ix base n x y t) (sa : Steps signImage s 13 13 a)
    (pa : a.pc = 0x4b3c) (fa : Frame s a sp) (ma : Search.Stable s a (sp+104) (sp+192))
    (tree : a.getReg .x10 = addr ix)
    (left : (a.getReg .x11).toNat % 2^32 = x) (right : (a.getReg .x12).toNat % 2^32 = y)
    (batch : a.getReg .x13 = s.getReg .x13) :
    ∃ v, Started s v sp ix base n x y t := by
  let b := b4b3cRun.res.toState a
  have sb : Steps signImage a 7 7 b := symRun_sound b4b3cRun b4b3c_at a pa (by trivial)
  have rb : RegsPreserved work a b := SymState.regsPreserved rfl a _
  have hi := h.layout.2.2.1
  have row : b.getReg .x21 = addr (treeAt ix 0) := by
    change ((a.getReg .x10 <<< 7) - (a.getReg .x10 <<< 4)) + 2531704#64 = _
    rw [tree];exact rowPtr ix
  have ob : b4b58Run.res.obligs b := by
    change accessValid (b.getReg .x21+32#64) 8 = true ∧
      accessValid (b.getReg .x21+56#64) 8 = true ∧ accessValid (b.getReg .x21+40#64) 8 = true
    rw [rowField row 4 32#64 rfl,row7 row,row5 row]
    exact ⟨(tree_valid hi (by decide)).1.valid,(tree_valid hi (by decide)).1.valid,
      (tree_valid hi (by decide)).1.valid⟩
  let v := b4b58Run.res.toState b
  have sv : Steps signImage b 11 11 v := symRun_sound b4b58Run b4b58_at b rfl ob
  have rv : RegsPreserved work b v := SymState.regsPreserved rfl b _
  have low := h.space.below.extra
  have keep (j : ℕ) (hj : j < 14) : b.getMem (addr (treeAt ix j)) = s.getMem (addr (treeAt ix j)) := by
    have ok := tree_valid hi hj
    exact ma _ (.inl (by rw [ok.1.nat];omega))
  have count : b.getMem (addr (treeAt ix 7)) = addr n := (keep 7 (by decide)).trans h.count
  have start : b.getMem (addr (treeAt ix 5)) = addr base := (keep 5 (by decide)).trans h.baseMem
  have depth : v.getReg .x14 = addr n := by
    change b.getMem (b.getReg .x21 + 56#64) = _
    rw [row7 row,count]
  have frame : Frame s v sp := fa.move (rb.trans rv (by simp) (by simp)) (fun _ _ _ => rfl)
  have st : Rep v (.seen ix base) n t := h.seen.stable (fun q _ hq => ma q (.inl (by omega)))
  refine ⟨v,(sa.trans sb).trans sv,⟨frame,h.layout,st,?_,tree,row,rfl,rfl,left,right,
    start,count⟩,?_,depth,batch,ma⟩
  · change ((b.getMem (b.getReg .x21 + 56#64)).truncate 32 +
      (b.getMem (b.getReg .x21 + 40#64)).truncate 32).signExtend 64 = _
    rw [row7 row,count,row5 row,start,slotSum (by have := h.layout.2.2.2.2;omega)]
  · change (if b.getMem (b.getReg .x21 + 32#64) == (0 : Word) then 0x4b9c else 0x4b84) = _
    simp only [rowField row 4 32#64 rfl,keep 4 (by decide),beq_iff_eq]

theorem Source.start {s : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : Source s sp ix base n x y t) :
    ∃ v, Started s v sp ix base n x y t := by
  obtain ⟨sa,pa,fa,ma⟩ := enter h.pc h.space h.rsp
  exact h.afterEntry sa pa fa ma h.tree h.left h.right rfl

theorem Started.low {s v : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : Started s v sp ix base n x y t) (q : Word) (l : q.toNat < 12859520) :
    v.getMem q = s.getMem q :=
  h.mem _ (.inl (by have := h.pending.frame.space.below.extra;omega))

theorem Started.nonTip {s v : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : Started s v sp ix base n x y t) (tip : s.getMem (addr (treeAt ix 4)) = 0) :
    ∃ w, Steps signImage s 32 32 w ∧ Pending s w sp ix base n x y t ∧
      w.pc = (if s.getReg .x13 = 0 then 0x4c48 else 0x4ba0) ∧ w.getReg .x14 = addr n ∧
      Search.Stable s w (sp+104) (sp+192) := by
  have pc := h.pc
  rw [if_pos tip] at pc
  let w := b4b9cRun.res.toState v
  have st : Steps signImage v 1 1 w := symRun_sound b4b9cRun b4b9c_at v pc (by trivial)
  have ro : Readonly v w temps 1 := .pure st rfl (SymState.regsPreserved rfl v _)
  refine ⟨w,h.steps.trans st,h.pending.ro ro,?_,h.count,h.mem⟩
  change (if v.getReg .x13 == (0 : Word) then 0x4c48 else 0x4ba0) = _
  simp only [h.batch,beq_iff_eq]

def b4bf8Code : List (BitVec 32) := [
  0x001ce5b7#32, 0xd505b583#32, 0x00359593#32, 0x00fff637#32,
  0x0d860613#32, 0x00b605b3#32]
shrincs_block b4bf8Run := symRun {noAlias := true} b4bf8Code 0x4bf8#64 6
theorem b4bf8_at : CodeAt signImage 0x4bf8#64 b4bf8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4c10Code : List (BitVec 32) := [
  0x0005b583#32, 0x018ab803#32, 0x0015d593#32, 0x00181613#32,
  0x00b605b3#32]
shrincs_block b4c10Run := symRun {noAlias := true} b4c10Code 0x4c10#64 5
theorem b4c10_at : CodeAt signImage 0x4c10#64 b4c10Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4c24Code : List (BitVec 32) := [
  0x00459593#32, 0x00053637#32, 0xe6060613#32, 0x00b60633#32]
shrincs_block b4c24Run := symRun {noAlias := true} b4c24Code 0x4c24#64 4
theorem b4c24_at : CodeAt signImage 0x4c24#64 b4c24Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4c34Code : List (BitVec 32) := [
  0x00063683#32, 0x00863583#32, 0x01063783#32, 0x01863603#32,
  0x0500006f#32]
shrincs_block b4c34Run := symRun {noAlias := true} b4c34Code 0x4c34#64 5
theorem b4c34_at : CodeAt signImage 0x4c34#64 b4c34Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4c48Code : List (BitVec 32) := [
  0x02099513#32, 0x02055513#32, 0x020a1593#32, 0x0205d593#32]
shrincs_block b4c48Run := symRun {noAlias := true} b4c48Code 0x4c48#64 4
theorem b4c48_at : CodeAt signImage 0x4c48#64 b4c48Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4c58Code : List (BitVec 32) := [
  0x00359613#32, 0x00559593#32, 0x40c585b3#32, 0x00bb85b3#32]
shrincs_block b4c58Run := symRun {noAlias := true} b4c58Code 0x4c58#64 4
theorem b4c58_at : CodeAt signImage 0x4c58#64 b4c58Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4c68Code : List (BitVec 32) := [
  0x0005b683#32, 0x0085b583#32, 0x00351613#32, 0x00551513#32,
  0x40c50533#32, 0x00ab8533#32]
shrincs_block b4c68Run := symRun {noAlias := true} b4c68Code 0x4c68#64 6
theorem b4c68_at : CodeAt signImage 0x4c68#64 b4c68Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4c80Code : List (BitVec 32) := [
  0x00053783#32, 0x00853603#32, 0x018ab803#32, 0x010ab503#32,
  0x00000713#32]
shrincs_block b4c80Run := symRun {noAlias := true} b4c80Code 0x4c80#64 5
theorem b4c80_at : CodeAt signImage 0x4c80#64 b4c80Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Reading children from the value table for an internal node -/

def nodeAt (s : MachineState) (p : ℕ) : Triple :=
  ⟨s.getMem (addr p),s.getMem (addr (p+8)),0⟩

def Value (s : MachineState) (i : ℕ) (x : Node) := (nodeAt s (valueAt i)).Holds x

structure Coordinates (s : MachineState) (ix l tr k i : ℕ) : Prop where
  layer : l < 4
  tree : tr < 2^37
  positive : 0 < k
  size : k ≤ 32
  width : i < 1024
  globals : SignerParent.globals s l tr
  height : s.getMem (addr (treeAt ix 2)) = addr k
  index : s.getMem (addr (treeAt ix 3)) = addr i

theorem Coordinates.move {s u : MachineState} {ix l tr k i : ℕ}
    (h : Coordinates s ix l tr k i) (hi : ix < 1024)
    (keep : ∀ q : Word, q.toNat < 3286416 → u.getMem q = s.getMem q) :
    Coordinates u ix l tr k i := by
  have a := tree_valid hi (f := 2) (by decide)
  have b := tree_valid hi (f := 3) (by decide)
  have hl := h.layer
  exact ⟨hl,h.tree,h.positive,h.size,h.width,
    ⟨(keep 1891664 (by decide)).trans h.globals.1,
     (keep _ (by rw [addr,BitVec.toNat_ofNat];omega)).trans h.globals.2⟩,
    (keep _ (by rw [a.1.nat];omega)).trans h.height,
    (keep _ (by rw [b.1.nat];omega)).trans h.index⟩

theorem Value.move {s u : MachineState} {i : ℕ} {x : Node}
    (h : Value s i x) (hi : i < 160000)
    (keep : ∀ p, Aligned p 8 → 3288464 ≤ p → p+8 ≤ 7128464 →
      u.getMem (addr p) = s.getMem (addr p)) : Value u i x := by
  obtain ⟨a,b,_,lo,up,_⟩ := valueValid hi
  rw [Value,nodeAt,keep _ a lo (by omega),keep _ b (by omega) (by omega)]
  exact h

theorem childAddr (i : ℕ) :
    3288464#64 + ((addr i <<< 5) - (addr i <<< 3)) = addr (valueAt i) := by
  have eq : (addr i <<< 5) - (addr i <<< 3) = addr (24*i) := by
    simp only [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_shiftLeft,addr,
      BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  rw [eq];exact Walk.plus 3288464 _

theorem pairLoads {s : MachineState} {ix x y : ℕ}
    (hi : ix < 1024) (hx : x < 160000) (hy : y < 160000)
    (pc : s.pc = 0x4c58) (left : s.getReg .x11 = addr x) (right : s.getReg .x10 = addr y)
    (values : s.getReg .x23 = 3288464) (row : s.getReg .x21 = addr (treeAt ix 0)) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = 0x4c94 ∧ u.mem = s.mem ∧
      RegsPreserved temps s u ∧ u.getReg .x10 = s.getMem (addr (treeAt ix 2)) ∧
      u.getReg .x16 = s.getMem (addr (treeAt ix 3)) ∧ u.getReg .x14 = 0 ∧
      SignerParent.leftRegs u = nodeAt s (valueAt x) ∧
      SignerParent.rightRegs u = nodeAt s (valueAt y) := by
  let a := b4c58Run.res.toState s
  have sa : Steps signImage s 4 4 a := symRun_sound b4c58Run b4c58_at s pc (by trivial)
  have ra : RegsPreserved temps s a := SymState.regsPreserved rfl s _
  have ptrX : a.getReg .x11 = addr (valueAt x) := by
    change s.getReg .x23 + ((s.getReg .x11 <<< 5) - (s.getReg .x11 <<< 3)) = _
    rw [values,left];exact childAddr x
  have highX : a.getReg .x11 + 8#64 = addr (valueAt x+8) := by
    rw [ptrX];exact Walk.plus _ 8
  have ob : b4c68Run.res.obligs a := by
    change accessValid (a.getReg .x11+8#64) 8 = true ∧ accessValid (a.getReg .x11+0#64) 8 = true
    rw [highX,BitVec.add_zero,ptrX]
    exact ⟨(valueValid hx).2.1.valid,(valueValid hx).1.valid⟩
  let b := b4c68Run.res.toState a
  have sb : Steps signImage a 6 6 b := symRun_sound b4c68Run b4c68_at a rfl ob
  have rb : RegsPreserved temps a b := SymState.regsPreserved rfl a _
  have ptrY : b.getReg .x10 = addr (valueAt y) := by
    change a.getReg .x23 + ((a.getReg .x10 <<< 5) - (a.getReg .x10 <<< 3)) = _
    have arg : a.getReg .x10 = addr y := right
    rw [arg,ra _ (by decide),values];exact childAddr y
  have highY : b.getReg .x10 + 8#64 = addr (valueAt y+8) := by
    rw [ptrY];exact Walk.plus _ 8
  have rowB : b.getReg .x21 = addr (treeAt ix 0) := row
  have k := rowField rowB 2 16#64 rfl
  have i := rowField rowB 3 24#64 rfl
  have oc : b4c80Run.res.obligs b := by
    change accessValid (b.getReg .x21+16#64) 8 = true ∧ accessValid (b.getReg .x21+24#64) 8 = true ∧
      accessValid (b.getReg .x10+8#64) 8 = true ∧ accessValid (b.getReg .x10+0#64) 8 = true
    rw [k,i,highY,BitVec.add_zero,ptrY]
    exact ⟨(tree_valid hi (by decide)).1.valid,(tree_valid hi (by decide)).1.valid,
      (valueValid hy).2.1.valid,(valueValid hy).1.valid⟩
  let u := b4c80Run.res.toState b
  have su : Steps signImage b 5 5 u := symRun_sound b4c80Run b4c80_at b rfl oc
  have ru : RegsPreserved temps b u := SymState.regsPreserved rfl b _
  refine ⟨u,(sa.trans sb).trans su,rfl,rfl,
    (show RegsPreserved temps s b from ra.trans rb (by simp) (by simp)).trans ru (by simp) (by simp),
    congrArg s.getMem k,congrArg s.getMem i,rfl,?_,?_⟩
  · change Triple.mk (s.getMem (a.getReg .x11)) (s.getMem (a.getReg .x11+8#64)) 0 = _
    rw [highX,ptrX];rfl
  · change Triple.mk (s.getMem (b.getReg .x10)) (s.getMem (b.getReg .x10+8#64)) 0 = _
    rw [highY,ptrY];rfl

def parent (l tr k i salt : ℕ) (left right : Node) :=
  S2769.merkleNodeOf <$> ask (HT.parent l tr i (k-1) salt (left,right))

def Ready (s v : MachineState) (sp ix base n x y : ℕ) (t : Tree)
    (f : MachineState) (a : Node) :=
  ∃ u, u.mem = v.mem ∧ Completed s u sp ix base n x y t f a

theorem Pending.pair {s v : MachineState} {sp ix base n x y l tr k i : ℕ} {t : Tree}
    {left right : Node} (h : Pending s v sp ix base n x y t)
    (coord : Coordinates v ix l tr k i) (hx : x < 160000) (hy : y < 160000)
    (pc : v.pc = 0x4c58) (lx : v.getReg .x11 = addr x) (ry : v.getReg .x10 = addr y)
    (leftData : Value v x left) (rightData : Value v y right) :
    Within signImage v (parent l tr k i 0 left right) 1632 (Ready s v sp ix base n x y t) := by
  obtain ⟨u,st,pu,m,r,height,index,salt,a,b⟩ :=
    pairLoads h.layout.2.2.1 hx hy pc lx ry h.values h.row
  have next := h.ro (.pure st m r)
  have input : SignerParent.Input u (addr sp) l tr k i 0 left right := by
    refine ⟨⟨next.frame.rsp,next.frame.fp,next.frame.space.stack,
      ?_,?_,by rw [salt];rfl,by rw [a];exact leftData,by rw [b];exact rightData⟩,pu,?_⟩
    · rw [height,coord.height,addr_small (by have := coord.size;omega)]
    · rw [index,coord.index,addr_small (by have := coord.width;omega)]
    · exact (coord.move h.layout.2.2.1 (by intro q _;unfold MachineState.getMem;rw [m])).globals
  have run := next.finish coord.layer coord.tree coord.positive coord.size coord.width
    (by decide) input
  exact (Within.prefix_steps st run le_rfl le_rfl).weaken le_rfl (fun _ _ z => ⟨u,m,z⟩)

structure Inserted (s : MachineState) (sp ix base n x y : ℕ) (t : Tree)
    (f : MachineState) (a : Node) : Prop where
  returned : Returned s f (base+n)
  trace : ∃ u, Search.Stable s u (sp+104) (sp+192) ∧ Completed s u sp ix base n x y t f a

theorem Source.direct {s : MachineState} {sp ix base n x y l tr k i : ℕ} {t : Tree}
    {left right : Node} (h : Source s sp ix base n x y t)
    (coord : Coordinates s ix l tr k i) (hx : x < 160000) (hy : y < 160000)
    (tip : s.getMem (addr (treeAt ix 4)) = 0) (batch : s.getReg .x13 = 0)
    (leftData : Value s x left) (rightData : Value s y right) :
    Within signImage s (parent l tr k i 0 left right) 1668 (Inserted s sp ix base n x y t) := by
  obtain ⟨u,hu⟩ := h.start
  obtain ⟨v,sv,hv,pv,_,mv⟩ := hu.nonTip tip
  rw [if_pos batch] at pv
  let w := b4c48Run.res.toState v
  have sw : Steps signImage v 4 4 w := symRun_sound b4c48Run b4c48_at v pv (by trivial)
  have rw' : RegsPreserved temps v w := SymState.regsPreserved rfl v _
  have hw := hv.ro (.pure sw rfl rw')
  have low := h.space.below.extra
  have coord' : Coordinates w ix l tr k i :=
    coord.move h.layout.2.2.1 (fun q hq => mv q (.inl (by omega)))
  have read (p : ℕ) (ok : Aligned p 8) (_ : 3288464 ≤ p) (hi : p+8 ≤ 7128464) :
      w.getMem (addr p) = s.getMem (addr p) := mv _ (.inl (by rw [ok.nat];omega))
  have run := hw.pair coord' hx hy rfl (low32 hx hv.left) (low32 hy hv.right)
    (leftData.move hx read) (rightData.move hy read)
  refine (Within.prefix_steps (sv.trans sw) run le_rfl le_rfl).weaken le_rfl ?_
  rintro f a ⟨z,mz,result⟩
  refine ⟨result.returned,z,?_,result⟩
  intro q away;change z.mem q = _;rw [mz];exact mv q away

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Batch internal nodes and early return on pair reuse -/

structure PairRun (s w v : MachineState) (sp ix base n x y c : ℕ) (t pt : Tree)
    (u : Links.Run) : Prop where
  entry : Steps signImage s 32 32 w
  pending : Pending s w sp ix base n x y t
  opened : Search.Stable s w (sp+104) (sp+192)
  key : pairInput w x y = pairInput s x y
  batch : BatchResult w v sp base n x y c pt u

theorem Source.batchStart {s : MachineState} {sp ix base n x y : ℕ} {t pt : Tree}
    (h : Source s sp ix base n x y t) (hx : x < 160000) (hy : y < 160000)
    (tip : s.getMem (addr (treeAt ix 4)) = 0) (batch : s.getReg .x13 ≠ 0)
    (pairs : Rep s .pairs n pt) :
    ∃ w v c u, PairRun s w v sp ix base n x y c t pt u := by
  obtain ⟨a,start⟩ := h.start
  obtain ⟨w,sw,pending,pc,depth,mem⟩ := start.nonTip tip
  rw [if_neg batch] at pc
  have low := h.space.below.extra
  have old : Rep w .pairs n pt := pairs.stable (fun q _ hq => mem q (.inl (by omega)))
  have arg : BatchArgs w sp ix base n x y pt :=
    ⟨h.space.below,h.layout,old,pc,pending.frame.rsp,pending.slot,depth,pending.row,
      pending.owners,pending.values,pending.baseMem,hx,hy,pending.left,pending.right⟩
  have eq (i : ℕ) (hi : i < 160000) : half w (ownerAt i) = half s (ownerAt i) := by
    have ok := owner_valid hi
    unfold half MachineState.getHalfword
    rw [mem _ (.inl (by rw [ok.1.floor];omega))]
  have key : pairInput w x y = pairInput s x y := by rw [pairInput,eq _ hx,eq _ hy];rfl
  obtain ⟨v,c,result⟩ := arg.dispatch
  exact ⟨w,v,c,_,sw,pending,mem,key,result⟩

theorem PairRun.low {s w v : MachineState} {sp ix base n x y c : ℕ} {t pt : Tree}
    {u : Links.Run} (r : PairRun s w v sp ix base n x y c t pt u)
    (ch : Changes .pairs (n+1) sp sp w v) (q : Word) (hq : q.toNat < 3286416) :
    v.getMem q = s.getMem q := by
  have low := r.pending.frame.space.below.extra
  exact (ch.word r.batch.array.layout q (.inl (by omega)) (.inl hq)).trans
    (r.opened q (.inl (by omega)))

theorem PairRun.values {s w v : MachineState} {sp ix base n x y c : ℕ} {t pt : Tree}
    {u : Links.Run} (r : PairRun s w v sp ix base n x y c t pt u)
    (ch : Changes .pairs (n+1) sp sp w v)
    (p : ℕ) (ok : Aligned p 8) (lo : 3288464 ≤ p) (hi : p+8 ≤ 7128464) :
    v.getMem (addr p) = s.getMem (addr p) := by
  have low := r.pending.frame.space.below.extra
  have nat := ok.nat
  have away : OutsideWord .pairs (n+1) sp (addr p) := by
    refine ⟨by omega,.inl (by simp only [Table.rootAt];omega),
      .inl (by simp only [Table.links];omega),?_⟩
    intro _
    have a := r.batch.array.layout.key (i := n+1) ⟨by omega,le_rfl⟩
    rw [ne_eq,BitVec.toNat_eq,a.1.nat,Table.keyAt];omega
  exact (ch.frame r.batch.array.layout away).trans (r.opened _ (.inl (by omega)))

theorem PairRun.next {s w v : MachineState} {sp ix base n x y c : ℕ} {t pt : Tree}
    {u : Links.Run} (r : PairRun s w v sp ix base n x y c t pt u)
    (ch : Changes .pairs (n+1) sp sp w v) : Pending s v sp ix base n x y t := by
  have room := r.pending.frame.space.below
  have low := room.extra
  have layout := r.batch.array.layout
  exact r.pending.move r.batch.regs
    (fun q hi _ => ch.word layout q (.inr (by omega)) (.inr (by omega)))
    (ch.other room layout trivial r.pending.seen)
    (fun _ hf => ch.row layout room r.pending.layout.2.2.1 hf)

structure BatchFresh (s : MachineState) (sp ix base n x y : ℕ) (t pt : Tree)
    (f : MachineState) (a : Node) : Prop where
  returned : Returned s f (base+n)
  trace : ∃ w v c u, PairRun s w v sp ix base n x y c t pt u ∧
    Changes .pairs (n+1) sp sp w v ∧ Ready s v sp ix base n x y t f a

theorem Source.batchMiss {s : MachineState} {sp ix base n x y l tr k i : ℕ} {t pt : Tree}
    {left right : Node} (h : Source s sp ix base n x y t)
    (coord : Coordinates s ix l tr k i) (hx : x < 160000) (hy : y < 160000)
    (tip : s.getMem (addr (treeAt ix 4)) = 0) (batch : s.getReg .x13 ≠ 0)
    (pairs : Rep s .pairs n pt) (miss : lookup pt (pairInput s x y) = none)
    (leftData : Value s x left) (rightData : Value s y right) :
    Within signImage s (parent l tr k i 0 left right) 2809
      (BatchFresh s sp ix base n x y t pt) := by
  obtain ⟨w,v,c,u,r⟩ := h.batchStart hx hy tip batch pairs
  have b := r.batch.branch
  rw [if_pos (r.key.symm ▸ miss : lookup pt (pairInput w x y) = none)] at b
  obtain ⟨pc,lx,ry,ch⟩ := b
  have run := (r.next ch).pair (coord.move h.layout.2.2.1 (r.low ch)) hx hy pc lx ry
    (leftData.move hx (r.values ch)) (rightData.move hy (r.values ch))
  have cost : 32+c ≤ 1177 := by have := r.batch.cost;omega
  refine (Within.prefix_steps (r.entry.trans r.batch.steps) run cost cost).weaken le_rfl ?_
  rintro f a ⟨z,mz,result⟩
  exact ⟨result.returned,w,v,c,u,r,ch,z,mz,result⟩

structure Reused (s f : MachineState) (sp ix base n x y : ℕ) (t pt : Tree) (a : Entry) : Prop where
  returned : Returned s f (globalSlot base a.id)
  bounds : base ≤ globalSlot base a.id ∧ globalSlot base a.id < base+n
  updated : f.getMem (addr (childrenAt (globalSlot base a.id))) = children x y
  count : f.getMem (addr (treeAt ix 7)) = addr n
  seen : Rep f (.seen ix base) n t
  pairs : Rep f .pairs n pt
  trace : ∃ w v c u, PairRun s w v sp ix base n x y c t pt u ∧ f.mem = v.mem

theorem Source.batchHit {s : MachineState} {sp ix base n x y : ℕ} {t pt : Tree}
    {a : Entry} (h : Source s sp ix base n x y t) (hx : x < 160000) (hy : y < 160000)
    (tip : s.getMem (addr (treeAt ix 4)) = 0) (batch : s.getReg .x13 ≠ 0)
    (pairs : Rep s .pairs n pt) (hit : lookup pt (pairInput s x y) = some a) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 400 ∧ Reused s f sp ix base n x y t pt a := by
  obtain ⟨w,v,c,u,r⟩ := h.batchStart hx hy tip batch pairs
  have low := h.space.below.extra
  have pw : Rep w .pairs n pt := pairs.stable (fun q _ hq => r.opened q (.inl (by omega)))
  have hit' : lookup pt (pairInput w x y) = some a := by rw [r.key,hit]
  obtain ⟨owner,same,_,_⟩ := r.batch.verified.matchesRun.hit pw.stored hit'
  have b := r.batch.branch
  rw [if_neg (by rw [hit'];simp),owner] at b
  obtain ⟨cost,pv,id,bound,upper,z,ch,store⟩ := b
  have layout := r.batch.array.layout
  have slot : globalSlot base a.id < 160000 := by have := h.layout.2.2.2.2;omega
  obtain ⟨_,_,child,first,last,offset⟩ := valueValid slot
  have keep (q : Word) (sep : q ≠ addr (childrenAt (globalSlot base a.id))) :
      v.getMem q = z.getMem q := by
    change v.mem q = _;rw [store];exact MachineState.getMem_setMem_ne sep
  have saved (q : Word) (hi : sp+104 ≤ q.toNat) (_ : q.toNat < sp+192) :
      v.getMem q = w.getMem q :=
    (keep q (by rw [ne_eq,BitVec.toNat_eq,child.nat];omega)).trans
      (ch.word layout q (.inr (by omega)) (.inr (by omega)))
  have frame := r.pending.frame.move (r.batch.regs.mono (by decide)) saved
  obtain ⟨f,endRun,ret,mf⟩ := leave frame pv id
  have arr := r.batch.array.congr mf
  rw [same] at arr
  have pf : Rep f .pairs n pt := by
    refine ⟨pw.layout,pw.valid,arr.head,?_⟩
    have small : Maps f .pairs n (Memory.read w .pairs) :=
      fun j hj => arr.maps j ⟨hj.1,by have := hj.2;omega⟩
    exact small.stored pw.stored pw.valid
  have old : Rep z (.seen ix base) n t := ch.other h.space.below layout trivial r.pending.seen
  have sv : Rep v (.seen ix base) n t := by
    apply Rep.sparse old
    intro q hq
    apply keep
    rw [ne_eq,BitVec.toNat_eq,child.nat]
    rcases hq with left|right
    · exact left.2.2 _ slot
    · omega
  refine ⟨f,_,(r.entry.trans r.batch.steps).trans endRun,by omega,ret,⟨bound,upper⟩,?_,?_,
    rep_mem sv mf,pf,w,v,c,u,r,mf⟩
  · change f.mem _ = _;rw [mf,store];exact MachineState.getMem_setMem_eq ..
  · change f.mem _ = _
    rw [mf]
    have row := tree_valid h.layout.2.2.1 (f := 7) (by decide)
    exact (keep _ (by rw [ne_eq,BitVec.toNat_eq,child.nat,row.1.nat];omega)).trans
      ((ch.row layout h.space.below h.layout.2.2.1 (by decide)).trans r.pending.count)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Tip branches -/

def leafOffset (l k i : ℕ) := if k = 1 then 2*i else 2*i + deep l / 2
def leafSlot (j : ℕ) := 339552 + 16*j
def depthSlot (l : ℕ) := 16773336 + 8*l

theorem depthFacts {l : ℕ} (hl : l < 4) :
    deep l ≤ 960 ∧ deep l % 2 = 0 ∧ N l ≤ 992 := by
  interval_cases l <;> decide

theorem leafOffset_spec {l k i : ℕ} (hl : l < 4) (hk : 0 < k)
    (tip : k = 1 ∨ deep l / 2 ≤ 2*i) :
    leafAt l (k-1) (2*i) = leafOffset l k i ∧
    leafAt l (k-1) (2*i+1) = leafOffset l k i+1 := by
  have even := (depthFacts hl).2.1
  by_cases one : k = 1
  · simp [leafAt,leafOffset,one]
  · simp only [leafAt,leafOffset,if_neg one,if_neg (by omega : ¬ k-1 = 0)]
    omega

theorem depthPtr {l : ℕ} (hl : l < 4) :
    (addr l <<< 3) + 16773336#64 = addr (depthSlot l) ∧ Aligned (depthSlot l) 8 := by
  interval_cases l <;> exact ⟨rfl,⟨by decide,by decide⟩⟩

theorem depthOffset {l i : ℕ} (hl : l < 4) (_hi : i < 1024) :
    (addr i <<< 1) + (addr (deep l) >>> 1) = addr (2*i + deep l/2) := by
  have := (depthFacts hl).1
  simp only [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,addr,BitVec.toNat_ofNat];omega

theorem leafPtr {j : ℕ} (_hj : j < 992) :
    (addr j <<< 4) + 339552#64 = addr (leafSlot j) := by
  rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,addr,
    BitVec.toNat_ofNat]
  change (_ + 339552) % 2^64 = (339552 + 16*j) % 2^64
  omega

theorem leafData {s : MachineState} {j : ℕ} (hj : j+1 < 992)
    (pc : s.pc = 0x4c24) (arg : s.getReg .x11 = addr j) :
    ∃ u, Readonly s u [.x11,.x12,.x13,.x15] 9 ∧ u.pc = 0x4c94 ∧
      SignerParent.leftRegs u = nodeAt s (leafSlot j) ∧
      SignerParent.rightRegs u = nodeAt s (leafSlot (j+1)) := by
  let a := b4c24Run.res.toState s
  have sa : Readonly s a [.x11,.x12,.x13,.x15] 4 :=
    .pure (symRun_sound b4c24Run b4c24_at s pc (by trivial)) rfl (SymState.regsPreserved rfl s _)
  have ptr : a.getReg .x12 = addr (leafSlot j) := by
    change (s.getReg .x11 <<< 4) + 339552#64 = _
    rw [arg,leafPtr (by omega)]
  have p8 : a.getReg .x12 + 8#64 = addr (leafSlot j+8) := by rw [ptr];exact Walk.plus _ 8
  have p16 : a.getReg .x12 + 16#64 = addr (leafSlot (j+1)) := by
    rw [ptr,show 16#64 = addr 16 from rfl,Walk.plus,
      show leafSlot j+16 = leafSlot (j+1) by unfold leafSlot;omega]
  have p24 : a.getReg .x12 + 24#64 = addr (leafSlot (j+1)+8) := by
    rw [ptr,show 24#64 = addr 24 from rfl,Walk.plus,
      show leafSlot j+24 = leafSlot (j+1)+8 by unfold leafSlot;omega]
  have ob : b4c34Run.res.obligs a := by
    change accessValid (a.getReg .x12+24#64) 8 = true ∧ accessValid (a.getReg .x12+16#64) 8 = true ∧
      accessValid (a.getReg .x12+8#64) 8 = true ∧ accessValid (a.getReg .x12+0#64) 8 = true
    rw [p24,p16,p8,BitVec.add_zero,ptr]
    unfold leafSlot
    exact ⟨Aligned.valid ⟨by omega,by omega⟩,Aligned.valid ⟨by omega,by omega⟩,
      Aligned.valid ⟨by omega,by omega⟩,Aligned.valid ⟨by omega,by omega⟩⟩
  let u := b4c34Run.res.toState a
  have su : Readonly a u [.x11,.x12,.x13,.x15] 5 :=
    .pure (symRun_sound b4c34Run b4c34_at a rfl ob) rfl (SymState.regsPreserved rfl a _)
  refine ⟨u,sa.join su le_rfl (by simp) (by simp),rfl,?_,?_⟩
  · change Triple.mk (s.getMem (a.getReg .x12)) (s.getMem (a.getReg .x12+8#64)) 0 = _
    rw [p8,ptr];rfl
  · change Triple.mk (s.getMem (a.getReg .x12+16#64)) (s.getMem (a.getReg .x12+24#64)) 0 = _
    rw [p16,p24];rfl

def offsetRegs : List Reg := [.x10,.x11,.x12,.x16]

theorem tipIndex {s : MachineState} {ix l tr k i : ℕ}
    (coord : Coordinates s ix l tr k i) (hi : ix < 1024)
    (pc : s.pc = 0x4b84) (row : s.getReg .x21 = addr (treeAt ix 0))
    (deepMem : k ≠ 1 → s.getMem (addr (depthSlot l)) = addr (deep l)) :
    ∃ u, Readonly s u offsetRegs 14 ∧ u.pc = 0x4c24 ∧
      u.getReg .x10 = addr k ∧ u.getReg .x16 = addr i ∧
      u.getReg .x11 = addr (leafOffset l k i) := by
  have kPtr := rowField row 2 16#64 rfl
  have iPtr := rowField row 3 24#64 rfl
  have ob : b4b84Run.res.obligs s := by
    change accessValid (s.getReg .x21+16#64) 8 = true
    rw [kPtr];exact (tree_valid hi (by decide)).1.valid
  let a := b4b84Run.res.toState s
  have sa : Readonly s a offsetRegs 3 :=
    .pure (symRun_sound b4b84Run b4b84_at s pc ob) rfl (SymState.regsPreserved rfl s _)
  have height : a.getReg .x10 = addr k := by
    change s.getMem (s.getReg .x21+16#64) = _
    rw [kPtr,coord.height]
  have pa : a.pc = if k = 1 then 0x4b90 else 0x4bf8 := by
    change (if a.getReg .x10 != 1#64 then 0x4bf8 else 0x4b90) = _
    have eq : addr k = 1#64 ↔ k = 1 := by
      rw [BitVec.toNat_eq,addr_small (by have := coord.size;omega)];rfl
    simp only [height,bne_iff_ne,ne_eq,eq,ite_not]
  by_cases one : k = 1
  · rw [if_pos one] at pa
    have ok : b4b90Run.res.obligs a := by
      change accessValid (s.getReg .x21+24#64) 8 = true
      rw [iPtr];exact (tree_valid hi (by decide)).1.valid
    let b := b4b90Run.res.toState a
    have sb : Readonly a b offsetRegs 3 :=
      .pure (symRun_sound b4b90Run b4b90_at a pa ok) rfl (SymState.regsPreserved rfl a _)
    have index : b.getReg .x16 = addr i := by
      change s.getMem (s.getReg .x21+24#64) = _
      rw [iPtr,coord.index]
    refine ⟨b,sa.join sb (by decide) (by simp) (by simp),rfl,height,index,?_⟩
    change b.getReg .x16 <<< 1 = _
    rw [index,leafOffset,if_pos one,BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    simp only [addr,BitVec.toNat_ofNat];have := coord.width;omega
  · rw [if_neg one] at pa
    let b := b4bf8Run.res.toState a
    have sb : Readonly a b offsetRegs 6 :=
      .pure (symRun_sound b4bf8Run b4bf8_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x11 = addr (depthSlot l) := by
      change (s.getMem 1891664 <<< 3) + 16773336#64 = _
      rw [coord.globals.1];exact (depthPtr coord.layer).1
    have ok : b4c10Run.res.obligs b := by
      change accessValid (s.getReg .x21+24#64) 8 = true ∧ accessValid (b.getReg .x11+0#64) 8 = true
      rw [iPtr,BitVec.add_zero,ptr]
      exact ⟨(tree_valid hi (by decide)).1.valid,(depthPtr coord.layer).2.valid⟩
    let u := b4c10Run.res.toState b
    have su : Readonly b u offsetRegs 5 :=
      .pure (symRun_sound b4c10Run b4c10_at b rfl ok) rfl (SymState.regsPreserved rfl b _)
    have index : u.getReg .x16 = addr i := by
      change s.getMem (s.getReg .x21+24#64) = _
      rw [iPtr,coord.index]
    have ab : Readonly s b offsetRegs 9 := sa.join sb le_rfl (by simp) (by simp)
    refine ⟨u,ab.join su le_rfl (by simp) (by simp),rfl,height,index,?_⟩
    change (u.getReg .x16 <<< 1) + (s.getMem (b.getReg .x11) >>> 1) = _
    rw [index,ptr,deepMem one,leafOffset,if_neg one,depthOffset coord.layer coord.width]

theorem Source.tip {s : MachineState} {sp ix base n x y l tr k i : ℕ} {t : Tree}
    {left right : Node} (h : Source s sp ix base n x y t)
    (coord : Coordinates s ix l tr k i) (tip : s.getMem (addr (treeAt ix 4)) ≠ 0)
    (deepMem : k ≠ 1 → sp+192 ≤ 16773336 ∧ s.getMem (addr (depthSlot l)) = addr (deep l))
    (range : leafOffset l k i + 1 < 992)
    (leftData : (nodeAt s (leafSlot (leafOffset l k i))).Holds left)
    (rightData : (nodeAt s (leafSlot (leafOffset l k i+1))).Holds right) :
    Within signImage s (parent l tr k i n left right) 1671 (Inserted s sp ix base n x y t) := by
  obtain ⟨v,start⟩ := h.start
  have pc := start.pc
  rw [if_neg tip] at pc
  have hi := h.layout.2.2.1
  have coord' : Coordinates v ix l tr k i :=
    coord.move hi (fun q low => start.low q (by omega))
  have ok (ne : k ≠ 1) : v.getMem (addr (depthSlot l)) = addr (deep l) := by
    obtain ⟨high,read⟩ := deepMem ne
    exact (start.mem _ (.inr (by
      rw [(depthPtr coord.layer).2.nat];unfold depthSlot;omega))).trans read
  obtain ⟨a,sa,pa,height,index,slot⟩ := tipIndex coord' hi pc start.pending.row ok
  obtain ⟨u,su,pu,first,second⟩ := leafData range pa slot
  have ro : Readonly v u temps 23 := sa.join su le_rfl (by decide) (by decide)
  have pending := start.pending.ro ro
  have hold (j : ℕ) (hj : j < 992) : nodeAt a (leafSlot j) = nodeAt s (leafSlot j) := by
    have eq (q : Word) (low : q.toNat < 12859520) : a.getMem q = s.getMem q := by
      change a.mem q = _;rw [sa.mem];exact start.low q low
    rw [nodeAt,eq _ (by rw [addr,BitVec.toNat_ofNat];unfold leafSlot;omega),
      eq _ (by rw [addr,BitVec.toNat_ofNat];unfold leafSlot;omega)];rfl
  have input : SignerParent.Input u (addr sp) l tr k i n left right := by
    refine ⟨⟨pending.frame.rsp,pending.frame.fp,pending.frame.space.stack,?_,?_,?_,?_,?_⟩,pu,?_⟩
    · rw [su.pres _ (by decide),height,addr_small (by have := coord.size;omega)]
    · rw [su.pres _ (by decide),index,addr_small (by have := coord.width;omega)]
    · rw [su.pres _ (by decide),sa.pres _ (by decide),start.count,
        addr_small (by have := h.layout.1;omega)]
    · rw [first,hold _ (by omega)];exact leftData
    · rw [second,hold _ range];exact rightData
    · exact (coord'.move hi (by intro q _;unfold MachineState.getMem;rw [ro.mem])).globals
  have run := pending.finish coord.layer coord.tree coord.positive coord.size coord.width
    (by have := h.layout.1;omega) input
  obtain ⟨c,st,le⟩ := ro.steps
  have cost : 31+c ≤ 54 := by omega
  refine (Within.prefix_steps (start.steps.trans st) run cost cost).weaken le_rfl ?_
  intro f node result
  refine ⟨result.returned,u,?_,result⟩
  intro q away;change u.mem q = _;rw [ro.mem];exact start.mem q away

/-- A relation covering the actual leaf buffer at the start of insert. -/
def Leaves (s : MachineState) (xs : List Node) : Prop :=
  ∀ j, j < xs.length → (nodeAt s (leafSlot j)).Holds (xs.getD j 0)

theorem Source.tipContext {s : MachineState} {sp ix base n x y l k i : ℕ} {t : Tree}
    {pos : Pos} {xs : List Node} (h : Source s sp ix base n x y t)
    (coord : Coordinates s ix l (HT.tree pos l) k i)
    (tip : s.getMem (addr (treeAt ix 4)) ≠ 0) (shape : k = 1 ∨ deep l / 2 ≤ 2*i)
    (deepMem : k ≠ 1 → sp+192 ≤ 16773336 ∧ s.getMem (addr (depthSlot l)) = addr (deep l))
    (len : xs.length = N l) (range : leafOffset l k i + 1 < N l) (leaves : Leaves s xs) :
    let ctx := context pos l xs
    let pair := ctx.lv k i
    Within signImage s
      (S2769.merkleNodeOf <$> S2795.Scheme.hQuery (ctx.ask k i n pair.1 pair.2))
      1671 (Inserted s sp ix base n x y t) := by
  obtain ⟨a,b⟩ := leafOffset_spec coord.layer coord.positive shape
  have cap := (depthFacts coord.layer).2.2
  change Within signImage s
    (parent l (HT.tree pos l) k i n (xs.getD (leafAt l (k-1) (2*i)) 0)
      (xs.getD (leafAt l (k-1) (2*i+1)) 0)) _ _
  rw [a,b]
  exact h.tip coord tip deepMem (by omega) (leaves _ (by omega)) (leaves _ (by omega))

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Observable effects of a fresh insertion -/

def slotOwner (t : Tree) (n : ℕ) (node : Node) := (chosen t ⟨node.toNat,n+1⟩).id



def dupAfter (s : MachineState) (base n i : ℕ) (t : Tree) (node : Node) : BitVec 8 :=
  if lookup t node.toNat ≠ none ∧ (i = globalSlot base (slotOwner t n node) ∨ i = base+n)
  then 1 else if i = base+n then 0 else s.getByte (addr (dupAt i))

structure Fresh (s f : MachineState) (ix base n x y : ℕ) (t : Tree) (node : Node) : Prop where
  ret : Returned s f (base+n)
  value : Value f (base+n) node
  children : f.getMem (addr (childrenAt (base+n))) = Unwind.children x y
  count : f.getMem (addr (treeAt ix 7)) = addr (n+1)
  owner : ∀ i, i < 160000 → half f (ownerAt i) =
    if i = base+n then slotOwner t n node else half s (ownerAt i)
  flags : ∀ i, i < 160000 → f.getByte (addr (dupAt i)) = dupAfter s base n i t node
  dirty : f.getByte (addr dirtyFlag) =
    if lookup t node.toNat = none then s.getByte (addr dirtyFlag) else 1
  seen : Rep f (.seen ix base) (n+1) (insert t ⟨node.toNat,n+1⟩).tree

theorem Fresh.duplicate {s f : MachineState} {ix base n x y : ℕ} {t : Tree} {node : Node}
    (h : Fresh s f ix base n x y t node) :
    f.getByte (addr (dupAt (base+n))) = if lookup t node.toNat = none then 0 else 1 := by
  have cap := h.seen.layout.2.2.2.2
  rw [h.flags _ (by omega),dupAfter];simp only [or_true,and_true,ne_eq,if_true,ite_not]

theorem staged_owner (s : MachineState) {g i : ℕ} (hg : g < 160000) (hi : i < 160000)
    (x y : ℕ) : half (staged s g x y) (ownerAt i) = half s (ownerAt i) := by
  have ok := owner_valid hi
  have fp := ok.1.floor
  have val := (valueValid hg).2.2.2.2.1
  rw [staged,half,MachineState.getHalfword,
    stage_keep s hg _ _ _ _ _ (.inr (by omega)) (.inr (by omega))];rfl

theorem staged_dirty (s : MachineState) {g : ℕ} (hg : g < 160000) (x y : ℕ) :
    (staged s g x y).getByte (addr dirtyFlag) = s.getByte (addr dirtyFlag) := by
  have fp := dirtyValid.floor
  have lo := (valueValid hg).2.2.2.1
  have val : dirtyFlag = 1891688 := rfl
  rw [staged,MachineState.getByte,
    stage_keep s hg _ _ _ _ _ (.inl (by omega)) (.inl (by omega))];rfl

theorem staged_dup (s : MachineState) {g i : ℕ} (hg : g < 160000) (hi : i < 160000)
    (x y : ℕ) : (staged s g x y).getByte (addr (dupAt i)) =
    if i = g then 0 else s.getByte (addr (dupAt i)) := by
  by_cases eq : i = g
  · rw [if_pos eq,eq];exact (stage_data s hg x y _ _).2.2.2
  have sep : addr (dupAt g) ≠ addr (dupAt i) := by
    rw [ne_eq,BitVec.toNat_eq,(dupValid hg).nat,(dupValid hi).nat];unfold dupAt;omega
  have pos := (dupValid hi).floor
  have d : dupAt i = 9225616+i := rfl
  obtain ⟨a,b,c,lo,up,k⟩ := valueValid hg
  rw [if_neg eq,staged,stage,flag,getByte_setByte_ne _ _ _ _ (Ne.symm sep),MachineState.getByte,
    writeValue_mem,if_neg (by rw [BitVec.toNat_eq,c.nat];omega),
    if_neg (by rw [BitVec.toNat_eq,b.nat];omega),if_neg (by rw [BitVec.toNat_eq,a.nat];omega)]
  rfl

def Below (s u : MachineState) := ∀ q : Word, q.toNat + 8 ≤ 9705616 → u.getMem q = s.getMem q

theorem Below.owner {s u : MachineState} (h : Below s u) {i : ℕ} (hi : i < 160000) :
    half u (ownerAt i) = half s (ownerAt i) := by
  have p := owner_valid hi
  rw [half,MachineState.getHalfword,h _ (by rw [p.1.floor];omega)];rfl

theorem Below.dup {s u : MachineState} (h : Below s u) {i : ℕ} (hi : i < 160000) :
    u.getByte (addr (dupAt i)) = s.getByte (addr (dupAt i)) := by
  rw [MachineState.getByte,h _ (by rw [(dupValid hi).floor];unfold dupAt;omega)];rfl

theorem Below.dirty {s u : MachineState} (h : Below s u) :
    u.getByte (addr dirtyFlag) = s.getByte (addr dirtyFlag) := by
  rw [MachineState.getByte,h _ (by decide)];rfl

theorem Completed.fresh {s u f : MachineState} {sp ix base n x y : ℕ} {t : Tree} {node : Node}
    (h : Completed s u sp ix base n x y t f node) (space : Space sp) (mem : Below s u) :
    Fresh s f ix base n x y t node := by
  obtain ⟨a,b,c,z,hash,stage,mb⟩ := h.trace
  obtain ⟨v,_,mv,seen⟩ := stage.body
  have cap := seen.array.layout.2.2.2.2
  have hg : base+n < 160000 := by omega
  have low := space.below.extra
  have old : Below s a := fun q inside =>
    (hash.mem q (.inl (by rw [space.nat];omega))).trans (mem q inside)
  have owner : z.owner = slotOwner t n node := by
    rw [seen.verified.matchesRun.owner,hash.value];rfl
  have byte (q : Word) : f.getByte q = b.getByte q := by
    unfold MachineState.getByte MachineState.getMem;rw [mb]
  have read (q : Word) : f.getMem q = b.getMem q := by unfold MachineState.getMem;rw [mb]
  have flags (q : Word) : v.getByte q = (staged a (base+n) x y).getByte q := by
    unfold MachineState.getByte MachineState.getMem;rw [mv]
  refine ⟨h.returned,?_,(read _).trans stage.child,(read _).trans seen.count,?_,?_,?_,?_⟩
  · rw [Value,nodeAt,read,read,stage.first,stage.second];exact hash.node
  · intro i hi
    have eq : half f (ownerAt i) = half b (ownerAt i) := by
      unfold half MachineState.getHalfword MachineState.getMem;rw [mb]
    have vs : half v (ownerAt i) = half (staged a (base+n) x y) (ownerAt i) := by
      unfold half MachineState.getHalfword MachineState.getMem;rw [mv]
    rw [eq,seen.owners _ hi,owner,vs,staged_owner _ hg hi,old.owner hi]
  · intro i hi
    rw [byte,seen.flags _ hi,hash.value,owner,flags,staged_dup _ hg hi,old.dup hi];rfl
  · rw [byte,seen.dirty,hash.value,flags,staged_dirty _ hg,old.dirty]
  · have rep := rep_mem seen.dictionary mb
    rw [hash.value] at rep
    exact rep

theorem Inserted.fresh {s f : MachineState} {sp ix base n x y : ℕ} {t : Tree} {node : Node}
    (h : Inserted s sp ix base n x y t f node) (space : Space sp) :
    Fresh s f ix base n x y t node := by
  obtain ⟨u,mem,done⟩ := h.trace
  exact done.fresh space (fun q lo => mem q (.inl (by have := space.below.extra;omega)))

theorem BatchFresh.fresh {s f : MachineState} {sp ix base n x y : ℕ} {t pt : Tree} {node : Node}
    (h : BatchFresh s sp ix base n x y t pt f node) :
    Fresh s f ix base n x y t node := by
  obtain ⟨w,v,c,z,r,ch,u,m,done⟩ := h.trace
  have space := r.pending.frame.space
  have low := space.below.extra
  have layout := r.batch.array.layout
  apply done.fresh space
  intro q hq
  have away : OutsideWord .pairs (n+1) sp q := by
    refine ⟨.inl (by omega),.inl hq,.inl (by simp only [Table.links];omega),?_⟩
    intro _
    have a := layout.key (i := n+1) ⟨by omega,le_rfl⟩
    rw [ne_eq,BitVec.toNat_eq,a.1.nat,Table.keyAt];omega
  change u.mem q = _
  rw [m]
  exact (ch.frame layout away).trans (r.opened q (.inl (by omega)))

/-! ## Preservation of unrelated dictionaries and the outer frame -/

theorem stage_free {d : Table} {ix base n k : ℕ}
    (layout : Layout (.seen ix base) (n+1)) (valid : Layout d k)
    (apart : Apart d k (.seen ix base) (n+1)) : Unused d k (base+n) := by
  obtain ⟨_,_,_,hb,high⟩ := layout
  cases d with
  | pairs => exact Unused.pairs (by omega) _
  | seen j start =>
    intro i hi
    simp only [keyWidth,if_true,Table.keyAt,valueAt]
    simp only [Apart] at apart
    unfold Memory.Index at hi
    have := valid.2.2.2.1
    omega

theorem Completed.other {s u f : MachineState} {sp ix base n x y k : ℕ} {t p : Tree}
    {node : Node} {d : Table} (h : Completed s u sp ix base n x y t f node)
    (space : Space sp) (apart : Apart d k (.seen ix base) (n+1)) (rep : Rep u d k p) :
    Rep f d k p := by
  obtain ⟨a,b,c,z,hash,stage,mb⟩ := h.trace
  obtain ⟨v,_,mv,seen⟩ := stage.body
  obtain ⟨w,changes,mem⟩ := seen.writes
  have layout := seen.array.layout
  have cap := layout.2.2.2.2
  have low := space.below.extra
  have ra : Rep a d k p := rep.stable
    (fun q _ hi => hash.mem q (.inl (by rw [space.nat];omega)))
  have rv : Rep v d k p := rep_mem
    (Rep.stage ra (g := base+n) (by omega) (stage_free layout rep.layout apart) x y _ _) mv
  have rw' := changes.other space.below layout apart rv
  have published := Rep.sparse rw' (publishSeen_sparse w layout seen.verified.owner.2.1)
  exact rep_mem published (mb.trans mem)

theorem Inserted.other {s f : MachineState} {sp ix base n x y k : ℕ} {t p : Tree}
    {node : Node} {d : Table} (h : Inserted s sp ix base n x y t f node)
    (space : Space sp) (apart : Apart d k (.seen ix base) (n+1)) (rep : Rep s d k p) :
    Rep f d k p := by
  obtain ⟨u,mem,done⟩ := h.trace
  exact done.other space apart
    (rep.stable (fun q _ hi => mem q (.inl (by have := space.below.extra;omega))))

theorem BatchFresh.other {s f : MachineState} {sp ix base n x y k : ℕ} {t pt p : Tree}
    {node : Node} {d : Table} (h : BatchFresh s sp ix base n x y t pt f node)
    (apart : Apart d k (.seen ix base) (n+1)) (other : Apart d k .pairs (n+1))
    (rep : Rep s d k p) : Rep f d k p := by
  obtain ⟨w,v,c,z,r,ch,u,m,done⟩ := h.trace
  have space := r.pending.frame.space
  have rw' : Rep w d k p := rep.stable
    (fun q _ hi => r.opened q (.inl (by have := space.below.extra;omega)))
  exact done.other space apart (rep_mem (ch.other space.below r.batch.array.layout other rw') m)

theorem BatchFresh.pairs {s f : MachineState} {sp ix base n x y : ℕ} {t pt : Tree}
    {node : Node} (h : BatchFresh s sp ix base n x y t pt f node) :
    Rep f .pairs (n+1) (insert pt ⟨pairInput s x y,n+1⟩).tree := by
  obtain ⟨w,v,c,z,r,_,u,m,done⟩ := h.trace
  have rep := rep_mem r.batch.dictionary m
  rw [r.key] at rep
  exact done.other r.pending.frame.space trivial rep

theorem Completed.above {s u f : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    {node : Node} (h : Completed s u sp ix base n x y t f node)
    (space : Space sp) (q : Word) (hq : sp+104 ≤ q.toNat) :
    f.getMem q = u.getMem q := by
  obtain ⟨a,b,c,z,hash,stage,mb⟩ := h.trace
  change f.mem q = _
  rw [mb]
  exact (StageResult.stack stage space.below q (by omega)).trans
    (hash.mem q (.inr (by rw [space.nat];omega)))

theorem Inserted.above {s f : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    {node : Node} (h : Inserted s sp ix base n x y t f node)
    (space : Space sp) (q : Word) (hq : sp+192 ≤ q.toNat) :
    f.getMem q = s.getMem q := by
  obtain ⟨u,mem,done⟩ := h.trace
  exact (done.above space q (by omega)).trans (mem q (.inr hq))

theorem BatchFresh.above {s f : MachineState} {sp ix base n x y : ℕ} {t pt : Tree}
    {node : Node} (h : BatchFresh s sp ix base n x y t pt f node)
    (q : Word) (hq : sp+192 ≤ q.toNat) : f.getMem q = s.getMem q := by
  obtain ⟨w,v,c,z,r,ch,u,m,done⟩ := h.trace
  have space := r.pending.frame.space
  have low := space.below.extra
  rw [done.above space q (by omega)]
  change u.mem q = _
  rw [m]
  exact (ch.word r.batch.array.layout q (.inr (by omega)) (.inr (by omega))).trans
    (r.opened q (.inr hq))

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerMore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree SignerInsert
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b4a48Code : List (BitVec 32) := [
  0x00451593#32, 0x00751613#32, 0x40b605b3#32, 0x0026a637#32,
  0x17860613#32, 0x00b605b3#32]
shrincs_block b4a48Run := symRun {noAlias := true} b4a48Code 0x4a48#64 6
theorem b4a48_at : CodeAt signImage 0x4a48#64 b4a48Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4a60Code : List (BitVec 32) := [
  0x0385b603#32, 0x0005b683#32, 0x02d67663#32]
shrincs_block b4a60Run := symRun {noAlias := true} b4a60Code 0x4a60#64 3
theorem b4a60_at : CodeAt signImage 0x4a60#64 b4a60Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4a6cCode : List (BitVec 32) := [
  0xfe010113#32, 0x00113c23#32, 0x00813823#32, 0x00913423#32,
  0x02010413#32, 0x0205b583#32, 0x00058c63#32]
shrincs_block b4a6cRun := symRun {noAlias := true} b4a6cCode 0x4a6c#64 7
theorem b4a6c_at : CodeAt signImage 0x4a6c#64 b4a6cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4a88Code : List (BitVec 32) := [
  0x00000593#32, 0x00000613#32, 0x02c0006f#32]
shrincs_block b4a88Run := symRun {noAlias := true} b4a88Code 0x4a88#64 3
theorem b4a88_at : CodeAt signImage 0x4a88#64 b4a88Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4a94Code : List (BitVec 32) := [
  0x00000513#32, 0x00008067#32]
shrincs_block b4a94Run := symRun {noAlias := true} b4a94Code 0x4a94#64 2
theorem b4a94_at : CodeAt signImage 0x4a94#64 b4a94Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4a9cCode : List (BitVec 32) := [
  0x00050493#32, 0xfffff097#32, 0x214080e7#32]
shrincs_block b4a9cRun := symRun {noAlias := true} b4a9cCode 0x4a9c#64 3
theorem b4a9c_at : CodeAt signImage 0x4a9c#64 b4a9cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4aa8Code : List (BitVec 32) := [
  0x00050593#32, 0x0005051b#32, 0x04050263#32]
shrincs_block b4aa8Run := symRun {noAlias := true} b4aa8Code 0x4aa8#64 3
theorem b4aa8_at : CodeAt signImage 0x4aa8#64 b4aa8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4ab4Code : List (BitVec 32) := [
  0x0205d613#32, 0x00048513#32]
shrincs_block b4ab4Run := symRun {noAlias := true} b4ab4Code 0x4ab4#64 2
theorem b4ab4_at : CodeAt signImage 0x4ab4#64 b4ab4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4abcCode : List (BitVec 32) := [
  0x0005859b#32, 0x0006061b#32, 0x00000693#32, 0x00000097#32,
  0x040080e7#32]
shrincs_block b4abcRun := symRun {noAlias := true} b4abcCode 0x4abc#64 5
theorem b4abc_at : CodeAt signImage 0x4abc#64 b4abcCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4ad0Code : List (BitVec 32) := [
  0x02051593#32, 0x0205d593#32, 0x008cc637#32, 0x59060613#32,
  0x00b605b3#32]
shrincs_block b4ad0Run := symRun {noAlias := true} b4ad0Code 0x4ad0#64 5
theorem b4ad0_at : CodeAt signImage 0x4ad0#64 b4ad0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4ae4Code : List (BitVec 32) := [
  0x0005c583#32]
theorem b4ae4_at : CodeAt signImage 0x4ae4#64 b4ae4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b4ae4_fetch (s : MachineState) (h : s.pc = 0x4ae4) :
    fetch signImage s = some (.base (.LBU .x11 .x11 0)) := by
  rw [CodeAt.fetch_at b4ae4_at 0 0x0005c583#32 rfl s h];rfl

def b4ae8Code : List (BitVec 32) := [
  0x00b035b3#32, 0xfff5859b#32, 0x00a5f533#32]
shrincs_block b4ae8Run := symRun {noAlias := true} b4ae8Code 0x4ae8#64 3
theorem b4ae8_at : CodeAt signImage 0x4ae8#64 b4ae8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4af4Code : List (BitVec 32) := [
  0x01813083#32, 0x01013403#32, 0x00813483#32, 0x02010113#32,
  0x00008067#32]
shrincs_block b4af4Run := symRun {noAlias := true} b4af4Code 0x4af4#64 5
theorem b4af4_at : CodeAt signImage 0x4af4#64 b4af4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Signer more and its 32-byte caller frame -/

/-- sp is the low end of the nested insert frame. The frame used by more
occupies cells 24 through 27, with its saved registers in 25 through 27. -/
structure Space (sp : ℕ) : Prop where
  below : Unwind.Room sp
  stack : room (addr sp) 28

theorem Space.inner {sp : ℕ} (h : Space sp) : SignerInsert.Space sp :=
  ⟨h.below,by have pair := h.stack;unfold room at *;omega⟩

def allowed : List Reg := .x1 :: .x9 :: Unwind.clobbers
def locals : List Reg := .x2 :: .x8 :: allowed

structure Frame (s u : MachineState) (sp : ℕ) : Prop where
  space : Space sp
  outer : s.getReg .x2 = cell (addr sp) 28
  rsp : u.getReg .x2 = cell (addr sp) 24
  ra : u.getMem (cell (addr sp) 27) = s.getReg .x1
  fp : u.getMem (cell (addr sp) 26) = s.getReg .x8
  tmp : u.getMem (cell (addr sp) 25) = s.getReg .x9
  keep : RegsPreserved locals s u

theorem Frame.move {s u v : MachineState} {sp : ℕ} (h : Frame s u sp)
    (r : RegsPreserved allowed u v)
    (m : ∀ q : Word, sp+192 ≤ q.toNat → v.getMem q = u.getMem q) : Frame s v sp := by
  have eq (j : ℕ) (lo : 24 ≤ j) (hi : j ≤ 28) :
      v.getMem (cell (addr sp) j) = u.getMem (cell (addr sp) j) :=
    m _ (by rw [cell_nat h.space.stack hi,h.space.inner.nat];omega)
  exact ⟨h.space,h.outer,(r _ (by decide)).trans h.rsp,(eq _ (by decide) (by decide)).trans h.ra,
    (eq _ (by decide) (by decide)).trans h.fp,(eq _ (by decide) (by decide)).trans h.tmp,
    h.keep.trans r (by simp) (by decide)⟩

theorem Frame.same {s u v : MachineState} {sp : ℕ} (h : Frame s u sp)
    (r : RegsPreserved allowed u v) (m : v.mem = u.mem) : Frame s v sp :=
  h.move r (by intro _ _;unfold MachineState.getMem;rw [m])

private theorem baseAdd (p : Word) (j : ℕ) (off : Word) (eq : off = addr (8*j)) :
    cell p 24 + off = cell p (24+j) := by
  rw [eq];simp only [cell,BitVec.add_assoc,addr,← bv_ofNat_add,Nat.mul_add]

theorem leave {s v : MachineState} {sp g : ℕ} (h : Frame s v sp)
    (pc : v.pc = 0x4af4) (id : v.getReg .x10 = addr g) :
    ∃ u, Steps signImage v 5 5 u ∧ Returned s u g ∧ u.mem = v.mem := by
  have ob : b4af4Run.res.obligs v := by
    simp only [Result.obligs,b4af4Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.rsp]
    rw [baseAdd _ 1 8#64 rfl,baseAdd _ 2 16#64 rfl,baseAdd _ 3 24#64 rfl]
    exact ⟨cell_valid h.space.stack (by decide),cell_valid h.space.stack (by decide),
      cell_valid h.space.stack (by decide)⟩
  have ra : v.getMem (v.getReg .x2 + 24#64) = s.getReg .x1 := by
    rw [h.rsp,baseAdd _ 3 24#64 rfl];exact h.ra
  have fp : v.getMem (v.getReg .x2 + 16#64) = s.getReg .x8 := by
    rw [h.rsp,baseAdd _ 2 16#64 rfl];exact h.fp
  have tmp : v.getMem (v.getReg .x2 + 8#64) = s.getReg .x9 := by
    rw [h.rsp,baseAdd _ 1 8#64 rfl];exact h.tmp
  have rsp : v.getReg .x2 + 32#64 = s.getReg .x2 := by
    rw [h.rsp,h.outer,baseAdd _ 4 32#64 rfl]
  let u := b4af4Run.res.toState v
  have st : Steps signImage v 5 5 u := symRun_sound b4af4Run b4af4_at v pc ob
  have ru : RegsPreserved [.x1,.x2,.x8,.x9] v u := SymState.regsPreserved rfl v _
  refine ⟨u,st,⟨?_,id,?_⟩,rfl⟩
  · change v.getMem (v.getReg .x2 + 24#64) &&& ~~~1#64 = _
    rw [ra]
  intro r hr
  by_cases saved : r ∈ [.x1,.x2,.x8,.x9]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
    rcases saved with rfl|rfl|rfl|rfl
    · exact ra
    · exact rsp
    · exact fp
    · exact tmp
  · have ne : r ∉ locals := by simp [locals,allowed] at saved ⊢;tauto
    exact (ru _ saved).trans (h.keep _ ne)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerMore

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerMore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree SignerInsert
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Capacity test and the branch to fill -/

structure Request (s : MachineState) (ix n cap : ℕ) : Prop where
  pc : s.pc = 0x4a48
  tree : s.getReg .x10 = addr ix
  high : ix < 1024
  count : (s.getMem (addr (treeAt ix 7))).toNat = n
  limit : (s.getMem (addr (treeAt ix 0))).toNat = cap

theorem Request.check {s : MachineState} {ix n cap : ℕ} (h : Request s ix n cap) :
    ∃ v, Steps signImage s 9 9 v ∧
      v.pc = (if n < cap then 0x4a6c else 0x4a94) ∧
      v.getReg .x11 = addr (treeAt ix 0) ∧ v.getReg .x10 = addr ix ∧
      RegsPreserved Unwind.clobbers s v ∧ v.mem = s.mem := by
  let a := b4a48Run.res.toState s
  have sa : Steps signImage s 6 6 a := symRun_sound b4a48Run b4a48_at s h.pc (by trivial)
  have ra : RegsPreserved Unwind.clobbers s a := SymState.regsPreserved rfl s _
  have row : a.getReg .x11 = addr (treeAt ix 0) := by
    change ((s.getReg .x10 <<< 7)-(s.getReg .x10 <<< 4))+2531704#64 = _
    rw [h.tree];exact rowPtr ix
  have count : a.getReg .x11 + 56#64 = addr (treeAt ix 7) := by
    rw [row,show 56#64 = addr 56 from rfl,Walk.plus];rfl
  have ob : b4a60Run.res.obligs a := by
    change accessValid (a.getReg .x11+0#64) 8 = true ∧ accessValid (a.getReg .x11+56#64) 8 = true
    rw [count,BitVec.add_zero,row]
    exact ⟨(tree_valid h.high (by decide)).1.valid,(tree_valid h.high (by decide)).1.valid⟩
  let v := b4a60Run.res.toState a
  have sv : Steps signImage a 3 3 v := symRun_sound b4a60Run b4a60_at a rfl ob
  have rv : RegsPreserved Unwind.clobbers a v := SymState.regsPreserved rfl a _
  refine ⟨v,sa.trans sv,?_,row,h.tree,ra.trans rv (by simp) (by simp),rfl⟩
  change (if !(s.getMem (a.getReg .x11+56#64)).ult (s.getMem (a.getReg .x11))
    then 0x4a94 else 0x4a6c) = _
  rw [count,row,BitVec.ult,h.count,h.limit]
  by_cases yes : n < cap <;> simp [yes]

theorem Request.full {s : MachineState} {ix n cap : ℕ}
    (h : Request s ix n cap) (no : cap ≤ n) :
    ∃ u, Steps signImage s 11 11 u ∧ Returned s u 0 ∧ u.mem = s.mem := by
  obtain ⟨v,st,pc,_,_,regs,m⟩ := h.check
  rw [if_neg (by omega)] at pc
  let u := b4a94Run.res.toState v
  have su : Steps signImage v 2 2 u := symRun_sound b4a94Run b4a94_at v pc (by trivial)
  have ru : RegsPreserved Unwind.clobbers v u := SymState.regsPreserved rfl v _
  refine ⟨u,st.trans su,⟨?_,rfl,regs.trans ru (by simp) (by simp)⟩,m⟩
  change v.getReg .x1 &&& ~~~1#64 = _
  rw [regs _ (by decide)]

private theorem back (p : Word) (j : ℕ) (off : Word)
    (he : off = BitVec.ofNat 64 (2^64-224+8*j)) :
    cell p 28 + off = cell p j := by
  rw [he]
  simp only [cell,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem save {s v : MachineState} {sp ix : ℕ} (space : Space sp)
    (rsp : s.getReg .x2 = cell (addr sp) 28) (hi : ix < 1024)
    (pc : v.pc = 0x4a6c) (row : v.getReg .x11 = addr (treeAt ix 0))
    (r : RegsPreserved Unwind.clobbers s v) (m : v.mem = s.mem) :
    ∃ u, Steps signImage v 7 7 u ∧ Frame s u sp ∧
      u.pc = (if s.getMem (addr (treeAt ix 4)) = 0 then 0x4a9c else 0x4a88) ∧
      u.getReg .x10 = v.getReg .x10 ∧ Search.Stable s u (sp+200) (sp+224) := by
  have ptr := (r .x2 (by decide)).trans rsp
  have addr4 : v.getReg .x11 + 32#64 = addr (treeAt ix 4) := by
    rw [row,show 32#64 = addr 32 from rfl,Walk.plus];rfl
  have p25 := back (addr sp) 25 18446744073709551592#64 rfl
  have p26 := back (addr sp) 26 18446744073709551600#64 rfl
  have p27 := back (addr sp) 27 18446744073709551608#64 rfl
  have low := space.below.extra
  have a := tree_valid hi (f := 4) (by decide)
  have disjoint (j : ℕ) (hj : j ≤ 28) :
      addr (treeAt ix 4) ≠ cell (addr sp) j := by
    rw [ne_eq,BitVec.toNat_eq,a.1.nat,cell_nat space.stack hj,space.inner.nat];omega
  have ob : b4a6cRun.res.obligs v := by
    simp only [Result.obligs,b4a6cRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,
      p25,p26,p27,addr4]
    exact ⟨disjoint 27 (by decide),disjoint 26 (by decide),disjoint 25 (by decide),a.1.valid,
      cell_valid space.stack (by decide),cell_valid space.stack (by decide),cell_valid space.stack (by decide)⟩
  let u := b4a6cRun.res.toState v
  have su : Steps signImage v 7 7 u := symRun_sound b4a6cRun b4a6c_at v pc ob
  have ru : RegsPreserved locals v u := SymState.regsPreserved rfl v _
  have mem (q : Word) : u.getMem q =
      if q = cell (addr sp) 25 then s.getReg .x9 else
      if q = cell (addr sp) 26 then s.getReg .x8 else
      if q = cell (addr sp) 27 then s.getReg .x1 else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,b4a6cRun.res,memEval,Addr.eval,E.eval,
      ptr,p25,p26,p27,r .x9 (by decide),r .x8 (by decide),r .x1 (by decide)]
    unfold MachineState.getMem;rw [m]
  have n27 := cell_ne space.stack (i := 27) (j := 25) (by decide) (by decide) (by decide)
  have n26 := cell_ne space.stack (i := 26) (j := 25) (by decide) (by decide) (by decide)
  have n276 := cell_ne space.stack (i := 27) (j := 26) (by decide) (by decide) (by decide)
  refine ⟨u,su,⟨space,rsp,?_,?_,?_,?_,r.trans ru (by decide) (by simp)⟩,?_,rfl,?_⟩
  · change v.getReg .x2 + 18446744073709551584#64 = _
    rw [ptr,back _ 24 18446744073709551584#64 rfl]
  · rw [mem,if_neg n27,if_neg n276,if_pos rfl]
  · rw [mem,if_neg n26,if_pos rfl]
  · rw [mem,if_pos rfl]
  · change (if v.getMem (v.getReg .x11 + 32#64) == (0 : Word) then 0x4a9c else 0x4a88) = _
    simp only [addr4,beq_iff_eq,MachineState.getMem,m]
  · intro q outside
    have ne (j : ℕ) (lo : 25 ≤ j) (hj : j ≤ 27) : q ≠ cell (addr sp) j := by
      rw [ne_eq,BitVec.toNat_eq,cell_nat space.stack (by omega),space.inner.nat];omega
    rw [mem,if_neg (ne _ (by decide) (by decide)),if_neg (ne _ (by decide) (by decide)),
      if_neg (ne _ (by decide) (by decide))]

theorem Request.start {s : MachineState} {sp ix n cap : ℕ}
    (h : Request s ix n cap) (yes : n < cap) (space : Space sp)
    (rsp : s.getReg .x2 = cell (addr sp) 28) :
    ∃ u, Steps signImage s 16 16 u ∧ Frame s u sp ∧
      u.pc = (if s.getMem (addr (treeAt ix 4)) = 0 then 0x4a9c else 0x4a88) ∧
      u.getReg .x10 = addr ix ∧ Search.Stable s u (sp+200) (sp+224) := by
  obtain ⟨v,st,pc,row,arg,r,m⟩ := h.check
  rw [if_pos yes] at pc
  obtain ⟨u,su,frame,pu,id,mem⟩ := save space rsp h.high pc row r m
  exact ⟨u,st.trans su,frame,pu,id.trans arg,mem⟩

theorem fetchDup {s : MachineState} {g : ℕ} (hg : g < 160000)
    (pc : s.pc = 0x4ae4) (p : s.getReg .x11 = addr (dupAt g)) :
    Steps signImage s 1 1
      ((s.setReg .x11 ((s.getByte (addr (dupAt g))).zeroExtend 64)).setPC 0x4ae8) := by
  have hs : ordinaryStep s (.base (.LBU .x11 .x11 0)) =
      some ((s.setReg .x11 ((s.getByte (addr (dupAt g))).zeroExtend 64)).setPC 0x4ae8) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,show signExtend12 0#12 = (0 : Word) from rfl,
      p,(dupValid hg).valid,execInstrBr,pc]
  exact Steps.step (b4ae4_fetch s pc) hs (Steps.refl _)

theorem checkDup {s v : MachineState} {sp g : ℕ} {q : Prop} [Decidable q]
    (h : Frame s v sp) (hg : g < 160000) (pc : v.pc = 0x4ad0)
    (id : v.getReg .x10 = addr g)
    (flag : v.getByte (addr (dupAt g)) = if q then 0 else 1) :
    ∃ f, Steps signImage v 14 14 f ∧ Returned s f (if q then g else 0) ∧
      f.mem = v.mem := by
  let a := b4ad0Run.res.toState v
  have sa : Steps signImage v 5 5 a := symRun_sound b4ad0Run b4ad0_at v pc (by trivial)
  have ra : RegsPreserved allowed v a := SymState.regsPreserved rfl v _
  have ptr : a.getReg .x11 = addr (dupAt g) := by
    change (v.getReg .x10 <<< 32 >>> 32) + 9225616#64 = _
    rw [id,low32 hg (by rw [addr,BitVec.toNat_ofNat];omega),add_comm];exact Walk.plus 9225616 _
  let b := (a.setReg .x11 ((a.getByte (addr (dupAt g))).zeroExtend 64)).setPC 0x4ae8
  have sb : Steps signImage a 1 1 b := fetchDup hg rfl ptr
  have rb : RegsPreserved allowed a b := by
    intro r hr
    have ne : Reg.x11 ≠ r := by intro e;subst r;exact hr (by decide)
    unfold b
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ ne]
  let u := b4ae8Run.res.toState b
  have su : Steps signImage b 3 3 u := symRun_sound b4ae8Run b4ae8_at b rfl (by trivial)
  have ru : RegsPreserved allowed b u := SymState.regsPreserved rfl b _
  have frame := ((h.same ra rfl).same rb rfl).same ru rfl
  have val : u.getReg .x10 = addr (if q then g else 0) := by
    change (BinOp.w WordOp.add).eval
      (BinOp.sltu.eval 0#64 ((v.getByte (addr (dupAt g))).zeroExtend 64))
      18446744073709551615#64 &&& v.getReg .x10 = _
    rw [flag,id]
    split
    · change BitVec.allOnes 64 &&& addr g = _
      rw [BitVec.allOnes_and]
    · change 0#64 &&& addr g = _
      rw [BitVec.zero_and];rfl
  obtain ⟨f,st,ret,m⟩ := leave frame rfl val
  exact ⟨f,((sa.trans sb).trans su).trans st,ret,m⟩

/-! ## Delivering the child indices to insert -/

structure AtInsert (s v : MachineState) (sp ix x y : ℕ) : Prop where
  frame : Frame s v sp
  pc : v.pc = 0x4b08
  ra : v.getReg .x1 = 0x4ad0
  tree : v.getReg .x10 = addr ix
  left : (v.getReg .x11).toNat % 2^32 = x
  right : (v.getReg .x12).toNat % 2^32 = y
  batch : v.getReg .x13 = 0

theorem signed32 {v : Word} {x : ℕ} (h : v.toNat % 2^32 = x) (hx : x < 160000) :
    (v.truncate 32 + (0#64).truncate 32).signExtend 64 = addr x := by
  have small : (BitVec.ofNat 32 x).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat];omega
  rw [truncate_eq h,show (0#64).truncate 32 = 0#32 from rfl,BitVec.add_zero,
    BitVec.signExtend_eq_setWidth_of_msb_false small,BitVec.toNat_eq,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat,addr,BitVec.toNat_ofNat];omega

theorem toInsert {s u : MachineState} {sp ix x y : ℕ}
    (frame : Frame s u sp) (pc : u.pc = 0x4abc) (id : u.getReg .x10 = addr ix)
    (hx : x < 160000) (hy : y < 160000) (lx : (u.getReg .x11).toNat % 2^32 = x)
    (ry : (u.getReg .x12).toNat % 2^32 = y) :
    ∃ v, Steps signImage u 5 5 v ∧ AtInsert s v sp ix x y ∧ v.mem = u.mem := by
  let v := b4abcRun.res.toState u
  have st : Steps signImage u 5 5 v := symRun_sound b4abcRun b4abc_at u pc (by trivial)
  have r : RegsPreserved allowed u v := SymState.regsPreserved rfl u _
  have left : v.getReg .x11 = addr x := signed32 lx hx
  have right : v.getReg .x12 = addr y := signed32 ry hy
  refine ⟨v,st,⟨frame.same r rfl,rfl,rfl,id,?_,?_,rfl⟩,rfl⟩
  · rw [left,addr,BitVec.toNat_ofNat];omega
  · rw [right,addr,BitVec.toNat_ofNat];omega

theorem Request.toTip {s : MachineState} {sp ix n cap : ℕ}
    (h : Request s ix n cap) (yes : n < cap) (space : Space sp)
    (rsp : s.getReg .x2 = cell (addr sp) 28) (tip : s.getMem (addr (treeAt ix 4)) ≠ 0) :
    ∃ v, Steps signImage s 24 24 v ∧ AtInsert s v sp ix 0 0 ∧
      Search.Stable s v (sp+200) (sp+224) := by
  obtain ⟨u,st,frame,pc,id,mem⟩ := h.start yes space rsp
  rw [if_neg tip] at pc
  let a := b4a88Run.res.toState u
  have sa : Steps signImage u 3 3 a := symRun_sound b4a88Run b4a88_at u pc (by trivial)
  have ra : RegsPreserved allowed u a := SymState.regsPreserved rfl u _
  obtain ⟨v,sv,call,m⟩ := toInsert (frame.same ra rfl) rfl id
    (by decide : 0 < 160000) (by decide : 0 < 160000) rfl rfl
  refine ⟨v,(st.trans sa).trans sv,call,?_⟩
  intro q away;change v.mem q = _;rw [m];exact mem q away

structure Row (s : MachineState) (ix base n : ℕ) (t : Tree) : Prop where
  layout : Layout (.seen ix base) (n+1)
  seen : Rep s (.seen ix base) n t
  baseMem : s.getMem (addr (treeAt ix 5)) = addr base
  count : s.getMem (addr (treeAt ix 7)) = addr n

theorem Row.move {s v : MachineState} {ix base n : ℕ} {t : Tree}
    (h : Row s ix base n t) (keep : ∀ q : Word, q.toNat < 12859520 → v.getMem q = s.getMem q) :
    Row v ix base n t := by
  have b := tree_valid h.layout.2.2.1 (f:=5) (by decide)
  have c := tree_valid h.layout.2.2.1 (f:=7) (by decide)
  exact ⟨h.layout,h.seen.stable (fun q _ hi => keep q (by omega)),
    (keep _ (by rw [b.1.nat];omega)).trans h.baseMem,
    (keep _ (by rw [c.1.nat];omega)).trans h.count⟩

theorem AtInsert.source {s v : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : AtInsert s v sp ix x y) (row : Row v ix base n t) :
    SignerInsert.Source v sp ix base n x y t :=
  ⟨h.frame.space.inner,row.layout,row.seen,h.pc,h.frame.rsp,h.tree,h.left,h.right,
    row.baseMem,row.count⟩

def outcome (t : Tree) (node : Node) (g : ℕ) :=
  if lookup t node.toNat = none then g else 0

structure Outcome (s v : MachineState) (sp ix base n x y : ℕ) (t : Tree)
    (f : MachineState) (node : Node) : Prop where
  result : Returned s f (outcome t node (base+n))
  call : AtInsert s v sp ix x y
  trace : ∃ u, Inserted v sp ix base n x y t u node ∧ f.mem = u.mem

theorem AtInsert.finish {s v u : MachineState} {sp ix base n x y : ℕ} {t : Tree} {node : Node}
    (h : AtInsert s v sp ix x y) (post : Inserted v sp ix base n x y t u node) :
    ∃ f, Steps signImage u 14 14 f ∧ Outcome s v sp ix base n x y t f node := by
  have space := h.frame.space.inner
  have frame := h.frame.move (post.returned.regs.mono (by decide)) (post.above space)
  have pc : u.pc = 0x4ad0 := by rw [post.returned.pc,h.ra];decide
  have fresh := post.fresh space
  have cap := fresh.seen.layout.2.2.2.2
  obtain ⟨f,st,ret,m⟩ := checkDup frame (by omega) pc post.returned.result fresh.duplicate
  exact ⟨f,st,ret,h,u,post,m⟩

theorem AtInsert.resume {s v : MachineState} {sp ix base n x y cost : ℕ} {t : Tree}
    {oracle : OracleComp HashSpec Node} (h : AtInsert s v sp ix x y)
    (run : Within signImage v oracle cost (Inserted v sp ix base n x y t)) :
    Within signImage v oracle (cost+14) (Outcome s v sp ix base n x y t) := by
  refine run.suffix_steps ?_
  intro u a post
  obtain ⟨f,st,ret⟩ := h.finish post
  exact ⟨f,14,14,st,le_rfl,le_rfl,ret⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerMore

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerMore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree SignerInsert
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def TipResult (s : MachineState) (sp ix base n : ℕ) (t : Tree)
    (f : MachineState) (a : Node) :=
  ∃ v, Search.Stable s v (sp+200) (sp+224) ∧ Outcome s v sp ix base n 0 0 t f a

theorem Request.tip {s : MachineState} {sp ix base n cap l k i : ℕ}
    {pos : Pos} {xs : List Node} {t : Tree} (h : Request s ix n cap) (yes : n < cap)
    (space : Space sp) (rsp : s.getReg .x2 = cell (addr sp) 28) (row : Row s ix base n t)
    (coord : Coordinates s ix l (HT.tree pos l) k i)
    (tip : s.getMem (addr (treeAt ix 4)) ≠ 0) (shape : k = 1 ∨ deep l / 2 ≤ 2*i)
    (deepMem : k ≠ 1 → sp+224 ≤ 16773336 ∧ s.getMem (addr (depthSlot l)) = addr (deep l))
    (len : xs.length = N l) (range : leafOffset l k i + 1 < N l) (leaves : Leaves s xs) :
    let ctx := context pos l xs
    let pair := ctx.lv k i
    Within signImage s
      (S2769.merkleNodeOf <$> S2795.Scheme.hQuery (ctx.ask k i n pair.1 pair.2))
      1709 (TipResult s sp ix base n t) := by
  obtain ⟨v,sv,entry,m⟩ := h.toTip yes space rsp tip
  have low := space.below.extra
  have keep (q : Word) (hq : q.toNat < 12859520) : v.getMem q = s.getMem q := m _ (.inl (by omega))
  have source := entry.source (row.move keep)
  have coord' := coord.move h.high (u := v) (fun q hq => keep q (by omega))
  have tip' : v.getMem (addr (treeAt ix 4)) ≠ 0 := by
    have ok := tree_valid h.high (f := 4) (by decide)
    rw [keep _ (by rw [ok.1.nat];omega)];exact tip
  have deep' (ne : k ≠ 1) :
      sp+192 ≤ 16773336 ∧ v.getMem (addr (depthSlot l)) = addr (deep l) := by
    obtain ⟨high,read⟩ := deepMem ne
    exact ⟨by omega,(m _ (.inr (by rw [(depthPtr coord.layer).2.nat];unfold depthSlot;omega))).trans read⟩
  have leaves' : Leaves v xs := by
    intro j hj
    have bound := (depthFacts coord.layer).2.2
    rw [nodeAt,keep _ (by rw [addr,BitVec.toNat_ofNat];unfold leafSlot;omega),
      keep _ (by rw [addr,BitVec.toNat_ofNat];unfold leafSlot;omega)]
    exact leaves _ hj
  have run := entry.resume (source.tipContext coord' tip' shape deep' len range leaves')
  exact (Within.prefix_steps sv run le_rfl le_rfl).weaken le_rfl (fun _ _ out => ⟨v,m,out⟩)

theorem Outcome.above {s v f : MachineState} {sp ix base n x y : ℕ} {t : Tree} {a : Node}
    (out : Outcome s v sp ix base n x y t f a) (q : Word) (hi : sp+192 ≤ q.toNat) :
    f.getMem q = v.getMem q := by
  obtain ⟨u,post,m⟩ := out.trace
  change f.mem q = _;rw [m];exact post.above out.call.frame.space.inner q hi

theorem TipResult.above {s f : MachineState} {sp ix base n : ℕ} {t : Tree} {a : Node}
    (tip : TipResult s sp ix base n t f a) (q : Word) (hi : sp+224 ≤ q.toNat) :
    f.getMem q = s.getMem q := by
  obtain ⟨v,m,out⟩ := tip
  exact (out.above q (by omega)).trans (m q (.inr hi))

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerMore

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerMore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree SignerInsert
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Entry to fill and the return of two 32-bit indices -/

structure FillCall (s v : MachineState) (sp ix : ℕ) : Prop where
  frame : Frame s v sp
  pc : v.pc = 0x3cb4
  ra : v.getReg .x1 = 0x4aa8
  tree : v.getReg .x10 = addr ix
  saved : v.getReg .x9 = addr ix
  mem : Search.Stable s v (sp+200) (sp+224)

theorem Request.toFill {s : MachineState} {sp ix n cap : ℕ} (h : Request s ix n cap)
    (yes : n < cap) (space : Space sp) (rsp : s.getReg .x2 = cell (addr sp) 28)
    (tip : s.getMem (addr (treeAt ix 4)) = 0) :
    ∃ v, Steps signImage s 19 19 v ∧ FillCall s v sp ix := by
  obtain ⟨u,st,frame,pc,id,m⟩ := h.start yes space rsp
  rw [if_pos tip] at pc
  let v := b4a9cRun.res.toState u
  have sv : Steps signImage u 3 3 v := symRun_sound b4a9cRun b4a9c_at u pc (by trivial)
  have rv : RegsPreserved allowed u v := SymState.regsPreserved rfl u _
  exact ⟨v,st.trans sv,frame.same rv rfl,rfl,rfl,id,id,m⟩

structure Back (s u : MachineState) (sp ix : ℕ) : Prop where
  frame : Frame s u sp
  pc : u.pc = 0x4aa8
  id : u.getReg .x9 = addr ix

theorem FillCall.back {s v u : MachineState} {sp ix : ℕ} (h : FillCall s v sp ix)
    (pc : u.pc = v.getReg .x1 &&& ~~~1#64)
    (regs : RegsPreserved Unwind.clobbers v u)
    (keep : ∀ q : Word, sp+192 ≤ q.toNat → u.getMem q = v.getMem q) :
    Back s u sp ix :=
  ⟨h.frame.move (regs.mono (by decide)) keep,by rw [pc,h.ra];decide,
    (regs _ (by decide)).trans h.saved⟩

theorem Back.test {s u : MachineState} {sp ix x : ℕ} (h : Back s u sp ix)
    (hx : x < 160000) (left : (u.getReg .x10).toNat % 2^32 = x) :
    ∃ v, Steps signImage u 3 3 v ∧ Frame s v sp ∧
      v.pc = (if x = 0 then 0x4af4 else 0x4ab4) ∧
      v.getReg .x9 = addr ix ∧ v.getReg .x10 = addr x ∧
      v.getReg .x11 = u.getReg .x10 ∧ v.mem = u.mem := by
  let v := b4aa8Run.res.toState u
  have st : Steps signImage u 3 3 v := symRun_sound b4aa8Run b4aa8_at u h.pc (by trivial)
  have r : RegsPreserved allowed u v := SymState.regsPreserved rfl u _
  have x10 : v.getReg .x10 = addr x := signed32 left hx
  refine ⟨v,st,h.frame.same r rfl,?_,h.id,x10,rfl,rfl⟩
  change (if v.getReg .x10 == 0#64 then 0x4af4 else 0x4ab4) = _
  have eq : addr x = 0#64 ↔ x = 0 := by
    rw [BitVec.toNat_eq,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  simp only [x10,beq_iff_eq,eq]

theorem Back.empty {s u : MachineState} {sp ix : ℕ} (h : Back s u sp ix)
    (none : (u.getReg .x10).toNat % 2^32 = 0) :
    ∃ f, Steps signImage u 8 8 f ∧ Returned s f 0 ∧ f.mem = u.mem := by
  obtain ⟨v,st,frame,pc,_,id,_,mem⟩ := h.test (x:=0) (by decide) none
  rw [if_pos rfl] at pc
  obtain ⟨f,sf,ret,m⟩ := leave frame pc id
  exact ⟨f,st.trans sf,ret,m.trans mem⟩

theorem Back.pair {s u : MachineState} {sp ix x y : ℕ} (h : Back s u sp ix)
    (pos : 0 < x) (hx : x < 160000) (hy : y < 160000)
    (left : (u.getReg .x10).toNat % 2^32 = x)
    (right : (u.getReg .x10).toNat / 2^32 = y) :
    ∃ v, Steps signImage u 10 10 v ∧ AtInsert s v sp ix x y ∧ v.mem = u.mem := by
  obtain ⟨a,sa,frame,pc,id,_,x11,mem⟩ := h.test hx left
  rw [if_neg (by omega)] at pc
  let b := b4ab4Run.res.toState a
  have sb : Steps signImage a 2 2 b := symRun_sound b4ab4Run b4ab4_at a pc (by trivial)
  have rb : RegsPreserved allowed a b := SymState.regsPreserved rfl a _
  have lx : (b.getReg .x11).toNat % 2^32 = x := by
    change (a.getReg .x11).toNat % 2^32 = _
    rw [x11,left]
  have ry : (b.getReg .x12).toNat % 2^32 = y := by
    change (a.getReg .x11 >>> 32).toNat % 2^32 = _
    rw [x11,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,right];omega
  obtain ⟨v,sv,source,m⟩ := toInsert (frame.same rb rfl) rfl id hx hy lx ry
  exact ⟨v,(sa.trans sb).trans sv,source,m.trans mem⟩

structure Pair where
  x : ℕ
  y : ℕ
  left : Node
  right : Node

structure Available (u : MachineState) (ix base n l tr k i : ℕ) (t : Tree) (a : Pair) : Prop where
  pos : 0 < a.x
  hx : a.x < 160000
  hy : a.y < 160000
  left : (u.getReg .x10).toNat % 2^32 = a.x
  right : (u.getReg .x10).toNat / 2^32 = a.y
  row : Row u ix base n t
  coord : Coordinates u ix l tr k i
  internal : u.getMem (addr (treeAt ix 4)) = 0
  lx : Value u a.x a.left
  ry : Value u a.y a.right

def Success (s u : MachineState) (sp ix base n : ℕ) (t : Tree) (a : Pair)
    (f : MachineState) (node : Node) :=
  ∃ v, v.mem = u.mem ∧ Outcome s v sp ix base n a.x a.y t f node

theorem Back.insertReturn {s u : MachineState} {sp ix base n l tr k i : ℕ}
    {t : Tree} {a : Pair} (h : Back s u sp ix) (input : Available u ix base n l tr k i t a) :
    Within signImage u (parent l tr k i 0 a.left a.right) 1692 (Success s u sp ix base n t a) := by
  obtain ⟨v,sv,call,m⟩ := h.pair input.pos input.hx input.hy input.left input.right
  have keep (q : Word) : v.getMem q = u.getMem q := by unfold MachineState.getMem;rw [m]
  have source := call.source (input.row.move (fun q _ => keep q))
  have coord := input.coord.move input.row.layout.2.2.1 (u:=v) (fun q _ => keep q)
  have internal : v.getMem (addr (treeAt ix 4)) = 0 := (keep _).trans input.internal
  have run := call.resume (source.direct coord input.hx input.hy internal call.batch
    (input.lx.move input.hx (fun _ _ _ _ => keep _)) (input.ry.move input.hy (fun _ _ _ _ => keep _)))
  exact (Within.prefix_steps sv run le_rfl le_rfl).weaken le_rfl (fun _ _ out => ⟨v,m,out⟩)

/-- The part of the recursive fill contract needed by more. -/
structure Filled (v : MachineState) (sp ix base n l tr k i : ℕ) (t : Tree)
    (u : MachineState) (a : Option Pair) : Prop where
  pc : u.pc = v.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved Unwind.clobbers v u
  keep : ∀ q : Word, sp+192 ≤ q.toNat → u.getMem q = v.getMem q
  result : match a with
    | none => (u.getReg .x10).toNat % 2^32 = 0
    | some p => Available u ix base n l tr k i t p

def next (l tr k i : ℕ) : Option Pair → OracleComp HashSpec (Option Node)
  | none => pure none
  | some a => some <$> parent l tr k i 0 a.left a.right

def Followed (s u : MachineState) (sp ix base n : ℕ) (t : Tree)
    (p : Option Pair) (f : MachineState) (a : Option Node) :=
  match p,a with
  | none,none => Returned s f 0 ∧ f.mem = u.mem
  | some pair,some z => Success s u sp ix base n t pair f z
  | _,_ => False

def Internal (s : MachineState) (sp ix base n l tr k i : ℕ) (t : Tree)
    (f : MachineState) (a : Option Node) :=
  ∃ v u pair, FillCall s v sp ix ∧ Filled v sp ix base n l tr k i t u pair ∧
    Followed s u sp ix base n t pair f a

theorem Request.internal {s : MachineState} {sp ix n cap base l tr k i cost : ℕ} {t : Tree}
    {fill : OracleComp HashSpec (Option Pair)}
    (h : Request s ix n cap) (yes : n < cap) (space : Space sp)
    (rsp : s.getReg .x2 = cell (addr sp) 28) (tip : s.getMem (addr (treeAt ix 4)) = 0)
    (run : ∀ v, FillCall s v sp ix →
      Within signImage v fill cost (Filled v sp ix base n l tr k i t)) :
    Within signImage s (fill >>= next l tr k i) (cost+1711)
      (Internal s sp ix base n l tr k i t) := by
  obtain ⟨v,sv,call⟩ := h.toFill yes space rsp tip
  rw [show cost+1711 = 19+(cost+1692) by omega]
  refine Within.prefix_steps sv ((run v call).bind ?_) le_rfl le_rfl
  intro u pair post
  have back := call.back post.pc post.regs post.keep
  cases pair with
  | none =>
    obtain ⟨f,st,ret,mem⟩ := back.empty post.result
    have endRun := Within.ret (img:=signImage) (P:=Internal s sp ix base n l tr k i t)
      (s:=f) (none : Option Node) ⟨v,u,none,call,post,ret,mem⟩
    exact Within.prefix_steps (e:=1692) st endRun (by decide) (by decide)
  | some pair =>
    have hs := back.insertReturn (a:=pair) (l:=l) (tr:=tr) (k:=k) (i:=i)
      (base:=base) (n:=n) (t:=t) post.result
    exact hs.map some (fun f node out => ⟨v,u,some pair,call,post,out⟩)

theorem Internal.above {s f : MachineState} {sp ix base n l tr k i : ℕ} {t : Tree} {a : Option Node}
    (h : Internal s sp ix base n l tr k i t f a) (q : Word) (hi : sp+224 ≤ q.toNat) :
    f.getMem q = s.getMem q := by
  obtain ⟨v,u,p,call,post,res⟩ := h
  have old := (post.keep q (by omega)).trans (call.mem q (.inr hi))
  cases p <;> cases a
  · change f.mem q = _;rw [res.2];exact old
  · exact False.elim res
  · exact False.elim res
  · obtain ⟨w,m,out⟩ := res
    rw [out.above q (by omega)]
    change w.mem q = _;rw [m];exact old

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerMore

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b3cb4Code : List (BitVec 32) := [
  0xf9010113#32, 0x06113423#32, 0x06813023#32, 0x04913c23#32,
  0x05213823#32, 0x05313423#32, 0x05413023#32, 0x03513c23#32,
  0x03613823#32, 0x03713423#32, 0x03813023#32, 0x01913c23#32,
  0x01a13823#32, 0x01b13423#32, 0x07010413#32]
shrincs_block b3cb4Run := symRun {noAlias := true} b3cb4Code 0x3cb4#64 15
theorem b3cb4_at : CodeAt signImage 0x3cb4#64 b3cb4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3ee8Code : List (BitVec 32) := [
  0x02051513#32, 0x02059593#32, 0x0205d593#32, 0x00b56533#32]
shrincs_block b3ee8Run := symRun {noAlias := true} b3ee8Code 0x3ee8#64 4
theorem b3ee8_at : CodeAt signImage 0x3ee8#64 b3ee8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3ef8Code : List (BitVec 32) := [
  0x06813083#32, 0x06013403#32, 0x05813483#32, 0x05013903#32,
  0x04813983#32, 0x04013a03#32, 0x03813a83#32, 0x03013b03#32,
  0x02813b83#32, 0x02013c03#32, 0x01813c83#32, 0x01013d03#32,
  0x00813d83#32, 0x07010113#32, 0x00008067#32]
shrincs_block b3ef8Run := symRun {noAlias := true} b3ef8Code 0x3ef8#64 15
theorem b3ef8_at : CodeAt signImage 0x3ef8#64 b3ef8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Stack discipline of the signer's fill -/

/-- sp is the stack pointer after the 112 byte fill frame is allocated. -/
structure Space (sp : ℕ) : Prop where
  below : Unwind.Room sp
  stack : room (addr sp) 14

theorem Space.nat {sp : ℕ} (h : Space sp) : (addr sp).toNat = sp := by
  have := h.below.high
  rw [addr,BitVec.toNat_ofNat];omega

def work : List Reg :=
  [.x1,.x5,.x6,.x7,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,
   .x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29]

def savedReg : ℕ → Reg
  | 1 => .x27
  | 2 => .x26
  | 3 => .x25
  | 4 => .x24
  | 5 => .x23
  | 6 => .x22
  | 7 => .x21
  | 8 => .x20
  | 9 => .x19
  | 10 => .x18
  | 11 => .x9
  | 12 => .x8
  | _ => .x1

structure Frame (s u : MachineState) (sp : ℕ) : Prop where
  space : Space sp
  outer : s.getReg .x2 = cell (addr sp) 14
  rsp : u.getReg .x2 = addr sp
  fp : u.getReg .x8 = cell (addr sp) 14
  saved : ∀ j, 1 ≤ j → j ≤ 13 →
    u.getMem (cell (addr sp) j) = s.getReg (savedReg j)
  keep : RegsPreserved (.x2 :: .x8 :: work) s u

theorem Frame.move {s u v : MachineState} {sp : ℕ} (h : Frame s u sp)
    (regs : RegsPreserved work u v)
    (mem : ∀ q : Word, sp+8 ≤ q.toNat → q.toNat < sp+112 → v.getMem q = u.getMem q) :
    Frame s v sp := by
  refine ⟨h.space,h.outer,(regs .x2 (by decide)).trans h.rsp,
    (regs .x8 (by decide)).trans h.fp,?_,h.keep.trans regs (by simp) (by intro r e; simp [e])⟩
  intro j low high
  have eq := cell_nat h.space.stack (i := j) (by omega)
  rw [h.space.nat] at eq
  exact (mem _ (by omega) (by omega)).trans (h.saved _ low high)

theorem Frame.ro {s u v : MachineState} {sp c : ℕ} {rs : List Reg}
    (h : Frame s u sp) (st : Readonly u v rs c) (ok : ∀ r ∈ rs, r ∈ work) :
    Frame s v sp :=
  h.move (st.pres.mono ok) (by intro q _ _;unfold MachineState.getMem;rw [st.mem])

def opened (s : MachineState) := b3cb4Run.res.toState s

private theorem delta (p : Word) (j : ℕ) (off : Word)
    (he : off = BitVec.ofNat 64 (2^64-112+8*j)) :
    cell p 14 + off = cell p j := by
  rw [he]
  simp only [cell,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem enterMem {s : MachineState} {sp : ℕ} (ptr : s.getReg .x2 = cell (addr sp) 14)
    (q : Word) :
    (opened s).getMem q =
      if q = cell (addr sp) 1 then s.getReg .x27 else
      if q = cell (addr sp) 2 then s.getReg .x26 else
      if q = cell (addr sp) 3 then s.getReg .x25 else
      if q = cell (addr sp) 4 then s.getReg .x24 else
      if q = cell (addr sp) 5 then s.getReg .x23 else
      if q = cell (addr sp) 6 then s.getReg .x22 else
      if q = cell (addr sp) 7 then s.getReg .x21 else
      if q = cell (addr sp) 8 then s.getReg .x20 else
      if q = cell (addr sp) 9 then s.getReg .x19 else
      if q = cell (addr sp) 10 then s.getReg .x18 else
      if q = cell (addr sp) 11 then s.getReg .x9 else
      if q = cell (addr sp) 12 then s.getReg .x8 else
      if q = cell (addr sp) 13 then s.getReg .x1 else
      s.getMem q := by
  simp only [opened,Result.toState,SymState.toState_getMem,b3cb4Run.res,memEval,
    Addr.eval,E.eval,ptr]
  rw [delta (addr sp) 1 18446744073709551512#64 rfl,delta (addr sp) 2 18446744073709551520#64 rfl,
    delta (addr sp) 3 18446744073709551528#64 rfl,delta (addr sp) 4 18446744073709551536#64 rfl,
    delta (addr sp) 5 18446744073709551544#64 rfl,delta (addr sp) 6 18446744073709551552#64 rfl,
    delta (addr sp) 7 18446744073709551560#64 rfl,delta (addr sp) 8 18446744073709551568#64 rfl,
    delta (addr sp) 9 18446744073709551576#64 rfl,delta (addr sp) 10 18446744073709551584#64 rfl,
    delta (addr sp) 11 18446744073709551592#64 rfl,delta (addr sp) 12 18446744073709551600#64 rfl,
    delta (addr sp) 13 18446744073709551608#64 rfl]

theorem enter {s : MachineState} {sp : ℕ} (pc : s.pc = 0x3cb4)
    (h : Space sp) (ptr : s.getReg .x2 = cell (addr sp) 14) :
    Steps signImage s 15 15 (opened s) ∧ (opened s).pc = 0x3cf0 ∧ Frame s (opened s) sp ∧
    Search.Stable s (opened s) (sp+8) (sp+112) := by
  have ob : b3cb4Run.res.obligs s := by
    simp only [Result.obligs,b3cb4Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    rw [delta (addr sp) 1 18446744073709551512#64 rfl,delta (addr sp) 2 18446744073709551520#64 rfl,
      delta (addr sp) 3 18446744073709551528#64 rfl,delta (addr sp) 4 18446744073709551536#64 rfl,
      delta (addr sp) 5 18446744073709551544#64 rfl,delta (addr sp) 6 18446744073709551552#64 rfl,
      delta (addr sp) 7 18446744073709551560#64 rfl,delta (addr sp) 8 18446744073709551568#64 rfl,
      delta (addr sp) 9 18446744073709551576#64 rfl,delta (addr sp) 10 18446744073709551584#64 rfl,
      delta (addr sp) 11 18446744073709551592#64 rfl,delta (addr sp) 12 18446744073709551600#64 rfl,
      delta (addr sp) 13 18446744073709551608#64 rfl]
    exact ⟨cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide),cell_valid h.stack (by decide),
      cell_valid h.stack (by decide)⟩
  have eq (i j : ℕ) (hi : i ≤ 14) (hj : j ≤ 14) :
      cell (addr sp) i = cell (addr sp) j ↔ i = j := by
    rw [BitVec.toNat_eq,cell_nat h.stack hi,cell_nat h.stack hj];omega
  refine ⟨symRun_sound b3cb4Run b3cb4_at s pc ob,rfl,
    ⟨h,ptr,?_,ptr,?_,SymState.regsPreserved rfl s _⟩,?_⟩
  · change s.getReg .x2 + 18446744073709551504#64 = _
    rw [ptr,delta (addr sp) 0 18446744073709551504#64 rfl,cell]
    exact BitVec.add_zero _
  · intro j low high
    rw [enterMem ptr]
    simp only [eq j 1 (by omega) (by decide),eq j 2 (by omega) (by decide),
    eq j 3 (by omega) (by decide),eq j 4 (by omega) (by decide),
    eq j 5 (by omega) (by decide),eq j 6 (by omega) (by decide),
    eq j 7 (by omega) (by decide),eq j 8 (by omega) (by decide),
    eq j 9 (by omega) (by decide),eq j 10 (by omega) (by decide),
    eq j 11 (by omega) (by decide),eq j 12 (by omega) (by decide),
    eq j 13 (by omega) (by decide)]
    interval_cases j <;> rfl
  · intro q hq
    have ne (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 13) : q ≠ cell (addr sp) j := by
      rw [ne_eq,BitVec.toNat_eq,cell_nat h.stack (by omega),h.nat];omega
    rw [enterMem ptr]
    repeat' rw [if_neg (ne _ (by decide) (by decide))]

structure Returned (s f : MachineState) (g : ℕ) : Prop where
  pc : f.pc = s.getReg .x1 &&& ~~~1#64
  result : f.getReg .x10 = addr g
  regs : RegsPreserved Unwind.clobbers s f

theorem leave {s u : MachineState} {sp g : ℕ} (h : Frame s u sp)
    (pc : u.pc = 0x3ef8) (id : u.getReg .x10 = addr g) :
    ∃ f, Steps signImage u 15 15 f ∧ Returned s f g ∧ f.mem = u.mem := by
  have ob : b3ef8Run.res.obligs u := by
    simp only [Result.obligs,b3ef8Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.rsp]
    exact ⟨cell_valid h.space.stack (i := 1) (by decide),cell_valid h.space.stack (i := 2) (by decide),
    cell_valid h.space.stack (i := 3) (by decide),cell_valid h.space.stack (i := 4) (by decide),
    cell_valid h.space.stack (i := 5) (by decide),cell_valid h.space.stack (i := 6) (by decide),
    cell_valid h.space.stack (i := 7) (by decide),cell_valid h.space.stack (i := 8) (by decide),
    cell_valid h.space.stack (i := 9) (by decide),cell_valid h.space.stack (i := 10) (by decide),
    cell_valid h.space.stack (i := 11) (by decide),cell_valid h.space.stack (i := 12) (by decide),
    cell_valid h.space.stack (i := 13) (by decide)⟩
  let f := b3ef8Run.res.toState u
  have st : Steps signImage u 15 15 f := symRun_sound b3ef8Run b3ef8_at u pc ob
  have old (j : ℕ) (low : 1 ≤ j) (high : j ≤ 13) :
      u.getMem (u.getReg .x2 + addr (8*j)) = s.getReg (savedReg j) := by
    rw [h.rsp];exact h.saved j low high
  refine ⟨f,st,⟨?_,id,?_⟩,rfl⟩
  · change u.getMem (u.getReg .x2 + addr (8*13)) &&& ~~~1#64 = _
    rw [old _ (by decide) (by decide)];rfl
  · intro r hr
    cases r
    · exact h.keep .x0 (by decide)
    · exact old 13 (by decide) (by decide)
    · change u.getReg .x2 + 112#64 = _
      rw [h.rsp,h.outer];rfl
    · exact h.keep .x3 (by decide)
    · exact h.keep .x4 (by decide)
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact old 12 (by decide) (by decide)
    · exact old 11 (by decide) (by decide)
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact old 10 (by decide) (by decide)
    · exact old 9 (by decide) (by decide)
    · exact old 8 (by decide) (by decide)
    · exact old 7 (by decide) (by decide)
    · exact old 6 (by decide) (by decide)
    · exact old 5 (by decide) (by decide)
    · exact old 4 (by decide) (by decide)
    · exact old 3 (by decide) (by decide)
    · exact old 2 (by decide) (by decide)
    · exact old 1 (by decide) (by decide)
    · exact False.elim (hr (by decide))
    · exact False.elim (hr (by decide))
    · exact h.keep .x30 (by decide)
    · exact h.keep .x31 (by decide)

/-- The low 32 bits of the result hold the left child. -/
def combine (x y : ℕ) : ℕ := x + y*2^32

theorem Returned.unpack {s f : MachineState} {x y : ℕ}
    (h : Returned s f (combine x y)) (hx : x < 160000) (hy : y < 160000) :
    (f.getReg .x10).toNat % 2^32 = x ∧ (f.getReg .x10).toNat / 2^32 = y := by
  rw [h.result,addr,BitVec.toNat_ofNat,combine];omega

private theorem packed {x y : ℕ} (hx : x < 160000) (hy : y < 160000) :
    (addr y <<< 32) ||| (addr x <<< 32 >>> 32) = addr (combine x y) := by
  rw [low32 hx (by rw [addr,BitVec.toNat_ofNat];omega)]
  simp only [addr,BitVec.toNat_eq,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64),
    Nat.mod_eq_of_lt (by omega : y < 2^64)]
  have hs : y <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  rw [Nat.mod_eq_of_lt hs,← Nat.shiftLeft_add_eq_or_of_lt (by omega : x < 2^32),
    Nat.shiftLeft_eq,combine];omega

theorem pack {s u : MachineState} {sp x y : ℕ} (h : Frame s u sp)
    (pc : u.pc = 0x3ee8) (hx : x < 160000) (hy : y < 160000)
    (left : u.getReg .x11 = addr x) (right : u.getReg .x10 = addr y) :
    ∃ f, Steps signImage u 19 19 f ∧ Returned s f (combine x y) ∧ f.mem = u.mem := by
  let v := b3ee8Run.res.toState u
  have st : Steps signImage u 4 4 v := symRun_sound b3ee8Run b3ee8_at u pc (by trivial)
  have r : Readonly u v [.x10,.x11] 4 :=
    ⟨⟨4,st,le_rfl⟩,rfl,SymState.regsPreserved rfl u _⟩
  have id : v.getReg .x10 = addr (combine x y) := by
    change (u.getReg .x10 <<< 32) ||| (u.getReg .x11 <<< 32 >>> 32) = _
    rw [left,right];exact packed hx hy
  obtain ⟨f,sf,ret,m⟩ := leave (h.ro r (by decide)) rfl id
  exact ⟨f,st.trans sf,ret,m.trans r.mem⟩

theorem fromMore {s v : MachineState} {sp ix : ℕ} (h : SignerMore.FillCall s v sp ix) :
    Space (sp+80) ∧ v.getReg .x2 = cell (addr (sp+80)) 14 := by
  have stk := h.frame.space.stack
  rw [room,h.frame.space.inner.nat] at stk
  unfold MEMORY_BYTES at stk
  have e := h.frame.space.below.extra
  refine ⟨⟨⟨⟨by omega,by omega,by omega⟩,by omega⟩,?_⟩,?_⟩
  · rw [room,addr,BitVec.toNat_ofNat];unfold MEMORY_BYTES;omega
  · rw [h.frame.rsp]
    simp only [cell,addr,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat];omega

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b3cf0Code : List (BitVec 32) := [
  0x00050493#32, 0x00451513#32, 0x00749593#32, 0x40a585b3#32,
  0x0026aab7#32, 0x178a8a93#32, 0x00ba89b3#32]
shrincs_block b3cf0Run := symRun {noAlias := true} b3cf0Code 0x3cf0#64 7
theorem b3cf0_at : CodeAt signImage 0x3cf0#64 b3cf0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d0cCode : List (BitVec 32) := [
  0x0409b703#32, 0x00286a37#32, 0x180a0a13#32, 0x02070e63#32]
shrincs_block b3d0cRun := symRun {noAlias := true} b3d0cCode 0x3d0c#64 4
theorem b3d0c_at : CodeAt signImage 0x3d0c#64 b3d0cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d1cCode : List (BitVec 32) := [
  0x0489b503#32, 0x0309b583#32]
shrincs_block b3d1cRun := symRun {noAlias := true} b3d1cCode 0x3d1c#64 2
theorem b3d1c_at : CodeAt signImage 0x3d1c#64 b3d1cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d24Code : List (BitVec 32) := [
  0x02071613#32, 0x01e65613#32, 0x00ca0633#32]
shrincs_block b3d24Run := symRun {noAlias := true} b3d24Code 0x3d24#64 3
theorem b3d24_at : CodeAt signImage 0x3d24#64 b3d24Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d30Code : List (BitVec 32) := [
  0x00066603#32]
theorem b3d30_at : CodeAt signImage 0x3d30#64 b3d30Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3d30_fetch (s : MachineState) (h : s.pc = 0x3d30) :
    fetch signImage s = some (.base (.LWU .x12 .x12 0)) := by
  rw [CodeAt.fetch_at b3d30_at 0 0x00066603#32 rfl s h];rfl

def b3d34Code : List (BitVec 32) := [
  0x0015f593#32, 0x04c9b023#32, 0x00058863#32]
shrincs_block b3d34Run := symRun {noAlias := true} b3d34Code 0x3d34#64 3
theorem b3d34_at : CodeAt signImage 0x3d34#64 b3d34Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d40Code : List (BitVec 32) := [
  0x00050593#32, 0x00070513#32, 0x1a00006f#32]
shrincs_block b3d40Run := symRun {noAlias := true} b3d40Code 0x3d40#64 3
theorem b3d40_at : CodeAt signImage 0x3d40#64 b3d40Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d4cCode : List (BitVec 32) := [
  0x00070593#32, 0x1980006f#32]
shrincs_block b3d4cRun := symRun {noAlias := true} b3d4cCode 0x3d4c#64 2
theorem b3d4c_at : CodeAt signImage 0x3d4c#64 b3d4cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Initial cursor test -/

def nextBase : ℕ := 2646400

def start (ix : ℕ) := addr (treeAt ix 0)
def field (ix j : ℕ) := addr (treeAt ix j)
theorem field_eq {ix : ℕ} {w : Word} (h : w = start ix) (j : ℕ) (off : Word)
    (ho : off = addr (8*j)) : w + off = field ix j := by
  rw [h,start,ho,Walk.plus];rfl

structure Ready (s u : MachineState) (sp ix : ℕ) : Prop where
  frame : Frame s u sp
  hi : ix < 1024
  id : u.getReg .x9 = addr ix
  row : u.getReg .x19 = start ix
  nexts : u.getReg .x20 = addr nextBase
  trees : u.getReg .x21 = 2531704

theorem Ready.move {s u v : MachineState} {sp ix : ℕ} (h : Ready s u sp ix)
    (r : RegsPreserved Unwind.clobbers u v) (m : v.mem = u.mem) : Ready s v sp ix :=
  ⟨h.frame.move (r.mono (by decide)) (by intro _ _ _;unfold MachineState.getMem;rw [m]),h.hi,
   (r _ (by decide)).trans h.id,(r _ (by decide)).trans h.row,
   (r _ (by decide)).trans h.nexts,(r _ (by decide)).trans h.trees⟩

private theorem firstLoad (v : MachineState) :
    (b3d0cRun.res.toState v).getReg .x14 = v.getMem (v.getReg .x19+64#64) ∧
    (b3d0cRun.res.toState v).pc =
      (if v.getMem (v.getReg .x19+64#64) == (0 : Word) then 0x3d54 else 0x3d1c) :=
  ⟨rfl,rfl⟩


private theorem firstAfter {s o : MachineState} {sp ix : ℕ}
    (po : o.pc = 0x3cf0) (fr : Frame s o sp) (stable : Search.Stable s o (sp+8) (sp+112))
    (hi : ix < 1024) (arg : o.getReg .x10 = addr ix) :
    ∃ u, Steps signImage o 11 11 u ∧ Ready s u sp ix ∧
      u.pc = (if s.getMem (field ix 8) = 0 then 0x3d54 else 0x3d1c) ∧
      u.getReg .x14 = s.getMem (field ix 8) ∧ Search.Stable s u (sp+8) (sp+112) := by
  let v := b3cf0Run.res.toState o
  have sv : Steps signImage o 7 7 v := symRun_sound b3cf0Run b3cf0_at o po (by trivial)
  have rv : RegsPreserved work o v := SymState.regsPreserved rfl o _
  have row : v.getReg .x19 = start ix := by
    change ((o.getReg .x10 <<< 7) - (o.getReg .x10 <<< 4)) + 2531704#64 = _
    rw [arg];exact SignerInsert.rowPtr ix
  have eq := field_eq row 8 64#64 rfl
  have ok := tree_valid hi (f:=8) (by decide)
  have ob : b3d0cRun.res.obligs v := by
    change accessValid (v.getReg .x19 + 64#64) 8 = true
    rw [eq];exact ok.1.valid
  let u := b3d0cRun.res.toState v
  have su : Steps signImage v 4 4 u := symRun_sound b3d0cRun b3d0c_at v rfl ob
  have ru : RegsPreserved work v u := SymState.regsPreserved rfl v _
  have loaded : v.getMem (v.getReg .x19+64#64) = s.getMem (field ix 8) := by
    rw [eq]
    have := fr.space.below.extra
    exact stable _ (.inl (by rw [field,ok.1.nat];omega))
  refine ⟨u,sv.trans su,
    ⟨fr.move (rv.trans ru (by simp) (by simp)) (by intros;rfl),hi,arg,row,rfl,rfl⟩,
    ?_,(firstLoad v).1.trans loaded,stable⟩
  rw [show u.pc = _ from (firstLoad v).2,loaded];simp only [beq_iff_eq]

theorem first {s : MachineState} {sp ix : ℕ}
    (pc : s.pc = 0x3cb4) (h : Space sp) (ptr : s.getReg .x2 = cell (addr sp) 14)
    (hi : ix < 1024) (id : s.getReg .x10 = addr ix) :
    ∃ u, Steps signImage s 26 26 u ∧ Ready s u sp ix ∧
      u.pc = (if s.getMem (field ix 8) = 0 then 0x3d54 else 0x3d1c) ∧
      u.getReg .x14 = s.getMem (field ix 8) ∧ Search.Stable s u (sp+8) (sp+112) := by
  obtain ⟨st,po,fr,stable⟩ := enter pc h ptr
  let o := opened s
  have arg : o.getReg .x10 = addr ix := id
  obtain ⟨u,su,res⟩ := firstAfter po fr stable hi arg
  exact ⟨u,st.trans su,res⟩

/-- The next field is a 32-bit global ID. RV64 uses LWU, including
when the requested ID selects the high half of a 64-bit word. -/
def nextId (s : MachineState) (y : ℕ) := (s.getWord32 (Search.ptr32 nextBase y)).toNat

private theorem nextValid {y : ℕ} (hy : y < 160000) :
    accessValid (Search.ptr32 nextBase y) 4 = true :=
  Search.ptr32_valid (show Search.room32 nextBase 160000 from by unfold Search.room32 nextBase; decide) hy

private theorem nextPtr {y : ℕ} (hy : y < 160000) :
    addr nextBase + ((addr y <<< 32) >>> 30) = Search.ptr32 nextBase y := by
  have e : (addr y <<< 32) >>> 30 = addr (4*y) := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  rw [e,Walk.plus];rfl

theorem loadNext {s u : MachineState} {sp ix y : ℕ} (h : Ready s u sp ix)
    (pc : u.pc = 0x3d24) (hy : y < 160000) (id : u.getReg .x14 = addr y) :
    ∃ w, Steps signImage u 4 4 w ∧ w.pc = 0x3d34 ∧ Ready s w sp ix ∧
      w.getReg .x12 = addr (nextId u y) ∧ RegsPreserved [.x12] u w ∧ w.mem = u.mem := by
  let v := b3d24Run.res.toState u
  have sv : Steps signImage u 3 3 v := symRun_sound b3d24Run b3d24_at u pc (by trivial)
  have rv : RegsPreserved [.x12] u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3d30 := rfl
  have ptr : v.getReg .x12 = Search.ptr32 nextBase y := by
    change u.getReg .x20 + ((u.getReg .x14 <<< 32) >>> 30) = _
    rw [id,h.nexts];exact nextPtr hy
  have st := Search.lwu_step (b3d30_fetch v pv) ptr (nextValid hy)
  have eq : (v.getWord32 (Search.ptr32 nextBase y)).zeroExtend 64 = addr (nextId u y) := by
    change (u.getWord32 _).zeroExtend 64 = _
    rw [BitVec.toNat_eq,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat];rfl
  rw [eq,pv] at st
  let w := (v.setReg .x12 (addr (nextId u y))).setPC 0x3d34
  have rw' : RegsPreserved [.x12] v w := by
    intro r hr
    cases r <;> simp at hr <;> rfl
  have total := rv.trans rw' (by simp : ∀ r ∈ [Reg.x12], r ∈ [.x12]) (by simp)
  exact ⟨w,sv.trans st,rfl,h.move (total.mono (by decide)) rfl,rfl,total,rfl⟩

def order (count : Word) (x y : ℕ) := if count &&& 1#64 = 0 then combine y x else combine x y

theorem select {s v : MachineState} {sp x y : ℕ} {count : Word} (h : Frame s v sp)
    (pc : v.pc = if count &&& 1#64 = 0 then 0x3d4c else 0x3d40)
    (hx : x < 160000) (hy : y < 160000)
    (a : v.getReg .x10 = addr x) (b : v.getReg .x14 = addr y) :
    ∃ f c, Steps signImage v c c f ∧ c ≤ 22 ∧
      Returned s f (order count x y) ∧ f.mem = v.mem := by
  by_cases e : count &&& 1#64 = 0
  · rw [if_pos e] at pc
    let w := b3d4cRun.res.toState v
    have st : Steps signImage v 2 2 w := symRun_sound b3d4cRun b3d4c_at v pc (by trivial)
    have rw' : RegsPreserved work v w := SymState.regsPreserved rfl v _
    have frame : Frame s w sp := h.move rw' (by intros;rfl)
    obtain ⟨f,sf,ret,m⟩ := pack frame rfl hy hx b a
    rw [order,if_pos e];exact ⟨f,21,st.trans sf,by decide,ret,m⟩
  · rw [if_neg e] at pc
    let w := b3d40Run.res.toState v
    have st : Steps signImage v 3 3 w := symRun_sound b3d40Run b3d40_at v pc (by trivial)
    have rw' : RegsPreserved work v w := SymState.regsPreserved rfl v _
    have frame : Frame s w sp := h.move rw' (by intros;rfl)
    obtain ⟨f,sf,ret,m⟩ := pack frame rfl hx hy a b
    rw [order,if_neg e];exact ⟨f,22,st.trans sf,by decide,ret,m⟩

theorem setCursor {s u : MachineState} {sp ix : ℕ} (h : Ready s u sp ix)
    (pc : u.pc = 0x3d34) :
    ∃ v, Steps signImage u 3 3 v ∧ Frame s v sp ∧
      v.pc = (if u.getReg .x11 &&& 1#64 = 0 then 0x3d4c else 0x3d40) ∧
      v.getReg .x10 = u.getReg .x10 ∧ v.getReg .x14 = u.getReg .x14 ∧
      v.mem = (u.setMem (field ix 8) (u.getReg .x12)).mem := by
  have eq := field_eq h.row 8 64#64 rfl
  have ok := tree_valid h.hi (f:=8) (by decide)
  have ob : b3d34Run.res.obligs u := by
    change accessValid (u.getReg .x19 + 64#64) 8 = true
    rw [eq];exact ok.1.valid
  let v := b3d34Run.res.toState u
  have st : Steps signImage u 3 3 v := symRun_sound b3d34Run b3d34_at u pc ob
  have r : RegsPreserved work u v := SymState.regsPreserved rfl u _
  have m : v.mem = (u.setMem (field ix 8) (u.getReg .x12)).mem := by
    funext q
    change v.getMem q = (u.setMem _ _).getMem q
    dsimp only [v];rw [Result.toState_getMem]
    simp only [b3d34Run.res,memEval,Addr.eval,E.eval,eq,
      MachineState.getMem,MachineState.setMem]
    split <;> simp_all
  refine ⟨v,st,h.frame.move r ?_,?_,rfl,rfl,m⟩
  · intro q lo _
    have := h.frame.space.below.extra
    have ne : q ≠ field ix 8 := by rw [ne_eq,BitVec.toNat_eq,field,ok.1.nat];omega
    change v.mem q = _
    rw [m];exact MachineState.getMem_setMem_ne ne
  · change (if (u.getReg .x11 &&& 1#64) == (0 : Word) then 0x3d4c else 0x3d40) = _
    simp only [beq_iff_eq]

def popped (u : MachineState) (ix y : ℕ) :=
  u.setMem (field ix 8) (addr (nextId u y))

theorem pop {s u : MachineState} {sp ix x y : ℕ} (h : Ready s u sp ix)
    (pc : u.pc = 0x3d24) (hx : x < 160000) (hy : y < 160000)
    (a : u.getReg .x10 = addr x) (b : u.getReg .x14 = addr y) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 29 ∧
      Returned s f (order (u.getReg .x11) x y) ∧ f.mem = (popped u ix y).mem := by
  obtain ⟨w,sw,pw,ready,load,r,m⟩ := loadNext h pc hy b
  obtain ⟨v,sv,frame,pv,av,bv,mv⟩ := setCursor ready pw
  rw [r .x11 (by decide)] at pv
  obtain ⟨f,c,sf,le,ret,mf⟩ := select frame pv hx hy
    (av.trans ((r _ (by decide)).trans a)) (bv.trans ((r _ (by decide)).trans b))
  refine ⟨f,4+(3+c),sw.trans (sv.trans sf),by omega,ret,?_⟩
  rw [mf,mv,load];simp only [popped,MachineState.setMem,m]

/-- Exact behavior of a fill call entered with an existing cursor. -/
structure Request (s : MachineState) (sp ix : ℕ) : Prop where
  pc : s.pc = 0x3cb4
  space : Space sp
  ptr : s.getReg .x2 = cell (addr sp) 14
  hi : ix < 1024
  id : s.getReg .x10 = addr ix

theorem requestMore {s v : MachineState} {sp ix : ℕ} (h : SignerMore.FillCall s v sp ix)
    (hi : ix < 1024) : Request v (sp+80) ix :=
  ⟨h.pc,(fromMore h).1,(fromMore h).2,hi,h.tree⟩

private theorem loadOff {s u : MachineState} {sp ix : ℕ} (h : Ready s u sp ix)
    (pc : u.pc = 0x3d1c) :
    ∃ v, Steps signImage u 2 2 v ∧ Ready s v sp ix ∧ v.pc = 0x3d24 ∧
      v.getReg .x10 = u.getMem (field ix 9) ∧ v.getReg .x11 = u.getMem (field ix 6) ∧
      v.getReg .x14 = u.getReg .x14 ∧ v.mem = u.mem := by
  have a := field_eq h.row 9 72#64 rfl
  have b := field_eq h.row 6 48#64 rfl
  have ob : b3d1cRun.res.obligs u := by
    simp only [Result.obligs,b3d1cRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,b]
    exact ⟨(tree_valid h.hi (by decide)).1.valid,(tree_valid h.hi (by decide)).1.valid⟩
  let v := b3d1cRun.res.toState u
  have st : Steps signImage u 2 2 v := symRun_sound b3d1cRun b3d1c_at u pc ob
  have r : RegsPreserved Unwind.clobbers u v := SymState.regsPreserved rfl u _
  exact ⟨v,st,h.move r rfl,rfl,congrArg u.getMem a,congrArg u.getMem b,rfl,rfl⟩

theorem Request.cursor {s : MachineState} {sp ix x y : ℕ}
    (h : Request s sp ix) (hx : x < 160000) (hy : y < 160000) (positive : 0 < y)
    (off : s.getMem (field ix 9) = addr x) (cur : s.getMem (field ix 8) = addr y) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 57 ∧
      Returned s f (order (s.getMem (field ix 6)) x y) ∧
      Search.Stable (popped s ix y) f (sp+8) (sp+112) := by
  obtain ⟨u,su,h₁,pc,a,m⟩ := first h.pc h.space h.ptr h.hi h.id
  have nz : s.getMem (field ix 8) ≠ 0 := by
    rw [cur,ne_eq,BitVec.toNat_eq,addr,BitVec.toNat_ofNat,show (0:Word).toNat = 0 from rfl];omega
  rw [if_neg nz] at pc
  obtain ⟨v,sv,h₂,pv,xv,cv,yv,mv⟩ := loadOff h₁ pc
  have lo := h.space.below.extra
  have old (j : ℕ) (hj : j < 14) : u.getMem (field ix j) = s.getMem (field ix j) := by
    have ok := tree_valid h.hi hj
    exact m _ (.inl (by rw [field,ok.1.nat];omega))
  obtain ⟨f,c,sf,le,ret,mf⟩ := pop h₂ pv hx hy (xv.trans ((old 9 (by decide)).trans off))
    (yv.trans (a.trans cur))
  rw [cv,old 6 (by decide)] at ret
  refine ⟨f,26+(2+c),su.trans (sv.trans sf),by omega,ret,?_⟩
  have next : nextId v y = nextId s y := by
    have ok := Search.ptr32_nat
      (show Search.room32 nextBase 160000 from by unfold Search.room32 nextBase; decide) hy.le
    unfold nextBase at ok
    have eq : v.getMem (alignToDword (Search.ptr32 nextBase y)) =
        s.getMem (alignToDword (Search.ptr32 nextBase y)) := by
      change v.mem _ = _;rw [mv]
      exact m _ (.inl (by rw [alignToDword_toNat,nextBase,ok];omega))
    rw [nextId,nextId,MachineState.getWord32,MachineState.getWord32,eq]
  intro q away
  change f.mem q = _
  rw [mf,popped,popped,next]
  by_cases e : q = field ix 8
  · subst q;exact (MachineState.getMem_setMem_eq).trans
      (MachineState.getMem_setMem_eq).symm
  · change (v.setMem _ _).getMem _ = _
    rw [MachineState.getMem_setMem_ne e,MachineState.getMem_setMem_ne e]
    change v.mem _ = _;rw [mv];exact m _ away

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## State preserved when returning a pending pair to more -/

/-- These facts describe a pending pair independently of the return register.
Both IDs are positive because zero denotes the end of a bucket. -/
structure Material (s : MachineState) (ix base n l tr k i : ℕ) (t : Tree)
    (a : SignerMore.Pair) : Prop where
  px : 0 < a.x
  py : 0 < a.y
  hx : a.x < 160000
  hy : a.y < 160000
  row : SignerMore.Row s ix base n t
  coord : SignerInsert.Coordinates s ix l tr k i
  internal : s.getMem (field ix 4) = 0
  lx : SignerInsert.Value s a.x a.left
  ry : SignerInsert.Value s a.y a.right

def orient (count : Word) (a : SignerMore.Pair) : SignerMore.Pair :=
  if count &&& 1#64 = 0 then ⟨a.y,a.x,a.right,a.left⟩ else a

theorem Material.available {s f : MachineState} {ix base n l tr k i : ℕ} {t : Tree}
    {a : SignerMore.Pair} {count : Word} (h : Material f ix base n l tr k i t a)
    (ret : Returned s f (order count a.x a.y)) :
    SignerMore.Available f ix base n l tr k i t (orient count a) := by
  by_cases e : count &&& 1#64 = 0
  · rw [order,if_pos e] at ret
    rw [orient,if_pos e]
    obtain ⟨left,right⟩ := ret.unpack h.hy h.hx
    exact ⟨h.py,h.hy,h.hx,left,right,h.row,h.coord,h.internal,h.ry,h.lx⟩
  · rw [order,if_neg e] at ret
    rw [orient,if_neg e]
    obtain ⟨left,right⟩ := ret.unpack h.hx h.hy
    exact ⟨h.px,h.hx,h.hy,left,right,h.row,h.coord,h.internal,h.lx,h.ry⟩

theorem Material.move {s f : MachineState} {ix base n l tr k i : ℕ} {t : Tree}
    {a : SignerMore.Pair} (h : Material s ix base n l tr k i t a)
    (keep : ∀ q : Word, q.toNat < 10889624 → q ≠ field ix 8 → f.getMem q = s.getMem q) :
    Material f ix base n l tr k i t a := by
  have hi := h.row.layout.2.2.1
  have ok := tree_valid hi (f:=8) (by decide)
  have m (j : ℕ) (hj : j < 8) : f.getMem (field ix j) = s.getMem (field ix j) := by
    have valid := tree_valid hi (f:=j) (by omega)
    apply keep _ (by rw [field,valid.1.nat];omega)
    rw [ne_eq,BitVec.toNat_eq,field,field,valid.1.nat,ok.1.nat]
    unfold treeAt;omega
  have below (q : Word) (lo : q.toNat < 2531704) : f.getMem q = s.getMem q :=
    keep q (by omega) (by rw [ne_eq,BitVec.toNat_eq,field,ok.1.nat];omega)
  have values (p : ℕ) (valid : Aligned p 8) (lo : 3288464 ≤ p) (up : p+8 ≤ 7128464) :
      f.getMem (addr p) = s.getMem (addr p) :=
    keep _ (by rw [valid.nat];omega) (by rw [ne_eq,BitVec.toNat_eq,valid.nat,field,ok.1.nat];omega)
  have h₁ := h.coord
  have := h₁.layer
  refine ⟨h.px,h.py,h.hx,h.hy,
    ⟨h.row.layout,h.row.seen.stable ?_,(m 5 (by decide)).trans h.row.baseMem,
     (m 7 (by decide)).trans h.row.count⟩,
    ⟨h₁.layer,h₁.tree,h₁.positive,h₁.size,h₁.width,
      ⟨(below 1891664 (by decide)).trans h₁.globals.1,
       (below _ (by rw [addr,BitVec.toNat_ofNat];omega)).trans h₁.globals.2⟩,
      (m 2 (by decide)).trans h₁.height,(m 3 (by decide)).trans h₁.index⟩,
    (m 4 (by decide)).trans h.internal,h.lx.move h.hx values,h.ry.move h.hy values⟩
  intro q lo up
  exact keep q up (by rw [ne_eq,BitVec.toNat_eq,field,ok.1.nat];omega)

theorem deliver {s v : MachineState} {sp ix base n l tr k i : ℕ} {t : Tree}
    {a : SignerMore.Pair} (h : SignerMore.FillCall s v sp ix)
    (mat : Material v ix base n l tr k i t a)
    (off : v.getMem (field ix 9) = addr a.x) (cur : v.getMem (field ix 8) = addr a.y) :
    ∃ f c, Steps signImage v c c f ∧ c ≤ 57 ∧
      SignerMore.Filled v sp ix base n l tr k i t f (some (orient (v.getMem (field ix 6)) a)) ∧
      Search.Stable (popped v ix a.y) f (sp+88) (sp+192) := by
  have hi := mat.row.layout.2.2.1
  obtain ⟨f,c,st,le,ret,m⟩ := (requestMore h hi).cursor mat.hx mat.hy mat.py off cur
  have lo := h.frame.space.below.extra
  have ok := tree_valid hi (f:=8) (by decide)
  have stable (q : Word) (away : q.toNat < sp+88 ∨ sp+192 ≤ q.toNat)
      (ne : q ≠ field ix 8) : f.getMem q = v.getMem q :=
    (m q away).trans (MachineState.getMem_setMem_ne ne)
  have moved : Material f ix base n l tr k i t a :=
    mat.move (fun q lt => stable q (.inl (by omega)))
  refine ⟨f,c,st,le,⟨ret.pc,ret.regs,?_,moved.available ret⟩,m⟩
  intro q up
  exact stable q (.inr up) (by rw [ne_eq,BitVec.toNat_eq,field,ok.1.nat];omega)

/-- A nonempty cursor needs one parent query and no recursive call to more. -/
theorem pendingCall {s : MachineState} {sp ix base n cap l tr k i : ℕ} {t : Tree}
    {a : SignerMore.Pair} (h : SignerMore.Request s ix n cap) (yes : n < cap)
    (space : SignerMore.Space sp) (rsp : s.getReg .x2 = cell (addr sp) 28)
    (mat : Material s ix base n l tr k i t a)
    (off : s.getMem (field ix 9) = addr a.x) (cur : s.getMem (field ix 8) = addr a.y) :
    Within signImage s
      (SignerMore.next l tr k i (some (orient (s.getMem (field ix 6)) a))) 1768
      (SignerMore.Internal s sp ix base n l tr k i t) := by
  let pair := some (orient (s.getMem (field ix 6)) a)
  have part (v : MachineState) (call : SignerMore.FillCall s v sp ix) :
      Within signImage v (pure pair) 57 (SignerMore.Filled v sp ix base n l tr k i t) := by
    have low := space.below.extra
    have moved : Material v ix base n l tr k i t a :=
      mat.move (fun q lt _ => call.mem q (.inl (by omega)))
    have same (j : ℕ) (hj : j < 14) : v.getMem (field ix j) = s.getMem (field ix j) := by
      have ok := tree_valid h.high hj
      exact call.mem _ (.inl (by rw [field,ok.1.nat];omega))
    obtain ⟨f,c,st,le,res,_⟩ := deliver call moved
      ((same 9 (by decide)).trans off) ((same 8 (by decide)).trans cur)
    rw [same 6 (by decide)] at res
    exact Within.prefix_steps st (Within.ret pair res) (by omega) (by omega)
  have r := h.internal yes space rsp mat.internal part
  simpa only [pure_bind] using r

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b3d54Code : List (BitVec 32) := [
  0x00149b13#32, 0x0309b583#32, 0x00100c93#32, 0x006ccdb7#32,
  0x590d8d93#32, 0x001cebb7#32, 0xd6cb8b93#32, 0x00a63c37#32,
  0x998c0c13#32, 0x00c0006f#32]
shrincs_block b3d54Run := symRun {noAlias := true} b3d54Code 0x3d54#64 10
theorem b3d54_at : CodeAt signImage 0x3d54#64 b3d54Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d7cCode : List (BitVec 32) := [
  0x0409b703#32]
shrincs_block b3d7cRun := symRun {noAlias := true} b3d7cCode 0x3d7c#64 1
theorem b3d7c_at : CodeAt signImage 0x3d7c#64 b3d7cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d80Code : List (BitVec 32) := [
  0xfa0712e3#32]
shrincs_block b3d80Run := symRun {noAlias := true} b3d80Code 0x3d80#64 1
theorem b3d80_at : CodeAt signImage 0x3d80#64 b3d80Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d84Code : List (BitVec 32) := [
  0x0015fd13#32, 0x016d6933#32, 0x00090513#32, 0x00001097#32,
  0xcb8080e7#32]
shrincs_block b3d84Run := symRun {noAlias := true} b3d84Code 0x3d84#64 5
theorem b3d84_at : CodeAt signImage 0x3d84#64 b3d84Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3d98Code : List (BitVec 32) := [
  0x14050663#32]
shrincs_block b3d98Run := symRun {noAlias := true} b3d98Code 0x3d98#64 1
theorem b3d98_at : CodeAt signImage 0x3d98#64 b3d98Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3ee4Code : List (BitVec 32) := [
  0x00000593#32]
shrincs_block b3ee4Run := symRun {noAlias := true} b3ee4Code 0x3ee4#64 1
theorem b3ee4_at : CodeAt signImage 0x3ee4#64 b3ee4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Alternating calls to the two children -/

def keysBase : ℕ := 1891692
def hitsBase : ℕ := 10889624
def topBase : ℕ := 7128464

def side (count : Word) := count.toNat % 2
def sub (ix : ℕ) (count : Word) := 2*ix + side count

theorem side_lt (c : Word) : side c < 2 := Nat.mod_lt _ (by decide)
theorem sub_lt {ix : ℕ} (hi : ix < 512) (c : Word) : sub ix c < 1024 := by
  have := side_lt c
  unfold sub;omega

theorem sideWord (c : Word) : c &&& 1#64 = addr (side c) := by
  simp only [BitVec.toNat_eq,BitVec.toNat_and,show (1#64).toNat = 2^1-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,addr,BitVec.toNat_ofNat,side]
  omega

theorem subWord {ix : ℕ} (hi : ix < 1024) (c : Word) :
    c &&& 1#64 ||| (addr ix <<< 1) = addr (sub ix c) := by
  rw [sideWord,BitVec.or_comm]
  have h := side_lt c
  simp only [addr,BitVec.toNat_eq,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : ix < 2^64),
    Nat.mod_eq_of_lt (by omega : side c < 2^64)]
  have hs : ix <<< 1 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  rw [Nat.mod_eq_of_lt hs,← Nat.shiftLeft_add_eq_or_of_lt (by omega : side c < 2^1),
    Nat.shiftLeft_eq,sub];omega

structure Control (s u : MachineState) (sp ix : ℕ) : Prop extends Ready s u sp ix where
  double : u.getReg .x22 = addr ix <<< 1
  keys : u.getReg .x23 = addr keysBase
  hits : u.getReg .x24 = addr hitsBase
  one : u.getReg .x25 = 1
  top : u.getReg .x27 = addr topBase

def temps : List Reg := .x1 :: .x18 :: .x26 :: Unwind.clobbers

theorem Control.move {s u v : MachineState} {sp ix : ℕ} (h : Control s u sp ix)
    (r : RegsPreserved temps u v)
    (m : ∀ q : Word, sp ≤ q.toNat → v.getMem q = u.getMem q) : Control s v sp ix :=
  ⟨⟨h.frame.move (r.mono (by decide)) (by intro q lo _;exact m _ (by omega)),h.hi,
    (r _ (by decide)).trans h.id,(r _ (by decide)).trans h.row,
    (r _ (by decide)).trans h.nexts,(r _ (by decide)).trans h.trees⟩,
    (r _ (by decide)).trans h.double,(r _ (by decide)).trans h.keys,
    (r _ (by decide)).trans h.hits,(r _ (by decide)).trans h.one,
    (r _ (by decide)).trans h.top⟩

theorem Control.same {s u v : MachineState} {sp ix : ℕ} (h : Control s u sp ix)
    (r : RegsPreserved temps u v) (m : v.mem = u.mem) : Control s v sp ix :=
  h.move r (by intro _ _;unfold MachineState.getMem;rw [m])

structure Loop (s u : MachineState) (sp ix : ℕ) (count : Word) : Prop
    extends Control s u sp ix where
  pc : u.pc = 0x3d84
  cnt : u.getReg .x11 = count

theorem initLoop {s u : MachineState} {sp ix : ℕ} (h : Ready s u sp ix)
    (pc : u.pc = 0x3d54) :
    ∃ v, Steps signImage u 10 10 v ∧ Loop s v sp ix (u.getMem (field ix 6)) ∧
      v.mem = u.mem := by
  have eq := field_eq h.row 6 48#64 rfl
  have ob : b3d54Run.res.obligs u := by
    change accessValid (u.getReg .x19 + 48#64) 8 = true
    rw [eq];exact (tree_valid h.hi (by decide)).1.valid
  let v := b3d54Run.res.toState u
  have st : Steps signImage u 10 10 v := symRun_sound b3d54Run b3d54_at u pc ob
  have rv : RegsPreserved work u v := SymState.regsPreserved rfl u _
  have fr : Frame s v sp := h.frame.move rv (by intros;rfl)
  refine ⟨v,st,⟨⟨⟨fr,h.hi,h.id,h.row,h.nexts,h.trees⟩,?_,rfl,rfl,rfl,rfl⟩,
      rfl,congrArg u.getMem eq⟩,rfl⟩
  change u.getReg .x9 <<< 1 = _
  rw [h.id]

theorem Request.empty {s : MachineState} {sp ix : ℕ} (h : Request s sp ix)
    (cur : s.getMem (field ix 8) = 0) :
    ∃ v, Steps signImage s 36 36 v ∧ Loop s v sp ix (s.getMem (field ix 6)) ∧
      Search.Stable s v (sp+8) (sp+112) := by
  obtain ⟨u,st,ready,pc,_,mem⟩ := first h.pc h.space h.ptr h.hi h.id
  rw [if_pos cur] at pc
  obtain ⟨v,sv,loop,m⟩ := initLoop ready pc
  have ok := tree_valid h.hi (f:=6) (by decide)
  have := h.space.below.extra
  rw [mem (field ix 6) (.inl (by rw [field,ok.1.nat];omega))] at loop
  refine ⟨v,st.trans sv,loop,?_⟩
  intro q away;change v.mem _ = _;rw [m];exact mem q away

structure Chosen (s u : MachineState) (sp ix : ℕ) (count : Word) : Prop
    extends Control s u sp ix where
  sel : u.getReg .x26 = addr (side count)
  subId : u.getReg .x18 = addr (sub ix count)

structure Child (s u : MachineState) (sp ix : ℕ) (count : Word) : Prop
    extends Chosen s u sp ix count where
  pc : u.pc = 0x4a48
  ra : u.getReg .x1 = 0x3d98
  idArg : u.getReg .x10 = addr (sub ix count)

theorem Loop.child {s u : MachineState} {sp ix : ℕ} {count : Word} (h : Loop s u sp ix count) :
    ∃ v, Steps signImage u 5 5 v ∧ Child s v sp ix count ∧ v.mem = u.mem := by
  let v := b3d84Run.res.toState u
  have st : Steps signImage u 5 5 v := symRun_sound b3d84Run b3d84_at u h.pc (by trivial)
  have rv : RegsPreserved temps u v := SymState.regsPreserved rfl u _
  have sel : v.getReg .x26 = addr (side count) := by
    change u.getReg .x11 &&& 1#64 = _
    rw [h.cnt];exact sideWord count
  have id : v.getReg .x18 = addr (sub ix count) := by
    change u.getReg .x11 &&& 1#64 ||| u.getReg .x22 = _
    rw [h.cnt,h.double];exact subWord h.hi count
  exact ⟨v,st,⟨⟨h.same rv rfl,sel,id⟩,rfl,rfl,id⟩,rfl⟩

theorem Child.request {s u : MachineState} {sp ix n cap : ℕ} {count : Word}
    (h : Child s u sp ix count) (hi : ix < 512)
    (seen : (u.getMem (field (sub ix count) 7)).toNat = n)
    (limit : (u.getMem (field (sub ix count) 0)).toNat = cap) :
    SignerMore.Request u (sub ix count) n cap :=
  ⟨h.pc,h.idArg,sub_lt hi count,seen,limit⟩

/-- A child allocates 32 bytes for more, followed by 192 bytes for insert.
The rebalance area below those frames occupies another 304 bytes. -/
theorem Child.space {s u : MachineState} {sp ix : ℕ} {count : Word}
    (h : Child s u sp ix count) (extra : 12859520+528 ≤ sp) :
    SignerMore.Space (sp-224) ∧ u.getReg .x2 = cell (addr (sp-224)) 28 := by
  have hi := h.frame.space.below.high
  have align := h.frame.space.below.aligned
  refine ⟨⟨⟨⟨by omega,by omega,by omega⟩,by omega⟩,?_⟩,?_⟩
  · rw [room,addr,BitVec.toNat_ofNat];unfold MEMORY_BYTES;omega
  · rw [h.frame.rsp]
    simp only [cell,addr,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat];omega

structure After (s u : MachineState) (sp ix : ℕ) (count : Word) (g : ℕ) : Prop
    extends Chosen s u sp ix count where
  pc : u.pc = 0x3d98
  result : u.getReg .x10 = addr g

theorem Child.resume {s u v : MachineState} {sp ix id : ℕ} {count : Word}
    (h : Child s u sp ix count) (ret : SignerInsert.Returned u v id)
    (m : ∀ q : Word, sp ≤ q.toNat → v.getMem q = u.getMem q) :
    After s v sp ix count id :=
  ⟨⟨h.move (ret.regs.mono (by decide)) m,(ret.regs _ (by decide)).trans h.sel,
     (ret.regs _ (by decide)).trans h.subId⟩,
    by rw [ret.pc,h.ra];decide,ret.result⟩

theorem After.fail {s u : MachineState} {sp ix : ℕ} {count : Word}
    (h : After s u sp ix count 0) :
    ∃ f, Steps signImage u 21 21 f ∧ Returned s f 0 ∧ f.mem = u.mem := by
  let v := b3d98Run.res.toState u
  have st : Steps signImage u 1 1 v := symRun_sound b3d98Run b3d98_at u h.pc (by trivial)
  have rv : RegsPreserved work u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3ee4 := by
    change (if u.getReg .x10 == (0:Word) then 0x3ee4 else 0x3d9c) = _
    rw [h.result];decide
  let w := b3ee4Run.res.toState v
  have sw : Steps signImage v 1 1 w := symRun_sound b3ee4Run b3ee4_at v pv (by trivial)
  have rw' : RegsPreserved work v w := SymState.regsPreserved rfl v _
  have fw : Frame s w sp :=
    h.frame.move (rv.trans rw' (by simp) (by simp)) (by intros;rfl)
  obtain ⟨f,sf,ret,m⟩ := pack fw rfl (by decide : 0 < 160000)
    (by decide : 0 < 160000) rfl h.result
  exact ⟨f,st.trans (sw.trans sf),ret,m⟩

def Full (s : MachineState) (ix : ℕ) :=
  (s.getMem (field ix 0)).toNat ≤ (s.getMem (field ix 7)).toNat

theorem Loop.full {s u : MachineState} {sp ix : ℕ} {count : Word}
    (h : Loop s u sp ix count) (hi : ix < 512) (full : Full u (sub ix count)) :
    ∃ f, Steps signImage u 37 37 f ∧ Returned s f 0 ∧ f.mem = u.mem := by
  obtain ⟨v,sv,call,m⟩ := h.child
  have full' : Full v (sub ix count) := by
    unfold Full MachineState.getMem at full ⊢;rw [m];exact full
  obtain ⟨w,sw,ret,mw⟩ := (call.request hi rfl rfl).full full'
  have after := call.resume ret (by intro _ _;unfold MachineState.getMem;rw [mw])
  obtain ⟨f,sf,out,mf⟩ := after.fail
  exact ⟨f,sv.trans (sw.trans sf),out,mf.trans (mw.trans m)⟩

theorem Request.full {s : MachineState} {sp ix : ℕ} (h : Request s sp ix)
    (hi : ix < 512) (cur : s.getMem (field ix 8) = 0)
    (full : Full s (sub ix (s.getMem (field ix 6)))) :
    ∃ f, Steps signImage s 73 73 f ∧ Returned s f 0 ∧
      Search.Stable s f (sp+8) (sp+112) := by
  obtain ⟨u,su,loop,m⟩ := h.empty cur
  have low := h.space.below.extra
  have eq (j : ℕ) (hj : j < 14) :
      u.getMem (field (sub ix (s.getMem (field ix 6))) j) =
      s.getMem (field (sub ix (s.getMem (field ix 6))) j) := by
    have ok := tree_valid (sub_lt hi (s.getMem (field ix 6))) hj
    exact m _ (.inl (by rw [field,ok.1.nat];omega))
  have full' : Full u (sub ix (s.getMem (field ix 6))) := by
    rw [Full,eq 0 (by decide),eq 7 (by decide)];exact full
  obtain ⟨f,sf,ret,mf⟩ := loop.full hi full'
  refine ⟨f,su.trans sf,ret,?_⟩
  intro q away;change f.mem _ = _;rw [mf];exact m q away

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b3d9cCode : List (BitVec 32) := [
  0x02051593#32, 0x0205d613#32, 0x0309b703#32, 0x01d5d693#32,
  0x01b5d593#32, 0x40d585b3#32, 0x003236b7#32, 0xd9068693#32,
  0x00b685b3#32]
shrincs_block b3d9cRun := symRun {noAlias := true} b3d9cCode 0x3d9c#64 9
theorem b3d9c_at : CodeAt signImage 0x3d9c#64 b3d9cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3dc0Code : List (BitVec 32) := [
  0x0005b683#32, 0x04c9b423#32, 0x00170593#32, 0x02b9b823#32,
  0x07949863#32]
shrincs_block b3dc0Run := symRun {noAlias := true} b3dc0Code 0x3dc0#64 5
theorem b3dc0_at : CodeAt signImage 0x3dc0#64 b3dc0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3dd4Code : List (BitVec 32) := [
  0x001ce737#32, 0xd5073703#32, 0x00300793#32, 0x06f71063#32]
shrincs_block b3dd4Run := symRun {noAlias := true} b3dd4Code 0x3dd4#64 4
theorem b3dd4_at : CodeAt signImage 0x3dd4#64 b3dd4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## A successful child, counter update and top-level test -/

theorem Chosen.moveBelow {s u v : MachineState} {sp ix : ℕ} {count : Word}
    (h : Chosen s u sp ix count) (r : RegsPreserved Unwind.clobbers u v)
    (m : ∀ q : Word, sp ≤ q.toNat → v.getMem q = u.getMem q) : Chosen s v sp ix count :=
  ⟨h.move (r.mono (by decide)) m,(r _ (by decide)).trans h.sel,(r _ (by decide)).trans h.subId⟩

theorem Chosen.unchanged {s u v : MachineState} {sp ix : ℕ} {count : Word}
    (h : Chosen s u sp ix count) (r : RegsPreserved Unwind.clobbers u v)
    (m : v.mem = u.mem) : Chosen s v sp ix count :=
  h.moveBelow r (by intro _ _;unfold MachineState.getMem;rw [m])

private theorem valAddress {g : ℕ} (hg : g < 160000) :
    ((addr g <<< 32 >>> 27) - (addr g <<< 32 >>> 29)) + 3288464#64 = addr (valueAt g) := by
  have eq (a b : ℕ) (u : a+b = 32) (ha : a = 27 ∨ a = 29) :
      addr g <<< 32 >>> a = addr g <<< b := by
    rcases ha with rfl|rfl
    · have : b = 5 := by omega
      rw [this]
      simp only [addr,BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
        Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_ofNat];omega
    · have : b = 3 := by omega
      rw [this]
      simp only [addr,BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
        Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_ofNat];omega
  rw [eq 27 5 (by decide) (by decide),eq 29 3 (by decide) (by decide),BitVec.add_comm]
  exact SignerInsert.childAddr g

structure Prepared (s u : MachineState) (sp ix : ℕ) (count : Word) (g : ℕ) : Prop
    extends Chosen s u sp ix count where
  pc : u.pc = 0x3dc0
  result : u.getReg .x10 = addr g
  copy : u.getReg .x12 = addr g
  loc : u.getReg .x11 = addr (valueAt g)
  cnt : u.getReg .x14 = count

private theorem prepare {s u : MachineState} {sp ix g : ℕ} {count : Word}
    (h : Chosen s u sp ix count) (pc : u.pc = 0x3d9c) (hg : g < 160000)
    (a : u.getReg .x10 = addr g) (cnt : u.getMem (field ix 6) = count) :
    ∃ v, Steps signImage u 9 9 v ∧ Prepared s v sp ix count g ∧ v.mem = u.mem := by
  have eq := field_eq h.row 6 48#64 rfl
  have ob : b3d9cRun.res.obligs u := by
    change accessValid (u.getReg .x19 + 48#64) 8 = true
    rw [eq];exact (tree_valid h.hi (by decide)).1.valid
  let v := b3d9cRun.res.toState u
  have st : Steps signImage u 9 9 v := symRun_sound b3d9cRun b3d9c_at u pc ob
  have rv : RegsPreserved Unwind.clobbers u v := SymState.regsPreserved rfl u _
  refine ⟨v,st,⟨h.unchanged rv rfl,rfl,a,?_,?_,(congrArg u.getMem eq).trans cnt⟩,rfl⟩
  · exact low32 (x:=u.getReg .x10) hg (by rw [a,addr,BitVec.toNat_ofNat];omega)
  · change ((u.getReg .x10 <<< 32 >>> 27) - (u.getReg .x10 <<< 32 >>> 29)) + 3288464#64 = _
    rw [a];exact valAddress hg

theorem After.success {s u : MachineState} {sp ix g : ℕ} {count : Word}
    (h : After s u sp ix count g) (pos : 0 < g) (hg : g < 160000)
    (cnt : u.getMem (field ix 6) = count) :
    ∃ v, Steps signImage u 10 10 v ∧ Prepared s v sp ix count g ∧ v.mem = u.mem := by
  let w := b3d98Run.res.toState u
  have st : Steps signImage u 1 1 w := symRun_sound b3d98Run b3d98_at u h.pc (by trivial)
  have rw' : RegsPreserved Unwind.clobbers u w := SymState.regsPreserved rfl u _
  have pw : w.pc = 0x3d9c := by
    have nz : addr g ≠ 0 := by
      rw [ne_eq,BitVec.toNat_eq,addr,BitVec.toNat_ofNat,show (0:Word).toNat = 0 from rfl];omega
    change (if u.getReg .x10 == (0:Word) then 0x3ee4 else 0x3d9c) = _
    simp only [h.result,beq_iff_eq,if_neg nz]
  obtain ⟨v,sv,res,m⟩ := prepare (h.unchanged rw' rfl) pw hg h.result cnt
  exact ⟨v,st.trans sv,res,m⟩

def post (u : MachineState) (ix : ℕ) (count : Word) (g : ℕ) :=
  (u.setMem (field ix 9) (addr g)).setMem (field ix 6) (count+1#64)

theorem post_mem (u : MachineState) (ix : ℕ) (count : Word) (g : ℕ) (q : Word) :
    (post u ix count g).getMem q =
      if q = field ix 6 then count+1#64 else
      if q = field ix 9 then addr g else u.getMem q := by
  rw [post,mem_store,mem_store]

theorem post_away {u : MachineState} {ix g : ℕ} {count : Word} (hi : ix < 1024)
    (q : Word) (away : q.toNat < 2531704 ∨ 2646392 ≤ q.toNat) :
    (post u ix count g).getMem q = u.getMem q := by
  have ne (j : ℕ) (hj : j < 14) : q ≠ field ix j := by
    have ok := tree_valid hi hj
    rw [ne_eq,BitVec.toNat_eq,field,ok.1.nat];omega
  rw [post_mem,if_neg (ne _ (by decide)),if_neg (ne _ (by decide))]

structure Posted (s v : MachineState) (sp ix : ℕ) (count : Word) (g : ℕ) (value : Word) : Prop
    extends Chosen s v sp ix count where
  result : v.getReg .x10 = addr g
  copy : v.getReg .x12 = addr g
  val : v.getReg .x13 = value
  cnt : v.getReg .x11 = count+1#64

theorem Prepared.posted {s u : MachineState} {sp ix g : ℕ} {count : Word}
    (h : Prepared s u sp ix count g) (hg : g < 160000) :
    ∃ v, Steps signImage u 5 5 v ∧ Posted s v sp ix count g (u.getMem (addr (valueAt g))) ∧
      v.pc = (if ix = 1 then 0x3dd4 else 0x3e40) ∧
      v.mem = (post u ix count g).mem := by
  have a := field_eq h.row 6 48#64 rfl
  have b := field_eq h.row 9 72#64 rfl
  have ob : b3dc0Run.res.obligs u := by
    simp only [Result.obligs,b3dc0Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,b,
      BitVec.add_zero,h.loc]
    exact ⟨(tree_valid h.hi (by decide)).1.valid,(tree_valid h.hi (by decide)).1.valid,
      (valueValid hg).1.valid⟩
  let v := b3dc0Run.res.toState u
  have st : Steps signImage u 5 5 v := symRun_sound b3dc0Run b3dc0_at u h.pc ob
  have rv : RegsPreserved Unwind.clobbers u v := SymState.regsPreserved rfl u _
  have m : v.mem = (post u ix count g).mem := by
    funext q
    change v.getMem q = (post u ix count g).getMem q
    dsimp only [v];rw [Result.toState_getMem,post_mem]
    simp only [b3dc0Run.res,memEval,Addr.eval,E.eval,BinOp.eval,a,b,h.copy,h.cnt]
  have chosen : Chosen s v sp ix count := by
    apply h.moveBelow rv
    intro q hi
    have := h.frame.space.below.extra
    change v.mem _ = _;rw [m];exact post_away h.hi _ (.inr (by omega))
  refine ⟨v,st,⟨chosen,h.result,h.copy,congrArg u.getMem h.loc,?_⟩,?_,m⟩
  · change u.getReg .x14 + 1#64 = _
    rw [h.cnt]
  · change (if u.getReg .x9 != u.getReg .x25 then 0x3e40 else 0x3dd4) = _
    have hi := h.hi
    have eq : addr ix = 1 ↔ ix = 1 := by
      rw [BitVec.toNat_eq,addr,BitVec.toNat_ofNat,show (1:Word).toNat = 1 from rfl];omega
    rw [h.id,h.one]
    by_cases e : ix = 1
    · rw [if_pos e,eq.mpr e];decide
    · have ne := mt eq.mp e
      rw [if_neg e,if_pos (by exact bne_iff_ne.mpr ne)]

theorem Posted.level {s u : MachineState} {sp ix g : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3dd4) :
    ∃ v, Steps signImage u 4 4 v ∧ Posted s v sp ix count g value ∧
      v.pc = (if u.getMem 1891664 = 3#64 then 0x3de4 else 0x3e40) ∧ v.mem = u.mem := by
  let v := b3dd4Run.res.toState u
  have st : Steps signImage u 4 4 v := symRun_sound b3dd4Run b3dd4_at u pc (by trivial)
  have rv : RegsPreserved Unwind.clobbers u v := SymState.regsPreserved rfl u _
  refine ⟨v,st,⟨h.unchanged rv rfl,h.result,h.copy,h.val,h.cnt⟩,?_,rfl⟩
  change (if u.getMem 1891664 != 3#64 then 0x3e40 else 0x3de4) = _
  simp only [bne_iff_ne,ne_eq,ite_not]

theorem After.dispatch {s u : MachineState} {sp ix g : ℕ} {count : Word}
    (h : After s u sp ix count g) (pos : 0 < g) (hg : g < 160000)
    (cnt : u.getMem (field ix 6) = count) :
    ∃ v c, Steps signImage u c c v ∧ c ≤ 19 ∧
      Posted s v sp ix count g (u.getMem (addr (valueAt g))) ∧
      v.pc = (if ix = 1 ∧ u.getMem 1891664 = 3#64 then 0x3de4 else 0x3e40) ∧
      v.mem = (post u ix count g).mem := by
  obtain ⟨w,sw,ready,m⟩ := h.success pos hg cnt
  obtain ⟨v,sv,res,pv,mv⟩ := ready.posted hg
  have actual : w.getMem (addr (valueAt g)) = u.getMem (addr (valueAt g)) := by
    unfold MachineState.getMem;rw [m]
  rw [actual] at res
  have stored : v.mem = (post u ix count g).mem := by
    rw [mv];simp only [post,MachineState.setMem,m]
  by_cases e : ix = 1
  · rw [if_pos e] at pv
    obtain ⟨f,sf,out,pf,mf⟩ := res.level pv
    have eq : v.getMem 1891664 = u.getMem 1891664 := by
      change v.mem _ = _;rw [stored];exact post_away h.hi _ (.inl (by decide))
    refine ⟨f,19,sw.trans (sv.trans sf),by decide,out,?_,mf.trans stored⟩
    simp only [pf,eq,e,true_and]
  · rw [if_neg e] at pv
    exact ⟨v,15,sw.trans sv,by decide,res,by rw [if_neg (by tauto)];exact pv,stored⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b3de4Code : List (BitVec 32) := [
  0x0089b703#32, 0x00d776b3#32, 0x001d4713#32, 0x01471713#32,
  0x00ed87b3#32, 0x00169713#32, 0x00e787b3#32]
shrincs_block b3de4Run := symRun {noAlias := true} b3de4Code 0x3de4#64 7
theorem b3de4_at : CodeAt signImage 0x3de4#64 b3de4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e00Code : List (BitVec 32) := [
  0x0007d683#32]
theorem b3e00_at : CodeAt signImage 0x3e00#64 b3e00Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3e00_fetch (s : MachineState) (h : s.pc = 0x3e00) :
    fetch signImage s = some (.base (.LHU .x13 .x15 0)) := by
  rw [CodeAt.fetch_at b3e00_at 0 0x0007d683#32 rfl s h];rfl

def b3e04Code : List (BitVec 32) := [
  0x12069863#32]
shrincs_block b3e04Run := symRun {noAlias := true} b3e04Code 0x3e04#64 1
theorem b3e04_at : CodeAt signImage 0x3e04#64 b3e04Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e08Code : List (BitVec 32) := [
  0x014d1d13#32, 0x01ad86b3#32, 0x00e686b3#32]
shrincs_block b3e08Run := symRun {noAlias := true} b3e08Code 0x3e08#64 3
theorem b3e08_at : CodeAt signImage 0x3e08#64 b3e08Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e14Code : List (BitVec 32) := [
  0x0006d703#32]
theorem b3e14_at : CodeAt signImage 0x3e14#64 b3e14Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3e14_fetch (s : MachineState) (h : s.pc = 0x3e14) :
    fetch signImage s = some (.base (.LHU .x14 .x13 0)) := by
  rw [CodeAt.fetch_at b3e14_at 0 0x0006d703#32 rfl s h];rfl

def b3e18Code : List (BitVec 32) := [
  0xf60712e3#32]
shrincs_block b3e18Run := symRun {noAlias := true} b3e18Code 0x3e18#64 1
theorem b3e18_at : CodeAt signImage 0x3e18#64 b3e18Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e1cCode : List (BitVec 32) := [
  0x00491713#32, 0x00791913#32, 0x40e90733#32, 0x00ea8733#32]
shrincs_block b3e1cRun := symRun {noAlias := true} b3e1cCode 0x3e1c#64 4
theorem b3e1c_at : CodeAt signImage 0x3e1c#64 b3e1cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e2cCode : List (BitVec 32) := [
  0x02873703#32, 0x40e6063b#32, 0x00160613#32]
shrincs_block b3e2cRun := symRun {noAlias := true} b3e2cCode 0x3e2c#64 3
theorem b3e2c_at : CodeAt signImage 0x3e2c#64 b3e2cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e38Code : List (BitVec 32) := [
  0x00c69023#32]
theorem b3e38_at : CodeAt signImage 0x3e38#64 b3e38Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3e38_fetch (s : MachineState) (h : s.pc = 0x3e38) :
    fetch signImage s = some (.base (.SH .x13 .x12 0)) := by
  rw [CodeAt.fetch_at b3e38_at 0 0x00c69023#32 rfl s h];rfl

def b3e3cCode : List (BitVec 32) := [
  0xf41ff06f#32]
shrincs_block b3e3cRun := symRun {noAlias := true} b3e3cCode 0x3e3c#64 1
theorem b3e3c_at : CodeAt signImage 0x3e3c#64 b3e3cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3f34Code : List (BitVec 32) := [
  0x00194593#32, 0x00459613#32, 0x00759593#32, 0x40c585b3#32,
  0x00ba85b3#32]
shrincs_block b3f34Run := symRun {noAlias := true} b3f34Code 0x3f34#64 5
theorem b3f34_at : CodeAt signImage 0x3f34#64 b3f34Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3f48Code : List (BitVec 32) := [
  0x0285b583#32, 0x00d585b3#32, 0xfff58613#32, 0x000d0663#32]
shrincs_block b3f48Run := symRun {noAlias := true} b3f48Code 0x3f48#64 4
theorem b3f48_at : CodeAt signImage 0x3f48#64 b3f48Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3f58Code : List (BitVec 32) := [
  0x00060593#32, 0xf8dff06f#32]
shrincs_block b3f58Run := symRun {noAlias := true} b3f58Code 0x3f58#64 2
theorem b3f58_at : CodeAt signImage 0x3f58#64 b3f58Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3f60Code : List (BitVec 32) := [
  0x00050593#32, 0x00060513#32, 0xf81ff06f#32]
shrincs_block b3f60Run := symRun {noAlias := true} b3f60Code 0x3f60#64 3
theorem b3f60_at : CodeAt signImage 0x3f60#64 b3f60Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Top layer, packed halfword buckets -/

def other (ix : ℕ) (count : Word) := 2*ix + (1 - side count)
theorem other_lt {ix : ℕ} (hi : ix < 512) (c : Word) : other ix c < 1024 := by
  unfold other;omega

theorem flipSide (c : Word) : addr (side c) ^^^ 1#64 = addr (1-side c) := by
  have := side_lt c
  have e : side c = 0 ∨ side c = 1 := by omega
  rcases e with e|e <;> rw [e] <;> decide

theorem flipSub {ix : ℕ} (hi : ix < 1024) (c : Word) :
    addr (sub ix c) ^^^ 1#64 = addr (other ix c) := by
  have := side_lt c
  have e : side c = 0 ∨ side c = 1 := by omega
  unfold sub other
  rcases e with e|e
  · rw [e,Nat.sub_zero,Nat.add_zero]
    simp only [addr,BitVec.toNat_eq,BitVec.toNat_xor,BitVec.toNat_ofNat,
      show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega : 2*ix < 2^64),
      Nat.mod_eq_of_lt (by omega : 2*ix+1 < 2^64)]
    exact Nat.xor_one_of_even ⟨ix,by omega⟩
  · rw [e,Nat.sub_self,Nat.add_zero]
    simp only [addr,BitVec.toNat_eq,BitVec.toNat_xor,BitVec.toNat_ofNat,
      show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : 2*ix+1 < 2^64)]
    rw [Nat.xor_one_of_odd ⟨ix,rfl⟩];omega

def bucket (b tag : ℕ) := topBase + 1048576*b + 2*tag
def tagOf (u : MachineState) (ix : ℕ) (val : Word) := (u.getMem (field ix 1) &&& val).toNat

theorem tagBound {u : MachineState} {ix : ℕ} {val : Word}
    (bound : (u.getMem (field ix 1)).toNat < 2^19) : tagOf u ix val < 2^19 := by
  rw [tagOf,BitVec.toNat_and];exact lt_of_le_of_lt Nat.and_le_left bound

theorem bucketBounds {b tag : ℕ} (hb : b < 2) (ht : tag < 2^19) :
    Aligned (bucket b tag) 2 ∧ 7128464 ≤ bucket b tag ∧ bucket b tag + 2 ≤ 9225616 := by
  unfold bucket topBase
  exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

theorem bucketPointer (b : ℕ) (tag : Word) :
    addr topBase + (addr b <<< 20) + (tag <<< 1) = addr (bucket b tag.toNat) := by
  have e : addr b <<< 20 = addr (1048576*b) := by
    rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,addr,addr,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have f : tag <<< 1 = addr (2*tag.toNat) := by
    rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,addr,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  rw [e,f,Walk.plus,Walk.plus];rfl

theorem packedRow {ix : ℕ} {w : Word} (h : w = addr ix) :
    ((w <<< 7)-(w <<< 4)) + 2531704#64 = start ix := by
  rw [h];exact SignerInsert.rowPtr ix

def pick (u : MachineState) (count : Word) (tag : Word) :=
  half u (bucket (1-side count) tag.toNat)
def current (u : MachineState) (count : Word) (tag : Word) :=
  half u (bucket (side count) tag.toNat)

structure Tested (s v : MachineState) (sp ix : ℕ) (count : Word) (g : ℕ)
    (tag : Word) (hit : ℕ) : Prop extends Chosen s v sp ix count where
  pc : v.pc = if hit = 0 then 0x3e08 else 0x3f34
  result : v.getReg .x10 = addr g
  copy : v.getReg .x12 = addr g
  cnt : v.getReg .x11 = count+1#64
  loc : v.getReg .x13 = addr hit
  offset : v.getReg .x14 = tag <<< 1

theorem Posted.probe {s u : MachineState} {sp ix g : ℕ} {count value tag : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3de4)
    (tagEq : u.getMem (field ix 1) &&& value = tag) (bound : tag.toNat < 2^19) :
    ∃ f, Steps signImage u 9 9 f ∧ Tested s f sp ix count g tag (pick u count tag) ∧
      f.mem = u.mem := by
  have eq := field_eq h.row 1 8#64 rfl
  have ob : b3de4Run.res.obligs u := by
    change accessValid (u.getReg .x19 + 8#64) 8 = true
    rw [eq];exact (tree_valid h.hi (by decide)).1.valid
  let v := b3de4Run.res.toState u
  have st : Steps signImage u 7 7 v := symRun_sound b3de4Run b3de4_at u pc ob
  have rv : RegsPreserved Unwind.clobbers u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3e00 := rfl
  have off : v.getReg .x14 = tag <<< 1 := by
    change (u.getMem (u.getReg .x19 + 8#64) &&& u.getReg .x13) <<< 1 = _
    rw [eq,h.val,tagEq]
  have ptr : v.getReg .x15 = addr (bucket (1-side count) tag.toNat) := by
    change u.getReg .x27 + ((u.getReg .x26 ^^^ 1#64) <<< 20) + v.getReg .x14 = _
    rw [h.top,h.sel,flipSide,off];exact bucketPointer _ _
  have load := Image.load (b3e00_fetch v pv) ptr (bucketBounds (by omega) bound).1
  rw [pv] at load
  let w := (v.setReg .x13 (addr (pick u count tag))).setPC 0x3e04
  have sw : Steps signImage v 1 1 w := load
  have rw' : RegsPreserved Unwind.clobbers v w := by
    intro r hr;cases r <;> simp [Unwind.clobbers] at hr <;> rfl
  let f := b3e04Run.res.toState w
  have sf : Steps signImage w 1 1 f := symRun_sound b3e04Run b3e04_at w rfl (by trivial)
  have rf : RegsPreserved Unwind.clobbers w f := SymState.regsPreserved rfl w _
  have chosen : Chosen s f sp ix count :=
    ((h.unchanged rv rfl).unchanged rw' rfl).unchanged rf rfl
  refine ⟨f,st.trans (sw.trans sf),⟨chosen,?_,h.result,h.copy,h.cnt,rfl,off⟩,rfl⟩
  change (if addr (pick u count tag) != 0#64 then 0x3f34 else 0x3e08) = _
  simp only [pick,bne_iff_ne,ne_eq,Walk.half_zero,ite_not]

/-- The current increment flips parity even across the 64-bit wrap point. -/
theorem oppositeParity (c : Word) :
    (c+1#64) &&& 1#64 = 0 ↔ side c ≠ 0 := by
  simp only [side,BitVec.toNat_eq,BitVec.toNat_and,
    show (1#64).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_add,
    show (0 : Word).toNat = 0 from rfl];omega

theorem sideZero (count : Word) : addr (side count) = 0#64 ↔ side count = 0 := by
  have := side_lt count
  rw [BitVec.toNat_eq,addr,BitVec.toNat_ofNat,show (0#64).toNat = 0 from rfl];omega

private theorem packHit {s v : MachineState} {sp x y : ℕ} {count : Word}
    (h : Frame s v sp) (pc : v.pc = if side count = 0 then 0x3f60 else 0x3f58)
    (hx : x < 160000) (hy : y < 160000)
    (a : v.getReg .x10 = addr x) (b : v.getReg .x12 = addr y) :
    ∃ f c, Steps signImage v c c f ∧ c ≤ 22 ∧
      Returned s f (order (count+1#64) x y) ∧ f.mem = v.mem := by
  by_cases e : side count = 0
  · rw [if_pos e] at pc
    let w := b3f60Run.res.toState v
    have st : Steps signImage v 3 3 w := symRun_sound b3f60Run b3f60_at v pc (by trivial)
    have rw' : RegsPreserved work v w := SymState.regsPreserved rfl v _
    have frame : Frame s w sp := h.move rw' (by intros;rfl)
    obtain ⟨f,sf,ret,m⟩ := pack frame rfl hx hy a b
    rw [order,if_neg (by rw [oppositeParity];exact not_not.mpr e)]
    exact ⟨f,22,st.trans sf,by decide,ret,m⟩
  · rw [if_neg e] at pc
    let w := b3f58Run.res.toState v
    have st : Steps signImage v 2 2 w := symRun_sound b3f58Run b3f58_at v pc (by trivial)
    have rw' : RegsPreserved work v w := SymState.regsPreserved rfl v _
    have frame : Frame s w sp := h.move rw' (by intros;rfl)
    obtain ⟨f,sf,ret,m⟩ := pack frame rfl hy hx b a
    rw [order,if_pos ((oppositeParity _).mpr e)]
    exact ⟨f,21,st.trans sf,by decide,ret,m⟩

private theorem minusOne {a : ℕ} (h : 0 < a) :
    addr a + 18446744073709551615#64 = addr (a-1) := by
  have eq : addr (a-1) + addr 1 = addr a := by rw [Walk.plus,Nat.sub_add_cancel h]
  rw [← eq,show 18446744073709551615#64 = -addr 1 from rfl,add_neg_cancel_right]

private theorem hitPayload (v : MachineState) :
    (b3f48Run.res.toState v).getReg .x12 =
      v.getMem (v.getReg .x11 + 40#64) + v.getReg .x13 + 18446744073709551615#64 := rfl

private theorem returnHit {s v : MachineState} {sp ix g hit base : ℕ} {count : Word}
    (h : Frame s v sp) (pc : v.pc = 0x3f48) (pos : 0 < hit) (hi : ix < 512)
    (hg : g < 160000) (hy : base+hit-1 < 160000)
    (row : v.getReg .x11 = start (other ix count))
    (result : v.getReg .x10 = addr g) (hit' : v.getReg .x13 = addr hit)
    (side' : v.getReg .x26 = addr (side count))
    (baseMem : v.getMem (field (other ix count) 5) = addr base) :
    ∃ f c, Steps signImage v c c f ∧ c ≤ 26 ∧
      Returned s f (order (count+1#64) g (base+hit-1)) ∧ f.mem = v.mem := by
  have eq := field_eq row 5 40#64 rfl
  have ob : b3f48Run.res.obligs v := by
    change accessValid (v.getReg .x11 + 40#64) 8 = true
    rw [eq];exact (tree_valid (other_lt hi count) (by decide)).1.valid
  let w := b3f48Run.res.toState v
  have sw : Steps signImage v 4 4 w := symRun_sound b3f48Run b3f48_at v pc ob
  have rw' : RegsPreserved work v w := SymState.regsPreserved rfl v _
  have frame : Frame s w sp :=
    h.move rw' (by intros;rfl)
  have base' : v.getMem (v.getReg .x11 + 40#64) = addr base := by rw [eq];exact baseMem
  have y : w.getReg .x12 = addr (base+hit-1) := by
    dsimp only [w];rw [hitPayload,base',hit',Walk.plus]
    exact minusOne (by omega)
  have pw : w.pc = if side count = 0 then 0x3f60 else 0x3f58 := by
    change (if v.getReg .x26 == 0#64 then 0x3f60 else 0x3f58) = _
    simp only [side',beq_iff_eq,sideZero]
  obtain ⟨f,c,sf,le,ret,m⟩ := packHit frame pw hg hy result y
  exact ⟨f,4+c,sw.trans sf,by omega,ret,m⟩

theorem Tested.hit {s u : MachineState} {sp ix g hit base : ℕ} {count tag : Word}
    (h : Tested s u sp ix count g tag hit) (pos : 0 < hit) (hi : ix < 512)
    (hg : g < 160000) (hy : base+hit-1 < 160000)
    (baseMem : u.getMem (field (other ix count) 5) = addr base) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 31 ∧
      Returned s f (order (count+1#64) g (base+hit-1)) ∧ f.mem = u.mem := by
  have pc := h.pc
  rw [if_neg (by omega)] at pc
  let v := b3f34Run.res.toState u
  have st : Steps signImage u 5 5 v := symRun_sound b3f34Run b3f34_at u pc (by trivial)
  have rv : RegsPreserved work u v := SymState.regsPreserved rfl u _
  have row : v.getReg .x11 = start (other ix count) := by
    change u.getReg .x21 + (((u.getReg .x18 ^^^ 1#64) <<< 7) -
      ((u.getReg .x18 ^^^ 1#64) <<< 4)) = _
    rw [h.trees,BitVec.add_comm]
    exact packedRow (by rw [h.subId,flipSub h.hi])
  have frame : Frame s v sp := h.frame.move rv (by intros;rfl)
  obtain ⟨f,c,sf,le,ret,m⟩ := returnHit frame rfl pos hi hg hy row h.result h.loc h.sel baseMem
  exact ⟨f,5+c,st.trans sf,by omega,ret,m⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## A missed top bucket keeps the first ID for the current side -/

structure Own (s v : MachineState) (sp ix : ℕ) (count : Word) (g : ℕ) (tag : Word)
    (old : ℕ) : Prop extends Control s v sp ix where
  pc : v.pc = if old = 0 then 0x3e1c else 0x3d7c
  subId : v.getReg .x18 = addr (sub ix count)
  copy : v.getReg .x12 = addr g
  cnt : v.getReg .x11 = count+1#64
  ptr : v.getReg .x13 = addr (bucket (side count) tag.toNat)

theorem Tested.miss {s u : MachineState} {sp ix g : ℕ} {count tag : Word}
    (h : Tested s u sp ix count g tag 0) (ht : tag.toNat < 2^19) :
    ∃ f, Steps signImage u 5 5 f ∧ Own s f sp ix count g tag (current u count tag) ∧
      f.mem = u.mem := by
  have pc : u.pc = 0x3e08 := h.pc
  let v := b3e08Run.res.toState u
  have st : Steps signImage u 3 3 v := symRun_sound b3e08Run b3e08_at u pc (by trivial)
  have rv : RegsPreserved temps u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3e14 := rfl
  have ptr : v.getReg .x13 = addr (bucket (side count) tag.toNat) := by
    change u.getReg .x27 + (u.getReg .x26 <<< 20) + u.getReg .x14 = _
    rw [h.top,h.sel,h.offset];exact bucketPointer _ _
  have load := Image.load (b3e14_fetch v pv) ptr (bucketBounds (side_lt count) ht).1
  rw [pv] at load
  let w := (v.setReg .x14 (addr (current u count tag))).setPC 0x3e18
  have sw : Steps signImage v 1 1 w := load
  have rw' : RegsPreserved temps v w := by
    intro r hr;cases r <;> simp [temps,Unwind.clobbers] at hr <;> rfl
  let f := b3e18Run.res.toState w
  have sf : Steps signImage w 1 1 f := symRun_sound b3e18Run b3e18_at w rfl (by trivial)
  have rf : RegsPreserved temps w f := SymState.regsPreserved rfl w _
  have ctrl : Control s f sp ix := ((h.same rv rfl).same rw' rfl).same rf rfl
  refine ⟨f,st.trans (sw.trans sf),⟨ctrl,?_,h.subId,h.copy,h.cnt,ptr⟩,rfl⟩
  change (if addr (current u count tag) != 0#64 then 0x3d7c else 0x3e1c) = _
  simp only [current,bne_iff_ne,ne_eq,Walk.half_zero,ite_not]

theorem localId {base g : ℕ} (le : base ≤ g) (hg : g < 160000)
    (bound : g-base+1 ≤ 15718) :
    ((BinOp.w .sub).eval (addr g) (addr base) + 1#64).toNat % 2^16 = g-base+1 := by
  change ((((addr g).truncate 32 - (addr base).truncate 32).signExtend 64) +
    1#64).toNat % 2^16 = _
  simp only [BitVec.toNat_add,BitVec.toNat_signExtend,BitVec.toNat_sub,
    BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat];split <;> omega

/-- After an unsuccessful probe, the cursor remains zero and fill tries
the opposite child on its next iteration. -/
theorem Control.again {s v : MachineState} {sp ix : ℕ} {count : Word}
    (h : Control s v sp ix) (pc : v.pc = 0x3d7c) (cnt : v.getReg .x11 = count)
    (cur : v.getMem (field ix 8) = 0) :
    ∃ w, Steps signImage v 2 2 w ∧ Loop s w sp ix count ∧ w.mem = v.mem := by
  have eq := field_eq h.row 8 64#64 rfl
  have ob : b3d7cRun.res.obligs v := by
    change accessValid (v.getReg .x19 + 64#64) 8 = true
    rw [eq];exact (tree_valid h.hi (by decide)).1.valid
  let u := b3d7cRun.res.toState v
  have st : Steps signImage v 1 1 u := symRun_sound b3d7cRun b3d7c_at v pc ob
  have ru : RegsPreserved temps v u := SymState.regsPreserved rfl v _
  let w := b3d80Run.res.toState u
  have sw : Steps signImage u 1 1 w := symRun_sound b3d80Run b3d80_at u rfl (by trivial)
  have rw' : RegsPreserved temps u w := SymState.regsPreserved rfl u _
  have val : u.getReg .x14 = 0 := (congrArg v.getMem eq).trans cur
  refine ⟨w,st.trans sw,⟨(h.same ru rfl).same rw' rfl,?_,cnt⟩,rfl⟩
  change (if u.getReg .x14 != 0#64 then 0x3d24 else 0x3d84) = _
  rw [val];decide

theorem storeTop {s u : MachineState} {sp ix base g p : ℕ} {c : Word}
    (h : Control s u sp ix) (pc : u.pc = 0x3e2c)
    (ptr : u.getReg .x13 = addr p) (hp : Aligned p 2) (up : p+2 ≤ 9225616)
    (baseMem : u.getMem (u.getReg .x14 + 40#64) = addr base)
    (ok : accessValid (u.getReg .x14 + 40#64) 8 = true)
    (cnt : u.getReg .x11 = c) (copy : u.getReg .x12 = addr g)
    (le : base ≤ g) (hg : g < 160000) (bound : g-base+1 ≤ 15718) :
    ∃ f, Steps signImage u 5 5 f ∧ Control s f sp ix ∧ f.pc = 0x3d7c ∧
      f.getReg .x11 = c ∧ f.mem = (writeH u p (g-base+1)).mem := by
  let v := b3e2cRun.res.toState u
  have st : Steps signImage u 3 3 v := symRun_sound b3e2cRun b3e2c_at u pc ok
  have rv : RegsPreserved temps u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3e38 := rfl
  have bits : (v.getReg .x12).toNat % 2^16 = g-base+1 := by
    change ((BinOp.w .sub).eval (u.getReg .x12) (u.getMem (u.getReg .x14 + 40#64)) +
      1#64).toNat % 2^16 = _
    rw [baseMem,copy];exact localId le hg bound
  have a : v.getReg .x13 + signExtend12 0#12 = addr p := by
    change u.getReg .x13 + 0#64 = _
    rw [ptr,BitVec.add_zero]
  have store := Image.store (b3e38_fetch v pv) a hp bits
  rw [pv] at store
  let w := (writeH v p (g-base+1)).setPC 0x3e3c
  have sw : Steps signImage v 1 1 w := store
  have rw' : RegsPreserved temps v w := fun _ _ => rfl
  have ctrl : Control s w sp ix := by
    apply (h.same rv rfl).move rw'
    intro q high
    have := h.frame.space.below.extra
    have ne : q ≠ alignToDword (addr p) := by
      rw [ne_eq,BitVec.toNat_eq,hp.floor];omega
    exact MachineState.getMem_setMem_ne ne
  let f := b3e3cRun.res.toState w
  have sf : Steps signImage w 1 1 f := symRun_sound b3e3cRun b3e3c_at w rfl (by trivial)
  have rf : RegsPreserved temps w f := SymState.regsPreserved rfl w _
  exact ⟨f,st.trans (sw.trans sf),ctrl.same rf rfl,rfl,cnt,rfl⟩

theorem Own.save {s u : MachineState} {sp ix g base : ℕ} {count tag : Word}
    (h : Own s u sp ix count g tag 0) (hi : ix < 512) (ht : tag.toNat < 2^19)
    (baseMem : u.getMem (field (sub ix count) 5) = addr base)
    (le : base ≤ g) (hg : g < 160000) (bound : g-base+1 ≤ 15718) :
    ∃ f, Steps signImage u 9 9 f ∧ Control s f sp ix ∧ f.pc = 0x3d7c ∧
      f.getReg .x11 = count+1#64 ∧
      f.mem = (writeH u (bucket (side count) tag.toNat) (g-base+1)).mem := by
  let v := b3e1cRun.res.toState u
  have st : Steps signImage u 4 4 v := symRun_sound b3e1cRun b3e1c_at u h.pc (by trivial)
  have rv : RegsPreserved temps u v := SymState.regsPreserved rfl u _
  have row : v.getReg .x14 = start (sub ix count) := by
    change u.getReg .x21 + ((u.getReg .x18 <<< 7) - (u.getReg .x18 <<< 4)) = _
    rw [h.trees,BitVec.add_comm];exact packedRow h.subId
  have eq := field_eq row 5 40#64 rfl
  have b : v.getMem (v.getReg .x14 + 40#64) = addr base := by rw [eq];exact baseMem
  have ok : accessValid (v.getReg .x14 + 40#64) 8 = true := by
    rw [eq];exact (tree_valid (sub_lt hi count) (by decide)).1.valid
  obtain ⟨hp,_,up⟩ := bucketBounds (side_lt count) ht
  obtain ⟨f,sf,out⟩ := storeTop (h.same rv rfl) rfl h.ptr hp up b ok h.cnt h.copy le hg bound
  exact ⟨f,st.trans sf,out⟩

def saveFirst (u : MachineState) (count tag : Word) (old j : ℕ) :=
  if old = 0 then writeH u (bucket (side count) tag.toNat) j else u

theorem Own.restart {s u : MachineState} {sp ix g base old : ℕ} {count tag : Word}
    (h : Own s u sp ix count g tag old) (hi : ix < 512) (ht : tag.toNat < 2^19)
    (baseMem : u.getMem (field (sub ix count) 5) = addr base)
    (le : base ≤ g) (hg : g < 160000) (bound : g-base+1 ≤ 15718)
    (cur : u.getMem (field ix 8) = 0) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 11 ∧ Loop s f sp ix (count+1#64) ∧
      f.mem = (saveFirst u count tag old (g-base+1)).mem := by
  by_cases e : old = 0
  · subst old
    obtain ⟨v,sv,ctrl,pc,cnt,m⟩ := h.save hi ht baseMem le hg bound
    have cur' : v.getMem (field ix 8) = 0 := by
      have b := bucketBounds (side_lt count) ht
      have a := tree_valid h.hi (f:=8) (by decide)
      have ne : field ix 8 ≠ alignToDword (addr (bucket (side count) tag.toNat)) := by
        rw [ne_eq,BitVec.toNat_eq,field,a.1.nat,b.1.floor];omega
      change v.mem _ = _
      rw [m];exact (MachineState.getMem_setMem_ne ne).trans cur
    obtain ⟨f,sf,loop,mf⟩ := ctrl.again pc cnt cur'
    exact ⟨f,11,sv.trans sf,by decide,loop,mf.trans m⟩
  · have pc := h.pc
    rw [if_neg e] at pc
    obtain ⟨f,sf,loop,m⟩ := h.again pc h.cnt cur
    rw [saveFirst,if_neg e];exact ⟨f,2,sf,by decide,loop,m⟩

theorem Tested.restart {s u : MachineState} {sp ix g base : ℕ} {count tag : Word}
    (h : Tested s u sp ix count g tag 0) (hi : ix < 512) (ht : tag.toNat < 2^19)
    (baseMem : u.getMem (field (sub ix count) 5) = addr base)
    (le : base ≤ g) (hg : g < 160000) (bound : g-base+1 ≤ 15718)
    (cur : u.getMem (field ix 8) = 0) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 16 ∧ Loop s f sp ix (count+1#64) ∧
      f.mem = (saveFirst u count tag (current u count tag) (g-base+1)).mem := by
  obtain ⟨v,sv,own,m⟩ := h.miss ht
  have same (q : Word) : v.getMem q = u.getMem q := by unfold MachineState.getMem;rw [m]
  obtain ⟨f,c,sf,le',loop,mf⟩ := own.restart hi ht ((same _).trans baseMem) le hg bound
    ((same _).trans cur)
  refine ⟨f,5+c,sv.trans sf,by omega,loop,?_⟩
  rw [mf];unfold saveFirst;split
  · simp only [writeH,MachineState.setHalfword,MachineState.setMem,MachineState.getMem,m]
  · exact m

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b3e40Code : List (BitVec 32) := [
  0x00491713#32, 0x00791793#32, 0x40e787b3#32, 0x00fa87b3#32]
shrincs_block b3e40Run := symRun {noAlias := true} b3e40Code 0x3e40#64 4
theorem b3e40_at : CodeAt signImage 0x3e40#64 b3e40Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e50Code : List (BitVec 32) := [
  0x0687b703#32, 0x0607b783#32, 0xfff70713#32, 0x00d77733#32,
  0x00f70733#32, 0x00271793#32, 0x00fb8833#32]
shrincs_block b3e50Run := symRun {noAlias := true} b3e50Code 0x3e50#64 7
theorem b3e50_at : CodeAt signImage 0x3e50#64 b3e50Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e6cCode : List (BitVec 32) := [
  0x00082703#32]
theorem b3e6c_at : CodeAt signImage 0x3e6c#64 b3e6cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3e6c_fetch (s : MachineState) (h : s.pc = 0x3e6c) :
    fetch signImage s = some (.base (.LW .x14 .x16 0)) := by
  rw [CodeAt.fetch_at b3e6c_at 0 0x00082703#32 rfl s h];rfl

def b3e70Code : List (BitVec 32) := [
  0x00070a63#32]
shrincs_block b3e70Run := symRun {noAlias := true} b3e70Code 0x3e70#64 1
theorem b3e70_at : CodeAt signImage 0x3e70#64 b3e70Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e74Code : List (BitVec 32) := [
  0x00fc0733#32]
shrincs_block b3e74Run := symRun {noAlias := true} b3e74Code 0x3e74#64 1
theorem b3e74_at : CodeAt signImage 0x3e74#64 b3e74Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e78Code : List (BitVec 32) := [
  0x00076703#32]
theorem b3e78_at : CodeAt signImage 0x3e78#64 b3e78Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3e78_fetch (s : MachineState) (h : s.pc = 0x3e78) :
    fetch signImage s = some (.base (.LWU .x14 .x14 0)) := by
  rw [CodeAt.fetch_at b3e78_at 0 0x00076703#32 rfl s h];rfl

def b3e7cCode : List (BitVec 32) := [
  0x00271713#32, 0x00ea0833#32]
shrincs_block b3e7cRun := symRun {noAlias := true} b3e7cCode 0x3e7c#64 2
theorem b3e7c_at : CodeAt signImage 0x3e7c#64 b3e7cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e84Code : List (BitVec 32) := [
  0x00000713#32]
shrincs_block b3e84Run := symRun {noAlias := true} b3e84Code 0x3e84#64 1
theorem b3e84_at : CodeAt signImage 0x3e84#64 b3e84Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3e88Code : List (BitVec 32) := [
  0x00a82023#32]
theorem b3e88_at : CodeAt signImage 0x3e88#64 b3e88Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3e88_fetch (s : MachineState) (h : s.pc = 0x3e88) :
    fetch signImage s = some (.base (.SW .x16 .x10 0)) := by
  rw [CodeAt.fetch_at b3e88_at 0 0x00a82023#32 rfl s h];rfl

/-! ## Ordinary bucket addressing -/

def slotWord (slots first value : Word) :=
  ((slots + 18446744073709551615#64) &&& value) + first

def slot (u : MachineState) (ix : ℕ) (value : Word) :=
  (slotWord (u.getMem (field ix 13)) (u.getMem (field ix 12)) value).toNat

theorem ofNat_addr (w : Word) : addr w.toNat = w := by simp [addr]

theorem slotBounds {slots first : ℕ} {value : Word}
    (pos : 0 < slots) (room : first+slots ≤ 160000) :
    (slotWord (addr slots) (addr first) value).toNat =
      ((slots-1) &&& value.toNat) + first ∧
    first ≤ (slotWord (addr slots) (addr first) value).toNat ∧
    (slotWord (addr slots) (addr first) value).toNat < first+slots := by
  have a : addr slots + 18446744073709551615#64 = addr (slots-1) := by
    have eq : addr (slots-1) + addr 1 = addr slots := by rw [Walk.plus,Nat.sub_add_cancel pos]
    rw [← eq,show 18446744073709551615#64 = -addr 1 from rfl,add_neg_cancel_right]
  rw [slotWord,a]
  have h : (slots-1) &&& value.toNat ≤ slots-1 := Nat.and_le_left
  simp only [BitVec.toNat_add,BitVec.toNat_and,addr,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : slots-1 < 2^64),Nat.mod_eq_of_lt (by omega : first < 2^64)]
  omega

def key (b : ℕ) := addr (keysBase + 4*b)
def tail (b : ℕ) := addr (hitsBase + 4*b)
def linkAt (g : ℕ) := addr (nextBase + 4*g)

theorem keyBounds {b : ℕ} (hb : b < 160000) :
    Aligned (keysBase+4*b) 4 ∧ 1891692 ≤ keysBase+4*b ∧ keysBase+4*b+4 ≤ 2531692 := by
  unfold keysBase;exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩
theorem tailBounds {b : ℕ} (hb : b < 160000) :
    Aligned (hitsBase+4*b) 4 ∧ 10889624 ≤ hitsBase+4*b ∧ hitsBase+4*b+4 ≤ 11529624 := by
  unfold hitsBase;exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩
theorem linkBounds {g : ℕ} (hg : g < 160000) :
    Aligned (nextBase+4*g) 4 ∧ 2646400 ≤ nextBase+4*g ∧ nextBase+4*g+4 ≤ 3286400 := by
  unfold nextBase;exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

theorem shift4 (w : Word) : w <<< 2 = addr (4*w.toNat) := by
  rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,addr,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega

theorem shift4addr {b : ℕ} (hb : b < 160000) : addr b <<< 2 = addr (4*b) := by
  rw [shift4,show (addr b).toNat = b by rw [addr,BitVec.toNat_ofNat];omega]

def entry (s : MachineState) (b : ℕ) := s.getWord32 (key b)
def lastId (s : MachineState) (b : ℕ) := (s.getWord32 (tail b)).toNat
def dest (s : MachineState) (b : ℕ) :=
  if entry s b = 0 then key b else linkAt (lastId s b)

def link (s : MachineState) (b g : ℕ) := s.setWord32 (dest s b) (BitVec.ofNat 32 g)

def scratch : List Reg := [.x14,.x15,.x16,.x17]
theorem Posted.move {s u v : MachineState} {sp ix g : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (r : RegsPreserved scratch u v)
    (m : ∀ q : Word, sp ≤ q.toNat → v.getMem q = u.getMem q) :
    Posted s v sp ix count g value :=
  ⟨h.moveBelow (r.mono (by decide)) m,(r _ (by decide)).trans h.result,
    (r _ (by decide)).trans h.copy,(r _ (by decide)).trans h.val,(r _ (by decide)).trans h.cnt⟩
theorem Posted.stay {s u v : MachineState} {sp ix g : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (r : RegsPreserved scratch u v)
    (m : v.mem = u.mem) : Posted s v sp ix count g value :=
  h.move r (by intro _ _;unfold MachineState.getMem;rw [m])

private theorem computeSlot {s u : MachineState} {sp ix g : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e50)
    (hi : ix < 512) (row : u.getReg .x15 = start (sub ix count)) :
    ∃ v, Steps signImage u 7 7 v ∧ Posted s v sp ix count g value ∧ v.pc = 0x3e6c ∧
      v.getReg .x15 = addr (4 * slot u (sub ix count) value) ∧
      v.getReg .x16 = key (slot u (sub ix count) value) ∧ v.mem = u.mem := by
  have a := field_eq row 12 96#64 rfl
  have b := field_eq row 13 104#64 rfl
  have ob : b3e50Run.res.obligs u := by
    simp only [Result.obligs,b3e50Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,b]
    exact ⟨(tree_valid (sub_lt hi count) (by decide)).1.valid,
      (tree_valid (sub_lt hi count) (by decide)).1.valid⟩
  let v := b3e50Run.res.toState u
  have st : Steps signImage u 7 7 v := symRun_sound b3e50Run b3e50_at u pc ob
  have rv : RegsPreserved scratch u v := SymState.regsPreserved rfl u _
  have off : v.getReg .x15 = addr (4 * slot u (sub ix count) value) := by
    change slotWord (u.getMem (u.getReg .x15+104#64)) (u.getMem (u.getReg .x15+96#64))
      (u.getReg .x13) <<< 2 = _
    rw [a,b,h.val];exact shift4 _
  refine ⟨v,st,h.stay rv rfl,rfl,off,?_,rfl⟩
  change u.getReg .x23 + v.getReg .x15 = _
  rw [h.keys,off,Walk.plus];rfl

theorem Posted.locate {s u : MachineState} {sp ix g : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e40) (hi : ix < 512) :
    ∃ v, Steps signImage u 11 11 v ∧ Posted s v sp ix count g value ∧ v.pc = 0x3e6c ∧
      v.getReg .x15 = addr (4 * slot u (sub ix count) value) ∧
      v.getReg .x16 = key (slot u (sub ix count) value) ∧ v.mem = u.mem := by
  let w := b3e40Run.res.toState u
  have st : Steps signImage u 4 4 w := symRun_sound b3e40Run b3e40_at u pc (by trivial)
  have rw' : RegsPreserved scratch u w := SymState.regsPreserved rfl u _
  have row : w.getReg .x15 = start (sub ix count) := by
    change u.getReg .x21 + ((u.getReg .x18 <<< 7) - (u.getReg .x18 <<< 4)) = _
    rw [h.trees,BitVec.add_comm];exact packedRow h.subId
  obtain ⟨v,sv,out⟩ := computeSlot (h.stay rw' rfl) rfl hi row
  exact ⟨v,st.trans sv,out⟩

private theorem lw {s : MachineState} {a : Word} (pc : s.pc = 0x3e6c)
    (ha : s.getReg .x16 = a) (hv : accessValid a 4 = true) :
    Steps signImage s 1 1 ((s.setReg .x14 ((s.getWord32 a).signExtend 64)).setPC 0x3e70) := by
  have he : ordinaryStep s (.base (.LW .x14 .x16 0)) =
      some ((s.setReg .x14 ((s.getWord32 a).signExtend 64)).setPC 0x3e70) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ha,
      show signExtend12 0 = (0:Word) by rfl,add_zero,hv,pc]
    rfl
  exact Steps.step (b3e6c_fetch s pc) he (Steps.refl _)

private theorem signedZero (w : BitVec 32) : w.signExtend 64 = 0#64 ↔ w = 0 := by
  constructor
  · intro h
    have he := congrArg BitVec.toNat h
    have hw := w.isLt
    rw [BitVec.toNat_signExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),
      show (0#64).toNat = 0 from rfl] at he
    apply BitVec.eq_of_toNat_eq
    change w.toNat = 0
    omega
  · intro h;rw [h];rfl

theorem Posted.checkEntry {s u : MachineState} {sp ix g b : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e6c) (hb : b < 160000)
    (ptr : u.getReg .x16 = key b) :
    ∃ v, Steps signImage u 2 2 v ∧ Posted s v sp ix count g value ∧
      v.pc = (if entry u b = 0 then 0x3e84 else 0x3e74) ∧
      v.getReg .x15 = u.getReg .x15 ∧ v.getReg .x16 = key b ∧ v.mem = u.mem := by
  let w := (u.setReg .x14 ((entry u b).signExtend 64)).setPC 0x3e70
  have st : Steps signImage u 1 1 w := lw pc ptr (keyBounds hb).1.valid
  have rw' : RegsPreserved scratch u w := by
    intro r hr;cases r <;> simp [scratch] at hr <;> rfl
  let v := b3e70Run.res.toState w
  have sv : Steps signImage w 1 1 v := symRun_sound b3e70Run b3e70_at w rfl (by trivial)
  have rv : RegsPreserved scratch w v := SymState.regsPreserved rfl w _
  refine ⟨v,st.trans sv,(h.stay rw' rfl).stay rv rfl,?_,rfl,ptr,rfl⟩
  change (if (entry u b).signExtend 64 == 0#64 then 0x3e84 else 0x3e74) = _
  simp only [beq_iff_eq,signedZero]

theorem Posted.readTail {s u : MachineState} {sp ix g b : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e74) (hb : b < 160000)
    (off : u.getReg .x15 = addr (4*b)) :
    ∃ f, Steps signImage u 4 4 f ∧ Posted s f sp ix count g value ∧ f.pc = 0x3e84 ∧
      f.getReg .x15 = addr (4*b) ∧ f.getReg .x16 = linkAt (lastId u b) ∧ f.mem = u.mem := by
  let v := b3e74Run.res.toState u
  have st : Steps signImage u 1 1 v := symRun_sound b3e74Run b3e74_at u pc (by trivial)
  have rv : RegsPreserved scratch u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3e78 := rfl
  have ptr : v.getReg .x14 = tail b := by
    change u.getReg .x24 + u.getReg .x15 = _
    rw [h.hits,off,Walk.plus];rfl
  have ld := Search.lwu_step (b3e78_fetch v pv) ptr (tailBounds hb).1.valid
  rw [pv] at ld
  let w := (v.setReg .x14 ((u.getWord32 (tail b)).zeroExtend 64)).setPC 0x3e7c
  have sw : Steps signImage v 1 1 w := ld
  have rw' : RegsPreserved scratch v w := by
    intro r hr;cases r <;> simp [scratch] at hr <;> rfl
  let f := b3e7cRun.res.toState w
  have sf : Steps signImage w 2 2 f := symRun_sound b3e7cRun b3e7c_at w rfl (by trivial)
  have rf : RegsPreserved scratch w f := SymState.regsPreserved rfl w _
  refine ⟨f,st.trans (sw.trans sf),((h.stay rv rfl).stay rw' rfl).stay rf rfl,rfl,off,?_,rfl⟩
  have a : w.getReg .x20 = addr nextBase := h.nexts
  have e : (w.getReg .x14).toNat = lastId u b := by
    change ((u.getWord32 (tail b)).zeroExtend 64).toNat = _
    have := (u.getWord32 (tail b)).isLt
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)];rfl
  change w.getReg .x20 + (w.getReg .x14 <<< 2) = _
  rw [a,shift4,e,Walk.plus];rfl

theorem Posted.selectDest {s u : MachineState} {sp ix g b : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e6c) (hb : b < 160000)
    (off : u.getReg .x15 = addr (4*b)) (ptr : u.getReg .x16 = key b) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 6 ∧ Posted s f sp ix count g value ∧ f.pc = 0x3e84 ∧
      f.getReg .x15 = addr (4*b) ∧ f.getReg .x16 = dest u b ∧ f.mem = u.mem := by
  obtain ⟨v,sv,out,pv,a,p,m⟩ := h.checkEntry pc hb ptr
  by_cases e : entry u b = 0
  · rw [if_pos e] at pv
    rw [dest,if_pos e]
    exact ⟨v,2,sv,by decide,out,pv,a.trans off,p,m⟩
  · rw [if_neg e] at pv
    obtain ⟨f,sf,res,pf,o,t,mf⟩ := out.readTail pv hb (a.trans off)
    have eq : lastId v b = lastId u b := by
      simp only [lastId,MachineState.getWord32,MachineState.getMem,m]
    rw [dest,if_neg e,← eq]
    exact ⟨f,6,sv.trans sf,by decide,res,pf,o,t,mf.trans m⟩

def Valid32 (a : Word) := accessValid a 4 = true ∧ a.toNat < 11529624

theorem destValid {s : MachineState} {b : ℕ} (hb : b < 160000)
    (ht : entry s b ≠ 0 → lastId s b < 160000) : Valid32 (dest s b) := by
  unfold dest
  split
  · have ok := keyBounds hb
    exact ⟨ok.1.valid,by rw [key,ok.1.nat];omega⟩
  · next e =>
    have ok := linkBounds (ht e)
    exact ⟨ok.1.valid,by rw [linkAt,ok.1.nat];omega⟩

theorem write32Below {sp : ℕ} {a : Word} {s : MachineState} {x : BitVec 32}
    (space : Space sp) (valid : Valid32 a) (q : Word) (lo : sp ≤ q.toNat) :
    (s.setWord32 a x).getMem q = s.getMem q := by
  have := space.below.extra
  have := valid.2
  have ne : q ≠ alignToDword a := by rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat];omega
  exact MachineState.getMem_setMem_ne ne

theorem Posted.writeDest {s u : MachineState} {sp ix g : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e84)
    (valid : Valid32 (u.getReg .x16)) :
    ∃ f, Steps signImage u 2 2 f ∧ Posted s f sp ix count g value ∧ f.pc = 0x3e8c ∧
      f.getReg .x14 = 0 ∧ f.getReg .x15 = u.getReg .x15 ∧
      f.mem = (u.setWord32 (u.getReg .x16) (BitVec.ofNat 32 g)).mem := by
  let v := b3e84Run.res.toState u
  have sv : Steps signImage u 1 1 v := symRun_sound b3e84Run b3e84_at u pc (by trivial)
  have rv : RegsPreserved scratch u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3e88 := rfl
  have ptr : v.getReg .x16 + signExtend12 0#12 = u.getReg .x16 := BitVec.add_zero _
  have id : v.getReg .x10 = addr g := h.result
  have st := Search.sw_step (b3e88_fetch v pv) ptr id valid.1
  rw [pv,show (addr g).truncate 32 = BitVec.ofNat 32 g from Search.trunc_word g] at st
  let f := (v.setWord32 (u.getReg .x16) (BitVec.ofNat 32 g)).setPC 0x3e8c
  have rf : RegsPreserved scratch v f := fun _ _ => rfl
  have out : Posted s f sp ix count g value :=
    (h.stay rv rfl).move rf (write32Below h.frame.space valid)
  exact ⟨f,sv.trans st,out,rfl,rfl,rfl,rfl⟩

theorem Posted.link {s u : MachineState} {sp ix g b : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e40) (hi : ix < 512)
    (bEq : slot u (sub ix count) value = b) (hb : b < 160000)
    (ht : entry u b ≠ 0 → lastId u b < 160000) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 19 ∧ Posted s f sp ix count g value ∧
      f.pc = 0x3e8c ∧ f.getReg .x14 = 0 ∧ f.getReg .x15 = addr (4*b) ∧
      f.mem = (SignerFill.link u b g).mem := by
  obtain ⟨v,sv,ready,pv,off,ptr,m⟩ := h.locate pc hi
  rw [bEq] at off ptr
  obtain ⟨w,c,sw,le,out,pw,a,b',mw⟩ := ready.selectDest pv hb off ptr
  have eq : dest v b = dest u b := by
    simp only [dest,entry,lastId,MachineState.getWord32,MachineState.getMem,m]
  rw [eq] at b'
  obtain ⟨f,sf,res,pf,z,o,mf⟩ := out.writeDest pw (by rw [b'];exact destValid hb ht)
  refine ⟨f,11+(c+2),sv.trans (sw.trans sf),by omega,res,pf,z,o.trans a,?_⟩
  rw [mf,b'];simp only [SignerFill.link,MachineState.setWord32,MachineState.setMem,
    MachineState.getMem,mw,m]

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def b3e8cCode : List (BitVec 32) := [
  0x00194813#32, 0x00481893#32, 0x00781813#32, 0x41180833#32,
  0x010a8833#32]
shrincs_block b3e8cRun := symRun {noAlias := true} b3e8cCode 0x3e8c#64 5
theorem b3e8c_at : CodeAt signImage 0x3e8c#64 b3e8cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3ea0Code : List (BitVec 32) := [
  0x06883883#32, 0x00fc07b3#32, 0x06083803#32]
shrincs_block b3ea0Run := symRun {noAlias := true} b3ea0Code 0x3ea0#64 3
theorem b3ea0_at : CodeAt signImage 0x3ea0#64 b3ea0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3eacCode : List (BitVec 32) := [
  0x00a7a023#32]
theorem b3eac_at : CodeAt signImage 0x3eac#64 b3eacCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3eac_fetch (s : MachineState) (h : s.pc = 0x3eac) :
    fetch signImage s = some (.base (.SW .x15 .x10 0)) := by
  rw [CodeAt.fetch_at b3eac_at 0 0x00a7a023#32 rfl s h];rfl

def b3eb0Code : List (BitVec 32) := [
  0xfff88893#32, 0x00d8f6b3#32, 0x010686b3#32, 0x00269693#32,
  0x00db86b3#32]
shrincs_block b3eb0Run := symRun {noAlias := true} b3eb0Code 0x3eb0#64 5
theorem b3eb0_at : CodeAt signImage 0x3eb0#64 b3eb0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3ec4Code : List (BitVec 32) := [
  0x0006e683#32]
theorem b3ec4_at : CodeAt signImage 0x3ec4#64 b3ec4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3ec4_fetch (s : MachineState) (h : s.pc = 0x3ec4) :
    fetch signImage s = some (.base (.LWU .x13 .x13 0)) := by
  rw [CodeAt.fetch_at b3ec4_at 0 0x0006e683#32 rfl s h];rfl

def b3ec8Code : List (BitVec 32) := [
  0x00261613#32, 0x00ca0633#32]
shrincs_block b3ec8Run := symRun {noAlias := true} b3ec8Code 0x3ec8#64 2
theorem b3ec8_at : CodeAt signImage 0x3ec8#64 b3ec8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3ed0Code : List (BitVec 32) := [
  0x00062023#32]
theorem b3ed0_at : CodeAt signImage 0x3ed0#64 b3ed0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b3ed0_fetch (s : MachineState) (h : s.pc = 0x3ed0) :
    fetch signImage s = some (.base (.SW .x12 .x0 0)) := by
  rw [CodeAt.fetch_at b3ed0_at 0 0x00062023#32 rfl s h];rfl

def b3ed4Code : List (BitVec 32) := [
  0x04d9b023#32, 0xea0684e3#32]
shrincs_block b3ed4Run := symRun {noAlias := true} b3ed4Code 0x3ed4#64 2
theorem b3ed4_at : CodeAt signImage 0x3ed4#64 b3ed4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b3edcCode : List (BitVec 32) := [
  0x00068713#32, 0xe45ff06f#32]
shrincs_block b3edcRun := symRun {noAlias := true} b3edcCode 0x3edc#64 2
theorem b3edc_at : CodeAt signImage 0x3edc#64 b3edcCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Saving the new tail, clearing the link, and reading the opposite bucket -/

def setTail (s : MachineState) (b g : ℕ) := s.setWord32 (tail b) (BitVec.ofNat 32 g)
def clearLink (s : MachineState) (g : ℕ) := s.setWord32 (linkAt g) 0
def enqueue (s : MachineState) (b g : ℕ) := clearLink (setTail (SignerFill.link s b g) b g) g

structure Sibling (s u : MachineState) (sp ix g b : ℕ) (count value : Word) : Prop
    extends Posted s u sp ix count g value where
  pc : u.pc = 0x3ea0
  rowAt : u.getReg .x16 = start (other ix count)
  off : u.getReg .x15 = addr (4*b)
  zero : u.getReg .x14 = 0

theorem Posted.sibling {s u : MachineState} {sp ix g b : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e8c)
    (zero : u.getReg .x14 = 0) (off : u.getReg .x15 = addr (4*b)) :
    ∃ v, Steps signImage u 5 5 v ∧ Sibling s v sp ix g b count value ∧ v.mem = u.mem := by
  let v := b3e8cRun.res.toState u
  have st : Steps signImage u 5 5 v := symRun_sound b3e8cRun b3e8c_at u pc (by trivial)
  have rv : RegsPreserved scratch u v := SymState.regsPreserved rfl u _
  refine ⟨v,st,⟨h.stay rv rfl,rfl,?_,off,zero⟩,rfl⟩
  change u.getReg .x21 + (((u.getReg .x18 ^^^ 1#64) <<< 7) -
    ((u.getReg .x18 ^^^ 1#64) <<< 4)) = _
  rw [h.trees,BitVec.add_comm]
  exact packedRow (by rw [h.subId,flipSub h.hi])

theorem Sibling.store {s u : MachineState} {sp ix g b : ℕ} {count value : Word}
    (h : Sibling s u sp ix g b count value) (hi : ix < 512) (hb : b < 160000) :
    ∃ w, Steps signImage u 4 4 w ∧ Posted s w sp ix count g value ∧
      w.pc = 0x3eb0 ∧ w.getReg .x14 = 0 ∧
      w.getReg .x16 = u.getMem (field (other ix count) 12) ∧
      w.getReg .x17 = u.getMem (field (other ix count) 13) ∧
      w.mem = (setTail u b g).mem := by
  have a := field_eq h.rowAt 12 96#64 rfl
  have d := field_eq h.rowAt 13 104#64 rfl
  have ob : b3ea0Run.res.obligs u := by
    simp only [Result.obligs,b3ea0Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,d]
    exact ⟨(tree_valid (other_lt hi count) (by decide)).1.valid,
      (tree_valid (other_lt hi count) (by decide)).1.valid⟩
  let v := b3ea0Run.res.toState u
  have st : Steps signImage u 3 3 v := symRun_sound b3ea0Run b3ea0_at u h.pc ob
  have rv : RegsPreserved scratch u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3eac := rfl
  have ptr : v.getReg .x15 + signExtend12 0#12 = tail b := by
    change u.getReg .x24 + u.getReg .x15 + 0#64 = _
    rw [BitVec.add_zero,h.hits,h.off,Walk.plus];rfl
  have valid : Valid32 (tail b) := by
    have ok := tailBounds hb
    exact ⟨ok.1.valid,by rw [tail,ok.1.nat];omega⟩
  have id : v.getReg .x10 = addr g := h.result
  have sw := Search.sw_step (b3eac_fetch v pv) ptr id valid.1
  rw [pv,show (addr g).truncate 32 = BitVec.ofNat 32 g from Search.trunc_word g] at sw
  let w := (setTail v b g).setPC 0x3eb0
  have rw' : RegsPreserved scratch v w := fun _ _ => rfl
  have out : Posted s w sp ix count g value :=
    (h.stay rv rfl).move rw' (write32Below h.frame.space valid)
  exact ⟨w,st.trans sw,out,rfl,h.zero,congrArg u.getMem a,congrArg u.getMem d,rfl⟩

structure Fetched (s v : MachineState) (sp ix g z : ℕ) (count : Word) : Prop
    extends Control s v sp ix where
  pc : v.pc = 0x3ec8
  result : v.getReg .x10 = addr g
  cnt : v.getReg .x11 = count
  copy : v.getReg .x12 = addr g
  head : v.getReg .x13 = addr z
  zero : v.getReg .x14 = 0

theorem Posted.fetchOther {s u : MachineState} {sp ix g op : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3eb0)
    (zero : u.getReg .x14 = 0) (ho : op < 160000)
    (eq : (slotWord (u.getReg .x17) (u.getReg .x16) value).toNat = op) :
    ∃ f, Steps signImage u 6 6 f ∧ Fetched s f sp ix g (entry u op).toNat (count+1#64) ∧
      f.mem = u.mem := by
  let v := b3eb0Run.res.toState u
  have st : Steps signImage u 5 5 v := symRun_sound b3eb0Run b3eb0_at u pc (by trivial)
  have rv : RegsPreserved temps u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3ec4 := rfl
  have ptr : v.getReg .x13 = key op := by
    change u.getReg .x23 + (slotWord (u.getReg .x17) (u.getReg .x16) (u.getReg .x13) <<< 2) = _
    rw [h.keys,h.val,shift4,eq,Walk.plus];rfl
  have ld := Search.lwu_step (b3ec4_fetch v pv) ptr (keyBounds ho).1.valid
  have q : (v.getWord32 (key op)).zeroExtend 64 = addr (entry u op).toNat := by
    change (entry u op).zeroExtend 64 = _
    rw [BitVec.toNat_eq,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat]
  rw [pv,q] at ld
  let f := (v.setReg .x13 (addr (entry u op).toNat)).setPC 0x3ec8
  have rf : RegsPreserved temps v f := by
    intro r hr;cases r <;> simp [temps,Unwind.clobbers] at hr <;> rfl
  exact ⟨f,st.trans ld,⟨(h.same rv rfl).same rf rfl,rfl,h.result,h.cnt,h.copy,rfl,zero⟩,rfl⟩

structure Cleared (s v : MachineState) (sp ix g z : ℕ) (count : Word) : Prop
    extends Control s v sp ix where
  pc : v.pc = 0x3ed4
  result : v.getReg .x10 = addr g
  cnt : v.getReg .x11 = count
  head : v.getReg .x13 = addr z
  zero : v.getReg .x14 = 0

theorem Fetched.clear {s u : MachineState} {sp ix g z : ℕ} {count : Word}
    (h : Fetched s u sp ix g z count) (hg : g < 160000) :
    ∃ f, Steps signImage u 3 3 f ∧ Cleared s f sp ix g z count ∧
      f.mem = (clearLink u g).mem := by
  let v := b3ec8Run.res.toState u
  have st : Steps signImage u 2 2 v := symRun_sound b3ec8Run b3ec8_at u h.pc (by trivial)
  have rv : RegsPreserved temps u v := SymState.regsPreserved rfl u _
  have pv : v.pc = 0x3ed0 := rfl
  have ptr : v.getReg .x12 = linkAt g := by
    change u.getReg .x20 + (u.getReg .x12 <<< 2) = _
    rw [h.nexts,h.copy,shift4addr hg,Walk.plus];rfl
  have valid : Valid32 (linkAt g) := by
    have ok := linkBounds hg
    exact ⟨ok.1.valid,by rw [linkAt,ok.1.nat];omega⟩
  have sw := Search.sw_zero (b3ed0_fetch v pv) ptr valid.1
  rw [pv] at sw
  let f := (clearLink v g).setPC 0x3ed4
  have rf : RegsPreserved temps v f := fun _ _ => rfl
  have ctrl : Control s f sp ix := (h.same rv rfl).move rf (write32Below h.frame.space valid)
  exact ⟨f,st.trans sw,⟨ctrl,rfl,h.result,h.cnt,h.head,h.zero⟩,rfl⟩

structure Decided (s v : MachineState) (sp ix g z : ℕ) (count : Word) : Prop
    extends Control s v sp ix where
  pc : v.pc = if z = 0 then 0x3d80 else 0x3edc
  result : v.getReg .x10 = addr g
  cnt : v.getReg .x11 = count
  head : v.getReg .x13 = addr z
  zero : v.getReg .x14 = 0

def setCursorTo (u : MachineState) (ix z : ℕ) := u.setMem (field ix 8) (addr z)

theorem Cleared.decideHead {s u : MachineState} {sp ix g z : ℕ} {count : Word}
    (h : Cleared s u sp ix g z count) (hz : z < 160000) :
    ∃ v, Steps signImage u 2 2 v ∧ Decided s v sp ix g z count ∧
      v.mem = (setCursorTo u ix z).mem := by
  have eq := field_eq h.row 8 64#64 rfl
  have ok := tree_valid h.hi (f:=8) (by decide)
  have ob : b3ed4Run.res.obligs u := by
    change accessValid (u.getReg .x19 + 64#64) 8 = true
    rw [eq];exact ok.1.valid
  let v := b3ed4Run.res.toState u
  have st : Steps signImage u 2 2 v := symRun_sound b3ed4Run b3ed4_at u h.pc ob
  have rv : RegsPreserved temps u v := SymState.regsPreserved rfl u _
  have m : v.mem = (setCursorTo u ix z).mem := by
    funext q
    change v.getMem q = (setCursorTo u ix z).getMem q
    dsimp only [v];rw [Result.toState_getMem,setCursorTo,← mem_store]
    simp only [b3ed4Run.res,memEval,Addr.eval,E.eval,eq,h.head]
  have ctrl : Control s v sp ix := by
    apply h.move rv
    intro q lo
    have := h.frame.space.below.extra
    have ne : q ≠ field ix 8 := by rw [ne_eq,BitVec.toNat_eq,field,ok.1.nat];omega
    change v.mem _ = _;rw [m];exact MachineState.getMem_setMem_ne ne
  refine ⟨v,st,⟨ctrl,?_,h.result,h.cnt,h.head,h.zero⟩,m⟩
  have e : addr z = 0#64 ↔ z = 0 := by
    rw [BitVec.toNat_eq,addr,BitVec.toNat_ofNat,show (0#64).toNat = 0 from rfl];omega
  change (if u.getReg .x13 == 0#64 then 0x3d80 else 0x3edc) = _
  simp only [h.head,beq_iff_eq,e]

theorem Decided.miss {s u : MachineState} {sp ix g : ℕ} {count : Word}
    (h : Decided s u sp ix g 0 count) :
    ∃ f, Steps signImage u 1 1 f ∧ Loop s f sp ix count ∧ f.mem = u.mem := by
  let f := b3d80Run.res.toState u
  have st : Steps signImage u 1 1 f := symRun_sound b3d80Run b3d80_at u h.pc (by trivial)
  have rf : RegsPreserved temps u f := SymState.regsPreserved rfl u _
  refine ⟨f,st,⟨h.same rf rfl,?_,h.cnt⟩,rfl⟩
  change (if u.getReg .x14 != 0#64 then 0x3d24 else 0x3d84) = _
  rw [h.zero];decide

theorem Decided.hit {s u : MachineState} {sp ix g z : ℕ} {count : Word}
    (h : Decided s u sp ix g z count) (pos : 0 < z) (hg : g < 160000) (hz : z < 160000) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 31 ∧ Returned s f (order count g z) ∧
      f.mem = (popped u ix z).mem := by
  have pc := h.pc
  rw [if_neg (by omega)] at pc
  let v := b3edcRun.res.toState u
  have sv : Steps signImage u 2 2 v := symRun_sound b3edcRun b3edc_at u pc (by trivial)
  have rv : RegsPreserved Unwind.clobbers u v := SymState.regsPreserved rfl u _
  have ready : Ready s v sp ix := h.toReady.move rv rfl
  obtain ⟨f,c,sf,le,ret,m⟩ := pop ready rfl hg hz h.result h.head
  have eq : v.getReg .x11 = count := h.cnt
  rw [eq] at ret
  exact ⟨f,2+c,sv.trans sf,by omega,ret,m⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Complete ordinary enqueue operation -/

theorem linkField {s : MachineState} {b ix g j : ℕ} (hi : ix < 1024) (hj : j < 14)
    (hb : b < 160000) (ht : entry s b ≠ 0 → lastId s b < 160000) :
    (SignerFill.link s b g).getMem (field ix j) = s.getMem (field ix j) := by
  have ok := tree_valid hi hj
  have ne : field ix j ≠ alignToDword (dest s b) := by
    rw [ne_eq,BitVec.toNat_eq,field,ok.1.nat,dest]
    split
    · have h := keyBounds hb
      rw [key,h.1.floor];omega
    · next e =>
      have h := linkBounds (ht e)
      rw [linkAt,h.1.floor];omega
  exact MachineState.getMem_setMem_ne ne

theorem slotAfter {s v : MachineState} {b ix g : ℕ} (hi : ix < 1024) (value : Word)
    (hb : b < 160000) (ht : entry s b ≠ 0 → lastId s b < 160000)
    (m : v.mem = (SignerFill.link s b g).mem) : slot v ix value = slot s ix value := by
  have fld (j : ℕ) (hj : j < 14) : v.getMem (field ix j) = s.getMem (field ix j) := by
    change v.mem _ = _;rw [m];exact linkField hi hj hb ht
  rw [slot,fld 13 (by decide),fld 12 (by decide)];rfl

theorem entryAfter {s : MachineState} {b op g : ℕ} (hb : b < 160000)
    (ht : entry s b ≠ 0 → lastId s b < 160000) (ho : op < 160000) (diff : op ≠ b) :
    entry (setTail (SignerFill.link s b g) b g) op = entry s op := by
  have t := tailBounds hb
  have k := keyBounds ho
  have atail : (tail b).toNat % 4 = 0 := by rw [tail,t.1.nat];exact t.1.mod
  have akey : (key op).toNat % 4 = 0 := by rw [key,k.1.nat];exact k.1.mod
  have ne : key op ≠ tail b := by rw [ne_eq,BitVec.toNat_eq,key,tail,k.1.nat,t.1.nat];omega
  rw [entry,setTail,Search.store32_other _ _ _ _ atail akey ne]
  have p : (dest s b).toNat % 4 = 0 ∧ key op ≠ dest s b := by
    unfold dest
    split
    · have h := keyBounds hb
      rw [ne_eq,BitVec.toNat_eq,key,key,h.1.nat,k.1.nat]
      exact ⟨h.1.mod,by omega⟩
    · next e =>
      have h := linkBounds (ht e)
      rw [ne_eq,BitVec.toNat_eq,key,linkAt,h.1.nat,k.1.nat]
      exact ⟨h.1.mod,by omega⟩
  exact Search.store32_other _ _ _ _ p.1 akey p.2

theorem entryMove {s u v w : MachineState} {b op g : ℕ} (hb : b < 160000)
    (ht : entry s b ≠ 0 → lastId s b < 160000) (ho : op < 160000) (diff : op ≠ b)
    (m : u.mem = (SignerFill.link s b g).mem) (m' : w.mem = (setTail u b g).mem)
    (m'' : v.mem = w.mem) :
    entry v op = entry s op := by
  rw [← entryAfter (g:=g) hb ht ho diff]
  simp only [entry,MachineState.getWord32,MachineState.getMem,m'',m',setTail,
    MachineState.setWord32,MachineState.setMem,m]

structure Slots (u : MachineState) (ix b op : ℕ) (count value : Word) : Prop where
  hi : ix < 512
  selected : slot u (sub ix count) value = b
  opposite : slot u (other ix count) value = op
  hb : b < 160000
  ho : op < 160000
  disjoint : op ≠ b
  tail : entry u b ≠ 0 → lastId u b < 160000
  head : (entry u op).toNat < 160000

theorem Posted.queue {s u : MachineState} {sp ix g b op : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e40) (hg : g < 160000)
    (a : Slots u ix b op count value) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 39 ∧
      Decided s f sp ix g (entry u op).toNat (count+1#64) ∧
      f.mem = (setCursorTo (enqueue u b g) ix (entry u op).toNat).mem := by
  obtain ⟨l,c,sl,le,r,pl,zl,o,ml⟩ := h.link pc a.hi a.selected a.hb a.tail
  obtain ⟨v,sv,sib,mv⟩ := r.sibling pl zl o
  have m := mv.trans ml
  obtain ⟨w,sw,r',pw,zw,a₁,a₂,mw⟩ := sib.store a.hi a.hb
  have ptr : (slotWord (w.getReg .x17) (w.getReg .x16) value).toNat = op := by
    rw [a₁,a₂]
    exact (slotAfter (other_lt a.hi count) value a.hb a.tail m).trans a.opposite
  obtain ⟨q,sq,got,mq⟩ := r'.fetchOther pw zw a.ho ptr
  rw [entryMove a.hb a.tail a.ho a.disjoint m mw rfl] at got
  obtain ⟨t,st,clear,mt⟩ := got.clear hg
  obtain ⟨f,sf,decided,mf⟩ := clear.decideHead a.head
  refine ⟨f,c+(5+(4+(6+(3+2)))),sl.trans (sv.trans (sw.trans
    (sq.trans (st.trans sf)))),by omega,decided,?_⟩
  rw [mf];simp only [setCursorTo,enqueue,MachineState.setMem,mt,clearLink,MachineState.setWord32,
    MachineState.getMem,mq,mw,setTail,m]

def Decision (s u f : MachineState) (sp ix g z : ℕ) (count : Word) : Prop :=
  if z = 0 then Loop s f sp ix count ∧ f.mem = u.mem
  else Returned s f (order count g z) ∧ f.mem = (popped u ix z).mem

theorem Decided.resolve {s v u : MachineState} {sp ix g z : ℕ} {count : Word}
    (h : Decided s v sp ix g z count) (hg : g < 160000) (hz : z < 160000)
    (m : v.mem = u.mem) :
    ∃ f c, Steps signImage v c c f ∧ c ≤ (if z = 0 then 1 else 31) ∧
      Decision s u f sp ix g z count := by
  by_cases e : z = 0
  · subst z
    obtain ⟨f,st,res,mf⟩ := h.miss
    exact ⟨f,1,st,by decide,res,mf.trans m⟩
  · obtain ⟨f,c,st,le,res,mf⟩ := h.hit (by omega) hg hz
    rw [if_neg e]
    refine ⟨f,c,st,le,?_⟩
    rw [Decision,if_neg e]
    refine ⟨res,?_⟩
    rw [mf];simp only [popped,nextId,MachineState.getWord32,MachineState.setMem,MachineState.getMem,m]

theorem Posted.ordinary {s u : MachineState} {sp ix g b op : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e40) (hg : g < 160000)
    (a : Slots u ix b op count value) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ (if (entry u op).toNat = 0 then 40 else 70) ∧
      Decision s (setCursorTo (enqueue u b g) ix (entry u op).toNat) f
        sp ix g (entry u op).toNat (count+1#64) := by
  obtain ⟨v,c,sv,le,r,m⟩ := h.queue pc hg a
  obtain ⟨f,d,sf,le',out⟩ := r.resolve hg a.head m
  exact ⟨f,c+d,sv.trans sf,by split <;> split at le' <;> omega,out⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Top bucket and ordinary queue as steps of the same loop -/

def baseId (u : MachineState) (ix : ℕ) := (u.getMem (field ix 5)).toNat
def topTag (u : MachineState) (ix : ℕ) (value : Word) := u.getMem (field ix 1) &&& value
def localEntry (u : MachineState) (ix : ℕ) (count : Word) (g : ℕ) :=
  g - baseId u (sub ix count) + 1
def globalEntry (u : MachineState) (ix : ℕ) (count : Word) (hit : ℕ) :=
  baseId u (other ix count) + hit - 1

structure TopValid (u : MachineState) (ix : ℕ) (count : Word) (g : ℕ) (value : Word) : Prop where
  hi : ix < 512
  mask : (u.getMem (field ix 1)).toNat < 2^19
  zero : u.getMem (field ix 8) = 0
  le : baseId u (sub ix count) ≤ g
  bound : localEntry u ix count g ≤ 15718
  positive : 0 < baseId u (other ix count)
  hit : let j := pick u count (topTag u ix value)
        0 < j → globalEntry u ix count j < 160000

structure Transition where
  mem : MachineState
  id : ℕ
  matchId : ℕ

/-- Zero id means exhaustion. Zero match with a positive id continues the loop.
With two positive ids, fill returns them in the order fixed by the old parity. -/
def Transition.result (t : Transition) (s f : MachineState) (sp ix : ℕ) (count : Word) :=
  (if t.id = 0 then Returned s f 0
   else if t.matchId = 0 then Loop s f sp ix (count+1#64)
   else Returned s f (order (count+1#64) t.id t.matchId)) ∧ f.mem = t.mem.mem

def topStep (u : MachineState) (ix : ℕ) (count : Word) (g : ℕ) (value : Word) : Transition :=
  let tag := topTag u ix value
  let j := pick u count tag
  if j = 0 then
    ⟨saveFirst u count tag (current u count tag) (localEntry u ix count g),g,0⟩
  else ⟨u,g,globalEntry u ix count j⟩

theorem Posted.topStep {s u : MachineState} {sp ix g : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3de4)
    (pos : 0 < g) (hg : g < 160000) (ok : TopValid u ix count g value) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 40 ∧
      (SignerFill.topStep u ix count g value).result s f sp ix count := by
  let tag := topTag u ix value
  let j := pick u count tag
  have ht : tag.toNat < 2^19 := tagBound ok.mask
  obtain ⟨v,sv,test,m⟩ := h.probe pc (tag:=tag) rfl ht
  have same (q : Word) : v.getMem q = u.getMem q := by unfold MachineState.getMem;rw [m]
  have base (b : ℕ) : v.getMem (field b 5) = addr (baseId u b) := by
    rw [same,baseId,ofNat_addr]
  by_cases e : j = 0
  · change Tested s v sp ix count g tag j at test
    rw [e] at test
    obtain ⟨f,c,sf,le,res,mf⟩ := test.restart ok.hi ht (base _) ok.le hg ok.bound
      ((same _).trans ok.zero)
    refine ⟨f,9+c,sv.trans sf,by omega,?_⟩
    unfold SignerFill.topStep
    dsimp only
    rw [if_pos e]
    simp only [Transition.result,if_neg pos.ne',if_true]
    refine ⟨res,?_⟩
    rw [mf]
    simp only [saveFirst,current,half,MachineState.getHalfword,MachineState.getMem,m,tag,localEntry]
    split
    · simp only [writeH,MachineState.setHalfword,MachineState.setMem,MachineState.getMem,m]
    · exact m
  · have p : 0 < j := Nat.pos_of_ne_zero e
    have hy : globalEntry u ix count j < 160000 := ok.hit p
    obtain ⟨f,c,sf,le,res,mf⟩ := test.hit p ok.hi hg hy (base _)
    refine ⟨f,9+c,sv.trans sf,by omega,?_⟩
    unfold SignerFill.topStep
    dsimp only
    rw [if_neg e]
    have ny : globalEntry u ix count j ≠ 0 := by
      have := ok.positive;unfold globalEntry;omega
    dsimp only [j,tag] at ny
    simp only [Transition.result,if_neg pos.ne',if_neg ny]
    exact ⟨res,mf.trans m⟩

def queueStep (u : MachineState) (ix b op g : ℕ) : Transition :=
  let z := (entry u op).toNat
  let v := setCursorTo (enqueue u b g) ix z
  ⟨if z = 0 then v else popped v ix z,g,z⟩

theorem Posted.queueStep {s u : MachineState} {sp ix g b op : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value) (pc : u.pc = 0x3e40)
    (pos : 0 < g) (hg : g < 160000) (ok : Slots u ix b op count value) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 70 ∧
      (SignerFill.queueStep u ix b op g).result s f sp ix count := by
  obtain ⟨f,c,st,le,out⟩ := h.ordinary pc hg ok
  refine ⟨f,c,st,by split at le <;> omega,?_⟩
  by_cases e : (entry u op).toNat = 0
  · simpa only [SignerFill.queueStep,Transition.result,if_neg pos.ne',if_pos e,Decision] using out
  · simpa only [SignerFill.queueStep,Transition.result,if_neg pos.ne',if_neg e,Decision] using out


def guardFor (u : MachineState) (ix : ℕ) (count : Word) (g : ℕ) (value : Word) : Prop :=
  if ix = 1 ∧ u.getMem 1891664 = 3#64 then TopValid u ix count g value
  else Slots u ix (slot u (sub ix count) value) (slot u (other ix count) value) count value

def nextStep (u : MachineState) (ix : ℕ) (count : Word) (g : ℕ) (value : Word) : Transition :=
  if ix = 1 ∧ u.getMem 1891664 = 3#64 then topStep u ix count g value
  else queueStep u ix (slot u (sub ix count) value) (slot u (other ix count) value) g

theorem Posted.advance {s u : MachineState} {sp ix g : ℕ} {count value : Word}
    (h : Posted s u sp ix count g value)
    (pc : u.pc = if ix = 1 ∧ u.getMem 1891664 = 3#64 then 0x3de4 else 0x3e40)
    (pos : 0 < g) (hg : g < 160000) (ok : guardFor u ix count g value) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 70 ∧
      (nextStep u ix count g value).result s f sp ix count := by
  unfold guardFor at ok
  unfold nextStep
  by_cases e : ix = 1 ∧ u.getMem 1891664 = 3#64
  · rw [if_pos e] at pc ok ⊢
    obtain ⟨f,c,st,le,out⟩ := h.topStep pc pos hg ok
    exact ⟨f,c,st,by omega,out⟩
  · rw [if_neg e] at pc ok ⊢
    exact h.queueStep pc pos hg ok

theorem TopValid.move {u v : MachineState} {ix g : ℕ} {count value : Word}
    (ok : TopValid u ix count g value) (m : v.mem = u.mem) :
    TopValid v ix count g value := by
  exact ⟨ok.hi,
    by simpa only [MachineState.getMem,m] using ok.mask,
    by simpa only [MachineState.getMem,m] using ok.zero,
    by simpa only [baseId,MachineState.getMem,m] using ok.le,
    by simpa only [localEntry,baseId,MachineState.getMem,m] using ok.bound,
    by simpa only [baseId,MachineState.getMem,m] using ok.positive,
    by simpa only [pick,half,topTag,globalEntry,baseId,MachineState.getHalfword,
      MachineState.getMem,m] using ok.hit⟩

theorem Slots.move {u v : MachineState} {ix b op : ℕ} {count value : Word}
    (ok : Slots u ix b op count value) (m : v.mem = u.mem) :
    Slots v ix b op count value :=
  ⟨ok.hi,
    by simpa only [slot,MachineState.getMem,m] using ok.selected,
    by simpa only [slot,MachineState.getMem,m] using ok.opposite,
    ok.hb,ok.ho,ok.disjoint,
    by simpa only [entry,lastId,MachineState.getWord32,MachineState.getMem,m] using ok.tail,
    by simpa only [entry,MachineState.getWord32,MachineState.getMem,m] using ok.head⟩

theorem guardMove {u v : MachineState} {ix g : ℕ} {count value : Word}
    (ok : guardFor u ix count g value) (m : v.mem = u.mem) :
    guardFor v ix count g value := by
  have eq : v.getMem 1891664 = u.getMem 1891664 := by unfold MachineState.getMem;rw [m]
  have e (j : ℕ) : slot v j value = slot u j value := by
    simp only [slot,MachineState.getMem,m]
  unfold guardFor at ok ⊢
  rw [eq,e,e]
  split
  · next h => rw [if_pos h] at ok;exact ok.move m
  · next h => rw [if_neg h] at ok;exact ok.move m

def SafeChild (u : MachineState) (ix : ℕ) (count : Word) (g : ℕ) : Prop :=
  g ≠ 0 → g < 160000 ∧ u.getMem (field ix 6) = count ∧
    guardFor (post u ix count g) ix count g (u.getMem (addr (valueAt g)))

def Continued (s u f : MachineState) (sp ix : ℕ) (count : Word) (g : ℕ) :=
  if g = 0 then Returned s f 0 ∧ f.mem = u.mem
  else ∃ v, v.mem = (post u ix count g).mem ∧
    (nextStep v ix count g (u.getMem (addr (valueAt g)))).result s f sp ix count

theorem After.finish {s u : MachineState} {sp ix g : ℕ} {count : Word}
    (h : After s u sp ix count g) (valid : SafeChild u ix count g) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 89 ∧ Continued s u f sp ix count g := by
  by_cases e : g = 0
  · subst g
    obtain ⟨f,sf,out⟩ := h.fail
    exact ⟨f,21,sf,by decide,out⟩
  · obtain ⟨hg,cnt,ok⟩ := valid e
    obtain ⟨v,c,sv,le,r,pc,m⟩ := h.dispatch (Nat.pos_of_ne_zero e) hg cnt
    have layer : v.getMem 1891664 = u.getMem 1891664 := by
      change v.mem _ = _;rw [m];exact post_away h.hi _ (.inl (by decide))
    rw [← layer] at pc
    obtain ⟨f,d,sf,ld,res⟩ := r.advance pc (Nat.pos_of_ne_zero e) hg (guardMove ok m)
    refine ⟨f,c+d,sv.trans sf,by omega,?_⟩
    rw [Continued,if_neg e];exact ⟨v,m,res⟩

/-- Postcondition for the recursive call to more. It records the callee result
and live stack, together with the safety conditions on the bucket arrays. -/
def ChildResult {α : Type} (v : MachineState) (sp ix : ℕ) (count : Word)
    (P : MachineState → ℕ → α → Prop) (u : MachineState) (a : α) :=
  ∃ g, SignerInsert.Returned v u g ∧
    (∀ q : Word, sp ≤ q.toNat → u.getMem q = v.getMem q) ∧
    SafeChild u ix count g ∧ P u g a

def RoundResult {α : Type} (s : MachineState) (sp ix : ℕ) (count : Word)
    (P : MachineState → ℕ → α → Prop) (f : MachineState) (a : α) :=
  ∃ u g, P u g a ∧ Continued s u f sp ix count g

theorem Loop.round {α : Type} {s u : MachineState} {sp ix d : ℕ} {count : Word}
    {p : OracleComp HashSpec α} {P : MachineState → ℕ → α → Prop}
    (h : Loop s u sp ix count)
    (more : ∀ v, Child s v sp ix count → v.mem = u.mem →
      Within signImage v p d (ChildResult v sp ix count P)) :
    Within signImage u p (d+94) (RoundResult s sp ix count P) := by
  obtain ⟨v,sv,child,m⟩ := h.child
  rw [show d+94 = 5+(d+89) by omega]
  refine Within.prefix_steps sv ((more v child m).suffix_steps ?_) le_rfl le_rfl
  rintro w a ⟨g,ret,keep,ok,res⟩
  obtain ⟨f,c,st,le,out⟩ := (child.resume ret keep).finish ok
  exact ⟨f,c,c,st,le,le,w,g,res,out⟩

theorem Loop.bind {α β : Type} {s u : MachineState} {sp ix d e : ℕ} {count : Word}
    {p : OracleComp HashSpec α} {P : MachineState → ℕ → α → Prop}
    {next : α → OracleComp HashSpec β} {Q : MachineState → β → Prop}
    (h : Loop s u sp ix count)
    (more : ∀ v, Child s v sp ix count → v.mem = u.mem →
      Within signImage v p d (ChildResult v sp ix count P))
    (run : ∀ w g a f, P w g a → Continued s w f sp ix count g →
      Within signImage f (next a) e Q) :
    Within signImage u (p >>= next) (d+94+e) Q := by
  refine (h.round more).bind ?_
  rintro f a ⟨w,g,res,out⟩
  exact run w g a f res out

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Bucket geometry and link capacity from the four actual shapes -/

namespace Geometry
open ShrincsGolfCandidate.S2769 (Tr)
open KeyRoot.Search KeyRoot.Search.Queue.World

theorem beneath {whole middle tr : Tr} {root a child : Search.Init.Args}
    (h : SubtreeAt whole root middle a) (k : SubtreeAt middle a tr child) :
    SubtreeAt whole root tr child := by
  induction h with
  | here => exact k
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)

theorem bucketLimit {whole tr : Tr} {root a : Search.Init.Args}
    (h : SubtreeAt whole root tr a) :
    Search.Init.nextBucket tr a ≤ Search.Init.nextBucket whole root := by
  induction h with
  | here => exact le_rfl
  | left _ ih =>
    refine ih.trans ?_
    simp only [Search.Init.nextBucket,Search.Init.buckets,Search.Init.left];omega
  | right _ ih =>
    refine ih.trans ?_
    simp only [Search.Init.nextBucket,Search.Init.buckets,Search.Init.right];omega

structure Children (ix first second slots baseL baseR capL capR : ℕ) : Prop where
  hi : ix < 512
  positive : 0 < slots
  apart : first+slots ≤ second
  upper : second+slots ≤ 17776
  left : Alloc.Room (2*ix) baseL capL
  right : Alloc.Room (2*ix+1) baseR capR

theorem children {l b n : ℕ} {lt rt : Tr} {a : Search.Init.Args}
    (hl : l < 4) (h : SubtreeAt (treeShape l) (Alloc.start l) (.join b n lt rt) a) :
    Children a.t (Search.Init.left a b).bid (Search.Init.right a b lt).bid
      (Search.Init.fan b) (Search.Init.base lt (Search.Init.left a b))
      (Search.Init.base rt (Search.Init.right a b lt)) lt.cap rt.cap := by
  have pos := (Alloc.admitted h (Alloc.capacities hl)).1
  have hleft : SubtreeAt (treeShape l) (Alloc.start l) lt (Search.Init.left a b) :=
    beneath h (.left (.here _ _))
  have hright : SubtreeAt (treeShape l) (Alloc.start l) rt (Search.Init.right a b lt) :=
    beneath h (.right (.here _ _))
  have low := Alloc.subtree hl hleft (by change 2*a.t ≠ 1;omega)
  have high := Alloc.subtree hl hright (by change 2*a.t+1 ≠ 1;omega)
  have lim := (bucketLimit h).trans (Alloc.limits hl).2.2
  refine ⟨?_,?_,?_,?_,low,high⟩
  · have bound : 2*a.t+1 < 1024 := high.tree
    omega
  · unfold Search.Init.fan;positivity
  · simp only [Search.Init.left,Search.Init.right];omega
  · simp only [Search.Init.nextBucket,Search.Init.buckets,Search.Init.right] at lim ⊢
    omega

structure Loaded (s : MachineState) (ix first second slots baseL baseR capL capR : ℕ) : Prop
    extends Children ix first second slots baseL baseR capL capR where
  firstWord : s.getMem (field (2*ix) 12) = addr first
  firstSlots : s.getMem (field (2*ix) 13) = addr slots
  secondWord : s.getMem (field (2*ix+1) 12) = addr second
  secondSlots : s.getMem (field (2*ix+1) 13) = addr slots
  leftBase : s.getMem (field (2*ix) 5) = addr baseL
  rightBase : s.getMem (field (2*ix+1) 5) = addr baseR

variable {s : MachineState} {ix first second slots baseL baseR capL capR : ℕ}

theorem Loaded.range (h : Loaded s ix first second slots baseL baseR capL capR) (value : Word) :
    first ≤ slot s (2*ix) value ∧ slot s (2*ix) value < first+slots ∧
    second ≤ slot s (2*ix+1) value ∧ slot s (2*ix+1) value < second+slots := by
  simp only [slot,h.firstWord,h.firstSlots,h.secondWord,h.secondSlots]
  have dx := h.apart
  have hi := h.upper
  have left := (slotBounds (value:=value) h.positive (by omega : first+slots ≤ 160000)).2
  have right := (slotBounds (value:=value) h.positive (by omega : second+slots ≤ 160000)).2
  exact ⟨left.1,left.2,right⟩

theorem Loaded.distinct (h : Loaded s ix first second slots baseL baseR capL capR)
    (count value : Word) :
    slot s (sub ix count) value < 17776 ∧ slot s (other ix count) value < 17776 ∧
    slot s (other ix count) value ≠ slot s (sub ix count) value := by
  have dx := h.apart
  have hi := h.upper
  have r := h.range value
  have := side_lt count
  have e : side count = 0 ∨ side count = 1 := by omega
  unfold sub other
  rcases e with e|e
  · rw [e,Nat.sub_zero,Nat.add_zero];omega
  · simp only [e,show (1:ℕ)-1 = 0 by rfl,Nat.add_zero];omega

theorem Loaded.ordinary (h : Loaded s ix first second slots baseL baseR capL capR)
    (count value : Word)
    (tail : entry s (slot s (sub ix count) value) ≠ 0 →
      lastId s (slot s (sub ix count) value) < 160000)
    (head : (entry s (slot s (other ix count) value)).toNat < 160000) :
    Slots s ix (slot s (sub ix count) value) (slot s (other ix count) value) count value := by
  obtain ⟨a,b,c⟩ := h.distinct count value
  exact ⟨h.hi,rfl,rfl,by omega,by omega,c,tail,head⟩

def selectedBound (count : Word) (l r : ℕ) := if side count = 0 then l else r
def oppositeBound (count : Word) (l r : ℕ) := if side count = 0 then r else l

theorem Loaded.ids (h : Loaded s ix first second slots baseL baseR capL capR) (count : Word) :
    Alloc.Room (sub ix count) (baseId s (sub ix count)) (selectedBound count capL capR) ∧
    Alloc.Room (other ix count) (baseId s (other ix count)) (oppositeBound count capL capR) := by
  have low := h.left.last
  have high := h.right.last
  have x : baseId s (2*ix) = baseL := by
    rw [baseId,h.leftBase,addr,BitVec.toNat_ofNat];omega
  have y : baseId s (2*ix+1) = baseR := by
    rw [baseId,h.rightBase,addr,BitVec.toNat_ofNat];omega
  have := side_lt count
  have e : side count = 0 ∨ side count = 1 := by omega
  unfold sub other selectedBound oppositeBound
  rcases e with e|e
  · rw [e,Nat.sub_zero,Nat.add_zero,x,y,if_pos rfl,if_pos rfl]
    exact ⟨h.left,h.right⟩
  · simp only [e,show (1:ℕ)-1 = 0 by rfl,Nat.add_zero,x,y,if_neg (by decide : (1:ℕ) ≠ 0)]
    exact ⟨h.right,h.left⟩

theorem Loaded.top {count value : Word} {g : ℕ}
    (h : Loaded s ix first second slots baseL baseR capL capR)
    (mask : (s.getMem (field ix 1)).toNat < 2^19)
    (zero : s.getMem (field ix 8) = 0)
    (lo : baseId s (sub ix count) ≤ g)
    (up : g < baseId s (sub ix count)+2*selectedBound count capL capR)
    (stored : pick s count (topTag s ix value) ≤ 2*oppositeBound count capL capR) :
    0 < g ∧ g < 160000 ∧ TopValid s ix count g value := by
  obtain ⟨a,b⟩ := h.ids count
  have := a.first
  have := a.last
  have := a.limit
  have := b.first
  have := b.last
  refine ⟨by omega,by omega,h.hi,mask,zero,lo,?_,by omega,?_⟩
  · unfold localEntry;omega
  · intro hit pos
    unfold globalEntry
    dsimp only [hit];omega

/-- For each real join node, ordinary buckets retain all agreement bits.
The one 19-bit layer uses the dedicated compressed table. -/
def widths (l : ℕ) : Tr → ℕ → Bool
  | .tip _, _ => true
  | .join b _ x y, t =>
    decide (b ≤ if t = 1 ∧ l = 3 then 19 else 10) &&
      widths l x (2*t) && widths l y (2*t+1)

theorem allWidths {l : ℕ} (hl : l < 4) : widths l (treeShape l) 1 = true := by
  interval_cases l <;> decide +kernel

theorem subWidths {l : ℕ} {whole tr : Tr} {a root : Search.Init.Args}
    (h : SubtreeAt whole root tr a) (ok : widths l whole root.t = true) :
    widths l tr a.t = true := by
  induction h with
  | here => exact ok
  | left _ ih =>
    rw [widths,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ih ok.1.2
  | right _ ih =>
    rw [widths,Bool.and_eq_true] at ok
    exact ih ok.2

theorem width {l b n : ℕ} {lt rt : Tr} {a : Search.Init.Args}
    (hl : l < 4) (h : SubtreeAt (treeShape l) (Alloc.start l) (.join b n lt rt) a) :
    b ≤ if a.t = 1 ∧ l = 3 then 19 else 10 := by
  have ok := subWidths h (allWidths hl)
  rw [widths,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact of_decide_eq_true ok.1.1

theorem storedMod {s : MachineState} {i b : ℕ} {x : Node}
    (h : SignerInsert.Value s i x) (hb : b ≤ 64) :
    x.toNat % 2^b = (s.getMem (addr (valueAt i))).toNat % 2^b := by
  have hd : 2^b ∣ (2:ℕ)^64 := Nat.pow_dvd_pow 2 hb
  have hx := Triple.value h
  calc
    x.toNat % 2^b = (x.toNat % 2^64) % 2^b := (Nat.mod_mod_of_dvd _ hd).symm
    _ = (s.getMem (addr (valueAt i))).toNat % 2^b := by
      rw [hx,Nat.add_mul_mod_self_right,Nat.mod_mod_of_dvd _ hd];rfl

theorem index {i b start : ℕ} {x : Node} (h : SignerInsert.Value s i x) (hb : b ≤ 10)
    (off : s.getMem (field ix 12) = addr start)
    (size : s.getMem (field ix 13) = addr (Search.Init.fan b))
    (room : start + Search.Init.fan b ≤ 160000) :
    slot s ix (s.getMem (addr (valueAt i))) = start + x.toNat % 2^b := by
  have fan : Search.Init.fan b = 2^b := by rw [Search.Init.fan,min_eq_left hb]
  rw [fan] at size room
  rw [slot,size,off,(slotBounds (Nat.two_pow_pos b) room).1,Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod,← storedMod h (by omega),Nat.add_comm]

theorem agrees {i j b start : ℕ} {x y : Node} (hx : SignerInsert.Value s i x)
    (hy : SignerInsert.Value s j y) (hb : b ≤ 10)
    (off : s.getMem (field ix 12) = addr start)
    (size : s.getMem (field ix 13) = addr (Search.Init.fan b))
    (room : start + Search.Init.fan b ≤ 160000) :
    slot s ix (s.getMem (addr (valueAt i))) = slot s ix (s.getMem (addr (valueAt j))) ↔
    S2769.agree b x y = true := by
  rw [index hx hb off size room,index hy hb off size room,S2769.agree,
    beq_iff_eq,Nat.add_left_cancel_iff]

end Geometry

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Signer more as the specification's nextM -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Replay (seen)

/-- An AVL lookup fails exactly when the ideal list has not seen this value. -/
def Catalogue (t : Tree) (vs : List Node) : Prop :=
  ∀ x : Node, lookup t x.toNat = none ↔ vs.contains x = false

theorem Catalogue.empty : Catalogue .nil [] := by
  intro x;exact iff_of_true rfl rfl

theorem Catalogue.push {t : Tree} {vs : List Node} (h : Catalogue t vs)
    (valid : Valid vs.length t) (x : Node) :
    Catalogue (insert t ⟨x.toNat,vs.length+1⟩).tree (vs ++ [x]) := by
  have post := insert_post (e:=⟨x.toNat,vs.length+1⟩) valid rfl
  intro y
  by_cases e : y = x
  · subst y
    have hit : lookup (insert t ⟨x.toNat,vs.length+1⟩).tree x.toNat =
        some (chosen t ⟨x.toNat,vs.length+1⟩) := post.target
    simp [hit]
  · have ne : y.toNat ≠ x.toNat := fun he => e (BitVec.eq_of_toNat_eq he)
    rw [post.other _ ne,h y]
    simp [e]

def supplied (base n : ℕ) (a : Option VT) := if a.isSome then base+n else 0

structure History (f : MachineState) (ix base : ℕ) (vs : List Node) : Prop where
  count : f.getMem (field ix 7) = addr vs.length
  dictionary : ∃ t, Catalogue t vs ∧ Rep f (.seen ix base) vs.length t

structure Delivery (s : MachineState) (sp ix base n : ℕ) (f : MachineState)
    (z : Option VT × St) : Prop where
  ret : SignerInsert.Returned s f (supplied base n z.1)
  above : ∀ q : Word, sp+224 ≤ q.toNat → f.getMem q = s.getMem q
  value : ∀ a, z.1 = some a → SignerInsert.Value f (base+n) a.val
  history : History f ix base (seen z.2)

theorem History.move {s f : MachineState} {ix base : ℕ} {vs : List Node}
    (h : History s ix base vs) (m : f.mem = s.mem) : History f ix base vs := by
  have keep (q : Word) : f.getMem q = s.getMem q := by unfold MachineState.getMem;rw [m]
  obtain ⟨t,c,r⟩ := h.dictionary
  exact ⟨(keep _).trans h.count,t,c,r.stable (fun q _ _ => keep q)⟩

theorem delivered {s v f : MachineState} {sp ix base x y : ℕ} {vs : List Node}
    {t : Tree} {a : VT} {st : St} (c : Catalogue t vs) (valid : Valid vs.length t)
    (out : SignerMore.Outcome s v sp ix base vs.length x y t f a.val)
    (above : ∀ q : Word, sp+224 ≤ q.toNat → f.getMem q = s.getMem q)
    (eq : seen st = vs ++ [a.val]) :
    Delivery s sp ix base vs.length f (if vs.contains a.val then none else some a,st) := by
  obtain ⟨w,inserted,m⟩ := out.trace
  have fresh := inserted.fresh out.call.frame.space.inner
  have hist : History w ix base (seen st) := by
    rw [eq]
    have len : (vs ++ [a.val]).length = vs.length+1 := by simp
    exact ⟨by rw [len];exact fresh.count,_,c.push valid a.val,by rw [len];exact fresh.seen⟩
  have keep : SignerInsert.Value f (base+vs.length) a.val := by
    unfold SignerInsert.Value SignerInsert.nodeAt
    unfold MachineState.getMem;rw [m];exact fresh.value
  have ret := out.result
  rw [SignerMore.outcome] at ret
  cases e : vs.contains a.val with
  | false =>
    rw [if_pos ((c a.val).mpr e)] at ret
    exact ⟨ret,above,by intro v h;cases h;exact keep,hist.move m⟩
  | true =>
    rw [if_neg (fun h => by have := (c a.val).mp h;rw [e] at this;contradiction)] at ret
    exact ⟨ret,above, (by intro v h;cases h),hist.move m⟩

theorem full {s : MachineState} {sp ix base n cap : ℕ} {st : St} {ctx : Ctx} {tr : Tr}
    {k i : ℕ} (h : SignerMore.Request s ix n cap) (no : cap ≤ n)
    (hist : History s ix base (seen st)) (eq : nextM ctx tr k i st = pure (none,st)) :
    Within signImage s (nextM ctx tr k i st) 11 (Delivery s sp ix base n) := by
  obtain ⟨f,sf,ret,m⟩ := h.full no
  have above : ∀ q : Word, sp+224 ≤ q.toNat → f.getMem q = s.getMem q := by
    intro q _;unfold MachineState.getMem;rw [m]
  have d : Delivery s sp ix base n f (none,st) :=
    ⟨ret,above, (by intro v hv;cases hv),hist.move m⟩
  rw [eq];exact Within.prefix_steps sf (Within.ret _ d) le_rfl le_rfl

def tipOut (vs : List Node) (x : Node) : Option VT × St :=
  (if vs.contains x then none else some (.low x vs.length),.tip (vs ++ [x]))

theorem tip {s : MachineState} {sp ix base cap l k i : ℕ}
    {pos : Pos} {xs vs : List Node} {t : Tree}
    (h : SignerMore.Request s ix vs.length cap)
    (space : SignerMore.Space sp) (rsp : s.getReg .x2 = cell (addr sp) 28)
    (row : SignerMore.Row s ix base vs.length t) (cat : Catalogue t vs)
    (coord : SignerInsert.Coordinates s ix l (HT.tree pos l) k i)
    (isTip : s.getMem (field ix 4) ≠ 0) (shape : k = 1 ∨ deep l / 2 ≤ 2*i)
    (deepMem : k ≠ 1 → sp+224 ≤ 16773336 ∧
      s.getMem (addr (SignerInsert.depthSlot l)) = addr (deep l))
    (len : xs.length = N l) (range : SignerInsert.leafOffset l k i + 1 < N l)
    (leaves : SignerInsert.Leaves s xs) :
    Within signImage s (nextM (context pos l xs) (.tip cap) k i (.tip vs))
      1709 (Delivery s sp ix base vs.length) := by
  by_cases yes : vs.length < cap
  · have run := h.tip yes space rsp row coord isTip shape deepMem len range leaves
    have mapped := run.map (tipOut vs)
      (Q:=Delivery s sp ix base vs.length) (by
        intro f x out
        have above := SignerMore.TipResult.above out
        obtain ⟨v,_,trace⟩ := out
        exact delivered (a:=.low x vs.length) cat row.seen.valid trace above rfl)
    rw [nextM,if_pos yes]
    simpa only [map_eq_bind_pure_comp,Function.comp_apply,bind_assoc,pure_bind,tipOut] using mapped
  · have hist : History s ix base (seen (.tip vs)) := ⟨row.count,t,cat,row.seen⟩
    exact (full (sp:=sp) (ctx:=context pos l xs) (tr:=.tip cap) (k:=k) (i:=i)
      h (by omega) hist (by rw [nextM,if_neg yes])).weaken (by decide) (fun _ _ z => z)

/-- The result and updated history after a successful join. -/
def joinOut (es : List Search.Replay.Entry) (h : Half) (a b : VT) (qs : List (VT × VT))
    (v : Node) : Option VT × St :=
  (if (es.map Prod.snd).contains v then none else some (.up v a b),
    .join (es ++ [((a.val,b.val),v)]) h.l h.r h.xs h.ys qs)

def waiting (es : List Search.Replay.Entry) (h : Half) : St :=
  .join es h.l h.r h.xs h.ys h.q

def resume (ctx : Ctx) (k i : ℕ) (es : List Search.Replay.Entry)
    (z : Bool × Half) : OracleComp HashSpec (Option VT × St) :=
  match z.1,z.2.q with
  | true, (a,b) :: qs => do
    let ans ← S2795.Scheme.hQuery (ctx.ask k i 0 a.val b.val)
    pure (joinOut es z.2 a b qs (merkleNodeOf ans))
  | _,_ => pure (none,waiting es z.2)

def solve (ctx : Ctx) (k i b : ℕ) (lt rt : Tr) (h : Half) :=
  fillM b (nextM ctx lt (k-1) (2*i)) (nextM ctx rt (k-1) (2*i+1))
    (lt.cap+rt.cap) h

theorem joinProgram {ctx : Ctx} {k i b n : ℕ} {es : List Search.Replay.Entry}
    {lt rt : Tr} {h : Half} (yes : es.length < n) :
    nextM ctx (.join b n lt rt) k i (waiting es h) =
      (solve ctx k i b lt rt h >>= resume ctx k i es) := by
  unfold waiting
  rw [nextM,if_pos yes]
  apply congrArg (fun g => solve ctx k i b lt rt h >>= g)
  funext z
  rcases z with ⟨ok,⟨l,r,xs,ys,q⟩⟩
  cases ok <;> cases q with
  | nil => rfl
  | cons p ps => cases p;rfl

def CanInsert (u : MachineState) (ix base l tr k i : ℕ) (es : List Search.Replay.Entry)
    (t : Tree) (a b : VT) :=
  ∃ x y, SignerMore.Available u ix base es.length l tr k i t ⟨x,y,a.val,b.val⟩

def Stalled (u : MachineState) (ix base : ℕ) (es : List Search.Replay.Entry) :=
  (u.getReg .x10).toNat % 2^32 = 0 ∧ History u ix base (es.map Prod.snd)

structure FillResponse (v : MachineState) (sp ix base l tr k i : ℕ)
    (es : List Search.Replay.Entry) (t : Tree) (u : MachineState) (z : Bool × Half) : Prop where
  pc : u.pc = v.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved Unwind.clobbers v u
  above : ∀ q : Word, sp+192 ≤ q.toNat → u.getMem q = v.getMem q
  result : match z.1,z.2.q with
    | true,(a,b)::_ => CanInsert u ix base l tr k i es t a b
    | _,_ => Stalled u ix base es

theorem stalled {s v u : MachineState} {sp ix base : ℕ} {es : List Search.Replay.Entry}
    {h : Half} (call : SignerMore.FillCall s v sp ix) (back : SignerMore.Back s u sp ix)
    (above : ∀ q : Word, sp+192 ≤ q.toNat → u.getMem q = v.getMem q)
    (stop : Stalled u ix base es) :
    Within signImage u (pure (none,waiting es h)) 1692 (Delivery s sp ix base es.length) := by
  obtain ⟨f,st,ret,m⟩ := back.empty stop.1
  have keep (q : Word) (hi : sp+224 ≤ q.toNat) : f.getMem q = s.getMem q := by
    change f.mem _ = _;rw [m];exact (above q (by omega)).trans (call.mem q (.inr hi))
  have post : Delivery s sp ix base es.length f (none,waiting es h) :=
    ⟨ret,keep, (by intro a eq;cases eq),stop.2.move m⟩
  exact Within.prefix_steps st (Within.ret _ post) (by decide) (by decide)

theorem insertPair {s v u : MachineState} {sp ix base l k i : ℕ}
    {pos : Pos} {xs : List Node} {es : List Search.Replay.Entry} {t : Tree}
    {h : Half} {a b : VT} {qs : List (VT × VT)}
    (call : SignerMore.FillCall s v sp ix) (back : SignerMore.Back s u sp ix)
    (above : ∀ q : Word, sp+192 ≤ q.toNat → u.getMem q = v.getMem q)
    (cat : Catalogue t (es.map Prod.snd))
    (can : CanInsert u ix base l (HT.tree pos l) k i es t a b) :
    Within signImage u
      (do
        let ans ← S2795.Scheme.hQuery ((context pos l xs).ask k i 0 a.val b.val)
        pure (joinOut es h a b qs (merkleNodeOf ans)))
      1692 (Delivery s sp ix base es.length) := by
  obtain ⟨x,y,input⟩ := can
  have run := back.insertReturn input
  have mapped := run.map (joinOut es h a b qs)
    (Q:=Delivery s sp ix base es.length) (by
      intro f z result
      obtain ⟨w,m,out⟩ := result
      have keep (q : Word) (hi : sp+224 ≤ q.toNat) : f.getMem q = s.getMem q := by
        rw [out.above q (by omega)]
        change w.mem _ = _;rw [m]
        exact (above q (by omega)).trans (call.mem q (.inr hi))
      have valid : Valid (es.map Prod.snd).length t := by
        rw [List.length_map];exact input.row.seen.valid
      have out' : SignerMore.Outcome s w sp ix base (es.map Prod.snd).length x y t f z := by
        rw [List.length_map];exact out
      have post := delivered (a:=.up z a b)
        (st:=.join (es ++ [((a.val,b.val),z)]) h.l h.r h.xs h.ys qs)
        cat valid out' keep (by simp [seen,VT.val])
      rw [List.length_map] at post
      exact post)
  change Within signImage u
    (joinOut es h a b qs <$> (merkleNodeOf <$> S2795.Scheme.hQuery
      ((context pos l xs).ask k i 0 a.val b.val))) 1692 _ at mapped
  simpa only [map_eq_bind_pure_comp,Function.comp_apply,bind_assoc,pure_bind] using mapped

theorem FillResponse.finish {s v u : MachineState} {sp ix base l k i : ℕ}
    {pos : Pos} {xs : List Node} {es : List Search.Replay.Entry} {t : Tree}
    {z : Bool × Half} (h : FillResponse v sp ix base l (HT.tree pos l) k i es t u z)
    (call : SignerMore.FillCall s v sp ix)
    (cat : Catalogue t (es.map Prod.snd)) :
    Within signImage u (resume (context pos l xs) k i es z)
      1692 (Delivery s sp ix base es.length) := by
  have back := call.back h.pc h.regs h.above
  have res := h.result
  unfold resume
  generalize z.1 = ok at res ⊢
  generalize z.2.q = q at res ⊢
  cases ok
  · exact stalled call back h.above res
  cases q with
  | nil => exact stalled call back h.above res
  | cons ab qs =>
    obtain ⟨a,b⟩ := ab
    exact insertPair (pos:=pos) (xs:=xs) (h:=z.2) (qs:=qs) call back h.above cat res

/-- Complete more at an internal node, accounting for the fuel parameter of
fillM and for the parent's possible duplicate. -/
theorem join {s : MachineState} {sp ix base n b l k i d : ℕ}
    {pos : Pos} {xs : List Node} {es : List Search.Replay.Entry} {t : Tree}
    {lt rt : Tr} {h : Half} (req : SignerMore.Request s ix es.length n)
    (space : SignerMore.Space sp) (rsp : s.getReg .x2 = cell (addr sp) 28)
    (row : SignerMore.Row s ix base es.length t)
    (cat : Catalogue t (es.map Prod.snd)) (internal : s.getMem (field ix 4) = 0)
    (fill : es.length < n → ∀ v, SignerMore.FillCall s v sp ix →
      Within signImage v (solve (context pos l xs) k i b lt rt h) d
        (FillResponse v sp ix base l (HT.tree pos l) k i es t)) :
    Within signImage s
      (nextM (context pos l xs) (.join b n lt rt) k i (waiting es h))
      (d+1711) (Delivery s sp ix base es.length) := by
  by_cases yes : es.length < n
  · obtain ⟨v,st,call⟩ := req.toFill yes space rsp internal
    rw [joinProgram yes,show d+1711 = 19+(d+1692) by omega]
    refine Within.prefix_steps st ((fill yes v call).bind ?_) le_rfl le_rfl
    intro u z post
    exact post.finish call cat
  · have hist : History s ix base (seen (waiting es h)) := by
      rw [waiting,seen]
      exact ⟨by rw [List.length_map];exact row.count,t,cat,by rw [List.length_map];exact row.seen⟩
    exact (full (sp:=sp) (ctx:=context pos l xs) (tr:=.join b n lt rt) (k:=k) (i:=i)
      req (by omega) hist (by rw [waiting,nextM,if_neg yes])).weaken
        (by omega) (fun _ _ z => z)

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Memory outside fill's five writable regions -/

def Unaffected (ix : ℕ) (q : Word) :=
  (q.toNat < 1891688 ∨ 2531696 ≤ q.toNat) ∧
  (q.toNat < 2646400 ∨ 3286400 ≤ q.toNat) ∧
  (q.toNat < 7128464 ∨ 9225616 ≤ q.toNat) ∧
  (q.toNat < 10889624 ∨ 11529624 ≤ q.toNat) ∧
  q ≠ field ix 6 ∧ q ≠ field ix 8 ∧ q ≠ field ix 9

def Keeps (ix : ℕ) (s u : MachineState) :=
  ∀ q : Word, Unaffected ix q → u.getMem q = s.getMem q

theorem Keeps.refl (ix : ℕ) (s : MachineState) : Keeps ix s s := fun _ _ => rfl
theorem Keeps.trans {s u v : MachineState} {ix : ℕ}
    (h : Keeps ix s u) (g : Keeps ix u v) : Keeps ix s v :=
  fun q e => (g q e).trans (h q e)
theorem Keeps.move {s u v : MachineState} {ix : ℕ}
    (h : Keeps ix s u) (m : v.mem = u.mem) : Keeps ix s v := by
  intro q e;change v.mem _ = _;rw [m];exact h q e

theorem Unaffected.outside {q : Word} {ix : ℕ} (hi : ix < 1024)
    (a : q.toNat < 1891688 ∨ 3286400 ≤ q.toNat ∧ q.toNat < 7128464 ∨
      9225616 ≤ q.toNat ∧ q.toNat < 10889624 ∨ 11529624 ≤ q.toNat) :
    Unaffected ix q := by
  have ne (j : ℕ) (hj : j < 14) : q ≠ field ix j := by
    have v := tree_valid hi hj
    rw [ne_eq,BitVec.toNat_eq,field,v.1.nat];omega
  exact ⟨by omega,by omega,by omega,by omega,ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩

theorem Keeps.above {s u : MachineState} {ix : ℕ} (h : Keeps ix s u) (hi : ix < 1024)
    (q : Word) (lo : 11529624 ≤ q.toNat) : u.getMem q = s.getMem q :=
  h q (.outside hi (by omega))

theorem Keeps.row {s u : MachineState} {ix j f : ℕ}
    (h : Keeps ix s u) (hi : ix < 1024) (hj : j < 1024) (hf : f < 14)
    (away : j ≠ ix ∨ f ≠ 6 ∧ f ≠ 8 ∧ f ≠ 9) :
    u.getMem (field j f) = s.getMem (field j f) := by
  have ok := tree_valid hj hf
  have ne (k : ℕ) (hk : k = 6 ∨ k = 8 ∨ k = 9) : field j f ≠ field ix k := by
    have v := tree_valid hi (f:=k) (by omega)
    rw [ne_eq,BitVec.toNat_eq,field,field,v.1.nat,ok.1.nat]
    unfold treeAt;omega
  have eq : (field j f).toNat = treeAt j f := ok.1.nat
  exact h _ ⟨by omega,by omega,by omega,by omega,ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩

theorem Keeps.rep {s u : MachineState} {ix n : ℕ} {d : Table} {t : Tree}
    (h : Keeps ix s u) (hi : ix < 1024) (old : Rep s d n t) : Rep u d n t := by
  have halves (p : ℕ) (hp : Aligned p 2) (a : Aux p) : half u p = half s p := by
    have floor := hp.floor
    unfold Aux at a
    unfold half MachineState.getHalfword
    rw [h _ (.outside hi (by omega))]
  have words (p : ℕ) (hp : Aligned p 8) (a : Payload p) : word u p = word s p := by
    have hn := hp.nat
    unfold Payload at a
    unfold word
    rw [h _ (.outside hi (by omega))]
  have hd := old.layout
  refine old.frame (halves _ hd.root.1 hd.root.2.1) ?_
  intro i ok
  have k : Memory.key u d i = Memory.key s d i := by
    have x := words _ (hd.key ok).1 (hd.key ok).2
    cases d with
    | pairs => exact x
    | seen t b => simp only [Memory.key,x,words _ (hd.hiKey ok).1 (hd.hiKey ok).2]
  have each (f : Field) := halves _ (hd.link_valid ok f).1 (hd.link_valid ok f).2.1
  simp only [Memory.read,k,each]

theorem Keeps.cursor (s : MachineState) (ix z : ℕ) : Keeps ix s (setCursorTo s ix z) :=
  fun _ h => MachineState.getMem_setMem_ne h.2.2.2.2.2.1

theorem Keeps.popped (s : MachineState) (ix z : ℕ) : Keeps ix s (SignerFill.popped s ix z) :=
  Keeps.cursor s ix _

theorem Keeps.post (s : MachineState) (ix : ℕ) (count : Word) (g : ℕ) :
    Keeps ix s (SignerFill.post s ix count g) := by
  intro q h
  rw [post_mem,if_neg h.2.2.2.2.1,if_neg h.2.2.2.2.2.2]

theorem Keeps.enqueue {s : MachineState} {ix g b : ℕ}
    (hb : b < 160000) (hg : g < 160000) (ht : entry s b ≠ 0 → lastId s b < 160000) :
    Keeps ix s (SignerFill.enqueue s b g) := by
  intro q h
  obtain ⟨keys,next,_,tails,_⟩ := h
  have ne (j : ℕ) (hj : j < 160000) : q ≠ alignToDword (linkAt j) := by
    have ok := linkBounds hj
    rw [ne_eq,BitVec.toNat_eq,linkAt,ok.1.floor];omega
  have neTail : q ≠ alignToDword (tail b) := by
    have ok := tailBounds hb
    rw [ne_eq,BitVec.toNat_eq,tail,ok.1.floor];omega
  have neDest : q ≠ alignToDword (dest s b) := by
    unfold dest
    split
    · have ok := keyBounds hb
      rw [ne_eq,BitVec.toNat_eq,key,ok.1.floor];omega
    · next e => exact ne _ (ht e)
  simp only [SignerFill.enqueue,clearLink,setTail,SignerFill.link,MachineState.setWord32,
    MachineState.getMem_setMem_ne (ne g hg),MachineState.getMem_setMem_ne neTail,
    MachineState.getMem_setMem_ne neDest]

theorem Keeps.topStep {s : MachineState} {ix g : ℕ} {count value : Word}
    (ok : TopValid s ix count g value) :
    Keeps ix s (SignerFill.topStep s ix count g value).mem := by
  unfold SignerFill.topStep
  dsimp only
  split
  · dsimp only [saveFirst]
    split
    · intro q h
      have bounds := bucketBounds (side_lt count)
        (show (topTag s ix value).toNat < 2^19 from tagBound ok.mask)
      have a := h.2.2.1
      have ne : q ≠ alignToDword (addr (bucket (side count) (topTag s ix value).toNat)) := by
        rw [ne_eq,BitVec.toNat_eq,bounds.1.floor];omega
      exact MachineState.getMem_setMem_ne ne
    · exact Keeps.refl _ _
  · exact Keeps.refl _ _

theorem Keeps.queueStep {s : MachineState} {ix g b op : ℕ} {count value : Word}
    (hg : g < 160000) (ok : Slots s ix b op count value) :
    Keeps ix s (SignerFill.queueStep s ix b op g).mem := by
  have m := (Keeps.enqueue (ix:=ix) ok.hb hg ok.tail).trans
    (Keeps.cursor _ _ (entry s op).toNat)
  unfold SignerFill.queueStep;dsimp only
  split
  · exact m
  · exact m.trans (Keeps.popped _ _ _)

theorem Keeps.nextStep {s : MachineState} {ix g : ℕ} {count value : Word} (hg : g < 160000)
    (ok : guardFor s ix count g value) :
    Keeps ix s (SignerFill.nextStep s ix count g value).mem := by
  unfold SignerFill.nextStep
  unfold guardFor at ok
  split
  · next e => rw [if_pos e] at ok;exact Keeps.topStep ok
  · next e => rw [if_neg e] at ok;exact Keeps.queueStep hg ok

theorem Continued.keep {s u f : MachineState} {ix sp g : ℕ} {count : Word}
    (h : Continued s u f sp ix count g) (valid : SafeChild u ix count g) : Keeps ix u f := by
  unfold Continued at h
  split at h
  · exact (Keeps.refl _ _).move h.2
  · next ne =>
    obtain ⟨v,m,res⟩ := h
    obtain ⟨hg,_,ok⟩ := valid ne
    have p : Keeps ix u v := (Keeps.post u ix count g).move m
    exact (p.trans (Keeps.nextStep hg (guardMove ok m))).move res.2

theorem Keeps.value {s u : MachineState} {ix g : ℕ} {x : Node}
    (h : Keeps ix s u) (hi : ix < 1024) (hg : g < 160000)
    (value : SignerInsert.Value s g x) : SignerInsert.Value u g x := by
  apply value.move hg
  intro p hp low high
  exact h _ (.outside hi (by rw [hp.nat];omega))

theorem Keeps.history {s u : MachineState} {ix j base : ℕ} {vs : List Node}
    (h : Keeps ix s u) (hi : ix < 1024) (hj : j < 1024)
    (hist : Model.History s j base vs) : Model.History u j base vs := by
  obtain ⟨t,c,rep⟩ := hist.dictionary
  exact ⟨(h.row hi hj (by decide) (.inr (by decide))).trans hist.count,t,c,h.rep hi rep⟩

theorem Keeps.meta {s u : MachineState} {ix j base n : ℕ} {t : Tree}
    (h : Keeps ix s u) (hi : ix < 1024)
    (old : SignerMore.Row s j base n t) : SignerMore.Row u j base n t := by
  have hj := old.layout.2.2.1
  exact ⟨old.layout,h.rep hi old.seen,
    (h.row hi hj (by decide) (.inr (by decide))).trans old.baseMem,
    (h.row hi hj (by decide) (.inr (by decide))).trans old.count⟩

theorem Keeps.coord {s u : MachineState} {ix j l tr k i : ℕ}
    (h : Keeps ix s u) (hi : ix < 1024) (hj : j < 1024)
    (old : SignerInsert.Coordinates s j l tr k i) : SignerInsert.Coordinates u j l tr k i := by
  have low (q : Word) (lt : q.toNat < 1891688) := h q (.outside hi (.inl lt))
  have := old.layer
  exact ⟨old.layer,old.tree,old.positive,old.size,old.width,
    ⟨(low _ (by decide)).trans old.globals.1,
     (low _ (by rw [addr,BitVec.toNat_ofNat];omega)).trans old.globals.2⟩,
    (h.row hi hj (by decide) (.inr (by decide))).trans old.height,
    (h.row hi hj (by decide) (.inr (by decide))).trans old.index⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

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

/-- Heap address and allocation cursors for a signer search at any layer. -/
structure Args where
  t : ℕ
  k : ℕ
  i : ℕ
  d : ℕ
  slots : ℕ
  tid : ℕ
  bid : ℕ
  lev : ℕ

def root (l : ℕ) : Args := ⟨1,ht l,0,0,0,2,0,l⟩
def before (tr : Tr) (a : Args) := a.tid + (values tr - 2*tr.cap)
def base (tr : Tr) (a : Args) := if a.t = 1 then 0 else before tr a
def nextId (tr : Tr) (a : Args) := if a.t = 1 then before tr a else a.tid + values tr
def nextBucket (tr : Tr) (a : Args) := a.bid + a.slots + buckets tr
def left (a : Args) (b : ℕ) : Args :=
  ⟨2*a.t,a.k-1,2*a.i,a.d+1,fan b,a.tid,a.bid+a.slots,a.lev⟩
def right (a : Args) (b : ℕ) (l : Tr) : Args :=
  ⟨2*a.t+1,a.k-1,2*a.i+1,a.d+1,fan b,a.tid+values l,a.bid+a.slots+fan b+buckets l,a.lev⟩

def tip (a : Args) : Bool := decide (a.k = 1 ∨ a.k = 2 ∧ deep a.lev / 2 ≤ 2*a.i)
def bits (a : Args) : ℕ :=
  if a.k = 2 ∨ a.k = 3 ∧ deep a.lev / 2 ≤ 4*a.i then 0 else (mb.getD a.lev []).getD a.d 0
def cap (a : Args) : ℕ :=
  if a.d = 0 then if a.lev < 3 then mT a.lev else 1 else (ls.getD a.lev []).getD (a.d-1) 1

def Args.ok (a : Args) : Bool :=
  decide (1 ≤ a.t ∧ a.t < 1024 ∧ 1 ≤ a.k ∧ a.k+a.d = ht a.lev ∧ a.i < 512 ∧
    a.slots ≤ 1024 ∧ 2 ≤ a.tid ∧ a.tid ≤ 160000 ∧ a.bid+a.slots ≤ 160000 ∧ a.lev < 4)

def layout : Tr → Args → Bool
  | .tip n, a => a.ok && tip a && n == R_nonce a.lev && a.t != 1
  | .join b n l r, a => a.ok && !tip a && b == bits a && n == cap a &&
      layout l (left a b) && layout r (right a b l)

theorem ok_iff {a : Args} : a.ok = true ↔
    1 ≤ a.t ∧ a.t < 1024 ∧ 1 ≤ a.k ∧ a.k+a.d = ht a.lev ∧ a.i < 512 ∧
    a.slots ≤ 1024 ∧ 2 ≤ a.tid ∧ a.tid ≤ 160000 ∧ a.bid+a.slots ≤ 160000 ∧ a.lev < 4 :=
  decide_eq_true_iff

theorem layout_tip {a : Args} {n : ℕ} :
    layout (.tip n) a = true ↔ a.ok = true ∧ tip a = true ∧ n = R_nonce a.lev ∧ a.t ≠ 1 := by
  simp [layout,and_assoc]

theorem layout_join {a : Args} {b n : ℕ} {l r : Tr} :
    layout (.join b n l r) a = true ↔ a.ok = true ∧ tip a = false ∧
      b = bits a ∧ n = cap a ∧ layout l (left a b) = true ∧ layout r (right a b l) = true := by
  simp [layout,and_assoc]

theorem Args.layer {a : Args} (h : a.ok = true) : a.lev < 4 :=
  (ok_iff.mp h).2.2.2.2.2.2.2.2.2

theorem Args.depth {a : Args} (h : a.ok = true) : a.d ≤ 9 := by
  have z := (ok_iff.mp h).2.2.2.1
  have m := (ok_iff.mp h).2.2.1
  have l := Args.layer h
  have limit : ht a.lev ≤ 10 := by interval_cases a.lev <;> decide
  omega

theorem Args.tree {a : Args} (h : a.ok = true) : a.t < 1024 := (ok_iff.mp h).2.1

theorem all_layouts (l : ℕ) (hl : l < 4) :
    layout (treeShape l) (root l) = true ∧ KeyRoot.Search.Init.rows (treeShape l) ≤ 1023 ∧
    nextId (treeShape l) (root l) ≤ 160000 ∧ nextBucket (treeShape l) (root l) ≤ 160000 := by
  interval_cases l <;> decide +kernel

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
def rowAddr (t j : ℕ) := cell 2531704 (14*t+j)
theorem row_room : room 2531704 (14*1024) := by unfold room;decide

theorem row_nat {t j : ℕ} (ht : t < 1024) (hj : j < 14) :
    (rowAddr t j).toNat = 2531704 + 112*t + 8*j := by
  rw [rowAddr,cell_nat row_room (by omega),show (2531704:Word).toNat = 2531704 by rfl]
  omega

theorem row_valid {t j : ℕ} (ht : t < 1024) (hj : j < 14) :
    accessValid (rowAddr t j) 8 = true :=
  cell_valid row_room (by omega)

theorem row_offset (t j : ℕ) :
    rowAddr t 0 + word (8*j) = rowAddr t j := by
  rw [rowAddr,rowAddr,cell,cell,word,add_assoc,bv_ofNat_add,Nat.add_zero,Nat.mul_add]

theorem row_distinct {t j v k : ℕ} (ht : t < 1024) (hv : v < 1024)
    (hj : j < 14) (hk : k < 14) (hne : t ≠ v ∨ j ≠ k) :
    rowAddr t j ≠ rowAddr v k := by
  intro he
  have e := congrArg BitVec.toNat he
  rw [row_nat ht hj,row_nat hv hk] at e
  omega

def header (tr : Tr) (a : Args) : ℕ → ℕ
  | 0 => tr.cap
  | 1 => mask tr
  | 2 => a.k
  | 3 => a.i
  | 4 => if tip a then 1 else 0
  | 5 => base tr a
  | 12 => a.bid
  | 13 => a.slots
  | _ => 0

def seenAt (t : ℕ) := 3286416+2*t

theorem seen_aligned {t : ℕ} (ht : t < 1024) : Memory.Aligned (seenAt t) 2 := by
  constructor <;> unfold seenAt <;> omega

theorem row_at (t j : ℕ) : rowAddr t j = addr (treeAt t j) := by
  rw [rowAddr,cell,show (2531704:Word) = addr 2531704 from rfl,addr,addr,bv_ofNat_add]
  congr 1
  unfold treeAt
  omega

def Row (s : MachineState) (tr : Tr) (a : Args) :=
  (∀ j, j < 14 → s.getMem (rowAddr a.t j) = word (header tr a j)) ∧ half s (seenAt a.t) = 0

def Forest (s : MachineState) : Tr → Args → Prop
  | .tip n, a => Row s (.tip n) a
  | .join b n l r, a => Row s (.join b n l r) a ∧ Forest s l (left a b) ∧
    Forest s r (right a b l)

def RowsSame (s u : MachineState) (t : ℕ) :=
  (∀ j, j < 14 → u.getMem (rowAddr t j) = s.getMem (rowAddr t j)) ∧ half u (seenAt t) = half s (seenAt t)

def RowsExcept (s u : MachineState) (t : ℕ) :=
  ∀ v, v < 1024 → ¬ Below t v → RowsSame s u v

theorem Forest.move {s u : MachineState} {tr : Tr} {a : Args}
    (h : Forest s tr a) (ok : layout tr a = true)
    (hu : ∀ v, v < 1024 → Below a.t v → RowsSame s u v) : Forest u tr a := by
  induction tr generalizing a with
  | tip n =>
    have ha := (ok_iff.mp (layout_tip.mp ok).1).2.1
    rw [Forest] at h ⊢
    exact ⟨fun j hj => ((hu _ ha (Below.self _)).1 _ hj).trans (h.1 j hj),
      (hu _ ha (Below.self _)).2.trans h.2⟩
  | join b n l r il ir =>
    obtain ⟨ha,_,_,_,hl,hr⟩ := layout_join.mp ok
    rw [Forest] at h ⊢
    have hroot := hu _ (ok_iff.mp ha).2.1 (Below.self _)
    exact ⟨⟨fun j hj => (hroot.1 _ hj).trans (h.1.1 j hj),hroot.2.trans h.1.2⟩,
      il h.2.1 hl (fun v hv hb => hu v hv (hb.parent (Or.inl rfl))),
      ir h.2.2 hr (fun v hv hb => hu v hv (hb.parent (Or.inr rfl)))⟩

theorem Forest.sibling {s u : MachineState} {tr : Tr} {a : Args} {b : ℕ}
    (ha : a.ok = true) (h : Forest s tr (left a b)) (ok : layout tr (left a b) = true)
    (hu : RowsExcept s u (2*a.t+1)) : Forest u tr (left a b) :=
  h.move ok fun v hv hb => hu v hv (Below.disjoint (ok_iff.mp ha).1 hb)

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

def stackAt (l d : ℕ) := 16768864 + (if l = 3 then 384 else 0) - 80*d
def spAt (l d : ℕ) := word (stackAt l d)

theorem stack_range (l : ℕ) {d : ℕ} (hd : d ≤ 10) :
    16768064 ≤ stackAt l d ∧ stackAt l d ≤ 16769248 := by
  unfold stackAt;split <;> omega

def Keeps (s u : MachineState) (l d : ℕ) :=
  ∀ p : Word, p.toNat < 1891672 ∨ (1891688 ≤ p.toNat ∧ p.toNat < 2531704) ∨
    (2646392 ≤ p.toNat ∧ p.toNat < 3286416) ∨ (3288464 ≤ p.toNat ∧ p.toNat < 16768064) ∨
    stackAt l d ≤ p.toNat → u.getMem p = s.getMem p

theorem Keeps.trans {s u v : MachineState} {l d : ℕ} (h : Keeps s u l d)
    (g : Keeps u v l d) : Keeps s v l d := fun p hp => (g p hp).trans (h _ hp)

theorem Keeps.outer {s u : MachineState} {l d : ℕ} (h : Keeps s u l (d+1)) :
    Keeps s u l d := by
  intro p hp
  apply h
  unfold stackAt at *
  omega

def TablesOK (s : MachineState) :=
  ∀ p : Word, 16773168 ≤ p.toNat → s.getMem p = Routing.Caller.signer.loaded.getMem p

theorem Keeps.tables {s u : MachineState} {l d : ℕ} (h : Keeps s u l d) (hs : TablesOK s) :
    TablesOK u := by
  intro q hq
  have htop : stackAt l d ≤ 16769248 := by unfold stackAt;split <;> omega
  exact (h q (by omega)).trans (hs q hq)

theorem Keeps.level {s u : MachineState} {l d : ℕ} (h : Keeps s u l d) :
    u.getMem 1891664 = s.getMem 1891664 := h _ (.inl (by decide))

structure Input (s : MachineState) (a : Args) : Prop where
  pc : s.pc = 0x3a30
  sp : s.getReg .x2 = spAt a.lev a.d
  link : s.getReg .x1 = 0x26a0 ∨ s.getReg .x1 = 0x3c8c ∨ s.getReg .x1 = 0x3ca8
  tree : s.getReg .x10 = word a.t
  height : s.getReg .x11 = word a.k
  index : s.getReg .x12 = word a.i
  depth : s.getReg .x13 = word a.d
  slots : s.getReg .x14 = word a.slots
  level : s.getMem 1891664 = word a.lev
  tid : s.getMem 1891672 = word a.tid
  bid : s.getMem 1891680 = word a.bid
  tables : TablesOK s

def Preserved (s u : MachineState) :=
  ∀ r : Reg, r ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23] →
    u.getReg r = s.getReg r

structure Output (s u : MachineState) (tr : Tr) (a : Args) : Prop where
  pc : u.pc = s.getReg .x1
  sp : u.getReg .x2 = spAt a.lev a.d
  regs : Preserved s u
  tid : u.getMem 1891672 = word (nextId tr a)
  bid : u.getMem 1891680 = word (nextBucket tr a)
  forest : Forest u tr a
  rest : RowsExcept s u a.t
  keep : Keeps s u a.lev a.d

def Run (tr : Tr) (a : Args) :=
  ∀ s, Input s a → ∃ u k, Steps signImage s k k u ∧ k ≤ 170 * KeyRoot.Search.Init.rows tr ∧ Output s u tr a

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

/-- 11 instructions, 11 ordinary cycles. -/
def iPushCode : List (BitVec 32) := [
  0xfb010113#32, 0x04113423#32, 0x04813023#32, 0x02913c23#32, 0x03213823#32,
  0x03313423#32, 0x03413023#32, 0x01513c23#32, 0x01613823#32, 0x01713423#32,
  0x05010413#32]

shrincs_block iPushRun := symRun {noAlias := true} iPushCode 0x3a30#64 11

theorem iPush_at : CodeAt signImage 0x3a30#64 iPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def iPopCode : List (BitVec 32) := [
  0x04813083#32, 0x04013403#32, 0x03813483#32, 0x03013903#32, 0x02813983#32,
  0x02013a03#32, 0x01813a83#32, 0x01013b03#32, 0x00813b83#32, 0x05010113#32,
  0x00008067#32]

shrincs_block iPopRun := symRun {noAlias := true} iPopCode 0x3b60#64 11

theorem iPop_at : CodeAt signImage 0x3b60#64 iPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

section
variable {lev : ℕ}
def pushed (s : MachineState) := iPushRun.res.toState s
def restored (s : MachineState) := iPopRun.res.toState s
def saveAddr (lev d j : ℕ) := spAt lev d + word (8*j)
def saveReg : ℕ → Reg
  | 1 => .x23 | 2 => .x22 | 3 => .x21 | 4 => .x20 | 5 => .x19
  | 6 => .x18 | 7 => .x9 | 8 => .x8 | _ => .x1

theorem stack_nat {d j : ℕ} (hd : d ≤ 9) (hj : j ≤ 10) :
    (saveAddr lev (d+1) j).toNat = stackAt lev (d+1) + 8*j := by
  unfold saveAddr spAt word stackAt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  split <;> omega

theorem stack_valid {d j : ℕ} (hd : d ≤ 9) (hj : j ≤ 9) :
    accessValid (saveAddr lev (d+1) j) 8 = true := by
  apply accessValid_of_nat <;> rw [stack_nat (lev:=lev) hd (by omega)] <;>
    unfold stackAt <;> try unfold MEMORY_BYTES
  all_goals split <;> omega

theorem stack_delta {d : ℕ} (hd : d ≤ 9) (j : ℕ) (hj : j ≤ 9) :
    spAt lev d + word (2^64-80+8*j) = saveAddr lev (d+1) j := by
  rw [BitVec.toNat_eq,stack_nat (lev:=lev) hd (by omega),spAt,word,word,BitVec.toNat_add,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  unfold stackAt
  split <;> omega

theorem push_sp {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt lev d) (hd : d ≤ 9) :
    (pushed s).getReg .x2 = spAt lev (d+1) := by
  have he := stack_delta (lev:=lev) hd 0 (by decide)
  rw [saveAddr,show word (8*0) = 0 from rfl,add_zero] at he
  simp only [pushed,Result.toState,SymState.toState_getReg,iPushRun.res,RegFile.get,
    E.eval,BinOp.eval,hs]
  exact he

theorem push_steps {s : MachineState} {d : ℕ} (hp : s.pc = 0x3a30)
    (hs : s.getReg .x2 = spAt lev d) (hd : d ≤ 9) :
    Steps signImage s 11 11 (pushed s) := by
  refine symRun_sound iPushRun iPush_at s hp ?_
  simp only [Result.obligs,iPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
  simp only [spAt,stackAt];split <;> interval_cases d <;> decide

def saveMem (s : MachineState) (lev d : ℕ) (p : Word) :=
  if p = saveAddr lev (d+1) 1 then s.getReg .x23 else
  if p = saveAddr lev (d+1) 2 then s.getReg .x22 else
  if p = saveAddr lev (d+1) 3 then s.getReg .x21 else
  if p = saveAddr lev (d+1) 4 then s.getReg .x20 else
  if p = saveAddr lev (d+1) 5 then s.getReg .x19 else
  if p = saveAddr lev (d+1) 6 then s.getReg .x18 else
  if p = saveAddr lev (d+1) 7 then s.getReg .x9 else
  if p = saveAddr lev (d+1) 8 then s.getReg .x8 else
  if p = saveAddr lev (d+1) 9 then s.getReg .x1 else s.getMem p

theorem push_mem {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt lev d) (hd : d ≤ 9)
    (p : Word) : (pushed s).getMem p = saveMem s lev d p := by
  simp only [pushed,Result.toState,SymState.toState_getMem,iPushRun.res,memEval,
    Addr.eval,E.eval,hs,saveMem]
  rw [← stack_delta (lev:=lev) hd 1 (by decide),
    ← stack_delta (lev:=lev) hd 2 (by decide),
    ← stack_delta (lev:=lev) hd 3 (by decide),
    ← stack_delta (lev:=lev) hd 4 (by decide),
    ← stack_delta (lev:=lev) hd 5 (by decide),
    ← stack_delta (lev:=lev) hd 6 (by decide),
    ← stack_delta (lev:=lev) hd 7 (by decide),
    ← stack_delta (lev:=lev) hd 8 (by decide),
    ← stack_delta (lev:=lev) hd 9 (by decide)]
  rfl


theorem push_same {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt lev d) (hd : d ≤ 9)
    (p : Word) (hp : p.toNat < stackAt lev (d+1) ∨ stackAt lev d ≤ p.toNat) :
    (pushed s).getMem p = s.getMem p := by
  have h (j : ℕ) (hj : j ≤ 9) : p ≠ saveAddr lev (d+1) j := by
    intro e
    rw [e,stack_nat (lev:=lev) hd (by omega)] at hp
    unfold stackAt at hp
    omega
  rw [push_mem hs hd,saveMem]
  repeat' rw [if_neg (h _ (by decide))]

theorem push_keeps {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt lev d) (hd : d ≤ 9) :
    Keeps s (pushed s) lev d := by
  intro p hp
  apply push_same hs hd
  have low := (stack_range lev (d:=d+1) (by omega)).1
  omega

theorem push_rows {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt lev d) (hd : d ≤ 9)
    {t : ℕ} (ht : t < 1024) : RowsSame s (pushed s) t := by
  have bound := (stack_range lev (d:=d+1) (by omega)).1
  constructor
  · intro j hj
    apply push_same hs hd
    rw [row_nat ht hj]
    omega
  unfold half MachineState.getHalfword
  rw [push_same hs hd _ (.inl (by rw [(seen_aligned ht).floor];unfold seenAt;omega))]

theorem stack_ne {d : ℕ} (hd : d ≤ 9) {j k : ℕ} (hj : j ≤ 9) (hk : k ≤ 9) (hne : j ≠ k) :
    saveAddr lev (d+1) j ≠ saveAddr lev (d+1) k := by
  rw [ne_eq,BitVec.toNat_eq,stack_nat (lev:=lev) hd (by omega),stack_nat (lev:=lev) hd (by omega)]
  omega

theorem push_saved {s : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt lev d) (hd : d ≤ 9)
    (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ 9) :
    (pushed s).getMem (saveAddr lev (d+1) j) = s.getReg (saveReg j) := by
  rw [push_mem hs hd,saveMem]
  have he (k : ℕ) (hle : k ≤ 9) : saveAddr lev (d+1) j = saveAddr lev (d+1) k ↔ j = k := by
    exact ⟨fun h => Classical.byContradiction fun ne => stack_ne hd hk hle ne h,fun e => by rw [e]⟩
  simp only [he 1 (by decide),
    he 2 (by decide),
    he 3 (by decide),
    he 4 (by decide),
    he 5 (by decide),
    he 6 (by decide),
    he 7 (by decide),
    he 8 (by decide),
    he 9 (by decide)]
  interval_cases j <;> simp [saveReg]

def Intact (s u : MachineState) (lev d : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 9 → u.getMem (saveAddr lev (d+1) j) = s.getReg (saveReg j)

theorem intact_of_keeps {s u : MachineState} {d : ℕ} (hs : s.getReg .x2 = spAt lev d)
    (hd : d ≤ 9) (hu : Keeps (pushed s) u lev (d+1)) : Intact s u lev d := by
  intro j hj hk
  rw [hu _ (by rw [stack_nat (lev:=lev) hd (by omega)];omega)]
  exact push_saved hs hd j hj hk

theorem pop_steps {s u : MachineState} {d : ℕ} (hd : d ≤ 9)
    (hp : u.pc = 0x3b60) (hs : u.getReg .x2 = spAt lev (d+1)) (h : Intact s u lev d)
    (hl : s.getReg .x1 = 0x26a0 ∨ s.getReg .x1 = 0x3c8c ∨ s.getReg .x1 = 0x3ca8) :
    Steps signImage u 11 11 (restored u) ∧ (restored u).pc = s.getReg .x1 ∧
    (restored u).getReg .x2 = spAt lev d ∧ Preserved s (restored u) := by
  have ho : iPopRun.res.obligs u := by
    simp only [Result.obligs,iPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    simp only [spAt,stackAt];split <;> interval_cases d <;> decide
  refine ⟨symRun_sound iPopRun iPop_at u hp ho,?_,?_,?_⟩
  · have hr : u.getMem (spAt lev (d+1)+72#64) = s.getReg .x1 := h 9 (by decide) (by decide)
    simp only [restored,Result.toState,SymState.toState_pc,iPopRun.res,E.eval,BinOp.eval,hs,hr]
    rcases hl with e|e|e <;> rw [e] <;> decide
  · simp only [restored,Result.toState,SymState.toState_getReg,iPopRun.res,RegFile.get,
      E.eval,BinOp.eval,hs]
    simp only [spAt,stackAt];split <;> interval_cases d <;> decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [restored,Result.toState,SymState.toState_getReg,iPopRun.res,RegFile.get,
        E.eval,BinOp.eval,hs]
    · exact h 8 (by decide) (by decide)
    · exact h 7 (by decide) (by decide)
    · exact h 6 (by decide) (by decide)
    · exact h 5 (by decide) (by decide)
    · exact h 4 (by decide) (by decide)
    · exact h 3 (by decide) (by decide)
    · exact h 2 (by decide) (by decide)
    · exact h 1 (by decide) (by decide)



end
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
structure Common (s : MachineState) (a : Args) : Prop where
  sp : s.getReg .x2 = spAt a.lev (a.d+1)
  level : s.getMem 1891664 = word a.lev
  tables : TablesOK s

structure CoreStart (s : MachineState) (a : Args) : Prop extends Common s a where
  pc : s.pc = 0x3a5c
  tree : s.getReg .x10 = word a.t
  height : s.getReg .x11 = word a.k
  index : s.getReg .x12 = word a.i
  depth : s.getReg .x13 = word a.d
  slots : s.getReg .x14 = word a.slots
  tid : s.getMem 1891672 = word a.tid
  bid : s.getMem 1891680 = word a.bid

structure CoreEnd (s u : MachineState) (tr : Tr) (a : Args) : Prop where
  pc : u.pc = 0x3b60
  sp : u.getReg .x2 = spAt a.lev (a.d+1)
  tid : u.getMem 1891672 = word (nextId tr a)
  bid : u.getMem 1891680 = word (nextBucket tr a)
  forest : Forest u tr a
  rest : RowsExcept s u a.t
  keep : Keeps s u a.lev (a.d+1)

def Core (tr : Tr) (a : Args) :=
  ∀ s, CoreStart s a → ∃ u k, Steps signImage s k k u ∧
    22 + k ≤ 170 * KeyRoot.Search.Init.rows tr ∧ CoreEnd s u tr a

theorem core_start {s : MachineState} {a : Args} (h : Input s a) (hd : a.d ≤ 9) :
    CoreStart (pushed s) a := by
  have hk := push_keeps h.sp hd
  refine ⟨⟨push_sp h.sp hd,hk.level.trans h.level,hk.tables h.tables⟩,rfl,
    h.tree,h.height,h.index,h.depth,h.slots,?_,?_⟩
  · rw [push_same h.sp hd _ (Or.inl (by
      rw [show (1891672:Word).toNat = 1891672 by rfl];have := (stack_range a.lev (d:=a.d+1) (by omega)).1;omega)),h.tid]
  · rw [push_same h.sp hd _ (Or.inl (by
      rw [show (1891680:Word).toNat = 1891680 by rfl];have := (stack_range a.lev (d:=a.d+1) (by omega)).1;omega)),h.bid]

theorem Forest.same {s u : MachineState} {tr : Tr} {a : Args} (h : Forest s tr a)
    (he : ∀ p, u.getMem p = s.getMem p) : Forest u tr a := by
  have me : u.mem = s.mem := funext he
  have copy (tr : Tr) (a : Args) (data : Row s tr a) : Row u tr a := by
    unfold Row at *
    simp only [half,MachineState.getHalfword,MachineState.getMem,me]
    exact data
  induction tr generalizing a with
  | tip => exact copy _ _ h
  | join b n l r il ir => exact ⟨copy _ _ h.1,il h.2.1,ir h.2.2⟩

theorem run_of_core {tr : Tr} {a : Args} (ok : a.ok = true) (hc : Core tr a) : Run tr a := by
  intro s h
  have hd : a.d ≤ 9 := Args.depth ok
  have h1 := push_steps h.pc h.sp hd
  obtain ⟨u,k,h2,hk,hu⟩ := hc _ (core_start h hd)
  obtain ⟨h3,hp,hsp,hr⟩ := pop_steps hd hu.pc hu.sp (intact_of_keeps h.sp hd hu.keep) h.link
  have he : ∀ p, (restored u).getMem p = u.getMem p := fun _ => rfl
  refine ⟨_,_,h1.trans (h2.trans h3),by omega,hp,hsp,hr,hu.tid,hu.bid,
    hu.forest.same he,?_,?_⟩
  · intro t ht hne
    have last := hu.rest t ht hne
    have first := push_rows h.sp hd ht
    exact ⟨fun j hj => (last.1 j hj).trans (first.1 j hj),last.2.trans first.2⟩
  · intro p hp
    exact ((push_keeps h.sp hd).trans hu.keep.outer) p hp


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

theorem TablesOK.deep {s : MachineState} (h : TablesOK s) {l : ℕ} (hl : l < 4) :
    s.getMem (16773336#64 + (word l <<< 3)) >>> 1 = word (deep l / 2) := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem TablesOK.height {s : MachineState} (h : TablesOK s) {l : ℕ} (hl : l < 4) :
    s.getMem (16773528#64 + (word l <<< 3)) = word (ht l) := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem TablesOK.nonce {s : MachineState} (h : TablesOK s) {l : ℕ} (hl : l < 4) :
    s.getMem (16773432#64 + (word l <<< 3)) = word (R_nonce l) := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem TablesOK.offer {s : MachineState} (h : TablesOK s) {l : ℕ} (hl : l < 3) :
    s.getMem (16773280#64 + (word l <<< 3)) + 100#64 = word (mT l) := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem depth_limit (l : ℕ) : deep l / 2 ≤ 480 := by
  unfold deep
  split <;> decide

theorem height_limit (l : ℕ) : ht l ≤ 10 := by
  unfold ht
  split <;> decide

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

/-- 10 instructions, 10 ordinary cycles. -/
def iAddrCode : List (BitVec 32) := [
  0x00050493#32, 0x00451513#32, 0x00749793#32, 0x40a787b3#32, 0x0026abb7#32,
  0x178b8b93#32, 0x00100813#32, 0x00fb8bb3#32, 0x00058513#32, 0x05058063#32]

shrincs_block iAddrRun := symRun {noAlias := true} iAddrCode 0x3a5c#64 10

theorem iAddr_at : CodeAt signImage 0x3a5c#64 iAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def iSmallCode : List (BitVec 32) := [
  0x00200513#32, 0x02a59a63#32]

shrincs_block iSmallRun := symRun {noAlias := true} iSmallCode 0x3a84#64 2

theorem iSmall_at : CodeAt signImage 0x3a84#64 iSmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def iShallowCode : List (BitVec 32) := [
  0x001ce537#32, 0xd5053503#32, 0x00351513#32, 0x00fff7b7#32, 0x0d878793#32,
  0x00a78533#32, 0x00053503#32, 0x00155513#32, 0x00161793#32, 0x00a7b533#32,
  0x00154513#32, 0x0080006f#32]

shrincs_block iShallowRun := symRun {noAlias := true} iShallowCode 0x3a8c#64 12

theorem iShallow_at : CodeAt signImage 0x3a8c#64 iShallowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- One instruction, one ordinary cycle. -/
def iLargeCode : List (BitVec 32) := [
  0x00000513#32]

shrincs_block iLargeRun := symRun {noAlias := true} iLargeCode 0x3abc#64 1

theorem iLarge_at : CodeAt signImage 0x3abc#64 iLargeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem address_math {t : ℕ} (h : t < 1024) :
    (2531704:Word) + ((word t <<< 7) - (word t <<< 4)) = rowAddr t 0 := by
  rw [BitVec.toNat_eq,row_nat h (by decide)]
  simp only [word,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,show (2531704:Word).toNat = 2531704 by rfl]
  omega

theorem height_is {a : Args} (h : a.ok = true) (n : ℕ) (hn : n ≤ 9) :
    word a.k = word n ↔ a.k = n := by
  have := ok_iff.mp h
  have limit := height_limit a.lev
  rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

structure PreHeader (s : MachineState) (a : Args) : Prop extends Common s a where
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  slots : s.getReg .x14 = word a.slots
  tid : s.getMem 1891672 = word a.tid
  bid : s.getMem 1891680 = word a.bid

def tipWord (a : Args) : Word := if tip a then 1 else 0
structure Tested (s : MachineState) (a : Args) : Prop extends PreHeader s a where
  pc : s.pc = 0x3ac0
  flag : s.getReg .x10 = tipWord a

theorem small_math {a : Args} (ok : a.ok = true) (h : a.k = 2) :
    ((if BitVec.ult (word a.i <<< 1) (word (deep a.lev / 2)) then 1 else 0) ^^^ 1#64) = tipWord a := by
  have ha := ok_iff.mp ok
  have top := depth_limit a.lev
  have he : BitVec.ult (word a.i <<< 1) (word (deep a.lev / 2)) = true ↔ 2*a.i < deep a.lev / 2 := by
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,
      BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
    omega
  by_cases hi : 2*a.i < deep a.lev / 2
  · rw [if_pos (he.mpr hi),tipWord,if_neg (by simp [tip,h,hi])]
    rfl
  · rw [if_neg (mt he.mp hi),tipWord,if_pos (by simp [tip,h,not_lt.mp hi])]
    rfl

def onShallow (s : MachineState) := iShallowRun.res.toState s

theorem shallow {s : MachineState} {a : Args} (ok : a.ok = true) (h : PreHeader s a)
    (hp : s.pc = 0x3a8c) (hk : a.k = 2) :
    Steps signImage s 12 12 (onShallow s) ∧ Tested (onShallow s) a := by
  have lev : s.getMem 1891664#64 = word a.lev := h.level
  have ho : iShallowRun.res.obligs s := by
    simp only [Result.obligs,iShallowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      lev]
    have hl := Args.layer ok
    interval_cases a.lev <;> decide
  refine ⟨symRun_sound iShallowRun iShallow_at _ hp ho,
    ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.slots,h.tid,h.bid⟩,rfl,?_⟩
  simp only [onShallow,Result.toState,SymState.toState_getReg,iShallowRun.res,RegFile.get,
    E.eval,lev,h.i]
  change ((if BitVec.ult (word a.i <<< 1)
    (s.getMem ((word a.lev <<< 3) + 16773336#64) >>> 1)
    then 1 else 0) ^^^ 1#64) = _
  rw [add_comm (word a.lev <<< 3),h.tables.deep (Args.layer ok)]
  exact small_math ok hk

def onSmall (s : MachineState) := iSmallRun.res.toState s

theorem nonunit {s : MachineState} {a : Args} (ok : a.ok = true) (h : PreHeader s a)
    (hp : s.pc = 0x3a84) (hk : a.k ≠ 1) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 15 ∧ Tested u a ∧
      ∀ p, u.getMem p = s.getMem p := by
  have st := symRun_sound iSmallRun iSmall_at s hp (by trivial)
  have he : s.getReg .x11 = 2#64 ↔ a.k = 2 := by
    rw [h.k];exact height_is ok 2 (by decide)
  have hc : PreHeader (onSmall s) a :=
    ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.slots,h.tid,h.bid⟩
  by_cases hh : a.k = 2
  · have pc : (onSmall s).pc = 0x3a8c := by
      simp only [onSmall,Result.toState,SymState.toState_pc,iSmallRun.res,E.eval,CmpOp.eval,
        bne_iff_ne,ne_eq,he,hh,not_true_eq_false,if_false]
      rfl
    obtain ⟨ss,hs⟩ := shallow ok hc pc hh
    exact ⟨_,_,st.trans ss,by decide,hs,fun _ => rfl⟩
  · have pc : (onSmall s).pc = 0x3abc := by
      simp only [onSmall,Result.toState,SymState.toState_pc,iSmallRun.res,E.eval,CmpOp.eval,
        bne_iff_ne,ne_eq,he,if_pos hh]
      rfl
    have ss := symRun_sound iLargeRun iLarge_at _ pc (by trivial)
    refine ⟨_,_,st.trans ss,by decide,⟨⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,
      h.slots,h.tid,h.bid⟩,rfl,?_⟩,fun _ => rfl⟩
    rw [tipWord,if_neg (by simp [tip,hk,hh])]
    rfl

def addressed (s : MachineState) := iAddrRun.res.toState s

theorem test {s : MachineState} {a : Args} (ok : a.ok = true) (h : CoreStart s a) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 25 ∧ Tested u a ∧
      ∀ p, u.getMem p = s.getMem p := by
  have st := symRun_sound iAddrRun iAddr_at s h.pc (by trivial)
  have he : s.getReg .x11 = 1#64 ↔ a.k = 1 := by
    rw [h.height];exact height_is ok 1 (by decide)
  have hc : PreHeader (addressed s) a := by
    refine ⟨⟨h.sp,h.level,h.tables⟩,h.tree,?_,h.height,h.index,h.depth,h.slots,h.tid,h.bid⟩
    simp only [addressed,Result.toState,SymState.toState_getReg,iAddrRun.res,
      RegFile.get,E.eval,BinOp.eval,h.tree]
    rw [add_comm]
    exact address_math (Args.tree ok)
  by_cases hh : a.k = 1
  · refine ⟨_,_,st,by decide,⟨hc,?_,?_⟩,fun _ => rfl⟩
    · simp only [Result.toState,SymState.toState_pc,iAddrRun.res,E.eval,CmpOp.eval,
        beq_iff_eq,he,if_pos hh]
      rfl
    · rw [tipWord,if_pos (by simp [tip,hh])]
      exact he.mpr hh
  · have pc : (addressed s).pc = 0x3a84 := by
      simp only [addressed,Result.toState,SymState.toState_pc,iAddrRun.res,E.eval,CmpOp.eval,
        beq_iff_eq,he,if_neg hh]
      rfl
    obtain ⟨u,k,ss,hm,hu,hs⟩ := nonunit ok hc pc hh
    exact ⟨_,_,st.trans ss,Nat.add_le_add_left hm 10,hu,hs⟩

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

/-- 17 instructions, 17 ordinary cycles. -/
def iHeaderCode : List (BitVec 32) := [
  0x001ce7b7#32, 0xd607b803#32, 0x000bb423#32, 0x00bbb823#32, 0x00cbbc23#32,
  0x02abb023#32, 0x020bb423#32, 0x020bb823#32, 0x020bbc23#32, 0x040bb023#32,
  0x040bb423#32, 0x040bb823#32, 0x040bbc23#32, 0x070bb023#32, 0x06ebb423#32,
  0x00e80733#32, 0xd6e7b023#32]

shrincs_block iHeaderRun := symRun {noAlias := true} iHeaderCode 0x3ac0#64 17

theorem iHeader_at : CodeAt signImage 0x3ac0#64 iHeaderCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 4 instructions, 4 ordinary cycles. -/
def iResetCode : List (BitVec 32) := [
  0x00149913#32, 0x00322737#32, 0x59070713#32, 0x01270733#32]

shrincs_block iResetRun := symRun {noAlias := true} iResetCode 0x3b04#64 4

theorem iReset_at : CodeAt signImage 0x3b04#64 iResetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- One instruction, one ordinary cycle. -/
def iResetBrCode : List (BitVec 32) := [
  0x06050a63#32]

shrincs_block iResetBrRun := symRun {noAlias := true} iResetBrCode 0x3b18#64 1

theorem iResetBr_at : CodeAt signImage 0x3b18#64 iResetBrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def Alone (s u : MachineState) (t : ℕ) : Prop :=
  ∀ p : Word, p ≠ 1891672 → p ≠ 1891680 → (∀ j, j < 14 → p ≠ rowAddr t j) →
    u.getMem p = s.getMem p

theorem Alone.trans {s u v : MachineState} {t : ℕ} (h : Alone s u t)
    (g : Alone u v t) : Alone s v t :=
  fun p ha hb hj => (g p ha hb hj).trans (h p ha hb hj)

theorem Alone.keep {s u : MachineState} {a : Args} (ok : a.ok = true)
    (h : Alone s u a.t) : Keeps s u a.lev (a.d+1) := by
  intro p hp
  have hd := Args.depth ok
  have low := (stack_range a.lev (d:=a.d+1) (by omega)).1
  apply h
  · intro e;rw [e,show (1891672:Word).toNat = 1891672 by rfl] at hp;omega
  · intro e;rw [e,show (1891680:Word).toNat = 1891680 by rfl] at hp;omega
  · intro j hj e;rw [e,row_nat (Args.tree ok) hj] at hp
    have ht := Args.tree ok
    omega

theorem row_above {t j : ℕ} (ht : t < 1024) (hj : j < 14) :
    rowAddr t j ≠ 1891672 ∧ rowAddr t j ≠ 1891680 := by
  rw [ne_eq,ne_eq,BitVec.toNat_eq,BitVec.toNat_eq,row_nat ht hj,
    show (1891672:Word).toNat = 1891672 by rfl,show (1891680:Word).toNat = 1891680 by rfl]
  omega

theorem Alone.half_root {s u : MachineState} {t v : ℕ} (h : Alone s u t)
    (ht : t < 1024) (hv : v < 1024) : half u (seenAt v) = half s (seenAt v) := by
  have hp := (seen_aligned hv).floor
  unfold seenAt at hp
  unfold half MachineState.getHalfword
  rw [h]
  · rw [ne_eq,BitVec.toNat_eq,show (1891672:Word).toNat = 1891672 by rfl];unfold seenAt;omega
  · rw [ne_eq,BitVec.toNat_eq,show (1891680:Word).toNat = 1891680 by rfl];unfold seenAt;omega
  · intro j hj;rw [ne_eq,BitVec.toNat_eq,row_nat ht hj];unfold seenAt;omega

theorem Alone.rows {s u : MachineState} {t v : ℕ} (h : Alone s u t)
    (ht : t < 1024) (hv : v < 1024) (hn : v ≠ t) : RowsSame s u v := by
  constructor
  · intro j hj
    exact h _ (row_above hv hj).1 (row_above hv hj).2
      fun k hk => row_distinct hv ht hj hk (Or.inl hn)
  exact h.half_root ht hv

theorem Alone.rest {s u : MachineState} {t : ℕ} (h : Alone s u t) (ht : t < 1024) :
    RowsExcept s u t := by
  intro v hv hn
  exact h.rows ht hv (by intro e;subst v;exact hn (Below.self _))

def installed (s : MachineState) := iHeaderRun.res.toState s

def initialField (a : Args) : ℕ → ℕ
  | 2 => a.k
  | 3 => a.i
  | 4 => if tip a then 1 else 0
  | 12 => a.bid
  | 13 => a.slots
  | _ => 0

def fieldsMem (s : MachineState) (a : Args) (p : Word) :=
  if p = 1891680 then word (a.bid+a.slots) else
  if p = rowAddr a.t 13 then word (initialField a 13) else
  if p = rowAddr a.t 12 then word (initialField a 12) else
  if p = rowAddr a.t 11 then word (initialField a 11) else
  if p = rowAddr a.t 10 then word (initialField a 10) else
  if p = rowAddr a.t 9 then word (initialField a 9) else
  if p = rowAddr a.t 8 then word (initialField a 8) else
  if p = rowAddr a.t 7 then word (initialField a 7) else
  if p = rowAddr a.t 6 then word (initialField a 6) else
  if p = rowAddr a.t 5 then word (initialField a 5) else
  if p = rowAddr a.t 4 then word (initialField a 4) else
  if p = rowAddr a.t 3 then word (initialField a 3) else
  if p = rowAddr a.t 2 then word (initialField a 2) else
  if p = rowAddr a.t 1 then word (initialField a 1) else s.getMem p

theorem fields_mem {s : MachineState} {a : Args} (h : Tested s a) (p : Word) :
    (installed s).getMem p = fieldsMem s a p := by
  have hb : s.getMem 1891680#64 = word a.bid := h.bid
  simp only [installed,Result.toState,SymState.toState_getMem,iHeaderRun.res,
    memEval,Addr.eval,E.eval,BinOp.eval,h.row,h.slots,h.flag,h.k,h.i,hb]
  rw [fieldsMem,word,word,word,bv_ofNat_add]
  rw [← row_offset a.t 13,
    ← row_offset a.t 12,
    ← row_offset a.t 11,
    ← row_offset a.t 10,
    ← row_offset a.t 9,
    ← row_offset a.t 8,
    ← row_offset a.t 7,
    ← row_offset a.t 6,
    ← row_offset a.t 5,
    ← row_offset a.t 4,
    ← row_offset a.t 3,
    ← row_offset a.t 2,
    ← row_offset a.t 1]
  have ht : tipWord a = word (initialField a 4) := by
    rw [tipWord,initialField];split <;> rfl
  rw [ht]
  rfl

theorem fields_alone {s : MachineState} {a : Args} (h : Tested s a) :
    Alone s (installed s) a.t := by
  intro p _ hb hj
  rw [fields_mem h,fieldsMem,if_neg hb]
  repeat' rw [if_neg (hj _ (by decide))]

theorem fields_row {s : MachineState} {a : Args} (ok : a.ok = true) (h : Tested s a)
    (j : ℕ) (hj : 1 ≤ j) (hk : j < 14) :
    (installed s).getMem (rowAddr a.t j) = word (initialField a j) := by
  have ht := Args.tree ok
  have he (k : ℕ) (hl : k < 14) : rowAddr a.t j = rowAddr a.t k ↔ j = k := by
    refine ⟨fun e => ?_,fun e => by rw [e]⟩
    by_contra ne
    exact row_distinct ht ht hk hl (Or.inr ne) e
  rw [fields_mem h,fieldsMem,if_neg (row_above ht hk).2]
  simp only [he 13 (by decide),
    he 12 (by decide),
    he 11 (by decide),
    he 10 (by decide),
    he 9 (by decide),
    he 8 (by decide),
    he 7 (by decide),
    he 6 (by decide),
    he 5 (by decide),
    he 4 (by decide),
    he 3 (by decide),
    he 2 (by decide),
    he 1 (by decide)]
  interval_cases j <;> simp


theorem offset_valid {t : ℕ} (ht : t < 1024) (j : ℕ) (hj : j < 14) :
    accessValid (rowAddr t 0 + word (8*j)) 8 = true := by
  rw [row_offset]
  exact row_valid ht hj


structure Installed (s : MachineState) (a : Args) : Prop extends Common s a where
  pc : s.pc = 0x3b04
  t : s.getReg .x9 = word a.t
  flag : s.getReg .x10 = tipWord a
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  tid : s.getMem 1891672 = word a.tid
  bid : s.getMem 1891680 = word (a.bid+a.slots)
  fields : ∀ j, 1 ≤ j → j < 14 → s.getMem (rowAddr a.t j) = word (initialField a j)

theorem install {s : MachineState} {a : Args} (ok : a.ok = true) (h : Tested s a) :
    Steps signImage s 17 17 (installed s) ∧ Installed (installed s) a := by
  have ht := Args.tree ok
  have hv := offset_valid ht
  have ho : iHeaderRun.res.obligs s := by
    simp only [Result.obligs,iHeaderRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    exact ⟨hv 13 (by decide),
      hv 12 (by decide),
      hv 11 (by decide),
      hv 10 (by decide),
      hv 9 (by decide),
      hv 8 (by decide),
      hv 7 (by decide),
      hv 6 (by decide),
      hv 5 (by decide),
      hv 4 (by decide),
      hv 3 (by decide),
      hv 2 (by decide),
      hv 1 (by decide)⟩
  have hk := (fields_alone h).keep ok
  refine ⟨symRun_sound iHeaderRun iHeader_at s h.pc ho,
    ⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,rfl,h.t,h.flag,h.row,h.k,h.i,h.d,?_,?_,
    fields_row ok h⟩
  · rw [fields_mem h,fieldsMem,if_neg (by decide)]
    have hn (j : ℕ) (hj : j < 14) : (1891672:Word) ≠ rowAddr a.t j := (row_above ht hj).1.symm
    repeat' rw [if_neg (hn _ (by decide))]
    exact h.tid
  · rw [fields_mem h,fieldsMem,if_pos rfl]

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

def iSeenCode : List (BitVec 32) := [0x00071023#32]

theorem iSeen_at : CodeAt signImage 0x3b14#64 iSeenCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem iSeen_fetch (s : MachineState) (h : s.pc = 0x3b14) :
    fetch signImage s = some (.base (.SH .x14 .x0 0)) := by
  rw [CodeAt.fetch_at iSeen_at 0 0x00071023#32 rfl s h];rfl

def resetAddr (s : MachineState) := iResetRun.res.toState s
def cleared (s : MachineState) (t : ℕ) :=
  (Memory.writeH (resetAddr s) (seenAt t) 0).setPC (0x3b18#64)
def testedRoot (s : MachineState) (t : ℕ) := iResetBrRun.res.toState (cleared s t)

theorem reset_address {s : MachineState} {a : Args} (_ok : a.ok = true) (h : Installed s a) :
    (resetAddr s).getReg .x14 + signExtend12 0 = addr (seenAt a.t) := by
  change (s.getReg .x9 <<< 1) + addr 3286416 + 0 = addr (3286416+2*a.t)
  rw [h.t,KeyRoot.Search.Init.word_double,add_zero,add_comm]
  exact Walk.plus _ _


theorem store_zero (s : MachineState) {t : ℕ} (ht : t < 1024)
    (pc : s.pc = 0x3b14) (ha : s.getReg .x14 + signExtend12 0 = addr (seenAt t)) :
    Steps signImage s 1 1 ((Memory.writeH s (seenAt t) 0).setPC 0x3b18) := by
  have st := AVL.Image.store (iSeen_fetch s pc) (v:=0) ha (seen_aligned ht) (by rfl)
  rw [pc] at st
  exact st

theorem root_step {s : MachineState} {a : Args} (ok : a.ok = true) (h : Installed s a) :
    Steps signImage s 6 6 (testedRoot s a.t) ∧
    (testedRoot s a.t).pc = if tip a then 0x3b1c else 0x3b8c := by
  have prefixStep : Steps signImage s 4 4 (resetAddr s) :=
    symRun_sound iResetRun iReset_at _ h.pc (by trivial)
  have ha := reset_address ok h
  have store : Steps signImage (resetAddr s) 1 1 (cleared s a.t) :=
    store_zero _ (Args.tree ok) rfl ha
  have br : Steps signImage (cleared s a.t) 1 1 (testedRoot s a.t) :=
    symRun_sound iResetBrRun iResetBr_at _ rfl (by trivial)
  refine ⟨(prefixStep.trans store).trans br,?_⟩
  have flag : (cleared s a.t).getReg .x10 = tipWord a := h.flag
  simp only [testedRoot,Result.toState,SymState.toState_pc,iResetBrRun.res,E.eval,CmpOp.eval,flag,tipWord]
  cases tip a <;> decide

theorem clear_other {s : MachineState} {t : ℕ} (ht : t < 1024) (p : Word)
    (hp : p.toNat < 3286416 ∨ 3288464 ≤ p.toNat) :
    (testedRoot s t).getMem p = s.getMem p := by
  have ne : p ≠ alignToDword (addr (seenAt t)) := by
    rw [ne_eq,BitVec.toNat_eq,(seen_aligned ht).floor]
    unfold seenAt
    omega
  change (Memory.writeH (resetAddr s) (seenAt t) 0).getMem p = _
  rw [Memory.writeH,MachineState.setHalfword,MachineState.getMem_setMem_ne ne]
  rfl

theorem clear_roots {s : MachineState} {t v : ℕ} (ht : t < 1024) (hv : v < 1024) :
    half (testedRoot s t) (seenAt v) = if v = t then 0 else half s (seenAt v) := by
  change half (Memory.writeH (resetAddr s) (seenAt t) 0) (seenAt v) = _
  rw [Memory.half_write _ (seen_aligned ht) (seen_aligned hv) _ (by decide)]
  simp only [show seenAt v = seenAt t ↔ v = t by unfold seenAt;omega]
  rfl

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

theorem clear_keep {s : MachineState} {a : Args} (ok : a.ok = true) :
    Keeps s (testedRoot s a.t) a.lev (a.d+1) := by
  intro p hp
  have h := (stack_range a.lev (d:=a.d+1) (by have := Args.depth ok;omega)).1
  exact clear_other (Args.tree ok) p (by omega)

theorem clear_rest {s : MachineState} {t : ℕ} (ht : t < 1024) :
    RowsExcept s (testedRoot s t) t := by
  intro v hv ne
  constructor
  · intro j hj
    exact clear_other ht _ (by rw [row_nat hv hj];omega)
  · rw [clear_roots ht hv,if_neg (by intro eq;subst v;exact ne (Below.self _))]

theorem RowsSame.trans {s u v : MachineState} {t : ℕ}
    (h : RowsSame s u t) (g : RowsSame u v t) : RowsSame s v t :=
  ⟨fun j hj => (g.1 j hj).trans (h.1 j hj),g.2.trans h.2⟩

theorem RowsExcept.trans {s u v : MachineState} {t : ℕ}
    (h : RowsExcept s u t) (g : RowsExcept u v t) : RowsExcept s v t :=
  fun _ hq ne => (h _ hq ne).trans (g _ hq ne)

structure Initial (s : MachineState) (a : Args) : Prop extends Common s a where
  pc : s.pc = if tip a then 0x3b1c else 0x3b8c
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  child : s.getReg .x18 = word (2*a.t)
  tid : s.getMem 1891672 = word a.tid
  bid : s.getMem 1891680 = word (a.bid+a.slots)
  fields : ∀ j, 1 ≤ j → j < 14 → s.getMem (rowAddr a.t j) = word (initialField a j)
  zero : half s (seenAt a.t) = 0


theorem ready {s : MachineState} {a : Args} (ok : a.ok = true) (h : Installed s a) :
    Steps signImage s 6 6 (testedRoot s a.t) ∧ Initial (testedRoot s a.t) a := by
  have ht := Args.tree ok
  have hk := clear_keep (s:=s) ok
  obtain ⟨run,pc⟩ := root_step ok h
  refine ⟨run,⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,pc,h.t,h.row,h.k,h.i,h.d,?_,
    (clear_other ht _ (.inl (by decide))).trans h.tid,
    (clear_other ht _ (.inl (by decide))).trans h.bid,?_,?_⟩
  · change s.getReg .x9 <<< 1 = _
    rw [h.t,BitVec.toNat_eq]
    simp only [word,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    omega
  · intro j hj hj'
    exact (clear_other ht _ (by rw [row_nat ht hj'];omega)).trans (h.fields _ hj hj')
  · rw [clear_roots ht ht,if_pos rfl]

theorem header_start {s : MachineState} {a : Args} (ok : a.ok = true) (h : CoreStart s a) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 48 ∧ Initial u a ∧ RowsExcept s u a.t ∧
      Keeps s u a.lev (a.d+1) := by
  obtain ⟨v,k,st,hk,hv,he⟩ := test ok h
  obtain ⟨ss,hu⟩ := install ok hv
  obtain ⟨sz,hz⟩ := ready ok hu
  have frame : Alone s (installed v) a.t := fun p ha hb hj =>
    (fields_alone hv p ha hb hj).trans (he _)
  exact ⟨_,_,(st.trans ss).trans sz,by omega,hz,
    (frame.rest (Args.tree ok)).trans (clear_rest (Args.tree ok)),(frame.keep ok).trans (clear_keep ok)⟩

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

/-- 7 instructions, 7 ordinary cycles. -/
def iCountCode : List (BitVec 32) := [
  0x001ce537#32, 0xd5853583#32, 0x000bb603#32, 0x02bbb423#32, 0x00161613#32,
  0x00b605b3#32, 0xd4b53c23#32]

shrincs_block iCountRun := symRun {noAlias := true} iCountCode 0x3b44#64 7

theorem iCount_at : CodeAt signImage 0x3b44#64 iCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure PreCount (s : MachineState) (tr : Tr) (a : Args) : Prop where
  pc : s.pc = 0x3b44
  sp : s.getReg .x2 = spAt a.lev (a.d+1)
  row : s.getReg .x23 = rowAddr a.t 0
  tid : s.getMem 1891672 = word (before tr a)
  bid : s.getMem 1891680 = word (nextBucket tr a)
  fields : ∀ j, j < 14 → j ≠ 5 → s.getMem (rowAddr a.t j) = word (header tr a j)

  zero : half s (seenAt a.t) = 0

theorem count_math {tr : Tr} {a : Args} (hn : a.t ≠ 1) :
    (word tr.cap <<< 1) + word (before tr a) = word (nextId tr a) := by
  have hh : (word tr.cap <<< 1) = word (2*tr.cap) := by
    rw [word,word,BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  rw [hh,nextId,if_neg hn,word,word,word,bv_ofNat_add]
  have hv : 2*tr.cap ≤ values tr := by
    cases tr <;> simp [values,Tr.cap]
  unfold before
  congr 1
  omega

def countedRow (s : MachineState) := iCountRun.res.toState s

theorem count_mem {s : MachineState} {tr : Tr} {a : Args} (h : PreCount s tr a)
    (hn : a.t ≠ 1) (p : Word) : (countedRow s).getMem p =
      if p = 1891672 then word (nextId tr a) else
      if p = rowAddr a.t 5 then word (before tr a) else s.getMem p := by
  have hc : s.getMem (rowAddr a.t 0) = word tr.cap := h.fields 0 (by decide) (by decide)
  have ht : s.getMem 1891672#64 = word (before tr a) := h.tid
  simp only [countedRow,Result.toState,SymState.toState_getMem,iCountRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.row,hc,ht]
  rw [← row_offset a.t 5,← count_math hn]
  rfl

theorem count_row {s : MachineState} {tr : Tr} {a : Args} (h : PreCount s tr a)
    (ok : a.ok = true) (hn : a.t ≠ 1) :
    Steps signImage s 7 7 (countedRow s) ∧ (countedRow s).pc = 0x3b60 ∧
    (countedRow s).getReg .x2 = spAt a.lev (a.d+1) ∧
    (countedRow s).getMem 1891672 = word (nextId tr a) ∧
    (countedRow s).getMem 1891680 = word (nextBucket tr a) ∧ Row (countedRow s) tr a ∧
    Alone s (countedRow s) a.t := by
  have ht := Args.tree ok
  have ho : iCountRun.res.obligs s := by
    simp only [Result.obligs,iCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    exact ⟨offset_valid ht 5 (by decide),offset_valid ht 0 (by decide)⟩
  have alone : Alone s (countedRow s) a.t := by
    intro p ha _ hj
    rw [count_mem h hn,if_neg ha,if_neg (hj 5 (by decide))]
  refine ⟨symRun_sound iCountRun iCount_at _ h.pc ho,rfl,h.sp,?_,?_,⟨?_,
    (alone.half_root ht ht).trans h.zero⟩,alone⟩
  · rw [count_mem h hn,if_pos rfl]
  · rw [count_mem h hn,if_neg (by decide),if_neg (row_above ht (j:=5) (by decide)).2.symm,h.bid]
  · intro j hj
    rw [count_mem h hn,if_neg (row_above ht hj).1]
    by_cases he : j = 5
    · subst j;rw [if_pos rfl,header,base,if_neg hn]
    · rw [if_neg (row_distinct ht ht hj (by decide) (Or.inr he)),h.fields _ hj he]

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

/-- 10 instructions, 10 ordinary cycles. -/
def iTerminalCode : List (BitVec 32) := [
  0x001ce537#32, 0xd5053503#32, 0x00351513#32, 0x00fff5b7#32, 0x13858593#32,
  0x00a58533#32, 0x00053503#32, 0x00abb023#32, 0x00100513#32, 0x02a48063#32]

shrincs_block iTerminalRun := symRun {noAlias := true} iTerminalCode 0x3b1c#64 10

theorem iTerminal_at : CodeAt signImage 0x3b1c#64 iTerminalCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def terminal (s : MachineState) := iTerminalRun.res.toState s

theorem terminal_mem {s : MachineState} {a : Args} (ok : a.ok = true) (h : Initial s a) (p : Word) :
    (terminal s).getMem p = if p = rowAddr a.t 0 then word (R_nonce a.lev) else s.getMem p := by
  have lev : s.getMem 1891664#64 = word a.lev := h.level
  simp only [terminal,Result.toState,SymState.toState_getMem,iTerminalRun.res,memEval,
    Addr.eval,E.eval,h.row,lev]
  change (if p = rowAddr a.t 0 + 0#64 then s.getMem ((word a.lev <<< 3) + 16773432#64) else s.getMem p) = _
  rw [add_comm (word a.lev <<< 3),h.tables.nonce (Args.layer ok),show 0#64 = (0:Word) by rfl,add_zero]

theorem terminal_steps {s : MachineState} {a : Args} (h : Initial s a) (ok : a.ok = true)
    (htip : tip a = true) (hn : a.t ≠ 1) :
    Steps signImage s 10 10 (terminal s) ∧ PreCount (terminal s) (.tip (R_nonce a.lev)) a ∧
    Alone s (terminal s) a.t := by
  have ht := Args.tree ok
  have lev : s.getMem 1891664#64 = word a.lev := h.level
  have hp := h.pc.trans (if_pos htip)
  have ho : iTerminalRun.res.obligs s := by
    simp only [Result.obligs,iTerminalRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      lev,h.row]
    have hl := Args.layer ok
    exact ⟨offset_valid ht 0 (by decide),by interval_cases a.lev <;> decide⟩
  have alone : Alone s (terminal s) a.t := by
    intro p _ _ hj
    rw [terminal_mem ok h,if_neg (hj 0 (by decide))]
  refine ⟨symRun_sound iTerminalRun iTerminal_at _ hp ho,⟨?_,h.sp,h.row,?_,?_,?_,(alone.half_root ht ht).trans h.zero⟩,alone⟩
  · have ne : s.getReg .x9 ≠ 1#64 := by
      rw [h.t,word,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    simp only [terminal,Result.toState,SymState.toState_pc,iTerminalRun.res,E.eval,
      CmpOp.eval,beq_iff_eq,ne,if_false]
    rfl
  · rw [terminal_mem ok h,if_neg (row_above ht (j:=0) (by decide)).1.symm,h.tid]
    simp [before,values,Tr.cap]
  · rw [terminal_mem ok h,if_neg (row_above ht (j:=0) (by decide)).2.symm,h.bid]
    rfl
  · intro j hj hn
    rw [terminal_mem ok h]
    by_cases he : j = 0
    · subst j;rw [if_pos rfl];rfl
    · rw [if_neg (row_distinct ht ht hj (by decide) (Or.inr he)),
        h.fields j (by omega) hj]
      interval_cases j <;> first | rfl | omega

theorem run_tip {a : Args} {n : ℕ} (hl : layout (.tip n) a = true) : Run (.tip n) a := by
  obtain ⟨ok,htip,rfl,hn⟩ := layout_tip.mp hl
  apply run_of_core ok
  intro s hs
  obtain ⟨u,k,st,hk,hu,h1,hkeep⟩ := header_start ok hs
  obtain ⟨ss,hv,h2⟩ := terminal_steps hu ok htip hn
  obtain ⟨se,hp,hsp,ht,hb,hr,h3⟩ := count_row hv ok hn
  have hm := h2.trans h3
  refine ⟨_,_,st.trans (ss.trans se),?_,hp,hsp,ht,hb,?_,h1.trans (hm.rest (Args.tree ok)),hkeep.trans (hm.keep ok)⟩
  · rw [KeyRoot.Search.Init.rows];omega
  · rw [Forest];exact hr

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Induction over the actual fillM fuel, with variable remaining budgets -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)

def countOf (h : Half) := addr (h.xs.length + h.ys.length)

theorem sideCount {h : Half} (ok : Search.Queue.Balanced h) (cap : h.xs.length+h.ys.length < 2^64) :
    side (countOf h) = if h.xs.length = h.ys.length then 0 else 1 := by
  rw [side,countOf,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
  unfold Search.Queue.Balanced at ok
  split <;> omega

theorem sides {ix : ℕ} {h : Half} (ok : Search.Queue.Balanced h) (cap : h.xs.length+h.ys.length < 2^64) :
    sub ix (countOf h) = Search.Queue.selected ix h ∧ other ix (countOf h) = Search.Queue.opposite ix h := by
  rw [sub,other,sideCount ok cap,Search.Queue.selected,Search.Queue.opposite]
  split <;> exact ⟨rfl,rfl⟩

theorem countAccept (h : Half) (x : VT) (st : St) (b : ℕ) :
    countOf (accept b h x st) = countOf h + 1#64 := by
  rw [countOf,countOf,show 1#64 = addr 1 from rfl,Walk.plus]
  unfold accept
  split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;>
    (congr 1 <;> omega)

theorem fillReady {b n : ℕ} {h : Half}
    {nl nr : St → OracleComp HashSpec (Option VT × St)} (hq : h.q ≠ []) :
    fillM b nl nr n h = pure (true,h) := by
  cases n
  · rw [fillM];simp [hq]
  · rw [fillM,if_pos (by simp [hq])]

abbrev Output := MachineState → Bool × Half → ℕ → Prop
abbrev Live := ℕ → Half → MachineState → Prop
abbrev Extra := ℕ → Half → MachineState → MachineState → ℕ → (Option VT × St) → ℕ → Prop

structure Active (s u : MachineState) (sp ix : ℕ) (h : Half) : Prop where
  loop : Loop s u sp ix (countOf h)
  empty : h.q = []
  keep : ∀ q : Word, sp+112 ≤ q.toNat → u.getMem q = s.getMem q

/-- The returned word is tracked separately from the logical history. -/
structure Ended (s : MachineState) (sp : ℕ) (Q : Output)
    (f : MachineState) (z : Bool × Half) (r : ℕ) : Prop where
  pc : f.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved Unwind.clobbers s f
  keep : ∀ q : Word, sp+112 ≤ q.toNat → f.getMem q = s.getMem q
  post : Q f z r

theorem ended {s f : MachineState} {sp g r : ℕ} {Q : Output} {z : Bool × Half}
    (ret : Returned s f g)
    (keep : ∀ q : Word, sp+112 ≤ q.toNat → f.getMem q = s.getMem q) (post : Q f z r) :
    Ended s sp Q f z r := ⟨ret.pc,ret.regs,keep,post⟩

structure Reply (u v w : MachineState) (sp ix n : ℕ) (h : Half) (P : Extra)
    (g : ℕ) (z : Option VT × St) (r : ℕ) : Prop where
  ret : SignerInsert.Returned v w g
  keep : ∀ q : Word, sp ≤ q.toNat → w.getMem q = v.getMem q
  zero : g = 0 ↔ z.1 = none
  safe : SafeChild w ix (countOf h) g
  extra : P n h u w g z r

abbrev Limit := ℕ → Half → ℕ

def Accepted (s w : MachineState) (ix n : ℕ) (h : Half) (t : Transition) (r : ℕ)
    (amount : Limit) (I : Live) (Q : Output) :=
  if t.matchId = 0 then
    h.q = [] ∧ 89 + amount n h ≤ r ∧
      ∀ f, f.mem = t.mem.mem → Keeps ix w f → I n h f
  else
    h.q ≠ [] ∧ 89 ≤ r ∧
      ∀ f, f.mem = t.mem.mem → Keeps ix w f →
        Returned s f (order (countOf h) t.id t.matchId) → Q f (true,h) (r-89)

/-- The recursive child provides one execution of nextM. The remaining
obligations concern only the data representation and available budget. -/
structure Driver (s : MachineState) (sp ix b : ℕ)
    (nl nr : St → OracleComp HashSpec (Option VT × St)) where
  live : Live
  out : Output
  extra : Extra
  amount : Limit
  hi : ix < 512
  exhausted : ∀ h u, live 0 h u → h.q = [] →
    Full u (sub ix (countOf h)) ∧ 37 ≤ amount 0 h ∧
      ∀ f, f.mem = u.mem → Returned s f 0 → out f (false,h) (amount 0 h-37)
  start : ∀ n h u, live (n+1) h u → 5 ≤ amount (n+1) h
  child : ∀ n h u v, live (n+1) h u → h.q = [] →
    Child s v sp ix (countOf h) → v.mem = u.mem →
    Reserves signImage v (request nl nr h) (amount (n+1) h - 5)
      (fun w z r => ∃ g, Reply u v w sp ix n h extra g z r)
  fail : ∀ n h u w st r, live (n+1) h u → h.q = [] →
    extra n h u w 0 (none,st) r →
    21 ≤ r ∧ ∀ f, f.mem = w.mem → Returned s f 0 → out f (false,reject h st) (r-21)
  success : ∀ n h u w g x st r, live (n+1) h u → h.q = [] →
    extra n h u w g (some x,st) r → 0 < g →
    ∀ v, v.mem = (post w ix (countOf h) g).mem →
    Accepted s w ix n (accept b h x st)
      (nextStep v ix (countOf h) g (w.getMem (addr (valueAt g)))) r amount live out

theorem nextIdEq (v : MachineState) (ix : ℕ) (count : Word) (g : ℕ) (value : Word) :
    (nextStep v ix count g value).id = g := by
  unfold nextStep
  split
  · unfold topStep;dsimp only;split <;> rfl
  · rfl

theorem reservePrefix {α : Type} {s u : MachineState} {p : OracleComp HashSpec α}
    {Q : MachineState → α → ℕ → Prop} {d e c : ℕ}
    (st : Steps signImage s c c u) (run : Reserves signImage u p d Q) (le : c+d ≤ e) :
    Reserves signImage s p e Q :=
  (Reserves.prefix_steps st run le_rfl le_rfl).spend le
    (fun _ _ r h => ⟨r,h,by omega⟩)

variable {s u v w f : MachineState} {sp ix b n : ℕ} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)} (D : Driver s sp ix b nl nr)

theorem Driver.accepted {t : Transition} {count : Word} {r : ℕ}
    (eq : countOf h = count+1#64) (pos : 0 < t.id)
    (acc : Accepted s w ix n h t r D.amount D.live D.out)
    (result : t.result s f sp ix count)
    (pres : Keeps ix w f)
    (keep : ∀ q : Word, sp+112 ≤ q.toNat → f.getMem q = s.getMem q)
    (ih : ∀ u h, Active s u sp ix h → D.live n h u →
      Reserves signImage u (fillM b nl nr n h) (D.amount n h) (Ended s sp D.out)) :
    89 ≤ r ∧ Reserves signImage f (fillM b nl nr n h) (r-89) (Ended s sp D.out) := by
  unfold Accepted at acc
  obtain ⟨out,m⟩ := result
  rw [if_neg pos.ne',← eq] at out
  by_cases z : t.matchId = 0
  · rw [if_pos z] at acc out
    obtain ⟨empty,fee,live⟩ := acc
    have run := ih f h ⟨out,empty,keep⟩ (live f m pres)
    exact ⟨by omega,run.spend (by omega) (fun _ _ _ post => ⟨_,post,by omega⟩)⟩
  · rw [if_neg z] at acc out
    obtain ⟨found,fee,final⟩ := acc
    rw [fillReady found]
    exact ⟨fee,Reserves.pure_result _ (ended out keep (final f m pres out))⟩

theorem Driver.run (live : D.live n h u) (active : Active s u sp ix h) :
    Reserves signImage u (fillM b nl nr n h) (D.amount n h) (Ended s sp D.out) := by
  induction n generalizing u h with
  | zero =>
    obtain ⟨cap,fee,final⟩ := D.exhausted h u live active.empty
    obtain ⟨f,sf,ret,m⟩ := active.loop.full D.hi cap
    have keep (q : Word) (high : sp+112 ≤ q.toNat) : f.getMem q = s.getMem q := by
      change f.mem _ = _;rw [m];exact active.keep q high
    rw [fillM,active.empty]
    exact reservePrefix sf (Reserves.pure_result _ (ended ret keep (final _ m ret))) (by omega)
  | succ n ih =>
    obtain ⟨v,sv,call,m⟩ := active.loop.child
    have start := D.start n h u live
    rw [fill_request _ _ _ _ _ active.empty]
    refine reservePrefix sv ((D.child n h u v live active.empty call m).bind ?_) (by omega)
    rintro w ⟨a,st⟩ r ⟨g,reply⟩
    have after := call.resume reply.ret reply.keep
    have keep (q : Word) (high : sp+112 ≤ q.toNat) : w.getMem q = s.getMem q := by
      rw [reply.keep q (by omega)]
      change v.mem _ = _;rw [m];exact active.keep q high
    cases a with
    | none =>
      have e : g = 0 := reply.zero.mpr rfl
      subst g
      obtain ⟨fee,final⟩ := D.fail n h u w st r live active.empty reply.extra
      obtain ⟨f,sf,ret,mf⟩ := after.fail
      have saved (q : Word) (high : sp+112 ≤ q.toNat) : f.getMem q = s.getMem q := by
        change f.mem _ = _;rw [mf];exact keep q high
      exact reservePrefix sf (Reserves.pure_result _ (ended ret saved (final _ mf ret))) (by omega)
    | some x =>
      have pos : 0 < g := Nat.pos_of_ne_zero (fun e => by cases reply.zero.mp e)
      obtain ⟨f,c,sf,le,res⟩ := after.finish reply.safe
      have pres := res.keep reply.safe
      have saved (q : Word) (high : sp+112 ≤ q.toNat) : f.getMem q = s.getMem q := by
        have := active.loop.frame.space.below.extra
        exact (pres.above active.loop.hi q (by omega)).trans (keep q high)
      rw [Continued,if_neg pos.ne'] at res
      obtain ⟨p,m',out⟩ := res
      have acc := D.success n h u w g x st r live active.empty reply.extra pos p m'
      obtain ⟨fee,run⟩ := D.accepted (countAccept _ _ _ _) (by rw [nextIdEq];exact pos)
        acc out pres saved (fun _ _ a i => ih i a)
      exact reservePrefix sf run (by omega)

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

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
structure JoinFields (s : MachineState) (a : Args) : Prop extends Common s a where
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  child : s.getReg .x18 = word (2*a.t)
  tid : s.getMem 1891672 = word a.tid
  bid : s.getMem 1891680 = word (a.bid+a.slots)
  fields : ∀ j, 1 ≤ j → j < 14 → s.getMem (rowAddr a.t j) = word (initialField a j)
  zero : half s (seenAt a.t) = 0

def tableBits (l d : ℕ) := (mb.getD l []).getD d 0

theorem join_depth {a : Args} (ok : a.ok = true) (h : tip a = false) : a.d ≤ 8 := by
  have := ok_iff.mp ok
  have top := height_limit a.lev
  have hn : a.k ≠ 1 := by intro e;simp [tip,e] at h
  omega

theorem bitDepth {a : Args} (ok : a.ok = true) (h : tip a = false) (ne : a.k ≠ 2) :
    a.d ≤ 7 := by
  have := ok_iff.mp ok
  have top := height_limit a.lev
  have hn : a.k ≠ 1 := by intro e;simp [tip,e] at h
  omega

def packedBits (l : ℕ) :=
  word ([1412898329528326,289361799504529414,1131423352817925,1130315234347027].getD l 0)

theorem TablesOK.packed {s : MachineState} (h : TablesOK s) {l : ℕ} (hl : l < 4) :
    s.getMem (word (16773592+8*l)) = packedBits l := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem bit_byte {s : MachineState} (h : TablesOK s) {l : ℕ} (hl : l < 4) (d : ℕ) (hd : d ≤ 7) :
    (s.getByte (word (16773592+8*l+d))).zeroExtend 64 = word (tableBits l d) := by
  have he : alignToDword (word (16773592+8*l+d)) = word (16773592+8*l) := by
    interval_cases l <;> interval_cases d <;> decide
  rw [MachineState.getByte,he,h.packed hl]
  interval_cases l <;> interval_cases d <;> decide

theorem width_bound {a : Args} (ok : a.ok = true) (h : tip a = false) :
    bits a ≤ 19 := by
  unfold bits
  split
  · decide
  case isFalse hn =>
    have hd := bitDepth ok h (fun e => hn (.inl e))
    have hl := Args.layer ok
    interval_cases a.lev <;> interval_cases a.d <;> decide

def WidthRead (s : MachineState) (a : Args) (n : ℕ) :=
  ∃ u k, Steps signImage s k k u ∧ k ≤ n ∧ u.pc = 0x3bec ∧
    u.getReg .x10 = word (bits a) ∧ JoinFields u a ∧ ∀ p, u.getMem p = s.getMem p

theorem WidthRead.pre {s u : MachineState} {a : Args} {n j m : ℕ}
    (h : WidthRead u a n) (hs : Steps signImage s j j u)
    (he : ∀ p, u.getMem p = s.getMem p) (hm : j+n ≤ m) : WidthRead s a m := by
  obtain ⟨v,k,st,hk,hp,hb,hv,hr⟩ := h
  exact ⟨_,_,hs.trans st,(Nat.add_le_add_left hk j).trans hm,hp,hb,hv,
    fun p => (hr p).trans (he p)⟩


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

/-- 2 instructions, 2 ordinary cycles. -/
def iZeroCode : List (BitVec 32) := [
  0x00000513#32, 0x0240006f#32]

shrincs_block iZeroRun := symRun {noAlias := true} iZeroCode 0x3bc4#64 2

theorem iZero_at : CodeAt signImage 0x3bc4#64 iZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def iIndexCode : List (BitVec 32) := [
  0x001ce537#32, 0xd5053503#32]

shrincs_block iIndexRun := symRun {noAlias := true} iIndexCode 0x3bcc#64 2

theorem iIndex_at : CodeAt signImage 0x3bcc#64 iIndexCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def iLocateCode : List (BitVec 32) := [
  0x00351513#32, 0x00fff737#32, 0x1d870713#32, 0x00d70733#32, 0x00a70533#32]

shrincs_block iLocateRun := symRun {noAlias := true} iLocateCode 0x3bd4#64 5

theorem iLocate_at : CodeAt signImage 0x3bd4#64 iLocateCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def iByteCode : List (BitVec 32) := [
  0x00054503#32]


theorem iByte_at : CodeAt signImage 0x3be8#64 iByteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem width_zero {s : MachineState} {a : Args} (h : JoinFields s a)
    (hp : s.pc = 0x3bc4) (he : bits a = 0) : WidthRead s a 2 := by
  have st := symRun_sound iZeroRun iZero_at s hp (by trivial)
  exact ⟨_,_,st,le_rfl,rfl,by rw [he];rfl,⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.tid,h.bid,h.fields,h.zero⟩,fun _ => rfl⟩

theorem width_load {s : MachineState} {a : Args} (h : JoinFields s a) (hl : a.lev < 4) (hd : a.d ≤ 7)
    (hp : s.pc = 0x3be8) (hx : s.getReg .x10 = word (16773592+8*a.lev+a.d))
    (hb : bits a = tableBits a.lev a.d) : WidthRead s a 1 := by
  have hf : fetch signImage s = some (.base (.LBU .x10 .x10 0)) := by
    rw [CodeAt.fetch_at iByte_at 0 0x00054503#32 rfl s hp];rfl
  have ha : s.getReg .x10 + signExtend12 0 = word (16773592+8*a.lev+a.d) := by
    rw [hx,show signExtend12 0 = (0:Word) by rfl,add_zero]
  have hv : accessValid (word (16773592+8*a.lev+a.d)) 1 = true := by
    generalize a.d = d at hd ⊢
    interval_cases a.lev <;> interval_cases d <;> decide
  have st := Steps.of_lbu hf (by rw [ha];exact hv)
  rw [ha,hp,bit_byte h.tables hl _ hd,← hb] at st
  exact ⟨_,_,st,le_rfl,rfl,rfl,⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.tid,h.bid,h.fields,h.zero⟩,fun _ => rfl⟩

theorem width_locate {s : MachineState} {a : Args} (h : JoinFields s a) (hl : a.lev < 4) (hd : a.d ≤ 7)
    (hp : s.pc = 0x3bd4) (hx : s.getReg .x10 = word a.lev) (hb : bits a = tableBits a.lev a.d) :
    WidthRead s a 6 := by
  have st := symRun_sound iLocateRun iLocate_at s hp (by trivial)
  have he : (iLocateRun.res.toState s).getReg .x10 = word (16773592+8*a.lev+a.d) := by
    simp only [Result.toState,SymState.toState_getReg,iLocateRun.res,RegFile.get,
      E.eval,BinOp.eval,h.d,hx]
    generalize a.d = d at hd ⊢
    interval_cases a.lev <;> interval_cases d <;> decide
  exact (width_load (s:=iLocateRun.res.toState s) ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.tid,h.bid,h.fields,h.zero⟩ hl hd rfl he hb).pre st (fun _ => rfl) le_rfl

theorem width_index {s : MachineState} {a : Args} (h : JoinFields s a) (hl : a.lev < 4) (hd : a.d ≤ 7)
    (hp : s.pc = 0x3bcc) (hb : bits a = tableBits a.lev a.d) :
    WidthRead s a 8 := by
  have lev : s.getMem 1891664#64 = word a.lev := h.level
  have st := symRun_sound iIndexRun iIndex_at s hp (by trivial)
  have he : (iIndexRun.res.toState s).getReg .x10 = word a.lev := by
    simp only [Result.toState,SymState.toState_getReg,iIndexRun.res,RegFile.get,
      E.eval,lev]
  exact (width_locate (s:=iIndexRun.res.toState s) ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.tid,h.bid,h.fields,h.zero⟩ hl hd rfl he hb).pre st (fun _ => rfl) le_rfl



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

/-- 2 instructions, 2 ordinary cycles. -/
def iTwoCode : List (BitVec 32) := [
  0x00200513#32, 0x02a58a63#32]

shrincs_block iTwoRun := symRun {noAlias := true} iTwoCode 0x3b8c#64 2

theorem iTwo_at : CodeAt signImage 0x3b8c#64 iTwoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def iThreeCode : List (BitVec 32) := [
  0x00300513#32, 0x02a59a63#32]

shrincs_block iThreeRun := symRun {noAlias := true} iThreeCode 0x3b94#64 2

theorem iThree_at : CodeAt signImage 0x3b94#64 iThreeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def iDeepCode : List (BitVec 32) := [
  0x001ce537#32, 0xd5053503#32, 0x00351713#32, 0x00fff7b7#32, 0x0d878793#32,
  0x00e78733#32, 0x00073703#32, 0x00175713#32, 0x00261793#32, 0x00e7ea63#32]

shrincs_block iDeepRun := symRun {noAlias := true} iDeepCode 0x3b9c#64 10

theorem iDeep_at : CodeAt signImage 0x3b9c#64 iDeepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem width_deep {s : MachineState} {a : Args} (ok : a.ok = true)
    (h : JoinFields s a) (hp : s.pc = 0x3b9c) (hk : a.k = 3) :
    WidthRead s a 18 := by
  have top := height_limit a.lev
  have bound := depth_limit a.lev
  have hd : a.d ≤ 7 := by have := ok_iff.mp ok;omega
  have hlv := Args.layer ok
  have lev : s.getMem 1891664#64 = word a.lev := h.level
  have ho : iDeepRun.res.obligs s := by
    simp only [Result.obligs,iDeepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      lev]
    interval_cases a.lev <;> decide
  have st := symRun_sound iDeepRun iDeep_at s hp ho
  have hu : JoinFields (iDeepRun.res.toState s) a := ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.tid,h.bid,h.fields,h.zero⟩
  have he : BitVec.ult (word a.i <<< 2) (word (deep a.lev / 2)) = true ↔ 4*a.i < deep a.lev / 2 := by
    have := ok_iff.mp ok
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,
      BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
    omega
  have pc : (iDeepRun.res.toState s).pc = if 4*a.i < deep a.lev / 2 then 0x3bd4 else 0x3bc4 := by
    simp only [Result.toState,SymState.toState_pc,iDeepRun.res,E.eval,lev,
      CmpOp.eval,h.i]
    change (if BitVec.ult (word a.i <<< 2) (s.getMem ((word a.lev <<< 3) + 16773336#64) >>> 1)
      then 0x3bd4 else 0x3bc4) = _
    rw [add_comm (word a.lev <<< 3),h.tables.deep hlv]
    simp only [he]
  by_cases hl : 4*a.i < deep a.lev / 2
  · rw [if_pos hl] at pc
    have hx : (iDeepRun.res.toState s).getReg .x10 = word a.lev := by
      simp only [Result.toState,SymState.toState_getReg,iDeepRun.res,RegFile.get,
        E.eval,lev]
    have hb : bits a = tableBits a.lev a.d := by simp [bits,tableBits,hk,hl]
    exact (width_locate hu hlv hd pc hx hb).pre st (fun _ => rfl) (by decide)
  · rw [if_neg hl] at pc
    have hb : bits a = 0 := by simp [bits,hk,not_lt.mp hl]
    exact (width_zero hu pc hb).pre st (fun _ => rfl) (by decide)

theorem width_three {s : MachineState} {a : Args} (ok : a.ok = true)
    (nt : tip a = false) (h : JoinFields s a) (hp : s.pc = 0x3b94) (hk : a.k ≠ 2) :
    WidthRead s a 20 := by
  have st := symRun_sound iThreeRun iThree_at s hp (by trivial)
  have hu : JoinFields (iThreeRun.res.toState s) a := ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.tid,h.bid,h.fields,h.zero⟩
  have he : s.getReg .x11 = 3#64 ↔ a.k = 3 := by
    rw [h.k];exact height_is ok 3 (by decide)
  by_cases h3 : a.k = 3
  · have pc : (iThreeRun.res.toState s).pc = 0x3b9c := by
      simp only [Result.toState,SymState.toState_pc,iThreeRun.res,E.eval,CmpOp.eval,
        bne_iff_ne,ne_eq,he,h3,not_true_eq_false,if_false]
      rfl
    exact (width_deep ok hu pc h3).pre st (fun _ => rfl) le_rfl
  · have pc : (iThreeRun.res.toState s).pc = 0x3bcc := by
      simp only [Result.toState,SymState.toState_pc,iThreeRun.res,E.eval,CmpOp.eval,
        bne_iff_ne,ne_eq,he,if_pos h3]
      rfl
    have hb : bits a = tableBits a.lev a.d := by simp [bits,tableBits,hk,h3]
    exact (width_index hu (Args.layer ok) (bitDepth ok nt hk) pc hb).pre st (fun _ => rfl) (by decide)

theorem width_read {s : MachineState} {a : Args} (ok : a.ok = true)
    (nt : tip a = false) (h : Initial s a) : WidthRead s a 22 := by
  have hp : s.pc = 0x3b8c := by rw [h.pc,nt];rfl
  have st := symRun_sound iTwoRun iTwo_at s hp (by trivial)
  have hu : JoinFields (iTwoRun.res.toState s) a := ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.tid,h.bid,h.fields,h.zero⟩
  have he : s.getReg .x11 = 2#64 ↔ a.k = 2 := by
    rw [h.k];exact height_is ok 2 (by decide)
  by_cases h2 : a.k = 2
  · have pc : (iTwoRun.res.toState s).pc = 0x3bc4 := by
      simp only [Result.toState,SymState.toState_pc,iTwoRun.res,E.eval,CmpOp.eval,
        beq_iff_eq,he,if_pos h2]
      rfl
    exact (width_zero hu pc (by simp [bits,h2])).pre st (fun _ => rfl) (by decide)
  · have pc : (iTwoRun.res.toState s).pc = 0x3b94 := by
      simp only [Result.toState,SymState.toState_pc,iTwoRun.res,E.eval,CmpOp.eval,
        beq_iff_eq,he,if_neg h2]
      rfl
    exact (width_three ok nt hu pc h2).pre st (fun _ => rfl) le_rfl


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

/-- 7 instructions, 7 ordinary cycles. -/
def iMaskCode : List (BitVec 32) := [
  0xfff00793#32, 0x001ce737#32, 0xd5073703#32, 0x00a797b3#32, 0xfff7c793#32,
  0x00fbb423#32, 0x02068263#32]

shrincs_block iMaskRun := symRun {noAlias := true} iMaskCode 0x3bec#64 7

theorem iMask_at : CodeAt signImage 0x3bec#64 iMaskCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem mask_math {b : ℕ} (hb : b ≤ 19) :
    (18446744073709551615#64 <<< ((word b).toNat % 64)) ^^^ 18446744073709551615#64 =
      word (2^b-1) := by
  interval_cases b <;> decide

def masked (s : MachineState) := iMaskRun.res.toState s
def partialField (a : Args) (j : ℕ) := if j = 1 then 2^(bits a)-1 else initialField a j

structure MaskFields (s : MachineState) (a : Args) : Prop extends Common s a where
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  child : s.getReg .x18 = word (2*a.t)
  width : s.getReg .x10 = word (bits a)
  tid : s.getMem 1891672 = word a.tid
  bid : s.getMem 1891680 = word (a.bid+a.slots)
  zero : half s (seenAt a.t) = 0
  fields : ∀ j, 1 ≤ j → j < 14 → s.getMem (rowAddr a.t j) = word (partialField a j)

theorem mask_mem {s : MachineState} {a : Args} (ok : a.ok = true) (nt : tip a = false)
    (h : JoinFields s a) (hw : s.getReg .x10 = word (bits a)) (p : Word) :
    (masked s).getMem p =
      if p = rowAddr a.t 1 then word (2^(bits a)-1) else s.getMem p := by
  simp only [masked,Result.toState,SymState.toState_getMem,iMaskRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.row,hw,mask_math (width_bound ok nt)]
  rw [← row_offset a.t 1]
  rfl

theorem mask_steps {s : MachineState} {a : Args} (ok : a.ok = true) (nt : tip a = false)
    (h : JoinFields s a) (hp : s.pc = 0x3bec) (hw : s.getReg .x10 = word (bits a)) :
    Steps signImage s 7 7 (masked s) ∧
    (masked s).pc = (if a.d = 0 then 0x3c28 else 0x3c08) ∧
    (masked s).getReg .x14 = word a.lev ∧ MaskFields (masked s) a ∧ Alone s (masked s) a.t := by
  have ht := Args.tree ok
  have ho : iMaskRun.res.obligs s := by
    simp only [Result.obligs,iMaskRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    exact offset_valid ht 1 (by decide)
  have hm := mask_mem ok nt h hw
  have ha : Alone s (masked s) a.t := by
    intro p _ _ hj
    rw [hm,if_neg (hj 1 (by decide))]
  have hk := ha.keep ok
  refine ⟨symRun_sound iMaskRun iMask_at s hp ho,?_,?_,
    ⟨⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,hw,?_,?_,(ha.half_root ht ht).trans h.zero,?_⟩,ha⟩
  · have he : s.getReg .x13 = 0#64 ↔ a.d = 0 := by
      have hd := Args.depth ok
      rw [h.d,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
    simp only [masked,Result.toState,SymState.toState_pc,iMaskRun.res,E.eval,CmpOp.eval,
      beq_iff_eq,he]
    rfl
  · exact h.level
  · rw [hm,if_neg (row_above ht (j:=1) (by decide)).1.symm,h.tid]
  · rw [hm,if_neg (row_above ht (j:=1) (by decide)).2.symm,h.bid]
  · intro j hj hu
    rw [hm,partialField]
    by_cases he : j = 1
    · subst j;rw [if_pos rfl,if_pos rfl]
    · rw [if_neg (row_distinct ht ht hu (by decide) (Or.inr he)),
        if_neg he,h.fields j hj hu]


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

def limitAddr (l d : ℕ) : Word :=
  ((word d <<< 3) + 16773632#64 + (word l <<< 6)) + 18446744073709551608#64

theorem limit_valid {l d : ℕ} (hl : l < 4) (hd : d ≤ 8) (h : 1 ≤ d) :
    accessValid (limitAddr l d) 8 = true := by
  interval_cases l <;> interval_cases d <;> decide

theorem TablesOK.limit {s : MachineState} (h : TablesOK s) {l d : ℕ} (hl : l < 4)
    (hd : d ≤ 8) (hp : 1 ≤ d) (he : d+2 ≤ ht l) :
    s.getMem (limitAddr l d) = word ((ls.getD l []).getD (d-1) 1) := by
  rw [h _ (by interval_cases l <;> interval_cases d <;> decide)]
  interval_cases l <;> interval_cases d <;> first | decide +kernel | exact absurd he (by decide)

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

/-- 8 instructions, 8 ordinary cycles. -/
def iLimitCode : List (BitVec 32) := [
  0x00369793#32, 0x00671713#32, 0x00fff837#32, 0x20080813#32, 0x010787b3#32,
  0x00e78733#32, 0xff873783#32, 0x0280006f#32]

shrincs_block iLimitRun := symRun {noAlias := true} iLimitCode 0x3c08#64 8

theorem iLimit_at : CodeAt signImage 0x3c08#64 iLimitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def iRootCode : List (BitVec 32) := [
  0x00300813#32, 0x00100793#32, 0x01070e63#32]

shrincs_block iRootRun := symRun {noAlias := true} iRootCode 0x3c28#64 3

theorem iRoot_at : CodeAt signImage 0x3c28#64 iRootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def iOfferCode : List (BitVec 32) := [
  0x00371713#32, 0x00fff7b7#32, 0x09878793#32, 0x00f70733#32, 0x00873703#32,
  0x06470793#32]

shrincs_block iOfferRun := symRun {noAlias := true} iOfferCode 0x3c34#64 6

theorem iOffer_at : CodeAt signImage 0x3c34#64 iOfferCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem limit_load {s : MachineState} {a : Args} (h : MaskFields s a)
    (ok : a.ok = true) (nt : tip a = false) (hp : s.pc = if a.d = 0 then 0x3c28 else 0x3c08)
    (hx : s.getReg .x14 = word a.lev) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 10 ∧ u.pc = 0x3c4c ∧
      u.getReg .x15 = word (cap a) ∧ MaskFields u a ∧ ∀ p, u.getMem p = s.getMem p := by
  have hl := Args.layer ok
  have hd := join_depth ok nt
  by_cases he : a.d = 0
  · rw [if_pos he] at hp
    have st := symRun_sound iRootRun iRoot_at _ hp (by trivial)
    let v := iRootRun.res.toState s
    have pc : v.pc = if a.lev = 3 then 0x3c4c else 0x3c34 := by
      simp only [v,Result.toState,SymState.toState_pc,iRootRun.res,E.eval,CmpOp.eval,hx]
      interval_cases a.lev <;> decide
    by_cases ha : a.lev = 3
    · rw [if_pos ha] at pc
      refine ⟨_,_,st,by decide,pc,?_,
        ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.width,h.tid,h.bid,h.zero,h.fields⟩,
        fun _ => rfl⟩
      rw [cap,if_pos he,ha,if_neg (by decide)];rfl
    · rw [if_neg ha] at pc
      have hv : v.getReg .x14 = word a.lev := hx
      have hl' : a.lev < 3 := by omega
      have ho : iOfferRun.res.obligs v := by
        simp only [Result.obligs,iOfferRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hv]
        interval_cases a.lev <;> decide
      have ss := symRun_sound iOfferRun iOffer_at _ pc ho
      refine ⟨_,_,st.trans ss,by decide,rfl,?_,
        ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.width,h.tid,h.bid,h.zero,h.fields⟩,
        fun _ => rfl⟩
      rw [cap,if_pos he,if_pos hl']
      simp only [Result.toState,SymState.toState_getReg,iOfferRun.res,RegFile.get,E.eval,hv]
      change v.getMem ((word a.lev <<< 3) + 16773280#64) + 100#64 = _
      rw [add_comm (word a.lev <<< 3)]
      exact h.tables.offer hl'
  · rw [if_neg he] at hp
    have ho : iLimitRun.res.obligs s := by
      simp only [Result.obligs,iLimitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.d,hx]
      exact limit_valid hl hd (by omega)
    have st := symRun_sound iLimitRun iLimit_at _ hp ho
    refine ⟨_,_,st,by decide,rfl,?_,
      ⟨⟨h.sp,h.level,h.tables⟩,h.t,h.row,h.k,h.i,h.d,h.child,h.width,h.tid,h.bid,h.zero,h.fields⟩,
      fun _ => rfl⟩
    simp only [Result.toState,SymState.toState_getReg,iLimitRun.res,RegFile.get,E.eval,hx,h.d]
    change s.getMem (limitAddr a.lev a.d) = _
    have bound : a.d+2 ≤ ht a.lev := by
      have := ok_iff.mp ok
      have ne : a.k ≠ 1 := by intro e;simp [tip,e] at nt
      omega
    rw [h.tables.limit hl hd (by omega) bound,cap,if_neg he]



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

/-- 3 instructions, 3 ordinary cycles. -/
def iStoreCode : List (BitVec 32) := [
  0x00a00713#32, 0x00fbb023#32, 0x00e56463#32]

shrincs_block iStoreRun := symRun {noAlias := true} iStoreCode 0x3c4c#64 3

theorem iStore_at : CodeAt signImage 0x3c4c#64 iStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def iMaxCode : List (BitVec 32) := [
  0x00a00513#32]

shrincs_block iMaxRun := symRun {noAlias := true} iMaxCode 0x3c58#64 1

theorem iMax_at : CodeAt signImage 0x3c58#64 iMaxCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def branchField (a : Args) (j : ℕ) := if j = 0 then cap a else partialField a j
def branchFields (s : MachineState) (a : Args) :=
  ∀ j, j < 14 → s.getMem (rowAddr a.t j) = word (branchField a j)

structure Branch (s : MachineState) (a : Args) : Prop extends Common s a where
  pc : s.pc = 0x3c5c
  t : s.getReg .x9 = word a.t
  row : s.getReg .x23 = rowAddr a.t 0
  k : s.getReg .x11 = word a.k
  i : s.getReg .x12 = word a.i
  d : s.getReg .x13 = word a.d
  child : s.getReg .x18 = word (2*a.t)
  width : s.getReg .x10 = word (min (bits a) 10)
  tid : s.getMem 1891672 = word a.tid
  bid : s.getMem 1891680 = word (a.bid+a.slots)
  zero : half s (seenAt a.t) = 0
  fields : branchFields s a

def withLimit (s : MachineState) := iStoreRun.res.toState s

theorem limit_mem {s : MachineState} {a : Args} (h : MaskFields s a)
    (hl : s.getReg .x15 = word (cap a)) (p : Word) :
    (withLimit s).getMem p = if p = rowAddr a.t 0 then word (cap a) else s.getMem p := by
  simp only [withLimit,Result.toState,SymState.toState_getMem,iStoreRun.res,
    memEval,Addr.eval,E.eval,h.row,hl,show 0#64 = (0:Word) by rfl,add_zero]

theorem store_limit {s : MachineState} {a : Args} (ok : a.ok = true) (nt : tip a = false)
    (h : MaskFields s a) (hp : s.pc = 0x3c4c) (hl : s.getReg .x15 = word (cap a)) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 4 ∧ Branch u a ∧ Alone s u a.t := by
  have ht := Args.tree ok
  have ho : iStoreRun.res.obligs s := by
    simp only [Result.obligs,iStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    exact offset_valid ht 0 (by decide)
  have st := symRun_sound iStoreRun iStore_at _ hp ho
  have hm := limit_mem h hl
  have ha : Alone s (withLimit s) a.t := by
    intro p _ _ hj
    rw [hm,if_neg (hj 0 (by decide))]
  have hk := ha.keep ok
  have hf : branchFields (withLimit s) a := by
    intro j hj
    rw [hm,branchField]
    by_cases he : j = 0
    · subst j;rw [if_pos rfl,if_pos rfl]
    · rw [if_neg (row_distinct ht ht hj (by decide) (Or.inr he)),if_neg he,h.fields _ (by omega) hj]
  have tid : (withLimit s).getMem 1891672 = word a.tid := by
    rw [hm,if_neg (row_above ht (j:=0) (by decide)).1.symm,h.tid]
  have bid : (withLimit s).getMem 1891680 = word (a.bid+a.slots) := by
    rw [hm,if_neg (row_above ht (j:=0) (by decide)).2.symm,h.bid]
  have pc : (withLimit s).pc = if bits a < 10 then 0x3c5c else 0x3c58 := by
    have he : BitVec.ult (word (bits a)) 10#64 = true ↔ bits a < 10 := by
      have := width_bound ok nt
      rw [BitVec.ult_iff_toNat_lt,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    simp only [withLimit,Result.toState,SymState.toState_pc,iStoreRun.res,E.eval,
      CmpOp.eval,h.width,he]
    rfl
  by_cases hb : bits a < 10
  · rw [if_pos hb] at pc
    refine ⟨_,_,st,by decide,⟨⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,pc,
      h.t,h.row,h.k,h.i,h.d,h.child,?_,tid,bid,(ha.half_root ht ht).trans h.zero,hf⟩,ha⟩
    rw [min_eq_left hb.le];exact h.width
  · rw [if_neg hb] at pc
    have ss := symRun_sound iMaxRun iMax_at _ pc (by trivial)
    refine ⟨_,_,st.trans ss,by decide,⟨⟨h.sp,hk.level.trans h.level,hk.tables h.tables⟩,
      rfl,h.t,h.row,h.k,h.i,h.d,h.child,?_,tid,bid,(ha.half_root ht ht).trans h.zero,fun j hj => hf j hj⟩,
      fun p ht hb hj => ha p ht hb hj⟩
    rw [min_eq_right (not_lt.mp hb)];rfl

theorem branch_start {s : MachineState} {a : Args} (ok : a.ok = true)
    (nt : tip a = false) (hs : CoreStart s a) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 91 ∧ Branch u a ∧ RowsExcept s u a.t ∧ Keeps s u a.lev (a.d+1) := by
  obtain ⟨t,j,h1,hj,ht,ha,hkeep⟩ := header_start ok hs
  obtain ⟨v,k,h2,hk,hp,hw,hv,he⟩ := width_read ok nt ht
  obtain ⟨h3,pc,hx,hh,hb⟩ := mask_steps ok nt hv hp hw
  obtain ⟨w,m,h4,hm,pw,hl,hu,hf⟩ := limit_load hh ok nt pc hx
  obtain ⟨u,n,h5,hn,hr,hc⟩ := store_limit ok nt hu pw hl
  have frame : Alone t u a.t := by
    intro p a1 a2 a3
    rw [hc p a1 a2 a3,hf,hb p a1 a2 a3,he]
  exact ⟨_,_,h1.trans (h2.trans (h3.trans (h4.trans h5))),by omega,hr,
    ha.trans (frame.rest (Args.tree ok)),hkeep.trans (frame.keep ok)⟩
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

/-- 12 instructions, 12 ordinary cycles. -/
def iLeftCode : List (BitVec 32) := [
  0x00100713#32, 0x00a719b3#32, 0xfff58a13#32, 0x00161a93#32, 0x00168b13#32,
  0x00090513#32, 0x000a0593#32, 0x000a8613#32, 0x000b0693#32, 0x00098713#32,
  0x00000097#32, 0xdac080e7#32]

shrincs_block iLeftRun := symRun {noAlias := true} iLeftCode 0x3c5c#64 12

theorem iLeft_at : CodeAt signImage 0x3c5c#64 iLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def iRightCode : List (BitVec 32) := [
  0x00190513#32, 0x001a8613#32, 0x000a0593#32, 0x000b0693#32, 0x00098713#32,
  0x00000097#32, 0xd90080e7#32]

shrincs_block iRightRun := symRun {noAlias := true} iRightCode 0x3c8c#64 7

theorem iRight_at : CodeAt signImage 0x3c8c#64 iRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem word_double (i : ℕ) : word i <<< 1 = word (2*i) := by
  rw [BitVec.toNat_eq,word,word,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem word_prev {i : ℕ} (hi : 1 ≤ i) :
    word i + 18446744073709551615#64 = word (i-1) := by
  rw [BitVec.toNat_eq,word,word,BitVec.toNat_add,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem word_next (i : ℕ) : word i + 1#64 = word (i+1) := by
  rw [word,word,show 1#64 = BitVec.ofNat 64 1 by rfl,bv_ofNat_add]

theorem word_fan (b : ℕ) :
    1#64 <<< ((word (min b 10)).toNat % 64) = word (fan b) := by
  have h : min b 10 ≤ 10 := Nat.min_le_right _ _
  unfold fan
  generalize min b 10 = k at h ⊢
  interval_cases k <;> decide

structure Context (s : MachineState) (a : Args) : Prop where
  t : s.getReg .x9 = word a.t
  slots : s.getReg .x19 = word (fan (bits a))
  tree : s.getReg .x18 = word (2*a.t)
  height : s.getReg .x20 = word (a.k-1)
  index : s.getReg .x21 = word (2*a.i)
  depth : s.getReg .x22 = word (a.d+1)
  row : s.getReg .x23 = rowAddr a.t 0

theorem Context.after {s u : MachineState} {a : Args} (h : Context s a)
    (hr : Preserved s u) : Context u a :=
  ⟨(hr _ (by decide)).trans h.t,(hr _ (by decide)).trans h.slots,
    (hr _ (by decide)).trans h.tree,(hr _ (by decide)).trans h.height,
    (hr _ (by decide)).trans h.index,(hr _ (by decide)).trans h.depth,
    (hr _ (by decide)).trans h.row⟩

def callL (s : MachineState) := iLeftRun.res.toState s
def callR (s : MachineState) := iRightRun.res.toState s

theorem left_call {s : MachineState} {a : Args} (ok : a.ok = true) (h : Branch s a) :
    Steps signImage s 12 12 (callL s) ∧ Input (callL s) (left a (bits a)) ∧
    Context (callL s) a := by
  have hk := (ok_iff.mp ok).2.2.1
  have hc : Context (callL s) a := by
    refine ⟨h.t,?_,h.child,?_,?_,?_,h.row⟩
    all_goals simp only [callL,Result.toState,SymState.toState_getReg,iLeftRun.res,
      RegFile.get,E.eval,BinOp.eval,h.width,h.k,h.i,h.d]
    · exact word_fan _
    · exact word_prev hk
    · exact word_double _
    · exact word_next _
  refine ⟨symRun_sound iLeftRun iLeft_at s h.pc (by trivial),
    ⟨rfl,h.sp,Or.inr (Or.inl rfl),h.child,?_,?_,?_,?_,h.level,h.tid,h.bid,h.tables⟩,hc⟩
  all_goals simp only [callL,Result.toState,SymState.toState_getReg,iLeftRun.res,
    RegFile.get,E.eval,BinOp.eval,h.width,h.k,h.i,h.d]
  · exact word_prev hk
  · exact word_double _
  · exact word_next _
  · exact word_fan _

theorem left_id {a : Args} (ok : a.ok = true) (l : Tr) (b : ℕ) :
    nextId l (left a b) = a.tid + values l := by
  have ht := (ok_iff.mp ok).1
  rw [nextId,if_neg (by simp only [left];omega)]
  rfl

theorem right_call {s u : MachineState} {a : Args} {l : Tr}
    (ok : a.ok = true) (h : Branch s a) (hc : Context (callL s) a)
    (hu : Output (callL s) u l (left a (bits a))) :
    Steps signImage u 7 7 (callR u) ∧ Input (callR u) (right a (bits a) l) ∧
    Context (callR u) a := by
  have hp : u.pc = 0x3c8c := hu.pc
  have hh := hc.after hu.regs
  have hr : Context (callR u) a :=
    ⟨hh.t,hh.slots,hh.tree,hh.height,hh.index,hh.depth,hh.row⟩
  refine ⟨symRun_sound iRightRun iRight_at u hp (by trivial),
    ⟨rfl,hu.sp,Or.inr (Or.inr rfl),?_,hh.height,?_,hh.depth,hh.slots,
      hu.keep.level.trans h.level,?_,?_,hu.keep.tables h.tables⟩,hr⟩
  · simp only [callR,Result.toState,SymState.toState_getReg,iRightRun.res,RegFile.get,
      E.eval,BinOp.eval,hh.tree]
    exact word_next _
  · simp only [callR,Result.toState,SymState.toState_getReg,iRightRun.res,RegFile.get,
      E.eval,BinOp.eval,hh.index]
    exact word_next _
  · exact hu.tid.trans (congrArg word (left_id ok _ _))
  · exact hu.bid

def joined (a : Args) (l r : Tr) := Tr.join (bits a) (cap a) l r

theorem right_id {a : Args} (ok : a.ok = true) (l r : Tr) :
    nextId r (right a (bits a) l) = before (joined a l r) a := by
  have ht := (ok_iff.mp ok).1
  rw [nextId,if_neg (by simp only [right];omega)]
  simp only [right,before,joined,values,Tr.cap]
  omega

theorem right_bucket (a : Args) (l r : Tr) :
    nextBucket r (right a (bits a) l) = nextBucket (joined a l r) a := by
  simp only [nextBucket,right,joined,buckets,Nat.add_assoc]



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
structure Children (s u : MachineState) (a : Args) (l r : Tr) : Prop where
  pc : u.pc = 0x3ca8
  sp : u.getReg .x2 = spAt a.lev (a.d+1)
  ctx : Context u a
  tid : u.getMem 1891672 = word (before (joined a l r) a)
  bid : u.getMem 1891680 = word (nextBucket (joined a l r) a)
  zero : half u (seenAt a.t) = 0
  fields : branchFields u a
  lforest : Forest u l (left a (bits a))
  rforest : Forest u r (right a (bits a) l)
  rest : RowsExcept s u a.t
  keep : Keeps s u a.lev (a.d+1)

theorem children {s : MachineState} {a : Args} {l r : Tr}
    (ok : a.ok = true) (h : Branch s a) (ol : layout l (left a (bits a)) = true)
    (hl : Run l (left a (bits a))) (hr : Run r (right a (bits a) l)) :
    ∃ v k, Steps signImage s k k v ∧ k ≤ 19+170*KeyRoot.Search.Init.rows l+170*KeyRoot.Search.Init.rows r ∧ Children s v a l r := by
  obtain ⟨s1,li,lc⟩ := left_call ok h
  obtain ⟨u,k,s2,hk,hu⟩ := hl _ li
  obtain ⟨s3,ri,rc⟩ := right_call ok h lc hu
  obtain ⟨v,m,s4,hm,hv⟩ := hr _ ri
  have ht := Args.tree ok
  have ht1 := (ok_iff.mp ok).1
  have keepL : RowsSame (callL s) u a.t :=
    hu.rest a.t ht (fun he => by have hx : 2*a.t ≤ a.t := he.le;omega)
  have keepR : RowsSame (callR u) v a.t :=
    hv.rest a.t ht (fun he => by have hx : 2*a.t+1 ≤ a.t := he.le;omega)
  have f : Forest (callR u) l (left a (bits a)) := hu.forest.same (fun _ => rfl)
  refine ⟨_,_,s1.trans (s2.trans (s3.trans s4)),by omega,hv.pc,hv.sp,rc.after hv.regs,
    hv.tid.trans (congrArg word (right_id ok l r)),
    hv.bid.trans (congrArg word (right_bucket a l r)),keepR.2.trans (keepL.2.trans h.zero),?_,f.sibling ok ol hv.rest,hv.forest,?_,?_⟩
  · intro j hj
    exact (keepR.1 _ hj).trans ((keepL.1 _ hj).trans (h.fields j hj))
  · intro t ht hn
    have hl' : ¬ Below (left a (bits a)).t t := fun he => hn (he.parent (Or.inl rfl))
    have hr' : ¬ Below (right a (bits a) l).t t := fun he => hn (he.parent (Or.inr rfl))
    have leftSame := hu.rest _ ht hl'
    have rightSame := hv.rest _ ht hr'
    exact ⟨fun j hj => (rightSame.1 j hj).trans (leftSame.1 j hj),rightSame.2.trans leftSame.2⟩
  · intro p hp
    exact (hv.keep p hp).trans (hu.keep p hp)

theorem fields_match {a : Args} {l r : Tr} {j : ℕ} (hj : j < 14) (hn : j ≠ 5 ∨ a.t = 1) :
    branchField a j = header (joined a l r) a j := by
  by_cases h : j = 5
  · subst j
    rw [header,base,if_pos (hn.resolve_left (not_not.mpr rfl))]
    rfl
  · interval_cases j <;> first | rfl | omega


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

/-- 2 instructions, 2 ordinary cycles. -/
def iLastCode : List (BitVec 32) := [
  0x00100513#32, 0xe8a49ce3#32]

shrincs_block iLastRun := symRun {noAlias := true} iLastCode 0x3ca8#64 2

theorem iLast_at : CodeAt signImage 0x3ca8#64 iLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def iEndCode : List (BitVec 32) := [
  0xeb1ff06f#32]

shrincs_block iEndRun := symRun {noAlias := true} iEndCode 0x3cb0#64 1

theorem iEnd_at : CodeAt signImage 0x3cb0#64 iEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def lastTest (s : MachineState) := iLastRun.res.toState s
def lastRoot (s : MachineState) := iEndRun.res.toState (lastTest s)

theorem finish_root {s u : MachineState} {a : Args} {l r : Tr} (h : Children s u a l r)
    (ht : a.t = 1) :
    Steps signImage u 3 3 (lastRoot u) ∧ CoreEnd s (lastRoot u) (joined a l r) a := by
  have st := symRun_sound iLastRun iLast_at u h.pc (by trivial)
  have hp : (lastTest u).pc = 0x3cb0 := by
    simp only [lastTest,Result.toState,SymState.toState_pc,iLastRun.res,E.eval,
      h.ctx.t,ht]
    decide
  have ss := symRun_sound iEndRun iEnd_at _ hp (by trivial)
  refine ⟨st.trans ss,rfl,h.sp,?_,h.bid,?_,fun v hv hn => ⟨fun j hj => (h.rest v hv hn).1 j hj,(h.rest v hv hn).2⟩,
    fun p hp => h.keep p hp⟩
  · rw [nextId,if_pos ht];exact h.tid
  · refine Forest.same (s:=u) (u:=lastRoot u) ?_ (fun _ => rfl)
    rw [joined,Forest]
    refine ⟨⟨?_,h.zero⟩,h.lforest,h.rforest⟩
    intro j hj
    exact (h.fields j hj).trans (congrArg word (fields_match hj (Or.inr ht)))


theorem finish_other {s u : MachineState} {a : Args} {l r : Tr} (ok : a.ok = true)
    (ol : layout l (left a (bits a)) = true) (or' : layout r (right a (bits a) l) = true)
    (h : Children s u a l r) (ht : a.t ≠ 1) :
    Steps signImage u 9 9 (countedRow (lastTest u)) ∧
    CoreEnd s (countedRow (lastTest u)) (joined a l r) a := by
  have st := symRun_sound iLastRun iLast_at u h.pc (by trivial)
  have h1 := (ok_iff.mp ok).1
  have h2 := Args.tree ok
  have hp : (lastTest u).pc = 0x3b44 := by
    have ne : u.getReg .x9 ≠ 1#64 := by
      rw [h.ctx.t,word,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    simp only [lastTest,Result.toState,SymState.toState_pc,iLastRun.res,E.eval,
      CmpOp.eval,bne_iff_ne,if_pos ne]
    rfl
  have pre : PreCount (lastTest u) (joined a l r) a := by
    refine ⟨hp,h.sp,h.ctx.row,h.tid,h.bid,?_,h.zero⟩
    intro j hj hn
    exact (h.fields j hj).trans (congrArg word (fields_match hj (Or.inl hn)))
  obtain ⟨se,pc,sp,tid,bid,row,ha⟩ := count_row pre ok ht
  refine ⟨st.trans se,pc,sp,tid,bid,?_,?_,?_⟩
  · rw [joined,Forest]
    refine ⟨row,h.lforest.move ol ?_,h.rforest.move or' ?_⟩
    · intro v hv hn
      have he : 2*a.t ≤ v := hn.le
      exact ha.rows h2 hv (by omega)
    · intro v hv hn
      have he : 2*a.t+1 ≤ v := hn.le
      exact ha.rows h2 hv (by omega)
  · intro v hv hn
    have r := ha.rest h2 v hv hn
    exact ⟨fun j hj => (r.1 j hj).trans ((h.rest v hv hn).1 j hj),r.2.trans (h.rest v hv hn).2⟩
  · intro p hp
    exact (ha.keep ok p hp).trans (h.keep p hp)

theorem run_join {a : Args} {l r : Tr} (ok : a.ok = true) (nt : tip a = false)
    (ol : layout l (left a (bits a)) = true) (or' : layout r (right a (bits a) l) = true)
    (hl : Run l (left a (bits a))) (hr : Run r (right a (bits a) l)) :
    Run (joined a l r) a := by
  apply run_of_core ok
  intro s hs
  obtain ⟨u,j,h1,hj,hu,ha,hkeep⟩ := branch_start ok nt hs
  obtain ⟨v,k,h2,hk,hv⟩ := children ok hu ol hl hr
  have hf : ∃ w n, Steps signImage v n n w ∧ n ≤ 9 ∧ CoreEnd u w (joined a l r) a := by
    by_cases ht : a.t = 1
    · obtain ⟨st,h⟩ := finish_root hv ht
      exact ⟨_,_,st,by decide,h⟩
    · obtain ⟨st,h⟩ := finish_other ok ol or' hv ht
      exact ⟨_,_,st,le_rfl,h⟩
  obtain ⟨w,n,h3,hn,hw⟩ := hf
  refine ⟨_,_,h1.trans (h2.trans h3),?_,hw.pc,hw.sp,hw.tid,hw.bid,hw.forest,ha.trans hw.rest,
    hkeep.trans hw.keep⟩
  rw [joined,KeyRoot.Search.Init.rows];omega

theorem run {a : Args} {tr : Tr} (h : layout tr a = true) : Run tr a := by
  induction tr generalizing a with
  | tip n => exact run_tip h
  | join b n l r il ir =>
    obtain ⟨ok,nt,rfl,rfl,ol,orr⟩ := layout_join.mp h
    exact run_join ok nt ol orr (il ol) (ir orr)


/-- All four layers use the same allocator. The bound includes the final register restore. -/
theorem initTree {l : ℕ} (hl : l < 4) (s : MachineState) (hs : Input s (root l)) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 173910 ∧ Output s u (treeShape l) (root l) := by
  obtain ⟨layoutOK,leaves,_,_⟩ := all_layouts l hl
  obtain ⟨u,k,st,hk,hu⟩ := run layoutOK _ hs
  exact ⟨u,k,st,by omega,hu⟩
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## The two entry cases of fillM -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}

def Answer (ix base l tr k i : ℕ) (es : List Search.Replay.Entry) (t : Tree)
    (f : MachineState) (z : Bool × Half) : Prop :=
  match z.1,z.2.q with
  | true,(a,b)::_ => CanInsert f ix base l tr k i es t a b
  | _,_ => Stalled f ix base es

theorem Ended.response {Q : Output} {z : Bool × Half} {r : ℕ}
    (endp : Ended v (sp+80) Q f z r)
    (post : Answer ix base l tr k i es t f z) :
    FillResponse v sp ix base l tr k i es t f z :=
  ⟨endp.pc,endp.regs,fun q hi => endp.keep q (by omega),post⟩

theorem Driver.drive (D : Driver v (sp+80) ix b nl nr)
    (call : SignerMore.FillCall s v sp ix)
    (no : h.q = []) (cur : v.getMem (field ix 8) = 0)
    (cnt : v.getMem (field ix 6) = countOf h)
    (inv : ∀ u, Search.Stable v u (sp+88) (sp+192) → D.live n h u)
    (post : ∀ f z r, D.out f z r → Answer ix base l tr k i es t f z) :
    Within signImage v (fillM b nl nr n h) (36 + D.amount n h)
      (FillResponse v sp ix base l tr k i es t) := by
  have := D.hi
  obtain ⟨u,steps,loop,stable⟩ := (requestMore call (by omega)).empty cur
  rw [cnt] at loop
  have active : Active v u (sp+80) ix h :=
    ⟨loop,no,fun q high => stable q (.inr high)⟩
  have run := D.run (inv u stable) active
  exact Within.prefix_steps steps (run.finish fun _ _ _ r =>
    r.response (post _ _ _ r.post)) le_rfl le_rfl

/-- A reference to the logical front of the cursor. The parity-dependent
order agrees with that of the next pair returned by the ideal queue. -/
structure Pending (v : MachineState) (ix base l tr k i : ℕ)
    (es : List Search.Replay.Entry) (t : Tree) (a b : VT) (p : SignerMore.Pair) : Prop where
  material : Material v ix base es.length l tr k i t p
  off : v.getMem (field ix 9) = addr p.x
  cur : v.getMem (field ix 8) = addr p.y
  left : (orient (v.getMem (field ix 6)) p).left = a.val
  right : (orient (v.getMem (field ix 6)) p).right = b.val

theorem Pending.solve {a d : VT} {p : SignerMore.Pair} {qs : List (VT × VT)}
    (ref : Pending v ix base l tr k i es t a d p)
    (call : SignerMore.FillCall s v sp ix) (q : h.q = (a,d)::qs) :
    Within signImage v (fillM b nl nr n h) 57 (FillResponse v sp ix base l tr k i es t) := by
  obtain ⟨f,c,st,le,filled,_⟩ := deliver call ref.material ref.off ref.cur
  obtain ⟨pc,regs,above,avail⟩ := filled
  rw [fillReady (by rw [q];simp)]
  refine Within.prefix_steps st (Within.ret _ ⟨pc,regs,above,?_⟩) le le
  simp only [q]
  unfold CanInsert
  rw [←ref.left,←ref.right]
  exact ⟨_,_,avail⟩
/-! ## Amortized costs of recursive more and fill

One successful more decreases the local capacity by one. One terminal
attempt is also available per tree. In either case its cost includes 94
cycles for its caller, 1711 in more and 73 in fill. Unused capacity in
both child subtrees is retained on every successful result.
-/
def reserve : Tr → St → ℕ
  | .tip n,.tip vs => (n - vs.length + 1) * 1878
  | .join _ n lt rt,.join es x y _ _ _ =>
      (n - es.length + 1) * 1878 + reserve lt x + reserve rt y
  | _,_ => 1878

def rate (tr : Tr) (st : St) := reserve tr st - 94

def both (lt rt : Tr) (h : Half) := reserve lt h.l + reserve rt h.r

def amount (lt rt : Tr) : Limit := fun _ h => 37 + both lt rt h

def carry (tr : Tr) (z : Option VT × St) := if z.1.isSome then reserve tr z.2 else 0

def enough (lt rt : Tr) (z : Bool × Half) (r : ℕ) := z.1 = true → both lt rt z.2 ≤ r

theorem reserveMin (tr : Tr) (st : St) : 1878 ≤ reserve tr st := by
  cases tr <;> cases st <;> simp only [reserve] <;> omega

theorem rateMin (tr : Tr) (st : St) : 1784 ≤ rate tr st := by
  have := reserveMin tr st;rw [rate];omega

theorem rateExact (tr : Tr) (st : St) : rate tr st + 94 = reserve tr st := by
  have := reserveMin tr st;rw [rate];omega

theorem tipCredit {n : ℕ} {vs : List Node} (yes : vs.length < n) (a : Node) :
    1709 + carry (.tip n) (tipOut vs a) ≤ rate (.tip n) (.tip vs) := by
  simp only [tipOut,carry,rate,reserve,List.length_append,List.length_cons,List.length_nil]
  split <;> simp <;> omega

variable {lt rt : Tr}

def held (n : ℕ) (es : List Search.Replay.Entry) := (n-es.length)*1878

theorem joinCredit (lt rt : Tr) (n b : ℕ) (es : List Search.Replay.Entry) (h : Half) :
    19 + (73 + both lt rt h + (1692 + held n es)) =
    rate (.join b n lt rt) (waiting es h) := by
  rw [rate,waiting,reserve,both,held];omega

theorem joinCarry {a d : VT} {qs : List (VT × VT)} {x : Node} {r : ℕ}
    (yes : es.length < n) (cost : both lt rt h ≤ r) :
    carry (.join b n lt rt) (joinOut es h a d qs x) ≤ held n es + r := by
  simp only [joinOut,carry,reserve,held,both,List.length_append,List.length_cons,List.length_nil] at *
  split <;> simp;omega

theorem leftBudget (lt rt : Tr) (n : ℕ) (h : Half) :
    rate lt h.l + (89 + 37 + reserve rt h.r) = amount lt rt n h - 5 := by
  have := rateExact lt h.l;rw [amount,both];omega

theorem rightBudget (lt rt : Tr) (n : ℕ) (h : Half) :
    rate rt h.r + (89 + 37 + reserve lt h.l) = amount lt rt n h - 5 := by
  have := rateExact rt h.r;rw [amount,both];omega

theorem reserved {α : Type} {p : OracleComp HashSpec α}
    {P : MachineState → α → Prop} {Q : MachineState → α → ℕ → Prop} {d e : ℕ}
    (run : Within signImage s p d P) (le : d ≤ e)
    (charge : ∀ u x, P u x → ∃ r, Q u x r ∧ d+r ≤ e) :
    Reserves signImage s p e Q := by
  refine SimRun.conseq run le ?_
  rintro u x c ⟨post,hc⟩ hs
  obtain ⟨r,proof,fee⟩ := charge u x post
  exact ⟨r,proof,by omega,by omega⟩

theorem plusReserve {α : Type} {p : OracleComp HashSpec α}
    {P Q : MachineState → α → ℕ → Prop} {d e : ℕ}
    (run : Reserves signImage s p d P)
    (charge : ∀ u x r, P u x r → Q u x (r+e)) :
    Reserves signImage s p (d+e) Q :=
  run.spend (by omega) (fun _ _ _ h => ⟨_,charge _ _ _ h,by omega⟩)

def total : Tr → ℕ
  | .tip n => (n+1)*1878
  | .join _ n lt rt => (n+1)*1878 + total lt + total rt

theorem reserveStart (tr : Tr) : reserve tr (St.init tr) = total tr := by
  induction tr with
  | tip n => simp [reserve,St.init,total]
  | join b n lt rt il ir => simp [reserve,St.init,total,il,ir]

theorem total_eq (tr : Tr) :
    total tr = 939*Search.Init.values tr + 1878*Search.Init.rows tr := by
  induction tr with
  | tip n => rw [total,Search.Init.values,Search.Init.rows];omega
  | join b n lt rt il ir =>
    rw [total,Search.Init.values,Search.Init.rows,il,ir];omega

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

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

/-- 15 instructions, 15 ordinary cycles. -/
def qSaveCode : List (BitVec 32) := [
  0xf2010113#32, 0x0c113c23#32, 0x0c813823#32, 0x0c913423#32, 0x0d213023#32,
  0x0b313c23#32, 0x0b413823#32, 0x0b513423#32, 0x0b613023#32, 0x09713c23#32,
  0x09813823#32, 0x09913423#32, 0x09a13023#32, 0x07b13c23#32, 0x0e010413#32]

shrincs_block qSaveRun := symRun {noAlias := true} qSaveCode 0x2610#64 15

theorem qSave_at : CodeAt signImage 0x2610#64 qSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- The caller of the lower three searches has a 384-byte attempt frame. -/
def callerSP (l : ℕ) := spAt l 0 + 224#64
def searchSlot (l j : ℕ) := saveAddr l 0 j

structure Entry (s : MachineState) (l : ℕ) : Prop where
  pc : s.pc = 0x2610
  sp : s.getReg .x2 = callerSP l
  arg : s.getReg .x10 = word l
  tables : TablesOK s

def savedReg : ℕ → Reg
  | 15 => .x27 | 16 => .x26 | 17 => .x25 | 18 => .x24 | 19 => .x23 | 20 => .x22 | 21 => .x21 | 22 => .x20 | 23 => .x19 | 24 => .x18 | 25 => .x9 | 26 => .x8 | _ => .x1
def Saved (s u : MachineState) (l : ℕ) :=
  ∀ j, 15 ≤ j → j ≤ 27 → u.getMem (searchSlot l j) = s.getReg (savedReg j)
def savedState (s : MachineState) := qSaveRun.res.toState s

theorem frame_nat (l : ℕ) {j : ℕ} (hj : j ≤ 28) :
    (searchSlot l j).toNat = stackAt l 0 + 8*j := by
  unfold searchSlot saveAddr spAt word stackAt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  split <;> omega

theorem saved_steps {s : MachineState} {l : ℕ} (h : Entry s l) :
    Steps signImage s 15 15 (savedState s) ∧ (savedState s).getReg .x2 = spAt l 0 ∧
    (savedState s).getReg .x8 = callerSP l := by
  refine ⟨symRun_sound qSaveRun qSave_at s h.pc ?_,?_,?_⟩
  · simp only [Result.obligs,qSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp,callerSP,spAt,stackAt]
    split <;> decide
  · simp only [savedState,Result.toState,SymState.toState_getReg,qSaveRun.res,RegFile.get,
      E.eval,BinOp.eval,h.sp,callerSP,spAt,stackAt]
    split <;> decide
  · simp only [savedState,Result.toState,SymState.toState_getReg,qSaveRun.res,RegFile.get,
      E.eval,h.sp]

def savedMem (s : MachineState) (l : ℕ) (p : Word) :=
  if p = searchSlot l 15 then s.getReg .x27 else
  if p = searchSlot l 16 then s.getReg .x26 else
  if p = searchSlot l 17 then s.getReg .x25 else
  if p = searchSlot l 18 then s.getReg .x24 else
  if p = searchSlot l 19 then s.getReg .x23 else
  if p = searchSlot l 20 then s.getReg .x22 else
  if p = searchSlot l 21 then s.getReg .x21 else
  if p = searchSlot l 22 then s.getReg .x20 else
  if p = searchSlot l 23 then s.getReg .x19 else
  if p = searchSlot l 24 then s.getReg .x18 else
  if p = searchSlot l 25 then s.getReg .x9 else
  if p = searchSlot l 26 then s.getReg .x8 else
  if p = searchSlot l 27 then s.getReg .x1 else s.getMem p

theorem saved_mem {s : MachineState} {l : ℕ} (h : Entry s l) (p : Word) :
    (savedState s).getMem p = savedMem s l p := by
  simp only [savedState,Result.toState,SymState.toState_getMem,qSaveRun.res,memEval,Addr.eval,E.eval,h.sp,savedMem]
  by_cases h3 : l = 3
  · subst l;rfl
  · have hs : callerSP l = 16769088 := by unfold callerSP spAt stackAt;rw [if_neg h3];rfl
    have ha (j : ℕ) : searchSlot l j = 16768864#64 + word (8*j) := by
      unfold searchSlot saveAddr spAt stackAt;rw [if_neg h3];rfl
    simp only [ha,hs]
    rfl

theorem saved_out {s : MachineState} {l : ℕ} (h : Entry s l) (p : Word)
    (hp : p.toNat < stackAt l 0 + 120 ∨ stackAt l 0 + 224 ≤ p.toNat) :
    (savedState s).getMem p = s.getMem p := by
  have e (j : ℕ) (hj : 15 ≤ j) (hk : j ≤ 27) : p ≠ searchSlot l j := by
    intro eq
    rw [eq,frame_nat l (by omega)] at hp
    omega
  rw [saved_mem h,savedMem]
  repeat' rw [if_neg (e _ (by decide) (by decide))]

theorem saved_ok {s : MachineState} {l : ℕ} (h : Entry s l) : Saved s (savedState s) l := by
  intro j hj hk
  rw [saved_mem h,savedMem]
  have he (k : ℕ) (hle : k ≤ 27) : searchSlot l j = searchSlot l k ↔ j = k := by
    rw [BitVec.toNat_eq,frame_nat l (by omega),frame_nat l (by omega)]
    omega
  simp only [he 15 (by decide),
    he 16 (by decide),
    he 17 (by decide),
    he 18 (by decide),
    he 19 (by decide),
    he 20 (by decide),
    he 21 (by decide),
    he 22 (by decide),
    he 23 (by decide),
    he 24 (by decide),
    he 25 (by decide),
    he 26 (by decide),
    he 27 (by decide)]
  interval_cases j <;> simp [savedReg]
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

/-- 15 instructions, 15 ordinary cycles. -/
def qReturnCode : List (BitVec 32) := [
  0x0d813083#32, 0x0d013403#32, 0x0c813483#32, 0x0c013903#32, 0x0b813983#32,
  0x0b013a03#32, 0x0a813a83#32, 0x0a013b03#32, 0x09813b83#32, 0x09013c03#32,
  0x08813c83#32, 0x08013d03#32, 0x07813d83#32, 0x0e010113#32, 0x00008067#32]

shrincs_block qReturnRun := symRun {noAlias := true} qReturnCode 0x2cd0#64 15

theorem qReturn_at : CodeAt signImage 0x2cd0#64 qReturnCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def onReturn (s : MachineState) := qReturnRun.res.toState s

structure Returned (s u : MachineState) (v : Word) : Prop where
  pc : u.pc = s.getReg .x1
  sp : u.getReg .x2 = s.getReg .x2
  result : u.getReg .x10 = v
  saved : ∀ j, 15 ≤ j → j ≤ 26 → u.getReg (savedReg j) = s.getReg (savedReg j)

theorem return_steps {s u : MachineState} {l : ℕ}
    (he : Entry s l) (h : Saved s u l) (hp : u.pc = 0x2cd0) (hs : u.getReg .x2 = spAt l 0)
    (hal : s.getReg .x1 &&& 18446744073709551614#64 = s.getReg .x1) :
    Steps signImage u 15 15 (onReturn u) ∧ Returned s (onReturn u) (u.getReg .x10) ∧
      ∀ p, (onReturn u).getMem p = u.getMem p := by
  have ho : qReturnRun.res.obligs u := by
    simp only [Result.obligs,qReturnRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs,spAt,stackAt]
    split <;> decide
  refine ⟨symRun_sound qReturnRun qReturn_at u hp ho,⟨?_,?_,rfl,?_⟩,fun _ => rfl⟩
  · have hr : u.getMem (spAt l 0+216#64) = s.getReg .x1 := h 27 (by decide) (by decide)
    simp only [onReturn,Result.toState,SymState.toState_pc,qReturnRun.res,E.eval,BinOp.eval,hs,hr]
    exact hal
  · simp only [onReturn,Result.toState,SymState.toState_getReg,qReturnRun.res,RegFile.get,
      E.eval,BinOp.eval,hs,he.sp]
    rfl
  · intro j hj hk
    interval_cases j <;>
      simp only [savedReg,onReturn,Result.toState,SymState.toState_getReg,qReturnRun.res,RegFile.get,
        E.eval,BinOp.eval,hs]
    · exact h 15 (by decide) (by decide)
    · exact h 16 (by decide) (by decide)
    · exact h 17 (by decide) (by decide)
    · exact h 18 (by decide) (by decide)
    · exact h 19 (by decide) (by decide)
    · exact h 20 (by decide) (by decide)
    · exact h 21 (by decide) (by decide)
    · exact h 22 (by decide) (by decide)
    · exact h 23 (by decide) (by decide)
    · exact h 24 (by decide) (by decide)
    · exact h 25 (by decide) (by decide)
    · exact h 26 (by decide) (by decide)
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

/-- 7 instructions, 7 ordinary cycles. -/
def qStartCode : List (BitVec 32) := [
  0x001ce5b7#32, 0xd4a5b823#32, 0x001ce637#32, 0x00200593#32, 0xd4b63c23#32,
  0x001ce4b7#32, 0xf2a43823#32]

shrincs_block qStartRun := symRun {noAlias := true} qStartCode 0x264c#64 7

theorem qStart_at : CodeAt signImage 0x264c#64 qStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def qNextCode : List (BitVec 32) := [
  0x00351513#32, 0x00fff5b7#32, 0x19858593#32, 0x00a58533#32, 0x00053583#32,
  0xd604b023#32, 0x001ce537#32, 0xd6050423#32, 0x00100513#32, 0x00000613#32,
  0x00000693#32, 0x00000713#32, 0x00001097#32, 0x398080e7#32]

shrincs_block qNextRun := symRun {noAlias := true} qNextCode 0x2668#64 14

theorem qNext_at : CodeAt signImage 0x2668#64 qNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def started (s : MachineState) := qStartRun.res.toState (savedState s)
def called (s : MachineState) := qNextRun.res.toState (started s)

theorem start_steps {s : MachineState} {l : ℕ} (h : Entry s l) :
    Steps signImage s 22 22 (started s) ∧ (started s).getReg .x2 = spAt l 0 ∧
    (started s).getReg .x8 = callerSP l ∧ (started s).getReg .x10 = word l := by
  obtain ⟨st,sp,fp⟩ := saved_steps h
  have ho : qStartRun.res.obligs (savedState s) := by
    simp only [Result.obligs,qStartRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp,
      callerSP,spAt,stackAt]
    split <;> decide
  exact ⟨st.trans (symRun_sound qStartRun qStart_at _ rfl ho),sp,fp,h.arg⟩

theorem start_mem {s : MachineState} {l : ℕ} (h : Entry s l) (p : Word) :
    (started s).getMem p =
      if p = searchSlot l 2 then word l else if p = 1891672 then 2 else
      if p = 1891664 then word l else (savedState s).getMem p := by
  have fp := (saved_steps h).2.2
  have arg : (savedState s).getReg .x10 = word l := h.arg
  simp only [started,Result.toState,SymState.toState_getMem,qStartRun.res,memEval,
    Addr.eval,E.eval,fp,arg,callerSP,spAt,stackAt,searchSlot,saveAddr]
  by_cases e : l = 3 <;> simp only [e,↓reduceIte] <;> rfl

theorem next_mem (s : MachineState) (p : Word) :
    (called s).getMem p =
      if p = 1891688 then replaceByte ((started s).getMem 1891688) 0 0 else
      if p = 1891680 then 0 else (started s).getMem p := by
  simp only [called,Result.toState,SymState.toState_getMem,qNextRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,StoreKind.merge]
  rw [show (started s).getReg .x9 = 1892352#64 from rfl];rfl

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

theorem frame_eqs (l : ℕ) :
    16768864 ≤ stackAt l 0 ∧ stackAt l 0 ≤ 16769248 := by
  unfold stackAt;split <;> decide

theorem start_tables {s : MachineState} {l : ℕ} (h : Entry s l) :
    TablesOK (started s) := by
  intro p hp
  have m := frame_eqs l
  rw [start_mem h,saved_out h _ (by omega),h.tables _ hp]
  have n : p ≠ searchSlot l 2 := by rw [ne_eq,BitVec.toNat_eq,frame_nat l (by decide)];omega
  rw [if_neg n]
  repeat' rw [if_neg (by intro eq;subst p;exact absurd hp (by decide))]

theorem called_frame {s : MachineState} {l : ℕ} (h : Entry s l) (p : Word)
    (hp : p.toNat < 1891664 ∨ 1891696 ≤ p.toNat) (hn : p ≠ searchSlot l 2) :
    (called s).getMem p = (savedState s).getMem p := by
  rw [next_mem]
  repeat' rw [if_neg (by intro eq;subst p;exact absurd hp (by decide))]
  rw [start_mem h,if_neg hn]
  repeat' rw [if_neg (by intro eq;subst p;exact absurd hp (by decide))]

theorem call_input {s : MachineState} {l : ℕ} (h : Entry s l) (hl : l < 4) :
    Steps signImage s 36 36 (called s) ∧ Input (called s) (root l) := by
  obtain ⟨st,sp,fp,arg⟩ := start_steps h
  have nine : (started s).getReg .x9 = 1892352#64 := rfl
  have ho : qNextRun.res.obligs (started s) := by
    simp only [Result.obligs,qNextRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,arg,nine]
    interval_cases l <;> decide
  have step := symRun_sound qNextRun qNext_at _ (by rfl) ho
  have n (p : Word) (hp : p.toNat < 1891696) : p ≠ searchSlot l 2 := by
    have := frame_eqs l
    rw [ne_eq,BitVec.toNat_eq,frame_nat l (by decide)];omega
  refine ⟨st.trans step,rfl,sp,.inl rfl,rfl,?_,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · simp only [called,Result.toState,SymState.toState_getReg,qNextRun.res,RegFile.get,E.eval,arg]
    change (started s).getMem ((word l <<< 3) + 16773528#64) = _
    rw [add_comm (word l <<< 3)]
    exact (start_tables h).height hl
  · rw [next_mem,if_neg (by decide),if_neg (by decide),start_mem h,
      if_neg (n _ (by decide)),if_neg (by decide),if_pos rfl];rfl
  · rw [next_mem,if_neg (by decide),if_neg (by decide),start_mem h,
      if_neg (n _ (by decide)),if_pos rfl];rfl
  · rw [next_mem,if_neg (by decide),if_pos rfl];rfl
  · intro p hp
    rw [next_mem]
    repeat' rw [if_neg (by intro eq;subst p;exact absurd hp (by decide))]
    exact start_tables h _ hp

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

def bucketCount (l : ℕ) := nextBucket (treeShape l) (root l)
theorem bucket_bounds {l : ℕ} (hl : l < 4) : 0 < bucketCount l ∧ bucketCount l ≤ 160000 := by
  have m := all_layouts l hl
  refine ⟨?_,m.2.2.2⟩
  have shape := m.1
  unfold bucketCount
  cases he : treeShape l with
  | tip n =>
    rw [he] at shape
    exact False.elim ((layout_tip.mp shape).2.2.2 rfl)
  | join b n u v =>
    simp only [nextBucket,buckets,fan]
    positivity

def Outer (s u : MachineState) (l : ℕ) :=
  ∀ p : Word, p.toNat < 1891664 ∨ stackAt l 0 + 224 ≤ p.toNat → u.getMem p = s.getMem p

structure HeaderOK (s u : MachineState) (l : ℕ) : Prop where
  sp : u.getReg .x2 = spAt l 0
  fp : u.getReg .x8 = callerSP l
  level : u.getMem 1891664 = word l
  localLevel : u.getMem (searchSlot l 2) = word l
  saved : Saved s u l
  outer : Outer s u l
  middle : ∀ p : Word, 3288464 ≤ p.toNat → p.toNat < 16768064 → u.getMem p = s.getMem p
  dirty : u.getByte 1891688 = 0
  tid : u.getMem 1891672 = word (nextId (treeShape l) (root l))
  bid : u.getMem 1891680 = word (bucketCount l)
  forest : Forest u (treeShape l) (root l)

structure Allocated (s u : MachineState) (l : ℕ) : Prop extends HeaderOK s u l where
  pc : u.pc = 0x26a0
  base : u.getReg .x9 = 1892352

theorem call_outer {s : MachineState} {l : ℕ} (h : Entry s l) : Outer s (called s) l := by
  intro p hp
  have m := frame_eqs l
  have e : p ≠ searchSlot l 2 := by rw [ne_eq,BitVec.toNat_eq,frame_nat l (by decide)];omega
  rw [called_frame h _ (by omega) e,saved_out h _ (by omega)]

theorem call_saved {s : MachineState} {l : ℕ} (h : Entry s l) : Saved s (called s) l := by
  intro j hj hk
  have m := frame_eqs l
  have e : searchSlot l j ≠ searchSlot l 2 := by
    rw [ne_eq,BitVec.toNat_eq,frame_nat l (by omega),frame_nat l (by decide)];omega
  rw [called_frame h _ (by rw [frame_nat l (by omega)];omega) e,saved_ok h j hj hk]

theorem call_local {s : MachineState} {l : ℕ} (h : Entry s l) :
    (called s).getMem (searchSlot l 2) = word l := by
  have m := frame_eqs l
  rw [next_mem,if_neg (by rw [BitVec.toNat_eq,show (1891688 : Word).toNat = 1891688 by rfl,frame_nat l (by decide)];omega),
    if_neg (by rw [BitVec.toNat_eq,show (1891680 : Word).toNat = 1891680 by rfl,frame_nat l (by decide)];omega),start_mem h,if_pos rfl]

theorem call_dirty (s : MachineState) : (called s).getByte 1891688 = 0 := by
  rw [MachineState.getByte,show alignToDword 1891688 = 1891688 by rfl,next_mem,if_pos rfl]
  change extractByte (replaceByte _ 0 0) 0 = 0
  exact getByte_setByte_eq (started s) 1891688 0

theorem allocate {s : MachineState} {l : ℕ} (h : Entry s l) (hl : l < 4) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 173946 ∧ Allocated s u l := by
  obtain ⟨st,hi⟩ := call_input h hl
  obtain ⟨u,k,steps,hk,hu⟩ := initTree hl _ hi
  have m := frame_eqs l
  have atStack (j : ℕ) (hj : j ≤ 27) :
      u.getMem (searchSlot l j) = (called s).getMem (searchSlot l j) := by
    apply hu.keep
    rw [frame_nat l (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (by change stackAt l 0 ≤ _;omega))))
  refine ⟨_,_,st.trans steps,by omega,⟨hu.sp,(hu.regs _ (by decide)).trans (start_steps h).2.2.1,
    hu.keep.level.trans hi.level,(atStack 2 (by decide)).trans (call_local h),?_,?_,?_,?_,
    hu.tid,hu.bid,hu.forest⟩,hu.pc,(hu.regs _ (by decide)).trans rfl⟩
  · intro j hj hk;exact (atStack j hk).trans (call_saved h j hj hk)
  · intro p hp
    have keep : Keeps (called s) u l 0 := hu.keep
    exact (keep _ (by omega)).trans (call_outer h _ hp)
  · intro p lo hi
    have keep : Keeps (called s) u l 0 := hu.keep
    have ne : p ≠ searchSlot l 2 := by rw [ne_eq,BitVec.toNat_eq,frame_nat l (by decide)];omega
    rw [keep p (by omega),called_frame h _ (by omega) ne,saved_out h _ (by omega)]
  · rw [MachineState.getByte,hu.keep _ (.inr (.inl (by decide)))]
    exact call_dirty _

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

open KeyRoot.Search (ptr32 ptr32_next room32 ptr32_valid ptr32_nat Stable Erased
  store32_other store32_same sw_zero)

theorem room_keys : room32 1891688 160001 := by unfold room32;decide

theorem key_ptr (i : ℕ) : ptr32 1891692 i = ptr32 1891688 (i+1) := by
  rw [ptr32,ptr32,show 1891692+4*i = 1891688+4*(i+1) by omega]

theorem key_nat {i : ℕ} (hi : i ≤ 160000) : (ptr32 1891692 i).toNat = 1891692+4*i := by
  rw [key_ptr,ptr32_nat room_keys (by omega)];omega

theorem erased_step {s : MachineState} {i : ℕ} (h : Erased s 1891692 i) (hi : i < 160000) :
    Erased (s.setWord32 (ptr32 1891692 i) 0) 1891692 (i+1) := by
  intro j hj
  by_cases he : j = i
  · subst j;exact store32_same _ _ _
  have h1 := key_nat hi.le
  have h2 := key_nat (i:=j) (by omega)
  rw [store32_other _ _ _ _ (by rw [h1];omega) (by rw [h2];omega)
    (by intro eq;rw [eq,h1] at h2;omega)]
  exact h _ (by omega)

/-- The first bucket shares a doubleword with the status byte at offset zero. -/
theorem dirty_low (s : MachineState) :
    s.getByte 1891688 = (s.getWord32 1891688).truncate 8 := by
  change (s.getMem 1891688 >>> 0).truncate 8 = ((s.getMem 1891688 >>> 0).truncate 32).truncate 8
  simp

theorem dirty_step {s : MachineState} {i : ℕ} (hi : i < 160000) :
    (s.setWord32 (ptr32 1891692 i) 0).getByte 1891688 = s.getByte 1891688 := by
  have h1 := key_nat hi.le
  rw [dirty_low,dirty_low,store32_other _ _ _ _ (by rw [h1];omega) (by decide)
    (by rw [ne_eq,BitVec.toNat_eq,h1,show (1891688:Word).toNat = 1891688 by rfl];omega)]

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

open KeyRoot.Search (ptr32 ptr32_next room32 ptr32_valid ptr32_nat Stable Erased sw_zero)

/-- 2 instructions, 2 ordinary cycles. -/
def qReadCode : List (BitVec 32) := [
  0xd604b503#32, 0x00050e63#32]

shrincs_block qReadRun := symRun {noAlias := true} qReadCode 0x26a0#64 2

theorem qRead_at : CodeAt signImage 0x26a0#64 qReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def qKeyInitCode : List (BitVec 32) := [
  0x001ce5b7#32, 0xd6c58593#32]

shrincs_block qKeyInitRun := symRun {noAlias := true} qKeyInitCode 0x26a8#64 2

theorem qKeyInit_at : CodeAt signImage 0x26a8#64 qKeyInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def qAdvanceCode : List (BitVec 32) := [
  0xfff50513#32, 0x00458593#32, 0xfe051ae3#32]

shrincs_block qAdvanceRun := symRun {noAlias := true} qAdvanceCode 0x26b4#64 3

theorem qAdvance_at : CodeAt signImage 0x26b4#64 qAdvanceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def qKeyLoopCode : List (BitVec 32) := [
  0x0005a023#32]



theorem qKeyLoop_at : CodeAt signImage 0x26b0#64 qKeyLoopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def keyPC (n i : ℕ) : Word := if i = n then 0x26c0 else 0x26b0

structure KeyAt (s u : MachineState) (n i : ℕ) : Prop where
  pc : u.pc = keyPC n i
  sp : u.getReg .x2 = s.getReg .x2
  fp : u.getReg .x8 = s.getReg .x8
  todo : u.getReg .x10 = BitVec.ofNat 64 (n-i)
  dst : u.getReg .x11 = ptr32 1891692 i
  zero : Erased u 1891692 i
  dirty : u.getByte 1891688 = s.getByte 1891688
  rest : Stable s u 1891688 2531692

theorem start_keys {s u : MachineState} {l : ℕ} (h : Allocated s u l) (hl : l < 4) :
    ∃ v, Steps signImage u 4 4 v ∧ KeyAt u v (bucketCount l) 0 := by
  let t := qReadRun.res.toState u
  obtain ⟨pos,bound⟩ := bucket_bounds hl
  have ho : qReadRun.res.obligs u := by
    simp only [Result.obligs,qReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.base]
    decide
  have step := symRun_sound qReadRun qRead_at u h.pc ho
  have read : t.getReg .x10 = word (bucketCount l) := by
    simp only [t,Result.toState,SymState.toState_getReg,qReadRun.res,RegFile.get,E.eval,h.base]
    exact h.bid
  have pc : t.pc = 0x26a8 := by
    have ne : word (bucketCount l) ≠ 0#64 := by
      rw [ne_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
    simp only [t,Result.toState,SymState.toState_pc,qReadRun.res,E.eval,BinOp.eval,CmpOp.eval,
      h.base,show (1892352:Word)+18446744073709550944#64 = 1891680 by rfl,h.bid,beq_iff_eq,if_neg ne]
    rfl
  have next := symRun_sound qKeyInitRun qKeyInit_at _ pc (by trivial)
  refine ⟨_,step.trans next,?_,rfl,rfl,read,rfl,by intro j hj;omega,rfl,fun _ _ => rfl⟩
  rw [keyPC,if_neg (by omega)];rfl

theorem key_step {s u : MachineState} {n i : ℕ} (hn : n ≤ 160000) (h : KeyAt s u n i) (hi : i < n) :
    ∃ v, Steps signImage u 4 4 v ∧ KeyAt s v n (i+1) := by
  have hp := h.pc.trans (if_neg hi.ne)
  have hf : fetch signImage u = some (.base (.SW .x11 .x0 0)) :=
    CodeAt.fetch_at qKeyLoop_at 0 0x0005a023#32 rfl u hp
  let z := (u.setWord32 (ptr32 1891692 i) 0).setPC 0x26b4
  have hw : Steps signImage u 1 1 z := by
    have hh := sw_zero hf h.dst (by rw [key_ptr];exact ptr32_valid room_keys (by omega))
    rw [hp] at hh
    exact hh
  have hh := symRun_sound qAdvanceRun qAdvance_at z rfl (by trivial)
  have ht : z.getReg .x10 + 18446744073709551615#64 = BitVec.ofNat 64 (n-(i+1)) := by
    rw [show z.getReg .x10 = BitVec.ofNat 64 (n-i) from h.todo,BitVec.toNat_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  have he : BitVec.ofNat 64 (n-(i+1)) = 0#64 ↔ i+1 = n := by
    rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  refine ⟨_,hw.trans hh,?_,h.sp,h.fp,ht,?_,?_,?_,?_⟩
  · simp only [Result.toState,SymState.toState_pc,qAdvanceRun.res,E.eval,BinOp.eval,
      CmpOp.eval,bne_iff_ne,ht,ne_eq,he,keyPC]
    by_cases e : i+1 = n
    · rw [if_neg (not_not.mpr e),if_pos e];rfl
    · rw [if_pos e,if_neg e];rfl
  · change u.getReg .x11 + 4#64 = _
    rw [h.dst,ptr32_next]
  · intro j hj
    exact erased_step h.zero (by omega) j hj
  · exact (dirty_step (s:=u) (i:=i) (by omega)).trans h.dirty
  · intro a ha
    change (u.setWord32 (ptr32 1891692 i) 0).getMem a = _
    rw [key_ptr]
    exact (Stable.store (s:=u) room_keys (i:=i+1) (by omega) a ha).trans (h.rest a ha)


theorem keys {s u : MachineState} {l : ℕ} (h : Allocated s u l) (hl : l < 4)
    (i : ℕ) (hi : i ≤ bucketCount l) :
    ∃ v, Steps signImage u (4+4*i) (4+4*i) v ∧ KeyAt u v (bucketCount l) i := by
  induction i with
  | zero => exact start_keys h hl
  | succ i ih =>
    obtain ⟨v,st,hv⟩ := ih (by omega)
    obtain ⟨w,next,hw⟩ := key_step (bucket_bounds hl).2 hv hi
    exact ⟨_,(st.trans next).of_eq (by omega) (by omega),hw⟩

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

open KeyRoot.Search (ptr32 ptr32_next room32 ptr32_valid ptr32_nat Stable Erased sw_zero)

theorem HeaderOK.move {s u v : MachineState} {l : ℕ} (h : HeaderOK s u l) (hl : l < 4)
    (sp : v.getReg .x2 = u.getReg .x2) (fp : v.getReg .x8 = u.getReg .x8)
    (dirty : v.getByte 1891688 = u.getByte 1891688)
    (rest : ∀ p : Word, p.toNat < 1891688 ∨ (2531704 ≤ p.toNat ∧ p.toNat < 2646392) ∨
      2646400 ≤ p.toNat → v.getMem p = u.getMem p) : HeaderOK s v l := by
  have m := frame_eqs l
  refine ⟨sp.trans h.sp,fp.trans h.fp,(rest _ (by decide)).trans h.level,
    (rest _ (by rw [frame_nat l (by decide)];omega)).trans h.localLevel,?_,?_,
    (fun p lo hi => (rest p (by omega)).trans (h.middle p lo hi)),
    dirty.trans h.dirty,(rest _ (by decide)).trans h.tid,(rest _ (by decide)).trans h.bid,
    h.forest.move (all_layouts l hl).1 ?_⟩
  · intro j hj hk;exact (rest _ (by rw [frame_nat l (by omega)];omega)).trans (h.saved j hj hk)
  · intro p hp;exact (rest p (by omega)).trans (h.outer p hp)
  · intro t ht _
    constructor
    · intro j hj;exact rest _ (by rw [row_nat ht hj];omega)
    · have off := (seen_aligned ht).floor
      unfold seenAt at off
      unfold half MachineState.getHalfword
      rw [rest _ (by unfold seenAt;omega)]

structure Ready (s u : MachineState) (l : ℕ) : Prop extends HeaderOK s u l where
  pc : u.pc = 0x26c0
  zero : Erased u 1891692 (bucketCount l)

theorem prepared {s : MachineState} {l : ℕ} (h : Entry s l) (hl : l < 4) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 173950+4*bucketCount l ∧ Ready s u l := by
  obtain ⟨u,j,hj,b,hu⟩ := allocate h hl
  obtain ⟨v,st,hv⟩ := keys hu hl _ le_rfl
  have header := hu.toHeaderOK.move hl hv.sp hv.fp hv.dirty (fun p hp => hv.rest p (by omega))
  exact ⟨_,_,hj.trans st,by omega,header,hv.pc.trans (if_pos rfl),hv.zero⟩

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

open KeyRoot.Search (ptr32 ptr32_next room32 ptr32_valid ptr32_nat Stable Erased sw_zero)

/-- 11 instructions, 11 ordinary cycles. -/
def qFillCode : List (BitVec 32) := [
  0x0026a637#32, 0x0026a937#32, 0x17890913#32, 0x07093503#32, 0x00d00593#32,
  0x16b63823#32, 0x00286a37#32, 0x16aa3c23#32, 0x00100513#32, 0x00001097#32,
  0x5d0080e7#32]

shrincs_block qFillRun := symRun {noAlias := true} qFillCode 0x26c0#64 11

theorem qFill_at : CodeAt signImage 0x26c0#64 qFillCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def firstFill (s : MachineState) := qFillRun.res.toState s

theorem Forest.row {s : MachineState} {tr : Tr} {a : Args} (h : Forest s tr a) : Row s tr a := by
  cases tr <;> rw [Forest] at h
  · exact h
  · exact h.1

theorem Ready.capacity {s u : MachineState} {l : ℕ} (h : Ready s u l) :
    u.getMem 2531816 = word (treeShape l).cap := h.forest.row.1 0 (by decide)

theorem fill_mem {s u : MachineState} {l : ℕ} (h : Ready s u l) (p : Word) :
    (firstFill u).getMem p =
      if p = 2646392 then word (treeShape l).cap else
      if p = 2531696 then 13 else u.getMem p := by
  simp only [firstFill,Result.toState,SymState.toState_getMem,qFillRun.res,memEval,Addr.eval,E.eval]
  have cap' : u.getMem 2531816#64 = word (treeShape l).cap := h.capacity
  rw [cap'];rfl

structure AtFill (s u : MachineState) (l : ℕ) : Prop extends HeaderOK s u l where
  pc : u.pc = 0x3cb4
  tree : u.getReg .x10 = 1
  ret : u.getReg .x1 = 0x26ec
  table : u.getReg .x18 = 2531704
  counter : u.getReg .x20 = 2646016
  skipped : u.getMem 2531696 = 13
  offers : u.getMem 2646392 = word (treeShape l).cap
  zero : Erased u 1891692 (bucketCount l)

theorem call_fill {s u : MachineState} {l : ℕ} (h : Ready s u l) (hl : l < 4) :
    Steps signImage u 11 11 (firstFill u) ∧ AtFill s (firstFill u) l := by
  have keep (p : Word) (hp : p.toNat < 2531696 ∨ (2531704 ≤ p.toNat ∧ p.toNat < 2646392) ∨
      2646400 ≤ p.toNat) : (firstFill u).getMem p = u.getMem p := by
    rw [fill_mem h]
    repeat' rw [if_neg (by intro eq;subst p;exact absurd hp (by decide))]
  have dirty : (firstFill u).getByte 1891688 = u.getByte 1891688 := by
    rw [MachineState.getByte,keep _ (by decide)];rfl
  have head := h.toHeaderOK.move (v:=firstFill u) hl rfl rfl dirty (fun p hp => keep p (by omega))
  refine ⟨symRun_sound qFillRun qFill_at _ h.pc (by trivial),head,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [fill_mem h,if_neg (by decide),if_pos rfl]
  · rw [fill_mem h,if_pos rfl]
  · intro j hj
    have := (bucket_bounds hl).2
    rw [MachineState.getWord32,keep _ (by rw [alignToDword_toNat,key_nat (by omega)];omega)]
    exact h.zero _ hj

/-- Signer search up to the first streaming merge, with one store per allocated bucket. -/
theorem setup {s : MachineState} {l : ℕ} (h : Entry s l) (hl : l < 4) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 173961+4*bucketCount l ∧ AtFill s u l := by
  obtain ⟨u,k,st,b,hu⟩ := prepared h hl
  obtain ⟨step,ready⟩ := call_fill hu hl
  exact ⟨_,_,st.trans step,by omega,ready⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Resource-preserving simulation for one call to more -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}

/-! ## Resource-preserving simulation for one call to more

The postcondition E below can describe other callers' data. Its local
obligations refer only to the memory effect of a concrete operation.
-/

abbrev ResultState := Option VT × St
abbrev Effect := MachineState → ResultState → Prop
abbrev FilledEffect := MachineState → Bool × Half → Prop

structure Receipt (s : MachineState) (sp ix base n : ℕ) (tree : Tr) (E : Effect)
    (f : MachineState) (z : ResultState) (r : ℕ) : Prop where
  delivery : Delivery s sp ix base n f z
  effect : E f z
  credit : carry tree z ≤ r

structure ReturnedFill (v : MachineState) (sp ix base l tr k i : ℕ)
    (es : List Search.Replay.Entry) (t : Tree) (lt rt : Tr) (P : FilledEffect)
    (u : MachineState) (z : Bool × Half) (r : ℕ) : Prop where
  reply : FillResponse v sp ix base l tr k i es t u z
  effect : P u z
  credit : enough lt rt z r

variable {tree lt rt : Tr} {ctx : Ctx} {st : St} {E : Effect} {P : FilledEffect}
  {pos : Pos} {xs vs : List Node} {cap : ℕ}

theorem capped (req : SignerMore.Request s ix n cap)
    (no : cap ≤ n) (hist : History s ix base (seen st))
    (eq : nextM ctx tree k i st = pure (none,st))
    (preserve : ∀ f, f.mem = s.mem → E f (none,st)) :
    Reserves signImage s (nextM ctx tree k i st) (rate tree st)
      (Receipt s sp ix base n tree E) := by
  obtain ⟨f,sf,ret,m⟩ := req.full no
  have above : ∀ q : Word, sp+224 ≤ q.toNat → f.getMem q = s.getMem q := by
    intro q _;unfold MachineState.getMem;rw [m]
  have result : Delivery s sp ix base n f (none,st) :=
    ⟨ret,above, (by intro a ha; cases ha),hist.move m⟩
  rw [eq]
  have := rateMin tree st
  exact reservePrefix sf (Reserves.pure_result _ ⟨result,preserve f m,
    Nat.zero_le 0⟩) (by omega)

structure Tip (s : MachineState) (sp ix base l k i : ℕ) (pos : Pos)
    (xs vs : List Node) (t : Tree) (E : Effect) : Prop where
  row : SignerMore.Row s ix base vs.length t
  catalogue : Catalogue t vs
  coord : SignerInsert.Coordinates s ix l (HT.tree pos l) k i
  isTip : s.getMem (field ix 4) ≠ 0
  shape : k = 1 ∨ deep l / 2 ≤ 2*i
  deepMem : k ≠ 1 → sp+224 ≤ 16773336 ∧
      s.getMem (addr (SignerInsert.depthSlot l)) = addr (deep l)
  len : xs.length = N l
  range : SignerInsert.leafOffset l k i + 1 < N l
  leaves : SignerInsert.Leaves s xs
  effect : ∀ f x, SignerMore.TipResult s sp ix base vs.length t f x → E f (tipOut vs x)

theorem Tip.run (h : Tip s sp ix base l k i pos xs vs t E)
    (req : SignerMore.Request s ix vs.length cap) (yes : vs.length < cap)
    (space : SignerMore.Space sp) (rsp : s.getReg .x2 = cell (addr sp) 28) :
    Reserves signImage s (nextM (context pos l xs) (.tip cap) k i (.tip vs))
      (rate (.tip cap) (.tip vs)) (Receipt s sp ix base vs.length (.tip cap) E) := by
  have run := req.tip yes space rsp h.row h.coord h.isTip h.shape h.deepMem h.len h.range h.leaves
  have mapped := run.map (tipOut vs)
    (Q:=fun f z => ∃ x, z = tipOut vs x ∧ SignerMore.TipResult s sp ix base vs.length t f x)
    (fun _ x out => ⟨x,rfl,out⟩)
  have part : Within signImage s (nextM (context pos l xs) (.tip cap) k i (.tip vs))
      1709 (fun f z => ∃ x, z = tipOut vs x ∧ SignerMore.TipResult s sp ix base vs.length t f x) := by
    rw [nextM,if_pos yes]
    simpa only [map_eq_bind_pure_comp,Function.comp_apply,bind_assoc,pure_bind,tipOut] using mapped
  refine reserved part (by have := rateMin (.tip cap) (.tip vs); omega) ?_
  rintro f _ ⟨x,rfl,post⟩
  have eff := h.effect f x post
  have above := SignerMore.TipResult.above post
  obtain ⟨v,_,out⟩ := post
  exact ⟨_,⟨delivered (a:=.low x vs.length) h.catalogue h.row.seen.valid out above rfl,
    eff,le_rfl⟩,tipCredit yes x⟩

def misses (z : Bool × Half) := z.1 = false ∨ z.2.q = []

structure Finish (s : MachineState) (sp ix base : ℕ) (es : List Search.Replay.Entry)
    (t : Tree) (P : FilledEffect) (E : Effect) : Prop where
  failure : ∀ u z, P u z → misses z → ∀ f, f.mem = u.mem → E f (none,waiting es z.2)
  success : ∀ u h a d qs, P u (true,h) → h.q = (a,d)::qs →
    ∀ x y f w, (u.getReg .x10).toNat % 2^32 = x → (u.getReg .x10).toNat / 2^32 = y →
      SignerMore.Success s u sp ix base es.length t ⟨x,y,a.val,d.val⟩ f w →
      E f (joinOut es h a d qs w)

variable {z : Bool × Half} {r : ℕ}

theorem Finish.stop (post : Finish s sp ix base es t P E)
    (call : SignerMore.FillCall s v sp ix) (back : SignerMore.Back s u sp ix)
    (above : ∀ q : Word, sp+192 ≤ q.toNat → u.getMem q = v.getMem q)
    (stop : Stalled u ix base es) (state : P u z) (nodata : misses z) :
    Reserves signImage u (pure (none,waiting es z.2)) (r + (1692 + held n es))
      (Receipt s sp ix base es.length (.join b n lt rt) E) := by
  obtain ⟨f,sf,ret,m⟩ := back.empty stop.1
  have keep (q : Word) (hi : sp+224 ≤ q.toNat) : f.getMem q = s.getMem q := by
    change f.mem _ = _;rw [m];exact (above q (by omega)).trans (call.mem q (.inr hi))
  have d : Delivery s sp ix base es.length f (none,waiting es z.2) :=
    ⟨ret,keep, (by intro a eq;cases eq),stop.2.move m⟩
  exact reservePrefix sf (Reserves.pure_result _ ⟨d,
    post.failure u z state nodata f m,Nat.zero_le 0⟩) (by omega)

theorem Finish.insert {a d : VT} {qs : List (VT × VT)}
    (post : Finish s sp ix base es t P E)
    (call : SignerMore.FillCall s v sp ix) (back : SignerMore.Back s u sp ix)
    (above : ∀ q : Word, sp+192 ≤ q.toNat → u.getMem q = v.getMem q)
    (cat : Catalogue t (es.map Prod.snd)) (yes : es.length < n)
    (state : P u (true,h)) (q : h.q = (a,d)::qs) (cost : both lt rt h ≤ r)
    (can : CanInsert u ix base l (HT.tree pos l) k i es t a d) :
    Reserves signImage u
      (do
        let ans ← S2795.Scheme.hQuery ((context pos l xs).ask k i 0 a.val d.val)
        pure (joinOut es h a d qs (merkleNodeOf ans)))
      (r + (1692 + held n es)) (Receipt s sp ix base es.length (.join b n lt rt) E) := by
  obtain ⟨x,y,input⟩ := can
  have run := back.insertReturn input
  have mapped := run.map (joinOut es h a d qs)
    (Q:=fun f z => ∃ w, z = joinOut es h a d qs w ∧
       SignerMore.Success s u sp ix base es.length t ⟨x,y,a.val,d.val⟩ f w)
    (fun _ w out => ⟨w,rfl,out⟩)
  have part : Within signImage u
      (do
        let ans ← S2795.Scheme.hQuery ((context pos l xs).ask k i 0 a.val d.val)
        pure (joinOut es h a d qs (merkleNodeOf ans)))
      1692 (fun f z => ∃ w, z = joinOut es h a d qs w ∧
        SignerMore.Success s u sp ix base es.length t ⟨x,y,a.val,d.val⟩ f w) := by
    change Within signImage u
      (joinOut es h a d qs <$> (merkleNodeOf <$> S2795.Scheme.hQuery
        ((context pos l xs).ask k i 0 a.val d.val))) 1692 _ at mapped
    simpa only [map_eq_bind_pure_comp,Function.comp_apply,bind_assoc,pure_bind] using mapped
  refine reserved part (by omega) ?_
  rintro f _ ⟨w,rfl,result⟩
  have effect := post.success u h a d qs state q x y f w input.left input.right result
  obtain ⟨p,m,out⟩ := result
  have keep (q : Word) (hi : sp+224 ≤ q.toNat) : f.getMem q = s.getMem q := by
    rw [out.above q (by omega)]
    change p.mem _ = _;rw [m]
    exact (above q (by omega)).trans (call.mem q (.inr hi))
  have valid : Valid (es.map Prod.snd).length t := by
    rw [List.length_map];exact input.row.seen.valid
  have out' : SignerMore.Outcome s p sp ix base (es.map Prod.snd).length x y t f w := by
    rw [List.length_map];exact out
  have del := delivered (a:=.up w a d)
    (st:=.join (es ++ [((a.val,d.val),w)]) h.l h.r h.xs h.ys qs)
    cat valid out' keep (by simp [seen,VT.val])
  rw [List.length_map] at del
  exact ⟨_,⟨del,effect,joinCarry yes cost⟩,by omega⟩

theorem Finish.resumeCall (post : Finish s sp ix base es t P E)
    (call : SignerMore.FillCall s v sp ix) (cat : Catalogue t (es.map Prod.snd))
    (yes : es.length < n)
    (out : ReturnedFill v sp ix base l (HT.tree pos l) k i es t lt rt P u z r) :
    Reserves signImage u (resume (context pos l xs) k i es z)
      (r + (1692 + held n es)) (Receipt s sp ix base es.length (.join b n lt rt) E) := by
  have back := call.back out.reply.pc out.reply.regs out.reply.above
  have res := out.reply.result
  rcases z with ⟨ok,h⟩
  dsimp only at res
  unfold resume
  dsimp only
  cases ok
  · exact post.stop call back out.reply.above res out.effect (.inl rfl)
  cases q : h.q with
  | nil =>
    rw [q] at res
    exact post.stop call back out.reply.above res out.effect (.inr q)
  | cons p qs =>
    rcases p with ⟨a,d⟩
    rw [q] at res
    exact post.insert call back out.reply.above cat yes out.effect q (out.credit rfl) res

theorem recursiveJoin (req : SignerMore.Request s ix es.length n)
    (space : SignerMore.Space sp) (rsp : s.getReg .x2 = cell (addr sp) 28)
    (cat : Catalogue t (es.map Prod.snd)) (yes : es.length < n)
    (internal : s.getMem (field ix 4) = 0)
    (finish : Finish s sp ix base es t P E)
    (fill : ∀ v, SignerMore.FillCall s v sp ix →
      Reserves signImage v (solve (context pos l xs) k i b lt rt h) (73 + both lt rt h)
        (ReturnedFill v sp ix base l (HT.tree pos l) k i es t lt rt P)) :
    Reserves signImage s (nextM (context pos l xs) (.join b n lt rt) k i (waiting es h))
      (rate (.join b n lt rt) (waiting es h))
      (Receipt s sp ix base es.length (.join b n lt rt) E) := by
  obtain ⟨v,st,call⟩ := req.toFill yes space rsp internal
  have part (u : MachineState) (z : Bool × Half) (r : ℕ) :=
    finish.resumeCall (b:=b) (pos:=pos) (xs:=xs) (l:=l) (k:=k) (i:=i)
      (lt:=lt) (rt:=rt) (u:=u) (z:=z) (r:=r) call cat yes
  rw [joinProgram yes,← joinCredit]
  refine Reserves.prefix_steps st ((plusReserve (fill v call) (Q:=fun u z d =>
    ∃ r, ReturnedFill v sp ix base l (HT.tree pos l) k i es t lt rt P u z r ∧
      d = r + (1692 + held n es)) (fun _ _ _ data => ⟨_,data,rfl⟩)).bind ?_) le_rfl le_rfl
  rintro u z _ ⟨r,data,rfl⟩
  exact part u z r data

end Model

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Pure loop data and child substitutions -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}

abbrev Pre := MachineState → ℕ → ℕ → ℕ → ℕ → ℕ → St → Effect → Prop

def Models (ctx : Ctx) (tree : Tr) (A : Pre) :=
  ∀ s sp ix base k i st E,
    SignerMore.Request s ix (seen st).length tree.cap →
    SignerMore.Space sp → s.getReg .x2 = cell (addr sp) 28 →
    A s sp ix base k i st E →
    Reserves signImage s (nextM ctx tree k i st) (rate tree st)
      (Receipt s sp ix base (seen st).length tree E)

abbrev Invariant := Half → MachineState → Prop
abbrev RecordChange := Half → MachineState → MachineState → ℕ → ResultState → Prop

def Fuel (lt rt : Tr) (n : ℕ) (h : Half) :=
  lt.cap + rt.cap ≤ n + h.xs.length + h.ys.length

def InLoop (lt rt : Tr) (I : Invariant) : Live :=
  fun n h u => Fuel lt rt n h ∧ I h u

def Done (lt rt : Tr) (Q : FilledEffect) : Output :=
  fun f z r => Q f z ∧ enough lt rt z r

def Changed (b : ℕ) (lt rt : Tr) (R : RecordChange) : Extra :=
  fun n h u w g z r => R h u w g z ∧ 21 ≤ r ∧
    ∀ x, z.1 = some x → 89 + amount lt rt n (accept b h x z.2) ≤ r

structure Header (s : MachineState) (ix : ℕ) (tree : Tr) (st : St) : Prop where
  count : (s.getMem (field ix 7)).toNat = (seen st).length
  cap : (s.getMem (field ix 0)).toNat = tree.cap

structure Counts (s : MachineState) (ix : ℕ) (lt rt : Tr) (h : Half) : Prop where
  x : h.xs.length = (seen h.l).length
  y : h.ys.length = (seen h.r).length
  left : (seen h.l).length ≤ lt.cap
  right : (seen h.r).length ≤ rt.cap
  a : Header s (2*ix) lt h.l
  d : Header s (2*ix+1) rt h.r
  balance : Search.Queue.Balanced h
  bound : h.xs.length + h.ys.length < 2^64

variable {lt rt tree : Tr} {w : MachineState} {ctx : Ctx}
  {A B : Pre} {R : RecordChange} {I : Invariant} {Q : FilledEffect}

theorem seenBound {st : St} {live : Bool} (h : Search.Replay.Well tree live st) :
    (seen st).length ≤ tree.cap := by
  cases tree <;> cases st
  · exact h
  · cases h
  · cases h
  · simpa only [seen,List.length_map,Tr.cap] using h.1

theorem Counts.ofCursor (live : Search.Replay.Cursor b lt rt es true h)
    (cap : lt.cap + rt.cap < 2^64)
    (a : Header s (2*ix) lt h.l) (d : Header s (2*ix+1) rt h.r) :
    Counts s ix lt rt h := by
  have x : h.xs.length = (seen h.l).length := by
    simpa only [Search.Replay.values,List.length_map] using congrArg List.length (live.x.all rfl)
  have y : h.ys.length = (seen h.r).length := by
    simpa only [Search.Replay.values,List.length_map] using congrArg List.length (live.y.all rfl)
  have hl := seenBound live.left
  have hr := seenBound live.right
  exact ⟨x,y,hl,hr,a,d,live.order.balance,by omega⟩

theorem Counts.rewrite (c : Counts s ix lt rt h) :
    sub ix (countOf h) = if h.xs.length = h.ys.length then 2*ix else 2*ix+1 := by
  rw [(sides (ix:=ix) c.balance c.bound).1,Search.Queue.selected]
  split <;> rfl

theorem Header.toFull {st : St} (head : Header s ix tree st)
    (cap : tree.cap ≤ (seen st).length) : Full s ix := by
  rw [Full,head.cap,head.count];exact cap

theorem Counts.full (c : Counts s ix lt rt h) (fuel : Fuel lt rt 0 h) :
    Full s (sub ix (countOf h)) := by
  unfold Fuel at fuel
  have := c.left
  have := c.right
  rw [c.x,c.y] at fuel
  rw [c.rewrite]
  split
  · exact c.a.toFull (by omega)
  · exact c.d.toFull (by omega)

theorem Fuel.progress {x : VT} {st : St} (h₀ : Fuel lt rt (n+1) h) :
    Fuel lt rt n (accept b h x st) := by
  unfold Fuel at *
  unfold accept
  split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

theorem Header.move {st : St} (head : Header u ix tree st) (m : v.mem = u.mem) :
    Header v ix tree st := by
  refine ⟨?_,?_⟩ <;> unfold MachineState.getMem <;> rw [m]
  · exact head.count
  · exact head.cap

/-- The only child obligation concerns data for the selected subtree.
No simulation theorem occurs in this definition. -/
def ReadyChild (u v : MachineState) (sp ix k i : ℕ) (h : Half)
    (A : Pre) (st : St) (R : RecordChange) :=
  ∃ base E, 0 < base ∧ A v (sp-224) (sub ix (countOf h)) base k i st E ∧
    ∀ w z, Delivery v (sp-224) (sub ix (countOf h)) base (seen st).length w z →
      E w z → let g := supplied base (seen st).length z.1
              SafeChild w ix (countOf h) g ∧ R h u w g z

theorem suppliedZero {n : ℕ} {a : Option VT} (p : 0 < base) :
    supplied base n a = 0 ↔ a = none := by
  cases a
  · exact iff_of_true rfl rfl
  · simp only [supplied,Option.isSome_some,if_true]
    exact iff_of_false (by omega) (by simp)

theorem invoke {st : St} {d : ℕ}
    (ok : Models ctx tree A) (hi : ix < 512) (space : 12859520+528 ≤ sp)
    (call : Child s v sp ix (countOf h))
    (head : Header v (sub ix (countOf h)) tree st)
    (pre : ReadyChild u v sp ix k i h A st R)
    (paid : 21 ≤ d)
    (fund : ∀ x t, 89 + amount lt rt n (accept b h x t) ≤ reserve tree t + d) :
    Reserves signImage v (nextM ctx tree k i st) (rate tree st + d)
      (fun w z r => ∃ g, Reply u v w sp ix n h (Changed b lt rt R) g z r) := by
  obtain ⟨base,E,p,start,post⟩ := pre
  obtain ⟨room,ptr⟩ := call.space space
  have run := ok _ _ _ _ _ _ _ _ (call.request hi head.count head.cap) room ptr start
  refine plusReserve run ?_
  rintro w z r ⟨del,eff,fee⟩
  obtain ⟨safe,change⟩ := post _ _ del eff
  refine ⟨_,del.ret,fun q up => del.above q (by omega),suppliedZero p,
    safe,change,by omega,?_⟩
  intro x e
  simp only [carry,e,Option.isSome_some,if_true] at fee
  exact (fund x z.2).trans (Nat.add_le_add_right fee d)

def ChooseChild (u v : MachineState) (sp ix k i : ℕ) (h : Half)
    (A B : Pre) (R : RecordChange) :=
  if h.xs.length = h.ys.length then ReadyChild u v sp ix (k-1) (2*i) h A h.l R
  else ReadyChild u v sp ix (k-1) (2*i+1) h B h.r R

theorem dispatch (left : Models ctx lt A) (right : Models ctx rt B)
    (hi : ix < 512) (space : 12859520+528 ≤ sp) (call : Child s v sp ix (countOf h))
    (head : Counts u ix lt rt h) (m : v.mem = u.mem)
    (pre : ChooseChild u v sp ix k i h A B R) :
    Reserves signImage v
      (request (nextM ctx lt (k-1) (2*i)) (nextM ctx rt (k-1) (2*i+1)) h)
      (amount lt rt (n+1) h - 5)
      (fun w z r => ∃ g, Reply u v w sp ix n h (Changed b lt rt R) g z r) := by
  rw [request]
  unfold ChooseChild at pre
  by_cases e : h.xs.length = h.ys.length
  · rw [if_pos e] at pre ⊢
    rw [←leftBudget]
    have row : Header v (sub ix (countOf h)) lt h.l := by
      rw [head.rewrite,if_pos e];exact head.a.move m
    refine invoke left hi space call row pre (by omega) ?_
    intro x t
    simp only [amount,both,accept,if_pos e];omega
  · rw [if_neg e] at pre ⊢
    rw [←rightBudget]
    have row : Header v (sub ix (countOf h)) rt h.r := by
      rw [head.rewrite,if_neg e];exact head.d.move m
    refine invoke right hi space call row pre (by omega) ?_
    intro x t
    simp only [amount,both,accept,if_neg e];omega

def AfterWrite (s w : MachineState) (ix : ℕ) (h : Half) (t : Transition)
    (I : Invariant) (Q : FilledEffect) :=
  if t.matchId = 0 then
    h.q = [] ∧ ∀ f, f.mem = t.mem.mem → Keeps ix w f → I h f
  else
    h.q ≠ [] ∧ ∀ f, f.mem = t.mem.mem → Keeps ix w f →
      Returned s f (order (countOf h) t.id t.matchId) → Q f (true,h)

theorem acceptedWrite {t : Transition} {r : ℕ} (data : AfterWrite s w ix h t I Q)
    (fuel : Fuel lt rt n h) (fee : 89 + amount lt rt n h ≤ r) :
    Accepted s w ix n h t r (amount lt rt) (InLoop lt rt I) (Done lt rt Q) := by
  unfold AfterWrite at data
  unfold Accepted
  by_cases e : t.matchId = 0
  · rw [if_pos e] at data ⊢
    exact ⟨data.1,fee,fun f m pres => ⟨fuel,data.2 f m pres⟩⟩
  · rw [if_neg e] at data ⊢
    rw [amount] at fee
    exact ⟨data.1,by omega,fun f m pres ret =>
      ⟨data.2 f m pres ret,fun _ => (by dsimp;omega)⟩⟩

/-- Obligations for the memory representation in the empty-cursor path.
Both subtrees are represented by their pure input predicates. -/
structure Rules (s : MachineState) (sp ix k i b : ℕ) (lt rt : Tr)
    (A B : Pre) (I : Invariant) (R : RecordChange) (Q : FilledEffect) : Prop where
  hi : ix < 512
  stack : 12859520+528 ≤ sp
  rows : ∀ h u, I h u → h.q = [] → Counts u ix lt rt h
  exhausted : ∀ h u, I h u → h.q = [] → Full u (sub ix (countOf h)) →
    ∀ f, f.mem = u.mem → Returned s f 0 → Q f (false,h)
  prepare : ∀ h u v, I h u → h.q = [] → Child s v sp ix (countOf h) → v.mem = u.mem →
    ChooseChild u v sp ix k i h A B R
  failed : ∀ h u w st, I h u → h.q = [] → R h u w 0 (none,st) →
    ∀ f, f.mem = w.mem → Returned s f 0 → Q f (false,reject h st)
  accepted : ∀ h u w g x st, I h u → h.q = [] → R h u w g (some x,st) → 0 < g →
    ∀ v, v.mem = (post w ix (countOf h) g).mem →
    AfterWrite s w ix (accept b h x st)
      (nextStep v ix (countOf h) g (w.getMem (addr (valueAt g)))) I Q

def Rules.driver (laws : Rules s sp ix k i b lt rt A B I R Q)
    (left : Models ctx lt A) (right : Models ctx rt B) :
    Driver s sp ix b (nextM ctx lt (k-1) (2*i)) (nextM ctx rt (k-1) (2*i+1)) where
  live := InLoop lt rt I
  out := Done lt rt Q
  extra := Changed b lt rt R
  amount := amount lt rt
  hi := laws.hi
  exhausted := by
    intro h u start empty
    have full := (laws.rows h u start.2 empty).full start.1
    exact ⟨full,by rw [amount];omega,fun f m ret =>
      ⟨laws.exhausted h u start.2 empty full f m ret,by intro e;cases e⟩⟩
  start := by intros;rw [amount];omega
  child := by
    intro n h u v start empty call m
    exact dispatch left right laws.hi laws.stack call (laws.rows h u start.2 empty)
      m (laws.prepare h u v start.2 empty call m)
  fail := by
    intro n h u w st r start empty extra
    exact ⟨extra.2.1,fun f m ret =>
      ⟨laws.failed h u w st start.2 empty extra.1 f m ret,by intro e;cases e⟩⟩
  success := by
    intro n h u w g x st r start empty extra pos v m
    exact acceptedWrite (laws.accepted h u w g x st start.2 empty extra.1 pos v m)
      start.1.progress (extra.2.2 _ rfl)

theorem Rules.start (laws : Rules s sp ix k i b lt rt A B I R Q)
    (left : Models ctx lt A) (right : Models ctx rt B)
    (req : Request s sp ix) (cur : s.getMem (field ix 8) = 0)
    (cnt : s.getMem (field ix 6) = countOf h) (empty : h.q = [])
    (beginning : ∀ u, Search.Stable s u (sp+8) (sp+112) → I h u) :
    Reserves signImage s (solve ctx k i b lt rt h) (73 + both lt rt h)
      (Ended s sp (Done lt rt Q)) := by
  obtain ⟨u,steps,loop,stable⟩ := req.empty cur
  rw [cnt] at loop
  have active : Active s u sp ix h :=
    ⟨loop,empty,fun q high => stable q (.inr high)⟩
  have init : InLoop lt rt I (lt.cap+rt.cap) h u :=
    ⟨by rw [Fuel];omega,beginning u stable⟩
  have run := (laws.driver left right).run init active
  exact reservePrefix steps run (by change 36+(37+both lt rt h) ≤ _;omega)

end Model

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Tree induction for the signer -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}

variable {lt rt tree : Tr} {ctx : Ctx} {A B : Pre} {P : FilledEffect}
  {pos : Pos} {xs : List Node}

structure Begin (v : MachineState) (sp ix base l tr k i b : ℕ)
    (es : List Search.Replay.Entry) (t : Tree) (h : Half) (lt rt : Tr)
    (A B : Pre) (P : FilledEffect) : Prop where
  primed : h.q = [] → v.getMem (field ix 8) = 0 ∧
    v.getMem (field ix 6) = countOf h ∧
    ∃ I R, Rules v (sp+80) ix k i b lt rt A B I R
      (fun f z => Answer ix base l tr k i es t f z ∧ P f z) ∧
      ∀ u, Search.Stable v u (sp+88) (sp+192) → I h u
  queued : ∀ a d qs, h.q = (a,d)::qs →
    ∃ p, Pending v ix base l tr k i es t a d p ∧
      ∀ f, Search.Stable (popped v ix p.y) f (sp+88) (sp+192) →
        (f.getReg .x10).toNat % 2^32 = (orient (v.getMem (field ix 6)) p).x →
        (f.getReg .x10).toNat / 2^32 = (orient (v.getMem (field ix 6)) p).y → P f (true,h)

theorem Begin.fill (data : Begin v sp ix base l tr k i b es t h lt rt A B P)
    (left : Models ctx lt A) (right : Models ctx rt B)
    (call : SignerMore.FillCall s v sp ix) :
    Reserves signImage v (solve ctx k i b lt rt h) (73 + both lt rt h)
      (ReturnedFill v sp ix base l tr k i es t lt rt P) := by
  cases q : h.q with
  | nil =>
    obtain ⟨cur,cnt,I,R,rules,initial⟩ := data.primed q
    have hi := rules.hi
    have run := rules.start left right (requestMore call (by omega)) cur cnt q initial
    refine run.spend le_rfl ?_
    intro f z r post
    exact ⟨r,⟨post.response post.post.1.1,post.post.1.2,post.post.2⟩,le_rfl⟩
  | cons ad qs =>
    rcases ad with ⟨a,d⟩
    obtain ⟨p,ref,post⟩ := data.queued a d qs q
    obtain ⟨f,c,st,le,filled,stable⟩ := deliver call ref.material ref.off ref.cur
    obtain ⟨pc,regs,above,avail⟩ := filled
    have answer : FillResponse v sp ix base l tr k i es t f (true,h) := by
      refine ⟨pc,regs,above,?_⟩
      simp only [q]
      unfold CanInsert
      rw [←ref.left,←ref.right]
      exact ⟨_,_,avail⟩
    rw [solve,fillReady (by rw [q];simp)]
    exact reservePrefix st
      (Reserves.pure_result _ ⟨answer,post f stable avail.left avail.right,fun _ => le_refl (both lt rt h)⟩)
      (by omega)

structure Closed (s : MachineState) (ix base : ℕ) (st : St) (E : Effect) : Prop where
  history : History s ix base (seen st)
  kept : ∀ f, f.mem = s.mem → E f (none,st)

structure Join (s : MachineState) (sp ix base l tr k i b : ℕ) (es : List Search.Replay.Entry)
    (t : Tree) (h : Half) (lt rt : Tr) (A B : Pre) (E : Effect) : Prop where
  cat : Catalogue t (es.map Prod.snd)
  internal : s.getMem (field ix 4) = 0
  work : ∃ P, Finish s sp ix base es t P E ∧
    ∀ v, SignerMore.FillCall s v sp ix → Begin v sp ix base l tr k i b es t h lt rt A B P

/-- Pure memory and shape conditions, defined by structural recursion.
The loop at a join requires these conditions only of its strict children. -/
def Prepared (pos : Pos) (l : ℕ) (xs : List Node) : Tr → Pre
  | .tip n => fun s sp ix base k i st E =>
    ∃ vs, st = .tip vs ∧
      if vs.length < n then ∃ t, Tip s sp ix base l k i pos xs vs t E
      else Closed s ix base (.tip vs) E
  | .join b n lt rt => fun s sp ix base k i st E =>
    ∃ es h, st = waiting es h ∧
      if es.length < n then ∃ t, Join s sp ix base l (HT.tree pos l) k i b es t h lt rt
        (Prepared pos l xs lt) (Prepared pos l xs rt) E
      else Closed s ix base (waiting es h) E

theorem recursive (pos : Pos) (l : ℕ) (xs : List Node) (tree : Tr) :
    Models (context pos l xs) tree (Prepared pos l xs tree) := by
  induction tree with
  | tip n =>
    intro s sp ix base k i st E req space rsp data
    rw [Prepared] at data
    obtain ⟨vs,rfl,ready⟩ := data
    rw [seen,Tr.cap] at req
    rw [seen]
    by_cases yes : vs.length < n
    · rw [if_pos yes] at ready
      obtain ⟨t,inputs⟩ := ready
      exact inputs.run req yes space rsp
    · rw [if_neg yes] at ready
      exact capped req (by omega) ready.history (by rw [nextM,if_neg yes]) ready.kept
  | join b n lt rt left right =>
    intro s sp ix base k i st E req space rsp data
    rw [Prepared] at data
    obtain ⟨es,h,rfl,ready⟩ := data
    have len : (seen (waiting es h)).length = es.length := by simp [seen,waiting]
    rw [len,Tr.cap] at req
    rw [len]
    by_cases yes : es.length < n
    · rw [if_pos yes] at ready
      obtain ⟨t,inputs⟩ := ready
      obtain ⟨P,finish,setup⟩ := inputs.work
      exact recursiveJoin req space rsp inputs.cat yes inputs.internal finish
        (fun v call => (setup v call).fill left right call)
    · rw [if_neg yes] at ready
      exact capped req (by omega) ready.history (by rw [waiting,nextM,if_neg yes]) ready.kept

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Static tree rows and initial state -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}

def kind : Tr → Word
  | .tip _ => 1
  | .join _ _ _ _ => 0

structure Static (s : MachineState) (pos : Pos) (l : ℕ) (tree : Tr)
    (a : Search.Init.Args) : Prop where
  cap : s.getMem (field a.t 0) = addr tree.cap
  mask : s.getMem (field a.t 1) = addr (Search.Init.mask tree)
  coord : SignerInsert.Coordinates s a.t l (HT.tree pos l) a.k a.i
  flag : s.getMem (field a.t 4) = kind tree
  base : s.getMem (field a.t 5) = addr (Search.Init.base tree a)
  bid : s.getMem (field a.t 12) = addr a.bid
  slots : s.getMem (field a.t 13) = addr a.slots

structure Empty (s : MachineState) (pos : Pos) (l : ℕ) (tree : Tr)
    (a : Search.Init.Args) : Prop extends Static s pos l tree a where
  header : Header s a.t tree (St.init tree)
  count : s.getMem (field a.t 6) = 0
  cursor : s.getMem (field a.t 8) = 0
  last : s.getMem (field a.t 9) = 0
  history : a.t ≠ 1 → History s a.t (Search.Init.base tree a) []

structure TipRange (l : ℕ) (a : Search.Init.Args) : Prop where
  shape : a.k = 1 ∨ deep l / 2 ≤ 2*a.i
  range : SignerInsert.leafOffset l a.k a.i + 1 < N l

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## Non-stack memory outside one signer insertion -/

/-- The two link exclusions use the aligned 64-bit cell containing each
16-bit write. The value exclusion includes both child IDs. -/
structure Away (ix g : ℕ) (q : Word) : Prop where
  low : q.toNat < 12859520
  row : q ≠ addr (treeAt ix 7)
  dirty : q.toNat ≠ dirtyFlag
  flags : q.toNat < 9225616 ∨ 9705616 ≤ q.toNat
  value : q.toNat < valueAt g ∨ valueAt g+24 ≤ q.toNat
  root : q.toNat+8 ≤ 3286416 ∨ 3288464 ≤ q.toNat
  links : q.toNat+8 ≤ 9929624 ∨ 10889624 ≤ q.toNat

variable {s u v w f : MachineState} {sp ix base n x y g : ℕ} {t : Tree} {node : Node}

theorem Away.frame {q : Word} (h : Away ix g q) (space : Space sp)
    (layout : Layout (.seen ix base) (n+1)) :
    OutsideWord (.seen ix base) (n+1) sp q := by
  have := space.below.extra
  have hi := layout.2.2.1
  have hb := layout.2.2.2.1
  have lh := layout.2.2.2.2
  have low := h.low
  have roots := h.root
  have links := h.links
  refine ⟨by omega,?_,?_,by intro eq;cases eq⟩
  · rw [Table.rootAt];omega
  · rw [Table.links];omega

def Sparse (ix g : ℕ) (s f : MachineState) := ∀ q, Away ix g q → f.getMem q = s.getMem q

theorem Completed.sparse (h : Completed s u sp ix base n x y t f node)
    (space : Space sp) : Sparse ix (base+n) u f := by
  obtain ⟨a,b,c,z,hash,stage,mb⟩ := h.trace
  obtain ⟨v,_,mv,seen⟩ := stage.body
  obtain ⟨w,changes,mem⟩ := seen.writes
  have layout := seen.array.layout
  have cap := layout.2.2.2.2
  have low := space.below.extra
  intro q hq
  have below := hq.low
  have rw' := changes.frame layout (hq.frame space layout)
  have keep := publishSeen_keep w layout seen.verified.owner.2.1 q hq.row hq.dirty hq.flags
  have step : v.getMem q = a.getMem q := by
    change v.mem _ = _
    rw [mv]
    exact stage_keep a (by omega : base+n < 160000) _ _ _ _ _
      (by have := hq.flags;omega) hq.value
  change f.mem _ = _
  rw [mb,mem]
  exact keep.trans (rw'.trans (step.trans (hash.mem q (.inl (by rw [space.nat];omega)))))

theorem Inserted.sparse (h : Inserted s sp ix base n x y t f node) (space : Space sp) :
    Sparse ix (base+n) s f := by
  obtain ⟨u,m,done⟩ := h.trace
  intro q hq
  have := space.below.extra
  have b := hq.low
  exact (done.sparse space q hq).trans (m q (.inl (by omega)))

theorem dirtyByte (s : MachineState) (x : BitVec 8) :
    (s.setByte (addr dirtyFlag) x).getWord32 (addr 1891692) = s.getWord32 (addr 1891692) := by
  change extractWord32 (replaceByte (s.getMem 1891688) 0 x) 1 =
    extractWord32 (s.getMem 1891688) 1
  generalize s.getMem 1891688 = w
  simp only [extractWord32,replaceByte,Nat.zero_mul,Nat.one_mul,BitVec.shiftLeft_zero]
  rw [BitVec.ushiftRight_or_distrib,BitVec.ushiftRight_and_distrib]
  have small : x.zeroExtend 64 >>> 32 = 0#64 := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,Nat.shiftRight_eq_div_pow]
    have := x.isLt;change x.toNat % 2^64 / 2^32 = 0;omega
  rw [small,BitVec.or_zero]
  simp only [BitVec.toNat_eq,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [show (~~~255#64).toNat / 2^32 = 2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

def firstKey (s : MachineState) := s.getWord32 (addr 1891692)

theorem firstKey_eq {a b : MachineState} (m : a.getMem 1891688 = b.getMem 1891688) :
    firstKey a = firstKey b := by
  change extractWord32 (a.getMem 1891688) 1 = extractWord32 (b.getMem 1891688) 1
  rw [m]

theorem publishKey (s : MachineState) {j : ℕ}
    (h : Layout (.seen ix base) (n+1)) (le : j ≤ n+1) :
    firstKey (publishSeen s ix base n j) = firstKey s := by
  have cap := h.2.2.2.2
  have row := tree_valid h.2.2.1 (f:=7) (by decide)
  have keep := (owner_valid (i:=base+n) (by omega)).1.floor
  have before : firstKey (writeH s (ownerAt (base+n)) j) = firstKey s := by
    apply firstKey_eq
    exact MachineState.getMem_setMem_ne (by rw [ne_eq,BitVec.toNat_eq,keep];change 1891688 ≠ _;unfold ownerAt;omega)
  unfold publishSeen
  refine (firstKey_eq (b:=marked (writeH s (ownerAt (base+n)) j) base n j)
    (MachineState.getMem_setMem_ne (by rw [ne_eq,BitVec.toNat_eq,row.1.nat];change 1891688 ≠ _;omega))).trans ?_
  refine Eq.trans ?_ before
  rw [marked]
  split
  · rfl
  unfold mark
  refine (dirtyByte _ _).trans ?_
  apply firstKey_eq
  have ne (i : ℕ) (hi : i < 160000) : (1891688 : Word) ≠ alignToDword (addr (dupAt i)) := by
    rw [ne_eq,BitVec.toNat_eq,(dupValid hi).floor];unfold dupAt;change 1891688 ≠ _;omega
  unfold flag
  rw [getMem_setByte_ne _ _ _ _ (ne _ (by omega)),
    getMem_setByte_ne _ _ _ _ (ne _ (by unfold globalSlot;omega))]

theorem Completed.first (h : Completed s u sp ix base n x y t f node)
    (space : Space sp) : firstKey f = firstKey u := by
  obtain ⟨a,b,c,z,hash,stage,mb⟩ := h.trace
  obtain ⟨v,_,mv,seen⟩ := stage.body
  obtain ⟨w,changes,mem⟩ := seen.writes
  have layout := seen.array.layout
  have cap := layout.2.2.2.2
  have low := space.below.extra
  have keep : w.getMem 1891688 = v.getMem 1891688 :=
    changes.word layout 1891688 (.inl (by change 1891688 < _;omega)) (.inl (by decide))
  have step : v.getMem 1891688 = a.getMem 1891688 := by
    change v.mem _ = _
    rw [mv]
    exact stage_keep a (by omega : base+n < 160000) _ _ _ _ _
      (.inl (by decide)) (.inl (by change 1891688 < _;unfold valueAt;omega))
  have prior := hash.mem 1891688 (.inl (by rw [space.nat];change 1891688 < _;omega))
  refine Eq.trans ?_ ((publishKey w layout seen.verified.owner.2.1).trans
    (firstKey_eq (keep.trans (step.trans prior))))
  unfold firstKey MachineState.getWord32 MachineState.getMem
  rw [mb,mem]

theorem Inserted.first (h : Inserted s sp ix base n x y t f node) (space : Space sp) :
    firstKey f = firstKey s := by
  obtain ⟨u,m,done⟩ := h.trace
  have := space.below.extra
  exact (done.first space).trans (firstKey_eq (m _ (.inl (by change 1891688 < _;omega))))

theorem Sparse.row {j z : ℕ} (h : Sparse ix g s f) (hi : ix < 1024) (hj : j < 1024)
    (hz : z < 14) (ne : j ≠ ix ∨ z ≠ 7) :
    f.getMem (addr (treeAt j z)) = s.getMem (addr (treeAt j z)) := by
  have a := tree_valid hi (f:=7) (by decide)
  have c := tree_valid hj hz
  apply h
  constructor
  all_goals try rw [c.1.nat]
  · omega
  · rw [ne_eq,BitVec.toNat_eq,c.1.nat,a.1.nat];unfold treeAt;omega
  · unfold dirtyFlag;omega
  · omega
  · unfold valueAt;omega
  · omega
  · omega

theorem Sparse.value {i : ℕ} (h : Sparse ix g s f)
    (hi : ix < 1024) (id : i < 160000) (ne : i ≠ g)
    (hv : Value s i node) : Value f i node := by
  obtain ⟨a,b,_,lo,up,_⟩ := valueValid id
  have j := tree_valid hi (f:=7) (by decide)
  have keep (p : ℕ) (ha : Aligned p 8) (ge : valueAt i ≤ p) (lt : p ≤ valueAt i+8) :
      f.getMem (addr p) = s.getMem (addr p) := by
    apply h
    constructor
    all_goals try rw [ha.nat]
    · omega
    · rw [ne_eq,BitVec.toNat_eq,ha.nat,j.1.nat];omega
    · unfold dirtyFlag;omega
    · omega
    · unfold valueAt at *;omega
    · omega
    · omega
  rw [Value,nodeAt,keep _ a le_rfl (by omega),keep _ b (by omega) le_rfl]
  exact hv

theorem Sparse.globals (h : Sparse ix g s f) (hi : ix < 1024)
    (q : Word) (low : q.toNat < 1891688) : f.getMem q = s.getMem q := by
  have a := tree_valid hi (f:=7) (by decide)
  exact h q ⟨by omega,by rw [ne_eq,BitVec.toNat_eq,a.1.nat];omega,low.ne,
    .inl (by omega),.inl (by unfold valueAt;omega),.inl (by omega),.inl (by omega)⟩

theorem Sparse.next (h : Sparse ix g s f) (hi : ix < 1024) {i : ℕ} (id : i < 160000) :
    SignerFill.nextId f i = SignerFill.nextId s i := by
  have a := tree_valid hi (f:=7) (by decide)
  have ok := (SignerFill.linkBounds id).1.floor
  unfold SignerFill.nextId MachineState.getWord32
  have ptr : Search.ptr32 SignerFill.nextBase i = addr (SignerFill.nextBase+4*i) := rfl
  rw [ptr,h]
  constructor
  all_goals try rw [ok]
  · unfold SignerFill.nextBase;omega
  · rw [ne_eq,BitVec.toNat_eq,ok,a.1.nat];unfold SignerFill.nextBase;omega
  · unfold dirtyFlag SignerFill.nextBase;omega
  · unfold SignerFill.nextBase;omega
  · unfold SignerFill.nextBase valueAt;omega
  · unfold SignerFill.nextBase;omega
  · unfold SignerFill.nextBase;omega

theorem Sparse.entry (h : Sparse ix g s f) (hi : ix < 1024)
    (eq : firstKey f = firstKey s) {i : ℕ} (id : i < 160000) :
    SignerFill.entry f i = SignerFill.entry s i := by
  by_cases e : i = 0
  · subst i;exact eq
  have a := tree_valid hi (f:=7) (by decide)
  have ok := (SignerFill.keyBounds id).1.floor
  unfold SignerFill.entry MachineState.getWord32 SignerFill.key
  rw [h]
  constructor
  all_goals try rw [ok]
  · unfold SignerFill.keysBase;omega
  · rw [ne_eq,BitVec.toNat_eq,ok,a.1.nat];unfold SignerFill.keysBase;omega
  · unfold dirtyFlag SignerFill.keysBase;omega
  · unfold SignerFill.keysBase;omega
  · unfold SignerFill.keysBase valueAt;omega
  · unfold SignerFill.keysBase;omega
  · unfold SignerFill.keysBase;omega

theorem Sparse.lastId (h : Sparse ix g s f) (hi : ix < 1024) (hg : g < 160000)
    {i : ℕ} (id : i < 160000) : SignerFill.lastId f i = SignerFill.lastId s i := by
  have a := tree_valid hi (f:=7) (by decide)
  have ok := (SignerFill.tailBounds id).1.floor
  unfold SignerFill.lastId MachineState.getWord32 SignerFill.tail
  rw [h]
  constructor
  all_goals try rw [ok]
  · unfold SignerFill.hitsBase;omega
  · rw [ne_eq,BitVec.toNat_eq,ok,a.1.nat];unfold SignerFill.hitsBase;omega
  · unfold dirtyFlag SignerFill.hitsBase;omega
  · unfold SignerFill.hitsBase;omega
  · unfold SignerFill.hitsBase valueAt;omega
  · unfold SignerFill.hitsBase;omega
  · unfold SignerFill.hitsBase;omega

theorem Sparse.compressed (h : Sparse ix g s f) (hi : ix < 1024) (hg : g < 160000)
    {i tag : ℕ} (side : i < 2) (ht : tag < 2^19) :
    half f (SignerFill.bucket i tag) = half s (SignerFill.bucket i tag) := by
  have a := tree_valid hi (f:=7) (by decide)
  obtain ⟨align,lo,up⟩ := SignerFill.bucketBounds side ht
  have ok := align.floor
  unfold half MachineState.getHalfword
  rw [h]
  constructor
  all_goals try rw [ok]
  · omega
  · rw [ne_eq,BitVec.toNat_eq,ok,a.1.nat];omega
  · unfold dirtyFlag;omega
  · omega
  · unfold valueAt;omega
  · omega
  · omega

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerInsert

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

open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot

/-- Add the fixed search layer to a traversal address in the common allocation model. -/
def withLayer (l : ℕ) (a : Search.Init.Args) : Args :=
  ⟨a.t,a.k,a.i,a.d,a.slots,a.tid,a.bid,l⟩

theorem subforest {s : MachineState} {l : ℕ} {root tr : Tr} {start a : Search.Init.Args}
    (p : SubtreeAt root start tr a) (h : Forest s root (withLayer l start))
    (hl : layout root (withLayer l start) = true) :
    Forest s tr (withLayer l a) ∧ layout tr (withLayer l a) = true := by
  induction p with
  | here => exact ⟨h,hl⟩
  | left _ ih =>
    rw [Forest] at h
    obtain ⟨_,_,_,_,ol,_⟩ := layout_join.mp hl
    exact ih h.2.1 ol
  | right _ ih =>
    rw [Forest] at h
    obtain ⟨_,_,_,_,_,orr⟩ := layout_join.mp hl
    exact ih h.2.2 orr

structure FreshRow (s : MachineState) (l : ℕ) (tr : Tr) (a : Search.Init.Args) : Prop where
  loc : SubtreeAt (treeShape l) (Alloc.start l) tr a
  layout : layout tr (withLayer l a) = true
  row : Row s tr (withLayer l a)

theorem fresh_row {s : MachineState} {l : ℕ} {tr : Tr} {a : Search.Init.Args}
    (hl : l < 4) (h : Forest s (treeShape l) (root l))
    (p : SubtreeAt (treeShape l) (Alloc.start l) tr a) : FreshRow s l tr a := by
  obtain ⟨f,m⟩ := subforest (l:=l) p h (all_layouts l hl).1
  refine ⟨p,m,?_⟩
  cases tr <;> rw [Forest] at f
  · exact f
  · exact f.1

variable {s : MachineState} {l : ℕ} {tr : Tr} {a : Search.Init.Args}

theorem FreshRow.good (h : FreshRow s l tr a) : (withLayer l a).ok = true := by
  have p := h.layout
  cases tr with
  | tip => exact (layout_tip.mp p).1
  | join => exact (layout_join.mp p).1

theorem FreshRow.field (h : FreshRow s l tr a) {j : ℕ} (hj : j < 14) :
    s.getMem (addr (treeAt a.t j)) = addr (header tr (withLayer l a) j) := by
  rw [← row_at]
  exact h.row.1 j hj

theorem FreshRow.seen (h : FreshRow s l tr a) (nr : a.t ≠ 1) :
    SignerMore.Row s a.t (Search.Init.base tr a) 0 .nil := by
  have room := Alloc.subtree (l:=l) (Args.layer h.good) h.loc nr
  have hd : Memory.Layout (.seen a.t (Search.Init.base tr a)) (0+1) :=
    ⟨by decide,room.nonroot,room.tree,room.first,by have := room.last;omega⟩
  exact ⟨hd,Memory.empty_rep (hd.shrink (by decide)) h.row.2,h.field (j:=5) (by decide),
    h.field (j:=7) (by decide)⟩

theorem FreshRow.loaded {b n : ℕ} {lt rt : Tr}
    (h : Forest s (treeShape l) (root l)) (hl : l < 4)
    (p : SubtreeAt (treeShape l) (Alloc.start l) (.join b n lt rt) a) :
    SignerFill.Geometry.Loaded s a.t (Search.Init.left a b).bid (Search.Init.right a b lt).bid
      (fan b) (Search.Init.base lt (Search.Init.left a b))
      (Search.Init.base rt (Search.Init.right a b lt)) lt.cap rt.cap := by
  have left := fresh_row hl h (SignerFill.Geometry.beneath p (.left (.here _ _)))
  have right := fresh_row hl h (SignerFill.Geometry.beneath p (.right (.here _ _)))
  exact ⟨SignerFill.Geometry.children hl p,left.field (j:=12) (by decide),left.field (j:=13) (by decide),
    right.field (j:=12) (by decide),right.field (j:=13) (by decide),
    left.field (j:=5) (by decide),right.field (j:=5) (by decide)⟩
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

open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot

/-- Check the physical two-leaf read and the untruncated capacity in every row. -/
def limits (l : ℕ) : Tr → ℕ → ℕ → Bool
  | .tip n,k,i => decide (n < 2^64 ∧ SignerInsert.leafOffset l k i + 1 < N l)
  | .join _ n x y,k,i => decide (n < 2^64) && limits l x (k-1) (2*i) &&
      limits l y (k-1) (2*i+1)

theorem full_limits (l : ℕ) (hl : l < 4) : limits l (treeShape l) (ht l) 0 = true := by
  interval_cases l <;> decide +kernel

theorem sublimits {l : ℕ} {whole tr : Tr} {root a : Search.Init.Args}
    (p : SubtreeAt whole root tr a) (h : limits l whole root.k root.i = true) :
    limits l tr a.k a.i = true := by
  induction p with
  | here => exact h
  | left _ ih =>
    rw [limits,Bool.and_eq_true,Bool.and_eq_true] at h
    exact ih h.1.2
  | right _ ih =>
    rw [limits,Bool.and_eq_true] at h
    exact ih h.2

variable {s : MachineState} {l : ℕ} {tr : Tr} {a : Search.Init.Args}

theorem FreshRow.cap_bound (h : FreshRow s l tr a) : tr.cap < 2^64 := by
  have lim := sublimits (l:=l) h.loc (full_limits _ (Args.layer h.good))
  cases tr with
  | tip =>
    rw [limits] at lim
    exact (of_decide_eq_true lim).1
  | join =>
    rw [limits,Bool.and_eq_true,Bool.and_eq_true] at lim
    exact of_decide_eq_true lim.1.1

theorem FreshRow.leaves {n : ℕ} (h : FreshRow s l (.tip n) a) :
    SignerFill.Model.TipRange l a := by
  have lim := sublimits (l:=l) h.loc (full_limits _ (Args.layer h.good))
  rw [limits] at lim
  have kind := of_decide_eq_true (layout_tip.mp h.layout).2.1
  exact ⟨kind.imp_right And.right,(of_decide_eq_true lim).2⟩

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

open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot

open S2769 (St)

variable {s : MachineState} {l : ℕ} {tr : Tr} {a : Search.Init.Args}

theorem FreshRow.headerOK (h : FreshRow s l tr a) :
    SignerFill.Model.Header s a.t tr (St.init tr) := by
  constructor
  · rw [SignerFill.field,h.field (by decide : 7 < 14)]
    cases tr <;> rfl
  · rw [SignerFill.field,h.field (by decide : 0 < 14),Memory.addr,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h.cap_bound

theorem FreshRow.coords {pos : Pos} (h : FreshRow s l tr a)
    (g : SignerParent.globals s l (HT.tree pos l)) :
    SignerInsert.Coordinates s a.t l (HT.tree pos l) a.k a.i := by
  have good := ok_iff.mp h.good
  simp only [withLayer] at good
  have ht : HT.tree pos l < 2^37 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans pos.isLt (by decide))
  have high := height_limit l
  exact ⟨Args.layer h.good,ht,by omega,by omega,by omega,g,h.field (j:=2) (by decide),
    h.field (j:=3) (by decide)⟩

theorem FreshRow.kind (h : FreshRow s l tr a) :
    s.getMem (SignerFill.field a.t 4) = SignerFill.Model.kind tr := by
  rw [SignerFill.field,h.field (by decide : 4 < 14),header]
  have p := h.layout
  cases tr with
  | tip => rw [(layout_tip.mp p).2.1];rfl
  | join => rw [(layout_join.mp p).2.1];rfl

theorem FreshRow.empty {pos : Pos} (h : FreshRow s l tr a)
    (g : SignerParent.globals s l (HT.tree pos l)) :
    SignerFill.Model.Empty s pos l tr a := by
  refine ⟨⟨h.field (j:=0) (by decide),h.field (j:=1) (by decide),h.coords g,h.kind,
    h.field (j:=5) (by decide),h.field (j:=12) (by decide),h.field (j:=13) (by decide)⟩,
    h.headerOK,h.field (j:=6) (by decide),h.field (j:=8) (by decide),h.field (j:=9) (by decide),?_⟩
  intro nr
  have row := h.seen nr
  exact ⟨row.count,.nil,SignerFill.Model.Catalogue.empty,row.seen⟩

theorem all_empty {pos : Pos} (hl : l < 4) (h : Forest s (treeShape l) (root l))
    (g : SignerParent.globals s l (HT.tree pos l))
    (p : SubtreeAt (treeShape l) (Alloc.start l) tr a) :
    SignerFill.Model.Empty s pos l tr a := (fresh_row hl h p).empty g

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

open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot

variable {s u : MachineState} {l : ℕ}

def fillSP (l : ℕ) := stackAt l 0 - 112

theorem root_room (l : ℕ) : SignerFill.Space (fillSP l) := by
  unfold fillSP stackAt
  split <;> exact ⟨⟨⟨by decide,by decide,by decide⟩,by decide⟩,by unfold room;decide⟩

theorem AtFill.request (h : AtFill s u l) : SignerFill.Request u (fillSP l) 1 := by
  refine ⟨h.pc,root_room _,?_,by decide,h.tree⟩
  rw [h.sp]
  unfold fillSP spAt stackAt
  split <;> decide

theorem AtFill.keys (h : AtFill s u l) {b : ℕ} (hb : b < bucketCount l) :
    u.getWord32 (SignerFill.key b) = 0 := h.zero _ hb

def TopEmpty (s : MachineState) :=
  ∀ b tag, b < 2 → tag < 2^19 → half s (SignerFill.bucket b tag) = 0

theorem AtFill.top (h : AtFill s u l) (init : TopEmpty s) : TopEmpty u := by
  intro b tag hb ht
  obtain ⟨ok,lo,hi⟩ := SignerFill.bucketBounds hb ht
  have floor := ok.floor
  unfold half MachineState.getHalfword
  rw [h.middle _ (by omega) (by omega)]
  exact init b tag hb ht

theorem AtFill.globals (h : AtFill s u l) {pos : Pos} (hl : l < 4)
    (tree : s.getMem (addr (364528+8*l)) = addr (HT.tree pos l)) :
    SignerParent.globals u l (HT.tree pos l) :=
  ⟨h.level,(h.outer _ (.inl (by interval_cases l <;> decide))).trans tree⟩

theorem AtFill.tables (h : AtFill s u l) (he : Entry s l) : TablesOK u := by
  intro p hp
  have := frame_eqs l
  exact (h.outer _ (by omega)).trans (he.tables p hp)

theorem setup_limit {s : MachineState} {l : ℕ} (h : Entry s l) (hl : l < 4) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 245065 ∧ AtFill s u l ∧
      SignerFill.Request u (fillSP l) 1 := by
  obtain ⟨u,k,st,hk,hu⟩ := setup h hl
  have b : bucketCount l ≤ 17776 := (Alloc.limits hl).2.2
  exact ⟨u,k,st,by omega,hu,hu.request⟩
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

/-- Words in the gap between the public input layout and the stack remain zero after boot. -/
theorem initial_gap (sk : SecretKey) (m : Message) (p : Word)
    (lo : 80 ≤ p.toNat) (hi : p.toNat < 16773168) :
    (initialState candidate .sign (sk,m)).getMem p = 0 := by
  rw [VerifyInput.load_base candidate .sign _ 16773168 sign_base,VerifyInput.loadAt,MachineState.getMem_setReg]
  have clear (x : MachineState) (buf : List (ℕ × List Byte))
      (bound : ∀ v ∈ buf, v.1 + v.2.length ≤ 80) :
      (buf.foldl (fun s v => s.writeBytesAsWords (BitVec.ofNat 64 v.1) v.2) x).getMem p = x.getMem p := by
    induction buf generalizing x with
    | nil => rfl
    | cons y ys ih =>
      rw [List.foldl_cons,ih _ (fun v hv => bound _ (by simp [hv]))]
      apply getMem_writeBytesAsWords_ne
      intro k hk
      have := bound y (by simp)
      rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
  have bound : ∀ v ∈ inputBuffers candidate.sizes candidate.layout .sign (sk,m),
      v.1 + v.2.length ≤ 80 := by
    have len {n : ℕ} (v : Bytes n) : (bytes v).length = n := by simp [bytes]
    simp only [inputBuffers,List.forall_mem_cons,len]
    decide
  rw [clear _ _ bound]
  change (initialMachine.writeBytesAsWords _ signData).getMem p = _
  rw [getMem_writeBytesAsWords_ne]
  · rfl
  · intro k hk
    rw [signData_length] at hk
    rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

theorem enter_gap (s : MachineState) (hs : s.getReg .x2 = stack .sign)
    (p : Word) (hi : p.toNat < 16768064) :
    (Native.setup .sign (Native.enter .sign s)).getMem p = s.getMem p := by
  simp only [Native.setup,setupOps,station,Native.enter,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getMem,MachineState.setPC,MachineState.setReg,MachineState.setMem,MachineState.getReg,
    beq_iff_eq,reduceCtorEq,↓reduceIte]
  change s.regs .x2 = _ at hs
  rw [hs]
  repeat' rw [if_neg (by intro he;subst p;exact absurd hi (by decide))]

theorem inner_gap (sk : SecretKey) (m : Message) (p : Word)
    (lo : 80 ≤ p.toNat) (hi : p.toNat < 16768064) :
    (innerStart .sign (sk,m)).getMem p = 0 :=
  (enter_gap _ (initial_regs .sign (sk,m)).2 _ hi).trans (initial_gap sk m p lo (by omega))

theorem inner_top (sk : SecretKey) (m : Message) : TopEmpty (innerStart .sign (sk,m)) := by
  intro b tag hb ht
  obtain ⟨ok,lo,hi⟩ := SignerFill.bucketBounds hb ht
  have floor := ok.floor
  unfold half MachineState.getHalfword
  rw [inner_gap _ _ _ (by omega) (by omega)]
  simp [extractHalfword]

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

open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot

theorem TablesOK.readDepth {s : MachineState} (h : TablesOK s) {l : ℕ} (hl : l < 4) :
    s.getMem (addr (SignerInsert.depthSlot l)) = addr (Tapered.deep l) := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem inner_tables (sk : SecretKey) (m : Message) :
    TablesOK (innerStart .sign (sk,m)) :=
  fun p hp => Routing.setup_data .signer (sk,m) p hp

theorem leaves_keep {s u : MachineState} {xs : List Node} (h : SignerInsert.Leaves s xs)
    (size : xs.length ≤ 992)
    (keep : ∀ p : Word, 339552 ≤ p.toNat → p.toNat < 355424 → u.getMem p = s.getMem p) :
    SignerInsert.Leaves u xs := by
  intro j hj
  have lo : (addr (SignerInsert.leafSlot j)).toNat = 339552+16*j := by
    rw [addr,BitVec.toNat_ofNat,SignerInsert.leafSlot,Nat.mod_eq_of_lt (by omega)]
  have hi : (addr (SignerInsert.leafSlot j+8)).toNat = 339552+16*j+8 := by
    rw [addr,BitVec.toNat_ofNat,SignerInsert.leafSlot,Nat.mod_eq_of_lt (by omega)]
  unfold SignerInsert.nodeAt
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact h j hj

theorem AtFill.leaves {s u : MachineState} {xs : List Node} {l : ℕ}
    (h : AtFill s u l) (hl : l < 4) (hx : SignerInsert.Leaves s xs) (len : xs.length = N l) :
    SignerInsert.Leaves u xs := by
  have b : N l ≤ 992 := by interval_cases l <;> decide
  exact leaves_keep hx (by omega) (fun p _ hi => h.outer p (.inl (by omega)))

theorem top_preserve {s u : MachineState} (h : TopEmpty s)
    (keep : ∀ p : Word, 7128464 ≤ p.toNat → p.toNat < 9225616 → u.getMem p = s.getMem p) :
    TopEmpty u := by
  intro b tag hb ht
  obtain ⟨ok,lo,hi⟩ := SignerFill.bucketBounds hb ht
  have floor := ok.floor
  unfold half MachineState.getHalfword
  rw [keep _ (by omega) (by omega)]
  exact h b tag hb ht

theorem top_index_zero (sk : SecretKey) (m : Message) :
    (innerStart .sign (sk,m)).getMem (addr (364528+8*3)) = addr (HT.tree ⟨0,by decide⟩ 3) :=
  inner_gap sk m _ (by decide) (by decide)

theorem setup_total {s : MachineState} {l : ℕ} (h : Entry s l) (hl : l < 4) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 245065 ∧ AtFill s u l ∧
      SignerFill.Request u (fillSP l) 1 ∧ TablesOK u ∧ (TopEmpty s → TopEmpty u) := by
  obtain ⟨u,k,st,hk,hu,req⟩ := setup_limit h hl
  exact ⟨_,_,st,hk,hu,req,hu.tables h,hu.top⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
