import ShrincsGolfCandidate.Match.Tapered.MachineSearch

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

namespace Parent

/-- 39 instructions, 39 ordinary cycles. -/
def sendCode : List (BitVec 32) := [
  0x000142b7#32, 0x0802c283#32, 0x405002bb#32, 0x3002f293#32, 0x02fa1a13#32,
  0x039f9f93#32, 0xfff00493#32, 0x03949493#32, 0x009f8fb3#32, 0x03ef1493#32,
  0x0144e4b3#32, 0x01f4efb3#32, 0x005fe2b3#32, 0x00728293#32, 0x002f5f13#32,
  0xf8543423#32, 0x02859293#32, 0x01e2e2b3#32, 0xf8543823#32, 0x0185d593#32,
  0x028e9293#32, 0x00b2e5b3#32, 0xf8b43c23#32, 0x018ed593#32, 0x02961293#32,
  0x00b2e5b3#32, 0xfab43023#32, 0x01765613#32, 0x02951593#32, 0x00c5e5b3#32,
  0xfab43423#32, 0x01755513#32, 0xfaa43823#32, 0xfa043c23#32, 0xfc043023#32,
  0xf8840513#32, 0x04000593#32, 0xf6840613#32, 0x00000293#32]

shrincs_block sendRun := symRun {noAlias := true} sendCode 0x2b70#64 39

theorem send_at : CodeAt keygenImage 0x2b70#64 sendCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 12 ordinary cycles. -/
def recvCode : List (BitVec 32) := [
  0xf7043583#32, 0xf6843503#32, 0xf7843603#32, 0x00859593#32, 0x0085d593#32,
  0x08700293#32, 0x02567633#32, 0x03861613#32, 0x00b665b3#32]

shrincs_block recvRun := symRun {noAlias := true} recvCode 0x2c10#64 9

theorem recv_at : CodeAt keygenImage 0x2c10#64 recvCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def leftRegs (s : MachineState) : Triple := ⟨s.getReg .x11,s.getReg .x29,0⟩
def rightRegs (s : MachineState) : Triple := ⟨s.getReg .x12,s.getReg .x10,0⟩

/-- Both children and the coordinates at the start of the keygen hash. -/
structure Input (s : MachineState) (p : Word) (k i salt : ℕ) (left right : Node) : Prop where
  pc : s.pc = 0x2b70
  sp : s.getReg .x2 = p
  fp : s.getReg .x8 = cell p 20
  stack : room p 20
  level : s.getByte 82048 = 1
  height : (s.getReg .x31).toNat = k
  index : (s.getReg .x20).toNat = i
  nonce : (s.getReg .x30).toNat = salt
  leftChild : (leftRegs s).Holds left
  rightChild : (rightRegs s).Holds right

def clobbers : List Reg := [.x5,.x9,.x10,.x11,.x12,.x20,.x30,.x31]

structure Output (s : MachineState) (p : Word) (u : MachineState) (x : Node) : Prop where
  pc : u.pc = 0x2c34
  regs : RegsPreserved clobbers s u
  mem : Search.Stable s u (p.toNat+8) (p.toNat+104)
  node : (KeyRoot.nodeRegs u).Holds x

private theorem delta (p : Word) (j : ℕ) (off : Word)
    (he : off = BitVec.ofNat 64 (2^64-160+8*j)) :
    cell p 20 + off = cell p j := by
  rw [he]
  simp only [cell,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem cell_offset (p : Word) (i j : ℕ) (off : Word)
    (he : off = BitVec.ofNat 64 (8*j)) :
    cell p i + off = cell p (i+j) := by
  rw [he]
  simp only [cell,BitVec.add_assoc,← bv_ofNat_add,Nat.mul_add]

private theorem level_word {s : MachineState} (h : s.getByte 82048 = 1) :
    (UnOp.ld LoadKind.bu 0).eval (s.getMem 82048#64) = 1#64 := by
  change BitVec.zeroExtend 64 (s.getByte 82048) = _
  rw [h]
  rfl

private def heightWord (s : MachineState) := s.getReg .x31 - 1#64

private theorem height_value {s : MachineState} {k : ℕ}
    (hk : 0 < k) (he : (s.getReg .x31).toNat = k) : (heightWord s).toNat = k-1 := by
  have hm := (s.getReg .x31).isLt
  rw [heightWord,BitVec.toNat_sub,he,show (1#64).toNat = 1 by rfl]
  have ee : 2^64 - 1 + k = (k-1)+2^64 := by omega
  rw [ee,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem height_shift (s : MachineState) :
    (s.getReg .x31 <<< 57) + 18302628885633695744#64 = heightWord s <<< 57 := by
  rw [heightWord,BitVec.sub_eq_add_neg,BitVec.shiftLeft_add_distrib]
  rfl

def head (s : MachineState) : Word :=
  tag (s.getReg .x20) (heightWord s) (s.getReg .x30) 0 3

def packet (s : MachineState) : ℕ → Word :=
  Levels.words (head s) (s.getReg .x30 >>> 2) (leftRegs s) (rightRegs s)

theorem packet_value {s : MachineState} {p : Word} {k i salt : ℕ} {left right : Node}
    (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024) (hn : salt < 2^42)
    (h : Input s p k i salt left right) :
    S2795.Wire.packWords 8 (packet s) = HT.parent 3 0 i (k-1) salt (left,right) := by
  unfold packet HT.parent
  apply pair_block h.leftChild h.rightChild
  · rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,h.nonce]
    omega
  · exact parent_header (by decide) (by decide) hi (by omega) h.index
      (height_value hk h.height) h.nonce rfl rfl

def sent (s : MachineState) := sendRun.res.toState s
def readBack (s : MachineState) := recvRun.res.toState s

theorem send_steps {s : MachineState} {p : Word} (hp : s.pc = 0x2b70)
    (hf : s.getReg .x8 = cell p 20) (hr : room p 20) :
    Steps keygenImage s 39 39 (sent s) := by
  apply symRun_sound sendRun send_at s hp
  simp only [Result.obligs,sendRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
  rw [delta p 5 18446744073709551496#64 rfl,delta p 6 18446744073709551504#64 rfl,
    delta p 7 18446744073709551512#64 rfl,delta p 8 18446744073709551520#64 rfl,
    delta p 9 18446744073709551528#64 rfl,delta p 10 18446744073709551536#64 rfl,
    delta p 11 18446744073709551544#64 rfl,delta p 12 18446744073709551552#64 rfl]
  exact ⟨cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),
    cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide),
    cell_valid hr (by decide),cell_valid hr (by decide)⟩

theorem send_mem {s : MachineState} {p : Word} (hf : s.getReg .x8 = cell p 20)
    (hl : s.getByte 82048 = 1) (a : Word) :
    (sent s).getMem a = storeBlock s (cell p 5) (packet s) a := by
  simp only [sent,Result.toState,SymState.toState_getMem,sendRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,hf,level_word hl]
  unfold storeBlock packet head tag
  simp only [Levels.words,leftRegs,rightRegs,mix40,mix41,
    show (0 : Word) <<< 41 = 0#64 from rfl,show (0 : Word) <<< 40 = 0#64 from rfl,
    show (0#64) = (0 : Word) from rfl,
    show (62#64).toNat % 64 = 62 from rfl,show (47#64).toNat % 64 = 47 from rfl,
    show (57#64).toNat % 64 = 57 from rfl]
  rw [height_shift]
  rw [delta p 5 18446744073709551496#64 rfl,delta p 6 18446744073709551504#64 rfl,
    delta p 7 18446744073709551512#64 rfl,delta p 8 18446744073709551520#64 rfl,
    delta p 9 18446744073709551528#64 rfl,delta p 10 18446744073709551536#64 rfl,
    delta p 11 18446744073709551544#64 rfl,delta p 12 18446744073709551552#64 rfl]
  rw [cell_offset p 5 7 56#64 rfl,cell_offset p 5 6 48#64 rfl,cell_offset p 5 5 40#64 rfl,cell_offset p 5 4 32#64 rfl,
    cell_offset p 5 3 24#64 rfl,cell_offset p 5 2 16#64 rfl,cell_offset p 5 1 8#64 rfl,add_zero]
  have head_eq :
    (s.getReg .x30 <<< 62 ||| s.getReg .x20 <<< 47 ||| heightWord s <<< 57) =
      (s.getReg .x20 <<< 47 ||| heightWord s <<< 57 ||| s.getReg .x30 <<< 62) := by
    rw [BitVec.or_assoc,BitVec.or_comm (s.getReg .x30 <<< 62)]
  rw [head_eq]
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.zero_or]
  rfl

structure Reply (s : MachineState) (p : Word) (u : MachineState) (ans : Answer) : Prop where
  pc : u.pc = 0x2c10
  regs : RegsPreserved clobbers s u
  mem : Search.Stable s u (p.toNat+8) (p.toNat+104)
  lo : u.getMem (cell p 1) = ans.extractLsb' 0 64
  mid : u.getMem (cell p 2) = b ans
  hi : u.getMem (cell p 3) = c ans

theorem send_hash {s : MachineState} {p : Word} {k i salt : ℕ} {left right : Node}
    (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024) (hn : salt < 2^42)
    (h : Input s p k i salt left right) :
    Within keygenImage s (ask (HT.parent 3 0 i (k-1) salt (left,right))) 169 (Reply s p) := by
  have hs := send_steps h.pc h.fp h.stack
  have h₁ : (sent s).getReg .x10 = cell p 5 := by
    simp only [sent,Result.toState,SymState.toState_getReg,sendRun.res,RegFile.get,
      E.eval,BinOp.eval,h.fp]
    exact delta p 5 18446744073709551496#64 rfl
  have h₂ : (sent s).getReg .x11 = 64 := rfl
  have h₃ : (sent s).getReg .x12 = cell p 1 := by
    simp only [sent,Result.toState,SymState.toState_getReg,sendRun.res,RegFile.get,
      E.eval,BinOp.eval,h.fp]
    exact delta p 1 18446744073709551464#64 rfl
  have h₅ : (sent s).getReg .x5 = 0 := rfl
  have hpn := h.stack.1
  have hpa := h.stack.2
  have hv : hashArgumentsValid (sent s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide)
    all_goals rw [cell_nat h.stack (by decide)]; omega
  have hx : hashInput (sent s) = asQuery (HT.parent 3 0 i (k-1) salt (left,right)) := by
    rw [read_block (send_mem h.fp h.level) _ _ h₁ h₂,packet_value hk hk' hi hn h]
    all_goals rw [cell_nat h.stack (by decide)]; unfold MEMORY_BYTES at hpn; omega
  have he : fetch keygenImage (sent s) = some (.base .ECALL) := by
    unfold fetch
    rw [show (sent s).pc = 0x2c0c from rfl]
    rfl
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
  rw [writeHash_getMem_ne,send_mem h.fp h.level,storeBlock]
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
    (hf : s.getReg .x8 = cell p 20) (hr : room p 20) (h : Reply s p u ans) :
    Steps keygenImage u 9 12 (readBack u) ∧ Output s p (readBack u) (S2769.merkleNodeOf ans) := by
  have hf' := (h.regs .x8 (by decide)).trans hf
  have ho : recvRun.res.obligs u := by
    simp only [Result.obligs,recvRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf']
    rw [delta p 2 18446744073709551472#64 rfl,delta p 1 18446744073709551464#64 rfl,delta p 3 18446744073709551480#64 rfl]
    exact ⟨cell_valid hr (by decide),cell_valid hr (by decide),cell_valid hr (by decide)⟩
  have hg : RegsPreserved clobbers u (readBack u) := SymState.regsPreserved rfl _ _
  refine ⟨symRun_sound recvRun recv_at u h.pc ho,⟨rfl,fun r hs => (hg r hs).trans (h.regs r hs),fun a ha => h.mem a ha,?_⟩⟩
  have h₁ : (readBack u).getReg .x10 = ans.extractLsb' 0 64 := by
    simp only [readBack,Result.toState,SymState.toState_getReg,recvRun.res,RegFile.get,E.eval,BinOp.eval,hf']
    rw [delta p 1 18446744073709551464#64 rfl,h.lo]
  have h₂ : (readBack u).getReg .x11 = parentMiddle ans := by
    simp only [readBack,Result.toState,SymState.toState_getReg,recvRun.res,RegFile.get,E.eval,
      BinOp.eval,hf']
    rw [delta p 2 18446744073709551472#64 rfl,delta p 3 18446744073709551480#64 rfl,h.mid,h.hi]
    change (rv64_remu (c ans) 135 <<< 56) ||| (((b ans) <<< 8) >>> 8) = _
    rw [mask_mid]
    rfl
  rw [KeyRoot.nodeRegs,h₁,h₂,← Contest.parent_eq]
  exact parent_value ans

/-- The keygen hash performs one charged query, then reduces the answer to a
128-bit parent node. -/
theorem hash {s : MachineState} {p : Word} {k i salt : ℕ} {left right : Node}
    (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024) (hn : salt < 2^42)
    (h : Input s p k i salt left right) :
    Within keygenImage s
      (S2769.merkleNodeOf <$> ask (HT.parent 3 0 i (k-1) salt (left,right))) 181 (Output s p) := by
  have hs := (send_hash hk hk' hi hn h).suffix_steps (e:=12) (Q:=fun u ans =>
      Output s p u (S2769.merkleNodeOf ans)) ?_
  · exact hs.map _ (fun _ _ ht => ht)
  · intro u ans hu
    obtain ⟨hv,ht⟩ := receive_hash h.fp h.stack hu
    exact ⟨readBack u,9,12,hv,by decide,le_rfl,ht⟩

theorem hash_context {s : MachineState} {p : Word} {k i salt : ℕ} {left right : Node}
    (hk : 0 < k) (hk' : k ≤ 32) (hi : i < 1024) (hn : salt < 2^42)
    (h : Input s p k i salt left right) (leaves : List Node) :
    Within keygenImage s
      (S2769.merkleNodeOf <$> S2795.Scheme.hQuery ((context origin 3 leaves).ask k i salt left right))
      181 (Output s p) := by
  change Within keygenImage s
    (S2769.merkleNodeOf <$> ask (HT.parent 3 (HT.tree origin 3) i (k-1) salt (left,right)))
    181 (Output s p)
  rw [HT.tree_top]
  exact hash hk hk' hi hn h

end Parent
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
