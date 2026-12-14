import ShrincsGolfCandidate.Match.Tapered.MachineHT

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Chains
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord

/-- The signer and verifier use the same chain loop. Their code and
read-only parameter tables start at different addresses. -/
def base : Caller → Word
  | .verifier => 0x2f8c
  | .signer => 0x3694

def loc (k : Caller) (off : ℕ) : Word := base k + BitVec.ofNat 64 off

theorem image_of (k : Caller) : k.img = candidate.image k.program := by cases k <;> rfl

def headWord (l leaf j tree : Word) :=
  ((((l <<< 8) ||| (leaf <<< 47)) ||| (j <<< 57)) ||| (tree <<< 10)) + 5#64

theorem head_value {u : Pos} {l j : ℕ} {a b c d : Word} (hl : l < 4) (hj : j < 32)
    (ha : a.toNat = l) (hb : b.toNat = HT.leaf u l) (hc : c.toNat = j)
    (hd : d.toNat = HT.tree u l) :
    (headWord a b c d).toNat = Fast.headerWord u l j 0 := by
  have ht := Address.tree_lt u l
  have hf := Address.leaf_lt u l
  have hs : (a <<< 8).toNat = 256*l := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,ha];omega
  have he : ((a <<< 8) ||| (d <<< 10)).toNat = 256*l + HT.tree u l * 2^10 := by
    rw [concatenate _ _ 10 54 rfl (by omega),hs,hd];omega
  have hp : (((a <<< 8) ||| (d <<< 10)) ||| (b <<< 47)).toNat =
      256*l + HT.tree u l * 2^10 + HT.leaf u l * 2^47 := by
    rw [concatenate _ _ 47 17 rfl (by omega),he,hb];omega
  rw [headWord,BitVec.or_assoc,BitVec.or_comm (c <<< 57),← BitVec.or_assoc,
    BitVec.or_assoc (a <<< 8),BitVec.or_comm (b <<< 47),← BitVec.or_assoc,
    BitVec.toNat_add,concatenate _ _ 57 7 rfl (by omega),hp,hc,
    show (5#64).toNat = 5 by rfl,Fast.headerWord]
  omega

theorem with_stage {p : Pos} {l j st : ℕ} {x y : Word} (hl : l < 4) (hj : j < 32)
    (hx : x.toNat = Fast.headerWord p l j 0) (hy : y.toNat = st) :
    x ||| (y <<< 62) = BitVec.ofNat 64 (Fast.headerWord p l j st) := by
  have ht := Address.tree_lt p l
  have hf := Address.leaf_lt p l
  have hn : x.toNat < 2^62 := by unfold Fast.headerWord at hx;omega
  rw [BitVec.toNat_eq,concatenate _ _ 62 2 rfl hn,hx,hy,BitVec.toNat_ofNat]
  unfold Fast.headerWord
  omega

theorem folded_index {l j st : ℕ} (hl : l < 4) (ha : L l - 3 ≤ j) (hj : j < L l)
    (hs : st < w l - 1) :
    2*((3*(j-(L l - 3))+(w l-2-st)) % fM l) < L l-3 := by
  interval_cases l <;> norm_num [fM,L,w] at * <;> omega

/-- 12 instructions, 12 ordinary cycles. -/
def saveChainCode : List (BitVec 32) := [
  0xef010113#32, 0x10113423#32, 0x10813023#32, 0x0e913c23#32, 0x0f213823#32,
  0x0f313423#32, 0x0f413023#32, 0x0d513c23#32, 0x0d613823#32, 0x0d713423#32,
  0x0d813023#32, 0x11010413#32]

shrincs_block saveChainRun := symRun {noAlias := true} saveChainCode 0x1000#64 12

theorem saveChain_at (k : Caller) : CodeAt k.img (loc k 0) saveChainCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 20 instructions, 20 ordinary cycles. -/
def tagChainSCode : List (BitVec 32) := [
  0x00359f13#32, 0x00fff2b7#32, 0x0b828293#32, 0x01e282b3#32, 0x0002b283#32,
  0x00059337#32, 0xff030313#32, 0x01e30333#32, 0x00033303#32, 0x00050e93#32,
  0xffd28393#32, 0x00859593#32, 0x00a31313#32, 0x02f61613#32, 0x03969513#32,
  0x00c5e5b3#32, 0x00a5e533#32, 0x00656333#32, 0x00530313#32, 0x1076f063#32]

shrincs_block tagChainSRun := symRun {noAlias := true} tagChainSCode 0x1000#64 20

theorem tagChainS_at : CodeAt (Caller.img .signer) (loc .signer 48) tagChainSCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def tagChainVCode : List (BitVec 32) := [
  0x00359f13#32, 0x00f912b7#32, 0x96028293#32, 0x01e282b3#32, 0x0002b283#32,
  0x00012337#32, 0xdb030313#32, 0x01e30333#32, 0x00033303#32, 0x00050e93#32,
  0xffd28393#32, 0x00859593#32, 0x00a31313#32, 0x02f61613#32, 0x03969513#32,
  0x00c5e5b3#32, 0x00a5e533#32, 0x00656333#32, 0x00530313#32, 0x1076f063#32]

shrincs_block tagChainVRun := symRun {noAlias := true} tagChainVCode 0x1000#64 20

theorem tagChainV_at : CodeAt (Caller.img .verifier) (loc .verifier 48) tagChainVCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 9 instructions, 9 ordinary cycles. -/
def padPlainCode : List (BitVec 32) := [
  0xfa043423#32, 0xfa043023#32, 0xf8043c23#32, 0xf8043823#32, 0xf8043423#32,
  0xf8043023#32, 0xf6043c23#32, 0xf6043823#32, 0x2af70a63#32]

shrincs_block padPlainRun := symRun {noAlias := true} padPlainCode 0x1000#64 9

theorem padPlain_at (k : Caller) : CodeAt k.img (loc k 128) padPlainCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def intoPlainCode : List (BitVec 32) := [
  0x0008b683#32, 0x0088b803#32, 0x0108b883#32, 0x03e71513#32, 0x00a36f33#32,
  0x00100513#32, 0x03e51f93#32, 0xfff00513#32, 0x00755493#32, 0x08700913#32,
  0xf7040513#32, 0x04000593#32, 0xf5040613#32, 0x00000293#32]

shrincs_block intoPlainRun := symRun {noAlias := true} intoPlainCode 0x1000#64 14

theorem intoPlain_at (k : Caller) : CodeAt k.img (loc k 164) intoPlainCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def finishPlainCode : List (BitVec 32) := [
  0x00deb023#32, 0x010eb423#32, 0x011eb823#32, 0x1f40006f#32]

shrincs_block finishPlainRun := symRun {noAlias := true} finishPlainCode 0x1000#64 4

theorem finishPlain_at (k : Caller) : CodeAt k.img (loc k 364) finishPlainCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def copyChainCode : List (BitVec 32) := [
  0x0108b503#32, 0x0088b583#32, 0x0008b603#32, 0x00aeb823#32, 0x00beb423#32,
  0x00ceb023#32]

shrincs_block copyChainRun := symRun {noAlias := true} copyChainCode 0x1000#64 6

theorem copyChain_at (k : Caller) : CodeAt k.img (loc k 852) copyChainCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def leaveChainCode : List (BitVec 32) := [
  0x10813083#32, 0x10013403#32, 0x0f813483#32, 0x0f013903#32, 0x0e813983#32,
  0x0e013a03#32, 0x0d813a83#32, 0x0d013b03#32, 0x0c813b83#32, 0x0c013c03#32,
  0x11010113#32]

shrincs_block leaveChainRun := symRun {noAlias := true} leaveChainCode 0x1000#64 11

theorem leaveChain_at (k : Caller) : CodeAt k.img (loc k 876) leaveChainCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def Room (fp : Word) : Prop := 272 ≤ fp.toNat ∧ fp.toNat ≤ MEMORY_BYTES ∧ fp.toNat % 8 = 0

theorem Room.addr {fp : Word} (h : Room fp) {i : ℕ} (hi : i ≤ 272) (hp : 0 < i) :
    (back fp i).toNat = fp.toNat - i := by
  unfold Room MEMORY_BYTES at h
  simp only [back,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Room.valid {fp : Word} (h : Room fp) (i : ℕ)
    (hi : i ≤ 272) (hp : 8 ≤ i) (ha : i % 8 = 0) : accessValid (back fp i) 8 = true := by
  apply accessValid_of_nat <;> rw [h.addr hi (by omega)] <;> unfold Room at h <;> omega

def saved : List Reg := [.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24]
def slotIndex : Reg → ℕ
  | .x1 => 8
  | .x8 => 16
  | .x9 => 24
  | .x18 => 32
  | .x19 => 40
  | .x20 => 48
  | .x21 => 56
  | .x22 => 64
  | .x23 => 72
  | .x24 => 80
  | _ => 0

def saveMem (s : MachineState) (fp a : Word) : Word :=
  if a = back fp 80 then s.getReg .x24 else
  if a = back fp 72 then s.getReg .x23 else
  if a = back fp 64 then s.getReg .x22 else
  if a = back fp 56 then s.getReg .x21 else
  if a = back fp 48 then s.getReg .x20 else
  if a = back fp 40 then s.getReg .x19 else
  if a = back fp 32 then s.getReg .x18 else
  if a = back fp 24 then s.getReg .x9 else
  if a = back fp 16 then s.getReg .x8 else
  if a = back fp 8 then s.getReg .x1 else
  s.getMem a

def SavedRegs (s u : MachineState) (fp : Word) :=
  ∀ r ∈ saved, u.getMem (back fp (slotIndex r)) = s.getReg r

theorem save_stack {s u : MachineState} {fp : Word}
    (hm : ∀ a, u.getMem a = saveMem s fp a) : SavedRegs s u fp := by
  intro r hr
  rw [hm]
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [slotIndex,saveMem,back,BitVec.add_right_inj]
  all_goals repeat' first | rw [if_pos (by decide)] | rw [if_neg (by decide)]

theorem save_steps (k : Caller) {s : MachineState} {fp : Word} (hp : s.pc = loc k 0)
    (hs : s.getReg .x2 = fp) (hf : Room fp) :
    ∃ u, Steps k.img s 12 12 u ∧ u.pc = loc k 48 ∧
      u.getReg .x2 = back fp 272 ∧ u.getReg .x8 = fp ∧
      RegsPreserved [.x2,.x8] s u ∧ ∀ a, u.getMem a = saveMem s fp a := by
  have ho : saveChainRun.res.obligs s := by
    simp only [Result.obligs,saveChainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    exact ⟨hf.valid 80 (by decide) (by decide) rfl,
      hf.valid 72 (by decide) (by decide) rfl,
      hf.valid 64 (by decide) (by decide) rfl,
      hf.valid 56 (by decide) (by decide) rfl,
      hf.valid 48 (by decide) (by decide) rfl,
      hf.valid 40 (by decide) (by decide) rfl,
      hf.valid 32 (by decide) (by decide) rfl,
      hf.valid 24 (by decide) (by decide) rfl,
      hf.valid 16 (by decide) (by decide) rfl,
      hf.valid 8 (by decide) (by decide) rfl⟩
  have hh := symRun_reloc saveChainRun rfl (saveChain_at k) s hp ho
  refine ⟨_,hh,?_,?_,?_,SymState.regsPreserved rfl s _,?_⟩
  · cases k <;> rfl
  · simp only [SymState.toState_getReg,saveChainRun.res,RegFile.get,E.eval,BinOp.eval,hs];rfl
  · simp only [SymState.toState_getReg,saveChainRun.res,RegFile.get,E.eval,hs]
  · intro a
    simp only [SymState.toState_getMem,saveChainRun.res,memEval,Addr.eval,E.eval,hs]
    rfl

theorem ret_at (k : Caller) : CodeAt k.img (loc k 920) [0x00008067#32] := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem back_plus (fp : Word) (a n : ℕ) (h : n ≤ a) (ha : a ≤ 272) :
    back fp a + BitVec.ofNat 64 n = back fp (a-n) := by
  unfold back
  rw [add_assoc,bv_ofNat_add,show 2^64-a+n = 2^64-(a-n) by omega]

theorem leave_steps (k : Caller) {s u : MachineState} {fp : Word} (hf : Room fp)
    (hp : u.pc = loc k 876) (hsp : u.getReg .x2 = back fp 272) (hs : SavedRegs s u fp) :
    ∃ v, Steps k.img u 11 11 v ∧ v.pc = loc k 920 ∧ v.getReg .x2 = fp ∧
      (∀ r ∈ saved, v.getReg r = s.getReg r) ∧ RegsPreserved (.x2 :: saved) u v ∧ v.mem = u.mem := by
  have e8 := back_plus fp 272 264 (by decide) le_rfl
  have e16 := back_plus fp 272 256 (by decide) le_rfl
  have e24 := back_plus fp 272 248 (by decide) le_rfl
  have e32 := back_plus fp 272 240 (by decide) le_rfl
  have e40 := back_plus fp 272 232 (by decide) le_rfl
  have e48 := back_plus fp 272 224 (by decide) le_rfl
  have e56 := back_plus fp 272 216 (by decide) le_rfl
  have e64 := back_plus fp 272 208 (by decide) le_rfl
  have e72 := back_plus fp 272 200 (by decide) le_rfl
  have e80 := back_plus fp 272 192 (by decide) le_rfl
  have ho : leaveChainRun.res.obligs u := by
    simp only [Result.obligs,leaveChainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hsp]
    exact ⟨e80.symm ▸ hf.valid 80 (by decide) (by decide) rfl,
      e72.symm ▸ hf.valid 72 (by decide) (by decide) rfl,
      e64.symm ▸ hf.valid 64 (by decide) (by decide) rfl,
      e56.symm ▸ hf.valid 56 (by decide) (by decide) rfl,
      e48.symm ▸ hf.valid 48 (by decide) (by decide) rfl,
      e40.symm ▸ hf.valid 40 (by decide) (by decide) rfl,
      e32.symm ▸ hf.valid 32 (by decide) (by decide) rfl,
      e24.symm ▸ hf.valid 24 (by decide) (by decide) rfl,
      e16.symm ▸ hf.valid 16 (by decide) (by decide) rfl,
      e8.symm ▸ hf.valid 8 (by decide) (by decide) rfl⟩
  have hh := symRun_reloc leaveChainRun rfl (leaveChain_at k) u hp ho
  refine ⟨_,hh,?_,?_,?_,SymState.regsPreserved rfl u _,rfl⟩
  · cases k <;> rfl
  · simp only [SymState.toState_getReg,leaveChainRun.res,RegFile.get,E.eval,BinOp.eval,hsp,
      back,add_assoc]
    change fp + (0 : Word) = fp
    exact add_zero _
  · intro r hr
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 264) = _
      rw [hsp,e8]
      exact hs .x1 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 256) = _
      rw [hsp,e16]
      exact hs .x8 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 248) = _
      rw [hsp,e24]
      exact hs .x9 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 240) = _
      rw [hsp,e32]
      exact hs .x18 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 232) = _
      rw [hsp,e40]
      exact hs .x19 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 224) = _
      rw [hsp,e48]
      exact hs .x20 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 216) = _
      rw [hsp,e56]
      exact hs .x21 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 208) = _
      rw [hsp,e64]
      exact hs .x22 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 200) = _
      rw [hsp,e72]
      exact hs .x23 (by decide)
    · change u.getMem (u.getReg .x2 + BitVec.ofNat 64 192) = _
      rw [hsp,e80]
      exact hs .x24 (by decide)

def Distant (fp a : Word) : Prop := a.toNat < fp.toNat - 272 ∨ fp.toNat ≤ a.toNat

def Far (fp a : Word) := Distant fp a ∧ Distant fp (a+8#64) ∧ Distant fp (a+16#64)

theorem save_keep {s u : MachineState} {fp : Word} (h : Room fp)
    (hm : ∀ a, u.getMem a = saveMem s fp a) (a : Word) (ha : Distant fp a) :
    u.getMem a = s.getMem a := by
  have ne (i : ℕ) (hi : 0 < i) (hb : i ≤ 272) : a ≠ back fp i := by
    intro he
    rw [Distant,he,h.addr hb hi] at ha;have := h.1;omega
  rw [hm,saveMem]
  repeat' rw [if_neg (ne _ (by decide) (by decide))]

def lenBase : Caller → Word
  | .signer => 16773304#64
  | .verifier => 16320864#64
def widthBase : Caller → Word
  | .signer => 16773464#64
  | .verifier => 16320992#64
def trBase : Caller → Word
  | .signer => 364528#64
  | .verifier => 73136#64

structure Meta (k : Caller) (s : MachineState) (p : Pos) (l : ℕ) : Prop where
  len : s.getMem (BitVec.ofNat 64 (8*l) + lenBase k) = BitVec.ofNat 64 (L l)
  width : s.getMem (BitVec.ofNat 64 (8*l) + widthBase k) = BitVec.ofNat 64 (w l)
  tree : (s.getMem (BitVec.ofNat 64 (8*l) + trBase k)).toNat = HT.tree p l

theorem verifier_meta {s : MachineState} {p : Pos} {l : ℕ} (hp : Parameters s l)
    (hc : Coordinates s p l) : Meta .verifier s p l := by
  refine ⟨hp.len,hp.width,?_⟩
  rw [add_comm]
  exact hc.tree

structure TagIn (k : Caller) (s : MachineState) (p : Pos) (l j : ℕ) : Prop where
  pc : s.pc = loc k 48
  layer : s.getReg .x11 = BitVec.ofNat 64 l
  leaf : (s.getReg .x12).toNat = HT.leaf p l
  j : (s.getReg .x13).toNat = j
  tables : Meta k s p l

def tagRegs : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x29,.x30]

structure Tagged (k : Caller) (s u : MachineState) (p : Pos) (l j : ℕ) : Prop where
  pc : u.pc = if j < L l-3 then loc k 128 else loc k 380
  dst : u.getReg .x29 = s.getReg .x10
  len : u.getReg .x5 = BitVec.ofNat 64 (L l)
  last : u.getReg .x7 = BitVec.ofNat 64 (L l-3)
  off : u.getReg .x30 = BitVec.ofNat 64 (8*l)
  head : (u.getReg .x6).toNat = Fast.headerWord p l j 0
  regs : RegsPreserved tagRegs s u
  mem : u.mem = s.mem

theorem tag_steps (k : Caller) {s : MachineState} {p : Pos} {l j : ℕ}
    (h : TagIn k s p l j) (hl : l < 4) (hj : j < L l) :
    ∃ u, Steps k.img s 20 20 u ∧ Tagged k s u p l j := by
  have he : (BitVec.ofNat 64 l <<< 3) = BitVec.ofNat 64 (8*l) := by interval_cases l <;> decide
  have hd : BitVec.ofNat 64 (L l) + 18446744073709551613#64 = BitVec.ofNat 64 (L l-3) := by
    interval_cases l <;> decide
  have hm := h.tables.len
  have ht := h.tables.tree
  have := smallL hl
  have hx := head_value hl (by omega : j < 32) (bv_ofNat_toNat_of_lt (by omega : l < 2^64))
    h.leaf h.j ht
  cases k
  · have ho : tagChainSRun.res.obligs s := by
      simp only [Result.obligs,tagChainSRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        BinOp.eval,h.layer,show (3#64).toNat % 64 = 3 by rfl,he]
      interval_cases l <;> decide
    have hh := symRun_reloc tagChainSRun rfl tagChainS_at s h.pc ho
    simp only [lenBase,trBase] at hm hx
    refine ⟨_,hh,?_,?_,?_,?_,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
    all_goals simp only [SymState.toState_pc,SymState.toState_getReg,tagChainSRun.res,
      RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.layer,show (3#64).toNat % 64 = 3 by rfl,
      he,hm,hd]
    · simp only [Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,h.j,
        bv_ofNat_toNat_of_lt (by omega : L l-3 < 2^64)]
      split_ifs <;> rfl
    · exact hx
  · have ho : tagChainVRun.res.obligs s := by
      simp only [Result.obligs,tagChainVRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        BinOp.eval,h.layer,show (3#64).toNat % 64 = 3 by rfl,he]
      interval_cases l <;> decide
    have hh := symRun_reloc tagChainVRun rfl tagChainV_at s h.pc ho
    simp only [lenBase,trBase] at hm hx
    refine ⟨_,hh,?_,?_,?_,?_,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
    all_goals simp only [SymState.toState_pc,SymState.toState_getReg,tagChainVRun.res,
      RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.layer,show (3#64).toNat % 64 = 3 by rfl,
      he,hm,hd]
    · simp only [Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,h.j,
        bv_ofNat_toNat_of_lt (by omega : L l-3 < 2^64)]
      split_ifs <;> rfl
    · exact hx

def liveRegs : List Reg := [.x1,.x25,.x26,.x27]

def keeps (s u : MachineState) : Prop := ∀ r ∈ liveRegs, u.getReg r = s.getReg r


theorem SavedRegs.keep {s u v : MachineState} {fp : Word} (hf : Room fp)
    (h : SavedRegs s u fp)
    (hm : ∀ a : Word, fp.toNat - 80 ≤ a.toNat → a.toNat < fp.toNat → v.getMem a = u.getMem a) :
    SavedRegs s v fp := by
  intro r hr
  have hi : 0 < slotIndex r ∧ slotIndex r ≤ 80 := by
    cases r <;> first | decide | contradiction
  have hx := hf.addr (by omega : slotIndex r ≤ 272) hi.1
  have := hf.1
  exact (hm _ (by omega) (by omega)).trans (h _ hr)

structure Incoming (k : Caller) (s : MachineState) (p : Pos) (l j i last : ℕ) (x : Node) : Prop where
  pc : s.pc = loc k 0
  room : Room (s.getReg .x2)
  low : 1048576 ≤ (s.getReg .x2).toNat
  high : (s.getReg .x2).toNat ≤ k.dataStart
  layer : s.getReg .x11 = BitVec.ofNat 64 l
  leaf : (s.getReg .x12).toNat = HT.leaf p l
  index : (s.getReg .x13).toNat = j
  ctr : (s.getReg .x14).toNat = i
  stop : (s.getReg .x15).toNat = last
  tables : Meta k s p l
  src : accessible (s.getReg .x17)
  dst : accessible (s.getReg .x10)
  input : NodeAt s (s.getReg .x17) x
  srcFar : Far (s.getReg .x2) (s.getReg .x17)
  dstFar : Far (s.getReg .x2) (s.getReg .x10)

theorem Meta.keep {k : Caller} {s u : MachineState} {p : Pos} {l : ℕ} {fp : Word}
    (h : Meta k s p l) (hl : l < 4) (ha : 1048576 ≤ fp.toNat) (hb : fp.toNat ≤ k.dataStart)
    (hm : ∀ a, Distant fp a → u.getMem a = s.getMem a) : Meta k u p l := by
  constructor
  · rw [hm _ (Or.inr (hb.trans (by cases k <;> interval_cases l <;> decide)))]
    exact h.len
  · rw [hm _ (Or.inr (hb.trans (by cases k <;> interval_cases l <;> decide)))]
    exact h.width
  · rw [hm _ (Or.inl (lt_of_lt_of_le (b:=1048304)
      (by cases k <;> interval_cases l <;> decide) (by omega)))]
    exact h.tree

structure Begin (k : Caller) (s u : MachineState) (p : Pos) (l j i last : ℕ) : Prop where
  pc : u.pc = if j < L l-3 then loc k 128 else loc k 380
  fp : u.getReg .x8 = s.getReg .x2
  sp : u.getReg .x2 = back (s.getReg .x2) 272
  src : u.getReg .x17 = s.getReg .x17
  dst : u.getReg .x29 = s.getReg .x10
  ends : u.getReg .x16 = s.getReg .x16
  len : u.getReg .x5 = BitVec.ofNat 64 (L l)
  last3 : u.getReg .x7 = BitVec.ofNat 64 (L l-3)
  off : u.getReg .x30 = BitVec.ofNat 64 (8*l)
  head : (u.getReg .x6).toNat = Fast.headerWord p l j 0
  index : (u.getReg .x13).toNat = j
  ctr : (u.getReg .x14).toNat = i
  stop : (u.getReg .x15).toNat = last
  regs : keeps s u
  saved : SavedRegs s u (s.getReg .x2)
  mem : ∀ a, Distant (s.getReg .x2) a → u.getMem a = s.getMem a

theorem begin_chain {k : Caller} {s : MachineState} {p : Pos} {l j i last : ℕ} {x : Node}
    (h : Incoming k s p l j i last x) (hl : l < 4) (hj : j < L l) :
    ∃ u, Steps k.img s 32 32 u ∧ Begin k s u p l j i last := by
  obtain ⟨v,hv,pv,sp,fp,gv,mv⟩ := save_steps k h.pc rfl h.room
  have hm := save_keep h.room mv
  have ht : TagIn k v p l j :=
    ⟨pv,(gv _ (by decide)).trans h.layer,by rw [gv _ (by decide),h.leaf],
     by rw [gv _ (by decide),h.index],h.tables.keep hl h.low h.high hm⟩
  obtain ⟨u,hu,cu⟩ := tag_steps k ht hl hj
  refine ⟨_,hv.trans hu,cu.pc,(cu.regs _ (by decide)).trans fp,(cu.regs _ (by decide)).trans sp,
    (cu.regs _ (by decide)).trans (gv _ (by decide)),cu.dst.trans (gv _ (by decide)),
    (cu.regs _ (by decide)).trans (gv _ (by decide)),cu.len,cu.last,cu.off,cu.head,?_,?_,?_,?_,
    (save_stack mv).keep h.room (fun a _ _ => congrFun cu.mem a),
    fun a ha => (congrFun cu.mem a).trans (hm a ha)⟩
  · rw [cu.regs _ (by decide),gv _ (by decide),h.index]
  · rw [cu.regs _ (by decide),gv _ (by decide),h.ctr]
  · rw [cu.regs _ (by decide),gv _ (by decide),h.stop]
  · intro r hr
    simp only [liveRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> rw [cu.regs _ (by decide),gv _ (by decide)]

end Chains
end ShrincsGolfCandidate.Match.Tapered.Native
