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

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Chains
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord

def SafeMem (s u : MachineState) :=
  ∀ a, Distant (s.getReg .x2) a → u.getMem a = s.getMem a

structure ActiveFrame (s u : MachineState) : Prop where
  sp : u.getReg .x2 = back (s.getReg .x2) 272
  dst : u.getReg .x29 = s.getReg .x10
  regs : keeps s u
  saved : SavedRegs s u (s.getReg .x2)

structure AtCopy (k : Caller) (s u : MachineState) (x : Node) : Prop extends ActiveFrame s u where
  pc : u.pc = loc k 852
  src : u.getReg .x17 = s.getReg .x17
  input : NodeAt u (s.getReg .x17) x
  mem : ∀ a, Distant (s.getReg .x2) a → untouched a (s.getReg .x17) → u.getMem a = s.getMem a

structure Written (k : Caller) (s u : MachineState) (x : Node) : Prop where
  pc : u.pc = loc k 876
  sp : u.getReg .x2 = back (s.getReg .x2) 272
  regs : keeps s u
  saved : SavedRegs s u (s.getReg .x2)
  out : NodeAt u (s.getReg .x10) x
  mem : ∀ a, Distant (s.getReg .x2) a → untouched a (s.getReg .x17) →
    untouched a (s.getReg .x10) → u.getMem a = s.getMem a

structure FinishedChain (s u : MachineState) (x : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  regs : ∀ r ∈ preserved, u.getReg r = s.getReg r
  out : NodeAt u (s.getReg .x10) x
  mem : ∀ a, Distant (s.getReg .x2) a → untouched a (s.getReg .x17) →
    untouched a (s.getReg .x10) → u.getMem a = s.getMem a

theorem not_spilled {fp a p : Word} (hf : Room fp) (h : Far fp p)
    (ha : fp.toNat - 80 ≤ a.toNat) (hb : a.toNat < fp.toNat) : untouched a p := by
  have := hf.1
  unfold Far Distant at h
  unfold untouched
  refine ⟨?_,?_,?_⟩ <;> intro e <;> subst a <;> omega

theorem copy_out {k : Caller} {s u : MachineState} {p : Pos} {l j i last : ℕ} {x y : Node}
    (h : Incoming k s p l j i last x) (hu : AtCopy k s u y) :
    ∃ v, Steps k.img u 6 6 v ∧ Written k s v y := by
  have ho : copyChainRun.res.obligs u := by
    simp only [Result.obligs,copyChainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      hu.src,hu.dst,show 0#64 = (0 : Word) by rfl,add_zero]
    repeat' first | constructor | exact h.src.1 | exact h.src.2.1 | exact h.src.2.2 |
      exact h.dst.1 | exact h.dst.2.1 | exact h.dst.2.2
  have hh := symRun_reloc copyChainRun rfl (copyChain_at k) u hu.pc ho
  obtain ⟨v,hv,pv,gv,mv⟩ : ∃ v, Steps k.img u 6 6 v ∧ v.pc = loc k 876 ∧
      RegsPreserved [.x10,.x11,.x12] u v ∧
      ∀ a, v.getMem a = copiedTo u (s.getReg .x17) (s.getReg .x10) a := by
    refine ⟨_,hh,?_,SymState.regsPreserved rfl _ _,?_⟩
    · cases k <;> rfl
    · intro a
      simp only [SymState.toState_getMem,copyChainRun.res,memEval,Addr.eval,E.eval,
        hu.src,hu.dst,show 0#64 = (0 : Word) by rfl,add_zero]
      rfl
  have keep (a : Word) (ha : untouched a (s.getReg .x10)) : v.getMem a = u.getMem a := by
    rw [mv,copiedTo,if_neg ha.1,if_neg ha.2.1,if_neg ha.2.2]
  refine ⟨v,hv,pv,(gv _ (by decide)).trans hu.sp,?_,
    hu.saved.keep h.room (fun a ha hb => keep _ (not_spilled h.room h.dstFar ha hb)),?_,
    fun a ha hb hc => (keep _ hc).trans (hu.mem _ ha hb)⟩
  · intro r hr
    refine (gv _ ?_).trans (hu.regs _ hr)
    simp only [liveRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide
  · unfold NodeAt
    simp only [mv,copiedTo]
    simpa [NodeAt] using hu.input

theorem return_chain {k : Caller} {s u : MachineState} {y : Node}
    (hf : Room (s.getReg .x2)) (h : Written k s u y) :
    ∃ v, Steps k.img u 12 12 v ∧ FinishedChain s v y := by
  obtain ⟨t,ht,pt,st,gt,rt,mt⟩ := leave_steps k hf h.pc h.sp h.saved
  have hv := Steps.of_ret (ret_at k) 0 rfl t (by simpa using pt)
  refine ⟨_,ht.trans hv,?_,?_,?_,fun a ha hb hc => (congrFun mt a).trans (h.mem _ ha hb hc)⟩
  · change t.getReg .x1 &&& ~~~1#64 = _
    rw [gt _ (by decide)]
  · intro r hr
    rw [MachineState.getReg_setPC]
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact gt _ (by decide) | exact st |
      exact (rt _ (by decide)).trans (h.regs _ (by decide))
  · have he (a : Word) : t.getMem a = u.getMem a := congrFun mt a
    simp only [NodeAt,MachineState.getMem_setPC,he]
    exact h.out

def outsideScratch (fp a : Word) := a.toNat < fp.toNat - 272 ∨ fp.toNat - 80 ≤ a.toNat
def scratchOnly (fp : Word) (s u : MachineState) :=
  ∀ a, outsideScratch fp a → u.getMem a = s.getMem a

theorem Distant.out {fp a : Word} (ha : Distant fp a) : outsideScratch fp a := by
  unfold Distant at ha;unfold outsideScratch;omega

theorem scratchOnly.saved {s u v : MachineState} {fp : Word} (h : scratchOnly fp u v)
    (hf : Room fp) (hs : SavedRegs s u fp) : SavedRegs s v fp :=
  hs.keep hf (fun a ha _ => h a (Or.inr ha))

theorem scratchOnly.safe {s u v : MachineState} (h : scratchOnly (s.getReg .x2) u v)
    (hu : SafeMem s u) : SafeMem s v :=
  fun a ha => (h a ha.out).trans (hu a ha)

theorem scratchOnly.trans {s u v : MachineState} {fp : Word} (hs : scratchOnly fp s u)
    (hu : scratchOnly fp u v) : scratchOnly fp s v :=
  fun a ha => (hu a ha).trans (hs a ha)

theorem SafeMem.src {k : Caller} {s u : MachineState} {p : Pos} {l j i last : ℕ} {x : Node}
    (hu : SafeMem s u) (h : Incoming k s p l j i last x) : NodeAt u (s.getReg .x17) x := by
  rw [NodeAt,hu _ h.srcFar.1,hu _ h.srcFar.2.1,hu _ h.srcFar.2.2]
  exact h.input

def padPC (k : Caller) (i last : ℕ) := if i = last then loc k 852 else loc k 164
def padded (k : Caller) (s : MachineState) (i last : ℕ) :=
  padPlainRun.res.st.toState s (padPC k i last)

theorem pad_steps {k : Caller} {s u : MachineState} {p : Pos} {l j i last : ℕ}
    (h : Begin k s u p l j i last) (hj : j < L l-3) (hf : Room (s.getReg .x2)) :
    Steps k.img u 9 9 (padded k u i last) := by
  have ho : padPlainRun.res.obligs u := by
    simp only [Result.obligs,padPlainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    exact ⟨hf.valid 144 (by decide) (by decide) rfl,
      hf.valid 136 (by decide) (by decide) rfl,
      hf.valid 128 (by decide) (by decide) rfl,
      hf.valid 120 (by decide) (by decide) rfl,
      hf.valid 112 (by decide) (by decide) rfl,
      hf.valid 104 (by decide) (by decide) rfl,
      hf.valid 96 (by decide) (by decide) rfl,
      hf.valid 88 (by decide) (by decide) rfl⟩
  have hp := h.pc
  rw [if_pos hj] at hp
  have hh := symRun_reloc padPlainRun rfl (padPlain_at k) u hp ho
  have eq : u.getReg .x14 = u.getReg .x15 ↔ i = last := by
    rw [BitVec.toNat_eq,h.ctr,h.stop]
  unfold padded
  have he : padPlainRun.res.pc.eval u + (loc k 128 - 0x1000#64) = padPC k i last := by
    simp only [padPlainRun.res,E.eval,CmpOp.eval,beq_iff_eq,eq,padPC]
    split <;> cases k <;> rfl
  rw [he] at hh
  exact hh

theorem pad_regs (k : Caller) (s : MachineState) (i last : ℕ) (r : Reg) :
    (padded k s i last).getReg r = s.getReg r := by
  exact SymState.regsPreserved (clob:=[]) rfl s (padPC k i last) r (by simp)

theorem pad_keeps (k : Caller) (u : MachineState) {fp : Word} (i last : ℕ)
    (hf : Room fp) (hp : u.getReg .x8 = fp) :
    scratchOnly fp u (padded k u i last) := by
  intro a ha
  have ne (n : ℕ) (hn : n ≤ 144) (h : 88 ≤ n) : a ≠ back fp n := by
    have := hf.1
    intro he
    rw [outsideScratch,he,hf.addr (by omega) (by omega)] at ha
    omega
  rw [padded,SymState.toState_getMem]
  apply memEval_eq_of_ne
  simp only [padPlainRun.res,List.forall_mem_cons,Addr.eval,E.eval,hp]
  repeat' apply And.intro
  · exact ne 144 (by decide) (by decide)
  · exact ne 136 (by decide) (by decide)
  · exact ne 128 (by decide) (by decide)
  · exact ne 120 (by decide) (by decide)
  · exact ne 112 (by decide) (by decide)
  · exact ne 104 (by decide) (by decide)
  · exact ne 96 (by decide) (by decide)
  · exact ne 88 (by decide) (by decide)
  all_goals simp

theorem pad_zero (k : Caller) (u : MachineState) {fp : Word} (i last : ℕ)
    (hp : u.getReg .x8 = fp) (j : ℕ) (hj : 4 ≤ j) (hj' : j < 8) :
    (padded k u i last).getMem (back fp 144 + BitVec.ofNat 64 (8*j)) = 0 := by
  rw [back_plus fp 144 _ (by omega) (by decide),padded,SymState.toState_getMem]
  simp only [padPlainRun.res,memEval,Addr.eval,E.eval,hp,back,BitVec.add_right_inj]
  interval_cases j <;> rfl

/-- 1 instruction, 1 ordinary cycle. -/
def testFoldCode : List (BitVec 32) := [
  0x1cf77c63#32]

shrincs_block testFoldRun := symRun {noAlias := true} testFoldCode 0x1000#64 1

theorem testFold_at (k : Caller) : CodeAt k.img (loc k 380) testFoldCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem test_fold {k : Caller} {s u : MachineState} {p : Pos} {l j i last : ℕ}
    (h : Begin k s u p l j i last) (hj : L l-3 ≤ j) (hi : i ≤ last) :
    ∃ v, Steps k.img u 1 1 v ∧ v.pc = (if i = last then loc k 852 else loc k 384) ∧
      (∀ r, v.getReg r = u.getReg r) ∧ v.mem = u.mem := by
  have hp := h.pc
  rw [if_neg (by omega)] at hp
  have hh := symRun_reloc testFoldRun rfl (testFold_at k) u hp (by trivial)
  refine ⟨_,hh,?_,fun r => SymState.regsPreserved (clob:=[]) rfl _ _ r (by simp),rfl⟩
  simp only [SymState.toState_pc,testFoldRun.res,E.eval,CmpOp.eval,
    Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,h.ctr,h.stop,
    show ¬ i < last ↔ i = last by omega]
  split <;> cases k <;> rfl

theorem copy_ready {k : Caller} {s u v : MachineState} {p : Pos} {l j i last : ℕ} {x : Node}
    (h : Incoming k s p l j i last x) (hu : Begin k s u p l j i last)
    (hp : v.pc = loc k 852) (hg : ∀ r, v.getReg r = u.getReg r)
    (hm : scratchOnly (s.getReg .x2) u v) : AtCopy k s v x := by
  have hv := hm.safe hu.mem
  exact ⟨⟨(hg _).trans hu.sp,(hg _).trans hu.dst,fun r hr => (hg r).trans (hu.regs r hr),
    hm.saved h.room hu.saved⟩,hp,(hg _).trans hu.src,hv.src h,fun a ha _ => hv a ha⟩

/-- Zero-length walks copy the input with no oracle query. Ordinary
chains clear eight words first, while folded chains skip that padding. -/
theorem empty_steps {k : Caller} {s : MachineState} {p : Pos} {l j i : ℕ} {x : Node}
    (h : Incoming k s p l j i i x) (hl : l < 4) (hj : j < L l) :
    ∃ u n, Steps k.img s n n u ∧ n ≤ 59 ∧ FinishedChain s u x := by
  obtain ⟨u,hu,cu⟩ := begin_chain h hl hj
  obtain ⟨v,n,hv,hn,cv⟩ : ∃ v n, Steps k.img u n n v ∧ n ≤ 9 ∧ AtCopy k s v x := by
    by_cases ha : j < L l-3
    · have hh := pad_steps cu ha h.room
      exact ⟨_,_,hh,le_rfl,copy_ready h cu (by simp [padded,padPC,SymState.toState_pc])
        (pad_regs k u i i) (pad_keeps _ _ _ _ h.room cu.fp)⟩
    · obtain ⟨v,hv,pv,gv,mv⟩ := test_fold cu (by omega) le_rfl
      rw [if_pos rfl] at pv
      exact ⟨v,1,hv,by decide,copy_ready h cu pv gv (fun a _ => congrFun mv a)⟩
  obtain ⟨t,ht,ct⟩ := copy_out h cv
  obtain ⟨w,hw,cw⟩ := return_chain h.room ct
  exact ⟨_,_,((hu.trans hv).trans ht).trans hw,by omega,cw⟩

def plainRegs : List Reg := [.x5,.x9,.x10,.x11,.x12,.x13,.x16,.x17,.x18,.x30,.x31]

structure StartedPlain (k : Caller) (s u : MachineState) (p : Pos) (l j i last : ℕ) (x : Node) :
    Prop extends ActiveFrame s u where
  walk : Fast.WalkState k.program u p l j i last x
  buf : u.getReg .x12 = back (s.getReg .x2) 176
  mem : SafeMem s u

theorem plain_hash_valid {fp : Word} (hf : Room fp) (v : MachineState)
    (h₁ : v.getReg .x10 = back fp 144) (h₂ : v.getReg .x11 = 64)
    (h₃ : v.getReg .x12 = back fp 176) : hashArgumentsValid v = true := by
  have := hf.addr (i:=144) (by decide) (by decide)
  have := hf.addr (i:=176) (by decide) (by decide)
  apply hashArgumentsValid_of v _ _ 1 h₁ h₂ h₃ (by decide) <;> unfold Room at hf <;> omega

structure PlainReg (v : MachineState) (fp : Word) (p : Pos) (l j : ℕ) (x : Node) : Prop where
  arg : v.getReg .x10 = back fp 144
  bytes : v.getReg .x11 = 64
  buf : v.getReg .x12 = back fp 176
  sys : v.getReg .x5 = 0
  modulus : v.getReg .x18 = 135
  mask : v.getReg .x9 = 0x01ffffffffffffff
  inc : v.getReg .x31 = 2^62
  header : v.getReg .x30 = BitVec.ofNat 64 (Fast.headerWord p l j (v.getReg .x14).toNat)
  high : (v.getReg .x17).toNat < 2
  node : registers (v.getReg .x13) (v.getReg .x16) (v.getReg .x17) = x

theorem load_plain (k : Caller) {v : MachineState} {fp : Word} {p : Pos} {l j : ℕ} {x : Node}
    (hl : l < 4) (hj : j < L l-3) (hp : v.pc = loc k 164)
    (hf : v.getReg .x8 = fp) (hh : (v.getReg .x6).toNat = Fast.headerWord p l j 0)
    (hs : accessible (v.getReg .x17)) (hx : NodeAt v (v.getReg .x17) x) :
    ∃ t, Steps k.img v 14 14 t ∧ t.pc = Fast.start k.program ∧
      PlainReg t fp p l j x ∧ RegsPreserved plainRegs v t ∧ t.mem = v.mem := by
  have ho : intoPlainRun.res.obligs v := by
    simp only [Result.obligs,intoPlainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨hs.2.2,hs.2.1,hs.1⟩
  have hc := symRun_reloc intoPlainRun rfl (intoPlain_at k) v hp ho
  have hj' : j < 32 := by have := smallL hl;omega
  refine ⟨_,hc,by cases k <;> rfl,⟨?_,rfl,?_,rfl,rfl,rfl,rfl,?_,?_,?_⟩,
    SymState.regsPreserved rfl _ _,rfl⟩
  all_goals simp only [SymState.toState_getReg,intoPlainRun.res,RegFile.get,E.eval,
    BinOp.eval,hf]
  · rfl
  · rfl
  · exact with_stage hl hj' hh rfl
  · exact hx.2
  · exact hx.1

theorem start_plain {k : Caller} {s u : MachineState} {p : Pos} {l j i last : ℕ} {x : Node}
    (h : Incoming k s p l j i last x) (hu : Begin k s u p l j i last) (hl : l < 4)
    (hj : j < L l - 3) (hi : i < last) :
    ∃ t, Steps k.img u 23 23 t ∧ StartedPlain k s t p l j i last x := by
  let v := padded k u i last
  have hv := pad_steps hu hj h.room
  have gv (r : Reg) : v.getReg r = u.getReg r := pad_regs _ _ _ _ _
  have mv : scratchOnly (s.getReg .x2) u v := pad_keeps _ _ _ _ h.room hu.fp
  have pv : v.pc = loc k 164 := by simp [v,padded,SymState.toState_pc,padPC,ne_of_lt hi]
  have hf := (gv _).trans hu.fp
  have src := (gv _).trans hu.src
  have hh : (v.getReg .x6).toNat = Fast.headerWord p l j 0 := by rw [gv,hu.head]
  have mem := mv.safe hu.mem
  obtain ⟨t,ht,pt,ct,gt,mt⟩ := load_plain k hl hj pv hf hh (by rw [src];exact h.src)
    (by rw [src];exact mem.src h)
  have gx (r : Reg) (hr : r ∉ plainRegs) := (gt r hr).trans (gv r)
  have mx (a : Word) : t.getMem a = v.getMem a := congrFun mt a
  have ht' : scratchOnly (s.getReg .x2) u t := fun a ha => (mx a).trans (mv a ha)
  have ctr : (t.getReg (Fast.indexReg k.program)).toNat = i := by
    rw [show Fast.indexReg k.program = .x14 by cases k <;> rfl,gx _ (by decide),hu.ctr]
  have stop : (t.getReg (Fast.endReg k.program)).toNat = last := by
    rw [show Fast.endReg k.program = .x15 by cases k <;> rfl,gx _ (by decide),hu.stop]
  have hg : keeps s t := by
    intro r hr
    refine (gx r ?_).trans (hu.regs r hr)
    simp only [liveRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide
  have hhdr := ct.header
  rw [gx .x14 (by decide),hu.ctr] at hhdr
  refine ⟨_,hv.trans ht,
    ⟨(gx _ (by decide)).trans hu.sp,(gx _ (by decide)).trans hu.dst,hg,ht'.saved h.room hu.saved⟩,
    ⟨⟨pt,plain_hash_valid h.room t ct.arg ct.bytes ct.buf,ct.bytes,ct.sys,ct.modulus,ct.mask⟩,
      ctr,stop,ct.inc,hhdr,?_,?_,?_,?_⟩,ct.buf,ht'.safe hu.mem⟩
  · cases k <;> exact ct.high
  · cases k <;> exact ct.node
  · intro r hr hr'
    rw [Fast.wordAt,ct.arg,mx]
    exact pad_zero k u i last hu.fp r hr hr'
  · rw [ct.arg,ct.buf]
    exact back_plus _ _ 32 (by decide) (by decide)

theorem plain_keep {u v : MachineState} {fp : Word} (hf : Room fp)
    (hb : u.getReg .x12 = back fp 176) (hm : Fast.Unchanged u v) :
    scratchOnly fp u v := by
  intro a ha
  apply hm
  intro i hi he
  rw [hb,back_plus fp 176 _ (by omega) (by decide)] at he
  have := hf.1
  rw [outsideScratch,he,hf.addr (by omega) (by omega)] at ha
  omega

def plainOutput (s : MachineState) (dst a : Word) :=
  if a = dst+16#64 then s.getReg .x17 else if a = dst+8#64 then s.getReg .x16 else
  if a = dst then s.getReg .x13 else s.getMem a

theorem store_plain {k : Caller} {s v : MachineState} {p : Pos} {l j i last : ℕ} {x y : Node}
    (h : Incoming k s p l j i last x) (hv : ActiveFrame s v)
    (hm : SafeMem s v) (ha : Fast.Arrived k.program v last y) :
    ∃ u, Steps k.img v 4 4 u ∧ Written k s u y := by
  have hp : v.pc = loc k 364 := by rw [ha.pc];cases k <;> rfl
  have ho : finishPlainRun.res.obligs v := by
    simp only [Result.obligs,finishPlainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hv.dst,
      show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨h.dst.2.2,h.dst.2.1,h.dst.1⟩
  have hh := symRun_reloc finishPlainRun rfl (finishPlain_at k) v hp ho
  obtain ⟨u,hu,pu,gu,mu⟩ : ∃ u, Steps k.img v 4 4 u ∧ u.pc = loc k 876 ∧
      (∀ r, u.getReg r = v.getReg r) ∧ ∀ a, u.getMem a = plainOutput v (s.getReg .x10) a := by
    refine ⟨_,hh,by cases k <;> rfl,fun r => SymState.regsPreserved (clob:=[]) rfl _ _ r (by simp),?_⟩
    intro a
    simp only [SymState.toState_getMem,finishPlainRun.res,memEval,Addr.eval,E.eval,hv.dst,
      show 0#64 = (0 : Word) by rfl,add_zero]
    rfl
  have keep (a : Word) (hu : untouched a (s.getReg .x10)) :
      u.getMem a = v.getMem a := by
    rw [mu,plainOutput,if_neg hu.2.2,if_neg hu.2.1,if_neg hu.1]
  refine ⟨_,hu,pu,(gu _).trans hv.sp,fun r hr => (gu _).trans (hv.regs _ hr),
    hv.saved.keep h.room (fun a ha hb => keep a (not_spilled h.room h.dstFar ha hb)),?_,
    fun a ha _ hc => (keep _ hc).trans (hm a ha)⟩
  simp [NodeAt,mu,plainOutput]
  cases k <;> exact ⟨ha.node,Nat.le_of_lt_succ ha.high⟩

theorem finish_plain {k : Caller} {s u v : MachineState} {p : Pos} {l j i last n : ℕ} {x y : Node}
    {fee : ExecCost} (h : Incoming k s p l j i last x)
    (hu : StartedPlain k s u p l j i last x) (hv : Fast.Done k.program u last n v y fee) :
    ∃ z, Steps k.img v 16 16 z ∧ FinishedChain s z y := by
  have hm := plain_keep h.room hu.buf hv.mem
  have hg : ActiveFrame s v := by
    refine ⟨(hv.regs _ (by cases k <;> decide)).trans hu.sp,
      (hv.regs _ (by cases k <;> decide)).trans hu.dst,?_,hm.saved h.room hu.saved⟩
    intro r hr
    refine (hv.regs _ ?_).trans (hu.regs _ hr)
    simp only [liveRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> cases k <;> decide
  obtain ⟨w,hw,cw⟩ := store_plain h hg (hm.safe hu.mem) hv.out
  obtain ⟨z,hz,cz⟩ := return_chain h.room cw
  exact ⟨_,hw.trans hz,cz⟩

def WalkPost (s : MachineState) (n limit : ℕ) (u : MachineState) (y : Node) (c : ExecCost) :=
  FinishedChain s u y ∧ c.calls = n ∧ c.blocks = n ∧ c.cycles ≤ limit

/-- All non-folding WOTS walks from either caller, including zero steps,
the entire stack frame, output stores and return to the caller. -/
theorem ordinary {k : Caller} {s : MachineState} {p : Pos} {l j i last n : ℕ}
    {x : Node} (h : Incoming k s p l j i last x) (hl : l < 4)
    (hj : j < L l-3) (hb : last ≤ 128) (hi : i+n = last) (ends : List Node) :
    SimRun k.img s (HT.walkM ask p l j ends n i x) (71 + 36*n)
      (WalkPost s n (71 + 171*n)) := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.add_zero] at hi
    subst last
    obtain ⟨u,m,hu,hm,cu⟩ := empty_steps h hl (by omega)
    rw [HT.walkM]
    refine (SimRun.of_steps_val x hu).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨cu,rfl,rfl,by dsimp;omega⟩
  obtain ⟨v,hv,cv⟩ := begin_chain h hl (by omega)
  obtain ⟨t,ht,ct⟩ := start_plain h cv hl hj (by omega)
  have ha : Fast.At k.program t p l j i last x := by
    rw [Fast.At,if_neg (by omega)];exact ct.walk
  have hh := Fast.walk k.program p l j last ends hl hj hb n i t x hi ha
  rw [← image_of k] at hh
  have endWalk := hh.then_steps_var (M:=16) (Q:=WalkPost s n (16+171*n)) (by
    intro u y fee hu _
    obtain ⟨z,hz,cz⟩ := finish_plain h ct hu
    refine ⟨16,16,z,le_rfl,hz,cz,?_,?_,?_⟩ <;> rw [hu.spent] <;>
      simp [ExecCost.add,Nat.add_comm])
  refine (SimRun.steps_then (hv.trans ht) endWalk).conseq (by omega) ?_
  rintro u y c ⟨fee,⟨hu,hc,hb',hc'⟩,_,rfl⟩ _
  refine ⟨hu,?_,?_,?_⟩ <;> simp [ExecCost.add,hc,hb'];omega

end Chains
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Chains
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord

/-- 19 instructions, 19 ordinary cycles. -/
def foldEnterSCode : List (BitVec 32) := [
  0xffe28513#32, 0x00155e13#32, 0x00fff537#32, 0x15850513#32, 0x01e50533#32,
  0x00053503#32, 0x00169593#32, 0x00d585b3#32, 0x40e585b3#32, 0x00b50533#32,
  0x00129593#32, 0x005585b3#32, 0x40b50533#32, 0x00750693#32, 0x03e71f13#32,
  0x08700f93#32, 0x00100493#32, 0x03e49493#32, 0x1340006f#32]

shrincs_block foldEnterSRun := symRun {noAlias := true} foldEnterSCode 0x1000#64 19

theorem foldEnterS_at : CodeAt (Caller.img .signer) (loc .signer 384) foldEnterSCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def foldEnterVCode : List (BitVec 32) := [
  0xffe28513#32, 0x00155e13#32, 0x00f91537#32, 0x9e050513#32, 0x01e50533#32,
  0x00053503#32, 0x00169593#32, 0x00d585b3#32, 0x40e585b3#32, 0x00b50533#32,
  0x00129593#32, 0x005585b3#32, 0x40b50533#32, 0x00750693#32, 0x03e71f13#32,
  0x08700f93#32, 0x00100493#32, 0x03e49493#32, 0x1340006f#32]

shrincs_block foldEnterVRun := symRun {noAlias := true} foldEnterVCode 0x1000#64 19

theorem foldEnterV_at : CodeAt (Caller.img .verifier) (loc .verifier 384) foldEnterVCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 3 instructions, 6 ordinary cycles. -/
def foldPairCode : List (BitVec 32) := [
  0x03c6f2b3#32, 0x00129293#32, 0x0272f663#32]

shrincs_block foldPairRun := symRun {noAlias := true} foldPairCode 0x1000#64 3

theorem foldPair_at (k : Caller) : CodeAt k.img (loc k 764) foldPairCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def loadXCode : List (BitVec 32) := [
  0x00329513#32, 0x00529593#32, 0x40a585b3#32, 0x00b80533#32, 0x00053603#32,
  0x00853583#32, 0x01053503#32, 0x00128293#32, 0xea72e2e3#32]

shrincs_block loadXRun := symRun {noAlias := true} loadXCode 0x1000#64 9

theorem loadX_at (k : Caller) : CodeAt k.img (loc k 776) loadXCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def loadYCode : List (BitVec 32) := [
  0x00329913#32, 0x00529293#32, 0x412282b3#32, 0x005802b3#32, 0x0002b983#32,
  0x0082b903#32, 0x0102b283#32]

shrincs_block loadYRun := symRun {noAlias := true} loadYCode 0x1000#64 7

theorem loadY_at (k : Caller) : CodeAt k.img (loc k 460) loadYCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def zeroYCode : List (BitVec 32) := [
  0x00000293#32, 0x00000913#32, 0x00000993#32, 0xe99ff06f#32]

shrincs_block zeroYRun := symRun {noAlias := true} zeroYCode 0x1000#64 4

theorem zeroY_at (k : Caller) : CodeAt k.img (loc k 836) zeroYCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 41 instructions, 41 ordinary cycles. -/
def foldSendCode : List (BitVec 32) := [
  0x006f6a33#32, 0x00275a93#32, 0x0008bb03#32, 0x0088bb83#32, 0x0108bc03#32,
  0xef443823#32, 0x028b1a13#32, 0x015a6a33#32, 0xef443c23#32, 0x018b5a13#32,
  0x028b9a93#32, 0x014aea33#32, 0xf1443023#32, 0x018bda13#32, 0x028c1c13#32,
  0x014c6a33#32, 0x02961a93#32, 0x015a6a33#32, 0xf1443423#32, 0x01765613#32,
  0x02959a13#32, 0x00ca6633#32, 0xf0c43823#32, 0x0175d593#32, 0x02951513#32,
  0x00b56533#32, 0x02a99593#32, 0x00a5e533#32, 0xf0a43c23#32, 0x0169d513#32,
  0x02a91593#32, 0x00a5e533#32, 0xf2a43023#32, 0x01695513#32, 0x02a29293#32,
  0x00a2e533#32, 0xf2a43423#32, 0xef040513#32, 0x04000593#32, 0xf3040613#32,
  0x00000293#32]

shrincs_block foldSendRun := symRun {noAlias := true} foldSendCode 0x1000#64 41

theorem foldSend_at (k : Caller) : CodeAt k.img (loc k 488) foldSendCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 27 instructions, 33 ordinary cycles. -/
def foldReadCode : List (BitVec 32) := [
  0xf4043503#32, 0xf3043583#32, 0xf3843603#32, 0xf4843283#32, 0x03f57533#32,
  0x00751513#32, 0x03965913#32, 0x01256533#32, 0x0012d913#32, 0x01250533#32,
  0x03f29293#32, 0x43f2d293#32, 0x0442f293#32, 0x00550533#32, 0x03f57533#32,
  0x00761613#32, 0x00765613#32, 0x03951293#32, 0x00c2e633#32, 0x00755513#32,
  0x00b8b023#32, 0x00c8b423#32, 0x00a8b823#32, 0x00170713#32, 0xfff68693#32,
  0x009f0f33#32, 0x04e78e63#32]

shrincs_block foldReadRun := symRun {noAlias := true} foldReadCode 0x1000#64 27

theorem foldRead_at (k : Caller) : CodeAt k.img (loc k 656) foldReadCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def skipYCode : List (BitVec 32) := [
  0x0180006f#32]

shrincs_block skipYRun := symRun {noAlias := true} skipYCode 0x1000#64 1

theorem skipY_at (k : Caller) : CodeAt k.img (loc k 812) skipYCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem fold_call_at (k : Caller) : CodeAt k.img (loc k 652) [0x73#32] := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def countAt (l j i : ℕ) := 3 * (j - (L l - 3)) + (w l - 2 - i)
def rowAt (l j i : ℕ) := 2 * (countAt l j i % fM l)

theorem counter_ok {j i l : ℕ} {a b : Word} (hl : l < 4) (hj : L l-3 ≤ j) (hj' : j < L l)
    (hi : i < w l-1) (ha : a.toNat = j) (hb : b.toNat = i) :
    (BitVec.ofNat 64 (w l) + ((a <<< 1) + a - b) -
      ((BitVec.ofNat 64 (L l) <<< 1) + BitVec.ofNat 64 (L l)) + 7#64).toNat =
      countAt l j i := by
  have := smallL hl
  have hw : 2 ≤ w l ∧ w l ≤ 128 := by interval_cases l <;> decide
  simp only [countAt,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq,ha,hb]
  omega

def entryRegs : List Reg := [.x9,.x10,.x11,.x13,.x28,.x30,.x31]

structure Entered (k : Caller) (s u : MachineState) (l j i : ℕ) : Prop where
  pc : u.pc = loc k 764
  m : u.getReg .x28 = BitVec.ofNat 64 (fM l)
  count : (u.getReg .x13).toNat = countAt l j i
  stage : u.getReg .x30 = s.getReg .x14 <<< 62
  inc : u.getReg .x9 = 1#64 <<< 62
  modulus : u.getReg .x31 = 135#64
  regs : RegsPreserved entryRegs s u
  mem : u.mem = s.mem

theorem enter_steps (k : Caller) {s : MachineState} {j i l : ℕ}
    (hl : l < 4) (hj : L l-3 ≤ j) (hj' : j < L l) (hi : i < w l-1)
    (hp : s.pc = loc k 384) (ha : (s.getReg .x13).toNat = j)
    (hb : (s.getReg .x14).toNat = i) (hn : s.getReg .x5 = BitVec.ofNat 64 (L l))
    (ho : s.getReg .x30 = BitVec.ofNat 64 (8*l))
    (hw : s.getMem (BitVec.ofNat 64 (8*l) + widthBase k) = BitVec.ofNat 64 (w l)) :
    ∃ u, Steps k.img s 19 19 u ∧ Entered k s u l j i := by
  have hcount := counter_ok hl hj hj' hi ha hb
  have hd : (BitVec.ofNat 64 (L l) + 18446744073709551614#64) >>> 1 =
      BitVec.ofNat 64 (fM l) := by interval_cases l <;> decide
  cases k
  · have hv : foldEnterSRun.res.obligs s := by
      simp only [Result.obligs,foldEnterSRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        ho]
      interval_cases l <;> decide
    have hh := symRun_reloc foldEnterSRun rfl foldEnterS_at s hp hv
    simp only [widthBase] at hw
    refine ⟨_,hh,rfl,?_,?_,rfl,rfl,rfl,SymState.regsPreserved rfl _ _,rfl⟩
    all_goals simp only [SymState.toState_getReg,foldEnterSRun.res,RegFile.get,E.eval,
      BinOp.eval,ho,hn,show (1#64).toNat % 64 = 1 by rfl]
    · exact hd
    · rw [hw]
      exact hcount
  · have hv : foldEnterVRun.res.obligs s := by
      simp only [Result.obligs,foldEnterVRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        ho]
      interval_cases l <;> decide
    have hh := symRun_reloc foldEnterVRun rfl foldEnterV_at s hp hv
    simp only [widthBase] at hw
    refine ⟨_,hh,rfl,?_,?_,rfl,rfl,rfl,SymState.regsPreserved rfl _ _,rfl⟩
    all_goals simp only [SymState.toState_getReg,foldEnterVRun.res,RegFile.get,E.eval,
      BinOp.eval,ho,hn,show (1#64).toNat % 64 = 1 by rfl]
    · exact hd
    · rw [hw]
      exact hcount

theorem pair_steps (k : Caller) {s : MachineState} {l j i : ℕ}
    (hl : l < 4) (hj : L l-3 ≤ j) (hj' : j < L l) (hi : i < w l-1)
    (hp : s.pc = loc k 764) (ha : (s.getReg .x13).toNat = countAt l j i)
    (hb : s.getReg .x28 = BitVec.ofNat 64 (fM l)) (hc : s.getReg .x7 = BitVec.ofNat 64 (L l-3)) :
    ∃ u, Steps k.img s 3 6 u ∧ u.pc = loc k 776 ∧ (u.getReg .x5).toNat = rowAt l j i ∧
      RegsPreserved [.x5] s u ∧ u.mem = s.mem := by
  have hy : rowAt l j i < L l-3 := folded_index hl hj hj' hi
  have hm : 1 ≤ fM l ∧ fM l ≤ 10 := by interval_cases l <;> decide
  have := smallL hl
  have hv : (rv64_remu (s.getReg .x13) (s.getReg .x28) <<< 1).toNat = rowAt l j i := by
    rw [BitVec.toNat_shiftLeft,rv64_remu_toNat _ _ (by rw [hb];interval_cases l <;> decide),
      ha,hb,bv_ofNat_toNat_of_lt (by omega : fM l < 2^64),Nat.shiftLeft_eq]
    unfold rowAt at *
    omega
  have hh := symRun_reloc foldPairRun rfl (foldPair_at k) s hp (by trivial)
  refine ⟨_,hh,?_,hv,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [SymState.toState_pc,foldPairRun.res,E.eval,BinOp.eval,CmpOp.eval,
    show (1#64).toNat % 64 = 1 by rfl,Bool.not_eq_true',← Bool.not_eq_true,
    BitVec.ult_iff_toNat_lt,hv,hc,bv_ofNat_toNat_of_lt (by omega : L l-3 < 2^64),hy]
  cases k <;> rfl

def endAddr (a : Word) (d : ℕ) := a + BitVec.ofNat 64 (24*d)

theorem end_offset {a : Word} {d : ℕ} (ha : a.toNat = d) (_hd : d ≤ 22) :
    (a <<< 5) - (a <<< 3) = BitVec.ofNat 64 (24*d) := by
  rw [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftLeft_eq,ha]
  omega

def firstEnd (u : MachineState) : FtsVerify.Triple :=
  ⟨u.getReg .x12,u.getReg .x11,u.getReg .x10⟩
def secondEnd (u : MachineState) : FtsVerify.Triple :=
  ⟨u.getReg .x19,u.getReg .x18,u.getReg .x5⟩

theorem load_first (k : Caller) {s : MachineState} {a : Word} {d b : ℕ} {x : Node}
    (hp : s.pc = loc k 776) (ha : s.getReg .x16 = a) (hd : (s.getReg .x5).toNat = d)
    (hb : s.getReg .x7 = BitVec.ofNat 64 b) (hr : d < b) (hn : b ≤ 22)
    (hv : accessible (endAddr a d)) (hx : NodeAt s (endAddr a d) x) :
    ∃ u, Steps k.img s 9 9 u ∧ u.pc = (if d+1 < b then loc k 460 else loc k 812) ∧
      (u.getReg .x5).toNat = d+1 ∧ (firstEnd u).Holds x ∧
      RegsPreserved [.x5,.x10,.x11,.x12] s u ∧ u.mem = s.mem := by
  have he := end_offset hd (by omega)
  have ho : loadXRun.res.obligs s := by
    simp only [Result.obligs,loadXRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,ha,show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨hv.2.2,hv.2.1,hv.1⟩
  have hh := symRun_reloc loadXRun rfl (loadX_at k) s hp ho
  have hi : (s.getReg .x5 + 1#64).toNat = d+1 := by rw [BitVec.toNat_add,hd,show (1#64).toNat = 1 by rfl];omega
  refine ⟨_,hh,?_,hi,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,loadXRun.res,E.eval,BinOp.eval,CmpOp.eval,
      BitVec.ult_iff_toNat_lt,hi,hb,bv_ofNat_toNat_of_lt (by omega : b < 2^64)]
    split <;> cases k <;> rfl
  · simp only [firstEnd,SymState.toState_getReg,loadXRun.res,RegFile.get,E.eval,BinOp.eval,
      show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,ha]
    exact hx

def pairRegs : List Reg := [.x5,.x18,.x19]

theorem load_second (k : Caller) {s : MachineState} {a : Word} {d : ℕ} {x : Node}
    (hp : s.pc = loc k 460) (ha : s.getReg .x16 = a) (hd : (s.getReg .x5).toNat = d)
    (hn : d ≤ 22) (hv : accessible (endAddr a d)) (hx : NodeAt s (endAddr a d) x) :
    ∃ u, Steps k.img s 7 7 u ∧ u.pc = loc k 488 ∧ (secondEnd u).Holds x ∧
      RegsPreserved pairRegs s u ∧ u.mem = s.mem := by
  have he := end_offset hd hn
  have ho : loadYRun.res.obligs s := by
    simp only [Result.obligs,loadYRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,ha,
      show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨hv.2.2,hv.2.1,hv.1⟩
  have hh := symRun_reloc loadYRun rfl (loadY_at k) s hp ho
  refine ⟨_,hh,by cases k <;> rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [secondEnd,SymState.toState_getReg,loadYRun.res,RegFile.get,E.eval,BinOp.eval,
    show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,ha]
  exact hx

theorem pad_second (k : Caller) {s : MachineState} (hp : s.pc = loc k 812) :
    ∃ u, Steps k.img s 5 5 u ∧ u.pc = loc k 488 ∧ (secondEnd u).Holds 0 ∧
      RegsPreserved pairRegs s u ∧ u.mem = s.mem := by
  have hh := symRun_reloc skipYRun rfl (skipY_at k) s hp (by trivial)
  obtain ⟨v,hv,pv,gv,mv⟩ : ∃ v, Steps k.img s 1 1 v ∧ v.pc = loc k 836 ∧
      (∀ r, v.getReg r = s.getReg r) ∧ v.mem = s.mem :=
    ⟨_,hh,by cases k <;> rfl,fun r => SymState.regsPreserved (clob:=[]) rfl _ _ r (by simp),rfl⟩
  have ht := symRun_reloc zeroYRun rfl (zeroY_at k) v pv (by trivial)
  obtain ⟨u,hu,pu,gu,mu,cu⟩ : ∃ u, Steps k.img v 4 4 u ∧ u.pc = loc k 488 ∧
      RegsPreserved pairRegs v u ∧ u.mem = v.mem ∧ secondEnd u = ⟨0,0,0⟩ :=
    ⟨_,ht,by cases k <;> rfl,SymState.regsPreserved rfl _ _,rfl,rfl⟩
  refine ⟨_,hv.trans hu,pu,?_,fun r hr => (gu r hr).trans (gv r),mu.trans mv⟩
  rw [cu];exact ⟨by decide +kernel,by decide⟩

/-- Only the ordinary chain outputs form the table. The very last pair can
therefore have a zero right component, even with a nonzero adjacent word. -/
structure Endpoints (s : MachineState) (l : ℕ) (ends : List Node) : Prop where
  len : ends.length = L l - 3
  read : ∀ d, d < L l-3 →
    let a := endAddr (s.getReg .x16) d
    accessible a ∧ Far (s.getReg .x2) a ∧
    untouched a (s.getReg .x17) ∧ untouched (a+8#64) (s.getReg .x17) ∧
    untouched (a+16#64) (s.getReg .x17) ∧ NodeAt s a (ends.getD d 0)

def OutsideSrc (s u : MachineState) :=
  ∀ a, Distant (s.getReg .x2) a → untouched a (s.getReg .x17) → u.getMem a = s.getMem a

theorem Endpoints.lookup {s u : MachineState} {l d : ℕ} {ends : List Node}
    (h : Endpoints s l ends) (hm : OutsideSrc s u) (hd : d < L l-3) :
    accessible (endAddr (s.getReg .x16) d) ∧
    NodeAt u (endAddr (s.getReg .x16) d) (ends.getD d 0) := by
  obtain ⟨ha,hb,hc,he,hf,hx⟩ := h.read d hd
  refine ⟨ha,?_⟩
  rw [NodeAt,hm _ hb.1 hc,hm _ hb.2.1 he,hm _ hb.2.2 hf]
  exact hx

def loadRegs : List Reg := [.x5,.x10,.x11,.x12,.x18,.x19]

theorem pair_to_regs {k : Caller} {s u : MachineState} {l j i : ℕ} {ends : List Node}
    (hl : l < 4) (hj : L l-3 ≤ j) (hj' : j < L l) (hi : i < w l-1)
    (h : Endpoints s l ends) (hm : OutsideSrc s u)
    (hp : u.pc = loc k 764) (ha : (u.getReg .x13).toNat = countAt l j i)
    (hb : u.getReg .x28 = BitVec.ofNat 64 (fM l)) (hc : u.getReg .x7 = BitVec.ofNat 64 (L l-3))
    (he : u.getReg .x16 = s.getReg .x16) :
    ∃ t n, Steps k.img u n (n+3) t ∧ n ≤ 19 ∧ t.pc = loc k 488 ∧
      (firstEnd t).Holds (ends.getD (rowAt l j i) 0) ∧
      (secondEnd t).Holds (ends.getD (rowAt l j i+1) 0) ∧
      RegsPreserved loadRegs u t ∧ t.mem = u.mem := by
  have hr : rowAt l j i < L l-3 := folded_index hl hj hj' hi
  obtain ⟨v,hv,pv,iv,gv,mv⟩ := pair_steps k hl hj hj' hi hp ha hb hc
  have vm : OutsideSrc s v := fun a hd hu => (congrFun mv a).trans (hm a hd hu)
  have ve := (gv _ (by decide)).trans he
  obtain ⟨ax,hx⟩ := h.lookup vm hr
  have := smallL hl
  obtain ⟨w,hw,pw,iw,xw,gw,mw⟩ := load_first k pv ve iv ((gv _ (by decide)).trans hc)
    hr (by omega) ax hx
  obtain ⟨t,m,ht,bt,pt,yt,gt,mt⟩ : ∃ t m, Steps k.img w m m t ∧ m ≤ 7 ∧
      t.pc = loc k 488 ∧ (secondEnd t).Holds (ends.getD (rowAt l j i+1) 0) ∧
      RegsPreserved pairRegs w t ∧ t.mem = w.mem := by
    split at pw
    · rename_i hy
      have wm : OutsideSrc s w := fun a hd hu => (congrFun mw a).trans (vm a hd hu)
      obtain ⟨ay,hy'⟩ := h.lookup wm hy
      obtain ⟨t,ht,ct⟩ := load_second k pw ((gw _ (by decide)).trans ve) iw (by omega) ay hy'
      exact ⟨t,7,ht,le_rfl,ct⟩
    · rename_i hy
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [h.len];omega)]
      obtain ⟨t,ht,ct⟩ := pad_second k pw
      exact ⟨t,5,ht,by decide,ct⟩
  have hrun := (hv.trans hw).trans ht
  rw [show 6+9+m = 3+9+m+3 by omega] at hrun
  refine ⟨_,_,hrun,by omega,pt,?_,yt,?_,mt.trans (mw.trans mv)⟩
  · rw [firstEnd,gt _ (by decide),gt _ (by decide),gt _ (by decide)]
    exact xw
  · intro r hreg
    simp only [loadRegs,List.mem_cons,List.not_mem_nil,or_false] at hreg
    exact (gt _ (by simp only [pairRegs,List.mem_cons,List.not_mem_nil];tauto)).trans
      ((gw _ (by simp only [List.mem_cons,List.not_mem_nil];tauto)).trans
        (gv _ (by simp only [List.mem_cons,List.not_mem_nil];tauto)))

end Chains
end ShrincsGolfCandidate.Match.Tapered.Native
